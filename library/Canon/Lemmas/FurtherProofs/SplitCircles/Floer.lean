/-
The instanton homology of split circles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.RegularSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Terms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapTrans
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CarryForm
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ChangedMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Carry
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Grading
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Thin
import Canon.Lemmas.FurtherProofs.SplitCircles.Degrees
import Canon.Lemmas.FurtherProofs.SplitCircles.SplitMap

/-!
# The instanton homology of split circles

Let the regular part of a closed orbifold of dimension three be a torus times the line, without the
boundaries of `n` discs in a row.  Then for each metric there are data of instanton homology with
`2 ^ n` generators, one for each set of discs.  The differences of their degrees are even, so the
homology is free of rank `2 ^ n`.

## Main results

* `FurtherProofs.Orbifold.FloerSlice.nonempty_homology_equiv`: slices without differential.
* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.exists_floerSlice`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.exists_floerSlice_of_isCovered`: the data.
-/

open scoped Manifold NNReal Quaternion
open Set SingularInstanton GaugeAnalysis.CubePages
open FurtherProofs.InstantonKnot (formMap formMap_one_apply)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace SplitCircles QuaternionBundle
open SingularCube (ofMatrix ofMatrix_apply)

/-- **The homology** of a slice without differential. -/
theorem FloerSlice.nonempty_homology_equiv {N : FloerSlice} (h : N.differential = 0) :
    Nonempty (N.homology ≃+ (N.Generator → ℤ)) := by
  have h1 : N.boundary = 0 := AddMonoidHom.ext fun c => Finsupp.ext fun y =>
    (ofMatrix_apply _ c y).trans <| Finset.sum_eq_zero fun x _ => by
      rw [h, Matrix.zero_apply, mul_zero]
  let f : N.Chain →+ N.homology := (classOf N.boundary).comp
    ((AddMonoidHom.id _).codRestrict _ fun c => DFunLike.congr_fun h1 c)
  refine ⟨(AddEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun c hc => ?_, fun x => ?_⟩
    ).symm.trans (Finsupp.linearEquivFunOnFinite ℤ ℤ N.Generator).toAddEquiv⟩
  · obtain ⟨y, hy⟩ := classOf_eq_zero_iff.1 hc
    exact hy.symm.trans (DFunLike.congr_fun h1 y)
  · obtain ⟨c, rfl⟩ := classOf_surjective _ x
    exact ⟨c.1, rfl⟩

section Recentre

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T T₀ : MetricFrame (𝓡 3) X 3}
  {F : QuaternionBundle T} {F₀ : QuaternionBundle T₀} {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- A map of bundles becomes one with the same connections. -/
private theorem recentre_isBundleMap {W : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : X → Matrix (Fin 3) (Fin 3) ℝ}
    (h : F.IsBundleMap F₀ (.refl X) W B A) (hA : F.IsConnection A) :
    (F.recentre hA.1).IsBundleMap F₀ (.refl X) W B 0 := by
  have h1 := (F.isBundleMap_recentre hA).trans h
  simp only [OpenPartialHomeomorph.refl_trans, one_mul] at h1
  refine (congrArg ((F.recentre hA.1).IsBundleMap F₀ (.refl X) W B)
    (funext fun x => PiLp.ext fun i => ?_)).mp h1
  exact (congrArg (-A x i + ·) (formMap_one_apply (.refl ℝ ℍ[ℝ]) (A x) i)).trans
    (neg_add_cancel (A x i))

end Recentre

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [IsInvolutive (𝓡 3) X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X] {T₀ T : MetricFrame (𝓡 3) X 3} {F₀ : QuaternionBundle T₀}
  {F : QuaternionBundle T} {K : Set ℝ} {r R : ℝ} {q : ℝ × ℝ × ℝ → RegularPart (𝓡 3) X}
  {U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **Data of instanton homology** for split circles, on each isomorphic bundle for each metric: the
generators are the sets of discs, and their degrees are twice the numbers of these discs, up to a
constant. -/
theorem QuaternionBundle.IsSplit.exists_floerSlice_of_isCovered (hK : IsRow K r R)
    (h : F₀.IsSplit (discs K r) q U)
    (hX : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) X))ᶜ) {w : X → PiLp 2 fun _ : Fin 3 => ℝ}
    (hw : (MetricBundle.trivial T₀ ℝ).forms.IsSmooth w) (hw0 : ∀ x, w x ≠ 0)
    (hT : T₀.IsPositive T (.refl X)) {V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hV : ∀ x p q, V x (p * q) = V x p * V x q)
    (hF : F₀.IsCovered F.toMetricBundle (.refl X) V) {η : ℝ≥0} (hη : 0 < η) :
    ∃ (N : FloerSlice) (S : letI := borel X; haveI : BorelSpace X := ⟨rfl⟩; SliceTerm F)
      (s : N.Generator ≃ Set ↥(K ∩ Ico 0 (2 * Real.pi))),
      N.datum = { Slice := X, frame := T, bundle := F, term := S } ∧ N.datum.term.bound ≤ η ∧
        ∀ δ : N.datum.CriticalClass → ZMod 4, N.datum.IsIndexDegree δ → ∀ x y,
          δ x - δ y = 2 * (((s x).ncard : ZMod 4) + (s y).ncard) := by
  let _ := borel X
  have : BorelSpace X := ⟨rfl⟩
  obtain ⟨B, b, g, -⟩ := exists_isBundleMap hT hV hF
  have k := g.symm hT
  rw [OpenPartialHomeomorph.refl_symm] at k
  -- the coordinates for the other bundle, with another reference connection
  obtain ⟨A, hA, k⟩ : ∃ A, F.IsConnection A ∧ F.IsBundleMap F₀ (.refl X) (fun x => (V x).symm)
      (fun x => (B x)⁻¹) A :=
    ⟨_, ⟨MetricBundle.isSmooth_iff.2 fun x => k.isSmoothAt_shift (mem_univ x), k.re_eq_zero⟩, k⟩
  have h1 := h.of_isBundleMap (isOpen_discs K r) (fun _ _ => hK.add_mem_discs_iff)
    (recentre_isBundleMap k hA) hT.symm
  have hi := F.isBundleMap_recentre hA
  obtain ⟨C, hC⟩ := hi.isTurn.symm.exists_sliceTerm
  obtain ⟨S, hS, hSη, hr, s, hs⟩ := h1.exists_isRegular_degree hK T.isThin_compl_regular
    (η := η / (1 + C) / 4) (by positivity)
  obtain ⟨P, hP, ⟨-, hPS⟩, hPf, -⟩ := hC S
  have hSP (a b) (_ : (F.recentre hA.1).IsConnection a) (_ : F.IsConnection b)
      (h : ∀ x, a x = formMap 1 ((LinearIsometryEquiv.refl ℝ ℍ[ℝ]).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b x) +
        (-A) x) : S.function a = P.function b := by
    rw [← hPf]
    refine congrArg P.function (funext fun x => PiLp.ext fun i => ?_)
    rw [QuaternionBundle.IsTurn.carry_apply, h, PiLp.add_apply, PiLp.neg_apply, formMap_one_apply,
      formMap_one_apply, PiLp.add_apply, formMap_one_apply]
    simp only [Pi.neg_apply, PiLp.neg_apply, map_neg, neg_neg, LinearIsometryEquiv.symm_symm]
    exact neg_add_cancel_right _ _
  let N₁ : SliceDatum (𝓡 3) :=
    { Slice := X, frame := T, bundle := F.recentre hA.1, term := S }
  obtain ⟨δ, hδ⟩ := N₁.exists_isIndexDegree hr IsInvolutive.isLocallyDouble.hasIndexStep
    (dvd_refl 4)
  obtain ⟨e, he⟩ := N₁.exists_criticalClass_equiv hi hSP
  let N₀ : SliceDatum (𝓡 3) := { N₁ with bundle := F, term := P }
  have hδ₀ : N₀.IsIndexDegree (δ ∘ e) := he hδ
  have : ConnectedSpace N₀.Slice := ‹ConnectedSpace X›
  -- the one-form for the other metric
  have hw' := k.isSmooth_mulVec rfl hw
  have hw0' (x : X) : WithLp.toLp 2 (Matrix.mulVec (B x)⁻¹ (w x)) ≠ 0 := fun h => hw0 x <|
    WithLp.ofLp_injective 2 (Matrix.eq_zero_of_mulVec_eq_zero (k.det_pos hT.symm (mem_univ x)).ne'
      (congrArg WithLp.ofLp h))
  obtain ⟨M, S', e₁, hM, hMb, hMδ⟩ := N₀.exists_floerSlice_of_isSlight
    IsInvolutive.isLocallyDouble hX hw' hw0' (hP hS) (hi.isRegular hSP hr) (half_pos hη)
  refine ⟨M, S', e₁.trans (e.trans s), hM, ?_, fun δ' hδ' x y => ?_⟩
  · have h2 (P : SliceDatum (𝓡 3)) (hP : P = { N₀ with term := S' }) :
        P.term.bound = S'.bound := by
      subst hP
      rfl
    have h3 : C * S.bound ≤ η / 4 := by
      refine (mul_le_mul' (le_add_self : C ≤ 1 + C) hSη).trans_eq ?_
      rw [← mul_div_assoc, mul_div_cancel₀ _ (by positivity)]
    calc M.datum.term.bound ≤ 2 * P.bound + η / 2 := (h2 _ hM).trans_le hMb
      _ ≤ 2 * (η / 4) + η / 2 := by
        rw [hPS]
        gcongr
      _ = η := by
        field_simp
        norm_num
  · have h4 : δ' x - δ' y = δ (e (e₁ x)) - δ (e (e₁ y)) := by
      obtain ⟨a, rfl⟩ := Quotient.exists_rep x
      obtain ⟨b, rfl⟩ := Quotient.exists_rep y
      exact (hδ'.hessianFlow_eq M.isRegular a b).symm.trans
        ((hMδ _ hδ₀).hessianFlow_eq M.isRegular a b)
    obtain ⟨a, ha⟩ := Quotient.exists_rep (e (e₁ x))
    obtain ⟨b, hb⟩ := Quotient.exists_rep (e (e₁ y))
    have h2 := hs a b (S.hessianFlow a.2.1 b.2.1)
      ⟨_, _, (S.exists_isExtension_hessian a.2.1).choose_spec,
        (S.exists_isExtension_hessian b.2.1).choose_spec, rfl⟩
    have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).2 h2
    push_cast at h3
    rw [h4]
    show δ (e (e₁ x)) - δ (e (e₁ y)) =
      2 * (((s (e (e₁ x))).ncard : ZMod 4) + (s (e (e₁ y))).ncard)
    rw [← ha, ← hb]
    exact (hδ.hessianFlow_eq hr a b).symm.trans (sub_eq_zero.1 h3)

/-- **Data of instanton homology** for split circles: the generators are the sets of discs, and
their degrees are twice the numbers of these discs, up to a constant. -/
theorem QuaternionBundle.IsSplit.exists_floerSlice (hK : IsRow K r R)
    (h : F.IsSplit (discs K r) q U)
    (hX : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) X))ᶜ) {w : X → PiLp 2 fun _ : Fin 3 => ℝ}
    (hw : (MetricBundle.trivial T ℝ).forms.IsSmooth w) (hw0 : ∀ x, w x ≠ 0) :
    ∃ (N : FloerSlice) (S : letI := borel X; haveI : BorelSpace X := ⟨rfl⟩; SliceTerm F)
      (s : N.Generator ≃ Set ↥(K ∩ Ico 0 (2 * Real.pi))),
      N.datum = { Slice := X, frame := T, bundle := F, term := S } ∧
        ∀ δ : N.datum.CriticalClass → ZMod 4, N.datum.IsIndexDegree δ → ∀ x y,
          δ x - δ y = 2 * (((s x).ncard : ZMod 4) + (s y).ncard) := by
  have hF := F.toMetricBundle.isIdentification_refl
  obtain ⟨N, S, s, hN, -, hs⟩ := h.exists_floerSlice_of_isCovered hK hX hw hw0
    hF.toIsIdentification.isPositive (fun _ _ _ => rfl) hF.isCovered one_pos
  exact ⟨N, S, s, hN, hs⟩

end FurtherProofs.Orbifold
