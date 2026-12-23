/-
Images of families of equations under equivalences of bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.CarriedTerms

/-!
# Images of families of equations

Let two four-manifolds with bundles of quaternion algebras be equivalent, by a diffeomorphism which
is an isometry off a compact set.  A family of metrics and perturbations on the one manifold, whose
perturbations lie off this compact set, is carried to the other manifold.  The equations of the
image correspond to the given ones.

## Main definitions

* `FurtherProofs.InstantonKnot.Family.IsWithin P C`: the terms of the family lie in the set `C`.
* `FurtherProofs.InstantonKnot.Family.carry`: **the image of a family**.

## Main results

* `FurtherProofs.InstantonKnot.Family.isImage_carry`: **the problems correspond**.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix MatrixOrder
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [T2Space N] {T : MetricFrame I M 4} {T' : MetricFrame I' N 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M}
  {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set N} {C : Set M}

/-- Off `K` the metric which is carried back is the given one. -/
theorem QuaternionBundle.IsEquivalence.comap_toFun (h : F'.IsEquivalence F j U K)
    (G : T.Stretch) {x : N} (hx : x ∉ K) :
    (G.comap h.contMDiff h.det_derivMatrix_pos).toFun x =
      CFC.sqrt ((G.toFun (j x))ᵀ * G.toFun (j x)) := by
  have h1 : G.comapMatrix T' j x = G.toFun (j x) := by
    rw [MetricFrame.Stretch.comapMatrix, h.derivMatrix_eq_one hx, inv_one, mul_one]
  show CFC.sqrt ((G.comapMatrix T' j x)ᵀ * G.comapMatrix T' j x) = _
  rw [h1]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The terms of the family vanish off the set `C`, and in this set they only depend on the
connection there. -/
structure Family.IsWithin {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (P : Family F Λ)
    (C : Set M) : Prop where
  fixedTerm : P.fixedTerm.IsWithin C
  localTerm (m : P.Index) : (P.localTerm m).IsWithin C

/-- Off `C` there are no terms. -/
theorem Family.IsWithin.term_eq_zero {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {P : Family F Λ} (hP : P.IsWithin C) {x : M} (hx : x ∉ C) (l : Λ) (A : M → FormSpace) :
    P.term l A x = 0 := by
  have h {Q : Perturbation F} (hQ : Q.IsWithin C) : Q.toFun A x = 0 :=
    Q.eq_zero fun h => hx (hQ.support_subset h)
  simp [term, h hP.fixedTerm, h (hP.localTerm _)]

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N]
  [BorelSpace N] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  [BoundarylessManifold I' N] [SigmaCompactSpace N]

namespace Family

variable {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}
  (hP : P.IsWithin C) (h : F'.IsEquivalence F j U K) (hC : IsClosed C) (hK : ∀ x ∈ K, j x ∉ C)
include hP hC hK

/-- **The image of a family** under an equivalence. -/
def carry : Family F' Λ where
  metric l := (P.metric l).comap h.contMDiff h.det_derivMatrix_pos
  isSmoothFamily_metric := P.isSmoothFamily_metric.comap (r := fun _ => j)
    (h.contMDiff.comp contMDiff_snd) (fun _ => h.contMDiff) fun _ => h.det_derivMatrix_pos
  core := j ⁻¹' P.core ∪ K
  isCompact_core :=
    ((h.diffeomorph.toHomeomorph.isCompact_preimage).2 P.isCompact_core).union h.isCompact
  metric_eq_one l x hx := by
    rw [h.comap_toFun _ fun h => hx (.inr h), P.metric_eq_one l fun h => hx (.inl h)]
    simp
  fixedTerm := h.carryTerm hC hK hP.fixedTerm
  Index := P.Index
  localTerm m := h.carryTerm hC hK (hP.localTerm m)
  hasCompactDomain m := h.hasCompactDomain_carryTerm hC hK _ (P.hasCompactDomain m)
  support_subset m := by
    rw [h.support_carryTerm]
    exact (preimage_mono (P.support_subset m)).trans subset_union_left
  coefficient := P.coefficient
  contDiff_coefficient := P.contDiff_coefficient
  isSeparated l x := by
    have h1 : Continuous j := h.contMDiff.continuous
    by_cases hx : x ∈ K
    · refine .inr ?_
      filter_upwards [((hC.preimage h1).isOpen_compl.eventually_mem (hK x hx)).prod_inr_nhds l]
        with z hz
      refine ⟨fun h' => hz (hP.fixedTerm.support_subset ?_), fun m => .inr fun h' =>
        hz ((hP.localTerm m).support_subset ?_)⟩
      · rwa [h.support_carryTerm] at h'
      · rwa [h.support_carryTerm] at h'
    · have h2 : Tendsto (fun z : Λ × N => (z.1, j z.2)) (𝓝 (l, x)) (𝓝 (l, j x)) :=
        (continuous_fst.prodMk (h1.comp continuous_snd)).tendsto _
      refine (P.isSeparated l (j x)).imp (fun h3 => ?_) fun h3 => ?_
      · filter_upwards [h2.eventually h3,
          (h.isCompact.isClosed.isOpen_compl.eventually_mem hx).prod_inr_nhds l] with z h4 h5
        rw [h.comap_toFun _ h5, h.comap_toFun _ h5, h4]
      · filter_upwards [h2.eventually h3] with z h4
        simpa only [h.support_carryTerm, mem_preimage] using h4

/-- The metrics of the image are positive and symmetric. -/
theorem posDef_carry (l : Λ) (x : N) : (((P.carry hP h hC hK).metric l).toFun x).PosDef :=
  (P.metric l).posDef_comap h.contMDiff h.det_derivMatrix_pos x

/-- Off `K` the metric of the image is the given one. -/
theorem metric_carry {l : Λ} {x : N} (hx : x ∉ K) (hG : ((P.metric l).toFun (j x)).PosDef) :
    ((P.carry hP h hC hK).metric l).toFun x = (P.metric l).toFun (j x) := by
  have h1 : ((P.metric l).toFun (j x))ᵀ = (P.metric l).toFun (j x) := by
    simpa using hG.isHermitian.eq
  refine (h.comap_toFun _ hx).trans ?_
  rw [h1]
  exact CFC.sqrt_unique rfl hG.posSemidef.nonneg

/-- The terms correspond. -/
theorem term_carry {A : M → FormSpace} (hA : F.IsConnection A) (l : Λ) (x : N) :
    (P.carry hP h hC hK).term l (h.carry A) x = P.term l A (j x) :=
  congrArg₂ (· + ·) (h.carryTerm_carry hC hK hP.fixedTerm hA x) (Finset.sum_congr rfl fun m _ =>
    congrArg _ (h.carryTerm_carry hC hK (hP.localTerm m) hA x))

/-- **The equivalence is an isometry** of the metrics of the image and the given ones. -/
theorem isIsometry_carry (l : Λ) : (T'.stretch ((P.carry hP h hC hK).metric l)).IsIsometry
    (T.stretch (P.metric l)) j where
  contMDiffOn := h.isPositive.contMDiffOn
  contMDiffOn_symm := h.isPositive.contMDiffOn_symm
  exists_turn x hx := ⟨_, (P.metric l).comapTurn_mem h.contMDiff h.det_derivMatrix_pos x,
    fun i => (h.isBundleMap.stretch ((P.carry hP h hC hK).metric l) (P.metric l) fun x _ =>
      (P.metric l).comap_mul_derivMatrix h.contMDiff h.det_derivMatrix_pos x).mfderiv_frame i hx⟩

/-- **The problems correspond.** -/
theorem isImage_carry (hG : ∀ l x, ((P.metric l).toFun x).PosDef) {c : Λ → (M → FormSpace) → Φ}
    {c' : Λ → (N → FormSpace) → Φ} (hc : ∀ l A, c' l (h.carry A) = c l A) :
    h.IsImage (P.problem c) ((P.carry hP h hC hK).problem c') where
  isIsometry := isIsometry_carry hP h hC hK
  term_eq l A x hA := by
    refine (term_carry hP h hC hK hA l x).trans ?_
    show P.term l A (j x) = formMap (PropertyP.valueTurn (((P.carry hP h hC hK).metric l).turnAlong
      (P.metric l) j x)) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (P.term l A (j x))
    by_cases hx : x ∈ K
    · rw [hP.term_eq_zero (hK x hx), map_zero]
    · have h2 : ((P.carry hP h hC hK).metric l).turnAlong (P.metric l) j x = 1 := by
        rw [MetricFrame.Stretch.turnAlong, metric_carry hP h hC hK hx (hG l _),
          h.derivMatrix_eq_one hx, mul_one,
          Matrix.mul_nonsing_inv _ ((P.metric l).det_pos _).ne'.isUnit]
      have h3 : PropertyP.valueTurn (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := by
        rw [valueTurn_eq_sum (one_mem _)]
        simp [Matrix.one_apply, symbolMatrix]
      rw [h2, h3, h.lift_eq hx]
      exact (congrArg (fun L : _ →L[ℝ] _ => L (P.term l A (j x))) formMap_one_id).symm
  condition_eq := hc

end Family

end FurtherProofs.InstantonKnot
