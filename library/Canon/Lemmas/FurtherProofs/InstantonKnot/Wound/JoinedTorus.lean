/-
The product of a surface and the torus as a closed manifold made up of two bent cylinders.
-/
import Canon.Lemmas.Manifold.FlatTorusDiffeo
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wound.JoinedLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wound.Torus

/-!
# The product with the torus is made up of two bent cylinders

The slice `N` is the product of a surface `B` and a circle.  A line over the product of `B` and the
torus is that of two bent cylinders over `N` which are joined at both ends.

## Main results

* `FurtherProofs.InstantonKnot.SliceIso.isIsometric_of_reflection`: reflections of the circle.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsLineBy.exists_joinsEnds_torus`: the joined
  manifold for all lengths, with its metric and its bundle.
-/

open scoped Manifold ContDiff Quaternion Real
open Set Manifold Function
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold I ∞ B] {T₂ : MetricFrame I B 2} {G : (T₂.prod squareTorus).Stretch} {ℓ : ℝ}
  {N : FloerSlice} {Φ : (B × FlatTorus 1) ≃ₘ^∞⟮I.prod (𝓡 1), 𝓡 3⟯ N.Space}

/-- The cylinder over the slice is wound to the product. -/
private theorem exists_isIsometry_slice
    (hΦ : (T₂.prod squareCircle).IsIsometry N.frame Φ.toHomeomorph.toOpenPartialHomeomorph)
    (hℓ : 0 < ℓ) (hG : ∀ x, G.toFun x = Matrix.diagonal ![1, 1, 1, √π / ℓ])
    {T : MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) 4}
    (hT : ((T₂.prod squareTorus).stretch G).IsIsometry T (.refl _)) (t : AddCircle (1 : ℝ))
    (p : ℝ × N.Space) :
    ∃ i : OpenPartialHomeomorph (ℝ × N.Space) (B × FlatTorus 2), p ∈ i.source ∧
      EqOn (fun p => aroundTorus t (ℓ⁻¹ * p.1, Φ.symm p.2)) i i.source ∧
        N.frame.cylinder.IsIsometry T i := by
  have h1 := MetricFrame.isIsometry_prod (T := T₂.prod squareCircle) (T' := N.frame) (g := Φ.symm)
    (one_mul (1 : ℝ)) fun y => by
      obtain ⟨R, hR, h⟩ := hΦ.symm.exists_turn y trivial
      obtain ⟨h2, h3⟩ := Matrix.mem_specialOrthogonalGroup_iff.1 hR
      exact ⟨R, h2, (one_mul _).trans h3, h⟩
  obtain ⟨i, hi, h2, h3⟩ := exists_isIsometry_aroundTorus (T₂ := T₂) hℓ hG t (1 * p.1, Φ.symm p.2)
  refine ⟨_, ?_, fun q hq => ?_, (h1.trans h3).trans hT⟩
  · exact ⟨⟨⟨trivial, trivial⟩, hi⟩, trivial⟩
  · refine Eq.trans ?_ (h2 hq.1.2)
    show aroundTorus t (ℓ⁻¹ * q.1, Φ.symm q.2) = aroundTorus t (ℓ⁻¹ * (1 * q.1), Φ.symm q.2)
    rw [one_mul]

/-- A reflection of the circle is an isometry of the slice. -/
theorem SliceIso.isIsometric_of_reflection {e : SliceIso N N} {a : AddCircle (1 : ℝ)}
    (hΦ : (T₂.prod squareCircle).IsIsometry N.frame Φ.toHomeomorph.toOpenPartialHomeomorph)
    (he : ∀ p, e.map (Φ p) = Φ (p.1, fun _ => a - p.2 0)) : e.IsIsometric := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
  let ρ : FlatTorus 1 → FlatTorus 1 := fun q _ => (a : AddCircle (1 : ℝ)) - q 0
  have hρ (y : EuclideanSpace ℝ (Fin 1)) : ρ (FlatTorus.proj y) =
      FlatTorus.proj (EuclideanSpace.single 0 a - y) := by
    funext i
    rw [Subsingleton.elim i 0]
    show (a : AddCircle (1 : ℝ)) - (y 0 : AddCircle (1 : ℝ)) =
      ((EuclideanSpace.single 0 a - y : EuclideanSpace ℝ (Fin 1)) 0 : ℝ)
    simp
  have hρ₁ : ContMDiff (𝓡 1) (𝓡 1) ∞ ρ := by
    refine ((FlatTorus.isLocalDiffeomorph_proj ∞).contMDiff_comp_iff FlatTorus.proj_surjective).1 ?_
    rw [show ρ ∘ FlatTorus.proj = _ from funext hρ]
    exact (FlatTorus.contMDiff_proj ∞).comp (contDiff_const.sub contDiff_id).contMDiff
  have hρ₂ (q : FlatTorus 1) : HasMFDerivAt (𝓡 1) (𝓡 1) ρ q
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) := by
    obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective q
    have h1 := hρ₁.mdifferentiableAt (x := FlatTorus.proj y) (by simp)
    rw [← FlatTorus.mfderiv_eq_of_forall_proj hρ ((hasFDerivAt_id y).const_sub _) h1]
    exact h1.hasMFDerivAt
  intro y
  obtain ⟨p, rfl⟩ := Φ.surjective y
  have h1 := HasMFDerivAt.prodMap (p := p) (hasMFDerivAt_id (I := I) p.1) (hρ₂ p.2)
  rw [mfderiv_id, (hρ₂ p.2).mfderiv] at h1
  have h2 := (e.map.contMDiff.mdifferentiableAt (x := Φ p) (by simp)).hasMFDerivAt.comp p
    (Φ.contMDiff.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt
  have h3 := (Φ.contMDiff.mdifferentiableAt (x := Prod.map id ρ p) (by simp)).hasMFDerivAt.comp p h1
  have h4 : e.map ∘ Φ = Φ ∘ Prod.map id ρ := funext he
  rw [h4] at h2
  have h5 := hasMFDerivAt_unique h2 h3
  obtain ⟨R, hR, hR'⟩ := hΦ.exists_turn p trivial
  obtain ⟨S, hS, hS'⟩ := hΦ.exists_turn (Prod.map id ρ p) trivial
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]
  have hD : D ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    refine (Matrix.mem_orthogonalGroup_iff _ ℝ).2 ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D]
  have h6 (i : Fin 3) : ((ContinuousLinearMap.id ℝ E).prodMap
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))) ((T₂.prod squareCircle).frame i p) =
        ∑ l, D i l • (T₂.prod squareCircle).frame l (Prod.map id ρ p) := by
    have h7 : ∑ l, D i l • (T₂.prod squareCircle).frame l (Prod.map id ρ p) =
        (![1, 1, -1] : Fin 3 → ℝ) i • (T₂.prod squareCircle).frame i (Prod.map id ρ p) := by
      refine (Fintype.sum_eq_single i fun l hl => ?_).trans ?_
      · exact (congrArg (· • _) (Matrix.diagonal_apply_ne' _ hl)).trans (zero_smul ℝ _)
      · exact congrArg (· • _) (Matrix.diagonal_apply_eq _ i)
    rw [h7]
    have h8 : -(0 : EuclideanSpace ℝ (Fin 1)) = (1 : ℝ) • 0 := by simp
    fin_cases i
    · exact Prod.ext (one_smul ℝ (T₂.frame 0 p.1 : E)).symm h8
    · exact Prod.ext (one_smul ℝ (T₂.frame 1 p.1 : E)).symm h8
    · exact Prod.ext (smul_zero (-1 : ℝ)).symm
        (neg_one_smul ℝ (squareCircle.frame 0 p.2 : EuclideanSpace ℝ (Fin 1))).symm
  have h7 (i : Fin 3) : ∑ j, R i j • mfderiv (𝓡 3) (𝓡 3) e.map (Φ p) (N.frame.frame j (Φ p)) =
      ∑ l, (D * S) i l • N.frame.frame l (e.map (Φ p)) := by
    have h8 := congrArg (fun L : E × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
      L ((T₂.prod squareCircle).frame i p)) h5
    have h9 : mfderiv (𝓡 3) (𝓡 3) e.map (Φ p) (∑ l, R i l • N.frame.frame l (Φ p)) =
      mfderiv (I.prod (𝓡 1)) (𝓡 3) Φ (Prod.map id ρ p)
        (∑ l, D i l • (T₂.prod squareCircle).frame l (Prod.map id ρ p)) :=
      (congrArg (mfderiv (𝓡 3) (𝓡 3) e.map (Φ p)) (hR' i).symm).trans
        (h8.trans (congrArg (mfderiv (I.prod (𝓡 1)) (𝓡 3) Φ (Prod.map id ρ p)) (h6 i)))
    have h10 (l : Fin 3) : (N.frame.frame l (Φ (Prod.map id ρ p)) : EuclideanSpace ℝ (Fin 3)) =
        N.frame.frame l (e.map (Φ p)) := by
      rw [he p]
      rfl
    refine Eq.trans ?_ (h9.trans ?_)
    · exact ((map_sum (mfderiv (𝓡 3) (𝓡 3) e.map (Φ p)) _ _).trans
        (Finset.sum_congr rfl fun j _ => map_smul (mfderiv (𝓡 3) (𝓡 3) e.map (Φ p)) _ _)).symm
    · refine ((map_sum (mfderiv (I.prod (𝓡 1)) (𝓡 3) Φ (Prod.map id ρ p)) _ _).trans
        (Finset.sum_congr rfl fun l _ => (map_smul (mfderiv (I.prod (𝓡 1)) (𝓡 3) Φ _) _ _).trans
          (congrArg (D i l • ·) (hS' l)))).trans ?_
      refine (sum_mul_smul D S (fun l => N.frame.frame l (Φ (Prod.map id ρ p))) i).symm.trans ?_
      exact Finset.sum_congr rfl fun l _ => congrArg _ (h10 l)
  have hR₁ := transpose_mul_of_mem hR
  refine ⟨R.transpose * (D * S), mul_mem ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).2 hR₁)
    (mul_mem hD (Matrix.mem_specialOrthogonalGroup_iff.1 hS).1), fun i => ?_⟩
  rw [sum_mul_smul]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun j _ => congrArg (R.transpose i j • ·) (h7 j))
  refine Eq.trans ?_ (sum_mul_smul R.transpose R
    (fun j => mfderiv (𝓡 3) (𝓡 3) e.map (Φ p) (N.frame.frame j (Φ p))) i)
  rw [hR₁]
  refine ((Fintype.sum_eq_single i fun l hl => ?_).trans ?_).symm
  · exact (congrArg (· • _) (Matrix.one_apply_ne hl.symm)).trans (zero_smul ℝ _)
  · exact (congrArg (· • _) (Matrix.one_apply_eq i)).trans (one_smul ℝ _)

variable [CompactSpace B] [Nonempty B] {T : MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) 4}
  {F : QuaternionBundle T} {m n : ℕ} {Q : B → Matrix (Fin m) (Fin m) ℂ}
  {g : FlatTorus 2 → Matrix (Fin n) (Fin n) ℂ} {f : B → FlatTorus 2}
  {V : B × FlatTorus 2 → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {U₀ : N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {t : AddCircle (1 : ℝ)}

/-- **The product with the torus** is made up of two bent cylinders. -/
theorem QuaternionBundle.IsLineBy.exists_joinsEnds_torus
    (hF : F.IsLineBy (fun p => tensorLine (Q p.1) (g (p.2 + f p.1))) V)
    (hΦ : (T₂.prod squareCircle).IsIsometry N.frame Φ.toHomeomorph.toOpenPartialHomeomorph)
    (hN : N.bundle.IsLineBy (fun y => slicedLine g Q f t (Φ.symm y)) U₀) :
    ∃ (c : N.Space → Circle) (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => (c y : ℂ)),
      ∀ {K : FloerSlice} {e : SliceIso K N} (he : e.HasSign false) (_ : e.IsIsometric)
        (he' : (e.trans (SliceIso.phase hN hc)).HasSign false),
        ∃ (m : (e.coevaluation he).toBordism.Model)
          (m' : ((e.trans (SliceIso.phase hN hc)).evaluation he').toBordism.Model)
          (W : m.bundle.Ends
            (Sum.elim (fun k => (Sum.elim (fun _ : Unit => N) (fun _ : Unit => K) k).datum)
              fun i => (Sum.elim noSlice noSlice i).datum) (Sum.elim (fun _ => 1) fun _ => -1))
          (W' : m'.bundle.Ends
            (Sum.elim (fun k => (Sum.elim (fun _ : Unit => N) (fun _ : Unit => K) k).datum)
              fun i => (Sum.elim noSlice noSlice i).datum) (Sum.elim (fun _ => -1) fun _ => 1)),
          W.IsReindexed m.ends (Equiv.sumComm _ _) ∧ W'.IsReindexed m'.ends (Equiv.refl _) ∧
            ∀ r s s', 0 < r → IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s →
              IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s' →
                ∃ (T₁ : MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) 4) (F₁ : QuaternionBundle T₁)
                  (X : LongNeck m.frame s m'.frame s' T₁ r), X.JoinsEnds F₁ W W' ∧
                  (∀ τ (y : N.Space), 0 < τ → X.left ((W.endAt (.inl (.inl ()))).map (τ, y)) =
                    aroundTorus t ((4 * r + 16)⁻¹ * (τ + 1), Φ.symm y)) ∧
                  (∀ τ (y : K.Space), 0 < τ → X.left ((W.endAt (.inl (.inr ()))).map (τ, y)) =
                    aroundTorus t (-((4 * r + 16)⁻¹ * (τ + 1)), Φ.symm (e.map y))) ∧
                  ∀ ⦃G : (T₂.prod squareTorus).Stretch⦄
                    ⦃T' : MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) 4⦄
                    ⦃F' : QuaternionBundle T'⦄,
                    (∀ x, G.toFun x = Matrix.diagonal ![1, 1, 1, √π / (4 * r + 16)]) →
                    ((T₂.prod squareTorus).stretch G).IsIsometry T' (.refl _) →
                    F.IsCovered F'.toMetricBundle (.refl _) (fun _ => .refl ℝ ℍ[ℝ]) →
                    T'.IsIsometry T₁ (.refl _) ∧ ∃ V', F'.IsEquivalence F₁ (.refl _) V' univ := by
  have hP : (fun y => slicedLine g Q f t (Φ.symm y)) = fun y : N.Space =>
      (fun p : B × FlatTorus 2 => tensorLine (Q p.1) (g (p.2 + f p.1)))
        (aroundTorus t (((0 : ℝ), y).1, Φ.symm ((0 : ℝ), y).2)) := by
    funext y
    show tensorLine _ (g (torusPoint _ t + _)) =
      tensorLine _ (g (torusPoint _ (t - ((0 : ℝ) : AddCircle (1 : ℝ))) + _))
    rw [AddCircle.coe_zero, sub_zero]
    rfl
  have hφ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (I.prod (𝓡 2)) ∞
      fun p : ℝ × N.Space => aroundTorus t (p.1, Φ.symm p.2) := fun p =>
    IsLocalDiffeomorphAt.comp (f := Prod.map id Φ.symm) _ _
      (IsLocalDiffeomorph.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
        Φ.symm.isLocalDiffeomorph p) (isLocalDiffeomorph_aroundTorus I t _)
  revert hN
  rw [hP]
  intro hN
  obtain ⟨c, hc, h⟩ := hF.exists_joinsEnds (isWinding_aroundTorus Φ.symm.toEquiv t) hφ hN
  refine ⟨c, hc, fun he he₁ he' => ?_⟩
  obtain ⟨m, m', W, W', hW, hW', h1⟩ := h he he₁ he'
  refine ⟨m, m', W, W', hW, hW', fun r s s' hr hs hs' => ?_⟩
  obtain ⟨T₁, F₁, X, hX, hX', hX'', h2⟩ := h1 r s s' hr hs hs'
  exact ⟨T₁, F₁, X, hX, hX', hX'', fun G T' F' hG hT hF' => h2 hF' fun p =>
    exists_isIsometry_slice hΦ (by linarith) hG hT t p⟩

end FurtherProofs.InstantonKnot
