import Canon.Lemmas.GeometricCanonicalBasis.AdaptedMatrix
import Canon.Lemmas.GeometricCanonicalBasis.SplitMorphism
import Canon.Lemmas.GeometricCanonicalBasis.SplitScaling

/-!
# Decompositions that split a flag

A decomposition of a trivial vector bundle splits a given partial flag if and only if, in an adapted
basis, its projections are block triangular in the strong sense of `SplitsBlocks`.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

section Algebra

variable {R S J : Type*} [CommRing R] [CommRing S] {m n : ℕ}

/-- Conjugating a complete family of orthogonal projections gives such a family. -/
theorem completeOrthogonalIdempotents_conj {K : Type*} [Fintype K] [DecidableEq K] [Fintype J]
    [DecidableEq J] {F : Fin m → Matrix K K R} (hF : CompleteOrthogonalIdempotents F)
    {G : Matrix K J R} {G' : Matrix J K R} (h : G * G' = 1) (h' : G' * G = 1) :
    CompleteOrthogonalIdempotents fun s => G' * F s * G := by
  have key (s s' : Fin m) : G' * F s * G * (G' * F s' * G) = G' * (F s * F s') * G := by
    calc _ = G' * F s * (G * G') * F s' * G := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h]; simp only [Matrix.mul_assoc, Matrix.mul_one]
  refine ⟨⟨fun s => ?_, fun s s' hs => ?_⟩, ?_⟩
  · rw [IsIdempotentElem, key, (hF.idem s).eq]
  · change G' * F s * G * (G' * F s' * G) = 0
    rw [key, hF.ortho hs, Matrix.mul_zero, Matrix.zero_mul]
  · rw [← Matrix.sum_mul, ← Matrix.mul_sum, hF.complete, Matrix.mul_one, h']

/-- The steps spanned by the summands of a decomposition commute with ring homomorphisms. -/
theorem span_comp_image_summandStep (φ : R →+* S) (F : Fin m → Matrix (Fin n) (Fin n) R) (r : ℕ) :
    Submodule.span S ((φ ∘ ·) '' (summandStep F r : Set (Fin n → R))) =
      summandStep (fun s => (F s).map φ) r := by
  rw [summandStep, span_comp_image_span, Set.image_image]
  rfl

/-- A vector lies in the span of the summands from `r` on exactly when the earlier projections
vanish on it. -/
theorem mem_summandStep_iff {F : Fin m → Matrix (Fin n) (Fin n) R}
    (hF : CompleteOrthogonalIdempotents F) {r : ℕ} {v : Fin n → R} :
    v ∈ summandStep F r ↔ ∀ s : Fin m, s < r → (F s).mulVec v = 0 := by
  refine ⟨fun hv s hs => ?_, fun hv => ?_⟩
  · induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨s', a⟩, hs', rfl⟩ := hv
      have : s ≠ s' := fun h => absurd (h ▸ hs : s' < r) (not_lt.2 hs')
      exact congrArg (fun M : Matrix _ _ _ => M.col a) (hF.ortho this)
    | zero => exact Matrix.mulVec_zero _
    | add v w _ _ hv hw => rw [Matrix.mulVec_add, hv, hw, add_zero]
    | smul c v _ hv => rw [Matrix.mulVec_smul, hv, smul_zero]
  · rw [← Matrix.one_mulVec v, ← hF.complete, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun s _ => ?_
    rcases lt_or_ge (s : ℕ) r with hs | hs
    · rw [hv s hs]
      exact zero_mem _
    · exact mulVec_mem_summandStep F hs v

variable [Fintype J] [DecidableEq J] {ρ : J → ℕ} {G : Matrix (Fin n) J R} {G' : Matrix J (Fin n) R}

/-- A vector lies in the `r`-th step of the flag of a basis exactly when its coordinates in the
earlier blocks are zero. -/
theorem mem_flagStep_iff_of_inv (h : G * G' = 1) (h' : G' * G = 1) {r : ℕ} {v : Fin n → R} :
    v ∈ flagStep ρ (fun j a => G a j) r ↔ ∀ p, ρ p < r → G'.mulVec v p = 0 := by
  refine ⟨fun hv p hp => ?_, fun hv => ?_⟩
  · induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j, hj, rfl⟩ := hv
      exact (congrFun (congrFun h' p) j).trans
        (Matrix.one_apply_ne fun e => absurd (e ▸ hp : ρ j < r) (not_lt.2 hj))
    | zero => simp
    | add v w _ _ hv hw => rw [Matrix.mulVec_add, Pi.add_apply, hv, hw, add_zero]
    | smul c v _ hv => rw [Matrix.mulVec_smul, Pi.smul_apply, hv, smul_zero]
  · have key : v = ∑ j, G'.mulVec v j • fun a => G a j := by
      conv_lhs => rw [← Matrix.one_mulVec v, ← h, ← Matrix.mulVec_mulVec]
      ext a
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [key]
    refine Submodule.sum_mem _ fun j _ => ?_
    rcases lt_or_ge (ρ j) r with hj | hj
    · rw [hv j hj, zero_smul]
      exact zero_mem _
    · exact Submodule.smul_mem _ _ (mem_flagStep ρ (fun j a => G a j) hj)

/-- The summands of a decomposition from each number on span the steps of the flag with the adapted
basis `G` if and only if the projections split the blocks. -/
theorem forall_flagStep_eq_iff (h : G * G' = 1) (h' : G' * G = 1)
    {F : Fin m → Matrix (Fin n) (Fin n) R} (hF : CompleteOrthogonalIdempotents F)
    (hρ : ∀ j, ρ j < m) :
    (∀ r : Fin (m + 1), flagStep ρ (fun j a => G a j) r = summandStep F r) ↔
      ∀ (s : Fin m) p q, ρ p < s ∨ s < ρ q → (G' * F s * G) p q = 0 := by
  have hcol (M : Matrix (Fin n) (Fin n) R) (p q : J) :
      (G' * M * G) p q = G'.mulVec (M.mulVec fun a => G a q) p := by
    rw [Matrix.mulVec_mulVec]
    rfl
  constructor
  · rintro H s p q (hp | hq)
    · rw [hcol]
      refine (mem_flagStep_iff_of_inv h h').1 ?_ p hp
      rw [show ((s : Fin m) : ℕ) = s.castSucc from rfl, H]
      exact mulVec_mem_summandStep F le_rfl _
    · rw [hcol, (mem_summandStep_iff hF).1 ?_ s hq, Matrix.mulVec_zero, Pi.zero_apply]
      have := H ⟨ρ q, (hρ q).trans (Nat.lt_succ_self m)⟩
      exact this ▸ mem_flagStep ρ (fun j a => G a j) le_rfl
  · intro H r
    ext v
    rw [mem_flagStep_iff_of_inv h h', mem_summandStep_iff hF]
    have key (s : Fin m) : (F s).mulVec v = G.mulVec ((G' * F s * G).mulVec (G'.mulVec v)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h,
        Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one]
    refine ⟨fun hv s hs => ?_, fun hv p hp => ?_⟩
    · rw [key]
      refine (congrArg G.mulVec ?_).trans (Matrix.mulVec_zero _)
      ext p
      refine Finset.sum_eq_zero fun q _ => ?_
      rcases lt_or_ge (s : ℕ) (ρ q) with hq | hq
      · exact mul_eq_zero_of_left (H s p q (.inr hq)) _
      · exact mul_eq_zero_of_right _ (hv q (hq.trans_lt hs))
    · rw [← Matrix.one_mulVec v, ← hF.complete, Matrix.sum_mulVec, Matrix.mulVec_sum,
        Finset.sum_apply]
      refine Finset.sum_eq_zero fun s _ => ?_
      rcases lt_or_ge (s : ℕ) r with hs | hs
      · rw [hv s hs, Matrix.mulVec_zero, Pi.zero_apply]
      · rw [key, Matrix.mulVec_mulVec, h', Matrix.one_mulVec]
        exact Finset.sum_eq_zero fun q _ => mul_eq_zero_of_left (H s p q (.inl (hp.trans_le hs))) _

end Algebra

namespace BundleFlag

variable {T T' : Scheme.{u}} {m n : ℕ} {μ : Fin m → ℕ} {V : BundleFlag n μ T}
  {F : Fin m → Matrix (Fin n) (Fin n) Γ(T, ⊤)}

/-- The summands of a decomposition from each number on span the steps of the flag `V`. -/
def IsSplitBy (V : BundleFlag n μ T) (F : Fin m → Matrix (Fin n) (Fin n) Γ(T, ⊤)) : Prop :=
  ∀ t r, V.sub t r = summandStep (fun s => (F s).map (T.presheaf.germ ⊤ t trivial)) r

/-- A decomposition that splits a flag pulls back to one that splits the pulled-back flag. -/
theorem IsSplitBy.pullback (h : V.IsSplitBy F) (f : T' ⟶ T) :
    (V.pullback f).IsSplitBy fun s => (F s).map f.appTop := by
  intro t r
  change Submodule.span _ ((f.stalkMap t ∘ ·) '' (V.sub (f t) r : Set (Fin n → _))) = _
  rw [h]
  refine (span_comp_image_summandStep (f.stalkMap t).hom _ r).trans ?_
  congr 1
  funext s
  ext a b
  exact Scheme.Hom.germ_stalkMap_apply f ⊤ t trivial _

/-- A decomposition splits a flag exactly when, in an adapted basis, it splits the filtration by the
blocks. -/
theorem IsAdapted.isSplitBy_iff {G : Matrix (Fin n) (Σ r, Fin (μ r)) Γ(T, ⊤)}
    {G' : Matrix (Σ r, Fin (μ r)) (Fin n) Γ(T, ⊤)} (h : V.IsAdapted G G')
    (hF : CompleteOrthogonalIdempotents F) :
    V.IsSplitBy F ↔ SplitsBlocks level fun s => G' * F s * G := by
  have key (t : T) : (∀ r, V.sub t r =
      summandStep (fun s => (F s).map (T.presheaf.germ ⊤ t trivial)) r) ↔
        ∀ (s : Fin m) p q, level p < s ∨ s < level q →
          T.presheaf.germ ⊤ t trivial ((G' * F s * G) p q) = 0 := by
    let φ := (T.presheaf.germ ⊤ t trivial).hom
    have h₁ : G.map φ * G'.map φ = 1 := by
      rw [← Matrix.map_mul, h.mul_inv, Matrix.map_one φ (map_zero _) (map_one _)]
    have h₂ : G'.map φ * G.map φ = 1 := by
      rw [← Matrix.map_mul, h.inv_mul, Matrix.map_one φ (map_zero _) (map_one _)]
    have h₃ : CompleteOrthogonalIdempotents fun s => (F s).map φ :=
      hF.map (φ.mapMatrix (m := Fin n))
    simp only [h.sub]
    refine (forall_flagStep_eq_iff h₁ h₂ h₃ fun j => j.1.2).trans ?_
    simp only [← Matrix.map_mul]
    rfl
  refine (forall_congr' key).trans ⟨fun H =>
    ⟨completeOrthogonalIdempotents_conj hF h.mul_inv h.inv_mul, fun s p q hpq =>
      section_ext fun t => (H t s p q hpq).trans (map_zero _).symm⟩, fun H t s p q hpq => ?_⟩
  rw [H.eq_zero s p q hpq, map_zero]

end BundleFlag

end ComparisonTheorems.GeometricCanonicalBasis
