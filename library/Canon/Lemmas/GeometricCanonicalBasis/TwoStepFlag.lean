import Canon.Lemmas.GeometricCanonicalBasis.FlagSorted
import Canon.Lemmas.GeometricCanonicalBasis.InductionSquare

/-!
# Stable subspaces at other vertices than their complement

Let `t` and `w` be dimension vectors such that at every vertex one of them is zero. Then a graded
vector space of dimension `t + w` has only one graded subspace of dimension `w`. So the variety of
the representations with a stable subspace of dimension `w` is a part of the space of
representations: everything if no arrow goes from a vertex of `w` to one of `t`, and the origin if
all arrows do.

## Main results

* `isIso_flagMap_of_forall`: the first case.
* `exists_iso_flagScheme_of_forall`: the second case.
* `exists_comp_imageMap_eq_id`: `imageMap` has a section.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} {t w : I → ℕ}

/-- If `t` or `w` is zero at a vertex, the flags of type `t`, `w` have a single nonzero quotient
there. -/
theorem eq_of_ne_zero_of_ne_zero {i : I} (h : t i = 0 ∨ w i = 0) :
    ∀ r s : Fin 2, ![t, w] r i ≠ 0 → ![t, w] s i ≠ 0 → r = s :=
  Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ _ => rfl, fun h₁ h₂ => (h.elim h₁ h₂).elim⟩,
    Fin.forall_fin_two.2 ⟨fun h₁ h₂ => (h.elim h₂ h₁).elim, fun _ _ => rfl⟩⟩

variable {out inn : Ω → I} {k : Type u} [Field k] {S : Scheme.{u}}

/-- If a representation stabilises a subspace of dimension `w`, an arrow from a vertex where `t` is
zero to a vertex where `w` is zero acts as zero. -/
theorem pointMatrix_eq_zero_of_isStableFlag {x : S ⟶ repSpace out inn k (t + w)}
    {V : ∀ i, BundleFlag ((t + w) i) (fun r => ![t, w] r i) S} (hV : IsStableFlag x V) {h : Ω}
    (h₁ : t (out h) = 0) (h₂ : w (inn h) = 0) : pointMatrix x h = 0 := by
  refine Matrix.ext fun a b => section_ext fun s => ?_
  have h₃ : w (out h) ≠ 0 := fun h₃ =>
    (finCongr (congrArg₂ (· + ·) h₁ h₃ : (t + w) (out h) = 0) b).elim0
  have h₄ : (V (out h)).sub s 1 = ⊤ :=
    (V (out h)).sub_eq_top (eq_of_ne_zero_of_ne_zero (.inl h₁)) s (s := 1) h₃ le_rfl
  have h₅ : (V (inn h)).sub s 1 = ⊥ := (V (inn h)).sub_eq_bot s (r := 1)
    (Fin.forall_fin_two.2 ⟨fun h => absurd h Nat.one_ne_zero.bot_lt.not_ge, fun _ => h₂⟩)
  have h₆ := congrFun (h₅.le (hV s 1 h (Pi.single b 1) (h₄.ge trivial))) a
  rw [Matrix.mulVec_single_one] at h₆
  exact h₆.trans (map_zero _).symm

variable [Finite I] (out inn k)

/-- If no arrow goes from a vertex of `w` to a vertex of `t`, the representations with a stable
subspace of dimension `w` are all representations. -/
theorem isIso_flagMap_of_forall (h₀ : ∀ i, t i = 0 ∨ w i = 0)
    (h₁ : ∀ h, w (out h) = 0 ∨ t (inn h) = 0) : IsIso (flagMap out inn k (t + w) ![t, w]) :=
  isIso_flagMap_of_le _ _ _ (fun _ => Fin.sum_univ_two _) (fun i => eq_of_ne_zero_of_ne_zero (h₀ i))
    fun a => Fin.forall_fin_two.2 ⟨fun _ _ _ => Fin.zero_le _,
      Fin.forall_fin_two.2 ⟨fun h h' => ((h₁ a).elim h h').elim, fun _ _ => le_rfl⟩⟩

/-- If all arrows go from a vertex of `w` to a vertex of `t`, the variety of the representations
with a stable subspace of dimension `w` is the origin. -/
theorem exists_iso_flagScheme_of_forall (h₀ : ∀ i, t i = 0 ∨ w i = 0)
    (h₁ : ∀ h, t (out h) = 0 ∧ w (inn h) = 0) :
    ∃ e : Spec (.of k) ≅ flagScheme out inn k (t + w) ![t, w],
      e.hom ≫ flagMap out inn k (t + w) ![t, w] = zeroSection out inn k :=
  exists_iso_of_lt (fun _ => Fin.sum_univ_two _) (fun i => eq_of_ne_zero_of_ne_zero (h₀ i))
    fun a => Fin.forall_fin_two.2 ⟨fun _ h => absurd (h₁ a).1 h,
      Fin.forall_fin_two.2 ⟨fun _ _ => Nat.one_pos, fun _ h => absurd (h₁ a).2 h⟩⟩

/-- If at every vertex `t` or `w` is zero, the morphism from the exact sequences `0 → W → V → T → 0`
to the representations with a stable subspace has a section. -/
theorem exists_comp_imageMap_eq_id (h₀ : ∀ i, t i = 0 ∨ w i = 0) :
    ∃ s : flagScheme out inn k (t + w) ![t, w] ⟶ sequenceScheme out inn k t w,
      s ≫ imageMap out inn k t w = 𝟙 _ := by
  let S := flagScheme out inn k (t + w) ![t, w]
  let inc (i : I) : Matrix (Fin (t i + w i)) (Fin (w i)) Γ(S, ⊤) :=
    (1 : Matrix _ _ _).submatrix id (Fin.natAdd (t i))
  let proj (i : I) : Matrix (Fin (t i)) (Fin (t i + w i)) Γ(S, ⊤) :=
    (1 : Matrix _ _ _).submatrix (Fin.castAdd (w i)) id
  have hone {R : Type u} [CommRing R] {a b : ℕ} {e : Fin a → Fin b} (he : e.Injective) :
      (1 : Matrix (Fin b) (Fin b) R).submatrix e id *
        (1 : Matrix (Fin b) (Fin b) R).submatrix id e = 1 := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, mul_one, Matrix.submatrix_one _ he]
  have h₁ (i : I) : proj i * inc i = 0 := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, mul_one]
    exact Matrix.ext fun a b => Matrix.one_apply_ne
      (Fin.ne_of_lt ((Fin.castAdd_lt _ a).trans_le (Fin.le_coe_natAdd _ b)))
  have h₂ (i : I) (s : S) :
      Function.Injective ((inc i).map (S.evaluation ⊤ s trivial)).mulVec := by
    rw [← Matrix.submatrix_map, Matrix.map_one _ (map_zero _) (map_one _)]
    refine Function.LeftInverse.injective (g := ((1 : Matrix _ _ _).submatrix
      (Fin.natAdd (t i)) id).mulVec) fun v => ?_
    rw [Matrix.mulVec_mulVec, hone (Fin.natAdd_injective _ _), Matrix.one_mulVec]
  have h₃ (i : I) (s : S) :
      Function.Surjective ((proj i).map (S.evaluation ⊤ s trivial)).mulVec := by
    rw [← Matrix.submatrix_map, Matrix.map_one _ (map_zero _) (map_one _)]
    refine Function.RightInverse.surjective (g := ((1 : Matrix _ _ _).submatrix id
      (Fin.castAdd (w i))).mulVec) fun v => ?_
    rw [Matrix.mulVec_mulVec, hone (Fin.castAdd_injective _ _), Matrix.one_mulVec]
  have h₄ (h : Ω) : proj (inn h) * pointMatrix (flagMap out inn k (t + w) ![t, w]) h *
      inc (out h) = 0 := by
    obtain hi | hi := h₀ (inn h)
    · exact Matrix.ext fun a => (Fin.cast hi a).elim0
    · obtain ho | ho := h₀ (out h)
      · have := isStableFlag_flagPoint (𝟙 S)
        rw [Category.id_comp] at this
        rw [pointMatrix_eq_zero_of_isStableFlag this ho hi, Matrix.mul_zero, Matrix.zero_mul]
      · exact Matrix.ext fun _ b => (Fin.cast ho b).elim0
  obtain ⟨q, ⟨hq, -⟩, -⟩ := RepSequence.existsUnique (flagMap out inn k (t + w) ![t, w]) inc proj
    h₁ h₂ h₃ h₄
  obtain ⟨s, hs⟩ := (pullback_universalSequence_bijective _).2 q
  refine ⟨s, hom_flagScheme_ext ?_ fun i => ?_⟩
  · rw [Category.assoc, imageMap_comp_flagMap, Category.id_comp, ← hq]
    exact congrArg RepSequence.mid hs
  · exact (BundleFlag.subsingleton (eq_of_ne_zero_of_ne_zero (h₀ i))).elim _ _

end ComparisonTheorems.GeometricCanonicalBasis
