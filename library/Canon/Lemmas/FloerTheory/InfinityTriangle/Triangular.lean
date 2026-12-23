/-
The rank inequality of a triangular exact triangle, over a local homomorphism to a field.
-/
import Mathlib.Data.Fintype.Order
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The rank inequality of a triangular triangle

Let `DA`, `DB`, `DC` square to zero, `DB F = F DA`, `DC G = G DB` and `G F = DC H + H DA`, and
let the generators of `B` be those of `A` and of `C`.  If, after a homomorphism to a field that
detects units, the diagonals of `F` and `G` are units and everything else lowers a strict order,
then `F`, corrected by a homotopy through `H`, and `G` make a split short exact sequence of
complexes.  So in any field below the ring the rank of `DB` is at least those of `DA` and `DC`
together, which says that the homology of `B` is at most as large as those of `A` and `C`
together.

This is the algebra of the surgery exact triangle (Ozsváth and Szabó, *Holomorphic disks and
three-manifold invariants: properties and applications*, Theorem 9.12), with signs.

## Main results

* `FloerTheory.InfinityTriangle.rank_add_rank_le_of_split`: a split short exact sequence.
* `FloerTheory.InfinityTriangle.isUnit_det_of_triangular`: triangular modulo the maximal ideal.
* `FloerTheory.InfinityTriangle.rank_add_rank_le_of_triangular`: the triangle.
-/

open Matrix Module

noncomputable section

namespace FloerTheory.InfinityTriangle

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

/-- **The rank of the middle differential of a split short exact sequence of complexes** is at
least those of the two others together. -/
theorem rank_add_rank_le_of_split [DecidableEq A] [DecidableEq C] {K : Type*} [Field K]
    {DA : Matrix A A K} {DB : Matrix B B K} {DC : Matrix C C K} {g : Matrix B A K}
    {G : Matrix C B K} {s : Matrix B C K} {L : Matrix A B K}
    (hG : G * s = 1) (hL : L * g = 1) (hg : G * g = 0) (hA : DB * g = g * DA)
    (hC : DC * G = G * DB) : DA.rank + DC.rank ≤ DB.rank := by
  have key := (G.mulVecLin.domRestrict (LinearMap.range DB.mulVecLin)).finrank_range_add_finrank_ker
  -- the image of the third differential
  have hrange : LinearMap.range (G.mulVecLin.domRestrict (LinearMap.range DB.mulVecLin)) =
      LinearMap.range DC.mulVecLin := by
    ext v
    constructor
    · rintro ⟨⟨-, w, rfl⟩, rfl⟩
      exact ⟨G *ᵥ w, by simp [mulVec_mulVec, hC]⟩
    · rintro ⟨w, rfl⟩
      refine ⟨⟨DB *ᵥ (s *ᵥ w), _, rfl⟩, ?_⟩
      simp [mulVec_mulVec, ← Matrix.mul_assoc, ← hC]
      rw [Matrix.mul_assoc, hG, Matrix.mul_one]
  -- the image of the first lies in the kernel
  let q : LinearMap.range DA.mulVecLin →ₗ[K]
      LinearMap.ker (G.mulVecLin.domRestrict (LinearMap.range DB.mulVecLin)) :=
    ((g.mulVecLin.domRestrict (LinearMap.range DA.mulVecLin)).codRestrict
        (LinearMap.range DB.mulVecLin) fun v => by
      obtain ⟨w, hw⟩ := v.2
      exact ⟨g *ᵥ w, by simp [← hw, mulVec_mulVec, hA]⟩).codRestrict _ fun v => by
      simp [mulVec_mulVec, hg]
  have hq : Function.Injective q := fun v w h => Subtype.ext (by
    have h' : g *ᵥ v.1 = g *ᵥ w.1 := congrArg (fun x => x.1.1) h
    simpa [mulVec_mulVec, hL] using congrArg (L *ᵥ ·) h')
  have := LinearMap.finrank_le_finrank_of_injective hq
  rw [hrange] at key
  simp only [Matrix.rank]
  omega

variable [DecidableEq A] [DecidableEq C] {R k : Type*} [CommRing R] [Field k]
  (π : R →+* k) [IsLocalHom π]

omit [Fintype A] [DecidableEq A] in
/-- In a strict order on finitely many points a predicate that holds somewhere has a maximal
such point. -/
theorem exists_maximal_of_exists [Finite A] {r : A → A → Prop} [IsStrictOrder A r] {p : A → Prop}
    (h : ∃ a, p a) : ∃ a, p a ∧ ∀ b, p b → ¬ r a b := by
  obtain ⟨a, ha, hmax⟩ :=
    (Finite.wellFounded_of_trans_of_irrefl (Function.swap r)).has_min {a | p a} h
  exact ⟨a, ha, fun b hb => hmax b hb⟩

/-- **A matrix that is triangular modulo the maximal ideal is invertible.** -/
theorem isUnit_det_of_triangular {r : A → A → Prop} [IsStrictOrder A r] {M : Matrix A A R}
    (hdiag : ∀ x, π (M x x) ≠ 0) (hlow : ∀ x z, z ≠ x → π (M z x) ≠ 0 → r z x) :
    IsUnit M.det := by
  refine IsUnit.of_map π _ ?_
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ← isUnit_iff_isUnit_det,
    ← mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (M.map π).mulVecLin).2 fun v hv => ?_
  by_contra hne
  obtain ⟨x, hx, hmax⟩ := exists_maximal_of_exists (r := r) (Function.ne_iff.1 hne)
  have h0 : ∑ w, π (M x w) * v w = 0 := congrFun hv x
  rw [Finset.sum_eq_single x (fun w _ hwx => ?_) (by simp)] at h0
  · exact (mul_ne_zero (hdiag x) hx) h0
  · by_contra h
    exact hmax w (right_ne_zero_of_mul h) (hlow w x hwx.symm (left_ne_zero_of_mul h))

/-- The inverse of a matrix that is triangular modulo the maximal ideal keeps everything at or
below where it was. -/
theorem eq_or_lt_of_inv_ne_zero {r : A → A → Prop} [IsStrictOrder A r] {M : Matrix A A R}
    (hdiag : ∀ x, π (M x x) ≠ 0) (hlow : ∀ x z, z ≠ x → π (M z x) ≠ 0 → r z x) {y z : A}
    (h : π (M⁻¹ z y) ≠ 0) : z = y ∨ r z y := by
  by_contra hz
  obtain ⟨x, ⟨hx, hxy⟩, hmax⟩ := exists_maximal_of_exists (r := r)
    (p := fun x => π (M⁻¹ x y) ≠ 0 ∧ ¬(x = y ∨ r x y)) ⟨z, h, hz⟩
  have h0 : ∑ w, π (M x w) * π (M⁻¹ w y) = 0 := by
    simp_rw [← map_mul, ← map_sum, ← Matrix.mul_apply,
      mul_nonsing_inv M (isUnit_det_of_triangular π hdiag hlow)]
    rw [Matrix.one_apply_ne fun e => hxy (Or.inl e), map_zero]
  rw [Finset.sum_eq_single x (fun w _ hwx => ?_) (by simp)] at h0
  · exact mul_ne_zero (hdiag x) hx h0
  · by_contra hw
    have hxw := hlow w x hwx.symm (left_ne_zero_of_mul hw)
    refine hmax w ⟨right_ne_zero_of_mul hw, fun e => hxy (Or.inr ?_)⟩ hxw
    rcases e with rfl | e
    exacts [hxw, _root_.trans hxw e]

/-- **The rank inequality of a triangular triangle.**  Modulo the maximal ideal `F` sends each
generator to its copy and otherwise lowers the order, `G` sends the copy of each back and
otherwise lowers it, and the middle differential and the homotopy lower it between the two
kinds. -/
theorem rank_add_rank_le_of_triangular [DecidableEq B] {K : Type*} [Field K] (φ : R →+* K)
    (e : A ⊕ C ≃ B) (r : A ⊕ C → A ⊕ C → Prop) [IsStrictOrder (A ⊕ C) r]
    {DA : Matrix A A R} {DB : Matrix B B R} {DC : Matrix C C R} {F : Matrix B A R}
    {G : Matrix C B R} {H : Matrix C A R}
    (hA : DA * DA = 0) (hB : DB * DB = 0) (hF : DB * F = F * DA) (hG : DC * G = G * DB)
    (hH : G * F = DC * H + H * DA)
    (F_diag : ∀ x, π (F (e (Sum.inl x)) x) ≠ 0)
    (F_low : ∀ x z, z ≠ x → π (F (e (Sum.inl z)) x) ≠ 0 → r (Sum.inl z) (Sum.inl x))
    (G_diag : ∀ y, π (G y (e (Sum.inr y))) ≠ 0)
    (G_low : ∀ y z, z ≠ y → π (G z (e (Sum.inr y))) ≠ 0 → r (Sum.inr z) (Sum.inr y))
    (DB_low : ∀ y x, π (DB (e (Sum.inl x)) (e (Sum.inr y))) ≠ 0 → r (Sum.inl x) (Sum.inr y))
    (H_low : ∀ x y, π (H y x) ≠ 0 → r (Sum.inr y) (Sum.inl x)) :
    (DA.map φ).rank + (DC.map φ).rank ≤ (DB.map φ).rank := by
  let rA : A → A → Prop := Order.Preimage Sum.inl r
  let rC : C → C → Prop := Order.Preimage Sum.inr r
  have : IsStrictOrder A rA := { irrefl := fun _ h => irrefl _ h
                                 trans := fun _ _ _ => _root_.trans (r := r) }
  have : IsStrictOrder C rC := { irrefl := fun _ h => irrefl _ h
                                 trans := fun _ _ _ => _root_.trans (r := r) }
  set T : Matrix C C R := G.submatrix id (e ∘ Sum.inr)
  have hT : IsUnit T.det := isUnit_det_of_triangular π (r := rC) G_diag G_low
  let sel : Matrix A B R := (1 : Matrix B B R).submatrix (e ∘ Sum.inl) id
  let put : Matrix B C R := (1 : Matrix B B R).submatrix id (e ∘ Sum.inr)
  let s : Matrix B C R := put * T⁻¹
  have hGs : G * s = 1 := by
    rw [← Matrix.mul_assoc, show G * put = T from Matrix.ext fun y z => by
      simp [put, T, Matrix.mul_apply, Matrix.one_apply], mul_nonsing_inv _ hT]
  let g : Matrix B A R := F - DB * s * H - s * H * DA
  have hGg : G * g = 0 := by
    have h1 : G * (DB * s * H) = DC * H := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hG, Matrix.mul_assoc DC, hGs, Matrix.mul_one]
    have h2 : G * (s * H * DA) = H * DA := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hGs, Matrix.one_mul]
    simp only [g, Matrix.mul_sub, h1, h2, hH]
    abel
  have hDg : DB * g = g * DA := by
    simp only [g, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hB, Matrix.zero_mul]
    simp only [Matrix.mul_assoc, hA, Matrix.mul_zero, hF]
    abel
  -- the part of the first kind of the corrected map
  have hU : IsUnit (sel * g).det := by
    have hlow : ∀ x z, π ((sel * (DB * s * H)) z x) ≠ 0 → r (Sum.inl z) (Sum.inl x) := by
      intro x z h
      have hblock : sel * DB * put = DB.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr) :=
        Matrix.ext fun a c => by simp [sel, put, Matrix.mul_apply, Matrix.one_apply]
      rw [show sel * (DB * s * H) = sel * DB * put * T⁻¹ * H by
        simp only [s, Matrix.mul_assoc], hblock, Matrix.mul_apply, map_sum] at h
      obtain ⟨y, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      rw [Matrix.mul_apply, Finset.sum_mul, map_sum] at h
      obtain ⟨y', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      simp only [map_mul, mul_ne_zero_iff] at h
      have hyx := H_low x y h.2
      refine _root_.trans (DB_low y' z h.1.1) ?_
      rcases eq_or_lt_of_inv_ne_zero π (r := rC) G_diag G_low h.1.2 with rfl | h'
      exacts [hyx, _root_.trans h' hyx]
    have hentry : ∀ z x,
        (sel * g) z x = F (e (Sum.inl z)) x - (sel * (DB * s * H)) z x := by
      intro z x
      have h0 : sel * (s * H * DA) = 0 := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          show sel * put = 0 from Matrix.ext fun a c => by
            simp [sel, put, Matrix.mul_apply, Matrix.one_apply]]
        simp
      simp only [g, Matrix.mul_sub, h0, Matrix.sub_apply]
      simp [sel, Matrix.mul_apply, Matrix.one_apply]
    refine isUnit_det_of_triangular π (r := rA) (fun x => ?_) fun x z hne h => ?_
    · rw [hentry, map_sub, by_contra fun h => irrefl _ (hlow x x h), sub_zero]
      exact F_diag x
    · rw [hentry, map_sub] at h
      by_cases h' : π ((sel * (DB * s * H)) z x) = 0
      · exact F_low x z hne (by simpa [h'] using h)
      · exact hlow x z h'
  refine rank_add_rank_le_of_split (g := g.map φ) (G := G.map φ) (s := s.map φ)
    (L := ((sel * g)⁻¹ * sel).map φ) ?_ ?_ ?_ ?_ ?_
  · rw [← Matrix.map_mul, hGs, Matrix.map_one φ φ.map_zero φ.map_one]
  · rw [← Matrix.map_mul, Matrix.mul_assoc, nonsing_inv_mul _ hU,
      Matrix.map_one φ φ.map_zero φ.map_one]
  · rw [← Matrix.map_mul, hGg, Matrix.map_zero φ φ.map_zero]
  · rw [← Matrix.map_mul, hDg, Matrix.map_mul]
  · rw [← Matrix.map_mul, hG, Matrix.map_mul]

end FloerTheory.InfinityTriangle
