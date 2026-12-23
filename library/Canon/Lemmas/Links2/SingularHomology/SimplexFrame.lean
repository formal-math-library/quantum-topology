/-
The class of an affine simplex in the local homology at an interior point depends only on the
orientation of its edge vectors.
-/
import Canon.Lemmas.Links2.SingularHomology.SimplexClass
import Canon.Lemmas.Matrix.DetPosConnected
import Mathlib.LinearAlgebra.Orientation

/-!
# The class of an affine simplex and the orientation of its frame

Let `F` be a real normed space of dimension `n` and `x` a point of it.  An affine `n`-simplex whose
open interior contains `x` has a class in the local homology `H_n(F, F ∖ x; R)`.  It depends only on
the orientation that the edge vectors from the first vertex give to `F`: the simplex may be moved,
and its frame deformed, as long as its boundary avoids `x`.  The two orientations give opposite
classes.

## Main results

* `Published2.PairHomotopy.simplexClass_eq_of_homotopy`: the class does not change along a homotopy
  of the space that keeps the boundary of the simplex off the point.
* `Published2.PairHomotopy.simplexClass_affine_eq_frameSimplex`: simplices with equal edge vectors.
* `Published2.PairHomotopy.simplexClass_frameSimplex_of_orientation_eq`: frames of equal
  orientation.
* `Published2.PairHomotopy.simplexClass_frameSimplex_of_orientation_eq_neg`: frames of opposite
  orientation.
-/

universe u

open CategoryTheory TopCat AlgebraicTopology Module

namespace Published2.PairHomotopy

variable (R : Type u) [CommRing R] {F : Type u} [NormedAddCommGroup F] {n : ℕ}

/-- A homotopy from the identity of `F` that keeps the complement of `K` off the point `x` does not
change the class at `x` of a singular simplex with boundary off `K`. -/
theorem simplexClass_eq_of_homotopy {K : Set F} {x : F} (H : C(F × unitInterval, F))
    (h0 : ∀ p, H (p, 0) = p) (hK : ∀ p ∉ K, ∀ t, H (p, t) ≠ x)
    (s : C(stdSimplex ℝ (Fin (n + 1)), F)) (hs : ∀ t, (∃ i, t i = 0) → s t ∉ K)
    (s' : C(stdSimplex ℝ (Fin (n + 1)), F)) (hs' : ∀ t, s' t = H (s t, 1)) :
    simplexClass R (X := of F) {x}ᶜ s = simplexClass R (X := of F) {x}ᶜ s' := by
  let g (t : unitInterval) : of (Kᶜ : Set F) ⟶ of ({x}ᶜ : Set F) :=
    ofHom ⟨fun p => ⟨H (p.1, t), hK p.1 p.2 t⟩, by fun_prop⟩
  let f (t : unitInterval) : of F ⟶ of F := ofHom ⟨fun p => H (p, t), by fun_prop⟩
  have h := map_eq_of_homotopy R (X := of F) (Y := of F) (A := Kᶜ) (B := {x}ᶜ) (f₀ := f 0)
    (f₁ := f 1) (g₀ := g 0) (g₁ := g 1) rfl rfl H (fun _ => rfl) (fun _ => rfl)
    (fun p hp t => hK p hp t) n
  have e (t : unitInterval) (s' : C(stdSimplex ℝ (Fin (n + 1)), F)) (hs' : ∀ z, s' z = H (s z, t)) :=
    map_simplexClass R (X := of F) (Y := of F) (A := Kᶜ) (B := {x}ᶜ)
      (Arrow.homMk (g t) (f t) rfl) (f t) rfl hs (s' := s') hs'
  rw [← e 0 s fun z => (h0 _).symm, ← e 1 s' hs']
  exact congrArg (fun k => k.hom (simplexClass R (X := of F) Kᶜ s)) h

variable [NormedSpace ℝ F]

/-- The barycentre of a simplex spanned by a basis lies in its open interior. -/
theorem mem_openSimplex_frameSimplex (b : Basis (Fin n) ℝ F) (x : F) :
    x ∈ openSimplex (frameSimplex b x) := by
  obtain ⟨t, ht, h⟩ := exists_pos_affine_frameSimplex_eq b (p := x) (q := x) fun i => by
    rw [sub_self, map_zero, Finsupp.zero_apply, abs_zero]
    positivity
  exact ⟨t, ht, h⟩

/-- The boundary of the simplex around `x` spanned by a basis avoids `x`. -/
theorem affine_frameSimplex_ne (b : Basis (Fin n) ℝ F) (x : F) {t : stdSimplex ℝ (Fin (n + 1))}
    (ht : ∃ i, t i = 0) : SingularSimplex.affine (frameSimplex b x) t ≠ x := fun h => by
  have h1 := affine_notMem_openSimplex (frameSimplex b x) b
    (fun i => (frameSimplex_succ_sub_zero b x i).symm) ht
  rw [h] at h1
  exact h1 (mem_openSimplex_frameSimplex b x)

/-- The class at `x` of an affine simplex with `x` in its open interior depends only on its edge
vectors from the first vertex. -/
theorem simplexClass_affine_eq_frameSimplex (a : Fin (n + 1) → F) (b : Basis (Fin n) ℝ F)
    (hb : ∀ i, b i = a i.succ - a 0) {x : F} (hx : x ∈ openSimplex a) :
    simplexClass R (X := of F) {x}ᶜ (SingularSimplex.affine a) =
      simplexClass R (X := of F) {x}ᶜ (SingularSimplex.affine (frameSimplex b x)) := by
  let v : F := frameSimplex b x 0 - a 0
  have hv : ∀ t, SingularSimplex.affine (frameSimplex b x) t = SingularSimplex.affine a t + v :=
    fun t => by
      rw [affine_eq_add_sum, affine_eq_add_sum]
      simp only [frameSimplex_succ_sub_zero, ← hb, v]
      abel
  have hxv : x - v ∈ openSimplex a := by
    obtain ⟨t, ht, h⟩ := mem_openSimplex_frameSimplex b x
    exact ⟨t, ht, eq_sub_of_add_eq ((hv t).symm.trans h)⟩
  refine simplexClass_eq_of_homotopy R (K := openSimplex a)
    ⟨fun z => z.1 + (z.2 : ℝ) • v, by fun_prop⟩ (fun p => by simp) (fun p hp t h => hp ?_) _
    (fun t ht => affine_notMem_openSimplex a b hb ht) _ fun t => by simpa using hv t
  have h1 := convex_openSimplex a b hb hx hxv (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)
  convert h1 using 1
  rw [eq_sub_of_add_eq (show p + (t : ℝ) • v = x from h)]
  module

/-- Two bases of the same orientation span simplices around `x` of the same class at `x`. -/
theorem simplexClass_frameSimplex_of_orientation_eq (b b' : Basis (Fin n) ℝ F)
    (h : b.orientation = b'.orientation) (x : F) :
    simplexClass R (X := of F) {x}ᶜ (SingularSimplex.affine (frameSimplex b x)) =
      simplexClass R (X := of F) {x}ᶜ (SingularSimplex.affine (frameSimplex b' x)) := by
  have : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  have hdet : b.toMatrix b' ∈ Matrix.DetPos (Fin n) :=
    (b.orientation_eq_iff_det_pos b').1 h
  obtain ⟨γ, hγ⟩ := Matrix.joinedIn_detPos_one hdet
  have hL : ∀ M : Matrix (Fin n) (Fin n) ℝ, 0 < M.det → ∀ p, Matrix.toLin b b M p = 0 → p = 0 :=
    fun M hM p hp => (Matrix.toLinearEquiv b M (isUnit_iff_ne_zero.2 hM.ne')).map_eq_zero_iff.1 hp
  have hc : ∀ i, Continuous fun p : F => b.repr p i := fun i =>
    (b.coord i).continuous_of_finiteDimensional
  let H : C(F × unitInterval, F) :=
    ⟨fun z => x + Matrix.toLin b b (γ (unitInterval.symm z.2)) (z.1 - x), by
      simp only [Matrix.toLin_apply, Matrix.mulVec, dotProduct]
      fun_prop⟩
  refine simplexClass_eq_of_homotopy R (K := {x}) H (fun p => ?_) (fun p hp t ht => hp ?_) _
    (fun t ht => ?_) _ fun t => ?_
  · simp [H]
  · exact sub_eq_zero.1 (hL _ (hγ _) _ (add_eq_left.1 ht))
  · exact affine_frameSimplex_ne b x ht
  · rw [affine_frameSimplex, affine_frameSimplex]
    simp [H, Matrix.toLin_self]

/-- Two bases of opposite orientations span simplices around `x` of opposite classes at `x`. -/
theorem simplexClass_frameSimplex_of_orientation_eq_neg (b b' : Basis (Fin (n + 1)) ℝ F)
    (h : b'.orientation = -b.orientation) (x : F) :
    simplexClass R (X := of F) {x}ᶜ (SingularSimplex.affine (frameSimplex b' x)) =
      -simplexClass R (X := of F) {x}ᶜ (SingularSimplex.affine (frameSimplex b x)) := by
  have : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  let a : Fin (n + 2) → F := frameSimplex b x ∘ Equiv.swap 0 1
  let e (i : Fin (n + 1)) : F := a i.succ - a 0
  have he0 : e 0 = -b 0 := by
    rw [← frameSimplex_succ_sub_zero b x 0]
    simp [e, a]
  have he : ∀ i : Fin n, e i.succ = b i.succ - b 0 := fun i => by
    rw [← frameSimplex_succ_sub_zero b x i.succ, ← frameSimplex_succ_sub_zero b x 0]
    have h1 : Equiv.swap (0 : Fin (n + 2)) 1 i.succ.succ = i.succ.succ :=
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simp [Fin.ext_iff])
    simp [e, a, h1]
  have hdet : b.det e = -1 := by
    rw [Basis.det_apply, Matrix.det_of_isUpperTriangular, Fin.prod_univ_succ]
    · simp [Basis.toMatrix_apply, he0, he]
    · intro i j hij
      have h0 : i ≠ 0 := (Fin.zero_le j |>.trans_lt hij).ne'
      rw [Basis.toMatrix_apply]
      induction j using Fin.cases with
      | zero => simp [he0, h0.symm]
      | succ j => simp [he, h0.symm, (show j.succ < i from hij).ne]
  have hu := b.is_basis_iff_det.2 (hdet ▸ isUnit_one.neg : IsUnit (b.det e))
  let c : Basis (Fin (n + 1)) ℝ F := Basis.mk hu.1 hu.2.ge
  have hc : ∀ i, c i = a i.succ - a 0 := Basis.mk_apply _ _
  have hbc : b'.orientation = c.orientation := by
    refine (b.orientation_eq_or_eq_neg c.orientation).elim (fun h1 => ?_) fun h1 => h.trans h1.symm
    have h2 := (b.orientation_eq_iff_det_pos c).1 h1.symm
    rw [show ⇑c = e from funext hc, hdet] at h2
    linarith
  have hx : x ∈ openSimplex a := by
    obtain ⟨t, ht, h⟩ := mem_openSimplex_frameSimplex b x
    refine ⟨⟨fun k => t (Equiv.swap 0 1 k), fun k => t.2.1 _, ?_⟩, fun k => ht _, ?_⟩
    · exact (Equiv.sum_comp (Equiv.swap 0 1) t).trans (stdSimplex.sum_eq_one t)
    · rw [SingularSimplex.affine_apply] at h ⊢
      exact (Equiv.sum_comp (Equiv.swap 0 1) fun k => t k • frameSimplex b x k).trans h
  rw [simplexClass_frameSimplex_of_orientation_eq R b' c hbc,
    ← simplexClass_affine_eq_frameSimplex R a c hc hx]
  exact simplexClass_affine_swap R _ b (fun i => (frameSimplex_succ_sub_zero b x i).symm)
    (Set.singleton_subset_iff.2 (mem_openSimplex_frameSimplex b x))

end Published2.PairHomotopy
