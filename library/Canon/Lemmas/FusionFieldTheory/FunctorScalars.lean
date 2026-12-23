/-
Functors of preadditive categories that need not be additive, on scalars.
-/
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Functors that are not assumed additive, on scalars

* `CategoryTheory.Functor.eq_id_of_map_eq_id_of_split`: a functor that keeps `0` and sends the
  double of an object with a division ring of endomorphisms to the double of an object with
  commuting endomorphisms is injective on its automorphisms.
-/

open CategoryTheory

namespace CategoryTheory.Functor

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]

/-- Let `S` be the double of `o` and let `G.obj S` be split into two copies of `G.obj o`, whose
endomorphisms commute. If the functor `G` keeps the zero endomorphism of `o`, an automorphism of
`o` with image the identity is the identity, when every nonzero endomorphism of `o` is invertible:
its diagonal action on `S` is trivial on the image, and so is its commutator with a transvection,
which would make the transvections trivial. -/
theorem eq_id_of_map_eq_id_of_split (G : C ⥤ D) {o S : C} {i : Fin 2 → (o ⟶ S)}
    {p : Fin 2 → (S ⟶ o)} (hp : ∀ a b, i a ≫ p b = if a = b then 𝟙 o else 0)
    {j : Fin 2 → (G.obj o ⟶ G.obj S)} {r : Fin 2 → (G.obj S ⟶ G.obj o)}
    (hr : ∀ a b, j a ≫ r b = if a = b then 𝟙 _ else 0) (htot : r 0 ≫ j 0 + r 1 ≫ j 1 = 𝟙 _)
    (h0 : G.map (0 : o ⟶ o) = 0) (hne : 𝟙 (G.obj o) ≠ 0)
    (hcomm : ∀ a b : G.obj o ⟶ G.obj o, a ≫ b = b ≫ a)
    (hdiv : ∀ a : o ⟶ o, a ≠ 0 → IsIso a) {c : o ⟶ o} [IsIso c] (hc : G.map c = 𝟙 _) :
    c = 𝟙 o := by
  -- the images of the two inclusions and projections still exhaust `G.obj S`
  let _ : CommRing (End (G.obj o)) :=
    { (inferInstance : Ring (End (G.obj o))) with mul_comm := fun a b => hcomm b a }
  let M : Matrix (Fin 2) (Fin 2) (End (G.obj o)) := fun a b => G.map (i a) ≫ r b
  let N : Matrix (Fin 2) (Fin 2) (End (G.obj o)) := fun b a => j b ≫ G.map (p a)
  have hMN : M * N = 1 := by
    ext a a'
    have hsum : G.map (i a) ≫ r 0 ≫ j 0 ≫ G.map (p a') + G.map (i a) ≫ r 1 ≫ j 1 ≫ G.map (p a') =
        G.map (i a ≫ p a') := by
      simp only [← Preadditive.comp_add, ← Category.assoc (r _), ← Preadditive.add_comp, htot,
        Category.id_comp, G.map_comp]
    rw [Matrix.mul_apply, Fin.sum_univ_two, mul_comm (M a 0), mul_comm (M a 1)]
    simp only [M, N, End.mul_def, Category.assoc, hsum, hp, Matrix.one_apply]
    split_ifs
    · exact G.map_id o
    · exact h0
  have hNM : N * M = 1 := mul_eq_one_comm.1 hMN
  have he : G.map (p 0) ≫ G.map (i 0) + G.map (p 1) ≫ G.map (i 1) = 𝟙 (G.obj S) := by
    have hjr : ∀ b b', j b ≫ (G.map (p 0) ≫ G.map (i 0) + G.map (p 1) ≫ G.map (i 1)) ≫ r b' =
        j b ≫ r b' := fun b b' => by
      have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) (End (G.obj o)) => X b b') hNM
      simp only [Matrix.mul_apply, Fin.sum_univ_two, mul_comm (N b 0), mul_comm (N b 1)] at h
      simp only [M, N, End.mul_def, Category.assoc, Matrix.one_apply] at h
      simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, hr]
      exact h
    revert hjr
    generalize G.map (p 0) ≫ G.map (i 0) + G.map (p 1) ≫ G.map (i 1) = X
    intro hjr
    calc X = (r 0 ≫ j 0 + r 1 ≫ j 1) ≫ X ≫ (r 0 ≫ j 0 + r 1 ≫ j 1) := by
          rw [htot, Category.id_comp, Category.comp_id]
      _ = (r 0 ≫ j 0 + r 1 ≫ j 1) ≫ (r 0 ≫ j 0 + r 1 ≫ j 1) := by
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
            reassoc_of% hjr]
      _ = 𝟙 _ := by rw [htot, Category.id_comp]
  -- so the diagonal automorphism by `c` and `1` goes to the identity
  let d : (S ⟶ S) := 𝟙 S + p 0 ≫ (c - 𝟙 o) ≫ i 0
  let d' : (S ⟶ S) := 𝟙 S + p 0 ≫ (CategoryTheory.inv c - 𝟙 o) ≫ i 0
  let u : (o ⟶ o) → (S ⟶ S) := fun y => 𝟙 S + p 0 ≫ y ≫ i 1
  have p00 : i 0 ≫ p 0 = 𝟙 o := by simp [hp]
  have p10 : i 1 ≫ p 0 = 0 := by simp [hp]
  have p01 : i 0 ≫ p 1 = 0 := by simp [hp]
  have p11 : i 1 ≫ p 1 = 𝟙 o := by simp [hp]
  have hd0 : i 0 ≫ d = c ≫ i 0 := by simp [d, reassoc_of% p00]
  have hd1 : i 1 ≫ d = i 1 := by simp [d, reassoc_of% p10]
  have hd : G.map d = 𝟙 _ := by
    rw [← Category.id_comp (G.map d), ← he]
    simp only [Preadditive.add_comp, Category.assoc, ← G.map_comp, hd0, hd1]
    simp only [G.map_comp, hc, Category.id_comp]
  have hdd : d ≫ d' = 𝟙 S := by
    simp [d, d', reassoc_of% p00]
    abel
  have hconj : ∀ y, d ≫ u y ≫ d' = u (c ≫ y) := fun y => by
    simp [d, d', u, reassoc_of% p00, reassoc_of% p10]
    abel
  have hadd : ∀ a b, u a ≫ u b = u (a + b) := fun a b => by
    simp [u, reassoc_of% p10]
    abel
  have hd' : G.map d' = 𝟙 _ :=
    calc G.map d' = G.map d ≫ G.map d' := by rw [hd, Category.id_comp]
      _ = 𝟙 _ := by rw [← G.map_comp, hdd, G.map_id]
  have hu : ∀ y, G.map (u (c ≫ y)) = G.map (u y) := fun y => by
    simp [← hconj, hd, hd']
  have hu1 : ∀ y, G.map (u (c ≫ y - y)) = 𝟙 _ := fun y => by
    rw [sub_eq_add_neg, ← hadd, G.map_comp, hu, ← G.map_comp, hadd, add_neg_cancel]
    simp [u]
  by_contra hne'
  have := hdiv (c - 𝟙 o) (sub_ne_zero.2 hne')
  have h1 := hu1 (CategoryTheory.inv (c - 𝟙 o))
  rw [show c ≫ CategoryTheory.inv (c - 𝟙 o) - CategoryTheory.inv (c - 𝟙 o) = 𝟙 o by
    have := IsIso.hom_inv_id (c - 𝟙 o)
    rwa [Preadditive.sub_comp, Category.id_comp] at this] at h1
  refine hne ?_
  calc 𝟙 (G.obj o) = G.map (i 0 ≫ u (𝟙 o) ≫ p 1) := by
        rw [← G.map_id]
        exact congrArg G.map (by simp [u, p00, p01, p11])
    _ = G.map (i 0 ≫ p 1) := by rw [G.map_comp, G.map_comp, h1, Category.id_comp, ← G.map_comp]
    _ = 0 := by rw [p01, h0]

end CategoryTheory.Functor
