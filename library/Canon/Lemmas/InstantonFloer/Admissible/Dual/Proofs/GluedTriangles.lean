/-
The closed surface that is glued from triangles whose sides are matched in pairs.
-/
import Canon.Lemmas.Combinatorics.FlagSurface
import Canon.Lemmas.Links5.Proofs.FlagChain
import Canon.Lemmas.SingularHomology.SmallChainMap

/-!
# Closed surfaces glued from triangles

Let the sides of finitely many triangles be matched in pairs.  A flag is a triangle with a side and
an end of this side, and the barycentric subdivision has one small triangle for each flag.  So the
triangles are glued to the space of a closed surface given by flags, and maps of the triangles to a
space that agree on matched sides are a map of the surface.

## Main definitions

* `GluedTriangles.gluedMap`: the map of the glued surface given by maps of the triangles.

## Main results

* `GluedTriangles.isFlagSurface`: the flags are those of a closed surface.
* `GluedTriangles.exists_push_gluedMap_eq`: the image of the sum of the small triangles is the
  barycentric subdivision of the sum of the given maps, up to an even chain.
-/

open Finsupp FlagSurface Links5 SingularSubdivision TupleComplex

noncomputable section

namespace GluedTriangles

/-- The other side of a triangle at an end of a side, with this end. -/
def cornerSwap : Equiv.Perm (Fin 3 × Fin 2) :=
  Function.Involutive.toPerm
    (fun x => ![![(2, 1), (1, 1)], ![(2, 0), (0, 1)], ![(1, 0), (0, 0)]] x.1 x.2) fun x => by
      revert x
      decide

/-- The two sides have the same end. -/
theorem succAbove_cornerSwap : ∀ x : Fin 3 × Fin 2,
    (cornerSwap x).1.succAbove (cornerSwap x).2 = x.1.succAbove x.2 := by decide

variable {ι : Type} {p : ι × Fin 3 → ι × Fin 3} (hp : ∀ a, p (p a) = a)

/-- The flag across the side, with the corresponding end. -/
def across : Equiv.Perm (ι × Fin 3 × Fin 2) :=
  Function.Involutive.toPerm (fun x => ((p (x.1, x.2.1)).1, (p (x.1, x.2.1)).2, x.2.2)) fun x => by
    dsimp only
    rw [Prod.mk.eta, hp]

/-- The flag of the other side at the same corner. -/
def turn : Equiv.Perm (ι × Fin 3 × Fin 2) := (Equiv.refl ι).prodCongr cornerSwap

/-- The flag of the other end of the side. -/
def reverse : Equiv.Perm (ι × Fin 3 × Fin 2) :=
  (Equiv.refl ι).prodCongr ((Equiv.refl _).prodCongr Fin.revPerm)

/-- **The flags of the glued triangles are those of a closed surface**, if no side is matched with
itself. -/
theorem isFlagSurface (hne : ∀ a, p a ≠ a) :
    IsFlagSurface (across hp) (turn (ι := ι)) (reverse (ι := ι)) := by
  have h1 : ∀ a : Fin 2, a.rev ≠ a := by decide
  have h2 : ∀ x, cornerSwap x ≠ x := by decide
  exact {
    invol₀ := fun x => (Function.Involutive.toPerm_involutive _) x
    invol₁ := fun x => Prod.ext rfl (Equiv.symm_apply_apply cornerSwap x.2)
    invol₂ := fun x => Prod.ext rfl (Prod.ext rfl (Fin.rev_rev _))
    ne₀ := fun x h => hne (x.1, x.2.1)
      (Prod.ext (congrArg (fun x => x.1) h) (congrArg (fun x => x.2.1) h))
    ne₁ := fun x h => h2 x.2 (congrArg Prod.snd h)
    ne₂ := fun x h => h1 x.2.2 (congrArg (fun x => x.2.2) h)
    comm := fun x => rfl
    ne₀₂ := fun x h => h1 x.2.2 (congrArg (fun x => x.2.2) h).symm }

/-- The corners of the small triangle of a flag: the centres of the triangle and of the side, and
the end of the side. -/
def corner (x : Fin 3 × Fin 2) : Fin 3 → Splx 2 :=
  ![bary 2 (vertices 2), bary 1 (vertices 2 ∘ x.1.succAbove), vertices 2 (x.1.succAbove x.2)]

/-- On the common side of two small triangles at one corner their maps agree. -/
theorem affine_corner_swap (x : Fin 3 × Fin 2) {z : Splx 2} (hz : z 1 = 0) :
    affine (corner (cornerSwap x)) z = affine (corner x) z := by
  ext l
  rw [affine_apply, affine_apply, Fin.sum_univ_three, Fin.sum_univ_three, hz]
  simp only [corner, Matrix.cons_val, succAbove_cornerSwap, zero_mul]

/-- On the common side of two small triangles at one side their maps agree. -/
theorem affine_corner_rev (j : Fin 3) (a : Fin 2) {z : Splx 2} (hz : z 2 = 0) :
    affine (corner (j, a.rev)) z = affine (corner (j, a)) z := by
  ext l
  rw [affine_apply, affine_apply, Fin.sum_univ_three, Fin.sum_univ_three, hz]
  simp only [corner, Matrix.cons_val, zero_mul]

/-- The outer side of a small triangle is half of a side of the triangle, the same half for all
sides. -/
theorem exists_affine_corner_eq (a : Fin 2) {z : Splx 2} (hz : z 0 = 0) :
    ∃ t : Splx 1, ∀ j : Fin 3, affine (corner (j, a)) z = face 1 j t := by
  obtain ⟨u, rfl⟩ : ∃ u, face 1 0 u = z := by
    refine ⟨⟨![z 1, z 2], fun i => ?_, ?_⟩, ?_⟩
    · fin_cases i
      exacts [z.2.1 1, z.2.1 2]
    · have h := z.2.2
      rw [Fin.sum_univ_three] at h
      rw [Fin.sum_univ_two]
      have hz' : z.1 0 = 0 := hz
      exact (by linarith : z.1 1 + z.1 2 = 1)
    · ext l
      change stdSimplex.map _ _ l = _
      rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      rw [Finset.sum_filter, Fin.sum_univ_two]
      fin_cases l
      · simp [hz]
      · simp only [Nat.reduceAdd, Fin.isValue, Fin.zero_succAbove, Fin.succ_zero_eq_one, Fin.mk_one,
          ↓reduceIte, Fin.succ_one_eq_two, Fin.reduceEq, add_zero]
        rfl
      · simp only [Nat.reduceAdd, Fin.isValue, Fin.zero_succAbove, Fin.succ_zero_eq_one,
          Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte, Fin.succ_one_eq_two, zero_add]
        rfl
  refine ⟨affine ![bary 1 (vertices 1), vertices 1 a] u, fun j => ?_⟩
  have h1 := DFunLike.congr_fun (affine_comp_face (corner (j, a)) 0) u
  have h2 : (face 1 j) (affine ![bary 1 (vertices 1), vertices 1 a] u) =
      affine (face 1 j ∘ ![bary 1 (vertices 1), vertices 1 a]) u := by
    rw [face_eq_affine, affine_affine]
    rfl
  refine h1.trans (Eq.trans ?_ h2.symm)
  congr 2
  funext i
  fin_cases i
  · show bary 1 (vertices 2 ∘ j.succAbove) = face 1 j (bary 1 (vertices 1))
    rw [face_eq_affine, affine_bary]
    congr 1
    funext m
    exact (affine_vertex _ m).symm
  · show vertices 2 (j.succAbove a) = face 1 j (vertices 1 a)
    rw [face_eq_affine]
    exact (affine_vertex (vertices 2 ∘ j.succAbove) a).symm

/-- The barycentric subdivision of the triangle consists of the small triangles, up to an even
chain. -/
theorem exists_sd_vertices_eq : ∃ d : Chain (Splx 2) 3,
    sd bary 3 (single (vertices 2) 1) = ∑ x, single (corner x) 1 + (2 : ℤ) • d := by
  have h1 : sd bary 3 (single (vertices 2) 1) = ∑ x : Fin 3 × Fin 2,
      ((-1 : ℤ) ^ (x.1 : ℕ) * (-1) ^ (x.2.rev : ℕ)) • single (corner x) 1 := by
    rw [Fintype.sum_prod_type, sd_single, bdry_single, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 : ∀ v : Fin 1 → Splx 2, sd bary 1 (single v 1) = single v 1 := fun v => by
      rw [sd_single, bdry_single, Fin.sum_univ_one]
      simp only [Fin.val_zero, pow_zero, one_smul]
      rw [sd_zero, LinearMap.id_apply, cone_single]
      congr 1
      funext i
      rw [Fin.eq_zero i]
      ext l
      simp [bary_apply]
    rw [map_smul, map_smul, sd_single, bdry_single, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [map_add, map_smul, h2, cone_single]
    have h3 : ∀ a : Fin 2, (Fin.cons (bary 2 (vertices 2)) (Fin.cons (bary 1
        (vertices 2 ∘ j.succAbove)) ((vertices 2 ∘ j.succAbove) ∘ Fin.succAbove a.rev)) :
          Fin 3 → Splx 2) = corner (j, a) := fun a => by
      funext i
      fin_cases a <;> fin_cases i <;> rfl
    rw [← h3 0, ← h3 1, smul_add, smul_smul, smul_smul, add_comm]
    rfl
  refine ⟨∑ x : Fin 3 × Fin 2, (((-1 : ℤ) ^ (x.1 : ℕ) * (-1) ^ (x.2.rev : ℕ) - 1) / 2) •
    single (corner x) 1, ?_⟩
  rw [h1, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  nth_rw 2 [← one_smul ℤ (single (corner x) (1 : ℤ))]
  rw [smul_smul, ← add_smul]
  congr 1
  rcases neg_one_pow_eq_or ℤ (x.1 : ℕ) with h | h <;>
    rcases neg_one_pow_eq_or ℤ (x.2.rev : ℕ) with h' | h' <;> rw [h, h'] <;> rfl

section Map

variable {X : Type*} [TopologicalSpace X] {σ : ι → C(Splx 2, X)}
  (hσ : ∀ a, (σ (p a).1).comp (face 1 (p a).2) = (σ a.1).comp (face 1 a.2))

/-- The map of the glued surface that is given on the triangles. -/
def gluedMap : C(FlagSpace ![across hp, turn, reverse], X) where
  toFun := FlagSpace.lift (F := fun x z => σ x.1 (affine (corner x.2) z)) fun i x z hz => by
    obtain ⟨k, j, a⟩ := x
    fin_cases i
    · obtain ⟨t, ht⟩ := exists_affine_corner_eq a hz
      have h := DFunLike.congr_fun (hσ (k, j)) t
      show σ (p (k, j)).1 (affine (corner ((p (k, j)).2, a)) z) = σ k (affine (corner (j, a)) z)
      rw [ht, ht]
      exact h
    · exact congrArg (σ k) (affine_corner_swap (j, a) hz)
    · exact congrArg (σ k) (affine_corner_rev j a hz)
  continuous_toFun := FlagSpace.continuous_iff.2 fun x =>
    (σ x.1).continuous.comp (affine (corner x.2)).continuous

/-- The image of the sum of the small triangles is the barycentric subdivision of the sum of the
given triangles, up to an even chain. -/
theorem exists_push_gluedMap_eq [Fintype ι] : ∃ d : SChain X 2,
    push (gluedMap hp hσ) 2 (∑ x, single (FlagSpace.simplex _ x) 1) =
      Sd X 2 (∑ k, single (σ k) 1) + (2 : ℤ) • d := by
  obtain ⟨d, hd⟩ := exists_sd_vertices_eq
  refine ⟨-∑ k, real (σ k) 2 d, ?_⟩
  rw [map_sum, map_sum, Fintype.sum_prod_type, smul_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Sd_single, hd, map_add, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [push_single, real_single]
  rfl

end Map

end GluedTriangles
