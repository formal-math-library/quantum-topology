import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Mathlib.Data.Finset.Image
import Mathlib.Order.ULift

/-!
# The cube of subsets of a finite set

The nerve of the inclusion order on the subsets of `Fin k` is the `k`-th power of `Δ[1]`; its
simplices are the chains of subsets.  We single out the subcomplexes of the chains whose top
misses one of a given set of elements or whose bottom contains one of another given set, and we
split off the last coordinate.

## Main definitions

* `InfinityCat.subsetCube k`: the nerve of the subsets of `Fin k`.
* `InfinityCat.subsetCube.faces U L`: chains whose top misses an element of `U` or whose bottom
  contains an element of `L`.
* `InfinityCat.subsetCube.boundary k`, `InfinityCat.subsetCube.boxZero k`,
  `InfinityCat.subsetCube.boxOne k`: all faces, and all faces but the one opposite to the end
  `0`, respectively `1`, of the last coordinate.
* `InfinityCat.subsetCube.succIso k`: the cube of `Fin (k + 1)` is the cube of `Fin k` times
  `Δ[1]`, the last coordinate being the membership of the last element.

## Main results

* `InfinityCat.subsetCube.boxZero_eq_preimage`, `InfinityCat.subsetCube.boxOne_eq_preimage`,
  `InfinityCat.subsetCube.boundary_succ_eq_preimage`: these subcomplexes are unions of products
  of a boundary and an end of the interval.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

/-- The cube whose simplices are the chains of subsets of `Fin k`. -/
abbrev subsetCube (k : ℕ) : SSet.{u} :=
  nerve (ULift.{u} (Finset (Fin k)))

namespace subsetCube

variable {k : ℕ} {n : SimplexCategoryᵒᵖ}

/-- The subset at a place of a chain. -/
def chain (x : (subsetCube.{u} k).obj n) (j : Fin (n.unop.len + 1)) : Finset (Fin k) :=
  (x.obj j).down

lemma chain_mono (x : (subsetCube.{u} k).obj n) : Monotone (chain x) :=
  fun _ _ h ↦ (leOfHom (x.map (homOfLE h)) :)

/-- The simplex given by a chain of subsets. -/
def mk (f : Fin (n.unop.len + 1) → Finset (Fin k)) (hf : Monotone f) :
    (subsetCube.{u} k).obj n :=
  Monotone.functor (f := fun j ↦ ULift.up (f j)) fun _ _ h ↦ hf h

@[simp]
lemma chain_mk (f : Fin (n.unop.len + 1) → Finset (Fin k)) (hf : Monotone f)
    (j : Fin (n.unop.len + 1)) : chain (mk.{u} f hf) j = f j :=
  rfl

lemma ext {x y : (subsetCube.{u} k).obj n} (h : ∀ j, chain x j = chain y j) : x = y :=
  nerve.ext_of_isThin (funext fun j ↦ ULift.ext _ _ (h j))

lemma chain_map {m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (x : (subsetCube.{u} k).obj n)
    (j : Fin (m.unop.len + 1)) :
    chain ((subsetCube.{u} k).map f x) j = chain x (f.unop.toOrderHom j) :=
  rfl

/-- The chains whose top misses an element of `U` or whose bottom contains an element of `L`. -/
def faces (k : ℕ) (U L : Finset (Fin k)) : (subsetCube.{u} k).Subcomplex where
  obj n := {x | (∃ c ∈ U, c ∉ chain x (Fin.last _)) ∨ ∃ c ∈ L, c ∈ chain x 0}
  map {n m} f x hx := by
    rcases hx with ⟨c, hc, h⟩ | ⟨c, hc, h⟩
    · exact Or.inl ⟨c, hc, fun h' ↦ h (chain_mono x (Fin.le_last _) h')⟩
    · exact Or.inr ⟨c, hc, chain_mono x (Fin.zero_le _) h⟩

lemma mem_faces_iff {U L : Finset (Fin k)} {x : (subsetCube.{u} k).obj n} :
    x ∈ (faces k U L).obj n ↔
      (∃ c ∈ U, c ∉ chain x (Fin.last _)) ∨ ∃ c ∈ L, c ∈ chain x 0 :=
  Iff.rfl

lemma faces_sup (U L U' L' : Finset (Fin k)) :
    faces.{u} k U L ⊔ faces k U' L' = faces k (U ∪ U') (L ∪ L') := by
  ext n x
  change _ ∨ _ ↔ _
  simp only [mem_faces_iff, Finset.mem_union, or_and_right, exists_or]
  exact or_or_or_comm

lemma faces_mono {U L U' L' : Finset (Fin k)} (hU : U ⊆ U') (hL : L ⊆ L') :
    faces.{u} k U L ≤ faces k U' L' := fun n x ↦ by
  rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
  · exact Or.inl ⟨c, hU hc, h⟩
  · exact Or.inr ⟨c, hL hc, h⟩

/-- The boundary of the cube: the top of the chain is not everything or its bottom is not
empty. -/
abbrev boundary (k : ℕ) : (subsetCube.{u} k).Subcomplex :=
  faces k Finset.univ Finset.univ

lemma mem_boundary_iff {x : (subsetCube.{u} k).obj n} :
    x ∈ (boundary k).obj n ↔
      chain x (Fin.last _) ≠ Finset.univ ∨ (chain x 0).Nonempty := by
  simp [mem_faces_iff, Finset.eq_univ_iff_forall, Finset.Nonempty]

/-- The elements of `Fin (k + 1)` other than the last one. -/
abbrev init (k : ℕ) : Finset (Fin (k + 1)) :=
  Finset.univ.map Fin.castSuccEmb

lemma mem_init_iff {c : Fin (k + 1)} : c ∈ init k ↔ c ≠ Fin.last k := by
  simp [init, Fin.exists_castSucc_eq]

/-- All faces of the cube but the one on which the last element belongs to every term. -/
abbrev boxZero (k : ℕ) : (subsetCube.{u} (k + 1)).Subcomplex :=
  faces (k + 1) Finset.univ (init k)

/-- All faces of the cube but the one on which the last element belongs to no term. -/
abbrev boxOne (k : ℕ) : (subsetCube.{u} (k + 1)).Subcomplex :=
  faces (k + 1) (init k) Finset.univ

lemma mem_boxZero_iff {x : (subsetCube.{u} (k + 1)).obj n} :
    x ∈ (boxZero k).obj n ↔ chain x (Fin.last _) ≠ Finset.univ ∨
      ∃ c, c ≠ Fin.last k ∧ c ∈ chain x 0 := by
  simp only [mem_faces_iff, mem_init_iff, Finset.mem_univ, true_and, Ne,
    Finset.eq_univ_iff_forall, not_forall]

lemma mem_boxOne_iff {x : (subsetCube.{u} (k + 1)).obj n} :
    x ∈ (boxOne k).obj n ↔ (∃ c, c ≠ Fin.last k ∧ c ∉ chain x (Fin.last _)) ∨
      (chain x 0).Nonempty := by
  simp only [mem_faces_iff, mem_init_iff, Finset.mem_univ, true_and, Finset.Nonempty]

lemma boxZero_sup_boxOne (k : ℕ) : boxZero.{u} k ⊔ boxOne k = boundary (k + 1) := by
  rw [faces_sup]
  congr 1 <;> ext c <;> simp

/-! ### The last coordinate -/

/-- The subset of `Fin k` traced by a subset of `Fin (k + 1)`. -/
def restrict (I : Finset (Fin (k + 1))) : Finset (Fin k) :=
  Finset.univ.filter fun c ↦ c.castSucc ∈ I

/-- The subset of `Fin (k + 1)` with given trace and given membership of the last element. -/
def extend (J : Finset (Fin k)) (b : Fin 2) : Finset (Fin (k + 1)) :=
  J.map Fin.castSuccEmb ∪ if b = 1 then {Fin.last k} else ∅

@[simp]
lemma mem_restrict {I : Finset (Fin (k + 1))} {c : Fin k} :
    c ∈ restrict I ↔ c.castSucc ∈ I := by
  simp [restrict]

@[simp]
lemma castSucc_mem_extend {J : Finset (Fin k)} {b : Fin 2} {c : Fin k} :
    c.castSucc ∈ extend J b ↔ c ∈ J := by
  fin_cases b <;> simp [extend, Fin.castSucc_ne_last]

@[simp]
lemma last_mem_extend {J : Finset (Fin k)} {b : Fin 2} :
    Fin.last k ∈ extend J b ↔ b = 1 := by
  fin_cases b <;> simp [extend, Fin.castSucc_ne_last]

lemma extend_mono {J J' : Finset (Fin k)} {b b' : Fin 2} (hJ : J ⊆ J') (hb : b ≤ b') :
    extend J b ⊆ extend J' b' := by
  intro c
  induction c using Fin.lastCases with
  | last => simp only [last_mem_extend]; intro h; omega
  | cast c => simpa using fun h ↦ hJ h

/-- The membership of the last element. -/
def lastBit (I : Finset (Fin (k + 1))) : Fin 2 :=
  if Fin.last k ∈ I then 1 else 0

lemma lastBit_mono {I I' : Finset (Fin (k + 1))} (h : I ⊆ I') : lastBit I ≤ lastBit I' := by
  unfold lastBit
  split_ifs with h₁ h₂ <;> simp
  exact absurd (h h₁) h₂

@[simp]
lemma lastBit_eq_one_iff {I : Finset (Fin (k + 1))} : lastBit I = 1 ↔ Fin.last k ∈ I := by
  simp [lastBit]

@[simp]
lemma lastBit_eq_zero_iff {I : Finset (Fin (k + 1))} : lastBit I = 0 ↔ Fin.last k ∉ I := by
  simp [lastBit]

/-- The chain of traces and the chain of memberships of the last element. -/
def splitLast (k : ℕ) : subsetCube.{u} (k + 1) ⟶ subsetCube k ⊗ Δ[1] where
  app n := ↾fun x ↦
    (mk (fun j ↦ restrict (chain x j))
        (fun i j h c hc ↦ mem_restrict.2 (chain_mono x h (mem_restrict.1 hc))),
      stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
        ⟨fun j ↦ lastBit (chain x j), fun i j h ↦ lastBit_mono (chain_mono x h)⟩))
  naturality n m f := by
    ext x
    rfl

/-- The chain with given traces and given memberships of the last element. -/
def joinLast (k : ℕ) : subsetCube.{u} k ⊗ Δ[1] ⟶ subsetCube (k + 1) where
  app n := ↾fun y ↦ mk (fun j ↦ extend (chain y.1 j) ((stdSimplex.objEquiv y.2).toOrderHom j))
    (fun i j h ↦ extend_mono (chain_mono y.1 h) ((stdSimplex.objEquiv y.2).toOrderHom.monotone h))
  naturality n m f := by
    ext y
    rfl

/-- The cube of `Fin (k + 1)` is the cube of `Fin k` times the interval. -/
def succIso (k : ℕ) : subsetCube.{u} (k + 1) ≅ subsetCube k ⊗ Δ[1] where
  hom := splitLast k
  inv := joinLast k
  hom_inv_id := by
    apply NatTrans.ext
    funext n
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ext fun j ↦ Finset.ext fun c ↦ ?_
    change c ∈ extend (restrict (chain x j)) (lastBit (chain x j)) ↔ c ∈ chain x j
    induction c using Fin.lastCases <;> simp
  inv_hom_id := by
    apply NatTrans.ext
    funext n
    refine ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ ↦ Prod.ext ?_ ?_
    · refine ext fun j ↦ Finset.ext fun c ↦ ?_
      change c ∈ restrict (extend (chain x j) _) ↔ c ∈ chain x j
      simp
    · apply stdSimplex.objEquiv.injective
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ ?_))
      change lastBit (extend (chain x j) ((stdSimplex.objEquiv t).toOrderHom j)) =
        (stdSimplex.objEquiv t).toOrderHom j
      generalize (stdSimplex.objEquiv t).toOrderHom j = b
      fin_cases b <;> simp

private lemma fin_two_cases : ∀ y : Fin (1 + 1), y = 0 ∨ y = 1 := by decide

private lemma one_notMem_range_iff {m : ℕ} {f : Fin (m + 1) → Fin (1 + 1)} (hf : Monotone f) :
    (1 : Fin (1 + 1)) ∉ Set.range f ↔ f (Fin.last m) = 0 := by
  refine ⟨fun h ↦ (fin_two_cases _).resolve_right fun h' ↦ h ⟨_, h'⟩, fun h ⟨j, hj⟩ ↦ ?_⟩
  have := hf (Fin.le_last j)
  rw [h, hj] at this
  exact absurd this (by decide)

private lemma zero_notMem_range_iff {m : ℕ} {f : Fin (m + 1) → Fin (1 + 1)} (hf : Monotone f) :
    (0 : Fin (1 + 1)) ∉ Set.range f ↔ f 0 = 1 := by
  refine ⟨fun h ↦ (fin_two_cases _).resolve_left fun h' ↦ h ⟨_, h'⟩, fun h ⟨j, hj⟩ ↦ ?_⟩
  have := hf (Fin.zero_le j)
  rw [h, hj] at this
  exact absurd this (by decide)

lemma mem_horn_one_zero_iff {t : (Δ[1] : SSet.{u}).obj n} :
    t ∈ (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj n ↔
      (stdSimplex.objEquiv t).toOrderHom (Fin.last _) = 0 := by
  induction n using Opposite.rec with | _ n =>
  induction n using SimplexCategory.rec with | _ n =>
  rw [mem_horn_iff_notMem_range, ← one_notMem_range_iff (stdSimplex.objEquiv t).toOrderHom.monotone]
  refine ⟨fun ⟨j, hj, h⟩ ↦ ?_, fun h ↦ ⟨1, by decide, h⟩⟩
  obtain rfl : j = 1 := (fin_two_cases j).resolve_left hj
  exact h

lemma mem_horn_one_one_iff {t : (Δ[1] : SSet.{u}).obj n} :
    t ∈ (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).obj n ↔
      (stdSimplex.objEquiv t).toOrderHom 0 = 1 := by
  induction n using Opposite.rec with | _ n =>
  induction n using SimplexCategory.rec with | _ n =>
  rw [mem_horn_iff_notMem_range,
    ← zero_notMem_range_iff (stdSimplex.objEquiv t).toOrderHom.monotone]
  refine ⟨fun ⟨j, hj, h⟩ ↦ ?_, fun h ↦ ⟨0, by decide, h⟩⟩
  obtain rfl : j = 0 := (fin_two_cases j).resolve_right hj
  exact h

lemma mem_boundary_one_iff {t : (Δ[1] : SSet.{u}).obj n} :
    t ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj n ↔
      (stdSimplex.objEquiv t).toOrderHom (Fin.last _) = 0 ∨
        (stdSimplex.objEquiv t).toOrderHom 0 = 1 := by
  induction n using Opposite.rec with | _ n =>
  induction n using SimplexCategory.rec with | _ n =>
  rw [mem_boundary_iff_notMem_range,
    ← one_notMem_range_iff (stdSimplex.objEquiv t).toOrderHom.monotone,
    ← zero_notMem_range_iff (stdSimplex.objEquiv t).toOrderHom.monotone]
  refine ⟨fun ⟨j, h⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ ⟨1, h⟩) fun h ↦ ⟨0, h⟩⟩
  obtain rfl | rfl := fin_two_cases j
  · exact Or.inr h
  · exact Or.inl h

lemma mem_boundary_trace_iff {x : (subsetCube.{u} (k + 1)).obj n} :
    ((splitLast k).app n x).1 ∈ (boundary k).obj n ↔
      (∃ c, c ≠ Fin.last k ∧ c ∉ chain x (Fin.last _)) ∨
        ∃ c, c ≠ Fin.last k ∧ c ∈ chain x 0 := by
  rw [mem_faces_iff]
  change (∃ c ∈ _, c ∉ restrict (chain x _)) ∨ (∃ c ∈ _, c ∈ restrict (chain x 0)) ↔ _
  simp [← Fin.exists_castSucc_eq]

/-- The box open opposite to the end `0` is `∂ × Δ[1] ∪ cube × {0}`. -/
theorem boxZero_eq_preimage (k : ℕ) :
    boxZero.{u} k = ((boundary k).unionProd Λ[1, 0]).preimage (succIso k).hom := by
  ext n x
  refine Iff.trans ?_ (Subcomplex.mem_unionProd_iff _ _ ((splitLast k).app n x)).symm
  rw [mem_horn_one_zero_iff, mem_boundary_trace_iff, mem_boxZero_iff]
  change _ ↔ lastBit (chain x _) = 0 ∨ _
  rw [lastBit_eq_zero_iff, Ne, Finset.eq_univ_iff_forall, not_forall]
  constructor
  · rintro (⟨c, hc⟩ | h)
    · by_cases h : c = Fin.last k
      · exact Or.inl (h ▸ hc)
      · exact Or.inr (Or.inl ⟨c, h, hc⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨c, -, h⟩ | h)
    · exact Or.inl ⟨_, h⟩
    · exact Or.inl ⟨c, h⟩
    · exact Or.inr h

/-- The box open opposite to the end `1` is `∂ × Δ[1] ∪ cube × {1}`. -/
theorem boxOne_eq_preimage (k : ℕ) :
    boxOne.{u} k = ((boundary k).unionProd Λ[1, 1]).preimage (succIso k).hom := by
  ext n x
  refine Iff.trans ?_ (Subcomplex.mem_unionProd_iff _ _ ((splitLast k).app n x)).symm
  rw [mem_horn_one_one_iff, mem_boundary_trace_iff, mem_boxOne_iff]
  change _ ↔ lastBit (chain x _) = 1 ∨ _
  rw [lastBit_eq_one_iff]
  constructor
  · rintro (h | ⟨c, hc⟩)
    · exact Or.inr (Or.inl h)
    · by_cases h : c = Fin.last k
      · exact Or.inl (h ▸ hc)
      · exact Or.inr (Or.inr ⟨c, h, hc⟩)
  · rintro (h | h | ⟨c, -, h⟩)
    · exact Or.inr ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨c, h⟩

/-- The boundary of the cube is `∂ × Δ[1] ∪ cube × ∂Δ[1]`. -/
theorem boundary_succ_eq_preimage (k : ℕ) :
    boundary.{u} (k + 1) = ((boundary k).unionProd ∂Δ[1]).preimage (succIso k).hom := by
  rw [← boxZero_sup_boxOne, boxZero_eq_preimage, boxOne_eq_preimage]
  ext n x
  refine (or_congr (Subcomplex.mem_unionProd_iff _ _ ((splitLast k).app n x))
    (Subcomplex.mem_unionProd_iff _ _ ((splitLast k).app n x))).trans
      (Iff.trans ?_ (Subcomplex.mem_unionProd_iff _ _ ((splitLast k).app n x)).symm)
  rw [mem_horn_one_zero_iff, mem_horn_one_one_iff, mem_boundary_one_iff]
  tauto

/-- The cube with no coordinates has empty boundary. -/
theorem boundary_zero : boundary.{u} 0 = ⊥ := by
  ext n x
  simp [mem_faces_iff]

end subsetCube

end InfinityCat
