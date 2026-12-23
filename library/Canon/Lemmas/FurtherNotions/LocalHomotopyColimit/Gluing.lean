/-
Gluing pieces of decompositions in the sum over all decompositions.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Order.Category.Preord

/-!
# Gluing in the sum over all decompositions

Let a diagram of complexes be given on the nonempty finite sets of cuts of an interval.  Its values
in all degrees have a sum, on which the removal of the cuts in a set `U` acts.

## Main definitions

* `FurtherNotions.LocalHocolim.Total F`: the sum of the values of `F` in all degrees.
* `FurtherNotions.LocalHocolim.glue F U`: the removal of the cuts in `U`, zero if no cut is left.
* `FurtherNotions.LocalHocolim.inner F`: the differential of the complexes.
-/

open CategoryTheory

universe w

noncomputable section

namespace FurtherNotions.LocalHocolim

variable {C : Type} {K : Type w} [CommRing K]

variable (C) in
/-- The decompositions of an interval, given by nonempty finite sets of cuts. -/
abbrev Cuts : Type := {x : Finset C // x.Nonempty}

variable (F : (Cuts C)ᵒᵈ ⥤ ChainComplex (ModuleCat.{w} K) ℕ)

/-- The values of the diagram in all degrees. -/
abbrev Value (i : Cuts C × ℕ) : ModuleCat.{w} K := (F.obj (.toDual i.1)).X i.2

/-- The sum of the values of the diagram in all degrees. -/
abbrev Total : Type w := Π₀ i, Value F i

variable {F}

/-- The map to a smaller set of cuts. -/
abbrev forget {x y : Cuts C} (h : y.1 ⊆ x.1) (q : ℕ) : Value F (x, q) →ₗ[K] Value F (y, q) :=
  ((F.map (homOfLE (show OrderDual.toDual x ≤ .toDual y from h))).f q).hom

theorem forget_refl {x : Cuts C} (h : x.1 ⊆ x.1) {q : ℕ} (a : Value F (x, q)) :
    forget h q a = a :=
  congr((HomologicalComplex.Hom.f $(F.map_id (.toDual x)) q) a)

theorem forget_forget {x y z : Cuts C} (h : y.1 ⊆ x.1) (h' : z.1 ⊆ y.1) {q : ℕ}
    (a : Value F (x, q)) : forget h' q (forget h q a) = forget (h'.trans h) q a :=
  congr((HomologicalComplex.Hom.f $(F.map_comp
    (homOfLE (show OrderDual.toDual x ≤ .toDual y from h))
    (homOfLE (show OrderDual.toDual y ≤ .toDual z from h'))) q) a).symm

open scoped Classical in
/-- The cuts of `x` outside `U`. -/
def outside (U : Set C) (x : Finset C) : Finset C := {t ∈ x | t ∉ U}

theorem mem_outside {U : Set C} {x : Finset C} {t : C} : t ∈ outside U x ↔ t ∈ x ∧ t ∉ U := by
  simp [outside]

theorem outside_subset (U : Set C) (x : Finset C) : outside U x ⊆ x :=
  fun _ h => (mem_outside.1 h).1

theorem outside_outside (U V : Set C) (x : Finset C) :
    outside U (outside V x) = outside (V ∪ U) x := by
  ext t
  simp only [mem_outside, Set.mem_union]
  tauto

variable [DecidableEq C]

theorem single_forget_congr {x y y' : Cuts C} (e : y.1 = y'.1) (h : y.1 ⊆ x.1) (h' : y'.1 ⊆ x.1)
    {q : ℕ} (a : Value F (x, q)) :
    (DFinsupp.single (y, q) (forget h q a) : Total F) =
      DFinsupp.single (y', q) (forget h' q a) := by
  obtain rfl := Subtype.ext e
  rfl

/-- The removal of the cuts in `U`, on one value. -/
def glueAt (U : Set C) (i : Cuts C × ℕ) : Value F i →ₗ[K] Total F :=
  open scoped Classical in
  if h : (outside U i.1.1).Nonempty then
    DFinsupp.lsingle (M := fun i => Value F i) (⟨_, h⟩, i.2) ∘ₗ forget (outside_subset _ _) i.2
  else 0

/-- The **removal of the cuts in `U`**, zero if no cut is left. -/
def glue (U : Set C) : Total F →ₗ[K] Total F := DFinsupp.lsum K (glueAt U)

variable {U V : Set C}

theorem glue_single {x : Cuts C} (h : (outside U x.1).Nonempty) {q : ℕ} (a : Value F (x, q)) :
    glue U (DFinsupp.single (x, q) a : Total F) =
      DFinsupp.single (⟨_, h⟩, q) (forget (outside_subset _ _) q a) := by
  rw [glue, DFinsupp.lsum_single, glueAt, dif_pos h]
  rfl

theorem glue_single_of_not {x : Cuts C} (h : ¬(outside U x.1).Nonempty) {q : ℕ}
    (a : Value F (x, q)) : glue U (DFinsupp.single (x, q) a : Total F) = 0 := by
  rw [glue, DFinsupp.lsum_single, glueAt, dif_neg h, LinearMap.zero_apply]

/-- Removing cuts in two steps. -/
theorem glue_glue (w : Total F) : glue U (glue V w) = glue (V ∪ U) w := by
  suffices h : glue U ∘ₗ glue V = (glue (V ∪ U) : Total F →ₗ[K] Total F) from congr($h w)
  refine DFinsupp.lhom_ext fun ⟨x, q⟩ a => ?_
  rw [LinearMap.comp_apply]
  by_cases hV : (outside V x.1).Nonempty
  · rw [glue_single hV]
    by_cases hU : (outside (V ∪ U) x.1).Nonempty
    · have hU' : (outside U (outside V x.1)).Nonempty := by rwa [outside_outside]
      rw [glue_single hU, glue_single (x := ⟨_, hV⟩) hU', forget_forget]
      exact single_forget_congr (outside_outside U V x.1) _ _ a
    · have hU' : ¬(outside U (outside V x.1)).Nonempty := by rwa [outside_outside]
      rw [glue_single_of_not hU, glue_single_of_not (x := ⟨_, hV⟩) hU']
  · have hU : ¬(outside (V ∪ U) x.1).Nonempty := fun h => hV (by
      rw [← outside_outside] at h
      exact h.mono (outside_subset _ _))
    rw [glue_single_of_not hV, glue_single_of_not hU, map_zero]

theorem glue_comm (w : Total F) : glue U (glue V w) = glue V (glue U w) := by
  rw [glue_glue, glue_glue, Set.union_comm]

/-- Removing more cuts. -/
theorem glue_of_subset (h : V ⊆ U) (w : Total F) : glue U (glue V w) = glue U w := by
  rw [glue_glue, Set.union_eq_self_of_subset_left h]

theorem glue_self (w : Total F) : glue U (glue U w) = glue U w := glue_of_subset subset_rfl w

/-- The differential of the complexes. -/
def inner : Total F →ₗ[K] Total F := DFinsupp.lsum K fun i =>
  DFinsupp.lsingle (M := fun i => Value F i) (i.1, i.2 - 1) ∘ₗ
    ((F.obj (.toDual i.1)).d i.2 (i.2 - 1)).hom

theorem inner_single (x : Cuts C) (q : ℕ) (a : Value F (x, q)) :
    inner (DFinsupp.single (x, q) a : Total F) =
      DFinsupp.single (x, q - 1) ((F.obj (.toDual x)).d q (q - 1) a) := by
  rw [inner, DFinsupp.lsum_single]
  rfl

theorem inner_inner (w : Total F) : inner (inner w) = 0 := by
  suffices h : inner ∘ₗ inner = (0 : Total F →ₗ[K] Total F) from congr($h w)
  refine DFinsupp.lhom_ext fun ⟨x, q⟩ a => ?_
  rw [LinearMap.comp_apply, inner_single, inner_single]
  exact (congrArg _ congr($((F.obj (.toDual x)).d_comp_d q (q - 1) (q - 1 - 1)) a)).trans
    (DFinsupp.single_zero _)

theorem inner_glue (w : Total F) : inner (glue U w) = glue U (inner w) := by
  suffices h : inner ∘ₗ glue U = (glue U ∘ₗ inner : Total F →ₗ[K] Total F) from congr($h w)
  refine DFinsupp.lhom_ext fun ⟨x, q⟩ a => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, inner_single]
  by_cases h : (outside U x.1).Nonempty
  · rw [glue_single h, glue_single h, inner_single]
    exact congrArg _ congr($((F.map (homOfLE (show OrderDual.toDual x ≤ .toDual ⟨_, h⟩ from
      outside_subset _ _))).comm q (q - 1)) a)
  · rw [glue_single_of_not h, glue_single_of_not h, map_zero]

/-- The sign of the degree. -/
def sign : Total F →ₗ[K] Total F := DFinsupp.lsum K fun i =>
  (-1 : K) ^ i.2 • DFinsupp.lsingle (M := fun i => Value F i) i

theorem sign_single (x : Cuts C) (q : ℕ) (a : Value F (x, q)) :
    sign (DFinsupp.single (x, q) a : Total F) = (-1 : K) ^ q • DFinsupp.single (x, q) a := by
  rw [sign, DFinsupp.lsum_single]
  rfl

theorem sign_sign (w : Total F) : sign (sign w) = w := by
  suffices h : sign ∘ₗ sign = (LinearMap.id : Total F →ₗ[K] Total F) from congr($h w)
  refine DFinsupp.lhom_ext fun ⟨x, q⟩ a => ?_
  rw [LinearMap.comp_apply, sign_single, map_smul, sign_single, smul_smul, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_smul, LinearMap.id_apply]

theorem sign_glue (w : Total F) : sign (glue U w) = glue U (sign w) := by
  suffices h : sign ∘ₗ glue U = (glue U ∘ₗ sign : Total F →ₗ[K] Total F) from congr($h w)
  refine DFinsupp.lhom_ext fun ⟨x, q⟩ a => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, sign_single, map_smul]
  by_cases h : (outside U x.1).Nonempty
  · rw [glue_single h, sign_single]
  · rw [glue_single_of_not h, map_zero, smul_zero]

theorem inner_sign (w : Total F) : inner (sign w) = -sign (inner w) := by
  suffices h : inner ∘ₗ sign = (-(sign ∘ₗ inner) : Total F →ₗ[K] Total F) from congr($h w)
  refine DFinsupp.lhom_ext fun ⟨x, q⟩ a => ?_
  rw [LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.comp_apply, sign_single, map_smul,
    inner_single, sign_single]
  rcases q with _ | q
  · have h : (F.obj (.toDual x)).d 0 (0 - 1) a = 0 :=
      congr($((F.obj (.toDual x)).shape 0 (0 - 1) (by simp)) a)
    rw [h]
    simp
  · rw [Nat.add_sub_cancel, pow_succ, mul_neg_one, neg_smul]

end FurtherNotions.LocalHocolim

end
