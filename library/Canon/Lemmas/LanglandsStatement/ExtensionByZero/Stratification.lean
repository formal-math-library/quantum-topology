import Canon.Lemmas.LanglandsStatement.ExtDegeneration
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.OpenClosed

/-!
# The stratified object of a stratification by locally closed subsets

Let disjoint locally closed subsets of a space be indexed by a partial order such that the union
over every lower set is closed. The extensions by zero of a sheaf of modules from these unions and
from the strata form an `ExtStratification`.

## Main definitions

* `LanglandsStatement.Strata.toExtStratification`.
-/

universe s u

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace LanglandsStatement

/-- Disjoint locally closed subsets whose unions over lower sets are closed. -/
structure Strata (X : TopCat.{u}) (Λ : Type s) [PartialOrder Λ] where
  /-- The stratum of an index. -/
  stratum : Λ → Set X
  isLocallyClosed : ∀ a, IsLocallyClosed (stratum a)
  disjoint : Pairwise (Function.onFun Disjoint stratum)
  isClosed : ∀ C : LowerSet Λ, IsClosed (⋃ a ∈ C, stratum a)

namespace Strata

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {Λ : Type s} [PartialOrder Λ] (S : Strata X Λ)

/-- The closed union of the strata of a lower set. -/
def closedUnion (C : LowerSet Λ) : Set X :=
  ⋃ a ∈ C, S.stratum a

theorem isClosed_closedUnion (C : LowerSet Λ) : IsClosed (S.closedUnion C) :=
  S.isClosed C

theorem mem_closedUnion {C : LowerSet Λ} {x : X} :
    x ∈ S.closedUnion C ↔ ∃ a ∈ C, x ∈ S.stratum a := by
  simp [closedUnion]

theorem closedUnion_mono {C D : LowerSet Λ} (h : D ≤ C) : S.closedUnion D ⊆ S.closedUnion C :=
  Set.biUnion_subset_biUnion_left fun _ ha => h ha

theorem stratum_subset {C : LowerSet Λ} {a : Λ} (h : a ∈ C) :
    S.stratum a ⊆ S.closedUnion C := fun _ hx => S.mem_closedUnion.2 ⟨a, h, hx⟩

theorem stratum_union_erase {C : LowerSet Λ} {a : Λ} (h : Maximal (· ∈ C) a) :
    S.stratum a ∪ S.closedUnion (C.erase a) = S.closedUnion C := by
  refine Set.Subset.antisymm (Set.union_subset (S.stratum_subset h.1)
    (S.closedUnion_mono LowerSet.erase_le)) fun x hx => ?_
  obtain ⟨b, hb, hxb⟩ := S.mem_closedUnion.1 hx
  obtain rfl | hne := eq_or_ne b a
  · exact Or.inl hxb
  · exact Or.inr (S.stratum_subset (StratifiedCohomology.mem_erase_of_ne h hb hne) hxb)

theorem disjoint_stratum_erase (C : LowerSet Λ) (a : Λ) :
    Disjoint (S.stratum a) (S.closedUnion (C.erase a)) := by
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨b, hb, hxb⟩ := S.mem_closedUnion.1 hx'
  exact Set.disjoint_left.1 (S.disjoint (i := b) (j := a) fun hba => hb.2 (hba ▸ le_refl _)) hxb hx

theorem compl_erase_inter {C : LowerSet Λ} {a : Λ} (h : Maximal (· ∈ C) a) :
    (S.closedUnion (C.erase a))ᶜ ∩ S.closedUnion C = S.stratum a := by
  rw [← S.stratum_union_erase h, Set.inter_union_distrib_left, Set.compl_inter_self,
    Set.union_empty, Set.inter_eq_right]
  exact fun x hx hx' => Set.disjoint_left.1 (S.disjoint_stratum_erase C a) hx hx'

variable (M : SheafOfModules.{u} R)

/-- Restriction to the closed union of a smaller lower set. -/
def restr {C D : LowerSet Λ} (h : D ≤ C) :
    (extendByZero (S.isClosed_closedUnion C).isLocallyClosed).obj M ⟶
      (extendByZero (S.isClosed_closedUnion D).isLocallyClosed).obj M :=
  (exists_isCanonical_of_closed (S.isClosed_closedUnion C).isLocallyClosed
    (S.isClosed_closedUnion D).isLocallyClosed (S.closedUnion_mono h) (S.isClosed_closedUnion D)
    (Set.inter_eq_left.2 (S.closedUnion_mono h)) M).choose

/-- The restrictions are canonical. -/
theorem isCanonical_restr {C D : LowerSet Λ} (h : D ≤ C) : IsCanonical (S.restr M h) :=
  (exists_isCanonical_of_closed (S.isClosed_closedUnion C).isLocallyClosed
    (S.isClosed_closedUnion D).isLocallyClosed (S.closedUnion_mono h) (S.isClosed_closedUnion D)
    (Set.inter_eq_left.2 (S.closedUnion_mono h)) M).choose_spec

/-- The inclusion of a maximal stratum as an open piece. -/
def incl {C : LowerSet Λ} {a : Λ} (h : Maximal (· ∈ C) a) :
    (extendByZero (S.isLocallyClosed a)).obj M ⟶
      (extendByZero (S.isClosed_closedUnion C).isLocallyClosed).obj M :=
  (exists_isCanonical_of_open (S.isLocallyClosed a)
    (S.isClosed_closedUnion C).isLocallyClosed (S.stratum_subset h.1)
    (S.isClosed_closedUnion (C.erase a)).isOpen_compl (S.compl_erase_inter h) M).choose

/-- The inclusions are canonical. -/
theorem isCanonical_incl {C : LowerSet Λ} {a : Λ} (h : Maximal (· ∈ C) a) :
    IsCanonical (S.incl M h) :=
  (exists_isCanonical_of_open (S.isLocallyClosed a)
    (S.isClosed_closedUnion C).isLocallyClosed (S.stratum_subset h.1)
    (S.isClosed_closedUnion (C.erase a)).isOpen_compl (S.compl_erase_inter h) M).choose_spec

/-- The extensions by zero of a sheaf of modules from the strata and from their closed unions. -/
def toExtStratification : ExtStratification Λ (SheafOfModules.{u} R) where
  closedObj C := (extendByZero (S.isClosed_closedUnion C).isLocallyClosed).obj M
  stratumObj a := (extendByZero (S.isLocallyClosed a)).obj M
  restr h := S.restr M h
  incl h := S.incl M h
  restr_restr h h' := ((S.isCanonical_restr M h).comp (S.isCanonical_restr M h')
    fun _ hx => S.closedUnion_mono h' hx.2).eq (S.isCanonical_restr M _)
  incl_restr_zero {C a} h := comp_eq_zero_of_disjoint (S.disjoint_stratum_erase C a)
  shortExact {C a} h := shortExact_of_isCanonical (S.isCanonical_incl M h)
    (S.isCanonical_restr M _) (S.disjoint_stratum_erase C a) (S.stratum_union_erase h)
  incl_restr h h' hle := ((S.isCanonical_incl M h).comp (S.isCanonical_restr M hle)
    fun _ hx => S.stratum_subset h.1 hx.1).eq (S.isCanonical_incl M h')
  isZero_bot := isZero_extendByZero_of_empty _ (by simp [closedUnion]) M

end Strata

end LanglandsStatement
