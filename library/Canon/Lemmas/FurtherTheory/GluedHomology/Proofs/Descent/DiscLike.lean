/-
The preimages of the disc-like sets of a collar-gluing cover the manifold.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.OpenCoverColimit
import Canon.Lemmas.FurtherTheory.GluedHomology.DiscLike
import Canon.Lemmas.FurtherTheory.GluedHomology.Witnesses.DiscLike

/-!
# The preimages of the disc-like sets of a collar-gluing as a cover

For a collar-gluing `f` of a manifold `M` whose two pieces and collar belong to a class of
manifolds, the index category of ⊗-excision is an ordered set of open subsets of `M` in the class.
It contains every finite subset of `M` in a member, and it is closed under intersections, so that
the members above any subset of a member form a weakly contractible category.

## Main definitions

* `FurtherTheory.GluedHomology.CollarSets P f`: the ordered set of disc-like sets with preimage in
  the class.
* `FurtherTheory.GluedHomology.CollarSets.preimage`: the open subset of a member.
* `FurtherTheory.GluedHomology.CollarSets.nerveIso`: its nerve is the nerve of the index of
  ⊗-excision.

## Main results

* `FurtherTheory.GluedHomology.CollarSets.exists_subset_preimage`
* `FurtherTheory.GluedHomology.CollarSets.isWeakEquivalence_above`

See more: Ayala, Francis, *Factorization homology of topological manifolds*, Lemma 3.18.
-/

universe u

open CategoryTheory Limits Simplicial Opposite Set TopologicalSpace FactorizationHomology
open FactorizationHomology.IsExcisive (IsDiscLike)

noncomputable section

namespace FurtherTheory.GluedHomology

variable {n : ℕ} (P : ManifoldClass.{u} n) {M : Mfld P} (f : C(M, ℝ))

/-- The disc-like open subsets of `[-1, 1]` with preimage in the class, as a set ordered by
inclusion. -/
abbrev CollarSets : Type (u + 1) :=
  ULift.{u + 1} {U : Set ℝ // IsDiscLike U ∧ P.Mem (f ⁻¹' U)}

namespace CollarSets

/-- The members of the index of ⊗-excision as an ordered set. -/
def ofIndex : DiscLikeIndex P f ⥤ CollarSets P f where
  obj U := ⟨U.down⟩
  map {U U'} a := homOfLE (show (⟨U.down⟩ : CollarSets P f) ≤ ⟨U'.down⟩ from a.down.down)

/-- An ordered pair of members as an arrow of the index of ⊗-excision. -/
def toIndex : CollarSets P f ⥤ DiscLikeIndex P f where
  obj U := ⟨U.down⟩
  map {U U'} a := ⟨⟨(leOfHom a : U ≤ U')⟩⟩

/-- The chains of members are the chains in the index of ⊗-excision. -/
def nerveIso : nerve (DiscLikeIndex P f) ≅ nerve (CollarSets P f) where
  hom := { app := fun _ ↦ ↾fun U ↦ U ⋙ ofIndex P f, naturality := fun _ _ _ ↦ rfl }
  inv := { app := fun _ ↦ ↾fun U ↦ U ⋙ toIndex P f, naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
      ULift.ext _ _ (Subsingleton.elim _ _)
  inv_hom_id := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Subsingleton.elim _ _

variable {P f} (hf : IsCollarGluing n f)

/-- The open subset of `M` over a member: the preimage of the disc-like set. -/
def preimage (t : CollarSets P f) : Opens M :=
  ⟨f ⁻¹' t.down.1, by
    obtain ⟨k, I, hI, -, e⟩ := t.down.2.1
    rw [e, preimage_iUnion]
    exact isOpen_iUnion fun i ↦
      IsExcisive.isOpen_preimage_of_isCollarInterval hf.2.1 (hI i)⟩

/-- A smaller member lies in a larger one. -/
theorem preimage_mono : Monotone (preimage (P := P) hf) :=
  fun _ _ h _ hx ↦ h hx

variable (h₁ : P.Mem (f ⁻¹' Ico (-1 : ℝ) 1)) (h₂ : P.Mem (f ⁻¹' Ioc (-1 : ℝ) 1))
  (h₀ : P.Mem ((f ⁻¹' {(0 : ℝ)}) × ℝ))

include hf h₁ h₂ h₀

/-- Under the hypotheses of ⊗-excision every disc-like set is a member. -/
theorem exists_down_eq {U : Set ℝ} (hU : IsDiscLike U) : ∃ t : CollarSets P f, t.down.1 = U :=
  ⟨⟨U, hU, P.preimage_discLike hf h₁ h₂ h₀ hU⟩, rfl⟩

/-- A finite set of points of `M` lies over a member: the interval without a point that avoids
its image. -/
theorem exists_subset_preimage {S : Set M} (hS : S.Finite) :
    ∃ t : CollarSets P f, S ⊆ (preimage hf t : Set M) := by
  obtain ⟨U, hU, hSU⟩ := exists_isDiscLike_of_finite hf.2.1 hS
  obtain ⟨t, rfl⟩ := exists_down_eq hf h₁ h₂ h₀ hU
  exact ⟨t, hSU⟩

/-- The members over which a given subset of a member lies form a weakly contractible
category: they are closed under intersections. -/
theorem isWeakEquivalence_above {V : Opens M} (hV : ∃ t : CollarSets P f, V ≤ preimage hf t) :
    Canon.IsWeakEquivalence (terminal.from (CategoryTheory.nerve
      (ObjectProperty.FullSubcategory fun t : CollarSets P f ↦ V ≤ preimage hf t))) := by
  obtain ⟨t₀, ht₀⟩ := hV
  choose g hg using fun t : CollarSets P f ↦
    exists_down_eq hf h₁ h₂ h₀ (isDiscLike_inter t.down.2.1 t₀.down.2.1)
  have : Quiver.IsThin (ObjectProperty.FullSubcategory fun t : CollarSets P f ↦
      V ≤ preimage hf t) :=
    fun _ _ ↦ ⟨fun _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _)⟩
  refine SSet.isWeakEquivalence_terminalFrom_nerve_of_choice
    (fun t ↦ ⟨g t.obj, fun x hx ↦ show f x ∈ (g t.obj).down.1 by
      rw [hg]; exact ⟨t.property hx, ht₀ hx⟩⟩) ⟨t₀, ht₀⟩
    (fun t ↦ ⟨ObjectProperty.homMk (homOfLE ((hg t.obj).trans_subset inter_subset_left))⟩)
    (fun t ↦ ⟨ObjectProperty.homMk (homOfLE ((hg t.obj).trans_subset inter_subset_right))⟩)
    fun {t t'} a ↦ ⟨ObjectProperty.homMk (homOfLE ?_)⟩
  show (g t.obj).down.1 ⊆ (g t'.obj).down.1
  rw [hg, hg]
  exact inter_subset_inter_left _ (show t.obj ≤ t'.obj from leOfHom a.hom)

end CollarSets

end FurtherTheory.GluedHomology

end
