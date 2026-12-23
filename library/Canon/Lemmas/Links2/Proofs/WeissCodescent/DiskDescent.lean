/-
Descent for the disks of a manifold and Weiss codescent.
-/
import Canon.HomologyTheories.Proofs.Descent.OpensDiagram
import Canon.Lemmas.FactorizationHomology.Clopen
import Canon.Lemmas.Links2.Proofs.WeissCodescent.Cones
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.NerveFunctor

/-!
# Descent for disks is Weiss codescent

The proofs on homology theories of topological manifolds ask that the value of a functor at a
manifold, and at each of its finitary open subsets, be the colimit of its values at the disks in the
members of a family of open subsets with a member around each finite set of points.  Officially this
is `Published2.WeissCodescent.HasWeissCodescent`, for the functor on the finitary open subsets and
the family of the disks.

## Main results

* `Published2.Links.WeissCodescent.hasDiskDescent_iff`: the two agree, for all functors from
  finitary manifolds to ∞-categories and all finitary manifolds. -/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet InfinityCat TopologicalSpace
open FactorizationHomology HomologyTheories Published2.WeissBasis Published2.WeissCodescent

noncomputable section

namespace Published2.Links.WeissCodescent

variable {n : ℕ} (M : Mfld.{u} n)

/-- The finitary open subsets of a manifold, as open subsets. -/
def finitaryOpens : ULift.{u + 1} (FinitaryOpens M) ↪o Opens M where
  toFun U := U.down.1
  inj' := fun _ _ h => ULift.ext _ _ (Subtype.ext h)
  map_rel_iff' := Iff.rfl

/-- The manifold is one of its finitary open subsets. -/
def whole : ULift.{u + 1} (FinitaryOpens M) :=
  ⟨⊤, M.2.of_isOpenEmbedding (g := Subtype.val) (⊤ : Opens M).isOpen.isOpenEmbedding_subtypeVal
    (by simp)⟩

/-- The finitary open subsets that are finite disjoint unions of copies of `ℝ^n`. -/
def disks : Set (ULift.{u + 1} (FinitaryOpens M)) := {U | IsDiskOpen U.down.1}

variable {M} {Y : SSet.{u + 1}} (G : (underlying (MfldOp.proj.{u} n) : SSet.{u + 1}) ⟶ Y)

variable (M) in
/-- The values of a functor on finitary manifolds at the finitary open subsets of a manifold. -/
abbrev values : nerve (ULift.{u + 1} (FinitaryOpens M)) ⟶ Y :=
  nerveMap (WithTop.coeOrderHom (α := ULift.{u + 1} (FinitaryOpens M))).monotone.functor ≫
    opensValues G M

/-- In the nerve of a category the isomorphisms are equivalences. -/
theorem isEquivalenceEdge_edgeMk {C : Type (u + 1)} [Category.{u} C] {x y : C} (f : x ⟶ y)
    [IsIso f] : IsEquivalenceEdge_o (X := nerve C) (nerve.edgeMk f) :=
  ⟨{ inv := nerve.edgeMk (inv f)
     homInvId := ((nerve.nonempty_compStruct_iff f (inv f) (𝟙 x)).2 (by simp)).some.ofEq
       rfl rfl (by simp)
     invHomId := ((nerve.nonempty_compStruct_iff (inv f) f (𝟙 y)).2 (by simp)).some.ofEq
       rfl rfl (by simp) }⟩

/-- The inclusion of the manifold, as an open subset, in itself. -/
def wholeHom (M : Mfld.{u} n) :
    opensMfld (whole M : OpensOver M) ⟶ opensMfld (none : OpensOver M) :=
  opensHom le_top

instance (M : Mfld.{u} n) : IsIso (wholeHom M) :=
  ⟨⟨⟨fun x => ⟨x, trivial⟩, by fun_prop⟩, (Homeomorph.Set.univ M).symm.isEmbedding⟩, rfl, rfl⟩

/-- The inclusion of the manifold, as an open subset, in itself becomes invertible. -/
theorem isEquivalenceEdge_whole :
    IsEquivalenceEdge_o ((elementEdge (X := OpensOver M) (a := (whole M : OpensOver M)) (b := ⊤)
      le_top).map (opensValues G M)) := by
  let θ : nerve (Mfld.{u} n) ⟶ (underlying (MfldOp.proj.{u} n) : SSet.{u + 1}) :=
    SSet.Subcomplex.lift (MfldOp.ofNerve n) (range_le_fibre _ _ _ (MfldOp.ofNerve_comp_proj n))
  obtain ⟨I⟩ := isEquivalenceEdge_edgeMk (wholeHom M)
  refine isEquivalenceEdge_of_edge_eq (e := ((nerve.edgeMk (wholeHom M)).map θ).map G) ?_
    ⟨(I.map θ).map G⟩
  refine congrArg (G.app _) (Subtype.ext (congrArg ((MfldOp.ofNerve n).app _) ?_))
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The disks in the members of a family of open subsets, in the two notations. -/
theorem mem_diskOpensIn_iff {𝒰 : Set (Opens M)} {𝒱 : Set (Set M)}
    (h : ∀ V : Opens M, V ∈ 𝒰 ↔ (V : Set M) ∈ 𝒱) (ho : ∀ V ∈ 𝒱, IsOpen V) (x : OpensOver M) :
    x ∈ diskOpensIn 𝒰 ↔ ∃ b : ULift.{u + 1} (FinitaryOpens M),
      (b ∈ disks M ∧ ∃ V ∈ 𝒱, (finitaryOpens M b : Set M) ⊆ V) ∧ WithTop.coeOrderHom b = x := by
  constructor
  · rintro ⟨V, rfl, hV, U, hU, hVU⟩
    exact ⟨⟨V⟩, ⟨hV, U, (h U).1 hU, hVU⟩, rfl⟩
  · rintro ⟨⟨V⟩, ⟨hV, U, hU, hVU⟩, rfl⟩
    exact ⟨V, rfl, hV, ⟨U, ho U hU⟩, (h _).2 hU, hVU⟩

/-- **Descent for disks.**  A functor on finitary manifolds with values in an ∞-category has descent
along disks at a manifold, in the sense of the proofs, if and only if its values at the finitary
open subsets of the manifold officially have Weiss codescent along the disks. -/
theorem hasDiskDescent_iff [Quasicategory Y] :
    HasDiskDescent G M ↔ HasWeissCodescent (finitaryOpens M) (disks M) (values M G) := by
  have key (U : ULift.{u + 1} (FinitaryOpens M)) (𝒰 : Set (Opens M)) (𝒱 : Set (Set M))
      (h : ∀ V : Opens M, V ∈ 𝒰 ↔ (V : Set M) ∈ 𝒱) (ho : ∀ V ∈ 𝒱, IsOpen V) (hu) (hx) :=
    isColimitCocone_nerveCocone_iff (WithTop.coeOrderHom (α := ULift.{u + 1} (FinitaryOpens M)))
      (mem_diskOpensIn_iff h ho) (u := U) hu hx (opensValues G M)
  constructor
  · intro H U 𝒱 hV
    let 𝒰 : Set (Opens M) := fun V => (V : Set M) ∈ 𝒱
    have hx (b : diskOpensIn 𝒰) : b.1 ≤ WithTop.coeOrderHom U :=
      diskOpensIn_le (a := WithTop.coeOrderHom U) (fun V hV' => (hV.1 V hV').2) b.1 b.2
    have h2 := H (WithTop.coeOrderHom U) 𝒰 (fun V hV' => (hV.1 V hV').2) fun S hS hSU => by
      obtain ⟨V, hV', hSV⟩ := hV.2 S hS hSU
      exact ⟨⟨V, (hV.1 V hV').1⟩, hV', hSV⟩
    exact (key U 𝒰 𝒱 (fun _ => Iff.rfl) (fun V hV' => (hV.1 V hV').1) _ hx).2 h2
  · intro H
    have main (U : ULift.{u + 1} (FinitaryOpens M)) (𝒰 : Set (Opens M))
        (hle : ∀ V ∈ 𝒰, V ≤ U.down.1)
        (hS : ∀ S : Set M, S.Finite → S ⊆ (U.down.1 : Set M) → ∃ V ∈ 𝒰, S ⊆ (V : Set M))
        (hx : ∀ b : diskOpensIn 𝒰, b.1 ≤ WithTop.coeOrderHom U) :
        IsColimitCylinder (coneChain (partIncl (diskOpensIn 𝒰)) (WithTop.coeOrderHom U) hx ≫
          opensValues G M) ((opensValues G M).app _ (elementVertex (WithTop.coeOrderHom U))) := by
      obtain ⟨𝒱, h𝒱, ho⟩ : ∃ 𝒱 : Set (Set M), (∀ V : Opens M, V ∈ 𝒰 ↔ (V : Set M) ∈ 𝒱) ∧
          ∀ V ∈ 𝒱, IsOpen V :=
        ⟨(↑) '' 𝒰, fun V => SetLike.coe_injective.mem_set_image.symm, by
          rintro _ ⟨V, -, rfl⟩
          exact V.isOpen⟩
      have hV : IsWeissCover 𝒱 (finitaryOpens M U : Set M) :=
        ⟨fun V hV => ⟨ho V hV, hle ⟨V, ho V hV⟩ ((h𝒱 _).2 hV)⟩, fun S hf hSU => by
          obtain ⟨V, hV, hSV⟩ := hS S hf hSU
          exact ⟨V, (h𝒱 V).1 hV, hSV⟩⟩
      exact (key U 𝒰 𝒱 h𝒱 ho _ hx).1 (H U 𝒱 hV)
    intro a 𝒰 hle hS
    match a with
    | some U => exact main U 𝒰 hle hS _
    | none =>
      have h0 (V : Opens M) : V ≤ (whole M).down.1 := fun _ _ => trivial
      have hx (b : diskOpensIn 𝒰) : b.1 ≤ WithTop.coeOrderHom (whole M) :=
        diskOpensIn_le (a := WithTop.coeOrderHom (whole M)) (fun V _ => h0 V) b.1 b.2
      have h1 := main (whole M) 𝒰 (fun V _ => h0 V) (fun S hf _ => hS S hf (Set.subset_univ S)) hx
      exact (isColimitCylinder_coneChain_iff (partIncl (diskOpensIn 𝒰)) hx _ le_top
        (opensValues G M) (isEquivalenceEdge_whole G)).1 h1

end Published2.Links.WeissCodescent
