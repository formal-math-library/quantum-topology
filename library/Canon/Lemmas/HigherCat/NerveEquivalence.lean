import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.Algebra.Category.MonCat.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.SingleObj

/-!
# Adjoint functors and equivalences induce weak equivalences of nerves

A natural transformation gives a simplicial homotopy between nerve maps, so a functor that
has an adjoint (on either side) induces a homotopy equivalence, hence a weak homotopy
equivalence, between the nerves.  In particular this holds for an equivalence of categories.

For groupoids the converse holds. A simplicial homotopy between two maps into a nerve is
natural in the edges of the source, so two maps into the nerve of a groupoid with the same
homotopy class are naturally isomorphic. Hence a functor between groupoids that induces a weak
homotopy equivalence of nerves has an inverse up to natural isomorphism on objects and arrows,
and is an equivalence of categories.

## Main results

* `HigherCat.isWeakEquivalence_nerveMap_of_isEquivalence`: an equivalence of categories induces
  a weak homotopy equivalence of nerves.
* `HigherCat.homEquiv_map_comp_homotopyEdge`: the naturality square of a homotopy into a nerve.
* `HigherCat.exists_iso_of_homotopyClass_mk_eq`: maps into the nerve of a groupoid with the same
  homotopy class are naturally isomorphic.
* `HigherCat.isWeakEquivalence_nerveMap_iff_of_groupoid`: a functor between groupoids induces a
  weak homotopy equivalence of nerves exactly when it is an equivalence.
* `HigherCat.isWeakEquivalence_nerveMap_mapHom_iff`: a homomorphism of groups induces a weak
  homotopy equivalence of nerves exactly when it is bijective.
* `HigherCat.edgeCochainNerve G`: the simplicial space whose level `k` is the nerve of the
  monoid of `G`-valued functions on the nondegenerate edges of the standard `k`-simplex. Its
  level `0` is a point and its level `1` is the nerve of a monoid isomorphic to `G`.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-! ### Equivalences of categories induce weak equivalences -/

section Adjunction

variable {C D E : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E]

/-- The nerve map of the identity functor is the identity. -/
lemma nerveMap_id : nerveMap (𝟭 C) = 𝟙 (nerve C) := rfl

/-- The nerve map of a composite functor is the composite of the nerve maps. -/
lemma nerveMap_comp (F : C ⥤ D) (G : D ⥤ E) :
    nerveMap (F ⋙ G) = nerveMap F ≫ nerveMap G := rfl

/-- A natural transformation `F ⟶ G` makes `nerveMap F` and `nerveMap G` have the same class
in the set of homotopy classes of maps between the nerves. -/
lemma homotopyClass_nerveMap_eq {F G : C ⥤ D} (α : F ⟶ G) :
    HomotopyClass.mk (nerveMap F) = HomotopyClass.mk (nerveMap G) :=
  HomotopyClass.mk_eq_of_homotopy (nerveHomotopy α)

/-- A left adjoint induces a weak homotopy equivalence between nerves. -/
theorem isWeakEquivalence_nerveMap_of_adjunction {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) :
    IsWeakEquivalence (nerveMap F) :=
  isWeakEquivalence_of_homotopyInverse (nerveMap F) (nerveMap G)
    (by rw [← nerveMap_comp, ← nerveMap_id]; exact (homotopyClass_nerveMap_eq adj.unit).symm)
    (by rw [← nerveMap_comp, ← nerveMap_id]; exact homotopyClass_nerveMap_eq adj.counit)

/-- A right adjoint induces a weak homotopy equivalence between nerves. -/
theorem isWeakEquivalence_nerveMap_of_rightAdjoint {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) :
    IsWeakEquivalence (nerveMap G) :=
  isWeakEquivalence_of_homotopyInverse (nerveMap G) (nerveMap F)
    (by rw [← nerveMap_comp, ← nerveMap_id]; exact homotopyClass_nerveMap_eq adj.counit)
    (by rw [← nerveMap_comp, ← nerveMap_id]; exact (homotopyClass_nerveMap_eq adj.unit).symm)

/-- An equivalence of categories induces a weak homotopy equivalence between nerves. -/
theorem isWeakEquivalence_nerveMap_of_isEquivalence (F : C ⥤ D) [F.IsEquivalence] :
    IsWeakEquivalence (nerveMap F) :=
  isWeakEquivalence_nerveMap_of_adjunction F.asEquivalence.toAdjunction

end Adjunction

/-! ### Homotopies into a nerve are natural -/

section HomotopyNat

variable {K : SSet.{max u v}} {D : Type u} [Category.{v} D] {φ ψ : K ⟶ nerve D}

/-- Under a homotopy between two maps into a nerve, each vertex of the source traces an edge
from its first image to its second image. -/
noncomputable def homotopyEdge (SH : SimplicialObject.Homotopy φ ψ) (x : K _⦋0⦌) :
    (nerve D).Edge (φ.app _ x) (ψ.app _ x) :=
  SSet.Edge.mk (SH.h 0 x)
    (ConcreteCategory.congr_hom (SH.h_last_comp_δ_last 0) x)
    (ConcreteCategory.congr_hom (SH.h_zero_comp_δ_zero 0) x)

/-- A homotopy between two maps into a nerve is natural in the edges of the source: the two
ways around the square of an edge agree. -/
theorem homEquiv_map_comp_homotopyEdge (SH : SimplicialObject.Homotopy φ ψ) {x y : K _⦋0⦌}
    (e : K.Edge x y) :
    nerve.homEquiv (e.map φ) ≫ nerve.homEquiv (homotopyEdge SH y) =
      nerve.homEquiv (homotopyEdge SH x) ≫ nerve.homEquiv (e.map ψ) := by
  have h1 : (nerve D).δ 2 (SH.h 1 e.edge) = φ.app _ e.edge :=
    ConcreteCategory.congr_hom (SH.h_last_comp_δ_last 1) e.edge
  have h2 : (nerve D).δ 0 (SH.h 0 e.edge) = ψ.app _ e.edge :=
    ConcreteCategory.congr_hom (SH.h_zero_comp_δ_zero 1) e.edge
  have h3 : (nerve D).δ 0 (SH.h 1 e.edge) = SH.h 0 (K.δ 0 e.edge) :=
    ConcreteCategory.congr_hom (SH.h_succ_comp_δ_castSucc_of_lt (n := 0) 0 0 le_rfl) e.edge
  have h4 : (nerve D).δ 2 (SH.h 0 e.edge) = SH.h 0 (K.δ 1 e.edge) :=
    ConcreteCategory.congr_hom (SH.h_castSucc_comp_δ_succ_of_lt (n := 0) 1 0 (by decide)) e.edge
  have h5 : (nerve D).δ 1 (SH.h 1 e.edge) = (nerve D).δ 1 (SH.h 0 e.edge) :=
    ConcreteCategory.congr_hom (SH.h_succ_comp_δ_castSucc_succ (n := 0) 0) e.edge
  have hs : (nerve D).δ 1 ((nerve D).δ 1 (SH.h 1 e.edge)) = φ.app _ x := by
    have := ConcreteCategory.congr_hom ((nerve D).δ_comp_δ (n := 0) (i := 1) (j := 1) le_rfl)
      (SH.h 1 e.edge)
    refine this.symm.trans ?_
    refine (congrArg ((nerve D).δ 1) h1).trans ?_
    exact (e.map φ).src_eq
  have ht : (nerve D).δ 0 ((nerve D).δ 1 (SH.h 1 e.edge)) = ψ.app _ y := by
    have := ConcreteCategory.congr_hom ((nerve D).δ_comp_δ (n := 0) (i := 0) (j := 0) le_rfl)
      (SH.h 1 e.edge)
    refine this.trans ?_
    refine (congrArg ((nerve D).δ 0) h3).trans ?_
    rw [e.tgt_eq]
    exact (homotopyEdge SH y).tgt_eq
  let d : (nerve D).Edge (φ.app _ x) (ψ.app _ y) :=
    SSet.Edge.mk ((nerve D).δ 1 (SH.h 1 e.edge)) hs ht
  have c₁ : SSet.Edge.CompStruct (e.map φ) (homotopyEdge SH y) d :=
    SSet.Edge.CompStruct.mk (SH.h 1 e.edge) h1 (h3.trans (by rw [e.tgt_eq]; rfl)) rfl
  have c₀ : SSet.Edge.CompStruct (homotopyEdge SH x) (e.map ψ) d :=
    SSet.Edge.CompStruct.mk (SH.h 0 e.edge) (h4.trans (by rw [e.src_eq]; rfl)) h2 h5.symm
  exact (nerve.homEquiv_comp c₁).trans (nerve.homEquiv_comp c₀).symm

end HomotopyNat

/-! ### Maps into the nerve of a groupoid -/

section Groupoid

variable {K : SSet.{max u v}} {D : Type u} [Groupoid.{v} D]

/-- Two maps into the nerve of a groupoid with the same homotopy class are naturally
isomorphic: there are isomorphisms between the images of every vertex of the source,
compatible with the images of every edge. -/
theorem exists_iso_of_homotopyClass_mk_eq {φ ψ : K ⟶ nerve D}
    (h : HomotopyClass.mk φ = HomotopyClass.mk ψ) :
    ∃ α : ∀ x : K _⦋0⦌, nerveEquiv (φ.app _ x) ≅ nerveEquiv (ψ.app _ x),
      ∀ (x y : K _⦋0⦌) (e : K.Edge x y),
        nerve.homEquiv (e.map φ) ≫ (α y).hom = (α x).hom ≫ nerve.homEquiv (e.map ψ) := by
  rw [HomotopyClass.mk_eq_mk_iff] at h
  induction h with
  | rel φ ψ H =>
    obtain ⟨H⟩ := H
    exact ⟨fun x => (Groupoid.isoEquivHom _ _).symm
        (nerve.homEquiv (homotopyEdge H.toSimplicialObjectHomotopy x)),
      fun x y e => homEquiv_map_comp_homotopyEdge H.toSimplicialObjectHomotopy e⟩
  | refl φ => exact ⟨fun x => Iso.refl _, fun x y e => by simp⟩
  | symm φ ψ _ ih =>
    obtain ⟨α, hα⟩ := ih
    exact ⟨fun x => (α x).symm, fun x y e =>
      (Iso.comp_inv_eq _).2 (((Category.assoc _ _ _).trans
        ((congrArg ((α x).inv ≫ ·) (hα x y e)).trans (Iso.inv_hom_id_assoc _ _))).symm)⟩
  | trans φ ψ χ _ _ ih₁ ih₂ =>
    obtain ⟨α, hα⟩ := ih₁
    obtain ⟨β, hβ⟩ := ih₂
    exact ⟨fun x => α x ≪≫ β x, fun x y e =>
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (β y).hom) (hα x y e))).trans
        ((Category.assoc _ _ _).trans ((congrArg ((α x).hom ≫ ·) (hβ x y e)).trans
          (Category.assoc _ _ _).symm))⟩

end Groupoid

/-! ### The converse for groupoids -/

section Converse

/-- A map out of a nerve that has a retraction up to natural isomorphism is injective on the
edges between two vertices. -/
theorem edge_map_injective_of_iso {C : Type u} [Category.{v} C] {X : SSet.{max u v}}
    (φ : nerve C ⟶ X) (ψ : X ⟶ nerve C)
    (α : ∀ x : (nerve C) _⦋0⦌, nerveEquiv ((φ ≫ ψ).app _ x) ≅ nerveEquiv x)
    (hα : ∀ (x y : (nerve C) _⦋0⦌) (e : (nerve C).Edge x y),
      nerve.homEquiv (e.map (φ ≫ ψ)) ≫ (α y).hom = (α x).hom ≫ nerve.homEquiv e)
    {x y : (nerve C) _⦋0⦌} {e e' : (nerve C).Edge x y} (h : e.map φ = e'.map φ) : e = e' := by
  have h' : e.map (φ ≫ ψ) = e'.map (φ ≫ ψ) :=
    SSet.Edge.ext (congrArg (fun u : X.Edge _ _ => ψ.app _ u.edge) h)
  have h1 := hα x y e
  rw [h', hα x y e'] at h1
  exact nerve.homEquiv.injective ((cancel_epi _).1 h1).symm

/-- A map out of a nerve that has a retraction up to natural isomorphism, the retraction being
injective on edges, is surjective on the edges between two vertices. -/
theorem edge_map_surjective_of_iso {C : Type u} [Category.{v} C] {X : SSet.{max u v}}
    (φ : nerve C ⟶ X) (ψ : X ⟶ nerve C)
    (α : ∀ x : (nerve C) _⦋0⦌, nerveEquiv ((φ ≫ ψ).app _ x) ≅ nerveEquiv x)
    (hα : ∀ (x y : (nerve C) _⦋0⦌) (e : (nerve C).Edge x y),
      nerve.homEquiv (e.map (φ ≫ ψ)) ≫ (α y).hom = (α x).hom ≫ nerve.homEquiv e)
    (hψ : ∀ (a b : X _⦋0⦌) (u u' : X.Edge a b), u.map ψ = u'.map ψ → u = u')
    {x y : (nerve C) _⦋0⦌} (u : X.Edge (φ.app _ x) (φ.app _ y)) :
    ∃ e : (nerve C).Edge x y, e.map φ = u := by
  refine ⟨nerve.homEquiv.symm ((α x).inv ≫ nerve.homEquiv (u.map ψ) ≫ (α y).hom), hψ _ _ _ _ ?_⟩
  apply nerve.homEquiv.injective
  have h1 := hα x y (nerve.homEquiv.symm ((α x).inv ≫ nerve.homEquiv (u.map ψ) ≫ (α y).hom))
  rw [Equiv.apply_symm_apply, Iso.hom_inv_id_assoc] at h1
  exact (Iso.cancel_iso_hom_right _ _ (α y)).1 h1

variable {C D : Type u} [Groupoid.{v} C] [Groupoid.{v} D]

/-- A functor between groupoids that induces a weak homotopy equivalence between the nerves is
an equivalence of categories. -/
theorem isEquivalence_of_isWeakEquivalence_nerveMap (F : C ⥤ D)
    (hF : IsWeakEquivalence (nerveMap F)) : F.IsEquivalence := by
  have := kanComplex_nerve_of_groupoid C
  have := kanComplex_nerve_of_groupoid D
  obtain ⟨g, h₁, h₂⟩ := hF.exists_homotopyInverse
  obtain ⟨α, hα⟩ := exists_iso_of_homotopyClass_mk_eq h₁
  obtain ⟨β, hβ⟩ := exists_iso_of_homotopyClass_mk_eq h₂
  have hg : ∀ (a b : (nerve D) _⦋0⦌) (u u' : (nerve D).Edge a b), u.map g = u'.map g → u = u' :=
    fun a b u u' h => edge_map_injective_of_iso g (nerveMap F) β hβ h
  refine (isEquivalence_iff_essSurj_and_bijective F).2 ⟨fun d => ?_, fun c c' => ?_⟩
  · exact ⟨nerveEquiv (g.app (op ⦋0⦌) (nerveEquiv.symm d)), ⟨β (nerveEquiv.symm d)⟩⟩
  · refine (bijective_edge_map_nerveMap_iff F (nerveEquiv.symm c) (nerveEquiv.symm c')).1
      ⟨fun e e' h => edge_map_injective_of_iso (nerveMap F) g α hα h, fun u => ?_⟩
    exact edge_map_surjective_of_iso (nerveMap F) g α hα hg u

/-- A functor between groupoids induces a weak homotopy equivalence between the nerves exactly
when it is an equivalence of categories. -/
theorem isWeakEquivalence_nerveMap_iff_of_groupoid (F : C ⥤ D) :
    IsWeakEquivalence (nerveMap F) ↔ F.IsEquivalence :=
  ⟨isEquivalence_of_isWeakEquivalence_nerveMap F,
    fun _ => isWeakEquivalence_nerveMap_of_isEquivalence F⟩

end Converse

/-! ### Nerves of groups -/

section Group

/-- The nerve of a monoid has one vertex, so every map between nerves of monoids that is
induced by a homomorphism is bijective on path components. -/
theorem bijective_mapπ₀_nerveMap_mapHom {M N : Type u} [Monoid M] [Monoid N] (f : M →* N) :
    Function.Bijective (SSet.mapπ₀ (nerveMap (SingleObj.mapHom M N f))) := by
  have hsub : ∀ (M : Type u) [Monoid M], Subsingleton (SSet.π₀ (nerve (SingleObj M))) := by
    intro M _
    refine ⟨fun a b => ?_⟩
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
    exact congrArg SSet.π₀.mk (nerveEquiv.injective (Subsingleton.elim _ _))
  have := hsub M
  have := hsub N
  exact ⟨fun a b _ => Subsingleton.elim a b, fun b =>
    ⟨SSet.π₀.mk (nerveEquiv.symm (SingleObj.star M)), Subsingleton.elim _ _⟩⟩

/-- A homomorphism of groups induces a weak homotopy equivalence between the nerves of the
groups exactly when it is bijective. -/
theorem isWeakEquivalence_nerveMap_mapHom_iff {G H : Type u} [Group G] [Group H] (f : G →* H) :
    IsWeakEquivalence (nerveMap (SingleObj.mapHom G H f)) ↔ Function.Bijective f := by
  refine (isWeakEquivalence_nerveMap_iff_of_groupoid _).trans
    ((isEquivalence_iff_essSurj_and_bijective _).trans
      ⟨fun h => ?_, fun h => ⟨fun d => ?_, fun c c' => ?_⟩⟩)
  · exact h.2 (SingleObj.star G) (SingleObj.star G)
  · exact ⟨SingleObj.star G, ⟨Iso.refl _⟩⟩
  · exact h

end Group

/-! ### A simplicial space with one object whose space of arrows is the nerve of a group -/

section EdgeCochain

/-- The pairs `i < j` of vertices of the standard `k`-simplex: its nondegenerate edges. -/
abbrev EdgePair (k : ℕ) : Type :=
  {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2}

variable (G : Type u) [Monoid G]

/-- Restriction of `G`-valued functions on the nondegenerate edges of a simplex along a monotone
map of vertices: an edge that the map collapses gets the value `1`. -/
def edgeCochainRestrict {k l : ℕ} (θ : Fin (l + 1) →o Fin (k + 1)) :
    (EdgePair k → G) →* (EdgePair l → G) where
  toFun g p := if h : θ p.1.1 < θ p.1.2 then g ⟨(θ p.1.1, θ p.1.2), h⟩ else 1
  map_one' := by
    funext p
    by_cases h : θ p.1.1 < θ p.1.2 <;> simp [h]
  map_mul' g g' := by
    funext p
    by_cases h : θ p.1.1 < θ p.1.2 <;> simp [h]

/-- The simplicial monoid of `G`-valued functions on the nondegenerate edges of the standard
simplices. In dimension `0` it is trivial and in dimension `1` it is `G`. -/
def edgeCochain : SimplexCategoryᵒᵖ ⥤ MonCat.{u} where
  obj n := MonCat.of (EdgePair n.unop.len → G)
  map θ := MonCat.ofHom (edgeCochainRestrict G θ.unop.toOrderHom)
  map_id n := by
    ext g p
    simp [edgeCochainRestrict, p.2]
  map_comp θ θ' := by
    ext g p
    have hmono := θ.unop.toOrderHom.monotone
    by_cases h : θ.unop.toOrderHom (θ'.unop.toOrderHom p.1.1) <
        θ.unop.toOrderHom (θ'.unop.toOrderHom p.1.2)
    · have h' : θ'.unop.toOrderHom p.1.1 < θ'.unop.toOrderHom p.1.2 :=
        lt_of_not_ge fun hc => absurd (hmono hc) (not_le.2 h)
      simp [edgeCochainRestrict, h, h']
    · by_cases h' : θ'.unop.toOrderHom p.1.1 < θ'.unop.toOrderHom p.1.2 <;>
        simp [edgeCochainRestrict, h, h']

/-- The simplicial space whose level `k` is the nerve of the monoid of `G`-valued functions on
the nondegenerate edges of the standard `k`-simplex. Its level `0` has one simplex in each
dimension and its level `1` is the nerve of the monoid of functions on one edge. -/
def edgeCochainNerve : SimplicialObject SSet.{u} :=
  edgeCochain G ⋙ MonCat.toCat ⋙ nerveFunctor

/-- Level `0` of the simplicial space of nerves has at most one simplex in each dimension. -/
theorem edgeCochainNerve_zero_subsingleton (n : SimplexCategoryᵒᵖ) :
    Subsingleton (((edgeCochainNerve G) _⦋0⦌).obj n) := by
  have hE : IsEmpty (EdgePair 0) := ⟨fun p => absurd p.2 (by simp)⟩
  have hM : Subsingleton (EdgePair 0 → G) := inferInstance
  have : Quiver.IsThin (SingleObj (EdgePair 0 → G)) := fun _ _ => hM
  change Subsingleton ((nerve (SingleObj (EdgePair 0 → G))).obj n)
  exact ⟨fun x y => nerve.ext_of_isThin (funext fun _ => Subsingleton.elim _ _)⟩

variable {G} {H : Type u} [Monoid H]

/-- A homomorphism of monoids induces a map of the simplicial monoids of functions on edges. -/
def edgeCochainMap (f : G →* H) : edgeCochain G ⟶ edgeCochain H where
  app n := MonCat.ofHom (f.compLeft _)
  naturality n m θ := by
    ext g
    funext p
    change f (if h : θ.unop.toOrderHom p.1.1 < θ.unop.toOrderHom p.1.2 then
      g ⟨(θ.unop.toOrderHom p.1.1, θ.unop.toOrderHom p.1.2), h⟩ else 1) =
      if h : θ.unop.toOrderHom p.1.1 < θ.unop.toOrderHom p.1.2 then
        f (g ⟨(θ.unop.toOrderHom p.1.1, θ.unop.toOrderHom p.1.2), h⟩) else 1
    split_ifs
    · rfl
    · exact f.map_one

/-- A homomorphism of monoids induces a map of the simplicial spaces of nerves. -/
def edgeCochainNerveMap (f : G →* H) : edgeCochainNerve G ⟶ edgeCochainNerve H :=
  Functor.whiskerRight (edgeCochainMap f) (MonCat.toCat ⋙ nerveFunctor)

/-- At level `1` the induced map is the map of nerves of the homomorphism between the monoids
of functions on one edge. -/
theorem edgeCochainNerveMap_app_one (f : G →* H) :
    (edgeCochainNerveMap f).app (op ⦋1⦌) =
      nerveMap (SingleObj.mapHom _ _ (f.compLeft (EdgePair 1))) :=
  rfl

/-- Composition with `f` on functions on the one edge of the `1`-simplex is bijective exactly
when `f` is bijective. -/
theorem bijective_compLeft_edgePair_one_iff (f : G →* H) :
    Function.Bijective (f.compLeft (EdgePair 1)) ↔ Function.Bijective f := by
  let e : EdgePair 1 := ⟨(0, 1), by decide⟩
  constructor
  · rintro ⟨hi, hs⟩
    refine ⟨fun a b hab => ?_, fun b => ?_⟩
    · exact congrFun (hi (a₁ := fun _ => a) (a₂ := fun _ => b) (funext fun _ => hab)) e
    · obtain ⟨g, hg⟩ := hs fun _ => b
      exact ⟨g e, congrFun hg e⟩
  · rintro ⟨hi, hs⟩
    exact ⟨fun g g' h => funext fun p => hi (congrFun h p), fun g' =>
      ⟨fun p => (hs (g' p)).choose, funext fun p => (hs (g' p)).choose_spec⟩⟩

end EdgeCochain

end HigherCat
