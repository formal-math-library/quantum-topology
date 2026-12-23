import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianTransfer
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.DiscreteSpacesEquivalence
import Canon.Lemmas.InfinityCat.FunctorNerve
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Functors with discrete values

A space joined to a discrete one by an invertible edge is determined by its components: the map
to components is invertible there, arrows between two such spaces are the maps of their
components, and two functors with such values are naturally equivalent when their components are
naturally isomorphic.

## Main results

* `InfinityCat.isInvertibleEdge_componentsEdge`
* `InfinityCat.bijective_componentsOfEdge`
* `InfinityCat.areNaturallyEquivalent_of_componentsIso`
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

/-- The vertex of the discrete space of a set. -/
abbrev discreteSpaceVertex (T : Type u) : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌ :=
  discreteMap.app (op ⦋0⦌) ((nerveEquiv (C := Type u)).symm T)

/-- The arrow from a space to the discrete space of its components. -/
def componentsEdge (x : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌) :
    Edge x ((componentsMap ≫ discreteMap).app _ x) :=
  componentEdge componentsTransformation ι₀_componentsTransformation
    ι₁_componentsTransformation x

/-- The arrows to components are natural. -/
theorem componentsEdge_natural {x y : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌} (e : Edge x y) :
    HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk (componentsEdge y).toTruncated =
      HomotopyCategory.homMk (componentsEdge x).toTruncated ≫
        HomotopyCategory.homMk (e.map (componentsMap ≫ discreteMap)).toTruncated := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have key : ∀ {q₀ q₁ : SSet.infinityCategoryOfSpaces.{u} ⟶ SSet.infinityCategoryOfSpaces.{u}}
      (h₀ : ι₀ ≫ componentsTransformation = q₀)
      (h₁ : ι₁ ≫ componentsTransformation = q₁),
      HomotopyCategory.homMk (e.map q₀).toTruncated ≫
          HomotopyCategory.homMk (componentEdge _ h₀ h₁ y).toTruncated =
        HomotopyCategory.homMk (componentEdge _ h₀ h₁ x).toTruncated ≫
          HomotopyCategory.homMk (e.map q₁).toTruncated := by
    rintro q₀ q₁ rfl rfl
    exact ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨homotopyUpper _ e⟩).trans
      ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨homotopyLower _ e⟩).symm
  exact key ι₀_componentsTransformation ι₁_componentsTransformation

/-- The map of the components of a constant simplicial set is a homotopy equivalence. -/
theorem isHomotopyEquivalence_componentsUnit_discrete (T : Type u) :
    IsHomotopyEquivalence (componentsUnit (DerivedGeometry.discreteKanComplex.obj T)).hom := by
  have : IsIso (componentsUnit (DerivedGeometry.discreteKanComplex.obj T)).hom := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    have key : ∀ t : T, NerveComponents.comp
        (DerivedGeometry.discreteKanComplex.obj T).obj (d := n) t =
          (componentsConstantIso.app T).inv t := fun t =>
      ((NerveComponents.comp_map (Y := (DerivedGeometry.discreteKanComplex.obj T).obj) (d := n)
        (SimplexCategory.const ⦋0⦌ n.unop 0).op t).symm.trans
          (NerveComponents.comp_vertex _) :)
    refine ⟨fun a b h => ?_, fun c => ⟨(componentsConstantIso.app T).hom c, ?_⟩⟩
    · exact (componentsConstantIso.app T).toEquiv.symm.injective
        ((key a).symm.trans (h.trans (key b)))
    · exact (key _).trans ((componentsConstantIso.app T).toEquiv.symm_apply_apply c)
  exact DerivedGeometry.isHomotopyEquivalence_of_isIso _

/-- The arrow to components is invertible at a space joined to a discrete one by an invertible
edge. -/
theorem isInvertibleEdge_componentsEdge {x : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌} {T : Type u}
    {e : Edge x (discreteSpaceVertex T)} (he : IsInvertibleEdge e) :
    IsInvertibleEdge (componentsEdge x) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have hT : IsInvertibleEdge (componentsEdge (discreteSpaceVertex T)) :=
    isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (component_eq_app_σ _ _)
      (isInvertibleEdge_mk'_of_isInvertibleEdge (isInvertibleEdge_componentsTransformation _
        (isHomotopyEquivalence_componentsUnit_discrete T)))
  rw [CoreKan.isInvertibleEdge_iff_isIso] at hT ⊢
  have h₁ := (CoreKan.isInvertibleEdge_iff_isIso e).1 he
  have h₂ := (CoreKan.isInvertibleEdge_iff_isIso _).1 (he.map (componentsMap ≫ discreteMap))
  have h := componentsEdge_natural e
  exact IsIso.of_isIso_fac_right (h := _) h.symm

/-- The map of components of an arrow of spaces. -/
abbrev componentsOfEdge {x y : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌} (e : Edge x y) :
    nerveEquiv (C := Type u) (componentsMap.app (op ⦋0⦌) x) ⟶
      nerveEquiv (C := Type u) (componentsMap.app (op ⦋0⦌) y) :=
  nerve.homEquiv (e.map componentsMap)

/-- Arrows of spaces in one class have one map of components. -/
theorem componentsOfEdge_congr {x y : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌} {e e' : Edge x y}
    (h : HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk e'.toTruncated) :
    componentsOfEdge e = componentsOfEdge e' := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨s⟩ : Nonempty (Edge.CompStruct e (Edge.id y) e') := by
    rw [TwoCells.nonempty_compStruct_iff, ← h]
    exact (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)
  refine ((nerve.homEquiv_comp (s.map componentsMap)).symm.trans ?_).symm
  exact (congrArg (_ ≫ ·) ((congrArg nerve.homEquiv (Edge.map_id y componentsMap)).trans
    (nerve.homEquiv_id _))).trans (Category.comp_id _)

/-- The map of components of a composite. -/
theorem componentsOfEdge_comp {x y z : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌} {a : Edge x y}
    {b : Edge y z} {c : Edge x z}
    (h : HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated =
      HomotopyCategory.homMk c.toTruncated) :
    componentsOfEdge a ≫ componentsOfEdge b = componentsOfEdge c := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff a b c).2 h
  exact nerve.homEquiv_comp (s.map componentsMap)

/-- Between spaces joined to discrete ones by invertible edges, arrows are the maps of their
components. -/
theorem bijective_componentsOfEdge {x y : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌} {S T : Type u}
    {s : Edge x (discreteSpaceVertex S)} (hs : IsInvertibleEdge s)
    {t : Edge y (discreteSpaceVertex T)} (ht : IsInvertibleEdge t) :
    (∀ e e' : Edge x y, componentsOfEdge e = componentsOfEdge e' →
      HomotopyCategory.homMk e.toTruncated = HomotopyCategory.homMk e'.toTruncated) ∧
    Function.Surjective (componentsOfEdge : Edge x y → _) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have hx := (CoreKan.isInvertibleEdge_iff_isIso _).1 (isInvertibleEdge_componentsEdge hs)
  have hy := (CoreKan.isInvertibleEdge_iff_isIso _).1 (isInvertibleEdge_componentsEdge ht)
  refine ⟨fun e e' h => ?_, fun g => ?_⟩
  · have k : e.map (componentsMap ≫ discreteMap) = e'.map (componentsMap ≫ discreteMap) := by
      refine Edge.ext ?_
      exact congrArg (discreteMap.app _)
        (((FunctorNerve.edge_eq_mk₁ (e.map componentsMap)).trans
          (congrArg ComposableArrows.mk₁ h)).trans
            (FunctorNerve.edge_eq_mk₁ (e'.map componentsMap)).symm)
    rw [← cancel_mono (HomotopyCategory.homMk (componentsEdge y).toTruncated),
      componentsEdge_natural, componentsEdge_natural, k]
  · let G : Edge ((componentsMap ≫ discreteMap).app _ x)
        ((componentsMap ≫ discreteMap).app _ y) :=
      (nerve.homEquiv.symm g).map discreteMap
    obtain ⟨m, hm⟩ := TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk (componentsEdge x).toTruncated ≫
        HomotopyCategory.homMk G.toTruncated ≫
        @inv _ _ _ _ _ hy)
    refine ⟨m, ?_⟩
    have k : HomotopyCategory.homMk (m.map (componentsMap ≫ discreteMap)).toTruncated =
        HomotopyCategory.homMk G.toTruncated := by
      rw [← cancel_epi (HomotopyCategory.homMk (componentsEdge x).toTruncated),
        ← componentsEdge_natural, hm, Category.assoc, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id]
    have key : ∀ {a b : (nerve (Type u) : SSet.{u + 1}) _⦋0⦌} (f : Edge a b),
        componentsOfEdge (f.map discreteMap) =
          (DerivedGeometry.discreteKanComplex ⋙ componentsFunctor).map (nerve.homEquiv f) := by
      intro a b f
      obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
      obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
      obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective f
      rw [nerve.homEquiv_edgeMk]
      refine eq_of_heq (HEq.trans (FunctorNerve.heq_homEquiv _
        ((nerve.edgeMk f).map (nerveMap (DerivedGeometry.discreteKanComplex ⋙ componentsFunctor)))
        ?_) (heq_of_eq (nerve.homEquiv_edgeMk_map_nerveMap _ _)))
      exact ConcreteCategory.congr_hom (NatTrans.congr_app discreteMap_comp_componentsMap _) _
    have h := componentsOfEdge_congr k
    replace h := ((key (m.map componentsMap)).symm.trans h).trans
      ((key (nerve.homEquiv.symm g)).trans (congrArg _ (nerve.homEquiv.apply_symm_apply g)))
    have e : ∀ {A B : Type u} (f : A ⟶ B), f = (componentsConstantIso.app A).inv ≫
        (DerivedGeometry.discreteKanComplex ⋙ componentsFunctor).map f ≫
          (componentsConstantIso.app B).hom := fun f => by
      rw [Iso.app_hom, componentsConstantIso.hom.naturality, Iso.app_inv,
        Iso.inv_hom_id_app_assoc]
      rfl
    rw [e (componentsOfEdge m), e g, ← h]

/-- Functors with values joined to discrete spaces by invertible edges are naturally equivalent
when their components are naturally isomorphic. -/
theorem areNaturallyEquivalent_of_componentsIso {K : SSet.{u + 1}}
    (H H' : K ⟶ SSet.infinityCategoryOfSpaces.{u})
    (hH : ∀ k, ∃ (T : Type u) (e : Edge (H.app _ k) (discreteSpaceVertex T)), IsInvertibleEdge e)
    (hH' : ∀ k, ∃ (T : Type u) (e : Edge (H'.app _ k) (discreteSpaceVertex T)),
      IsInvertibleEdge e)
    (θ : ∀ k : K _⦋0⦌, nerveEquiv (C := Type u) (componentsMap.app (op ⦋0⦌) (H.app _ k)) ⟶
      nerveEquiv (C := Type u) (componentsMap.app (op ⦋0⦌) (H'.app _ k)))
    (hθ : ∀ k, IsIso (θ k))
    (hnat : ∀ {j k : K _⦋0⦌} (e : Edge j k),
      componentsOfEdge (e.map H) ≫ θ k = θ j ≫ componentsOfEdge (e.map H')) :
    AreNaturallyEquivalent H H' := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  have hη : ∀ (G : K ⟶ SSet.infinityCategoryOfSpaces.{u})
      (_ : ∀ k, ∃ (T : Type u) (e : Edge (G.app _ k) (discreteSpaceVertex T)), IsInvertibleEdge e),
      AreNaturallyEquivalent G ((G ≫ componentsMap) ≫ discreteMap) := fun G hG => by
    refine ⟨G ▷ (Δ[1] : SSet.{u + 1}) ≫ componentsTransformation.{u}, ?_, ?_, fun k => ?_⟩
    · exact (ι₀_comp_assoc G componentsTransformation).trans
        ((congrArg (G ≫ ·) ι₀_componentsTransformation).trans (Category.comp_id _))
    · exact (ι₁_comp_assoc G componentsTransformation).trans
        ((congrArg (G ≫ ·) ι₁_componentsTransformation).trans (Category.assoc _ _ _).symm)
    · obtain ⟨T, e, he⟩ := hG k
      refine isInvertibleEdge_of_edge_eq (f := componentsEdge (G.app _ k)) ?_
        (isInvertibleEdge_componentsEdge he)
      refine (component_eq_app_σ componentsTransformation (G.app _ k)).symm.trans ?_
      refine congrArg SSet.yonedaEquiv ?_
      exact ((lift_whiskerRight_assoc _ (𝟙 (Δ[1] : SSet.{u + 1})) _
        componentsTransformation.{u}).trans
        (congrArg (fun c : (Δ[1] : SSet.{u + 1}) ⟶ SSet.infinityCategoryOfSpaces.{u} =>
          lift c (𝟙 Δ[1]) ≫ componentsTransformation)
          (SSet.const_comp.{u + 1} (X := (Δ[1] : SSet.{u + 1})) k G))).symm
  obtain ⟨L, h₀, h₁, hL⟩ := exists_cylinder_of_natural.{u + 1, u} (H ≫ componentsMap)
    (H' ≫ componentsMap) θ hnat
  have hC : AreNaturallyEquivalent (H ≫ componentsMap) (H' ≫ componentsMap) :=
    ⟨L, h₀, h₁, fun k => by
      have hi : IsInvertibleEdge (componentEdge L h₀ h₁ k) := by
        exact (isInvertibleEdge_iff_isIso_homEquiv _).2 ((hL k).symm ▸ hθ k)
      exact isInvertibleEdge_of_edge_eq (f := componentEdge L h₀ h₁ k)
        (component_eq_app_σ L k).symm hi⟩
  exact (hη H hH).trans ((hC.comp_right discreteMap).trans (hη H' hH').symm)

end InfinityCat
