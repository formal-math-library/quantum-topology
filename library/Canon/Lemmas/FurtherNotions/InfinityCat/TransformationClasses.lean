import Canon.Lemmas.InfinityCat.CoherentNerveClasses
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.Straightening.HomotopyEdges
import Canon.Lemmas.InfinityCat.Straightening.InvertibleEdgeOver
import Canon.Lemmas.FurtherNotions.InfinityCat.StraighteningElements

/-!
# Natural transformations are maps of elements

Let `D` and `F` be diagrams of infinity-categories on a quasicategory `S`.  The natural
transformations from `D` to `F`, up to homotopy, are the maps over `S` from the elements of `D` to
those of `F` that preserve coCartesian edges, up to equivalence over `S`.  Composition of
transformations is composition of maps.

## Main results

* `FurtherNotions.homMk_nerveEdge_eq_iff_areNaturallyEquivalentOver`: homotopy of maps of coCartesian
  fibrations is equivalence over the base.
* `FurtherNotions.exists_transformationClasses`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory SimplicialCategory
open Opposite MonoidalClosed CoherentNerve InfinityFoundations
open InfinityCat InfinityCat.CatTransfer InfinityCat.Straightening

namespace FurtherNotions

variable {S : SSet.{u}}

/-- Maps over the base that are equivalent over it are joined by an edge of the mapping complex, if
one of them preserves coCartesian edges. -/
theorem exists_edge_of_areNaturallyEquivalentOver {X Y : Over S}
    (hY : IsCoCartesianFibration Y.hom) {φ ψ : X ⟶ Y} (hφ : PreservesCoCartesianEdges φ)
    (h : AreNaturallyEquivalentOver Y.hom φ.left ψ.left) :
    ∃ e ∈ (coCartesianMappingSpace X Y).obj (op ⦋1⦌), (sHom X Y).δ 1 e = homEquiv' X Y φ ∧
      (sHom X Y).δ 0 e = homEquiv' X Y ψ := by
  obtain ⟨H, hH, h₀, h₁⟩ := (areNaturallyEquivalentOver_iff_isVerticalHomotopy hY).1 h
  have hHc : H ≫ Y.hom = fst _ _ ≫ X.hom := hH.comp_eq.trans (congrArg (fst _ _ ≫ ·) (Over.w φ))
  refine ⟨overSHomOfMap H hHc, (mem_coCartesianMappingSpace_iff hY _).2 fun x hx => ?_, ?_, ?_⟩
  · refine hH.isCoCartesianEdge_app hY x.1 ?_ x.2
    rw [h₀]
    rcases hx with hx | ⟨z, hz⟩
    · exact hφ _ hx
    · rw [hz, σ_naturality_apply]
      exact isCoCartesianEdge_degenerateEdge hY _
  · refine Subtype.ext (Functor.HomObj.ext ?_)
    funext m t
    obtain rfl : t = (m.unop.const ⦋0⦌ 0).op := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    ext x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ m) x
  · refine Subtype.ext (Functor.HomObj.ext ?_)
    funext m t
    obtain rfl : t = (m.unop.const ⦋0⦌ 0).op := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    ext x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ m) x

/-- **Two maps of coCartesian fibrations are homotopic exactly when they are equivalent over the
base.** -/
theorem homMk_nerveEdge_eq_iff_areNaturallyEquivalentOver {X Y : (coCartesianSubcategory S).Obj}
    (f g : X ⟶ Y) :
    Truncated.HomotopyCategory.homMk (nerveEdge f).toTruncated =
        Truncated.HomotopyCategory.homMk (nerveEdge g).toTruncated ↔
      AreNaturallyEquivalentOver Y.1.hom f.1.left g.1.left := by
  have : Quasicategory (SimplicialNerve (coCartesianSubcategory S).Obj) :=
    quasicategory_coCartesianFibrationCategory S
  refine eq_comm.trans ((homMk_nerveEdge_eq_iff f g).trans ⟨fun ⟨e, he₁, he₀⟩ => ?_, fun h => ?_⟩)
  · exact areNaturallyEquivalentOver_of_invertible Y.2 e.1 (isInvertibleEdge_of_edge_eq
      (ConcreteCategory.congr_hom ((sHom _ _).map_id _) _) (e.2.1 (𝟙 _)))
      (congrArg Subtype.val he₁) (congrArg Subtype.val he₀)
  · obtain ⟨e, he, he₁, he₀⟩ := exists_edge_of_areNaturallyEquivalentOver Y.2
      ((homEquiv'_mem_coCartesianMappingSpace_iff _).1 f.2) h
    exact ⟨⟨e, he⟩, Subtype.ext he₁, Subtype.ext he₀⟩

/-- The class of a composite is the composite of the classes. -/
theorem homMk_nerveEdge_comp {C : Type*} [Category.{u} C] [SimplicialCategory C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    Truncated.HomotopyCategory.homMk (nerveEdge (f ≫ g)).toTruncated =
      Truncated.HomotopyCategory.homMk (nerveEdge f).toTruncated ≫
        Truncated.HomotopyCategory.homMk (nerveEdge g).toTruncated := by
  have h : ∀ (i : Fin 3) {A B : C} (k : A ⟶ B),
      (nerve C).δ i (ComposableArrows.mk₂ f g) = ComposableArrows.mk₁ k →
        (SimplicialNerve C).δ i ((ofNerve C).app _ (ComposableArrows.mk₂ f g)) =
          (nerveEdge k).edge := fun i _ _ k hk =>
    (δ_naturality_apply (ofNerve C) i _).symm.trans (congrArg _ hk)
  exact (Truncated.HomotopyCategory.homMk_comp_homMk (SSet.Edge.CompStruct.mk
    ((ofNerve C).app _ (ComposableArrows.mk₂ f g)) (h 2 f (nerve.δ₂_mk₂_eq f g))
      (h 0 g (nerve.δ₀_mk₂_eq f g)) (h 1 (f ≫ g) (nerve.δ₁_mk₂_eq f g))).toTruncated).symm

/-- Composition with equivalences over the base identifies no maps that are not equivalent. -/
theorem areNaturallyEquivalentOver_conj_iff {P Q X Y : SSet.{u}} {p : P ⟶ S} {q : Q ⟶ S}
    {t : Y ⟶ S} (hq : IsCoCartesianFibration q) [InnerFibration t] {a : P ⟶ X} {a' : X ⟶ P}
    {b : Q ⟶ Y} {b' : Y ⟶ Q} (hb : b ≫ t = q) (hb' : b' ≫ q = t)
    (ha : AreNaturallyEquivalentOver p (𝟙 P) (a ≫ a'))
    (hbb : AreNaturallyEquivalentOver q (𝟙 Q) (b ≫ b')) {g g' : P ⟶ Q} (hg : g ≫ q = p)
    (hg' : g' ≫ q = p) :
    AreNaturallyEquivalentOver t (a' ≫ g ≫ b) (a' ≫ g' ≫ b) ↔
      AreNaturallyEquivalentOver q g g' := by
  have := hq.1
  refine ⟨fun h => ?_, fun h => areNaturallyEquivalentOver_comp_left a'
    (areNaturallyEquivalentOver_comp_right b hb h)⟩
  have key : ∀ {k : P ⟶ Q}, k ≫ q = p →
      AreNaturallyEquivalentOver q k (a ≫ (a' ≫ k ≫ b) ≫ b') := fun {k} hk => by
    have h₁ := areNaturallyEquivalentOver_comp_right (r := q) k hk ha
    have h₂ := areNaturallyEquivalentOver_comp_left ((a ≫ a') ≫ k) hbb
    rw [Category.id_comp] at h₁
    rw [Category.comp_id] at h₂
    simpa only [Category.assoc] using areNaturallyEquivalentOver_trans hq h₁ h₂
  exact areNaturallyEquivalentOver_trans hq (key hg) (areNaturallyEquivalentOver_trans hq
    (areNaturallyEquivalentOver_comp_left a (areNaturallyEquivalentOver_comp_right b' hb' h))
      (areNaturallyEquivalentOver_symm hq (key hg')))

/-- Composites through an equivalence over the base are equivalent to those without it. -/
theorem areNaturallyEquivalentOver_comp_comp {P Q R W Y Z : SSet.{u}} {q : Q ⟶ S} {r : W ⟶ S}
    [InnerFibration r] {b : Q ⟶ Y} {b' : Y ⟶ Q} (hb : AreNaturallyEquivalentOver q (𝟙 Q) (b ≫ b'))
    (i : Z ⟶ P) (g : P ⟶ Q) (h : Q ⟶ R) (j : R ⟶ W) (hj : (h ≫ j) ≫ r = q) :
    AreNaturallyEquivalentOver r (i ≫ (g ≫ h) ≫ j) ((i ≫ g ≫ b) ≫ b' ≫ h ≫ j) := by
  have key := areNaturallyEquivalentOver_comp_left (i ≫ g)
    (areNaturallyEquivalentOver_comp_right (h ≫ j) hj hb)
  simpa only [Category.assoc, Category.id_comp] using key

/-- A map is equivalent to its composite with equivalences over the base and their inverses. -/
theorem areNaturallyEquivalentOver_conj_conj {P Q X Y : SSet.{u}} {r : X ⟶ S} {t : Y ⟶ S}
    (ht : IsCoCartesianFibration t) {a : P ⟶ X} {a' : X ⟶ P} {b : Q ⟶ Y} {b' : Y ⟶ Q}
    (ha : AreNaturallyEquivalentOver r (a' ≫ a) (𝟙 X))
    (hb : AreNaturallyEquivalentOver t (b' ≫ b) (𝟙 Y)) {φ : X ⟶ Y} (hφ : φ ≫ t = r) :
    AreNaturallyEquivalentOver t (a' ≫ (a ≫ φ ≫ b') ≫ b) φ := by
  have := ht.1
  have h₁ := areNaturallyEquivalentOver_comp_left (a' ≫ a ≫ φ) hb
  have h₂ := areNaturallyEquivalentOver_comp_right (r := t) φ hφ ha
  rw [Category.comp_id] at h₁
  rw [Category.id_comp, Category.assoc] at h₂
  simpa only [Category.assoc] using areNaturallyEquivalentOver_trans ht h₁ h₂

/-- Equal families of objects have the same morphisms. -/
theorem exists_bijective_hom {C O : Type*} [Category C] {P Q : O → C} (h : ∀ D, P D = Q D) :
    ∃ c : ∀ {D F : O}, (Q D ⟶ Q F) → (P D ⟶ P F), (∀ D F, Function.Bijective (@c D F)) ∧
      ∀ {D F G : O} (f : Q D ⟶ Q F) (g : Q F ⟶ Q G), c (f ≫ g) = c f ≫ c g := by
  obtain rfl : P = Q := funext h
  exact ⟨fun f => f, fun _ _ => Function.bijective_id, fun _ _ => rfl⟩

/-- The elements of a diagram, as a simplicial set over the base. -/
noncomputable abbrev elementsOver (D : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ CatInfty.{u}) :
    Over S :=
  Over.mk (catElements.proj D)

/-- The elements of a diagram are equivalent over the base to the fibration that a map takes it to,
with inverse equivalences that preserve coCartesian edges, when there is any equivalence. -/
theorem exists_object_elements
    {E : (ihom (SSet.uliftFunctor.{u + 1, u}.obj S)).obj CatInfty.{u} ⟶
      coCartesianFibrationCategory S} (D : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ CatInfty.{u})
    (h : ∃ g : catElements D ⟶ (coCartesianFibrationCategory.toOver
      (E.app _ (MapEdge.mapVertex D))).left, IsEquivalenceOver (catElements.proj D)
        (coCartesianFibrationCategory.toOver (E.app _ (MapEdge.mapVertex D))).hom g) :
    ∃ (X : {X : Over S // IsCoCartesianFibration X.hom}) (a : elementsOver D ⟶ X.1)
      (a' : X.1 ⟶ elementsOver D), E.app _ (MapEdge.mapVertex D) =
        objVertex (show (coCartesianSubcategory S).Obj from X) ∧
      PreservesCoCartesianEdges a ∧ PreservesCoCartesianEdges a' ∧
      AreNaturallyEquivalentOver (catElements.proj D) (𝟙 _) (a.left ≫ a'.left) ∧
      AreNaturallyEquivalentOver X.1.hom (a'.left ≫ a.left) (𝟙 _) := by
  obtain ⟨X, hX⟩ := exists_eq_vertexOf (C := (coCartesianSubcategory S).Obj)
    (E.app _ (MapEdge.mapVertex D))
  rw [hX] at h
  obtain ⟨a, ha⟩ := h
  obtain ⟨h, hc, a', h', hc', h₁, h₂⟩ :=
    exists_inverse_preserving (isCoCartesianFibration_catElementsProj D) X.2 ha
  exact ⟨X, Over.homMk a h, Over.homMk a' h', hX, hc, hc', h₁, h₂⟩

/-- **Natural transformations between diagrams of infinity-categories are maps of elements.**
Up to homotopy the transformations are the maps that preserve coCartesian edges, up to equivalence
over the base, and composites are composites. -/
theorem exists_transformationClasses (S : SSet.{u}) [Quasicategory S] :
    ∃ Φ : ∀ D F : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ CatInfty.{u},
        {g : elementsOver D ⟶ elementsOver F // PreservesCoCartesianEdges g} →
          (Truncated.HomotopyCategory.mk (V := (truncation 2).obj
              (sHom (SSet.uliftFunctor.{u + 1, u}.obj S) CatInfty.{u})) (MapEdge.mapVertex D) ⟶
            Truncated.HomotopyCategory.mk (MapEdge.mapVertex F)),
      (∀ D F, Function.Surjective (Φ D F)) ∧
      (∀ D F g g', Φ D F g = Φ D F g' ↔
        AreNaturallyEquivalentOver (catElements.proj F) g.1.left g'.1.left) ∧
      ∀ D F G g h, Φ D G ⟨g.1 ≫ h.1, fun e he => h.2 _ (g.2 e he)⟩ = Φ D F g ≫ Φ F G h := by
  obtain ⟨e, he, -, hobj⟩ := exists_straightening_elements.{u}
  have : Quasicategory CatInfty.{u} := quasicategory_catInfty
  have := quasicategory_coCartesianFibrationCategory S
  have : Quasicategory (SimplicialNerve (coCartesianSubcategory S).Obj) := this
  have hH := isEquivalence_hoFunctor_map (he S)
  let H := (hoFunctor.map (e S)).toFunctor
  choose X a a' hX ha ha' haa haa' using fun D => exists_object_elements (E := e S) D (hobj S D)
  let Y (D : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ CatInfty.{u}) : (coCartesianSubcategory S).Obj :=
    X D
  let L {D F : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ CatInfty.{u}}
      (g : {g : elementsOver D ⟶ elementsOver F // PreservesCoCartesianEdges g}) : Y D ⟶ Y F :=
    ⟨a' D ≫ g.1 ≫ a F, (homEquiv'_mem_coCartesianMappingSpace_iff _).2 fun e he =>
      ha F _ (g.2 _ (ha' D e he))⟩
  have hL : ∀ {D F} (g g' : {g : elementsOver D ⟶ elementsOver F // PreservesCoCartesianEdges g}),
      Truncated.HomotopyCategory.homMk (nerveEdge (L g)).toTruncated =
        Truncated.HomotopyCategory.homMk (nerveEdge (L g')).toTruncated ↔
          AreNaturallyEquivalentOver (catElements.proj F) g.1.left g'.1.left := fun {D F} g g' => by
    have := (X F).2.1
    exact (homMk_nerveEdge_eq_iff_areNaturallyEquivalentOver (L g) (L g')).trans
      (areNaturallyEquivalentOver_conj_iff (isCoCartesianFibration_catElementsProj F)
        (Over.w (a F)) (Over.w (a' F)) (haa D) (haa F) (Over.w g.1) (Over.w g'.1))
  obtain ⟨c, hc, hcc⟩ := exists_bijective_hom (fun D => congrArg (fun v =>
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj (coCartesianFibrationCategory S)) v)
      (hX D) : ∀ D, H.obj (Truncated.HomotopyCategory.mk (MapEdge.mapVertex D)) =
        Truncated.HomotopyCategory.mk (V := (truncation 2).obj (coCartesianFibrationCategory S))
          (objVertex (Y D)))
  refine ⟨fun D F g => H.preimage (c (Truncated.HomotopyCategory.homMk
    (nerveEdge (L g)).toTruncated)), fun D F m => ?_, fun D F g g' => ?_,
      fun D F G g h => H.map_injective ?_⟩
  · obtain ⟨k, hk⟩ := (hc D F).2 (H.map m)
    obtain ⟨ε, rfl⟩ := TwoCells.exists_homMk_eq
      (E := SimplicialNerve (coCartesianSubcategory S).Obj) k
    obtain ⟨φ, hφ⟩ := exists_nerveEdge_eq ε
    obtain rfl : nerveEdge φ = ε := SSet.Edge.ext hφ
    refine ⟨⟨a D ≫ φ.1 ≫ a' F, fun e he => ha' F _
      ((homEquiv'_mem_coCartesianMappingSpace_iff _).1 φ.2 _ (ha D e he))⟩, H.map_injective
        ((H.map_preimage _).trans (Eq.trans (congrArg c ?_) hk))⟩
    exact (homMk_nerveEdge_eq_iff_areNaturallyEquivalentOver _ _).2
      (areNaturallyEquivalentOver_conj_conj (X F).2 (haa' D) (haa' F) (Over.w φ.1))
  · refine Iff.trans ⟨fun h => (hc D F).1 ?_, fun h => congrArg (fun k => H.preimage (c k)) h⟩
      (hL g g')
    exact (H.map_preimage _).symm.trans ((congrArg H.map h).trans (H.map_preimage _))
  · refine (H.map_preimage _).trans (Eq.trans ?_ (H.map_comp _ _).symm)
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (H.map_preimage _) (H.map_preimage _)).symm
    refine Eq.trans (congrArg c ?_) (hcc _ _)
    refine Eq.trans ?_ (homMk_nerveEdge_comp (L g) (L h))
    have := (X G).2.1
    exact (homMk_nerveEdge_eq_iff_areNaturallyEquivalentOver _ _).2
      (areNaturallyEquivalentOver_comp_comp (haa F) _ _ _ _ (Over.w (h.1 ≫ a G)))

end FurtherNotions
