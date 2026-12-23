import Canon.Lemmas.CategoryTheory.FiberedCategory.CartesianOfLocalization
import Canon.Lemmas.InfinityCat.CartesianFactor
import Canon.Lemmas.InfinityCat.LocalizationDescent
import Canon.Lemmas.InfinityCat.RelativeLocalization.FibreLift
import Canon.Lemmas.InfinityCat.RelativeLocalization.Transport
import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy

/-!
# Cartesian edges of localised opfibrations from derived counits

Let `p : D ⥤ I` be an opfibration, `L` a localisation of its nerve at a stable class `W` of
vertical arrows over the nerve of `I`, and let transport along `φ : i ⟶ j` have on the fibres a
functor back with a zigzag in place of a unit and a natural counit whose triangle composites are
in `W`.  Then a transported arrow followed by the counit goes to a Cartesian edge, as soon as its
target has some Cartesian edge over `φ`.

## Main results

* `InfinityCat.RelativeLocalization.isCartesianEdge_app_mk₁_of_zigzag`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

variable {D I : Type (u + 1)} [Category.{u} D] [Category.{u} I]

/-- The functor to the homotopy category of a map of the nerve over a nerve lies over the base. -/
theorem nerveToHo_comp_map_comp_indexFunctor {E : SSet.{u + 1}} {p : D ⥤ I} {L : nerve D ⟶ E}
    {q : E ⟶ nerve I} (hLq : L ≫ q = nerveMap p) :
    (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L)) ⋙ indexFunctor q = p := by
  rw [Functor.assoc, mapHomotopyCategory_comp_indexFunctor, hLq]
  refine Arrow.functor_ext fun a b f => ?_
  change Arrow.mk ((indexFunctor (nerveMap p)).map
    (HomotopyCategory.homMk (nerve.edgeMk f).toTruncated)) = Arrow.mk (p.map f)
  refine (congrArg Arrow.mk (indexFunctor_map (nerveMap p) (nerve.edgeMk f))).trans ?_
  exact ComposableArrows.arrowEquiv.symm.injective ((mk₁_arrowBelow _ _).trans
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))

/-- Functors to a fibre with one composite with the inclusion are equal. -/
theorem fiber_functor_ext {C 𝒳 𝒮 : Type*} [Category C] [Category 𝒳] [Category 𝒮] {P : 𝒳 ⥤ 𝒮}
    {S : 𝒮} {F G : C ⥤ P.Fiber S}
    (h : F ⋙ Functor.Fiber.fiberInclusion = G ⋙ Functor.Fiber.fiberInclusion) : F = G := by
  refine CategoryTheory.Functor.ext (fun x => Subtype.ext (Functor.congr_obj h x)) fun x y f => ?_
  refine Functor.Fiber.hom_ext ?_
  simp only [Functor.map_comp, eqToHom_map]
  erw [eqToHom_map]
  exact Functor.congr_hom h f

namespace RelativeLocalization

variable {p : D ⥤ I} {W : MorphismProperty D} {E : SSet.{u + 1}} [Quasicategory E]
  {L : nerve D ⟶ E} {q : E ⟶ nerve I}

/-- **A transported arrow followed by a derived counit gives a Cartesian edge.** -/
theorem isCartesianEdge_app_mk₁_of_zigzag (hp : ∀ (d : D) {i : I} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ)
    (hW : IsStableVertical p W) (hLq : L ≫ q = nerveMap p)
    (hL : IsLocalizationAt (nerveEdges W) L) {i j : I} {φ : i ⟶ j}
    (F : p.Fiber i ⥤ p.Fiber j) (G : p.Fiber j ⥤ p.Fiber i)
    (η : (Functor.Fiber.fiberInclusion : p.Fiber i ⥤ D) ⟶ F ⋙ Functor.Fiber.fiberInclusion)
    (hη : ∀ X, p.IsStronglyCocartesian φ (η.app X))
    (hG : ∀ ⦃X Y : p.Fiber j⦄ (g : X ⟶ Y), W g.1 → W (G.map g).1)
    {R₀ : p.Fiber i ⥤ p.Fiber i} (τ : R₀ ⟶ 𝟭 _) (hτ : ∀ X, W (τ.app X).1) (ρ : R₀ ⟶ F ⋙ G)
    (c : G ⋙ F ⟶ 𝟭 _) (h₁ : ∀ X, F.map (ρ.app X) ≫ c.app (F.obj X) = F.map (τ.app X))
    (z : p.Fiber j) (h₂ : W (ρ.app (G.obj z) ≫ G.map (c.app z)).1)
    (he : ∃ e : E _⦋1⦌, E.δ 0 e = L.app (op ⦋0⦌) (nerveEquiv.symm z.1) ∧
      q.app _ e = ComposableArrows.mk₁ φ ∧ SSet.IsCartesianEdge q e) :
    SSet.IsCartesianEdge q
      (L.app _ (ComposableArrows.mk₁ (η.app (G.obj z) ≫ (c.app z).1))) := by
  have hq : IsCoCartesianFibration q := (exists_fibre_localization hp hW hLq hL).1
  have := hq.1
  let H : D ⥤ _ := nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L)
  let P := indexFunctor q
  have hHP : H ⋙ P = p := nerveToHo_comp_map_comp_indexFunctor hLq
  have hconst : ∀ t : I, ((Functor.Fiber.fiberInclusion : p.Fiber t ⥤ D) ⋙ H) ⋙ P =
      (Functor.const _).obj t := fun t => by
    rw [Functor.assoc, hHP, Functor.Fiber.fiberInclusion_comp_eq_const]
  let GA : p.Fiber i ⥤ P.Fiber i := Functor.Fiber.inducedFunctor (hconst i)
  let GB : p.Fiber j ⥤ P.Fiber j := Functor.Fiber.inducedFunctor (hconst j)
  -- the functors to the fibres are localisations
  have hloc : ∀ t : I, (Functor.Fiber.inducedFunctor (hconst t)).IsLocalization
      (W.inverseImage (Functor.Fiber.fiberInclusion : p.Fiber t ⥤ D)) := fun t => by
    let s : (nerve I) _⦋0⦌ := nerveEquiv.symm t
    let l : nerve (p.Fiber t) ⟶ (fibre q s : SSet.{u + 1}) := fibreLift hLq t
    have : Quasicategory (fibre q s : SSet.{u + 1}) := quasicategory_fibre q s
    have := isEquivalence_fibreToFiber q s
    have : (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map l)).IsLocalization
        (W.inverseImage (Functor.Fiber.fiberInclusion : p.Fiber t ⥤ D)) :=
      isLocalization_nerveToHo_comp (isLocalizationAt_fibreLift hp hW hLq hL t)
    let K : p.Fiber t ⥤ P.Fiber t :=
      (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map l)) ⋙ fibreToFiber q s
    have hK : K.IsLocalization (W.inverseImage (Functor.Fiber.fiberInclusion : p.Fiber t ⥤ D)) :=
      Functor.IsLocalization.of_equivalence_target (nerveToHo ⋙
        mapHomotopyCategory ((truncation 2).map l)) _ K (fibreToFiber q s).asEquivalence
          (Iso.refl _)
    rwa [show Functor.Fiber.inducedFunctor (hconst t) = K from fiber_functor_ext (by
      change (Functor.Fiber.fiberInclusion : p.Fiber t ⥤ D) ⋙ nerveToHo ⋙
          mapHomotopyCategory ((truncation 2).map L) =
        nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map l) ⋙
          mapHomotopyCategory ((truncation 2).map (fibre q s).ι)
      rw [← SegalFibration.mapHo_comp, fibreLift_ι, SegalFibration.mapHo_comp,
        ← Functor.assoc nerveToHo, nerveToHo_comp_nerveMap]
      rfl)]
  have := hloc i
  have := hloc j
  let WA := W.inverseImage (Functor.Fiber.fiberInclusion : p.Fiber i ⥤ D)
  let WB := W.inverseImage (Functor.Fiber.fiberInclusion : p.Fiber j ⥤ D)
  have hF : WA.IsInvertedBy (F ⋙ GB) := fun X Y g hg =>
    Localization.inverts GB WB _
      (hW.transport φ (η.app X) (η.app Y) g.1 (F.map g).1 (hη X) (hη Y) (F.map g).2
        (η.naturality g).symm hg)
  let ηH : GA ⋙ Functor.Fiber.fiberInclusion ⟶ F ⋙ GB ⋙ Functor.Fiber.fiberInclusion :=
    Functor.whiskerRight η H
  have hηH : ∀ X, P.IsStronglyCocartesian φ (ηH.app X) := fun X => by
    have h := hη X
    have hm : p.map (η.app X) = eqToHom (X.2) ≫ φ ≫ eqToHom ((F.obj X).2).symm :=
      IsHomLift.fac' p φ (η.app X)
    refine IsCoCartesianEdge.isStronglyCocartesian_homMk
      (e := (nerve.edgeMk (η.app X)).map L) ?_ φ ?_
    · exact isCoCartesianEdge_app_mk₁ hp hW hLq hL _ (isStronglyCocartesian_map_self φ (η.app X))
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hLq _) _).trans ?_
      exact ComposableArrows.ext₁ X.2 (F.obj X).2 hm
  have hcart := Functor.isCartesian_of_zigzag GA GB F G hF
    (WB := WB) (fun X Y g hg => Localization.inverts GA WA _
      (hG g hg)) ηH hηH τ hτ ρ c h₁ z
    (Localization.inverts GA WA _ h₂)
  let m := η.app (G.obj z) ≫ (c.app z).1
  have hν : P.IsCartesian φ (HomotopyCategory.homMk ((nerve.edgeMk m).map L).toTruncated) := by
    have e : H.map m = ηH.app (G.obj z) ≫
        Functor.Fiber.fiberInclusion.map (GB.map (c.app z)) := H.map_comp _ _
    rw [← e] at hcart
    exact hcart
  obtain ⟨e, he₀, heq, hec⟩ := he
  refine isCartesianEdge_of_isCartesian_homMk (ν := (nerve.edgeMk m).map L)
    (e := Edge.mk e rfl he₀) (φ := φ) ?_ heq hec
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hLq _) _).trans ?_
  have : p.IsHomLift φ m := @IsHomLift.comp_lift_id_right' _ _ _ _ p _ _ _ _ _ φ
    (η.app (G.obj z)) (hη _).toIsHomLift j (c.app z).1 (c.app z).2
  exact ComposableArrows.ext₁ (G.obj z).2 z.2 (IsHomLift.fac' p φ m)

end RelativeLocalization

end InfinityCat
