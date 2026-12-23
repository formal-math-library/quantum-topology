import Canon.Lemmas.CategoryTheory.AdjunctionAlongEquivalences
import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionRelativeAdjoint
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FibreRestriction
import Canon.Lemmas.InfinityCat.SectionPrecomposition
import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy

/-!
# Relative right adjoints that keep coCartesian edges

Let `F : M ⟶ N` be a map over `A` of coCartesian fibrations over the nerve of a category with
Segal's condition along arrows to an object `o`, and `G` a right adjoint of `F` relative to `A`.
On each fibre `G` is a right adjoint of `F`, with the restricted counit, so `G` keeps coCartesian
edges as soon as the mates at enough words are invertible (Lurie, *Higher algebra*, Example
7.3.2.8).

## Main results

* `InfinityCat.SegalFibration.isCoCartesianEdge_map_of_mates`
* `InfinityCat.SegalFibration.isCoCartesianEdge_map_of_factor`: it suffices to keep them along
  the arrows through which all arrows to `o` factor.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat.MapEdge (component)
open CategoryTheory.SegalAction

namespace InfinityCat.SegalFibration

variable {D : Type u} [Category.{v} D] {A : SSet.{max u v}} {M N : SSet.QCat.{max u v}}
  {p : A ⟶ nerve D} {r : M.obj ⟶ A} {r' : N.obj ⟶ A}

/-- An edge whose class is strongly cocartesian is coCartesian. -/
theorem isCoCartesianEdge_of_isStronglyCocartesian {X : SSet.{max u v}} [Quasicategory X]
    {q : X ⟶ nerve D} (hq : IsCoCartesianFibration q) {a b : X _⦋0⦌} (e : Edge a b) {R S : D}
    (f : R ⟶ S)
    [he : (indexFunctor q).IsStronglyCocartesian f (HomotopyCategory.homMk e.toTruncated)] :
    IsCoCartesianEdge q e.edge := by
  obtain rfl := IsHomLift.domain_eq (indexFunctor q) f (HomotopyCategory.homMk e.toTruncated)
  obtain ⟨y, e₀, hpe, he₀⟩ := IsCoCartesianFibration.exists_edge hq a f
  have h₀ := IsCoCartesianEdge.isStronglyCocartesian_homMk (e := e₀) he₀ f hpe
  let i := Functor.IsStronglyCocartesian.map (indexFunctor q) f
    (HomotopyCategory.homMk e₀.toTruncated) (g := 𝟙 S) (Category.comp_id f).symm
    (HomotopyCategory.homMk e.toTruncated)
  have hi₀ : HomotopyCategory.homMk e₀.toTruncated ≫ i = HomotopyCategory.homMk e.toTruncated :=
    Functor.IsStronglyCocartesian.fac (indexFunctor q) f (HomotopyCategory.homMk e₀.toTruncated)
      (Category.comp_id f).symm (HomotopyCategory.homMk e.toTruncated)
  have hi : IsIso i := by
    have : (indexFunctor q).IsStronglyCocartesian (f ≫ 𝟙 S)
        (HomotopyCategory.homMk e₀.toTruncated ≫ i) := by rwa [hi₀, Category.comp_id]
    have := Functor.IsStronglyCocartesian.of_comp (p := indexFunctor q) (f := f) (g := 𝟙 S)
      (φ := HomotopyCategory.homMk e₀.toTruncated) (ψ := i)
    exact Functor.IsStronglyCocartesian.isIso_of_base_isIso (indexFunctor q) (𝟙 S) i
  obtain ⟨r, hr⟩ := TwoCells.exists_homMk_eq i
  rw [← hr] at hi₀ hi
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff e₀ r e).2 hi₀
  rw [← t.d₁]
  refine IsCoCartesianEdge.long_of_triangle hq.1 _ ?_ ?_
  · rw [t.d₂]
    exact he₀
  · rw [t.d₀]
    exact isCoCartesianEdge_of_isInvertibleEdge hq.1 r
      ((isInvertibleEdge_iff_edge r).1 ((isInvertibleEdge_iff_isIso_class r).2 hi))

section

variable {F : M ⟶ N} {G : N ⟶ M}

/-- The counit of an adjunction, on the homotopy category. -/
noncomputable abbrev counitHo {C E : SSet.QCat.{w}} {L : C ⟶ E} {R : E ⟶ C}
    (adj : InfinityCat.Adjunction L R) : mapHo (R.hom ≫ L.hom) ⟶ mapHo (𝟙 E.obj) :=
  have : Quasicategory E.obj := E.property
  homotopyHo adj.counit adj.ι₀_counit adj.ι₁_counit

/-- The counit on the homotopy category is natural. -/
theorem counitHo_naturality {C E : SSet.QCat.{w}} {L : C ⟶ E} {R : E ⟶ C}
    {adj : InfinityCat.Adjunction L R}
    {Y Y' : ((truncation 2).obj E.obj).HomotopyCategory} (φ : Y ⟶ Y') :
    (mapHo L.hom).map ((mapHo R.hom).map φ) ≫ (counitHo adj).app Y' =
      (counitHo adj).app Y ≫ φ := by
  have : Quasicategory E.obj := E.property
  obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective Y
  obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective Y'
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq φ
  have key := (homMk_component_square adj.counit adj.ι₀_counit adj.ι₁_counit e).symm
  rw [show e.map (𝟙 E.obj) = e from Edge.ext rfl] at key
  have h : ∀ n, (counitHo adj).app (HomotopyCategory.mk n) = HomotopyCategory.homMk
      (component adj.counit adj.ι₀_counit adj.ι₁_counit n).toTruncated := fun n =>
    HomotopyCategory.mkNatTrans_app_mk _ _ n
  rw [h, h]
  exact key

variable {adj : InfinityCat.Adjunction F G} (hadj : adj.IsOver r r')
  (hr : IsCoCartesianFibration (r ≫ p)) (hr' : IsCoCartesianFibration (r' ≫ p))
  (hFc : ∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge (r' ≫ p) (F.hom.app _ e))

include hadj hr hr' hFc in
/-- On each fibre of the homotopy categories the right adjoint is a right adjoint, with the
restricted counit. -/
theorem exists_fibre_counits (s : (nerve D) _⦋0⦌) :
    ∃ (Gd : _) (adjd : (linearHom hr hr' F.hom hadj.1 hFc).fibreFunctor (o := nerveEquiv s) ⊣ Gd),
      ∀ Y : (mapHo r' ⋙ indexFunctor p).Fiber (nerveEquiv s),
        ∃ u : (mapHo G.hom).obj (Functor.Fiber.fiberInclusion.obj Y) ≅
            Functor.Fiber.fiberInclusion.obj (Gd.obj Y),
          (mapHo r ⋙ indexFunctor p).IsHomLift (𝟙 (nerveEquiv s)) u.hom ∧
            (linearHom hr hr' F.hom hadj.1 hFc).toFunctor.map u.hom ≫
                Functor.Fiber.fiberInclusion.map (adjd.counit.app Y) =
              (counitHo.{max u v} adj).app (Functor.Fiber.fiberInclusion.obj Y) := by
  have := hr.1
  have := hr'.1
  have : Quasicategory M.obj := M.property
  have : Quasicategory N.obj := N.property
  let Fh := linearHom hr hr' F.hom hadj.1 hFc
  let K := mapHo G.hom
  let eN : ∀ Y : ((truncation 2).obj N.obj).HomotopyCategory, Fh.toFunctor.obj (K.obj Y) ⟶ Y :=
    fun Y => (counitHo.{max u v} adj).app Y
  have heN : ∀ n, eN (HomotopyCategory.mk n) = HomotopyCategory.homMk
      (component adj.counit adj.ι₀_counit adj.ι₁_counit n).toTruncated := fun n =>
    HomotopyCategory.mkNatTrans_app_mk _ _ n
  have hFp : F.hom ≫ r' ≫ p = r ≫ p :=
    (Category.assoc _ _ _).symm.trans (congrArg (fun g : M.obj ⟶ A => g ≫ p) hadj.1)
  have hGp : G.hom ≫ r ≫ p = r' ≫ p :=
    (Category.assoc _ _ _).symm.trans (congrArg (fun g : N.obj ⟶ A => g ≫ p) hadj.2.1)
  have hover : ∀ {X : SSet.{max u v}} {a b : X ⟶ A}, a = b → a ≫ p = b ≫ p := fun h => h ▸ rfl
  obtain ⟨-, -, hη, hε, ⟨σ, hσ, hσf⟩, τ, hτ, hτf⟩ := id hadj
  have := quasicategory_fibre (r ≫ p) s
  have := quasicategory_fibre (r' ≫ p) s
  obtain ⟨a, ha⟩ := exists_adjunction_fibreMap hFp hGp adj
    (by rw [← Category.assoc, ← Category.assoc]; exact hover hη)
    (by rw [← Category.assoc, ← Category.assoc]; exact hover hε)
    ⟨σ, by rw [← Category.assoc, ← Category.assoc]; exact hover hσ, hσf⟩
    ⟨τ, by rw [← Category.assoc, ← Category.assoc]; exact hover hτ, hτf⟩ s
  have := isEquivalence_fibreHoAt p r hr.1 s
  have := isEquivalence_fibreHoAt p r' hr'.1 s
  have α : mapHo (fibreMap F.hom hFp s) ⋙ fibreHoAt p r' s =
      fibreHoAt p r s ⋙ Fh.fibreFunctor := by
    refine HomotopyCategory.functor_ext (fun _ => rfl) (fun x y e => ?_)
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact Functor.Fiber.hom_ext rfl
  obtain ⟨Gd, ⟨adjd⟩⟩ := CategoryTheory.Adjunction.exists_rightAdjoint_along
    a.homotopyCategoryAdjunction (Φ := fibreHoAt p r s) (Ψ := fibreHoAt p r' s) (eqToIso α)
  refine ⟨Gd, adjd, fun Y => ?_⟩
  let Ψ := fibreHoAt p r' s
  obtain ⟨y, rfl⟩ : ∃ y, Ψ.obj (HomotopyCategory.mk y) = Y := by
    obtain ⟨n, hn⟩ := HomotopyCategory.mk_surjective Y.1
    have hY : (mapHo r' ⋙ indexFunctor p).obj (HomotopyCategory.mk n) = nerveEquiv s :=
      (congrArg (mapHo r' ⋙ indexFunctor p).obj hn).trans Y.2
    refine ⟨⟨n, (vertex_mem_fibre_iff _ _ _).2 (nerveEquiv.injective hY)⟩, Subtype.ext hn⟩
  obtain ⟨w, hw⟩ := CategoryTheory.Adjunction.exists_iso_counit_along
    a.homotopyCategoryAdjunction (eqToIso α) adjd (HomotopyCategory.mk y)
  have hw' : Fh.fibreFunctor.map w.hom ≫ adjd.counit.app _ =
      Ψ.map (a.homotopyCategoryAdjunction.counit.app (HomotopyCategory.mk y)) := by
    rw [hw, eqToIso.inv, eqToHom_app]
    exact Category.id_comp _
  -- the counit at `y` is that of `adj`
  have hcy : Functor.Fiber.fiberInclusion.map
      (Ψ.map (a.homotopyCategoryAdjunction.counit.app (HomotopyCategory.mk y))) =
        eN (Functor.Fiber.fiberInclusion.obj (Ψ.obj (HomotopyCategory.mk y))) := by
    change HomotopyCategory.homMk ((component a.counit a.ι₀_counit a.ι₁_counit y).map
      (fibre (r' ≫ p) s).ι).toTruncated = _
    refine Eq.trans ?_ (heN y.1).symm
    refine congrArg (fun z : Edge _ _ => HomotopyCategory.homMk z.toTruncated) (Edge.ext ?_)
    change (fibre (r' ≫ p) s).ι.app _ (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫
      a.counit)) = SSet.yonedaEquiv (lift (SSet.const y.1) (𝟙 Δ[1]) ≫ adj.counit)
    rw [← SSet.yonedaEquiv_comp, Category.assoc, ha, lift_whiskerRight_assoc]
    exact congrArg (fun g => SSet.yonedaEquiv (lift g (𝟙 Δ[1]) ≫ adj.counit))
      (SSet.const_comp _ _)
  exact ⟨Functor.Fiber.fiberInclusion.mapIso w, w.hom.2,
    (congrArg Subtype.val hw').trans hcy⟩

include hadj in
/-- The right adjoint lies over `A` on homotopy categories. -/
theorem isHomLift_map_rightAdjoint {R S : D} (f : R ⟶ S)
    {Y Y' : ((truncation 2).obj N.obj).HomotopyCategory} (φ : Y ⟶ Y')
    (h : (mapHo r' ⋙ indexFunctor p).IsHomLift f φ) :
    (mapHo r ⋙ indexFunctor p).IsHomLift f ((mapHo G.hom).map φ) := by
  have hP : mapHo G.hom ⋙ mapHo r = mapHo r' := by rw [← mapHo_comp, hadj.2.1]
  rw [← hP] at h
  exact @isHomLift_map_of_comp _ _ _ _ _ _ (mapHo G.hom) (mapHo r ⋙ indexFunctor p) _ _ f _ _ φ h

include hadj hr' in
/-- The right adjoint keeps arrows that are cocartesian in `A`. -/
theorem isStronglyCocartesian_map_rightAdjoint (hp : IsCoCartesianFibration p)
    (hmap' : ∀ e, IsCoCartesianEdge (r' ≫ p) e → IsCoCartesianEdge p (r'.app _ e)) {R S : D}
    (f : R ⟶ S) {Y Y' : ((truncation 2).obj N.obj).HomotopyCategory} (φ : Y ⟶ Y')
    (h : (mapHo r' ⋙ indexFunctor p).IsStronglyCocartesian f φ) :
    (indexFunctor p).IsStronglyCocartesian f ((mapHo r).map ((mapHo G.hom).map φ)) := by
  have hP : mapHo G.hom ⋙ mapHo r = mapHo r' := by rw [← mapHo_comp, hadj.2.1]
  have key : ∀ P : _ ⥤ ((truncation 2).obj A).HomotopyCategory, mapHo r' = P →
      (indexFunctor p).IsStronglyCocartesian f (P.map φ) := by
    rintro P rfl
    exact map_cocartesian hr' hp hmap' f φ h
  exact key _ hP.symm

include hr in
/-- A map keeps coCartesian edges if it keeps strongly cocartesian arrows of the homotopy
category. -/
theorem isCoCartesianEdge_map_of_homotopyCategory
    (h : ∀ {R S : D} (f : R ⟶ S) {Y Y' : ((truncation 2).obj N.obj).HomotopyCategory}
      (φ : Y ⟶ Y'), (mapHo r' ⋙ indexFunctor p).IsStronglyCocartesian f φ →
        (mapHo r ⋙ indexFunctor p).IsStronglyCocartesian f ((mapHo G.hom).map φ))
    (hr' : IsCoCartesianFibration (r' ≫ p)) :
    ∀ e, IsCoCartesianEdge (r' ≫ p) e → IsCoCartesianEdge (r ≫ p) (G.hom.app _ e) := by
  have := hr.1
  have := hr'.1
  have : Quasicategory M.obj := M.property
  have : Quasicategory N.obj := N.property
  intro e he
  let E : Edge (N.obj.δ 1 e) (N.obj.δ 0 e) := Edge.mk' e
  let f := (mapHo r' ⋙ indexFunctor p).map (HomotopyCategory.homMk E.toTruncated)
  have hE : (mapHo r' ⋙ indexFunctor p).IsStronglyCocartesian f
      (HomotopyCategory.homMk E.toTruncated) := by
    have key : ∀ Q : ((truncation 2).obj N.obj).HomotopyCategory ⥤ D,
        Q = indexFunctor (r' ≫ p) → Q.IsStronglyCocartesian
          (Q.map (HomotopyCategory.homMk E.toTruncated)) (HomotopyCategory.homMk E.toTruncated) := by
      rintro Q rfl
      exact IsCoCartesianEdge.isStronglyCocartesian_homMk (e := E) he _
        ((mk₁_arrowBelow (r' ≫ p) E).symm.trans
          (congrArg ComposableArrows.mk₁ (indexFunctor_map (r' ≫ p) E).symm))
    exact key _ (mapHo_comp_indexFunctor p r')
  have h' := h f _ hE
  have key : ∀ Q : ((truncation 2).obj M.obj).HomotopyCategory ⥤ D,
      Q = mapHo r ⋙ indexFunctor p →
        Q.IsStronglyCocartesian f ((mapHo G.hom).map (HomotopyCategory.homMk E.toTruncated)) := by
    rintro Q rfl
    exact h'
  exact @isCoCartesianEdge_of_isStronglyCocartesian _ _ _ _ _ hr _ _ (E.map G.hom) _ _ f
    (key _ (mapHo_comp_indexFunctor p r).symm)

include hr hr' in
/-- A map over `A` that keeps the coCartesian edges over an arrow keeps the strongly cocartesian
arrows over it. -/
theorem isStronglyCocartesian_map_of_edges (hG : G.hom ≫ r = r') {R S : D} (s : R ⟶ S)
    (h : ∀ e : N.obj _⦋1⦌, IsCoCartesianEdge (r' ≫ p) e →
      (r' ≫ p).app _ e = ComposableArrows.mk₁ s → IsCoCartesianEdge (r ≫ p) (G.hom.app _ e))
    {Y z : ((truncation 2).obj N.obj).HomotopyCategory} (c : Y ⟶ z)
    (hc : (mapHo r' ⋙ indexFunctor p).IsStronglyCocartesian s c) :
    (mapHo r ⋙ indexFunctor p).IsStronglyCocartesian s ((mapHo G.hom).map c) := by
  have := hr.1
  have := hr'.1
  have : Quasicategory M.obj := M.property
  have : Quasicategory N.obj := N.property
  rw [mapHo_comp_indexFunctor] at hc ⊢
  obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective Y
  obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective z
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq c
  have he := @isCoCartesianEdge_of_isStronglyCocartesian _ _ _ _ _ hr' _ _ e _ _ s hc
  obtain rfl := IsHomLift.domain_eq (indexFunctor (r' ≫ p)) s (HomotopyCategory.homMk e.toTruncated)
  obtain rfl := IsHomLift.codomain_eq (indexFunctor (r' ≫ p)) s
    (HomotopyCategory.homMk e.toTruncated)
  have hse : s = (indexFunctor (r' ≫ p)).map (HomotopyCategory.homMk e.toTruncated) :=
    IsHomLift.eq_of_isHomLift (indexFunctor (r' ≫ p)) s (HomotopyCategory.homMk e.toTruncated)
  have hb : (r' ≫ p).app _ e.edge = ComposableArrows.mk₁ s :=
    (mk₁_arrowBelow (r' ≫ p) e).symm.trans
      (congrArg ComposableArrows.mk₁ ((indexFunctor_map (r' ≫ p) e).symm.trans hse.symm))
  have hGp : G.hom ≫ r ≫ p = r' ≫ p :=
    (Category.assoc _ _ _).symm.trans (congrArg (fun φ : N.obj ⟶ A => φ ≫ p) hG)
  exact IsCoCartesianEdge.isStronglyCocartesian_homMk (e := e.map G.hom) (h e.edge he hb) s
    ((congrArg (fun φ : N.obj ⟶ nerve D => φ.app _ e.edge) hGp).trans hb)

end

/-- **Right adjoints relative to `A` keep coCartesian edges when the mates are invertible.** -/
theorem isCoCartesianEdge_map_of_mates {F : M ⟶ N} {G : N ⟶ M}
    {adj : InfinityCat.Adjunction F G} (hadj : adj.IsOver r r')
    (hr : IsCoCartesianFibration (r ≫ p)) (hp : IsCoCartesianFibration p)
    (hr' : IsCoCartesianFibration (r' ≫ p))
    (hmap' : ∀ e, IsCoCartesianEdge (r' ≫ p) e → IsCoCartesianEdge p (r'.app _ e))
    (hFc : ∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge (r' ≫ p) (F.hom.app _ e))
    {o : (nerve D) _⦋0⦌} {T : ∀ ⦃d : D⦄, (d ⟶ nerveEquiv o) → Prop}
    (hT : ∀ d : D, ∃ t : d ⟶ nerveEquiv o, T t)
    (hM : IsTensored (indexFunctor p) (mapHo r) (nerveEquiv o) T)
    (hN : IsTensored (indexFunctor p) (mapHo r') (nerveEquiv o) T)
    (hfac : ∀ {d : D} (s : d ⟶ nerveEquiv o), ∃ (d₁ : D) (ψ : d ⟶ d₁)
      (s₁ t₁ : d₁ ⟶ nerveEquiv o), T t₁ ∧ T (ψ ≫ t₁) ∧ ψ ≫ s₁ = s ∧
        ∀ W : Word (indexFunctor p) (nerveEquiv o) T,
          (⟨(indexFunctor p).obj W.obj, W.s, W.t⟩ :
              Σ d, (d ⟶ nerveEquiv o) × (d ⟶ nerveEquiv o)) = ⟨d₁, s₁, t₁⟩ →
          ∀ {Gh} (adjh : (linearHom hr hr' F.hom hadj.1 hFc).fibreFunctor (o := nerveEquiv o) ⊣ Gh)
            (m), IsIso (adjh.homEquiv ((act hM W).obj (Gh.obj m)) ((act hN W).obj m)
              (((linearHom hr hr' F.hom hadj.1 hFc).compIso hM hN W).hom.app (Gh.obj m) ≫
                (act hN W).map (adjh.counit.app m)))) :
    ∀ e, IsCoCartesianEdge (r' ≫ p) e → IsCoCartesianEdge (r ≫ p) (G.hom.app _ e) := by
  have := hr.1
  have := hr'.1
  have : Quasicategory M.obj := M.property
  have : Quasicategory N.obj := N.property
  let Fh := linearHom hr hr' F.hom hadj.1 hFc
  refine isCoCartesianEdge_map_of_homotopyCategory hr (fun {R S} f {Y Y'} φ hφ => ?_) hr'
  obtain ⟨Go, adjo, ho⟩ := exists_fibre_counits hadj hr hr' hFc o
  exact Fh.isStronglyCocartesian_map_of_counits hM hN (mapHo G.hom)
    (isHomLift_map_rightAdjoint hadj) (isStronglyCocartesian_map_rightAdjoint hadj hr' hp hmap')
    hT (fun Y => (counitHo.{max u v} adj).app Y) (counitHo_naturality.{max u v}) adjo ho
    (fun Y => by
      obtain ⟨Gd, adjd, hd⟩ := exists_fibre_counits hadj hr hr' hFc
        (nerveEquiv.symm ((mapHo r' ⋙ indexFunctor p).obj Y))
      exact ⟨Gd, adjd, hd (Functor.Fiber.mk rfl)⟩)
    (fun {d} s => by
      obtain ⟨d₁, ψ, s₁, t₁, h₁, h₂, h₃, hW⟩ := hfac s
      exact ⟨d₁, ψ, s₁, t₁, h₁, h₂, h₃, fun W hW' m => hW W hW' adjo m⟩) f φ hφ

/-- **Right adjoints relative to `A` keep coCartesian edges when they keep those along enough
arrows to `o`.**  Every arrow to `o` factors, by an arrow that keeps Segal's condition, through
one along which the edges are kept. -/
theorem isCoCartesianEdge_map_of_factor {F : M ⟶ N} {G : N ⟶ M}
    {adj : InfinityCat.Adjunction F G} (hadj : adj.IsOver r r')
    (hr : IsCoCartesianFibration (r ≫ p)) (hp : IsCoCartesianFibration p)
    (hr' : IsCoCartesianFibration (r' ≫ p))
    (hmap' : ∀ e, IsCoCartesianEdge (r' ≫ p) e → IsCoCartesianEdge p (r'.app _ e))
    (hFc : ∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge (r' ≫ p) (F.hom.app _ e))
    {o : (nerve D) _⦋0⦌} {T : ∀ ⦃d : D⦄, (d ⟶ nerveEquiv o) → Prop}
    (hT : ∀ d : D, ∃ t : d ⟶ nerveEquiv o, T t)
    (hM : IsTensored (indexFunctor p) (mapHo r) (nerveEquiv o) T)
    (hN : IsTensored (indexFunctor p) (mapHo r') (nerveEquiv o) T)
    (hfac : ∀ {d : D} (s : d ⟶ nerveEquiv o), ∃ (d₁ : D) (ψ : d ⟶ d₁)
      (s₁ t₁ : d₁ ⟶ nerveEquiv o), T t₁ ∧ T (ψ ≫ t₁) ∧ ψ ≫ s₁ = s ∧
        ∀ e : N.obj _⦋1⦌, IsCoCartesianEdge (r' ≫ p) e →
          (r' ≫ p).app _ e = ComposableArrows.mk₁ s₁ →
            IsCoCartesianEdge (r ≫ p) (G.hom.app _ e)) :
    ∀ e, IsCoCartesianEdge (r' ≫ p) e → IsCoCartesianEdge (r ≫ p) (G.hom.app _ e) := by
  have := hr.1
  have := hr'.1
  have : Quasicategory M.obj := M.property
  have : Quasicategory N.obj := N.property
  let Fh := linearHom hr hr' F.hom hadj.1 hFc
  refine isCoCartesianEdge_map_of_homotopyCategory hr (fun {R S} f {Y Y'} φ hφ => ?_) hr'
  obtain ⟨Go, adjo, ho⟩ := exists_fibre_counits hadj hr hr' hFc o
  refine isStronglyCocartesian_map_of_vertices hM hN (mapHo G.hom)
    (isHomLift_map_rightAdjoint hadj) (isStronglyCocartesian_map_rightAdjoint hadj hr' hp hmap')
    hT (Fh.isStronglyCocartesian_map_of_counit_last hM hN (mapHo G.hom)
      (isHomLift_map_rightAdjoint hadj) (fun Y => (counitHo.{max u v} adj).app Y) (counitHo_naturality.{max u v}) adjo ho
      (fun Y => by
        obtain ⟨Gd, adjd, hd⟩ := exists_fibre_counits hadj hr hr' hFc
          (nerveEquiv.symm ((mapHo r' ⋙ indexFunctor p).obj Y))
        exact ⟨Gd, adjd, hd (Functor.Fiber.mk rfl)⟩)) (fun {d} s => ?_) f φ hφ
  obtain ⟨d₁, ψ, s₁, t₁, h₁, h₂, h₃, hW⟩ := hfac s
  refine ⟨d₁, ψ, s₁, t₁, h₁, h₂, h₃, fun {Y z} c hc => ?_⟩
  exact isStronglyCocartesian_map_of_edges hr hr' hadj.2.1 s₁ hW c hc

end InfinityCat.SegalFibration
