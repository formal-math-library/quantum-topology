import Canon.InfinityCat.LinearAdjunction
import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionRelativeAdjoint
import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.LinearFibreVertices
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FibreRestriction
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Triangles
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Linear right adjoints

Let `F : M ⟶ N` be a linear functor of left-tensored infinity-categories whose underlying functor
has a right adjoint, and suppose that the mates for the action of one-letter words are invertible.
The final vertical edges give a right adjoint of `F` relative to `A`; it preserves coCartesian
edges, so it is a linear functor, and its underlying functor is the given adjoint (Lurie, *Higher
algebra*, Example 7.3.2.8).

## Main results

* `InfinityCat.IsLinearFunctor.exists_linear_rightAdjoint`: the linear right adjoint.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat.MapEdge (component)

namespace InfinityCat

open HomotopyAction CategoryTheory.SegalAction TwoCells

attribute [local instance] TwoCells.homCategoryQCat

/-- An edge whose class is strongly cocartesian is coCartesian. -/
theorem isCoCartesianEdge_of_isStronglyCocartesian {X : SSet.{u}} [Quasicategory X]
    {q : X ⟶ NDelta.{u} 1} (hq : IsCoCartesianFibration q) {a b : X _⦋0⦌} (e : Edge a b)
    {R S : (DeltaN.{u} 1)ᵒᵖ} (f : R ⟶ S)
    [he : (baseFunctor q).IsStronglyCocartesian f (HomotopyCategory.homMk e.toTruncated)] :
    IsCoCartesianEdge q e.edge := by
  obtain rfl := IsHomLift.domain_eq (baseFunctor q) f (HomotopyCategory.homMk e.toTruncated)
  obtain ⟨y, e₀, hpe, he₀⟩ := IsCoCartesianFibration.exists_edge
    (p := (show X ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from q)) hq a f
  have h₀ := IsCoCartesianEdge.isStronglyCocartesian_homMk
    (p := (show X ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from q)) (e := e₀) he₀ f hpe
  let i := Functor.IsStronglyCocartesian.map (baseFunctor q) f
    (HomotopyCategory.homMk e₀.toTruncated) (g := 𝟙 S) (Category.comp_id f).symm
    (HomotopyCategory.homMk e.toTruncated)
  have hi₀ : HomotopyCategory.homMk e₀.toTruncated ≫ i = HomotopyCategory.homMk e.toTruncated :=
    Functor.IsStronglyCocartesian.fac (baseFunctor q) f (HomotopyCategory.homMk e₀.toTruncated)
      (Category.comp_id f).symm (HomotopyCategory.homMk e.toTruncated)
  have hi : IsIso i := by
    have : (baseFunctor q).IsStronglyCocartesian (f ≫ 𝟙 S)
        (HomotopyCategory.homMk e₀.toTruncated ≫ i) := by rwa [hi₀, Category.comp_id]
    have := Functor.IsStronglyCocartesian.of_comp (p := baseFunctor q) (f := f) (g := 𝟙 S)
      (φ := HomotopyCategory.homMk e₀.toTruncated) (ψ := i)
    exact Functor.IsStronglyCocartesian.isIso_of_base_isIso (baseFunctor q) (𝟙 S) i
  obtain ⟨r, hr⟩ := exists_homMk_eq i
  rw [← hr] at hi₀ hi
  obtain ⟨t⟩ := (nonempty_compStruct_iff e₀ r e).2 hi₀
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  rw [← t.d₁]
  refine IsCoCartesianEdge.long_of_triangle hq.1 _ ?_ ?_
  · rw [t.d₂]
    exact he₀
  · rw [t.d₀]
    exact isCoCartesianEdge_of_isInvertibleEdge hq.1 r ((isInvertibleEdge_iff_isIso_homMk r).2 hi)

/-- The component of the counit of a section of vertical arrows is the edge of its value. -/
theorem vertArrows.yonedaEquiv_component_counit {M N S : SSet.{u}} {q : N ⟶ S} {F : M ⟶ N}
    (σ : N ⟶ vertArrows q F (𝟙 N)) (n : N _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const n) (𝟙 Δ[1]) ≫ counit σ) =
      cylinderEdge (arrow (SSet.const (X := Δ[0]) (σ.app _ n)))
        (stdSimplex.obj₀Equiv.symm 0) := by
  rw [← cylinderEdge_whiskerLeft_app, cylinderEdge, counit, ← Category.assoc]
  congr 2

variable {A : SSet.{u}} {M N : SSet.QCat.{u}} {p : A ⟶ NDelta.{u} 1} {r : M.obj ⟶ A}
  {r' : N.obj ⟶ A} {F : M ⟶ N}

/-- **Linear right adjoints.**  A linear functor whose underlying functor has a right adjoint has
a right adjoint among linear functors with that underlying functor, when the mates at one-letter
words are invertible. -/
theorem IsLinearFunctor.exists_linear_rightAdjoint [InnerFibration p] [InnerFibration (r ≫ p)]
    [InnerFibration (r' ≫ p)] (hM : IsLeftTensored p r) (hN : IsLeftTensored p r')
    (hF : IsLinearFunctor p r r' F.hom) {G₀} (a₀ : InfinityCat.Adjunction (hF.fibreFunctor 0) G₀)
    {Gh} (adj : (hF.homotopyLinearHom hM hN).fibreFunctor (o := ordinal 0) ⊣ Gh)
    (hmate : ∀ W : Word (baseFunctor p) (ordinal 0) IsLastVertex,
      (⟨(baseFunctor p).obj W.obj, W.s, W.t⟩ :
          Σ d, (d ⟶ ordinal 0) × (d ⟶ ordinal 0)) =
        ⟨ordinal.{u} 1, vertexHom.{u} 1 0, vertexHom.{u} 1 (Fin.last 1)⟩ →
      ∀ m, IsIso (adj.homEquiv ((act hM.isTensored_homotopy W).obj (Gh.obj m))
          ((act hN.isTensored_homotopy W).obj m)
        (((hF.homotopyLinearHom hM hN).compIso hM.isTensored_homotopy hN.isTensored_homotopy
            W).hom.app (Gh.obj m) ≫ (act hN.isTensored_homotopy W).map (adj.counit.app m)))) :
    ∃ (G : N ⟶ M) (adj' : InfinityCat.Adjunction F G), IsLinearAdjunction p r r' adj' ∧
      ∃ hG : IsLinearFunctor p r' r G.hom, SSet.NatEquiv hG.underlying G₀.hom := by
  have := hM.isIsofibration.1
  have := hN.isIsofibration.1
  have := hM.isIsofibration.2.1
  have := hM.isIsofibration.2.2.1
  have := hN.isIsofibration.2.2.1
  have : InnerFibration (F.hom ≫ r') := by rw [hF.1]; infer_instance
  let Fh := hF.homotopyLinearHom hM hN
  -- a vertex of vertical arrows for each object, with its edge a counit on homotopy categories
  have hz : ∀ n : N.obj _⦋0⦌, ∃ z : (vertArrows r' F.hom (𝟙 N.obj)) _⦋0⦌,
      (vertArrows.π₁ r' F.hom (𝟙 N.obj)).app _ z = n ∧
      IsFinalOver (vertArrows.π₁ r' F.hom (𝟙 N.obj)) z ∧
      ∀ (x : M.obj _⦋0⦌) (e : Edge (F.hom.app _ x) n),
        (vertArrows.π₀ r' F.hom (𝟙 N.obj)).app _ z = x →
        cylinderEdge (vertArrows.arrow (SSet.const (X := Δ[0]) z))
          (stdSimplex.obj₀Equiv.symm 0) = e.edge →
        ∃ (d : _) (hd : (toBaseHo r' ⋙ baseFunctor p).obj (HomotopyCategory.mk n) = d)
          (Gd : _) (adjd : Fh.fibreFunctor (o := d) ⊣ Gd)
          (u : HomotopyCategory.mk (V := (truncation 2).obj M.obj) x ≅
            Functor.Fiber.fiberInclusion.obj (Gd.obj (Functor.Fiber.mk hd))),
          (toBaseHo r ⋙ baseFunctor p).IsHomLift (𝟙 d) u.hom ∧
            Fh.toFunctor.map u.hom ≫
                Functor.Fiber.fiberInclusion.map (adjd.counit.app (Functor.Fiber.mk hd)) =
              HomotopyCategory.homMk e.toTruncated := by
    intro n
    obtain ⟨x, e, he, hfin, hdata⟩ := hF.exists_final_edge hM hN a₀ n
    obtain ⟨z, hz₀, hz₁, hza⟩ := vertArrows.exists_vertex (q := r') x n e he
    refine ⟨z, hz₁, hfin z hz₀ hz₁ hza, fun x' e' hx' he' => ?_⟩
    obtain rfl : x' = x := hx'.symm.trans hz₀
    obtain rfl : e' = e := Edge.ext (he'.symm.trans hza)
    exact hdata
  choose m hm hfin hdata using hz
  have := vertArrows.innerFibration_π₁ (q := r') (f₀ := F.hom) (f₁ := 𝟙 N.obj)
  obtain ⟨σ, hσ, hσπ⟩ := IsFinalOver.exists_extension_vertices
    (π := vertArrows.π₁ r' F.hom (𝟙 N.obj)) m (𝟙 N.obj) hm (fun _ b _ => hfin _)
  obtain ⟨η, η₀, η₁, ηq, ⟨s₂, hs₂q, hs₂a, hs₂b, hs₂c⟩, ⟨τ, hτq, hτ₂, hτ₀, hτ₁⟩⟩ :=
    vertArrows.exists_unit_of_isFinalOver σ hσπ fun n => (hσ n).symm ▸ hfin n
  let g : N.obj ⟶ M.obj := σ ≫ vertArrows.π₀ r' F.hom (𝟙 N.obj)
  have hgr : g ≫ r = r' := by rw [← hF.1]; exact vertArrows.source_comp_proj hσπ
  let G : N ⟶ M := ObjectProperty.homMk g
  let ε := vertArrows.counit σ
  let adj' : InfinityCat.Adjunction F G :=
    { unit := η
      counit := ε
      ι₀_unit := η₀
      ι₁_unit := η₁
      ι₀_counit := vertArrows.ι₀_counit σ
      ι₁_counit := vertArrows.ι₁_counit hσπ
      left_triangle := ⟨s₂, hs₂a, hs₂b, hs₂c⟩
      right_triangle := ⟨τ, hτ₂, hτ₀, hτ₁⟩ }
  have hεr : ε ≫ r' = fst _ _ ≫ r' := vertArrows.counit_comp_proj hσπ
  rw [hF.1] at ηq hs₂q hτq
  -- its functor of homotopy categories, with its natural counit
  let K := toBaseHo g
  let εt := HomotopyAction.homotopyNatTrans ε (vertArrows.ι₀_counit σ) (vertArrows.ι₁_counit hσπ)
  let eN : ∀ Y : ((truncation 2).obj N.obj).HomotopyCategory, Fh.toFunctor.obj (K.obj Y) ⟶ Y :=
    fun Y => εt.app Y
  have heN : ∀ n, eN (HomotopyCategory.mk n) = HomotopyCategory.homMk
      (component ε (vertArrows.ι₀_counit σ) (vertArrows.ι₁_counit hσπ) n).toTruncated := fun n =>
    HomotopyCategory.mkNatTrans_app_mk _ _ n
  have hnat : ∀ {Y Y' : ((truncation 2).obj N.obj).HomotopyCategory} (φ : Y ⟶ Y'),
      Fh.toFunctor.map (K.map φ) ≫ eN Y' = eN Y ≫ φ := by
    intro Y Y' φ
    obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective Y
    obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective Y'
    obtain ⟨e, rfl⟩ := exists_homMk_eq φ
    have key := (homMk_component_square ε (vertArrows.ι₀_counit σ)
      (vertArrows.ι₁_counit hσπ) e).symm
    rw [show e.map (𝟙 N.obj) = e from Edge.ext rfl] at key
    rw [heN, heN]
    exact key
  have hP : K ⋙ toBaseHo r = toBaseHo r' := by rw [← toBaseHo_comp, hgr]
  have hlift : ∀ {R S : (DeltaN.{u} 1)ᵒᵖ} (f : R ⟶ S)
      {Y Y' : ((truncation 2).obj N.obj).HomotopyCategory} (φ : Y ⟶ Y'),
      (toBaseHo r' ⋙ baseFunctor p).IsHomLift f φ →
        (toBaseHo r ⋙ baseFunctor p).IsHomLift f (K.map φ) := by
    intro R S f Y Y' φ h
    rw [← hP] at h
    exact @isHomLift_map_of_comp _ _ _ _ _ _ K (toBaseHo r ⋙ baseFunctor p) _ _ f _ _ φ h
  have hA : ∀ {R S : (DeltaN.{u} 1)ᵒᵖ} (f : R ⟶ S)
      {Y Y' : ((truncation 2).obj N.obj).HomotopyCategory} (φ : Y ⟶ Y'),
      (toBaseHo r' ⋙ baseFunctor p).IsStronglyCocartesian f φ →
        (baseFunctor p).IsStronglyCocartesian f ((toBaseHo r).map (K.map φ)) := by
    intro R S f Y Y' φ h
    have key : ∀ P : _ ⥤ ((truncation 2).obj A).HomotopyCategory, toBaseHo r' = P → (baseFunctor p).IsStronglyCocartesian f (P.map φ) := by
      rintro P rfl
      exact hN.isTensored_homotopy.map_cocartesian f φ h
    exact key _ hP.symm
  have hU : ∀ Y : ((truncation 2).obj N.obj).HomotopyCategory,
      ∀ d (hd : (toBaseHo r' ⋙ baseFunctor p).obj Y = d),
      ∃ (Gd : _) (adjd : Fh.fibreFunctor (o := d) ⊣ Gd)
        (u : K.obj Y ≅ Functor.Fiber.fiberInclusion.obj (Gd.obj (Functor.Fiber.mk hd))),
        (toBaseHo r ⋙ baseFunctor p).IsHomLift (𝟙 d) u.hom ∧
          Fh.toFunctor.map u.hom ≫
              Functor.Fiber.fiberInclusion.map (adjd.counit.app (Functor.Fiber.mk hd)) = eN Y := by
    intro Y d hd
    obtain ⟨n, rfl⟩ := HomotopyCategory.mk_surjective Y
    obtain ⟨d', hd', Gd, adjd, u, hu, hue⟩ := hdata n (g.app _ n)
      (component ε (vertArrows.ι₀_counit σ) (vertArrows.ι₁_counit hσπ) n)
      (congrArg ((vertArrows.π₀ r' F.hom (𝟙 N.obj)).app _) (hσ n).symm)
      ((congrArg (fun z => cylinderEdge (vertArrows.arrow (SSet.const (X := Δ[0]) z))
        (stdSimplex.obj₀Equiv.symm 0)) (hσ n).symm).trans
          (vertArrows.yonedaEquiv_component_counit σ n).symm)
    subst hd'
    subst hd
    exact ⟨Gd, adjd, u, hu, hue.trans (heN n).symm⟩
  have hG : IsLinearFunctor p r' r g := ⟨hgr, fun e he => by
    have hK := fun {R S} (f : R ⟶ S) {Y Y'} (φ : Y ⟶ Y') =>
      Fh.isStronglyCocartesian_map_of_counits (R := R) (S := S) (f := f) (N := Y) (N' := Y') (φ := φ) hM.isTensored_homotopy
      hN.isTensored_homotopy K hlift hA exists_isLastVertex eN hnat adj
      (fun Y => by
        obtain ⟨Gd, adjd, u, hu, hue⟩ := hU (Functor.Fiber.fiberInclusion.obj Y) (ordinal 0) Y.2
        let v := Functor.Fiber.fiberInclusion.mapIso
          ((CategoryTheory.Adjunction.rightAdjointUniq adjd adj).app Y)
        refine ⟨u ≪≫ v, ?_, ?_⟩
        · have hv : (toBaseHo r ⋙ baseFunctor p).IsHomLift (𝟙 (ordinal.{u} 0)) v.hom :=
            ((CategoryTheory.Adjunction.rightAdjointUniq adjd adj).app Y).hom.2
          exact @IsHomLift.comp_of_lift_id _ _ _ _ _ (ordinal.{u} 0) _ _ _ _ _ hu hv
        · refine Eq.trans ?_ hue
          have h : Fh.toFunctor.map v.hom ≫ Functor.Fiber.fiberInclusion.map (adj.counit.app Y) =
              Functor.Fiber.fiberInclusion.map (adjd.counit.app Y) :=
            congrArg Subtype.val (CategoryTheory.Adjunction.rightAdjointUniq_hom_app_counit adjd adj Y)
          exact ((congrArg (· ≫ _) (Fh.toFunctor.map_comp _ _)).trans (Category.assoc _ _ _)).trans
            (congrArg (_ ≫ ·) h))
      (fun Y => hU Y _ rfl)
      (fun {d} s => by
        obtain ⟨ψ, hψ, hs⟩ := exists_factor s
        exact ⟨ordinal 1, ψ, vertexHom 1 0, vertexHom 1 (Fin.last 1), isLastVertex_vertexHom 1,
          hψ, hs, hmate⟩)
    let E : Edge (N.obj.δ 1 e) (N.obj.δ 0 e) := Edge.mk' e
    let f := (toBaseHo r' ⋙ baseFunctor p).map (HomotopyCategory.homMk E.toTruncated)
    have hE := isStronglyCocartesian_homMk_of_isCoCartesianEdge (r' := r') (p := p) E he f
      (IsHomLift.map _ _)
    have h := hK f _ hE
    rw [toBaseHo_comp_baseFunctor] at h
    exact @isCoCartesianEdge_of_isStronglyCocartesian _ _ _ hM.isCoCartesianFibration _ _ (E.map g)
      _ _ f h⟩
  refine ⟨G, adj', ⟨hF, hG, ηq, hεr, ⟨s₂, hs₂q, hs₂a, hs₂b, hs₂c⟩, τ, hτq, hτ₂, hτ₀, hτ₁⟩,
    hG, ?_⟩
  have hover : ∀ {X : SSet.{u}} {a b : X ⟶ A}, a = b → a ≫ p = b ≫ p := fun h => h ▸ rfl
  have hqM := quasicategory_fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌)
  have hqN := quasicategory_fibre (r' ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌)
  obtain ⟨b₁⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 (nonempty_adjunction_fibreMap
    (qC := r ≫ p) (qD := r' ≫ p) (F := F) (G := G) (by rw [← Category.assoc, hF.1])
    (by rw [← Category.assoc]; exact hover hgr) adj'
    (by rw [← Category.assoc, ← Category.assoc]; exact hover ηq)
    (by rw [← Category.assoc, ← Category.assoc]; exact hover hεr)
    ⟨s₂, by rw [← Category.assoc, ← Category.assoc]; exact hover hs₂q, hs₂a, hs₂b, hs₂c⟩
    ⟨τ, by rw [← Category.assoc, ← Category.assoc]; exact hover hτq, hτ₂, hτ₀, hτ₁⟩
    (NDelta.pt fun _ : Fin 1 => ⦋0⦌))
  obtain ⟨b₂⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 ⟨a₀⟩
  let i := Bicategory.conjugateIsoEquiv b₁ b₂ (Iso.refl _)
  exact CobordismGeneral.Localisation.natEquiv_of_areNaturallyEquivalent (areNaturallyEquivalent_of_isIso (hm := ⟨i.inv, i.hom_inv_id, i.inv_hom_id⟩) i.hom)

end InfinityCat
