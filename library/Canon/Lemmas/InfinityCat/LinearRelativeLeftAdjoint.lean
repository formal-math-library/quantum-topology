import Canon.Lemmas.InfinityCat.LinearFibreInitialVertices
import Canon.Lemmas.InfinityCat.LinearRelativeAdjoint

/-!
# Linear left adjoints

Let `F : M ⟶ N` be a linear functor of left-tensored infinity-categories whose underlying functor
has a left adjoint, and suppose that the mates for the action of one-letter words are invertible.
The initial vertical edges give a left adjoint of `F` relative to `A`; it is a linear functor, and
its underlying functor is the given adjoint (Lurie, *Higher algebra*, Proposition 7.3.2.11).

## Main results

* `InfinityCat.IsLinearFunctor.exists_linear_leftAdjoint`: the linear left adjoint.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component)

namespace InfinityCat

open HomotopyAction CategoryTheory.SegalAction TwoCells

attribute [local instance] TwoCells.homCategoryQCat

variable {A : SSet.{u}} {M N : SSet.QCat.{u}} {p : A ⟶ NDelta.{u} 1} {r : M.obj ⟶ A}
  {r' : N.obj ⟶ A} {F : M ⟶ N}

/-- **Linear left adjoints.**  A linear functor whose underlying functor has a left adjoint has a
left adjoint among linear functors with that underlying functor, when the mates at one-letter
words are invertible. -/
theorem IsLinearFunctor.exists_linear_leftAdjoint [InnerFibration p] [InnerFibration (r ≫ p)]
    [InnerFibration (r' ≫ p)] (hM : IsLeftTensored p r) (hN : IsLeftTensored p r')
    (hF : IsLinearFunctor p r r' F.hom) {L₀} (a₀ : InfinityCat.Adjunction L₀ (hF.fibreFunctor 0))
    {Lh} (adj : Lh ⊣ (hF.homotopyLinearHom hM hN).fibreFunctor (o := ordinal 0))
    (hmate : ∀ W : Word (baseFunctor p) (ordinal 0) IsLastVertex,
      (⟨(baseFunctor p).obj W.obj, W.s, W.t⟩ :
          Σ d, (d ⟶ ordinal 0) × (d ⟶ ordinal 0)) =
        ⟨ordinal.{u} 1, vertexHom.{u} 1 0, vertexHom.{u} 1 (Fin.last 1)⟩ →
      ∀ m, IsIso ((adj.homEquiv ((act hN.isTensored_homotopy W).obj m)
          ((act hM.isTensored_homotopy W).obj (Lh.obj m))).symm
        ((act hN.isTensored_homotopy W).map (adj.unit.app m) ≫
          ((hF.homotopyLinearHom hM hN).compIso hM.isTensored_homotopy hN.isTensored_homotopy
            W).inv.app (Lh.obj m)))) :
    ∃ (L : N ⟶ M) (adj' : InfinityCat.Adjunction L F), IsLinearAdjunction p r' r adj' ∧
      ∃ hL : IsLinearFunctor p r' r L.hom, SSet.NatEquiv hL.underlying L₀.hom := by
  have := hM.isIsofibration.1
  have := hN.isIsofibration.1
  have := hM.isIsofibration.2.1
  have := hM.isIsofibration.2.2.1
  have := hN.isIsofibration.2.2.1
  have : InnerFibration (F.hom ≫ r') := by rw [hF.1]; infer_instance
  let Fh := hF.homotopyLinearHom hM hN
  -- a vertex of vertical arrows for each object, with its edge a unit on homotopy categories
  have hz : ∀ n : N.obj _⦋0⦌, ∃ z : (vertArrows r' (𝟙 N.obj) F.hom) _⦋0⦌,
      (vertArrows.π₀ r' (𝟙 N.obj) F.hom).app _ z = n ∧
      IsInitialOver (vertArrows.π₀ r' (𝟙 N.obj) F.hom) z ∧
      ∀ (x : M.obj _⦋0⦌) (e : Edge n (F.hom.app _ x)),
        (vertArrows.π₁ r' (𝟙 N.obj) F.hom).app _ z = x →
        cylinderEdge (vertArrows.arrow (SSet.const (X := Δ[0]) z))
          (stdSimplex.obj₀Equiv.symm 0) = e.edge →
        ∃ (d : _) (hd : (toBaseHo r' ⋙ baseFunctor p).obj (HomotopyCategory.mk n) = d)
          (Ld : _) (adjd : Ld ⊣ Fh.fibreFunctor (o := d))
          (u : Functor.Fiber.fiberInclusion.obj (Ld.obj (Functor.Fiber.mk hd)) ≅
            HomotopyCategory.mk (V := (truncation 2).obj M.obj) x),
          (toBaseHo r ⋙ baseFunctor p).IsHomLift (𝟙 d) u.hom ∧
            Functor.Fiber.fiberInclusion.map (adjd.unit.app (Functor.Fiber.mk hd)) ≫
                Fh.toFunctor.map u.hom =
              HomotopyCategory.homMk e.toTruncated := by
    intro n
    obtain ⟨x, e, he, hdata⟩ := hF.exists_unit_edge hM hN a₀ n
    obtain ⟨z, hz₀, hz₁, hza⟩ := vertArrows.exists_vertex_of_source (q := r') n x e he
    refine ⟨z, hz₀, hF.isInitialOver_of_unit_edge hM hN a₀ adj hmate e hdata z hz₀ hz₁ hza,
      fun x' e' hx' he' => ?_⟩
    obtain rfl : x' = x := hx'.symm.trans hz₁
    obtain rfl : e' = e := Edge.ext (he'.symm.trans hza)
    exact hdata
  choose m hm hinit hdata using hz
  obtain ⟨σ, hσ, hσπ⟩ := IsInitialOver.exists_extension_vertices
    (π := vertArrows.π₀ r' (𝟙 N.obj) F.hom) m (𝟙 N.obj) hm hinit
  obtain ⟨ε, ε₀, ε₁, εq, ⟨s₂, hs₂q, hs₂a, hs₂b, hs₂c⟩, ⟨τ, hτq, hτ₂, hτ₀, hτ₁⟩⟩ :=
    vertArrows.exists_counit_of_isInitialOver σ hσπ fun n => (hσ n).symm ▸ hinit n
  let g : N.obj ⟶ M.obj := σ ≫ vertArrows.π₁ r' (𝟙 N.obj) F.hom
  have hgr : g ≫ r = r' := by rw [← hF.1]; exact vertArrows.target_comp_proj hσπ
  let L : N ⟶ M := ObjectProperty.homMk g
  let η := vertArrows.unit σ
  let adj' : InfinityCat.Adjunction L F :=
    { unit := η
      counit := ε
      ι₀_unit := vertArrows.ι₀_unit hσπ
      ι₁_unit := vertArrows.ι₁_unit σ
      ι₀_counit := ε₀
      ι₁_counit := ε₁
      left_triangle := ⟨s₂, hs₂a, hs₂b, hs₂c⟩
      right_triangle := ⟨τ, hτ₂, hτ₀, hτ₁⟩ }
  have hηr : η ≫ r' = fst _ _ ≫ r' := vertArrows.unit_comp_proj hσπ
  rw [hF.1] at εq hs₂q hτq
  -- its functor of homotopy categories, with its natural unit
  let K := toBaseHo g
  let ηt := HomotopyAction.homotopyNatTrans η (vertArrows.ι₀_unit hσπ) (vertArrows.ι₁_unit σ)
  let eN : ∀ Y : ((truncation 2).obj N.obj).HomotopyCategory, Y ⟶ Fh.toFunctor.obj (K.obj Y) :=
    fun Y => ηt.app Y
  have heN : ∀ n, eN (HomotopyCategory.mk n) = HomotopyCategory.homMk
      (component η (vertArrows.ι₀_unit hσπ) (vertArrows.ι₁_unit σ) n).toTruncated := fun n =>
    HomotopyCategory.mkNatTrans_app_mk _ _ n
  have hnat : ∀ {Y Y' : ((truncation 2).obj N.obj).HomotopyCategory} (φ : Y ⟶ Y'),
      φ ≫ eN Y' = eN Y ≫ Fh.toFunctor.map (K.map φ) := by
    intro Y Y' φ
    obtain ⟨a, rfl⟩ := HomotopyCategory.mk_surjective Y
    obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective Y'
    obtain ⟨e, rfl⟩ := exists_homMk_eq φ
    have key := (homMk_component_square η (vertArrows.ι₀_unit hσπ)
      (vertArrows.ι₁_unit σ) e).symm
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
  have hU : ∀ Y : ((truncation 2).obj N.obj).HomotopyCategory,
      ∀ d (hd : (toBaseHo r' ⋙ baseFunctor p).obj Y = d),
      ∃ (Ld : _) (adjd : Ld ⊣ Fh.fibreFunctor (o := d))
        (u : Functor.Fiber.fiberInclusion.obj (Ld.obj (Functor.Fiber.mk hd)) ≅ K.obj Y),
        (toBaseHo r ⋙ baseFunctor p).IsHomLift (𝟙 d) u.hom ∧
          Functor.Fiber.fiberInclusion.map (adjd.unit.app (Functor.Fiber.mk hd)) ≫
              Fh.toFunctor.map u.hom = eN Y := by
    intro Y d hd
    obtain ⟨n, rfl⟩ := HomotopyCategory.mk_surjective Y
    obtain ⟨d', hd', Ld, adjd, u, hu, hue⟩ := hdata n (g.app _ n)
      (component η (vertArrows.ι₀_unit hσπ) (vertArrows.ι₁_unit σ) n)
      (congrArg ((vertArrows.π₁ r' (𝟙 N.obj) F.hom).app _) (hσ n).symm)
      ((congrArg (fun z => cylinderEdge (vertArrows.arrow (SSet.const (X := Δ[0]) z))
        (stdSimplex.obj₀Equiv.symm 0)) (hσ n).symm).trans
          (vertArrows.yonedaEquiv_component_unit σ n).symm)
    subst hd'
    subst hd
    exact ⟨Ld, adjd, u, hu, hue.trans (heN n).symm⟩
  have hLd : ∀ d, ∃ Ld : (toBaseHo r' ⋙ baseFunctor p).Fiber d ⥤
      (toBaseHo r ⋙ baseFunctor p).Fiber d, Nonempty (Ld ⊣ Fh.fibreFunctor) := fun d => by
    have := isEquivalence_fibreHo (p := p) (r := r) hM.isCoCartesianFibration.1
    have := isEquivalence_fibreHo (p := p) (r := r') hN.isCoCartesianFibration.1
    obtain ⟨k, rfl⟩ := exists_eq_ordinal d
    obtain ⟨Lk, ⟨ak⟩⟩ := hF.exists_fibre_leftAdjoint hM hN a₀ k
    exact Adjunction.exists_leftAdjoint_along ak.homotopyCategoryAdjunction
      (eqToIso (hF.fibreHo_comp_fibreFunctor hM hN k))
  have hL : IsLinearFunctor p r' r g := ⟨hgr, fun e he => by
    have hK := fun {R S} (f : R ⟶ S) {Y Y'} (φ : Y ⟶ Y') =>
      Fh.isStronglyCocartesian_map_of_units (R := R) (S := S) (f := f) (N := Y) (N' := Y')
      (φ := φ) hM.isTensored_homotopy hN.isTensored_homotopy exists_isLastVertex hLd adj
      (fun {d} s => by
        obtain ⟨ψ, hψ, hs⟩ := exists_factor s
        exact ⟨ordinal 1, ψ, vertexHom 1 0, vertexHom 1 (Fin.last 1), isLastVertex_vertexHom 1,
          hψ, hs, hmate⟩)
      K hlift eN hnat (fun Y => hU Y _ rfl)
    let E : Edge (N.obj.δ 1 e) (N.obj.δ 0 e) := Edge.mk' e
    let f := (toBaseHo r' ⋙ baseFunctor p).map (HomotopyCategory.homMk E.toTruncated)
    have hE := isStronglyCocartesian_homMk_of_isCoCartesianEdge (r' := r') (p := p) E he f
      (IsHomLift.map _ _)
    have h := hK f _ hE
    rw [toBaseHo_comp_baseFunctor] at h
    exact @isCoCartesianEdge_of_isStronglyCocartesian _ _ _ hM.isCoCartesianFibration _ _ (E.map g)
      _ _ f h⟩
  refine ⟨L, adj', ⟨hL, hF, hηr, εq, ⟨s₂, hs₂q, hs₂a, hs₂b, hs₂c⟩, τ, hτq, hτ₂, hτ₀, hτ₁⟩,
    hL, ?_⟩
  have hover : ∀ {X : SSet.{u}} {a b : X ⟶ A}, a = b → a ≫ p = b ≫ p := fun h => h ▸ rfl
  have hqM := quasicategory_fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌)
  have hqN := quasicategory_fibre (r' ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌)
  obtain ⟨b₁⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 (nonempty_adjunction_fibreMap
    (qC := r' ≫ p) (qD := r ≫ p) (F := L) (G := F) (by rw [← Category.assoc]; exact hover hgr)
    (by rw [← Category.assoc, hF.1]) adj'
    (by rw [← Category.assoc, ← Category.assoc]; exact hover hηr)
    (by rw [← Category.assoc, ← Category.assoc]; exact hover εq)
    ⟨s₂, by rw [← Category.assoc, ← Category.assoc]; exact hover hs₂q, hs₂a, hs₂b, hs₂c⟩
    ⟨τ, by rw [← Category.assoc, ← Category.assoc]; exact hover hτq, hτ₂, hτ₀, hτ₁⟩
    (NDelta.pt fun _ : Fin 1 => ⦋0⦌))
  obtain ⟨b₂⟩ := (Adjunction.nonempty_iff_bicategory _ _).1 ⟨a₀⟩
  let i := (Bicategory.conjugateIsoEquiv b₁ b₂).symm (Iso.refl _)
  exact CobordismGeneral.Localisation.natEquiv_of_areNaturallyEquivalent
    (areNaturallyEquivalent_of_isIso (hm := ⟨i.hom, i.inv_hom_id, i.hom_inv_id⟩) i.inv)

end InfinityCat
