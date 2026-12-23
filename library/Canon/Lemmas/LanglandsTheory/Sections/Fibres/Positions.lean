import Canon.InfinityCat.CorrespondenceFamilyPullback
import Canon.Lemmas.LanglandsTheory.Sections.Fibres.Summands
import Canon.Lemmas.LanglandsTheory.Sections.Fibres.TupleFibre

/-!
# Sections over a tuple, position by position

The parts of a tuple are its positions, and no map joins two of them.  So the points over the
parts are the coproduct of the points over the operations of the positions, and pullback along a
map of points has a right adjoint on the fibre over the tuple as soon as it has one at each
position.  Its counit at an object is then the counit at each position.

See more: Lurie, *Higher algebra*, Proposition 2.1.2.12; *Higher topos theory*, Section 4.3.2.

## Main definitions and results

* `LanglandsTheory.Sections.positionPoints`, `toParts`: the points at a position, with
  `toParts_bijective`.
* `LanglandsTheory.Sections.exists_adjunction_fibreMap_pullback`: the adjunction on the fibre.
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Sections

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W W' : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (p : E ⟶ B ⊗ NFin.{w})
  (σ₀ : ComposableArrows O 0)

/-- The part of a tuple at a position. -/
abbrev positionPart (r : Fin (π.obj (σ₀.obj 0)).card) : SubOperation π (constantChain σ₀ 0) :=
  partOfTriple r ⟨(0, 0, OrderDual.toDual 0), le_rfl, le_rfl⟩

/-- The operation at a position of a tuple. -/
abbrev positionOperation (r : Fin (π.obj (σ₀.obj 0)).card) : Operation π :=
  (SubOperation.toOperation _).obj (positionPart σ₀ r)

/-- **The points at a position** of a tuple. -/
abbrev positionPoints (r : Fin (π.obj (σ₀.obj 0)).card) : SSet.{w} :=
  pullback (SSet.const (nerveEquiv.symm (positionOperation σ₀ r)) :
    Δ[0] ⟶ nerve (Operation π)) ω

/-- A position gives a constant chain of parts. -/
theorem const_positionPart_toOperation (r : Fin (π.obj (σ₀.obj 0)).card) {K : SSet.{w}} :
    (SSet.const (nerveEquiv.symm (positionPart σ₀ r)) : K ⟶ _) ≫
        nerveMap (SubOperation.toOperation _) =
      SSet.const (nerveEquiv.symm (positionOperation σ₀ r)) :=
  (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))

/-- The points at a position among those over the parts. -/
def toParts (r : Fin (π.obj (σ₀.obj 0)).card) :
    positionPoints ω σ₀ r ⟶ partPoints ω (constantChain σ₀ 0) :=
  pullback.lift (pullback.fst _ _ ≫ SSet.const (nerveEquiv.symm (positionPart σ₀ r)))
    (pullback.snd _ _) (by
      rw [Category.assoc, const_positionPart_toOperation]
      exact pullback.condition)

/-- A map of parts of a tuple keeps the position. -/
theorem root_eq_of_hom {x y : SubOperation π (constantChain σ₀ 0)} (f : x ⟶ y) :
    HEq x.root y.root := by
  have hr := f.map_root
  obtain ⟨a, b, c, _, _, r⟩ := x
  obtain ⟨a', b', c', _, _, r'⟩ := y
  obtain rfl : c = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : c' = 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [show (constantChain σ₀ 0).map (homOfLE _) = 𝟙 _ from (constantChain σ₀ 0).map_id 0,
    positionMap_id] at hr
  exact heq_of_eq (Option.some_injective _ hr).symm

/-- A chain of parts of a tuple is constant at a position. -/
theorem exists_eq_const_positionPart {n : ℕ}
    (F : Δ[n] ⟶ nerve (SubOperation π (constantChain σ₀ 0))) :
    ∃ r, F = SSet.const (nerveEquiv.symm (positionPart σ₀ r)) := by
  let G := SSet.yonedaEquiv F
  have key : ∀ x : SubOperation π (constantChain σ₀ 0),
      ∃ r, x = positionPart σ₀ r ∧ HEq x.root r := fun x => by
    obtain ⟨a, b, c, _, _, r⟩ := x
    obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : c = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨r, rfl, HEq.rfl⟩
  obtain ⟨r, h0, hr⟩ := key (G.obj 0)
  refine ⟨r, SSet.yonedaEquiv.injective (CategoryTheory.Functor.ext (fun k => ?_)
    fun _ _ _ => Subsingleton.elim (α := SubOperation.Hom _ _) _ _)⟩
  obtain ⟨s, hs, hs'⟩ := key (G.obj k)
  have h := (root_eq_of_hom σ₀ (G.map (homOfLE (Fin.zero_le k)))).symm
  obtain rfl : s = r := eq_of_heq (hs'.symm.trans (h.trans hr))
  exact hs

/-- **The points over the parts of a tuple are those at its positions.** -/
theorem toParts_bijective (d : SimplexCategoryᵒᵖ) :
    Function.Bijective fun x : Σ r : ULift.{w} (Fin (π.obj (σ₀.obj 0)).card),
      (positionPoints ω σ₀ r.down).obj d => (toParts ω σ₀ x.1.down).app d x.2 := by
  obtain ⟨⟨n⟩⟩ := d
  refine ⟨fun ⟨⟨r⟩, x⟩ ⟨⟨r'⟩, x'⟩ h => ?_, fun z => ?_⟩
  · replace h : SSet.yonedaEquiv.symm x ≫ toParts ω σ₀ r =
        SSet.yonedaEquiv.symm x' ≫ toParts ω σ₀ r' :=
      (SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg _ h).trans
        (SSet.yonedaEquiv_symm_comp _ _).symm)
    have h₁ := h =≫ pullback.fst _ _
    have h₂ := h =≫ pullback.snd _ _
    simp only [toParts, Category.assoc, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
    have h₃ : positionPart σ₀ r = positionPart σ₀ r' :=
      congrArg (fun F : Δ[n] ⟶ nerve (SubOperation π (constantChain σ₀ 0)) =>
        (SSet.yonedaEquiv F : ComposableArrows _ n).obj 0) h₁
    obtain rfl : r = r' := eq_of_heq (congr_arg_heq SubOperation.root h₃)
    obtain rfl : x = x' := SSet.yonedaEquiv.symm.injective
      (pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) h₂)
    rfl
  · let F := SSet.yonedaEquiv.symm z
    obtain ⟨r, hr⟩ := exists_eq_const_positionPart σ₀ (F ≫ pullback.fst _ _)
    refine ⟨⟨⟨r⟩, SSet.yonedaEquiv (pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _)
      (F ≫ pullback.snd _ _) ?_)⟩, SSet.yonedaEquiv.symm.injective ?_⟩
    · rw [Category.assoc, ← pullback.condition, reassoc_of% hr, const_positionPart_toOperation]
      exact SSet.comp_const _ _
    · refine (SSet.yonedaEquiv_symm_comp _ _).symm.trans ?_
      rw [Equiv.symm_apply_apply]
      refine pullback.hom_ext ?_ ?_
      · rw [toParts, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
        exact (SSet.comp_const _ _).trans hr.symm
      · rw [toParts, Category.assoc, pullback.lift_snd, pullback.lift_snd]

/-- The sections over a tuple at a position. -/
abbrev positionBase (r : Fin (π.obj (σ₀.obj 0)).card) : positionPoints ω σ₀ r ⟶ B ⊗ NFin.{w} :=
  toParts ω σ₀ r ≫ vertexBase ω β σ₀

variable {ω β} {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B} (g : W' ⟶ W)
  (hω : g ≫ ω = ω') (hβ : g ≫ β = β')

/-- The map of points at a position. -/
def mapPosition (r : Fin (π.obj (σ₀.obj 0)).card) :
    positionPoints ω' σ₀ r ⟶ positionPoints ω σ₀ r :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g)
    (by rw [Category.assoc, hω]; exact pullback.condition)

/-- The maps at the positions are those over the parts. -/
theorem mapPosition_toParts (r : Fin (π.obj (σ₀.obj 0)).card) :
    mapPosition σ₀ g hω r ≫ toParts ω σ₀ r =
      toParts ω' σ₀ r ≫ partPoints.map g hω (constantChain σ₀ 0) := by
  refine pullback.hom_ext ?_ ?_
  · simp only [mapPosition, toParts, partPoints.map, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc]
  · simp only [mapPosition, toParts, partPoints.map, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc]

include hβ in
/-- They keep the base. -/
theorem mapPosition_base (r : Fin (π.obj (σ₀.obj 0)).card) :
    mapPosition σ₀ g hω r ≫ positionBase ω β σ₀ r = positionBase ω' β' σ₀ r := by
  rw [reassoc_of% (mapPosition_toParts σ₀ g hω r)]
  exact congrArg (_ ≫ ·) (partPoints.map_base g hω hβ _)

variable [InnerFibration p] [Quasicategory (B ⊗ NFin.{w})]
  [Quasicategory (tupleFibre ω β p σ₀)] [Quasicategory (tupleFibre ω' β' p σ₀)]

/-- **Pullback on the fibre over a tuple has a right adjoint when it has one at each position.**
The counit at an object is constant along the levels, and at each position it is the counit
there. -/
theorem exists_adjunction_fibreMap_pullback
    (G : ∀ r, sectionsQCat p (positionBase ω' β' σ₀ r) ⟶ sectionsQCat p (positionBase ω β σ₀ r))
    (adj : ∀ r, InfinityCat.Adjunction
      (restrictionFunctor (mapPosition σ₀ g hω r) (mapPosition_base σ₀ g hω hβ r)) (G r)) :
    ∃ (R : (⟨tupleFibre ω' β' p σ₀, inferInstance⟩ : SSet.QCat.{w}) ⟶
        ⟨tupleFibre ω β p σ₀, inferInstance⟩)
      (A : InfinityCat.Adjunction (ObjectProperty.homMk
        (fibreMap (correspondenceFamily.pullback p g hω hβ)
          (correspondenceFamily.pullback_proj p g hω hβ) (σ₀ : (nerve O) _⦋0⦌)) :
        (⟨tupleFibre ω β p σ₀, inferInstance⟩ : SSet.QCat.{w}) ⟶
          ⟨tupleFibre ω' β' p σ₀, inferInstance⟩) R),
      ∀ y, ∃ e : (vertexSections ω' β' p σ₀) _⦋1⦌,
        (MapEdge.component A.counit A.ι₀_counit A.ι₁_counit y).edge =
            (toFibre ω' β' p σ₀).app _ e ∧
          ∀ r, ∃ z, (MarkedPair.restriction p (toParts ω' σ₀ r) rfl).app _ e =
            (MapEdge.component (adj r).counit (adj r).ι₀_counit (adj r).ι₁_counit z).edge := by
  obtain ⟨R₀, A₀, hA₀⟩ := exists_adjunction_restriction_of_summands (q := p)
    (u := vertexBase ω β σ₀) (u' := vertexBase ω' β' σ₀)
    (fun r : ULift.{w} (Fin (π.obj (σ₀.obj 0)).card) => toParts ω σ₀ r.down)
    (fun r => toParts ω' σ₀ r.down) (fun d => toParts_bijective ω σ₀ d)
    (fun d => toParts_bijective ω' σ₀ d) (partPoints.map g hω (constantChain σ₀ 0))
    (partPoints.map_base g hω hβ _) (fun r => mapPosition σ₀ g hω r.down)
    (fun r => mapPosition_toParts σ₀ g hω r.down) (fun r => G r.down) (fun r => adj r.down)
  let eP : levelValues (sectionsQCat p (vertexBase ω β σ₀)).obj ≅
      (⟨tupleFibre ω β p σ₀, inferInstance⟩ : SSet.QCat.{w}).obj := fibreIso ω β p σ₀
  let eQ : levelValues (sectionsQCat p (vertexBase ω' β' σ₀)).obj ≅
      (⟨tupleFibre ω' β' p σ₀, inferInstance⟩ : SSet.QCat.{w}).obj := fibreIso ω' β' p σ₀
  have hF : (ObjectProperty.homMk (fibreMap (correspondenceFamily.pullback p g hω hβ)
        (correspondenceFamily.pullback_proj p g hω hβ) (σ₀ : (nerve O) _⦋0⦌)) :
      (⟨tupleFibre ω β p σ₀, inferInstance⟩ : SSet.QCat.{w}) ⟶
        ⟨tupleFibre ω' β' p σ₀, inferInstance⟩) =
      levelValues.modelFunctor eP eQ
        (restrictionFunctor (q := p) (partPoints.map g hω (constantChain σ₀ 0))
          (partPoints.map_base g hω hβ _)) :=
    ObjectProperty.hom_ext _ (fibreMap_pullback p σ₀ g hω hβ)
  rw [hF]
  refine ⟨_, levelValues.adjunction eP eQ A₀, fun y => ⟨_,
    (levelValues.component_counit eP eQ A₀ y).trans (fibreIso_hom_constantEdge ω' β' p σ₀ _),
    fun r => ⟨_, hA₀ ⟨r⟩ _⟩⟩⟩

end LanglandsTheory.Sections

end
