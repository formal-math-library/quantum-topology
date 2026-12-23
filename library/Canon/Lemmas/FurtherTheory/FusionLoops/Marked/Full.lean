import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.NaturalFamily

/-!
# Simplicial spaces of path components

* `hoArrow_map_injective`: an inclusion of components is injective on arrows of homotopy
  categories.
* `exists_hoArrow_lift`: an arrow between objects of the image comes from an arrow, if the image
  contains them all.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open CobordismLow

universe u

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.Bridge
  MonoidalCategory CartesianMonoidalCategory CobordismLow.DualLink

namespace CobordismLow.DimensionTwo.DualPart

/-- An inclusion of path components of a Kan complex is injective on path components. -/
theorem injective_mapπ₀_of_componentInclusion {A X : SSet.{u}} {i : A ⟶ X}
    (hi : IsComponentInclusion i) [SSet.KanComplex X] : Function.Injective (SSet.mapπ₀ i) := by
  intro a b h
  obtain ⟨a, rfl⟩ := a.mk_surjective
  obtain ⟨b, rfl⟩ := b.mk_surjective
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  obtain ⟨c, hc⟩ := hi.mem_range e.edge (SimplexCategory.δ 1) ⟨a, e.src_eq.symm⟩
  exact SSet.π₀.sound
    { edge := c
      src_eq := hi.injective _ ((NatTrans.naturality_apply i _ c).trans
        ((congrArg (X.map _) hc).trans e.src_eq))
      tgt_eq := hi.injective _ ((NatTrans.naturality_apply i _ c).trans
        ((congrArg (X.map _) hc).trans e.tgt_eq)) }

/-- A point followed by a map is the constant map at the image. -/
theorem symm_comp_eq_const {A X : SSet.{u}} (t : A _⦋0⦌) (k : A ⟶ X) :
    SSet.yonedaEquiv.symm t ≫ k = SSet.const (k.app (op ⦋0⦌) t) := by
  rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]

variable {X X' : SimplicialObject SSet.{u}} {φ : X' ⟶ X}
  (hφ : ∀ l, IsComponentInclusion (φ.app l)) (hK : ∀ n : ℕ, SSet.KanComplex (X _⦋n⦌))

/-- The arrows whose ends lie in the image. -/
def ContainsArrows (φ : X' ⟶ X) : Prop :=
  ∀ e : (X _⦋1⦌) _⦋0⦌, edgeSource X e ∈ Set.range ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) →
    edgeTarget X e ∈ Set.range ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) →
    e ∈ Set.range ((φ.app (op ⦋1⦌)).app (op ⦋0⦌))

include hK in
/-- The spaces of arrows are Kan complexes. -/
theorem kanComplex_mapSpace (x y : (X _⦋0⦌) _⦋0⦌) : SSet.KanComplex (mapSpace X x y) := by
  have := hK 1
  have := hK 0
  have := kanComplex_tensor (X _⦋0⦌) (X _⦋0⦌)
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  exact kanComplex_hoPullback _ _

include hφ in
/-- The spaces of arrows are included by inclusions of path components. -/
theorem isComponentInclusion_mapSpace_map (x y : (X' _⦋0⦌) _⦋0⦌) :
    IsComponentInclusion (mapSpace.map φ x y) :=
  (hφ _).hoPullback_map (.of_isIso (𝟙 _)) ((hφ _).tensorHom (hφ _)) _ _

include hφ hK in
/-- An inclusion of components is injective on arrows of homotopy categories. -/
theorem hoArrow_map_injective :
    Function.Injective (HoArrow.map φ : HoArrow X' → HoArrow X) := by
  intro u v h
  obtain ⟨x, y, c⟩ := u
  obtain ⟨x', y', c'⟩ := v
  obtain rfl : x = x' := (hφ _).injective _ (congrArg HoArrow.src h)
  obtain rfl : y = y' := (hφ _).injective _ (congrArg HoArrow.tgt h)
  have h' := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
  have := kanComplex_mapSpace hK ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x)
    ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) y)
  obtain rfl : c = c' :=
    injective_mapπ₀_of_componentInclusion (isComponentInclusion_mapSpace_map hφ x y) h'
  rfl

/-- The projections of a point of a homotopy fibre product have images in one path component. -/
theorem π₀_fst_eq_π₀_snd {A B Z : SSet.{u}} {f : A ⟶ Z} {g : B ⟶ Z}
    (t : (hoPullback f g) _⦋0⦌) :
    SSet.π₀.mk (f.app (op ⦋0⦌) ((hoPullback.fst f g).app (op ⦋0⦌) t)) =
      SSet.π₀.mk (g.app (op ⦋0⦌) ((hoPullback.snd f g).app (op ⦋0⦌) t)) := by
  have h : ∀ {W : SSet.{u}} (k : hoPullback f g ⟶ W),
      SSet.yonedaEquiv.symm t ≫ k = SSet.const (k.app (op ⦋0⦌) t) := fun k => by
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  obtain ⟨e⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).1
    ⟨SSet.yonedaEquiv.symm t ≫ hoPullback.path f g,
      (by rw [Category.assoc, ← hoPullback.condition₀, h, NatTrans.comp_app_apply] :
        (SSet.yonedaEquiv.symm t ≫ hoPullback.path f g) ≫ pathSpace.ev Z 0 =
          SSet.const (f.app (op ⦋0⦌) ((hoPullback.fst f g).app (op ⦋0⦌) t))),
      (by rw [Category.assoc, ← hoPullback.condition₁, h, NatTrans.comp_app_apply] :
        (SSet.yonedaEquiv.symm t ≫ hoPullback.path f g) ≫ pathSpace.ev Z 1 =
          SSet.const (g.app (op ⦋0⦌) ((hoPullback.snd f g).app (op ⦋0⦌) t)))⟩
  exact SSet.π₀.sound e

include hφ in
/-- The representing points of arrows between objects of the image have their ends in the
image. -/
theorem mem_range_ends {x y : (X' _⦋0⦌) _⦋0⦌}
    (t : (mapSpace X ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x) ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) y)) _⦋0⦌) :
    edgeSource X ((hoPullback.fst _ _).app (op ⦋0⦌) t) ∈
        Set.range ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) ∧
      edgeTarget X ((hoPullback.fst _ _).app (op ⦋0⦌) t) ∈
        Set.range ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) := by
  have h := π₀_fst_eq_π₀_snd t
  constructor
  · refine ((hφ _).mem_range_of_π₀_eq ((π₀_mk_app_eq (fst _ _) h).trans ?_)).2 ⟨x, rfl⟩
    rw [← NatTrans.comp_app_apply, lift_fst]
    exact congrArg SSet.π₀.mk (const_app_vertex _ _)
  · refine ((hφ _).mem_range_of_π₀_eq ((π₀_mk_app_eq (snd _ _) h).trans ?_)).2 ⟨y, rfl⟩
    rw [← NatTrans.comp_app_apply, lift_snd]
    exact congrArg SSet.π₀.mk (const_app_vertex _ _)

include hφ in
/-- A class whose representing point lies in the image comes from a class. -/
theorem exists_mapπ₀_eq {x y : (X' _⦋0⦌) _⦋0⦌}
    (t : (mapSpace X ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x) ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) y)) _⦋0⦌)
    (ht : (hoPullback.fst _ _).app (op ⦋0⦌) t ∈ Set.range ((φ.app (op ⦋1⦌)).app (op ⦋0⦌))) :
    ∃ c, SSet.mapπ₀ (mapSpace.map φ x y) c = SSet.π₀.mk t := by
  have h : ∀ {W : SSet.{u}} (k : mapSpace X _ _ ⟶ W),
      SSet.yonedaEquiv.symm t ≫ k = SSet.const (k.app (op ⦋0⦌) t) := fun k => by
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  obtain ⟨a, ha⟩ := ht
  obtain ⟨ψ, hψ⟩ := IsComponentInclusion.exists_lift_hoPullback (hφ _)
    (.of_isIso (𝟙 (Δ[0] : SSet.{u}))) ((hφ _).tensorHom (hφ _))
    (f' := lift (X'.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X'.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (g' := lift (SSet.const x) (SSet.const y))
    (by ext : 1 <;> simp) (by ext : 1 <;> simp [SSet.const_comp])
    (SSet.yonedaEquiv.symm t)
    (fun s => ⟨a, ha.trans (const_app_vertex _ s).symm |>.trans
      (congrArg (fun k : Δ[0] ⟶ X _⦋1⦌ => k.app (op ⦋0⦌) s) (h _)).symm⟩)
    (fun s => ⟨_, rfl⟩)
  exact ⟨SSet.π₀.mk (SSet.yonedaEquiv ψ), (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk
    ((SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hψ).trans (Equiv.apply_symm_apply _ _))))⟩

include hφ in
/-- An arrow between objects of the image comes from an arrow, if the image contains them all. -/
theorem exists_hoArrow_lift (hcart : ContainsArrows φ) (u : HoArrow X) {x y : (X' _⦋0⦌) _⦋0⦌}
    (hs : u.src = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x)
    (ht : u.tgt = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) y) :
    ∃ v : HoArrow X', v.src = x ∧ v.tgt = y ∧ v.map φ = u := by
  obtain ⟨a, b, c⟩ := u
  change a = _ at hs
  change b = _ at ht
  subst hs ht
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨c', hc'⟩ := exists_mapπ₀_eq hφ t
    (hcart _ (mem_range_ends hφ t).1 (mem_range_ends hφ t).2)
  exact ⟨⟨x, y, c'⟩, rfl, rfl, congrArg (fun w => (⟨_, _, w⟩ : HoArrow X)) hc'⟩

end CobordismLow.DimensionTwo.DualPart

end FurtherTheory.FusionLoops
