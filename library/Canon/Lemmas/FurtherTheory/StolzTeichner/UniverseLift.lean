import Canon.Lemmas.FurtherTheory.StolzTeichner.LocalCoords
import Canon.Lemmas.FurtherTheory.StolzTeichner.WholePlane

/-!
# Supermanifolds in higher universes

Superdomains are built in the lowest universe.  Their copies in a higher universe are test objects
for the supermanifolds there.

## Main definitions

* `FurtherTheory.CSManifold.uLift M`: the copy of a supermanifold `M` in a higher universe.
* `FurtherTheory.SuperTrivialization.ofLift t`: the morphism from the copy of a superdomain that is
  given by a trivialisation `t`.
-/

open TopologicalSpace Set
open Supermanifold (chartPreimage)

noncomputable section

universe u

namespace FurtherTheory

/-- The copy of a commutative superalgebra over `ℂ` in a higher universe. -/
def ComplexSuperalgebra.uLift (A : ComplexSuperalgebra.{0}) : ComplexSuperalgebra.{u} where
  carrier := ULift.{u} A
  parity := (ULift.algEquiv.trans A.parity).trans ULift.algEquiv.symm
  parity_parity a := congrArg ULift.up (A.parity_parity a.down)
  even_comm a b h := congrArg ULift.up (A.even_comm a.down b.down (congrArg ULift.down h))
  odd_comm a b h := congrArg ULift.up (A.odd_comm a.down b.down (congrArg ULift.down h))
  coe_smul r a := congrArg ULift.up (A.coe_smul r a.down)
  parity_smul c a := congrArg ULift.up (A.parity_smul c a.down)

/-- The copy of a homomorphism in a higher universe. -/
def ComplexSuperalgebra.Hom.uLift {A B : ComplexSuperalgebra.{0}} (f : Hom A B) :
    Hom A.uLift.{u} B.uLift.{u} where
  toAlgHom := (ULift.algEquiv.symm.toAlgHom.comp f.toAlgHom).comp ULift.algEquiv.toAlgHom
  map_parity a := congrArg ULift.up (f.map_parity a.down)

namespace CSManifold

variable {M N : CSManifold.{0}}

/-- The copy of a supermanifold in a higher universe. -/
def uLift (M : CSManifold.{0}) : CSManifold.{u} where
  space := ULift.{u} M.space
  t2Space := Homeomorph.ulift.symm.t2Space
  secondCountable := Homeomorph.ulift.secondCountableTopology
  functions U := (M.functions (Opens.comap ⟨ULift.up, continuous_uliftUp⟩ U)).uLift
  restrict h := (M.restrict (OrderHomClass.mono (Opens.comap _) h)).uLift
  restrict_refl U a := congrArg ULift.up (M.restrict_refl _ a.down)
  restrict_restrict h h' a := congrArg ULift.up (M.restrict_restrict _ _ a.down)
  glue U s h := by
    obtain ⟨a, ha, hu⟩ := existsUnique_glue (M := M)
      (U := Opens.comap ⟨ULift.up, continuous_uliftUp⟩ (iSup U))
      (fun i => OrderHomClass.mono (Opens.comap ⟨ULift.up, continuous_uliftUp⟩) (le_iSup U i))
      (fun x hx => (Opens.mem_iSup (x := ULift.up x)).1 hx) (fun i => (s i).down)
      fun i j => congrArg ULift.down (h i j)
    exact ⟨⟨a⟩, fun i => congrArg ULift.up (ha i), fun b hb => congrArg ULift.up
      (hu b.down fun i => congrArg ULift.down (hb i))⟩
  evenDim := M.evenDim
  oddDim := M.oddDim
  locallyTrivial x := by
    obtain ⟨t, ht⟩ := M.locallyTrivial x.down
    let c : Opens.comap ⟨ULift.down, continuous_uliftDown⟩ t.domain ≃ₜ t.image :=
      (Homeomorph.ulift.subtype fun _ => Iff.rfl).trans t.chart
    have hc : ∀ V, chartPreimage t.chart V =
        Opens.comap ⟨ULift.up, continuous_uliftUp⟩ (chartPreimage c V) := fun V => by
      ext y
      exact ⟨fun ⟨x, hx, e⟩ => ⟨⟨⟨x.1⟩, x.2⟩, hx, congrArg ULift.up e⟩,
        fun ⟨x, hx, e⟩ => ⟨⟨x.1.down, x.2⟩, hx, congrArg ULift.down e⟩⟩
    exact ⟨{
      domain := _
      image := t.image
      chart := c
      triv := fun V hV => ULift.algEquiv.trans ((M.restrictEquiv (hc V)).trans (t.triv V hV))
      triv_parity := fun V hV a x => by
        refine Eq.trans ?_ (t.triv_parity V hV _ x)
        exact congrArg (fun b => (t.triv V hV b).1 x) ((M.restrict (hc V).le).map_parity _)
      triv_restrict := fun V V' h h' a x => by
        refine Eq.trans ?_ (t.triv_restrict V V' h h' _ x)
        exact congrArg (fun b => (t.triv V (h.trans h') b).1 x)
          ((M.restrict_restrict _ _ _).trans (M.restrict_restrict _ _ _).symm) }, ht⟩

/-- The copy of a morphism in a higher universe. -/
def Hom.uLift (f : Hom M N) : Hom M.uLift.{u} N.uLift.{u} where
  toContinuousMap := ⟨ULift.map f, continuous_uliftUp.comp
    (f.toContinuousMap.continuous.comp continuous_uliftDown)⟩
  pullback V := (f.pullback (Opens.comap ⟨ULift.up, continuous_uliftUp⟩ V)).uLift
  pullback_restrict _ a := congrArg ULift.up (f.pullback_restrict _ a.down)

theorem HasValue.uLift {U : Opens M.space} {a : M.functions U} {x : M.space} {c : ℂ}
    (h : M.HasValue a x c) :
    M.uLift.{u}.HasValue (U := Opens.comap ⟨ULift.down, continuous_uliftDown⟩ U) ⟨a⟩ ⟨x⟩ c :=
  fun d hd => by
    obtain ⟨V, hV, hx, h⟩ := h d hd
    exact ⟨Opens.comap ⟨ULift.down, continuous_uliftDown⟩ V, fun _ hy => hV hy, hx,
      h.map (ULift.algEquiv (R := ℂ)).symm⟩

end CSManifold

/-- The copy of a point of the plane in a higher universe. -/
def PlanePoint.uLift {M : CSManifold.{0}} (m : PlanePoint M ⊤) : PlanePoint M.uLift.{u} ⊤ where
  z := ⟨m.z⟩
  zbar := ⟨m.zbar⟩
  θ := ⟨m.θ⟩
  parity_z := congrArg ULift.up m.parity_z
  parity_zbar := congrArg ULift.up m.parity_zbar
  parity_θ := congrArg ULift.up m.parity_θ
  conj x _ := let ⟨c, hc, hc'⟩ := m.conj x.down trivial; ⟨c, hc.uLift, hc'.uLift⟩

/-- The morphism of a trivialisation from the copy of a superdomain. -/
def SuperTrivialization.ofLift {M : CSManifold.{u}} {p q : ℕ} (t : M.Trivialization p q) :
    CSManifold.Hom (CSManifold.superDomain p q t.image).uLift M where
  toContinuousMap := ⟨fun z => (t.chart.symm z.down).1,
    continuous_subtype_val.comp (t.chart.symm.continuous.comp continuous_uliftDown)⟩
  pullback V :=
    { toAlgHom := ULift.algEquiv.symm.toAlgHom.comp (t.onCoords V)
      map_parity := fun a => congrArg ULift.up (Subtype.ext (funext fun x =>
        (congrArg (fun b => (t.triv _ (t.coords_le V) b).1 x) ((M.restrict _).map_parity a)).trans
          (t.triv_parity _ _ _ x))) }
  pullback_restrict h a := congrArg ULift.up (t.onCoords_restrict h a)

end FurtherTheory
