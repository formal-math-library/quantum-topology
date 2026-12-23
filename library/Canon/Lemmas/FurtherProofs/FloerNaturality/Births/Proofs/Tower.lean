/-
Towers of handles over a surface, and the composites of births and bends along them.
-/
import Canon.Lemmas.Covering.LocalCocycle
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BendTheory

/-!
# Towers of handles

Handles are added to a based surface one after another. For a pair of handlebodies `(V, X)` with the
first surface as boundary the births compose to a map to the pair `(V + c, X + c)` of the last
surface, and the bends to an isomorphism to `(V + c, X + e)`. The birth is the bend followed by one
product with a top class.

A compression body between the first surface and the last one, and a space in which it lies, are
described by homomorphisms `ι` and `ρ` of the two fundamental groups to that of the compression
body, and `κ` from there to that of the space. A tower is over `ρ` when its circles die under `ρ`,
the dual circles die under `κ ρ`, and what is left is `ι`. The compression body touches the
basepoint from outside, so two towers have the same discs when the same local cocycles off the
basepoint extend over them.

## Main definitions

* `FurtherProofs.FloerNaturality.Tower`, `Tower.IsOver`, `Tower.SameDiscs`;
* `FurtherProofs.FloerNaturality.BendTheory.towerBirth`, `BendTheory.towerBend`;
* `FurtherProofs.FloerNaturality.BendTheory.TowersAgree`: towers over one homomorphism and with
  the same discs have the same births.

## Main results

* `FurtherProofs.FloerNaturality.BendTheory.towerBend_right`: births are bends and one product.
-/

noncomputable section

open CategoryTheory Set Function Canon
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- Handles added to the surface `F₀` one after another. -/
inductive Tower (F₀ : BasedSurface) : BasedSurface → Type 1
  /-- No handle. -/
  | refl : Tower F₀ F₀
  /-- A diffeomorphism of the last surface. -/
  | move {F F' : BasedSurface} (g : Diffeo F F') (t : Tower F₀ F) : Tower F₀ F'
  /-- One more handle. -/
  | handle {F : BasedSurface} (K : Cut F) (e : K.Dual) (t : Tower F₀ K.base) : Tower F₀ F

variable {F₀ F : BasedSurface} {G H : Type*} [Group G] [Group H]

/-- The homomorphism `ρ` is `ρ'` after surgery: they agree on the loops off the circle, which dies
under `ρ`. -/
structure Cut.Lifts (K : Cut F) (ρ' : FundamentalGroup K.base K.base.point →* G)
    (ρ : FundamentalGroup F F.point →* G) : Prop where
  apply_eq (p : Path F.point F.point) (q : Path K.base.point K.base.point)
    (hp : ∀ t, p t ∉ K.curve.range) (hq : ∀ t, q t = K.cap.toFun (p t)) :
    ρ (FundamentalGroup.fromPath (.mk p)) = ρ' (FundamentalGroup.fromPath (.mk q))
  bounds : Body.Bounds ρ.ker K.curve

/-- The circles of the tower die under `ρ`, the dual circles die under `κ ρ`, and on the first
surface `ρ` is `ι`. -/
def Tower.IsOver (ι : FundamentalGroup F₀ F₀.point →* G) (κ : G →* H) :
    ∀ {F : BasedSurface}, Tower F₀ F → (FundamentalGroup F F.point →* G) → Prop
  | _, .refl, ρ => ρ = ι
  | _, .move g t, ρ => t.IsOver ι κ (ρ.comp g.loops)
  | _, .handle K e t, ρ => ∃ ρ' : FundamentalGroup K.base K.base.point →* G,
      t.IsOver ι κ ρ' ∧ K.Lifts ρ' ρ ∧ Body.Bounds (κ.comp ρ).ker e.curve

/-- The function is a local cocycle off the basepoint. -/
def BasedSurface.IsCocycle (F : BasedSurface) (φ : F → F → G) : Prop :=
  IsLocalCocycle fun x y : ({F.point}ᶜ : Set F) => φ x y

/-- The local cocycle `φ` off the basepoint extends over the discs of the handles: off the circle of
the last one it is, up to a potential, a cocycle after surgery, which extends over the others. -/
def Tower.Extends : ∀ {F : BasedSurface}, Tower F₀ F → (F → F → G) → Prop
  | _, .refl, _ => True
  | _, .move g t, φ => t.Extends fun x y => φ (g x) (g y)
  | F, .handle K _ t, φ => ∃ (φ' : K.base → K.base → G) (u : F → G), K.base.IsCocycle φ' ∧
      (∀ x ∉ K.curve.range, x ≠ F.point →
        ∀ᶠ y in 𝓝 x, φ x y = u x * φ' (K.cap.toFun x) (K.cap.toFun y) * (u y)⁻¹) ∧ t.Extends φ'

/-- The same local cocycles off the basepoint extend over the discs of both towers. -/
def Tower.SameDiscs (t t' : Tower F₀ F) : Prop :=
  ∀ {G : Type} [Group G] {φ : F → F → G}, F.IsCocycle φ → (t.Extends φ ↔ t'.Extends φ)

namespace BendTheory

variable {C : Type u} [Category.{v} C] (T : BendTheory C)

/-- The pair of the last surface of a tower in which the circles bound on both sides. -/
def towerSum : ∀ {F : BasedSurface}, Tower F₀ F → T.Pair F₀ → T.Pair F
  | _, .refl, P => P
  | _, .move g t, P => T.move g (towerSum t P)
  | _, .handle K _ t, P => T.sum K (towerSum t P)

/-- The births of a tower. -/
def towerBirth : ∀ {F : BasedSurface} (t : Tower F₀ F) (P : T.Pair F₀),
    T.obj P ⟶ T.obj (T.towerSum t P)
  | _, .refl, P => 𝟙 (T.obj P)
  | _, .move g t, P => towerBirth t P ≫ (T.map g rfl).hom
  | _, .handle K e t, P => towerBirth t P ≫ T.birth K e (T.towerSum t P)

/-- The pair of the last surface of a tower in which the circles bound on one side and the dual
circles on the other. -/
def towerPair : ∀ {F : BasedSurface}, Tower F₀ F → T.Pair F₀ → T.Pair F
  | _, .refl, P => P
  | _, .move g t, P => T.move g (towerPair t P)
  | _, .handle K e t, P => T.bend K e (towerPair t P)

/-- The bends of a tower. -/
def towerBend : ∀ {F : BasedSurface} (t : Tower F₀ F) (P : T.Pair F₀),
    T.obj P ≅ T.obj (T.towerPair t P)
  | _, .refl, P => Iso.refl (T.obj P)
  | _, .move g t, P => towerBend t P ≪≫ T.map g rfl
  | _, .handle K e t, P => towerBend t P ≪≫ T.bendIso K e (T.towerPair t P)

/-- The dual circles of a tower are exchanged for the circles. -/
theorem exchange_tower : ∀ {F : BasedSurface} (t : Tower F₀ F) (P : T.Pair F₀),
    T.Exchange (T.towerPair t P) (T.towerSum t P)
  | _, .refl, P => T.exchange_refl P
  | _, .move g t, P => T.exchange_move g (exchange_tower t P)
  | _, .handle K e t, P => T.exchange_bend_sum K e (exchange_tower t P)

/-- **The births of a tower** are its bends and one product with a top class. -/
theorem towerBend_right : ∀ {F : BasedSurface} (t : Tower F₀ F) (P : T.Pair F₀),
    (T.towerBend t P).hom ≫ T.right (T.exchange_tower t P) = T.towerBirth t P
  | _, .refl, P => by
    show 𝟙 (T.obj P) ≫ T.right (T.exchange_refl P) = 𝟙 (T.obj P)
    rw [T.right_refl, Category.id_comp]
  | _, .move g t, P => by
    show ((T.towerBend t P).hom ≫ (T.map g rfl).hom) ≫
      T.right (T.exchange_move g (T.exchange_tower t P)) = T.towerBirth t P ≫ (T.map g rfl).hom
    rw [Category.assoc, ← T.right_map g (T.exchange_tower t P), ← Category.assoc,
      towerBend_right t P]
  | _, .handle K e t, P => by
    show ((T.towerBend t P).hom ≫ (T.bendIso K e _).hom) ≫
      T.right (T.exchange_bend_sum K e (T.exchange_tower t P)) = T.towerBirth t P ≫ T.birth K e _
    rw [Category.assoc, T.bendIso_right_sum K e (T.exchange_tower t P), ← Category.assoc,
      towerBend_right t P]

/-- The births of a tower are monomorphisms. -/
instance mono_towerBirth : ∀ {F : BasedSurface} (t : Tower F₀ F) (P : T.Pair F₀),
    Mono (T.towerBirth t P)
  | _, .refl, P => inferInstanceAs (Mono (𝟙 (T.obj P)))
  | _, .move g t, P =>
    have := mono_towerBirth t P
    inferInstanceAs (Mono (T.towerBirth t P ≫ (T.map g rfl).hom))
  | _, .handle K e t, P =>
    have := mono_towerBirth t P
    inferInstanceAs (Mono (T.towerBirth t P ≫ T.birth K e _))

/-- The product that leads from the bends of a tower to its births is a monomorphism. -/
theorem mono_right_tower (t : Tower F₀ F) (P : T.Pair F₀) :
    Mono (T.right (T.exchange_tower t P)) := by
  rw [show T.right (T.exchange_tower t P) = (T.towerBend t P).inv ≫ T.towerBirth t P by
    rw [← T.towerBend_right, Iso.inv_hom_id_assoc]]
  infer_instance

/-- **Towers over one homomorphism with the same discs have the same births**, for pairs of which
the second handlebody consists of the loops that die under `κ ι`. -/
def TowersAgree : Prop :=
  ∀ {F₀ F : BasedSurface} {G H : Type} [Group G] [Group H]
    {ι : FundamentalGroup F₀ F₀.point →* G} {κ : G →* H} {ρ : FundamentalGroup F F.point →* G}
    {t t' : Tower F₀ F} (P : T.Pair F₀), Injective ι → T.upper P = (κ.comp ι).ker →
      t.IsOver ι κ ρ → t'.IsOver ι κ ρ → t.SameDiscs t' → ∃ h : T.towerSum t P = T.towerSum t' P,
        T.towerBirth t P ≫ eqToHom (congrArg T.obj h) = T.towerBirth t' P

variable {T}

/-- A diffeomorphism carries the bends of one tower to those of another when the image of the first
tower and the second one are over one homomorphism and have the same discs. -/
theorem TowersAgree.towerBend_map (hT : T.TowersAgree) {F' : BasedSurface} {G H : Type} [Group G]
    [Group H] {ι : FundamentalGroup F₀ F₀.point →* G} {κ : G →* H}
    {ρ : FundamentalGroup F' F'.point →* G} {t : Tower F₀ F} {t' : Tower F₀ F'} {g : Diffeo F F'}
    {P : T.Pair F₀} (hι : Injective ι) (hP : T.upper P = (κ.comp ι).ker)
    (h : t.IsOver ι κ (ρ.comp g.loops)) (h' : t'.IsOver ι κ ρ)
    (hd : Tower.SameDiscs (.move g t) t') (hg : T.move g (T.towerPair t P) = T.towerPair t' P) :
    T.towerBend t P ≪≫ T.map g hg = T.towerBend t' P := by
  obtain ⟨h1, h2⟩ := hT (t := .move g t) P hι hP h h' hd
  have h3 : T.towerBirth t P ≫ (T.map g h1).hom = T.towerBirth t' P :=
    (congrArg (T.towerBirth t P ≫ ·) (T.map_comp_eqToHom g h1).symm).trans
      ((Category.assoc _ _ _).symm.trans h2)
  have h4 := T.mono_right_tower t' P
  refine Iso.ext ((cancel_mono (T.right (T.exchange_tower t' P))).1 ?_)
  rw [Iso.trans_hom, Category.assoc, ← T.right_map g (T.exchange_tower t P) _ hg h1,
    ← Category.assoc, T.towerBend_right, h3, T.towerBend_right]

end BendTheory

end FurtherProofs.FloerNaturality

end
