/-
Composites of births along a system of circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Arrows
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CircleSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DiffeoLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DualBetween
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.KernelSpan

/-!
# Births along a system of circles

A composite of births is along a system of circles of the last surface when its handles are the
circles. The dual circles are good: they die in a given space. Such a composite does not depend on
the dual circles.

## Main definitions

* `FurtherProofs.FloerNaturality.BendTheory.Arrow.IsAlong`: composites of births along circles;
* `FurtherProofs.FloerNaturality.BendTheory.Arrow.IsSplit`: the last product with a top class.

## Main results

* `FurtherProofs.FloerNaturality.BendTheory.Arrow.IsAlong.isSplit`: such a composite is one
  product with a top class after bends.
-/

noncomputable section

open CategoryTheory Set Function Canon
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F₀ F F' : BasedSurface} {G H : Type*} [Group G] [Group H]

/-- Homomorphisms that agree off a circle agree after a further homomorphism. -/
theorem Cut.Lifts.comp {K : Cut F} {ρ' : FundamentalGroup K.base K.base.point →* G}
    {ρ : FundamentalGroup F F.point →* G} (h : K.Lifts ρ' ρ) (κ : G →* H) :
    K.Lifts (κ.comp ρ') (κ.comp ρ) :=
  ⟨fun p q hp hq => congrArg κ (h.apply_eq p q hp hq),
    h.bounds.mono fun x hx => by rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hx, map_one]⟩

/-- The closed curve of two dual circles dies in every larger handlebody. -/
theorem Cut.Dual.Near.mono {K : Cut F} {X Y : Body K.base} {e e' : K.Dual} (h : e.Near X e')
    (hX : X ≤ Y) : e.Near Y e' :=
  let ⟨u, a, a', ha, ha', hm⟩ := h
  ⟨u, a, a', ha, ha', hX hm⟩

namespace BendTheory

variable {C : Type u} [Category.{v} C] {T : BendTheory C} {P : T.Pair F₀}

/-- The second handlebody of a pair is a normal subgroup. -/
theorem normal_upper (Q : T.Pair F) : (T.upper Q).Normal :=
  let ⟨_, _, h⟩ := T.exists_system Q
  h.2.2.2.1

namespace Arrow

/-- The pair `P` itself. -/
def refl (P : T.Pair F₀) : T.Arrow P F₀ :=
  ⟨P, 𝟙 (T.obj P)⟩

/-- The morphism is one to a pair `y` followed by a product with a top class, and the loops in `N`
are products of loops that die in one of the two second handlebodies. -/
def IsSplit (N : Body F) (x : T.Arrow P F) : Prop :=
  ∃ (y : T.Arrow P F) (h : T.Exchange y.pair x.pair), y.hom ≫ T.right h = x.hom ∧
    N ≤ T.upper y.pair ⊔ T.upper x.pair

/-- **Births do not depend on the dual circle** as long as it dies in the space of which the loops
are products of loops in the two second handlebodies. -/
theorem IsSplit.handle_eq (hT : T.BirthsAgree) {K : Cut F} {N : Body K.base} {x : T.Arrow P K.base}
    (hx : x.IsSplit N) {e e' : K.Dual} (he : e.Near N e') : x.handle K e = x.handle K e' := by
  obtain ⟨y, h, hy, hN⟩ := hx
  obtain ⟨d, hd, hd'⟩ := Cut.Dual.exists_near_near (normal_upper y.pair) (he.mono hN)
  rw [← Arrow.handle_eq hT hd']
  refine congrArg (fun b => (⟨T.sum K x.pair, b⟩ : T.Arrow P F)) ?_
  rw [← hy, Category.assoc, Category.assoc, ← T.birth_right K e h, ← T.birth_right K d h,
    hT K e d y.pair hd]

variable (ι : FundamentalGroup F₀ F₀.point →* G) (κ : G →* H)

/-- The morphism is a composite of births along the circles in `c`. The circles die under `ρ`, dual
circles under `κ ρ`, and on the first surface `ρ` is `ι`. -/
inductive IsAlong (P : T.Pair F₀) : ∀ {F : BasedSurface}, (FundamentalGroup F F.point →* G) →
    Set (Set F) → T.Arrow P F → Prop
  | move {F : BasedSurface} {ρ : FundamentalGroup F F.point →* G} (g : Diffeo F₀ F)
      (h : ρ.comp g.loops = ι) : IsAlong P ρ ∅ ((refl P).move g)
  | handle {F : BasedSurface} {ρ : FundamentalGroup F F.point →* G} {c : Set (Set F)} (K : Cut F)
      (e : K.Dual) {ρ' : FundamentalGroup K.base K.base.point →* G} {x : T.Arrow P K.base}
      (hK : K.curve.range ∈ c) (hρ : K.Lifts ρ' ρ) (he : Body.Bounds (κ.comp ρ).ker e.curve)
      (hx : IsAlong P ρ' (K.after c) x) : IsAlong P ρ c (x.handle K e)

variable {ι κ} {ρ : FundamentalGroup F F.point →* G} {c : Set (Set F)} {x : T.Arrow P F}

/-- **Composites of births are bends and one product**, and the loops that die under `κ ρ` are
products of loops that die in one of the two second handlebodies. -/
theorem IsAlong.isSplit (hP : T.upper P = (κ.comp ι).ker) (h : IsAlong ι κ P ρ c x) :
    x.IsSplit (κ.comp ρ).ker := by
  induction h with
  | @move F ρ g h =>
    refine ⟨_, T.exchange_refl _, by rw [T.right_refl, Category.comp_id], le_sup_of_le_left ?_⟩
    rintro z hz
    obtain ⟨z, rfl⟩ := g.loops_surjective z
    show g.loops z ∈ T.upper (T.move g P)
    rw [T.upper_move, hP]
    refine ⟨z, ?_, rfl⟩
    rw [← h]
    exact hz
  | @handle F ρ c K e ρ' x hK hρ he hx ih =>
    obtain ⟨y, h, hy, hN⟩ := ih
    refine ⟨⟨T.bend K e y.pair, y.hom ≫ (T.bendIso K e y.pair).hom⟩, T.exchange_bend_sum K e h, ?_,
      (hρ.comp κ).ker_le_sup (T.adds_upper_bend K e y.pair) (T.adds_upper_sum K x.pair)
        (normal_upper _) (normal_upper _) (normal_upper _) he hN⟩
    show (y.hom ≫ (T.bendIso K e y.pair).hom) ≫ T.right (T.exchange_bend_sum K e h) =
      x.hom ≫ T.birth K e x.pair
    rw [Category.assoc, T.bendIso_right_sum K e h, ← Category.assoc, hy]

end Arrow

end BendTheory

end FurtherProofs.FloerNaturality

end
