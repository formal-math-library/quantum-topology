/-
Torus bundles over two products of moduli spaces that correspond to each other.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.EulerUnit
import Canon.Lemmas.GromovWitten.FixedMaps.VertexTerm

/-!
# Carried torus bundles

A map between two products of moduli spaces of stable curves pulls classes back.  It carries a torus
bundle on one product to one on the other if their summands correspond: the torus acts on them with
the same weights, and the Euler classes are pulled back to each other.

## Main definitions

* `GromovWitten.FixedMaps.TorusBundle.Carries`: the torus bundles correspond.

## Main results

* `GromovWitten.FixedMaps.TorusBundle.Carries.eulerClass`: their Euler classes correspond.
* `GromovWitten.FixedMaps.TorusBundle.Carries.eulerClass_mul_inverse`: the quotients of the Euler
  classes of moving parts correspond.
-/

open Finset FurtherNotions StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.FixedMaps.TorusBundle

open StableNodalCurve (Moduli)

variable {V V' : Type} {g n : V → ℕ} {g' n' : V' → ℕ} {hg : ∀ v, 2 < 2 * g v + n v}
  {hg' : ∀ v, 2 < 2 * g' v + n' v}

/-- The pull back of classes from one factor of a product of moduli spaces. -/
abbrev fromFactor (g n : V → ℕ) (v : V) :
    evenRing (Moduli (g v) (n v)) →ₐ[ℂ] evenRing (∀ v, Moduli (g v) (n v)) :=
  evenPullback ⟨fun x => x v, continuous_apply v⟩

/-- A map `φ` of the classes **carries one torus bundle to another** if their summands correspond:
the torus has the same weights, and `φ` carries the Euler classes to each other. -/
def Carries (hg : ∀ v, 2 < 2 * g v + n v) (hg' : ∀ v, 2 < 2 * g' v + n' v)
    (φ : evenRing (∀ v, Moduli (g' v) (n' v)) →ₐ[ℂ] evenRing (∀ v, Moduli (g v) (n v)))
    (B : TorusBundle g n) (B' : TorusBundle g' n') : Prop :=
  ∃ e : B.index ≃ B'.index, ∀ i, B'.weight (e i) = B.weight i ∧ ∀ w,
    φ (fromFactor g' n' (B'.vertex (e i)) ((B'.bundle (e i)).eulerAt (hg' _) w)) =
      fromFactor g n (B.vertex i) ((B.bundle i).eulerAt (hg _) w)

namespace Carries

variable {φ : evenRing (∀ v, Moduli (g' v) (n' v)) →ₐ[ℂ] evenRing (∀ v, Moduli (g v) (n v))}
  {B B₁ : TorusBundle g n} {B' B₁' : TorusBundle g' n'}

/-- The Euler classes correspond. -/
theorem eulerClass (h : Carries hg hg' φ B B') : φ (B'.eulerClass hg') = B.eulerClass hg := by
  obtain ⟨e, he⟩ := h
  rw [TorusBundle.eulerClass, TorusBundle.eulerClass, map_prod]
  exact (Fintype.prod_equiv e _ _ fun i => by
    rw [(he i).1]
    exact ((he i).2 _).symm).symm

/-- The parts on which the torus has certain weights correspond. -/
theorem restrict (h : Carries hg hg' φ B B') (p : ℂ → Prop) :
    Carries hg hg' φ (B.restrict fun i => p (B.weight i))
      (B'.restrict fun i => p (B'.weight i)) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.subtypeEquiv fun i => by rw [(he i).1], fun i => he i.1⟩

theorem pi {κ κ' : Type} [Fintype κ] [Fintype κ'] {B : κ → TorusBundle g n}
    {B' : κ' → TorusBundle g' n'} (σ : κ ≃ κ') (h : ∀ k, Carries hg hg' φ (B k) (B' (σ k))) :
    Carries hg hg' φ (.pi B) (.pi B') := by
  choose e he using h
  exact ⟨(Equiv.sigmaCongrRight e).trans (σ.sigmaCongrLeft (β := fun k => (B' k).index)),
    fun i => he i.1 i.2⟩

theorem sum (h : Carries hg hg' φ B B') (h₁ : Carries hg hg' φ B₁ B₁') :
    Carries hg hg' φ (B.sum B₁) (B'.sum B₁') :=
  .pi (Equiv.refl Bool) fun b => by cases b <;> assumption

/-- A bundle at one vertex. -/
theorem single {v : V} {v' : V'} {ι ι' : Type} [Fintype ι] [Fintype ι']
    {E : CurveBundle (g v) (n v) fun _ : ι => 1} {E' : CurveBundle (g' v') (n' v') fun _ : ι' => 1}
    {w w' : ℂ} (hw : w' = w) (h : ∀ w, φ (fromFactor g' n' v' (E'.eulerAt (hg' v') w)) =
      fromFactor g n v (E.eulerAt (hg v) w)) :
    Carries hg hg' φ (.single v E w) (.single v' E' w') :=
  ⟨Equiv.refl _, fun _ => ⟨hw, h⟩⟩

/-- Trivial lines. -/
theorem line {v : V} {v' : V'} {w w' : ℂ} (hw : w' = w) :
    Carries hg hg' φ (.line v w) (.line v' w') :=
  .single hw fun z => by
    rw [CurveBundle.eulerAt_trivial, CurveBundle.eulerAt_trivial, AlgHom.commutes, AlgHom.commutes,
      AlgHom.commutes]

/-- **The quotients of the Euler classes of moving parts correspond.** -/
theorem eulerClass_mul_inverse (h : Carries hg hg' φ B B') (h₁ : Carries hg hg' φ B₁ B₁') :
    φ (B'.moving.eulerClass hg' * Ring.inverse (B₁'.moving.eulerClass hg')) =
      B.moving.eulerClass hg * Ring.inverse (B₁.moving.eulerClass hg) := by
  rw [map_mul, map_ringInverse _ (isUnit_eulerClass_moving _ _), (h.restrict (· ≠ 0)).eulerClass,
    (h₁.restrict (· ≠ 0)).eulerClass]

end Carries

end GromovWitten.FixedMaps.TorusBundle
