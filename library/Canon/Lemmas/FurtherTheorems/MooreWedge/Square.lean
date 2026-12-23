/-
The Steenrod squares of a wedge of suspensions.
-/
import Canon.Lemmas.BoxMap.WedgeWellPointed
import Canon.Lemmas.Topology.MooreWedge

/-!
# Steenrod squares of wedges of suspensions

If a Steenrod square vanishes on a well-pointed space, it vanishes on its iterated reduced
suspensions, because the squares are stable; and if it vanishes on every summand of a wedge of
well-pointed spaces, it vanishes on the wedge, because the classes of a wedge are detected by the
summands.  In particular `Sq²` vanishes on every wedge of iterated suspensions of Moore spaces.

## Main results

* `FurtherTheorems.MooreWedge.VanishingSquare.of_stablyEquivalent`: the vanishing of `Sqᵏ` is a
  property of the stable homotopy type.
* `FurtherTheorems.MooreWedge.VanishingSquare.iteratedSuspension`: suspensions.
* `FurtherTheorems.MooreWedge.VanishingSquare.of_isColimit`: wedges.
* `FurtherTheorems.MooreWedge.vanishingSquare_two_of_isMooreSpace`: Moore spaces.
* `FurtherTheorems.MooreWedge.sq_two_eq_zero_of_stablyEquivalent`: `Sq²` is zero on every spectrum that
  is stably homotopy equivalent to a wedge of Moore spectra.
-/

open CategoryTheory Limits AlgebraicTopology Topology FormalSuspension

namespace FurtherTheorems.MooreWedge

/-- The pointed space `X` is well-pointed and its Steenrod square `Sqᵏ`, relative to the base point,
is zero on every class. -/
def VanishingSquare (k : ℕ) (X : PointedTopCat.{0}) : Prop :=
  X.IsWellPointed ∧ ∀ ⦃l m : ℕ⦄ (hlm : l + k = m)
    (c : relativeCohomology (ZMod 2) X.right (ZMod 2) {X.pt} l), steenrodSq k {X.pt} hlm c = 0

namespace VanishingSquare

variable {k : ℕ} {X Y : PointedTopCat.{0}}

/-- The squares `Sqᵏ` of the formal suspensions of a space with vanishing `Sqᵏ` are zero. -/
theorem sq_eq_zero (h : VanishingSquare k X) (d i : ℤ) :
    sq k (⟨X, d⟩ : FormalSuspension.{0}) i = 0 :=
  sq_eq_zero_of_forall_steenrodSq k (E := ⟨X, d⟩) (fun hlm c => h.2 hlm c) i

/-- A well-pointed space that has a formal suspension stably homotopy equivalent to one of a space
with vanishing `Sqᵏ` has vanishing `Sqᵏ` itself. -/
theorem of_stablyEquivalent (h : VanishingSquare k X) (hY : Y.IsWellPointed) {d e : ℤ}
    (hYX : StablyEquivalent (⟨Y, e⟩ : FormalSuspension.{0}) (⟨X, d⟩ : FormalSuspension.{0})) :
    VanishingSquare k Y := by
  refine ⟨hY, fun l m hlm c => ?_⟩
  obtain ⟨f, hf⟩ := StablyEquivalent.exists_linearEquiv_sq (E := ⟨Y, e⟩) (F := ⟨X, d⟩) hY h.1 hYX
  have h0 : sq k (⟨Y, e⟩ : FormalSuspension.{0}) (l + e) = 0 := by
    refine LinearMap.ext fun x => (f (l + e + k)).injective ?_
    rw [hf, h.sq_eq_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  have hl : (l : ℤ) + e = l + e := rfl
  have h1 := sq_apply_of_eq k (⟨Y, e⟩ : FormalSuspension.{0}) (l + e)
    ((reducedCohomologyEquiv (ZMod 2) (ZMod 2) (⟨Y, e⟩ : FormalSuspension.{0}) hl).symm c)
    ⟨m, by push_cast [← hlm]; ring⟩ hlm
  have h2 : ((reducedCohomologyEquiv (ZMod 2) (ZMod 2) (⟨Y, e⟩ : FormalSuspension.{0}) hl).symm c)
      ⟨l, hl⟩ = c :=
    (reducedCohomologyEquiv (ZMod 2) (ZMod 2) (⟨Y, e⟩ : FormalSuspension.{0}) hl).apply_symm_apply c
  rw [h0, h2] at h1
  exact h1.symm

/-- The iterated reduced suspensions of a space with vanishing `Sqᵏ` have vanishing `Sqᵏ`. -/
theorem iteratedSuspension (h : VanishingSquare k X) (n : ℕ) :
    VanishingSquare k ((PointedTopCat.iteratedSuspension n).obj X) :=
  h.of_stablyEquivalent (h.1.iteratedSuspension n) (stablyEquivalent_iteratedSuspension X n 0)

/-- A wedge of spaces with vanishing `Sqᵏ` has vanishing `Sqᵏ`. -/
theorem of_isColimit {J : Type} {X : J → PointedTopCat.{0}} (h : ∀ j, VanishingSquare k (X j))
    {c : Cofan X} (hc : IsColimit c) : VanishingSquare k c.pt := by
  have hw : VanishingSquare k (PointedTopCat.iWedge X) := by
    refine ⟨PointedTopCat.IsWellPointed.iWedge fun j => (h j).1, fun l m hlm a => ?_⟩
    refine PointedTopCat.eq_zero_of_forall_pointedMap_ι_eq_zero (ZMod 2) (ZMod 2)
      (fun j => (h j).1) fun j => ?_
    rw [relativeCohomology.pointedMap, map_steenrodSq, (h j).2]
  let φ := hc.coconePointUniqueUpToIso (PointedTopCat.iWedgeIsColimit X)
  let e : c.pt.right ≃ₜ (PointedTopCat.iWedge X).right :=
    TopCat.homeoOfIso ((Under.forget _).mapIso φ)
  have he : e c.pt.pt = (PointedTopCat.iWedge X).pt :=
    ConcreteCategory.congr_hom (Under.w φ.hom) PUnit.unit
  have he' : e.symm (PointedTopCat.iWedge X).pt = c.pt.pt := by rw [← he, e.symm_apply_apply]
  have hcont : ∀ {Z : PointedTopCat.{0}} (g : C(Z.right, Z.right)), (∀ z, g z = z) →
      ContinuousMap.BasedHomotopic g (ContinuousMap.id _) Z.pt Z.pt := fun g hg =>
    ContinuousMap.homotopicOfPairs_of_map ⟨fun p => p.2, continuous_snd⟩
      (fun x => (hg x).symm) (fun _ => rfl) fun _ _ hx => hx
  exact hw.of_stablyEquivalent (d := 0) (e := 0) (hw.1.of_homeomorph e.symm he')
    (stablyEquivalent_of_basedHomotopyEquiv (E := ⟨c.pt, 0⟩) (F := ⟨PointedTopCat.iWedge X, 0⟩) rfl
      ⟨⟨⟨⟨e, e.continuous⟩, he⟩, ⟨⟨e.symm, e.symm.continuous⟩, he'⟩,
        hcont _ e.symm_apply_apply, hcont _ e.apply_symm_apply⟩⟩)

end VanishingSquare

/-- The square `Sq²` of a Moore space vanishes, whatever its base point. -/
theorem vanishingSquare_two_of_isMooreSpace {G : Type*} [AddCommGroup G] {n : ℕ}
    {X : PointedTopCat.{0}} (h : IsMooreSpace G n X.right) : VanishingSquare 2 X :=
  ⟨h.isWellPointed, fun _ _ hlm c => by
    rw [h.steenrodSq_two_eq_zero X.pt hlm, LinearMap.zero_apply]⟩

variable {J : Type} {M : J → PointedTopCat.{0}} {n : J → ℕ}
  {c : Cofan fun j => (PointedTopCat.iteratedSuspension (n j)).obj (M j)}

/-- The square `Sq²` of a wedge of iterated suspensions of Moore spaces vanishes. -/
theorem vanishingSquare_two_of_isColimit
    (hM : ∀ j, ∃ (G : Type) (_ : AddCommGroup G) (m : ℕ), IsMooreSpace G m (M j).right)
    (hc : IsColimit c) : VanishingSquare 2 c.pt := by
  refine VanishingSquare.of_isColimit (fun j => ?_) hc
  obtain ⟨G, _, m, hm⟩ := hM j
  exact (vanishingSquare_two_of_isMooreSpace hm).iteratedSuspension (n j)

/-- **`Sq²` is zero on wedges of Moore spectra.**  A formal suspension `E` of a well-pointed space
that is stably homotopy equivalent to a formal suspension of a wedge of iterated suspensions of
Moore spaces has `Sq² = 0` in every degree. -/
theorem sq_two_eq_zero_of_stablyEquivalent {E : FormalSuspension.{0}} (hE : E.space.IsWellPointed)
    (hM : ∀ j, ∃ (G : Type) (_ : AddCommGroup G) (m : ℕ), IsMooreSpace G m (M j).right)
    (hc : IsColimit c) {d : ℤ} (h : E.StablyEquivalent ⟨c.pt, d⟩) (i : ℤ) : sq 2 E i = 0 :=
  ((vanishingSquare_two_of_isColimit hM hc).of_stablyEquivalent hE h).sq_eq_zero E.degree i

end FurtherTheorems.MooreWedge
