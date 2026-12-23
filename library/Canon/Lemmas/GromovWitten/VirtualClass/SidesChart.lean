/-
One chart for the vertices of a fixed map on both sides.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.BranchProduct
import Canon.Lemmas.GromovWitten.VirtualClass.GraphEulerUnique

/-!
# One chart for both sides

The stable maps near a fixed map are given by vectors of the charts at all its vertices.  On those
over `0` a scalar of the torus acts by itself, on those over `∞` by its inverse.  The equivariant
Euler class of the residues and the branch points, for this action on all vectors together, is the
product of the Euler classes of the two sides.

## Main definitions

* `GromovWitten.VertexChart.IsSidesEuler`: the Euler class for the action on all vectors together.

## Main results

* `GromovWitten.VertexChart.isSidesEuler_iff`: it is `GromovWitten.VertexChart.sidesEuler`.
* `GromovWitten.FixedMaps.isSidesEuler_graphEuler`: the Euler class of a numbered graph.
-/

open AlgebraicTopology Polynomial StableMappingClass StableMappingClass.Moduli
open StableMappingClass.Recon

noncomputable section

namespace GromovWitten

namespace VertexChart

open StableNodalCurve (Moduli)

variable {a b m : ℕ} {g n r : Fin a ⊕ Fin b → ℕ} (X : ∀ v, VertexChart (g v) (n v) m (r v))
  (hg : ∀ v, 2 < 2 * g v + n v) (hm : 0 < m)

/-- The small copies of the moduli spaces at the vertices over `0` and over `∞`. -/
def toSmallSides (g n : Fin a ⊕ Fin b → ℕ) : C(∀ v, Moduli (g v) (n v),
    (∀ i, SmallModuli (g (.inl i)) (n (.inl i))) × ∀ i, SmallModuli (g (.inr i)) (n (.inr i))) :=
  ((toSmallProduct (fun i => g (.inl i)) fun i => n (.inl i)).comp
      ⟨fun x i => x (.inl i), by fun_prop⟩).prodMk
    ((toSmallProduct (fun i => g (.inr i)) fun i => n (.inr i)).comp
      ⟨fun x i => x (.inr i), by fun_prop⟩)

/-- The polynomial `p` is the **Euler class** of the residues and the branch points, for the action
on the vectors at all vertices together: a scalar acts by itself over `0` and by its inverse over
`∞`.  It is carried from the small copies to the moduli spaces. -/
def IsSidesEuler (p : (evenRing (∀ v, Moduli (g v) (n v)))[X]) : Prop :=
  have : ∀ v, Nonempty (SmallModuli (g v) (n v)) := fun v => nonempty_smallModuli (hg v)
  ∃ c, Orbibundle.IsInverseBranchEuler hm
      (E₀ := .pi fun i => (X (.inl i)).bundle.small (X _).weight_pos (hg _))
      (F₀ := .pi fun i => ((hodgeBundle (g (.inl i)) (n (.inl i))).dual.power m).small _ (hg _))
      (E₁ := .pi fun i => (X (.inr i)).bundle.small (X _).weight_pos (hg _))
      (F₁ := .pi fun i => ((hodgeBundle (g (.inr i)) (n (.inr i))).dual.power m).small _ (hg _))
      ⟨fun x i => (X (.inl i)).smallResidue (hg _) hm (x i), by fun_prop⟩
      ⟨fun x i => (X (.inr i)).smallResidue (hg _) hm (x i), by fun_prop⟩
      (∑ i, r (.inl i)) (∑ i, r (.inr i)) (fun x => ∑ i, (X (.inl i)).smallBranch (hg _) (x i))
      (fun x => ∑ i, (X (.inr i)).smallBranch (hg _) (x i)) c ∧
    p.map (evenRing _).val.toRingHom =
      c.map (cohomologyRingTransport ℂ (toSmallSides g n)).toRingHom

/-- The Euler class of one side, carried from the small copies. -/
theorem map_evenPullback_eq {N : ℕ} {g' n' : Fin N → ℕ} {B : Type} [TopologicalSpace B]
    {Y : Type 1} [TopologicalSpace Y] {p : (evenRing (∀ i, Moduli (g' i) (n' i)))[X]}
    {a : (ComplexCohomology (∀ i, SmallModuli (g' i) (n' i)))[X]}
    (h : p.map (evenRing _).val.toRingHom =
      a.map (cohomologyRingTransport ℂ (toSmallProduct g' n')).toRingHom)
    (f : C(Y, ∀ i, Moduli (g' i) (n' i))) (j : C(B, ∀ i, SmallModuli (g' i) (n' i))) (k : C(Y, B))
    (e : j.comp k = (toSmallProduct g' n').comp f) :
    (p.map (evenPullback f).toRingHom).map (evenRing _).val.toRingHom =
      (a.map (ComplexCohomology.pullback j).toRingHom).map
        (cohomologyRingTransport ℂ k).toRingHom := by
  refine (Polynomial.map_map ..).trans (((Polynomial.map_map (evenRing _).val.toRingHom
    (ComplexCohomology.pullback f).toRingHom p).symm.trans (congrArg _ h)).trans ?_)
  refine (Polynomial.map_map ..).trans (Eq.trans ?_ (Polynomial.map_map ..).symm)
  exact congrArg (Polynomial.map · a) (RingHom.ext fun b =>
    (FixedMaps.transport_pullback k j (toSmallProduct g' n') f e b).symm)

/-- A change of the parameter, carried from the small copies. -/
theorem map_comp_eq_map_stretch {Y : Type 1} {Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (φ : ComplexCohomology Z →ₐ[ℂ] ComplexCohomology Y) {p : (evenRing Y)[X]}
    {a : (ComplexCohomology Z)[X]}
    (h : p.map (evenRing Y).val.toRingHom = a.map φ.toRingHom) (c : ℂ) :
    (p.comp (C (algebraMap ℂ _ c) * .X)).map (evenRing Y).val.toRingHom =
      (stretch Z c a).map φ.toRingHom := by
  refine Polynomial.ext fun j => ?_
  have h1 := congrArg (fun p => c ^ j • p.coeff j) h
  simp only [coeff_map] at h1
  rw [coeff_map, comp_C_mul_X_coeff, coeff_map, coeff_stretch, ← map_pow, mul_comm,
    ← Algebra.smul_def]
  exact (map_smul (evenRing Y).val _ _).trans (h1.trans (map_smul φ _ _).symm)

/-- **One chart for both sides**: the Euler class for the action on all vectors together is the
product of those of the two sides, with the parameter of the `m`-fold cover of the torus. -/
theorem isSidesEuler_iff {p : (evenRing (∀ v, Moduli (g v) (n v)))[X]} :
    IsSidesEuler X hg hm p ↔ p = (sidesEuler X hg hm).comp (C (algebraMap ℂ _ m) * .X) := by
  have : ∀ v, Nonempty (SmallModuli (g v) (n v)) := fun v => nonempty_smallModuli (hg v)
  obtain ⟨a₀, ha₀, hp₀⟩ :=
    (existsUnique_isFamilyEuler (fun i => X (.inl i)) (fun i => hg _) hm).choose_spec.1
  obtain ⟨a₁, ha₁, hp₁⟩ :=
    (existsUnique_isFamilyEuler (fun i => X (.inr i)) (fun i => hg _) hm).choose_spec.1
  have key (c) := Orbibundle.isInverseBranchEuler_iff hm
    (.pi fun i => (X (.inl i)).isBranchDivisor (hg _) hm)
    (.pi fun i => (X (.inr i)).isBranchDivisor (hg _) hm) ha₀ ha₁ (c := c)
  have h₀ := map_evenPullback_eq hp₀ (Y := ∀ v, Moduli (g v) (n v))
    ⟨fun x i => x (.inl i), by fun_prop⟩ .fst (toSmallSides g n) rfl
  have h₁ := map_evenPullback_eq hp₁ (Y := ∀ v, Moduli (g v) (n v))
    ⟨fun x i => x (.inr i), by fun_prop⟩ .snd (toSmallSides g n) rfl
  have hc : ((sidesEuler X hg hm).comp (C (algebraMap ℂ _ m) * .X)).map
      (evenRing _).val.toRingHom = (a₀.map (ComplexCohomology.pullback .fst).toRingHom *
        (stretch _ (-1) a₁).map (ComplexCohomology.pullback .snd).toRingHom).map
          (cohomologyRingTransport ℂ (toSmallSides g n)).toRingHom := by
    rw [sidesEuler, mul_comp, comp_assoc, comp_assoc]
    simp only [mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hm.ne' : (m : ℂ) ≠ 0)]
    rw [map_one, C_1, one_mul, comp_X, Polynomial.map_mul, Polynomial.map_mul]
    exact congrArg₂ (· * ·) h₀ ((map_comp_eq_map_stretch ((cohomologyRingTransport ℂ
      (toSmallSides g n)).comp (ComplexCohomology.pullback .snd)) (h₁.trans (Polynomial.map_map ..))
        (-1)).trans (Polynomial.map_map ..).symm)
  constructor
  · rintro ⟨c, hc', hp⟩
    refine map_injective _ Subtype.val_injective (hp.trans ?_)
    rw [(key c).1 hc', ← hc]
  · rintro rfl
    exact ⟨_, (key _).2 rfl, hc⟩

end VertexChart

namespace FixedMaps

open GromovWitten.TorusKnotBrane StableNodalCurve

variable {g d a b e m : ℕ} {Γ : FixedGraph g d 0 a b e} (hd : 0 < d) (hm : 0 < m)
  (hΓ : ∀ k, (Γ.degree k : ℕ) ∣ m)

/-- **The Euler class of a numbered graph** is that of one chart: the vectors at all vertices
together, on which a scalar acts by itself over `0` and by its inverse over `∞`. -/
theorem isSidesEuler_graphEuler {z : ∀ v, ∀ C : StableNodalCurve (Γ.genus v) (numPoints Γ ![] v),
    Fin _ → C.carrier → ℂ} (hz : ∀ v, IsMarkCoordinates (m + 1) (z v)) :
    VertexChart.IsSidesEuler (fun v => vertexChart hd hm hΓ (hz v)) (two_lt_numPoints Γ ![]) hm
      ((graphEuler hd Γ).comp (C (algebraMap ℂ _ m) * X)) := by
  rw [graphEuler_eq hd hm hΓ hz]
  exact (VertexChart.isSidesEuler_iff ..).2 rfl

end FixedMaps

end GromovWitten
