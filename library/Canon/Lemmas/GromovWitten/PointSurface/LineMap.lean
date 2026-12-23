import Canon.Lemmas.GromovWitten.PointSurface.Homeomorph
import Canon.Lemmas.GromovWitten.PointSurface.Morphisms
import Canon.Lemmas.GromovWitten.PointSurface.SphereMap
import Canon.Lemmas.GromovWitten.VirtualClass.GluedMap
import Canon.Lemmas.GromovWitten.VirtualClass.SmallSpace
import Canon.Lemmas.StatementNotions.GromovWitten.SimplePole

/-!
# Holomorphic maps to the sphere as morphisms to the projective line

A holomorphic map from the surface of the complex points of a proper curve with at most nodes to the
Riemann sphere, with the same value on the two branches of each node, comes from a morphism of the
curve to the projective line.  The coordinate of the map and its inverse are functions on two open
parts of the curve.

## Main results

* `GromovWitten.IsPointSurface.exists_lineMap`: the morphism of a map.
-/

open CategoryTheory AlgebraicGeometry Function Set OnePoint StableMappingClass.Moduli
open StatementNotions StatementNotions.SchemePoints FurtherNotions.StableMap
open FurtherNotions (le_of_pointsIn_subset)
open FurtherNotions.ComplexVariety (eq_of_evalHom_eq)
open AlgebraicGeometry.Scheme.ValuedPoints (evalOrZero)
open FurtherTheory.AnalyticPoints (map map_mem_pointsIn)
open GromovWitten.FixedMaps (coordinate)
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {n : ℕ} {N : NodalCurve n} {X : Over (Spec (CommRingCat.of ℂ))}
  {q : N.carrier → analyticPoints X}

/-- The points of a basic open set are those where the function, continued by zero, does not
vanish. -/
theorem mem_pointsIn_basicOpen_iff_evalOrZero {U : X.left.Opens} (s : Γ(X.left, U))
    {p : analyticPoints X} : p ∈ pointsIn (X.left.basicOpen s) ↔ evalOrZero s p ≠ 0 := by
  by_cases hp : p ∈ pointsIn U
  · rw [mem_pointsIn_basicOpen_iff s hp, evalOrZero_of_mem s hp]
  · exact iff_of_false (fun h => hp (pointsIn_mono (X.left.basicOpen_le s) h))
      (not_not.2 (dif_neg hp))

/-- The coordinate of a point of the sphere vanishes at `0` and is set to zero at `∞`. -/
theorem coordinate_ne_zero_iff (a : OnePoint ℂ) :
    coordinate a ≠ 0 ↔ a ≠ ∞ ∧ sphereInv a ≠ ∞ := by
  induction a using OnePoint.rec with
  | infty => simp
  | coe z => by_cases hz : z = 0 <;> simp [sphereInv_coe, hz]

/-- The coordinates of a point of the sphere and of the inverse point are inverse to each other. -/
theorem coordinate_mul_sphereInv {a : OnePoint ℂ} (ha : coordinate a ≠ 0) :
    coordinate a * coordinate (sphereInv a) = 1 := by
  induction a using OnePoint.rec with
  | infty => exact (ha rfl).elim
  | coe z =>
    have hz : z ≠ 0 := ha
    rw [sphereInv_coe_of_ne hz]
    exact mul_inv_cancel₀ hz

namespace IsPointSurface

/-- The coordinate of a map from the surface to the sphere is a function on an open set of the
curve, the set where the map is not `∞`. -/
theorem exists_coordinate [LocallyOfFiniteType X.hom] (h : IsPointSurface N q)
    {f : N.carrier → OnePoint ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hn : ∀ k, f (N.node k).1 = f (N.node k).2) : ∃ (U : X.left.Opens) (s : Γ(X.left, U)),
      ∀ x, (q x ∈ pointsIn U ↔ f x ≠ ∞) ∧ evalOrZero s (q x) = coordinate (f x) := by
  have hq (x y) (hxy : q x = q y) : f x = f y := by
    rcases h.apply_eq_iff.1 hxy with rfl | ⟨k, hk⟩
    · rfl
    · rcases Sym2.eq_iff.1 hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hn k, (hn k).symm]
  have hfin (x) (hx : f x ≠ ∞) : {y ∈ connectedComponent x | ¬ f y ≠ ∞}.Finite := by
    refine (FixedMaps.finite_preimage_not_const (mdifferentiable_sphereInv.comp hf) 0).subset ?_
    rintro y ⟨hyx, hy⟩
    rw [not_not] at hy
    refine ⟨fun hc => hx (hy ▸ sphereInvHomeomorph.injective (hc x ?_)), by simp [hy]⟩
    exact connectedComponent_eq hyx ▸ mem_connectedComponent
  choose U hU hUf using fun x : {x // f x ≠ ∞} =>
    h.exists_mem_pointsIn_subset (S := {x | f x ≠ ∞}) hfin
      (fun x y hxy (hx : f x ≠ ∞) => (hq x y hxy).symm.trans_ne hx) x.2
  have hU' (x) : q x ∈ pointsIn (⨆ x, U x) ↔ f x ≠ ∞ := by
    rw [pointsIn_iSup, mem_iUnion]
    exact ⟨fun ⟨y, hy⟩ => hUf y hy, fun hx => ⟨⟨x, hx⟩, hU ⟨x, hx⟩⟩⟩
  obtain ⟨s, hs⟩ := h.exists_section (F := fun x => coordinate (f x))
    (fun x _ => (FixedMaps.order_coordinate hf x).1)
    (fun x hx => FixedMaps.mdifferentiableAt_coordinate (hf x) ((hU' x).1 hx))
    fun x y _ hxy => congrArg coordinate (hq x y hxy)
  refine ⟨_, s, fun x => ⟨hU' x, ?_⟩⟩
  by_cases hx : f x = ∞
  · rw [hx]
    exact dif_neg fun h => (hU' x).1 h hx
  · exact (hs x ((hU' x).2 hx)).symm

/-- **Holomorphic maps to the sphere are morphisms to the projective line** if they have the same
value on the two branches of each node. -/
theorem exists_lineMap [IsProper X.hom] (hX : ∀ x, HasAxesChart X.hom x)
    (h : IsPointSurface N q) {f : N.carrier → OnePoint ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hn : ∀ k, f (N.node k).1 = f (N.node k).2) :
    ∃ φ : X ⟶ projectiveLine ℂ, ∀ x, toHom (lineSphere (f x)) = toHom (q x) ≫ φ.left := by
  have := isReduced_of_hasAxesChart hX
  obtain ⟨U, s, hs⟩ := h.exists_coordinate hf hn
  obtain ⟨V, t, ht⟩ := h.exists_coordinate (mdifferentiable_sphereInv.comp hf)
    fun k => congrArg sphereInv (hn k)
  have hinf {x} (hx : f x = ∞) : q x ∈ pointsIn V := (ht x).1.2 (by simp [hx])
  have hst (x) : q x ∈ pointsIn (U ⊓ V) ↔ f x ≠ ∞ ∧ sphereInv (f x) ≠ ∞ := by
    rw [pointsIn_inf, mem_inter_iff, (hs x).1, (ht x).1, comp_apply]
  have heq {W W' : X.left.Opens} (hW : ∀ x, q x ∈ pointsIn W ↔ q x ∈ pointsIn W') : W = W' := by
    refine le_antisymm ?_ ?_ <;> refine le_of_pointsIn_subset fun p hp => ?_ <;>
      obtain ⟨x, rfl⟩ := h.surjective p
    exacts [(hW x).1 hp, (hW x).2 hp]
  have hUV : U ⊔ V = ⊤ := heq fun x => by
    rw [pointsIn_top, iff_true_right (mem_univ _)]
    by_cases hx : f x = ∞
    exacts [pointsIn_mono le_sup_right (hinf hx), pointsIn_mono le_sup_left ((hs x).1.2 hx)]
  have hU : X.left.basicOpen s = U ⊓ V := heq fun x => by
    rw [mem_pointsIn_basicOpen_iff_evalOrZero, (hs x).2, coordinate_ne_zero_iff, hst]
  have hV : X.left.basicOpen t = U ⊓ V := heq fun x => by
    rw [mem_pointsIn_basicOpen_iff_evalOrZero, (ht x).2, coordinate_ne_zero_iff, hst, comp_apply,
      sphereInv_sphereInv, and_comm]
  obtain ⟨ζ, h₀, h₁, hζ, hζs, hζt⟩ :=
    StatementNotions.GromovWitten.exists_hom_of_mul_eq_one X.hom hUV s t hU hV <|
      eq_of_evalHom_eq fun p hp => by
        obtain ⟨x, rfl⟩ := h.surjective p
        rw [map_mul, map_one, ← coordinate_mul_sphereInv
          ((coordinate_ne_zero_iff _).2 ((hst x).1 hp)), ← (hs x).2]
        exact congrArg₂ _ ((evalHom_res _ _ _ _).trans (evalOrZero_of_mem _ _).symm)
          (((evalHom_res _ _ _ _).trans (evalOrZero_of_mem _ _).symm).trans (ht x).2)
  let φ : X ⟶ projectiveLine ℂ := Over.homMk ζ hζ
  have key {i : Fin 2} {W : X.left.Opens} (hW : ζ ⁻¹ᵁ lineChart i = W) {w : Γ(X.left, W)}
      (hw : ζ.appLE (lineChart i) W hW.ge (lineRatio i) = w) {x : N.carrier}
      (hx : q x ∈ pointsIn W) :
      ((lineHomeomorph i).symm (evalOrZero w (q x))).1 = map φ (q x) := by
    subst hW hw
    rw [Scheme.Hom.appLE_eq_app]
    exact (congrArg (fun c => ((lineHomeomorph i).symm c).1) (lineCoord_map φ hx).symm).trans
      ((linePointsChart i).left_inv (map_mem_pointsIn.2 hx))
  refine ⟨φ, fun x => congrArg toHom (?_ : _ = map φ (q x))⟩
  by_cases hx : f x = ∞
  · rw [← key h₁ ((congrArg _ (coordinateRatio_eq ℂ 1 0).symm).trans hζt) (hinf hx), (ht x).2,
      ← lineSphere_sphereInv, comp_apply, hx, sphereInv_infty, FixedMaps.coordinate_coe,
      sphereInv_zero]
  · rw [← key h₀ ((congrArg _ (coordinateRatio_eq ℂ 0 1).symm).trans hζs) ((hs x).1.2 hx),
      (hs x).2, ← lineSphere_coe, FixedMaps.coe_coordinate hx]

end IsPointSurface

end GromovWitten
