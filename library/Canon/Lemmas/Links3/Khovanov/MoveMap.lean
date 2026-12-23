/-
The chain maps of Reidemeister moves induce isomorphisms of Khovanov homology.
-/
import Canon.Lemmas.Links3.Khovanov.BigonRetract
import Canon.Lemmas.Links3.Khovanov.CurlHomology
import Canon.Lemmas.Links3.Khovanov.IsotopyMap
import Canon.Lemmas.Links3.Khovanov.TriangleRetract
import Canon.Published3.Khovanov.MoveMap

/-!
# The chain maps of Reidemeister moves induce isomorphisms of homology

In each of Khovanov's isomorphisms of complexes for the moves in standard position, a deformation
retract of the one complex corresponds to a deformation retract of the other.

## Main results

* `Published3.Khovanov.IsStandardMove.exists_isRetract`: the common deformation retract of a move in
  standard position.
* `Published3.Khovanov.IsMove.relatesHomology`: the relation between the chains of two diagrams that
  records the isomorphism of a Reidemeister move relates their homology.
* `Published3.Khovanov.IsMoveMap.bijective`, `Published3.Khovanov.IsInverseMoveMap.bijective`: the
  chain maps of Reidemeister moves and of their inverses are bijective in homology.
-/

namespace Published3.Khovanov

open Diagram KhovanovB

universe u

variable {R : Type u} [CommRing R]

/-- The Khovanov complexes of the two diagrams of a Reidemeister move in standard position have a
common deformation retract, and the isomorphism of the move relates the chains that come from the
same chain of the retract. -/
theorem IsStandardMove.exists_isRetract {X Y : Σ D : PD, D.Orientation}
    {ρ : (EnhancedState X.1 → R) → (EnhancedState Y.1 → R) → Prop} (h : IsStandardMove R X Y ρ) :
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : Module R A) (δ : Module.End R A)
      (ι : A →ₗ[R] EnhancedState X.1 → R) (ι' : A →ₗ[R] EnhancedState Y.1 → R),
      IsRetract δ (differential R X.1) ι ∧ IsRetract δ (differential R Y.1) ι' ∧
        ∀ z w, ρ z w ↔ ∃ a, z = ι a ∧ w = ι' a := by
  cases h with
  | curl hd hu =>
    exact ⟨_, _, _, _, _, _, .id _, isRetract_curlMap R hd hu, fun z w =>
      ⟨fun h => ⟨z, rfl, h⟩, by rintro ⟨_, rfl, h⟩; exact h⟩⟩
  | bigon h o =>
    exact ⟨_, _, _, _, _, _, .id _, isRetract_bigonMap h o, fun z w =>
      ⟨fun h => ⟨z, rfl, h⟩, by rintro ⟨_, rfl, h⟩; exact h⟩⟩
  | triangle h =>
    obtain ⟨δ, h₁, h₂⟩ := exists_isRetract_triangleMap (R := R) h
    exact ⟨_, _, _, δ, _, _, h₁, h₂, fun z w =>
      ⟨fun ⟨hz, h⟩ => ⟨⟨z, hz⟩, rfl, h⟩, by rintro ⟨a, rfl, h⟩; exact ⟨a.2, h⟩⟩⟩

/-- The differential of a mirror image is the transpose of that of the diagram. -/
theorem differential_mirrorDual {D : PD} (φ : Module.Dual R (EnhancedState D → R)) :
    differential R D.mirror (mirrorDual R D φ) =
      mirrorDual R D ((differential R D).dualMap φ) := by
  have hval : ∀ (ψ : Module.Dual R (EnhancedState D → R)) (x : EnhancedState D),
      mirrorDual R D ψ (mirrorStateEquiv D x) = (mirrorSign x.state : R) * ψ (Pi.single x 1) :=
    fun ψ x => by simp [mirrorDual]
  funext y
  obtain ⟨z, rfl⟩ := (mirrorStateEquiv D).surjective y
  have hz : differential R D (Pi.single z 1) =
      ∑ x, (incidence D z x : R) • (Pi.single x 1 : EnhancedState D → R) := by
    rw [← Finset.univ_sum_single (differential R D (Pi.single z 1))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [differential_single, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [differential_apply, ← (mirrorStateEquiv D).sum_comp, hval, LinearMap.dualMap_apply, hz,
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : (mirrorSign x.state : R) * mirrorSign x.state = 1 := by
    rw [← Int.cast_mul, mirrorSign_mul_self, Int.cast_one]
  rw [hval, map_smul, smul_eq_mul, mirrorStateEquiv_apply, mirrorStateEquiv_apply,
    incidence_mirrorState (isMergeSplit_of_isPlanar D.isPlanar), Int.cast_mul, Int.cast_mul]
  linear_combination (mirrorSign z.state : R) * incidence D z x * φ (Pi.single x 1) * h

/-- **The isomorphism of a Reidemeister move** relates the homology of the two diagrams. -/
theorem IsMove.relatesHomology {X Y : Σ D : PD, D.Orientation}
    {ρ : (EnhancedState X.1 → R) → (EnhancedState Y.1 → R) → Prop} (h : IsMove R X Y ρ) :
    RelatesHomology (differential R X.1) (differential R Y.1) ρ := by
  induction h with
  | standard h =>
    obtain ⟨A, _, _, δ, ι, ι', h₁, h₂, hρ⟩ := h.exists_isRetract
    exact (h₁.relatesHomology h₂).congr hρ
  | @mirror X Y ρ h hn =>
    obtain ⟨A, _, _, δ, ι, ι', h₁, h₂, hρ⟩ := h.exists_isRetract
    refine ((h₁.relatesHomology_dual h₂).map (mirrorDual R X.1).bijective
      (mirrorDual R Y.1).bijective differential_mirrorDual differential_mirrorDual).congr
        fun u v => ⟨fun huv => ⟨(mirrorDual R X.1).symm u, (mirrorDual R Y.1).symm v,
          fun a => huv _ _ ((hρ _ _).2 ⟨a, rfl, rfl⟩), (mirrorDual R X.1).apply_symm_apply u,
          (mirrorDual R Y.1).apply_symm_apply v⟩, ?_⟩
    rintro ⟨φ, ψ, hφψ, rfl, rfl⟩ z w hzw
    obtain ⟨a, rfl, rfl⟩ := (hρ z w).1 hzw
    exact (congrArg (· (ι a)) ((mirrorDual R X.1).symm_apply_apply φ)).trans
      ((hφψ a).trans (congrArg (· (ι' a)) ((mirrorDual R Y.1).symm_apply_apply ψ)).symm)
  | isotopy φ ψ hφ hψ h ih =>
    exact ih.map (bijective_isotopyMap φ) (bijective_isotopyMap ψ) (differential_isotopyMap φ)
      (differential_isotopyMap ψ)

/-- **A chain map of a Reidemeister move is bijective in homology**: a cycle is a boundary if its
image is one, and every cycle is the sum of the image of a cycle and a boundary. -/
theorem IsMoveMap.bijective {X Y : Σ D : PD, D.Orientation}
    {f : (EnhancedState X.1 → R) →ₗ[R] (EnhancedState Y.1 → R)} (h : IsMoveMap R X Y f) :
    (∀ z, differential R X.1 z = 0 → (∃ y, f z = differential R Y.1 y) →
        ∃ x, z = differential R X.1 x) ∧
      ∀ w, differential R Y.1 w = 0 →
        ∃ z y, differential R X.1 z = 0 ∧ w = f z + differential R Y.1 y := by
  obtain ⟨hf, ρ, hρ, hfρ⟩ := h
  exact hρ.relatesHomology.bijective differential_differential differential_differential
    (LinearMap.congr_fun hf.1) hfρ

/-- **A chain map of the inverse of a Reidemeister move is bijective in homology**: a cycle is a
boundary if its image is one, and every cycle is the sum of the image of a cycle and a boundary. -/
theorem IsInverseMoveMap.bijective {X Y : Σ D : PD, D.Orientation}
    {g : (EnhancedState Y.1 → R) →ₗ[R] (EnhancedState X.1 → R)} (h : IsInverseMoveMap R X Y g) :
    (∀ w, differential R Y.1 w = 0 → (∃ x, g w = differential R X.1 x) →
        ∃ y, w = differential R Y.1 y) ∧
      ∀ z, differential R X.1 z = 0 →
        ∃ w x, differential R Y.1 w = 0 ∧ z = g w + differential R X.1 x := by
  obtain ⟨hg, ρ, hρ, hgρ⟩ := h
  exact hρ.relatesHomology.symm.bijective differential_differential differential_differential
    (LinearMap.congr_fun hg.1) fun w z h hw hz => hgρ z w h hz hw

end Published3.Khovanov
