/-
Isomorphic lattices have finitely many isomorphisms up to conjugation.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.ModelRigidity

/-!
# Finitely many isomorphisms of lattices up to conjugation

By rigidity an isomorphism of two torsion-free lattices is induced by an isometry.  It carries a
point that all elements move by some amount to such a point again, and these lie at bounded
distance from an orbit.  So after an inner automorphism the images of finitely many generators
move one fixed point by a bounded amount, and there are finitely many such elements.

## Main results

* `UniversalPairing.exists_finite_mulEquiv`
-/

noncomputable section

open Hyperbolic HalfSpaceModel

namespace UniversalPairing

variable {n : ℕ}

/-- Some positive amount is a lower bound for the distances by which the elements of a lattice
other than the identity move a given point. -/
theorem exists_le_dist_of_lattice {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
    (hΓ : IsTorsionFreeLattice Γ) (x : HalfSpaceModel n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g ∈ Γ, g ≠ 1 → δ ≤ dist (g x) x := by
  have hfin : {g | (g ∈ Γ ∧ dist (g x) x ≤ 1) ∧ g ≠ 1}.Finite :=
    (hΓ.finite_le x 1).subset fun g hg => hg.1
  obtain h | h := {g | (g ∈ Γ ∧ dist (g x) x ≤ 1) ∧ g ≠ 1}.eq_empty_or_nonempty
  · refine ⟨1, one_pos, fun g hg h1 => le_of_not_ge fun hle => ?_⟩
    exact Set.eq_empty_iff_forall_notMem.1 h g ⟨⟨hg, hle⟩, h1⟩
  · obtain ⟨g₀, hg₀, hmin⟩ := hfin.exists_minimalFor (fun g => dist (g x) x) _ h
    refine ⟨dist (g₀ x) x, dist_pos.2 fun h0 => hg₀.2 (hΓ.free g₀ hg₀.1.1 x h0),
      fun g hg h1 => ?_⟩
    by_cases hle : dist (g x) x ≤ 1
    · exact le_of_not_gt fun hlt => hlt.not_ge (hmin ⟨⟨hg, hle⟩, h1⟩ hlt.le)
    · exact hg₀.1.2.trans (le_of_not_ge hle)

/-- The isomorphisms between two groups that act as torsion-free lattices in dimension at least
three are finitely many up to inner automorphisms. -/
theorem exists_finite_mulEquiv (hn : 2 ≤ n) {G H : Type*} [Group G] [Group H] [Group.FG G]
    (r : G →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) (hr : Function.Injective r)
    (s : H →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) (hs : Function.Injective s)
    (hΓ : IsTorsionFreeLattice r.range) (hΔ : IsTorsionFreeLattice s.range) :
    ∃ F : Set (G ≃* H), F.Finite ∧ ∀ φ : G ≃* H, ∃ ψ ∈ F, ∃ h : H, ∀ g, ψ g = h * φ g * h⁻¹ := by
  obtain ⟨S, hS⟩ := Group.FG.out (G := G)
  set p : HalfSpaceModel n := mk' 0 1 one_pos
  obtain ⟨δ, hδ, hmove⟩ := exists_le_dist_of_lattice hΓ p
  obtain ⟨R, -, hR⟩ := hΔ.exists_radius p hδ
  refine ⟨{ψ | ∀ g ∈ S, dist (s (ψ g) p) p ≤ dist (r g p) p + 2 * R}, ?_, fun φ => ?_⟩
  · have hfin : (Set.univ.pi fun g : S =>
        {h : H | dist (s h p) p ≤ dist (r g p) p + 2 * R}).Finite :=
      Set.Finite.pi fun g => Set.Finite.of_finite_image
        ((hΔ.finite_le p (dist (r g p) p + 2 * R)).subset (by
          rintro _ ⟨h, hh, rfl⟩
          exact ⟨⟨h, rfl⟩, hh⟩)) hs.injOn
    refine Set.Finite.of_finite_image (f := fun ψ (g : S) => ψ g) (hfin.subset ?_) ?_
    · rintro _ ⟨ψ, hψ, rfl⟩ g -
      exact hψ g g.2
    · intro ψ _ χ _ h
      refine MulEquiv.toMonoidHom_injective (MonoidHom.eq_of_eqOn_dense hS fun g hg => ?_)
      exact congrFun h ⟨g, hg⟩
  · have hrange : (s.comp φ.toMonoidHom).range = s.range := by
      rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 φ.surjective, ← MonoidHom.range_eq_map]
    obtain ⟨Φ, hΦ⟩ := exists_conj_isometry_of_lattice hn r (s.comp φ.toMonoidHom) hr
      (hs.comp φ.injective) hΓ (hrange ▸ hΔ)
    have hΦ' : ∀ g x, s (φ g) (Φ x) = Φ (r g x) := fun g x => (hΦ g x).symm
    obtain ⟨_, ⟨h, rfl⟩, hh⟩ := hR (Φ p) (by
      rintro _ ⟨h, rfl⟩ h1
      obtain ⟨g, rfl⟩ := φ.surjective h
      rw [hΦ', Φ.dist_eq]
      refine hmove _ ⟨g, rfl⟩ fun hg => h1 ?_
      rw [(injective_iff_map_eq_one r).1 hr g hg, map_one, map_one])
    refine ⟨φ.trans (MulAut.conj h⁻¹), fun g _ => ?_, h⁻¹, fun g => by simp⟩
    have hd : dist p ((s h)⁻¹ (Φ p)) ≤ R := by
      rw [← (s h).dist_eq, ← IsometryEquiv.mul_apply, mul_inv_cancel, dist_comm]
      exact hh
    have hconj : s (MulAut.conj h⁻¹ (φ g)) ((s h)⁻¹ (Φ p)) = (s h)⁻¹ (Φ (r g p)) := by
      rw [MulAut.conj_apply, inv_inv, map_mul, map_mul, map_inv, ← IsometryEquiv.mul_apply,
        mul_assoc, mul_inv_cancel, mul_one, IsometryEquiv.mul_apply, hΦ']
    calc dist (s (MulAut.conj h⁻¹ (φ g)) p) p
        ≤ dist (s (MulAut.conj h⁻¹ (φ g)) p) (s (MulAut.conj h⁻¹ (φ g)) ((s h)⁻¹ (Φ p)))
          + dist (s (MulAut.conj h⁻¹ (φ g)) ((s h)⁻¹ (Φ p))) ((s h)⁻¹ (Φ p))
          + dist ((s h)⁻¹ (Φ p)) p := dist_triangle4 _ _ _ _
      _ = dist p ((s h)⁻¹ (Φ p)) + dist (r g p) p + dist p ((s h)⁻¹ (Φ p)) := by
          rw [IsometryEquiv.dist_eq, hconj, IsometryEquiv.dist_eq, Φ.dist_eq,
            dist_comm ((s h)⁻¹ (Φ p)) p]
      _ ≤ dist (r g p) p + 2 * R := by linarith

end UniversalPairing
