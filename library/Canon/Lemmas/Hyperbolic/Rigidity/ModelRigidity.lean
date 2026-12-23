/-
Rigidity of cocompact groups of isometries of hyperbolic space of dimension at least three.
-/
import Canon.Lemmas.Analysis.QuasisymmetricDifferentiable
import Canon.Lemmas.Hyperbolic.Rigidity.CocompactFixesNoPoint
import Canon.Lemmas.Hyperbolic.Rigidity.Zoom
import Canon.Lemmas.Hyperbolic.Rigidity.EquivariantMap
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Charts

/-!
# Mostow rigidity of cocompact groups

* `Hyperbolic.HalfSpaceModel.exists_conj_isometry`: two free cocompact discrete actions of one
  group on hyperbolic space of dimension at least three are conjugate by an isometry.
-/

open Real Filter Topology

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- A cocompact discrete group of isometries fixes no boundary point. -/
theorem exists_boundaryMap_ne_self (hn : n ≠ 0) {G : Type*} [Group G]
    (r : G →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) (p₀ : HalfSpaceModel n)
    (hco : ∃ R, ∀ p, ∃ g, dist p (r g p₀) ≤ R) (hfin : ∀ R, {g | dist (r g p₀) p₀ ≤ R}.Finite)
    (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) : ∃ g, boundaryMap (r g) ξ ≠ ξ := by
  obtain ⟨α, hα⟩ := exists_boundaryMap_eq_infty ξ
  set r₁ : G →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :=
    (MulAut.conj α).toMonoidHom.comp r with hr₁
  have happ : ∀ g p, r₁ g (α p) = α (r g p) := fun g p => by simp [hr₁]
  obtain ⟨g, hg⟩ := exists_boundaryMap_infty_ne hn r₁ (α p₀)
    (hco.imp fun R hR p => (hR (α⁻¹ p)).imp fun g hg => by
      rwa [dist_inv_apply, ← happ] at hg)
    (fun R => by simpa only [happ, IsometryEquiv.dist_eq] using hfin R)
  refine ⟨g, fun h => hg ?_⟩
  have h1 : r₁ g * α = α * r g := by simp [hr₁]
  rw [← hα, ← boundaryMap_mul, h1, boundaryMap_mul, h]

/-- **Mostow rigidity** of cocompact groups: two free, cocompact and discrete actions of one group
by isometries of hyperbolic space of dimension at least three are conjugate by an isometry. -/
theorem exists_conj_isometry (hn : 2 ≤ n) {G : Type*} [Group G]
    (r r' : G →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) (p₀ q₀ : HalfSpaceModel n)
    (hfree : ∀ g p, r g p = p → g = 1) (hco : ∃ R, ∀ p, ∃ g, dist p (r g p₀) ≤ R)
    (hfin : ∀ R, {g | dist (r g p₀) p₀ ≤ R}.Finite)
    (hco' : ∃ R, ∀ p, ∃ g, dist p (r' g q₀) ≤ R)
    (hfin' : ∀ R, {g | dist (r' g q₀) q₀ ≤ R}.Finite) :
    ∃ Φ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, ∀ g x, Φ (r g x) = r' g (Φ x) := by
  obtain ⟨L, C, F, hL, hC, hup, hlow, he⟩ :=
    exists_equivariant_coarseBilipschitz r r' p₀ q₀ hfree hco hfin hco' hfin'
  obtain ⟨H, hH⟩ := exists_boundaryData (n := n) L C (zero_lt_one.trans_le hL)
  obtain ⟨R, hR⟩ := hco'
  obtain ⟨T, f, hB⟩ := hH F ⟨hL, hC, hup, hlow⟩ ⟨R + dist (F p₀) q₀, fun z => by
    obtain ⟨g, hg⟩ := hR z
    refine ⟨r g p₀, ?_⟩
    have := dist_triangle (F (r g p₀)) (r' g q₀) z
    rw [he, IsometryEquiv.dist_eq, dist_comm (r' g q₀) z] at this
    rw [he]
    linarith⟩
  obtain ⟨a, A, hA, hd⟩ := Quasisymmetric.exists_hasFDerivAt_injective hn hB.continuous
    hB.bijective hB.one_le hB.quasisymmetric
  obtain ⟨R₀, hR₀⟩ := hco
  obtain ⟨Φ, hΦ⟩ := hB.exists_isometry (by omega) (L := L) (C := C) (zero_le_one.trans hL)
    (fun p q => (T.dist_eq _ _).trans_le (hup p q)) r ((MulAut.conj T).toMonoidHom.comp r')
    (fun g p => by simp [he]) p₀ hA hd (R := R₀)
    (fun ε hε => ⟨ε / 2, half_pos hε, half_lt_self hε, hR₀ (mk' a (ε / 2) (half_pos hε))⟩)
    (exists_boundaryMap_ne_self (by omega) r p₀ ⟨R₀, hR₀⟩ hfin)
  refine ⟨T⁻¹ * Φ, fun g x => ?_⟩
  have := congrArg (fun ψ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n => T⁻¹ (ψ x)) (hΦ g)
  simpa using this

end Hyperbolic.HalfSpaceModel

end
