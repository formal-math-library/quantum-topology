/-
The loop group space over a conjugacy class.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceObjects
import Canon.Lemmas.Geometry.Manifold.LoopGroup.HolonomyEquivariance
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.SpecialUnitaryClass

/-!
# A coadjoint orbit of the loop group

The connections with holonomy in a conjugacy class are one orbit of the gauge action.  With the
inclusion as moment map they are a Hamiltonian loop group space, the fibre product of the class
with the connections, and the class is its holonomy manifold.  For a non-central class of `SU(2)`
the loops move the moment map.

## Main results

* `LieGroup.exists_coadjointOrbit_loopSpace`: the orbit as an object.
* `LieGroup.exists_coadjointOrbit_loopSpace_unitQuaternions`: a non-central class of `SU(2)`.
-/

open Function SobolevCircle
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace LieGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- A conjugacy class as a compact quasi-Hamiltonian space, with the inclusion as moment map. -/
theorem exists_compactSpace_conjugacyClass (m : OrthogonalStructure 𝓘(ℝ, E) G)
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (c : G) :
    ∃ (d : ℕ) (M : QuasiHamiltonianSpace.{0} m d), CompactSpace M.carrier ∧
      Injective M.momentMap ∧ ∀ k, k ∈ Set.range M.momentMap ↔ IsConj c k := by
  obtain ⟨d, hch, hman, -, -, τ, -, -, hτ⟩ := exists_isQuasiHamiltonian_conjugacyClass m hm c
  let M : QuasiHamiltonianSpace.{0} m d :=
    { carrier := MulAction.orbit (ConjAct G) c
      chartedSpace := hch
      isManifold := hman
      mulAction := MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
      form := τ
      momentMap := Subtype.val
      isQuasiHamiltonian := hτ }
  have : CompactSpace M.carrier := by
    have hc : IsCompact (Set.range fun g : G => g * c * g⁻¹) :=
      isCompact_range ((((contMDiff_id (I := 𝓘(ℝ, E)) (n := ∞)).mul contMDiff_const).mul
        contMDiff_id.inv).continuous)
    have he : (Set.range fun g : G => g * c * g⁻¹) = MulAction.orbit (ConjAct G) c := rfl
    exact isCompact_iff_compactSpace.1 (he ▸ hc)
  have hmem : ∀ k : G, k ∈ Set.range M.momentMap ↔ IsConj c k := fun k =>
    ⟨fun ⟨p, hp⟩ => hp ▸ (ConjAct.mem_orbit_conjAct.1 p.2).symm,
      fun h => ⟨⟨k, ConjAct.mem_orbit_conjAct.2 h.symm⟩, rfl⟩⟩
  exact ⟨d, M, this, Subtype.val_injective, hmem⟩

/-- **The loop group space of a conjugacy class**: its moment map is injective with image the
connections with holonomy in the class, the loops act transitively, and it is the fibre product
of the class with the connections, with the class as holonomy manifold. -/
theorem exists_coadjointOrbit_loopSpace [ConnectedSpace G] (m : OrthogonalStructure 𝓘(ℝ, E) G)
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (c : G) :
    ∃ (d : ℕ) (M : QuasiHamiltonianSpace.{0} m d) (N : HamiltonianLoopSpace.{0} m s)
      (q : N.carrier → M.carrier),
      N.IsFibreProduct M q ∧ M.IsHolonomyManifoldOf N q ∧ IsProperMap N.momentMap ∧
      Injective M.momentMap ∧ Set.range M.momentMap = conjugatesOf c ∧ Nonempty N.carrier ∧
      Injective N.momentMap ∧
      Set.range N.momentMap = {A | IsConj c (loopHolonomy A 1 : G)} ∧
      ∀ x y : N.carrier, ∃ γ : SobolevLoop E G s, γ • x = y := by
  obtain ⟨d, M, hcpt, hMi, hmem⟩ := exists_compactSpace_conjugacyClass m hm c
  obtain ⟨N, q, hF, hH, hp⟩ := M.exists_isFibreProduct (s := s) hm
  obtain ⟨-, hinj, hR, -⟩ := id hF
  have hx : ∀ x, M.momentMap (q x) = loopHolonomy (N.momentMap x) 1 := fun x =>
    (hR (q x, N.momentMap x)).1 ⟨x, rfl⟩
  have hc : ∀ x, IsConj c (loopHolonomy (N.momentMap x) 1 : G) := fun x =>
    (hmem _).1 ⟨q x, hx x⟩
  have hΨ : Injective N.momentMap := fun x y h => hinj (Prod.ext (hMi (by rw [hx, hx, h])) h)
  refine ⟨d, M, N, q, hF, hH, hp, hMi, Set.ext hmem, ?_, hΨ, Set.ext fun A => ⟨?_, fun h => ?_⟩,
    fun x y => ?_⟩
  · obtain ⟨A, hA⟩ := surjective_loopHolonomy (E := E) (s := s) c
    obtain ⟨p, hp'⟩ := (hmem c).2 (IsConj.refl c)
    obtain ⟨x, -⟩ := (hR (p, A)).2 (hp'.trans hA.symm)
    exact ⟨x⟩
  · rintro ⟨x, rfl⟩
    exact hc x
  · obtain ⟨p, hp'⟩ := (hmem _).2 h
    obtain ⟨x, hxA⟩ := (hR (p, A)).2 hp'
    exact ⟨x, congrArg Prod.snd hxA⟩
  · obtain ⟨k, -, hk⟩ := SobolevLoop.exists_constLoop (E := E) (G := G) (s := s)
    obtain ⟨g, hg⟩ := isConj_iff.1 ((hc x).symm.trans (hc y))
    obtain ⟨u, -, hu⟩ := (loopHolonomy_eq_iff ((k g).gaugeAction (N.momentMap x))
      (N.momentMap y)).1 (by rw [loopHolonomy_gaugeAction, hk]; exact hg)
    refine ⟨u * k g, hΨ ?_⟩
    rw [N.isHamiltonian.momentMap_smul, SobolevLoop.gaugeAction_mul]
    exact hu

section SU2

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere

/-- **A coadjoint orbit of the loop group of `SU(2)`**: the connections with holonomy in a
non-central class.  The loops act transitively and move the moment map. -/
theorem exists_coadjointOrbit_loopSpace_unitQuaternions :
    ∃ (m : OrthogonalStructure (𝓡 3) (Metric.sphere (0 : ℍ[ℝ]) 1)) (d : ℕ)
      (M : QuasiHamiltonianSpace.{0} m d) (N : HamiltonianLoopSpace.{0} m s)
      (q : N.carrier → M.carrier) (c : Metric.sphere (0 : ℍ[ℝ]) 1),
      (∀ X, X ≠ 0 → 0 < m.form X X) ∧ N.IsFibreProduct M q ∧ M.IsHolonomyManifoldOf N q ∧
      IsProperMap N.momentMap ∧ Injective N.momentMap ∧
      Set.range N.momentMap =
        {A | IsConj c (loopHolonomy A 1 : Metric.sphere (0 : ℍ[ℝ]) 1)} ∧
      (∀ x y : N.carrier,
        ∃ γ : SobolevLoop (EuclideanSpace ℝ (Fin 3)) (Metric.sphere (0 : ℍ[ℝ]) 1) s, γ • x = y) ∧
      ∃ (γ : SobolevLoop (EuclideanSpace ℝ (Fin 3)) (Metric.sphere (0 : ℍ[ℝ]) 1) s)
        (x : N.carrier), N.momentMap (γ • x) ≠ N.momentMap x := by
  obtain ⟨m, d₀, M₀, hm, -, -, g, p, -, hne⟩ := exists_quasiHamiltonianSpace_unitQuaternions
  have : ConnectedSpace (Metric.sphere (0 : ℍ[ℝ]) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [Quaternion.rank_eq_four]; norm_num) 0 zero_le_one)
  obtain ⟨d, M, N, q, hF, hH, hp, -, -, -, hΨ, hR, htr⟩ :=
    exists_coadjointOrbit_loopSpace (s := s) m hm (M₀.momentMap p)
  refine ⟨m, d, M, N, q, _, hm, hF, hH, hp, hΨ, hR, htr, ?_⟩
  obtain ⟨A, hA⟩ := surjective_loopHolonomy
    (E := EuclideanSpace ℝ (Fin 3)) (s := s) (M₀.momentMap p)
  replace hA : loopHolonomy A 1 = M₀.momentMap p := hA
  obtain ⟨x, hx⟩ := hR.ge
    (show IsConj (M₀.momentMap p) (loopHolonomy A 1) by rw [hA])
  obtain ⟨k, -, hk⟩ := SobolevLoop.exists_constLoop (E := EuclideanSpace ℝ (Fin 3))
    (G := Metric.sphere (0 : ℍ[ℝ]) 1) (s := s)
  refine ⟨k g, x, fun h => hne ?_⟩
  have h' := congrArg (fun a : LoopConnection (EuclideanSpace ℝ (Fin 3)) s =>
    (loopHolonomy a 1 : Metric.sphere (0 : ℍ[ℝ]) 1)) h
  rw [N.isHamiltonian.momentMap_smul, loopHolonomy_gaugeAction, hk, hx] at h'
  rw [hA] at h'
  exact mul_inv_eq_iff_eq_mul.1 h'

end SU2

end LieGroup

end
