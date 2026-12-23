/-
Two classes of states of planar quantum spin systems made from product states.
-/
import Canon.Lemmas.Links.Proofs.QuantumLattice.CuttableClasses
import Canon.Lemmas.Links.Proofs.QuantumLattice.VacuumState
import Canon.Lemmas.Links.QuantumLattice.CuttableAut
import Canon.Lemmas.Links.QuantumLattice.EntangledPairs
import Canon.Lemmas.Links.QuantumLattice.PureProduct
import Canon.Lemmas.Quantum.Lattice.TracialState
import Canon.Lemmas.Quantum.Lattice.TwoDim.PlanarClass
import Canon.Published.QuantumLattice.PlanarIndex

/-!
# Prepared states and states made by automorphisms of the class `QAut`

Ogata's index belongs to states `ω₀ ∘ α` of a planar quantum spin system that are made from a pure
product state `ω₀` by an automorphism `α` that factors along cones. The library has two versions of
this class of states. They have the same product states, but different automorphisms. Those of a
prepared state are cuttable: they factor into automorphisms of many small pieces between cones, so
they are the inverses of the automorphisms that decompose into two layers along the cones of every
slope. The automorphisms of the class `QAut` only have to factor into automorphisms of the two half
planes and of the complement of a cone.

So every prepared state belongs to the second class. The converse is false if the sites have at
least two levels. In the counterexample the sites of a cone in the left half plane are maximally
entangled with sites of this half plane outside the cone.

## Main results

* `Published.Links.PreparedState.isPreparedState_iff`: the states made by cuttable automorphisms.
* `Published.Links.PreparedState.isPreparedState_iff_isConeDecomposition`: the same states through
  decompositions into two layers.
* `Published.Links.PreparedState.isQAutState`: prepared states belong to the second class.
* `Published.Links.PreparedState.exists_isQAutState_not_isPreparedState`: the counterexample.
* `Published.Links.PreparedState.forall_iff`: the sites for which the two classes are equal.
-/

open Quantum.Lattice Published.QuantumLattice

namespace Published.Links.PreparedState

section Far

variable {V : Type*} [DecidableEq V] {n : ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra (fun _ => n) ι}

/-- A pure product state followed by an inner automorphism is not tracial on the algebra of an
infinite region, if the sites have at least two levels. -/
theorem lt_two_of_tracial {ξ : V → EuclideanSpace ℂ (Fin n)} {ω : A →ₗ[ℂ] ℂ}
    (hω : IsPureProductState hι ξ ω) (u : unitary A) {K : Set V} (hK : K.Infinite)
    (h : ∀ a ∈ hι.regionAlgebra K, ∀ b ∈ hι.regionAlgebra K,
      ω (Unitary.conjStarAlgAut ℂ A u (a * b)) = ω (Unitary.conjStarAlgAut ℂ A u (b * a))) :
    n < 2 := by
  by_contra! hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨y, hy, huy⟩ := Metric.mem_closure_iff.1 (hι.dense (u : A)) (1 / 4) (by norm_num)
  obtain ⟨Y, v, rfl⟩ := Set.mem_iUnion.1 hy
  obtain ⟨q, hq, hqY⟩ := hK.exists_notMem_finset Y
  obtain ⟨hξ, hs, h1⟩ := isPureProductState_iff.1 hω
  set P := productProj ξ {q}
  have hP : IsStarProjection (ι {q} P) := (isStarProjection_productProj hξ {q}).map (ι {q})
  have hF := trace_unique ((ω.comp (Unitary.conjStarAlgAut ℂ A u).toAlgEquiv.toLinearMap).comp
    (ι {q}).toAlgHom.toLinearMap) (by simp [hs.apply_one]) (fun a b => by
      have hm : ∀ c, ι {q} c ∈ hι.regionAlgebra K := hι.apply_mem_regionAlgebra (by simpa using hq)
      show ω (Unitary.conjStarAlgAut ℂ A u (ι {q} (a * b))) =
        ω (Unitary.conjStarAlgAut ℂ A u (ι {q} (b * a)))
      rw [map_mul (ι {q}), map_mul (ι {q}), h _ (hm a) _ (hm b)]) P
  have ht : ∑ w, opMatrix P w w = 1 := by
    have hq1 : inner ℂ (ξ q) (ξ q) = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, hξ]
      simp
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hq1
    rw [← hq1, ← Equiv.sum_comp (Equiv.piUnique fun _ : ({q} : Finset V) => Fin n).symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    show opMatrix (productProj ξ {q}) _ _ = _
    rw [productProj, opMatrix_productOp, Fintype.prod_unique]
    rfl
  rw [ht] at hF
  have hcard : (Fintype.card (({q} : Finset V) → Fin n) : ℂ) = n := by simp
  rw [hcard] at hF
  -- far from a local approximation of `u`, the inner automorphism changes little
  set x := ι {q} P
  have hx : ‖x‖ ≤ 1 := hP.norm_le
  have hc : Commute (ι Y v) x := hι.commute_apply (Finset.disjoint_singleton_right.2 hqY) v P
  have hd : ‖Unitary.conjStarAlgAut ℂ A u x - x‖ < 1 / 2 := by
    have e : Unitary.conjStarAlgAut ℂ A u x - x =
        (((u : A) - ι Y v) * x - x * (u - ι Y v)) * star (u : A) := by
      rw [Unitary.conjStarAlgAut_apply, sub_mul (u : A), mul_sub x, hc.eq, sub_sub_sub_cancel_right,
        sub_mul, mul_assoc x, Unitary.mul_star_self_of_mem u.2, mul_one]
    rw [dist_eq_norm] at huy
    rw [e, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem u.2)]
    have h2 := norm_mul_le_of_le (a₁ := (u : A) - ι Y v) le_rfl hx
    have h3 := norm_mul_le_of_le (a₂ := (u : A) - ι Y v) hx le_rfl
    linarith [norm_sub_le (((u : A) - ι Y v) * x) (x * (u - ι Y v))]
  have h2 := (hs.norm_apply_le (Unitary.conjStarAlgAut ℂ A u x - x)).trans_lt hd
  rw [map_sub, show ω (Unitary.conjStarAlgAut ℂ A u x) = 1 / n from hF, h1,
    show (1 / n - 1 : ℂ) = ((1 / n - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_eq_abs, abs_lt] at h2
  have h3 : (1 / n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hn)
  linarith [h2.1]

end Far

variable {n : ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => n) ι} {ω : A →ₗ[ℂ] ℂ}

/-- A functional is a prepared state `Quantum.Lattice.IsPreparedState` exactly when it is `ω₀ ∘ α`
for the product state `ω₀` of a family of unit vectors and a cuttable automorphism `α`. -/
theorem isPreparedState_iff : IsPreparedState hι ω ↔ ∃ ξ ω₀ α,
    IsPureProductState hι ξ ω₀ ∧ IsCuttable hι α ∧ ∀ a, ω a = ω₀ (α a) := by
  constructor
  · rintro ⟨ω₀, α, h, h', hα, rfl⟩
    obtain ⟨ξ, hξ⟩ := exists_isPureProductState_iff.2 ⟨h, h'⟩
    exact ⟨ξ, ω₀, α, hξ, hα, fun _ => rfl⟩
  · rintro ⟨ξ, ω₀, α, hξ, hα, h⟩
    obtain ⟨h₀, h₀'⟩ := exists_isPureProductState_iff.1 ⟨ξ, hξ⟩
    exact ⟨ω₀, α, h₀, h₀', hα, LinearMap.ext h⟩

/-- **Prepared states.** A functional is a prepared state `Quantum.Lattice.IsPreparedState` exactly
when it is `ω₀ ∘ α⁻¹` for the product state `ω₀` of a family of unit vectors and an automorphism `α`
with decompositions `Published.QuantumLattice.IsConeDecomposition` into two layers along the angles
of every slope. -/
theorem isPreparedState_iff_isConeDecomposition : IsPreparedState hι ω ↔
    ∃ (ξ : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin n)) (ω₀ : A →ₗ[ℂ] ℂ) (α : A ≃⋆ₐ[ℂ] A),
      IsPureProductState hι ξ ω₀ ∧
      (∀ s : ℝ, 0 < s → ∃ t u, IsConeDecomposition hι (ConePair.angles s) α t u) ∧
      ∀ a, ω a = ω₀ (α⁻¹ a) := by
  simp only [isPreparedState_iff, ← CuttableClasses.isCuttable_inv_iff]
  exact exists_congr fun ξ => exists_congr fun ω₀ => ⟨fun ⟨α, h⟩ => ⟨α⁻¹, by rwa [inv_inv]⟩,
    fun ⟨α, h⟩ => ⟨α⁻¹, h⟩⟩

/-- **Every prepared state `Quantum.Lattice.IsPreparedState` is a state
`Published.QuantumLattice.IsQAutState`** made from a pure product state by an automorphism of the
class `QAut`. -/
theorem isQAutState (h : IsPreparedState hι ω) : IsQAutState hι ω := by
  obtain ⟨ξ, ω₀, α, hξ, hα, h⟩ := isPreparedState_iff.1 h
  exact ⟨ξ, ω₀, α, hξ, hα.isQAut, h⟩

/-- **The converse is false.** If the sites have at least two levels, then some state
`Published.QuantumLattice.IsQAutState` is not a prepared state `Quantum.Lattice.IsPreparedState`. -/
theorem exists_isQAutState_not_isPreparedState (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    (hn : 2 ≤ n) : ∃ ω, IsQAutState hι ω ∧ ¬ IsPreparedState hι ω := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ω₀, hω₀⟩ := exists_isVacuum hι
  set L : Set (Fin 2 → ℤ) := conePiece 2 (.inl 0)
  have hL : ∀ p, p ∈ L ↔ |p 1| ≤ |p 0| ∧ p 0 < 0 := fun p => by
    show |(p 1 : ℝ)| ≤ 2 / 2 * |(p 0 : ℝ)| ∧ p 0 < 0 ↔ _
    rw [div_self two_ne_zero, one_mul]
    exact_mod_cast Iff.rfl
  let f : (Fin 2 → ℤ) → Fin 2 → ℤ := fun p => ![p 0, p 1 - 3 * p 0]
  have hf : L.InjOn f := fun p _ q _ h => by
    have h0 : p 0 = q 0 := congrFun h 0
    have h1 : p 1 - 3 * p 0 = q 1 - 3 * q 0 := congrFun h 1
    exact funext (Fin.forall_fin_two.2 ⟨h0, by omega⟩)
  have hfL : ∀ p ∈ L, f p ∉ L := fun p hp hp' => by
    rw [hL] at hp hp'
    obtain ⟨h1, h0⟩ := hp
    have h2 : |p 1 - 3 * p 0| ≤ |p 0| := hp'.1
    rw [abs_of_neg h0] at h1 h2
    rw [abs_le] at h1 h2
    omega
  obtain ⟨α, hα, htr⟩ := hι.exists_tracial_comp hf hfL hω₀
  refine ⟨ω₀.comp α.toAlgEquiv.toLinearMap, ⟨_, ω₀, α, (VacuumState.isVacuum_iff hι ω₀).1 hω₀,
    fun θ _ => ⟨α, 1, 1, isAutOn_iff_mem_supportedAut.2 (hι.supportedAut_mono ?_ hα),
      isAutOn_one _ _, isAutOn_one _ _, 1, by simp⟩, fun _ => rfl⟩, fun h => ?_⟩
  · rintro _ (hp | ⟨p, hp, rfl⟩)
    · simpa [halfPlane] using ((hL _).1 hp).2
    · simpa [halfPlane, f] using ((hL _).1 hp).2
  obtain ⟨ξ, ω₁, _, hξ, hα', he⟩ := isPreparedState_iff.1 h
  obtain ⟨u, σ, τ, hp, rfl⟩ := hα' 2 two_pos
  set K := slopeCone (2 / 4) ∩ leftHalf
  have hK : K.Infinite := Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ => ![-(k : ℤ) - 1, 0]) (fun j k h => by simpa using congrFun h 0)
    fun k => ⟨by simp [mem_slopeCone], show -(k : ℤ) - 1 < 0 by omega⟩
  have hKL : K ⊆ L := Set.inter_subset_inter_left _ (slopeCone_mono (by norm_num))
  have hσ : ∀ c ∈ hι.regionAlgebra K, σ c = c := fun c hc =>
    hp.strips_mem_supportedAut.1 c (hι.regionAlgebra_mono (by
      rw [compl_compl]
      exact Set.inter_subset_left) hc)
  have key : ∀ c ∈ hι.regionAlgebra K,
      ω₀ (α (τ.symm c)) = ω₁ (Unitary.conjStarAlgAut ℂ A u c) := fun c hc => by
    refine (he (τ.symm c)).trans ?_
    show ω₁ (Unitary.conjStarAlgAut ℂ A u (σ (τ (τ.symm c)))) = _
    rw [StarAlgEquiv.apply_symm_apply, hσ c hc]
  have hτ : ∀ c ∈ hι.regionAlgebra K, τ.symm c ∈ hι.regionAlgebra L := fun c hc =>
    (hp.pieces.mem_blockPreserving_part (.inl 0) c (hι.regionAlgebra_mono hKL hc)).2
  refine absurd (lt_two_of_tracial hξ u hK fun a ha b hb => ?_) (by omega)
  rw [← key _ (mul_mem ha hb), ← key _ (mul_mem hb ha), map_mul τ.symm, map_mul τ.symm,
    htr _ (hτ a ha) _ (hτ b hb)]

/-- The identity is cuttable. -/
theorem isCuttable_one (hι : IsQuasiLocalAlgebra (fun _ => n) ι) : IsCuttable hι 1 := fun s hs =>
  ⟨1, 1, 1, ⟨hs, ⟨iUnion_conePiece, fun _ => ⟨1, one_mem _, fun _ _ => rfl⟩⟩,
    ⟨iUnion_coneStrip, fun _ => ⟨1, one_mem _, fun _ _ => rfl⟩⟩, fun _ _ => rfl⟩, by simp⟩

/-- With at most one level at every site, the identity is the only automorphism. -/
theorem eq_one_of_le_one (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (hn : n ≤ 1) (α : A ≃⋆ₐ[ℂ] A) :
    α = 1 := by
  refine StarAlgEquiv.ext fun a => DFunLike.congr_fun (hι.hom_ext (f := (α : A →⋆ₐ[ℂ] A))
    (g := StarAlgHom.id ℂ A) fun X a => ?_) a
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 hn
  obtain ⟨z, rfl⟩ : ∃ z : ℂ, a = z • 1 := by
    rcases isEmpty_or_nonempty (X → Fin n) with h | ⟨⟨i⟩⟩
    · exact ⟨0, opMatrix_injective (Matrix.ext fun u => isEmptyElim (α := X → Fin n) u)⟩
    · refine ⟨opMatrix a i i, opMatrix_injective (Matrix.ext fun u v => ?_)⟩
      simp [opMatrix, Subsingleton.elim (α := X → Fin n) u i,
        Subsingleton.elim (α := X → Fin n) v i]
  show α (ι X (z • 1)) = ι X (z • 1)
  rw [map_smul, map_smul, map_one, map_one]

/-- The states `Quantum.Lattice.IsPreparedState` and `Published.QuantumLattice.IsQAutState` are the
same exactly if the sites have at most one level. -/
theorem forall_iff (hι : IsQuasiLocalAlgebra (fun _ => n) ι) :
    (∀ ω, IsPreparedState hι ω ↔ IsQAutState hι ω) ↔ n ≤ 1 := by
  refine ⟨fun h => ?_, fun hn ω => ⟨isQAutState, fun ⟨ξ, ω₀, α, hξ, _, h⟩ =>
    isPreparedState_iff.2 ⟨ξ, ω₀, α, hξ, eq_one_of_le_one hι hn α ▸ isCuttable_one hι, h⟩⟩⟩
  by_contra! hn
  obtain ⟨ω, hω, hω'⟩ := exists_isQAutState_not_isPreparedState hι hn
  exact hω' ((h ω).2 hω)

end Published.Links.PreparedState
