/-
The dynamics in the representation of a ground state, with the local vectors as a core.
-/
import Canon.Analysis.CStarAlgebra.Representation
import Canon.Lemmas.LatticeDynamics.GappedGroundState

/-!
# The dynamics in the representation of a ground state

A ground state of a local net is invariant under the limit dynamics, so in its representation the
dynamics is a unitary group that fixes the cyclic vector.  The local vectors are a core of its
generator: what holds for the pairs `(a Ω, [H, a] Ω)` with local `a` and survives limits holds for
the whole graph.

* `LatticeDynamics.exists_groundRepresentation`: the representation, the group and the core.
-/

open MeasureTheory Filter Complex
open scoped Topology InnerProductSpace ComplexOrder

namespace LatticeDynamics

universe u

variable {V : Type*} [DecidableEq V] {G : SiteGeometry V} {κ : Type*} [DecidableEq κ]
  {E : VolumeSequence G κ} {A : Type u} [CStarAlgebra A] {P : Finset V → StarSubalgebra ℂ A}
  {h : κ → A} {ω : A →ₗ[ℂ] ℂ} {M : ℝ} {τ : ℝ → A → A}

/-- **The dynamics in the representation of a ground state.** It is a unitary group that fixes the
cyclic vector `Ω` and moves the operators by the dynamics, and its generator is the closure of
`a Ω ↦ [H, a] Ω` on local elements `a`. -/
theorem exists_groundRepresentation (hP : IsLocalNet P) (hM : 0 ≤ M)
    (hmem : ∀ i, h i ∈ P (E.supp i)) (hsa : ∀ i, IsSelfAdjoint (h i)) (hnorm : ∀ i, ‖h i‖ ≤ M)
    (hτ : ∀ t a, Tendsto (fun n => heisenberg (volumeHamiltonian G E h n) t a) atTop (𝓝 (τ t a)))
    (hτc : ∀ a, Continuous fun t => τ t a) (hdense : Dense (⋃ S, (P S : Set A)))
    (hω : CStarAlgebra.IsState ω)
    (hnn : ∀ S, ∀ x ∈ P S, ∀ᶠ n in atTop,
      0 ≤ ω (star x * (volumeHamiltonian G E h n * x - x * volumeHamiltonian G E h n))) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) (U : ℝ → H →L[ℂ] H), π.IsGNSTriple ω Ω ∧
      UnitaryGroup U ∧ (∀ t, U t Ω = Ω) ∧ (∀ t a v, U t (π a v) = π (τ t a) (U t v)) ∧
      ∀ v w, HasDerivAt (fun t => U t v) (I • w) 0 →
        (v, w) ∈ closure {q : H × H | ∃ S, ∃ x ∈ P S, ∃ c,
          (∀ᶠ n in atTop, volumeHamiltonian G E h n * x - x * volumeHamiltonian G E h n = c) ∧
            (π x Ω, π c Ω) = q} := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let f : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ ω fun x hx => by
    obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hx
    exact hω.apply_star_mul_self_nonneg y
  have hHsa := isSelfAdjoint_volumeHamiltonian E hsa
  -- the vectors of the representation
  let e₀ : A →ₗ[ℂ] f.GNS :=
    (UniformSpace.Completion.toComplL : f.PreGNS →L[ℂ] f.GNS).toLinearMap ∘ₗ
      f.toPreGNS.toLinearMap
  have he : ∀ x y, ⟪e₀ x, e₀ y⟫_ℂ = ω (star x * y) := fun x y =>
    (UniformSpace.Completion.inner_coe _ _).trans rfl
  have he₀ : ∀ x, ‖e₀ x‖ ≤ 1 * ‖x‖ := fun x => by
    rw [one_mul]
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) ?_
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), he, sq ‖x‖, ← CStarRing.norm_star_mul_self]
    exact (RCLike.re_le_norm _).trans (hω.norm_apply_le _)
  let e : A →L[ℂ] f.GNS := e₀.mkContinuous 1 he₀
  have hrange : DenseRange e :=
    UniformSpace.Completion.denseRange_coe.comp f.toPreGNS.surjective.denseRange
      (UniformSpace.Completion.continuous_coe _)
  have hπ : ∀ a x, f.gnsStarAlgHom a (e x) = e (a * x) := fun a x =>
    f.gnsNonUnitalStarAlgHom_apply_coe
  have hπΩ : ∀ a, f.gnsStarAlgHom a (e 1) = e a := fun a => by rw [hπ, mul_one]
  -- the evolution
  have hadd : ∀ t x y, τ t (x + y) = τ t x + τ t y := fun t x y => tendsto_nhds_unique (hτ t _)
    (((hτ t x).add (hτ t y)).congr fun n => by simp [heisenberg, mul_add, add_mul])
  have hsmul : ∀ t (z : ℂ) x, τ t (z • x) = z • τ t x := fun t z x => tendsto_nhds_unique (hτ t _)
    (((hτ t x).const_smul z).congr fun n => by simp [heisenberg])
  have hmul : ∀ t x y, τ t (x * y) = τ t x * τ t y := fun t x y =>
    tendsto_nhds_unique (hτ t _) (((hτ t x).mul (hτ t y)).congr fun n =>
      (heisenberg_mul_mul (hHsa n) t x y).symm)
  have hstar : ∀ t x, τ t (star x) = star (τ t x) := fun t x =>
    tendsto_nhds_unique (hτ t _) ((hτ t x).star.congr fun n => by
      simp only [heisenberg_eq_conj (hHsa n), star_mul, star_star, mul_assoc])
  have hone : ∀ t, τ t 1 = 1 := fun t => tendsto_nhds_unique (hτ t 1) (tendsto_const_nhds.congr
    fun n => by rw [heisenberg_eq_conj (hHsa n), mul_one,
      Unitary.star_mul_self_of_mem (expPropagator_mem_unitary (hHsa n) t)])
  have hzero : ∀ x, τ 0 x = x := fun x => tendsto_nhds_unique (hτ 0 x) (by simp)
  let L : ℝ → f.PreGNS →ₗ[ℂ] f.PreGNS := fun t =>
    { toFun := fun x => f.toPreGNS (τ t (f.ofPreGNS x))
      map_add' := fun x y => by rw [map_add, hadd, map_add]
      map_smul' := fun z x => by rw [map_smul, hsmul, map_smul, RingHom.id_apply] }
  have hinv := apply_limit_dynamics_eq hP hM hmem hsa hnorm hτ hτc hdense hω hnn
  have hiso : ∀ t x, ‖L t x‖ ≤ 1 * ‖x‖ := fun t x => by
    rw [one_mul, f.preGNS_norm_def, f.preGNS_norm_def]
    refine Real.sqrt_le_sqrt (le_of_eq ?_)
    show (ω (star (τ t (f.ofPreGNS x)) * τ t (f.ofPreGNS x))).re = _
    rw [← hstar, ← hmul, hinv]
    rfl
  let U : ℝ → f.GNS →L[ℂ] f.GNS := fun t => ((L t).mkContinuous 1 (hiso t)).completion
  have hUe : ∀ t x, U t (e x) = e (τ t x) := fun t x =>
    ContinuousLinearMap.completion_apply_coe _ _
  have hnm : ∀ t x, ‖U t x‖ = ‖x‖ := fun t x => by
    refine congrFun (hrange.equalizer (U t).continuous.norm continuous_norm ?_) x
    funext y
    show ‖U t (e y)‖ = ‖e y‖
    rw [hUe, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    show RCLike.re ⟪e₀ _, e₀ _⟫_ℂ = RCLike.re ⟪e₀ _, e₀ _⟫_ℂ
    rw [he, he, ← hstar, ← hmul, hinv]
  have hU : UnitaryGroup U := by
    refine ⟨?_, fun s t => ?_, hnm, fun x => ?_⟩
    · refine DFunLike.coe_injective (hrange.equalizer (U 0).continuous continuous_id ?_)
      funext x
      show U 0 (e x) = e x
      rw [hUe, hzero]
    · refine DFunLike.coe_injective (hrange.equalizer (U _).continuous (U s * U t).continuous ?_)
      funext x
      show U (s + t) (e x) = U s (U t (e x))
      rw [hUe, hUe, hUe]
      refine congrArg e (tendsto_nhds_unique (hτ (s + t) x) ?_)
      have h1 : Tendsto (fun n => heisenberg (volumeHamiltonian G E h n) s
          (heisenberg (volumeHamiltonian G E h n) t x - τ t x)) atTop
          (𝓝 0) := squeeze_zero_norm (fun n => norm_heisenberg_le (hHsa n) s _)
        (tendsto_iff_norm_sub_tendsto_zero.1 (hτ t x))
      have h2 := h1.add (hτ s (τ t x))
      rw [zero_add] at h2
      refine h2.congr fun n => ?_
      rw [heisenberg_add_time]
      simp [heisenberg, mul_sub, sub_mul]
    · refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
      obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
      obtain ⟨y, hy⟩ := hrange.exists_dist_lt x hε
      refine ⟨fun t => U t (e y), ?_, fun t => hεu ?_⟩
      · simp only [hUe]
        exact e.continuous.comp (hτc y)
      · rwa [dist_eq_norm, ← map_sub, hnm, ← dist_eq_norm]
  refine ⟨f.GNS, inferInstance, inferInstance, inferInstance, f.gnsStarAlgHom, e 1, U,
    ⟨fun a => ?_, ?_⟩, hU, fun t => by rw [hUe, hone], fun t a v => ?_, ?_⟩
  · rw [hπΩ]
    exact (he 1 a).trans (by rw [star_one, one_mul])
  · simpa only [hπΩ] using hrange
  · refine congrFun (hrange.equalizer ((U t).continuous.comp (f.gnsStarAlgHom a).continuous)
      ((f.gnsStarAlgHom (τ t a)).continuous.comp (U t).continuous) ?_) v
    funext y
    show U t (f.gnsStarAlgHom a (e y)) = f.gnsStarAlgHom (τ t a) (U t (e y))
    rw [hπ, hUe, hUe, hπ, hmul]
  -- the graph of the derivation on local elements
  let L₀ : Submodule ℂ (A × A) :=
    { carrier := {p | (∃ S, p.1 ∈ P S) ∧ ∀ᶠ n in atTop,
        volumeHamiltonian G E h n * p.1 - p.1 * volumeHamiltonian G E h n = p.2}
      zero_mem' := ⟨⟨∅, zero_mem _⟩, .of_forall fun n => by simp⟩
      add_mem' := fun {p q} ⟨⟨S, hp⟩, hp'⟩ ⟨⟨T, hq⟩, hq'⟩ => ⟨⟨S ∪ T,
        add_mem (hP.mono Finset.subset_union_left hp) (hP.mono Finset.subset_union_right hq)⟩, by
        filter_upwards [hp', hq'] with n h1 h2
        rw [Prod.fst_add, Prod.snd_add, mul_add, add_mul, add_sub_add_comm, h1, h2]⟩
      smul_mem' := fun z p ⟨⟨S, hp⟩, hp'⟩ => ⟨⟨S, SMulMemClass.smul_mem z hp⟩, by
        filter_upwards [hp'] with n h1
        rw [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, smul_mul_assoc, ← smul_sub, h1]⟩ }
  set 𝒢 := (L₀.map (e.prodMap e : A × A →ₗ[ℂ] f.GNS × f.GNS)).topologicalClosure
  have hderiv : ∀ p ∈ 𝒢, HasDerivAt (fun t => U t p.1) (I • p.2) 0 := fun p hp => by
    obtain ⟨q, hq, hlim⟩ := mem_closure_iff_seq_limit.1 hp
    choose r hr hqr using fun n => Submodule.mem_map.1 (hq n)
    refine hU.generator_closed (x := fun n => (q n).1) (z := fun n => I • (q n).2) (fun n => ?_)
      ((continuous_fst.tendsto _).comp hlim)
      (((continuous_snd.tendsto _).comp hlim).const_smul I)
    rw [← hqr n]
    have h2 := (e.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_limit_dynamics hsa hτ hτc (hr n).2 0)
    rw [hzero] at h2
    refine (h2.congr_deriv (map_smul e I _)).congr_of_eventuallyEq (.of_forall fun t => ?_)
    exact hUe t (r n).1
  -- local vectors are a core
  set T := (UnitaryGroup.generator U).domRestrict (𝒢.map (LinearMap.fst ℂ f.GNS f.GNS))
  have hle : ∀ x : T.domain, HasDerivAt (fun t => U t (x : f.GNS)) (I • T x) 0 := fun x => by
    have hd : DifferentiableAt ℝ (fun t => U t (x : f.GNS)) 0 := x.2.2
    refine hd.hasDerivAt.congr_deriv ?_
    show _ = I • (-I • deriv (fun t => U t (x : f.GNS)) 0)
    rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]
  set D : Set f.GNS := {v | ∃ t, ∃ x ∈ ⋃ S, (P S : Set A), v = U t (e x)}
  have hD : Dense D := (hrange.dense_image e.continuous hdense).mono (by
    rintro v ⟨x, hx, rfl⟩
    exact ⟨0, x, hx, by rw [hU.zero_apply]⟩)
  have hsub : D ⊆ T.domain := by
    rintro v ⟨t, x, hx, rfl⟩
    obtain ⟨S', hx⟩ := Set.mem_iUnion.1 hx
    obtain ⟨N, hN⟩ := exists_forall_commutator_eq E hP (X := S')
    have hc' : ∀ᶠ n in atTop, volumeHamiltonian G E h n * x - x * volumeHamiltonian G E h n =
        volumeHamiltonian G E h N * x - x * volumeHamiltonian G E h N :=
      (eventually_ge_atTop N).mono fun n hn => hN h hmem x hx n hn
    have hmemS : ∀ m, heisenberg (volumeHamiltonian G E h m) t x ∈ P (E.volume m ∪ S') := fun m =>
      heisenberg_mem (hP.isClosed _) (sum_mem fun (i : E.terms m) _ =>
        hP.mono (((E.mem_terms m i).1 i.2).trans Finset.subset_union_left) (hmem i))
        (hP.mono Finset.subset_union_right hx) t
    choose k hk using fun m => exists_forall_commutator_eq E hP (X := E.volume m ∪ S')
    have hp : (e (τ t x), e (τ t (volumeHamiltonian G E h N * x -
        x * volumeHamiltonian G E h N))) ∈ 𝒢 := by
      refine mem_closure_of_tendsto (b := atTop)
        (f := fun m => (e (heisenberg (volumeHamiltonian G E h m) t x),
          e (volumeHamiltonian G E h (max m (k m)) * heisenberg (volumeHamiltonian G E h m) t x -
            heisenberg (volumeHamiltonian G E h m) t x * volumeHamiltonian G E h (max m (k m)))))
        (((e.continuous.tendsto _).comp (hτ t x)).prodMk_nhds ((e.continuous.tendsto _).comp
          (tendsto_commutator_heisenberg hP hM hmem hsa hnorm hτ hx hc' t
            fun m => le_max_left m (k m))))
        (.of_forall fun m => Submodule.mem_map.2 ⟨(_, _), ⟨⟨_, hmemS m⟩, ?_⟩, rfl⟩)
      filter_upwards [eventually_ge_atTop (k m)] with n hn
      exact (hk m h hmem _ (hmemS m) n hn).trans
        (hk m h hmem _ (hmemS m) _ (le_max_right _ _)).symm
    rw [hUe]
    exact ⟨Submodule.mem_map.2 ⟨_, hp, rfl⟩, (hderiv _ hp).differentiableAt⟩
  obtain ⟨hclos, heq⟩ := hU.closure_eq_generator_of_invariant hle hD hsub (by
    rintro t _ ⟨s, x, hx, rfl⟩
    exact ⟨t + s, x, hx, hU.apply_apply t s _⟩)
  have hgraph : T.graph.topologicalClosure ≤ 𝒢 := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    rintro ⟨v, w⟩ hvw
    obtain ⟨x, hxv, hxw⟩ := (LinearPMap.mem_graph_iff T).1 hvw
    obtain ⟨p, hp, hpx⟩ := Submodule.mem_map.1 x.2.1
    have hpx' : p.1 = (x : f.GNS) := hpx
    have h2 := (hderiv p hp).unique (by rw [hpx']; exact hle x)
    have h3 : p = (v, w) := Prod.ext (hpx'.trans hxv)
      ((smul_right_injective f.GNS I_ne_zero h2).trans hxw)
    exact h3 ▸ hp
  intro v w hvw
  have hmemG : (v, w) ∈ 𝒢 := by
    refine hgraph ?_
    rw [hclos.graph_closure_eq_closure_graph, heq]
    exact (UnitaryGroup.mem_graph_generator v w).2 hvw
  refine closure_mono ?_ hmemG
  rintro _ hq
  obtain ⟨⟨x, c⟩, ⟨⟨S, hx⟩, hxc⟩, rfl⟩ := Submodule.mem_map.1 hq
  exact ⟨S, x, hx, c, hxc, by rw [hπΩ, hπΩ]; rfl⟩

end LatticeDynamics
