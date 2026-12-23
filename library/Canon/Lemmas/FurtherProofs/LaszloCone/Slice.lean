/-
Slices for the conjugation of tuples in SU(n) at a reducible tuple.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Chart
import Canon.Lemmas.FurtherProofs.LaszloCone.Complements
import Canon.Lemmas.FurtherProofs.LaszloCone.RelatorLog

/-!
# Slices at reducible tuples

Every tuple in `SU(n)` with a central value at the relator of the surface group has a slice for the
conjugations, over the space of its harmonic velocities.

## Main results

* `LaszloCone.exists_isSlice`: the slice.
-/

open Filter Topology Matrix FlatConnection FurtherTheory.Faithful
open scoped ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace LaszloCone

variable {g n : ℕ} {a : Tuple g n}

/-- **Every tuple near a given one is the conjugate of a tuple moved** by an element of a complement
of the velocities of the conjugations. -/
theorem exists_conjInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {j : E →L[ℝ] suAlgebra n} {Λ : E →L[ℝ] Fin g × Fin 2 → suAlgebra n}
    (h : Function.Bijective fun p => orbitMap a (j p) + Λ p) :
    ∃ ψ : Tuple g n → E, (ψ =O[𝓝 a] fun b => values b - values a) ∧
      (∀ᶠ b in 𝓝 a, conjTuple (suExp (j (ψ b))) (moved a (Λ (ψ b))) = b) ∧
      ∀ᶠ p in 𝓝 0, ψ (conjTuple (suExp (j p)) (moved a (Λ p))) = p := by
  obtain ⟨coord, hc0, hcs, hcb, -, hcd⟩ := exists_tupleCoord a
  let Φ : E → Tuple g n := fun p => conjTuple (suExp (j p)) (moved a (Λ p))
  have hΦ0 : Φ 0 = a := by simp [Φ]
  have hm : ∀ x, ContDiff ℝ ∞ fun p => (moved a (Λ p) x).1 := fun x =>
    (contDiff_moved a x).comp Λ.contDiff
  have hΦs : ContDiff ℝ ∞ fun p => values (Φ p) := contDiff_pi.2 fun x =>
    ((contDiff_suExp.comp j.contDiff).mul (hm x)).mul ((starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ]
      Matrix (Fin n) (Fin n) ℂ).contDiff.comp (contDiff_suExp.comp j.contDiff))
  have hΦt : Tendsto (fun p => values (Φ p)) (𝓝 0) (𝓝 (values a)) :=
    hΦs.continuous.tendsto' _ _ (congrArg values hΦ0)
  have hc : Tendsto (fun b : Tuple g n => coord (values b)) (𝓝 a) (𝓝 0) :=
    (hc0 ▸ hcs.self_of_nhds.continuousAt.tendsto).comp (continuous_values.tendsto a)
  have hd : ∀ p, fderiv ℝ (fun p => coord (values (Φ p))) 0 p = orbitMap a (j p) + Λ p :=
    fun p => by
      obtain ⟨h1, h2⟩ := hasFDerivAt_conj (s := fun y => moved a (Λ y)) (s' := Λ)
        (by rw [map_zero, moved_zero]) fun x => by
          have h3 : HasFDerivAt (fun X => (moved a X x).1) (fderiv ℝ (fun X => (moved a X x).1) 0)
              (Λ 0) := by
            rw [map_zero]
            exact ((contDiff_moved a x).differentiable (by simp) 0).hasFDerivAt
          exact (HasFDerivAt.comp (0 : E) (g := fun X => (moved a X x).1) (f := Λ) h3
            Λ.hasFDerivAt).congr_fderiv
              (ContinuousLinearMap.ext fun y => hasFDerivAt_moved a x (Λ y))
      let i : E →L[ℝ] suAlgebra n × E := j.prod (ContinuousLinearMap.id ℝ E)
      have h3 : HasFDerivAt coord (fderiv ℝ coord (values a)) (values (Φ 0)) := by
        rw [hΦ0]
        exact (hcs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      have h4 : HasFDerivAt (fun p => coord (values (Φ p))) _ 0 := HasFDerivAt.comp (0 : E)
        (g := coord) (f := fun p => values (Φ p)) h3 (HasFDerivAt.comp (0 : E)
          (g := fun p : suAlgebra n × E => values (conjTuple (suExp p.1) (moved a (Λ p.2))))
            (f := i) (map_zero i ▸ h1.hasFDerivAt) i.hasFDerivAt)
      rw [h4.fderiv, map_zero i, ← hcd (orbitMap a (j p) + Λ p), ← h2 (j p, p)]
      rfl
  replace hd : ⇑(fderiv ℝ (fun p => coord (values (Φ p))) 0) = fun p => orbitMap a (j p) + Λ p :=
    funext hd
  rw [← hd] at h
  have hs := (hΦt.eventually hcs).mono fun p hp => hp.comp p hΦs.contDiffAt
  have hΦc : coord (values (Φ 0)) = 0 := (congrArg (fun b => coord (values b)) hΦ0).trans hc0
  obtain ⟨ψ, h1, h2, h3⟩ := exists_chartInverse (isInducing_values.tendsto_nhds_iff.2 hΦt) hc hcb
    hΦc hs h
  refine ⟨ψ, ?_, h2, h3⟩
  have h4 := ((hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.isTheta_sub
    (LinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.2 h.1)).isInducing).isBigO_symm.comp_tendsto h1
  refine (h4.congr' (Eventually.of_forall fun b => sub_zero (ψ b)) ?_).trans
    ((hcs.self_of_nhds.differentiableAt (by simp)).isBigO_sub.comp_tendsto
      (continuous_values.tendsto a))
  filter_upwards [h2] with b hb
  show coord (values (Φ (ψ b))) - coord (values (Φ 0)) = coord (values b) - coord (values a)
  rw [hb, hΦc, hc0]

variable (a) in
/-- **The conjugates near a tuple**: every tuple near `a` is the conjugate, by the exponential of
a transverse element, of a tuple moved by a coclosed velocity, and both are unique. -/
theorem exists_conj_moved : ∃ ψ : Tuple g n → suAlgebra n × (Fin g × Fin 2 → suAlgebra n),
    (ψ =O[𝓝 a] fun b => values b - values a) ∧
      (∀ᶠ b in 𝓝 a, (ψ b).2 ∈ coclosed a ∧ conjTuple (suExp (ψ b).1) (moved a (ψ b).2) = b) ∧
      ∀ᶠ p in 𝓝 0, p.1 ∈ transverse a → p.2 ∈ coclosed a →
        ψ (conjTuple (suExp p.1) (moved a p.2)) = p := by
  obtain ⟨j₀, hj, hj'⟩ := exists_orbitInverse a
  let j : (Fin g × Fin 2 → suAlgebra n) →L[ℝ] suAlgebra n := LinearMap.toContinuousLinearMap j₀
  let T : suAlgebra n →L[ℝ] (Fin g × Fin 2 → suAlgebra n) :=
    LinearMap.toContinuousLinearMap (orbitMap a)
  let Λ : (Fin g × Fin 2 → suAlgebra n) →L[ℝ] (Fin g × Fin 2 → suAlgebra n) :=
    ContinuousLinearMap.id ℝ _ - T ∘L j
  have hΛ : ∀ u, orbitMap a (j u) + Λ u = u := fun u => add_sub_cancel _ _
  obtain ⟨ψ, hψ, hψ1, hψ2⟩ := exists_conjInverse (a := a) (j := j) (Λ := Λ) (by
    rw [show (fun p => orbitMap a (j p) + Λ p) = id from funext hΛ]
    exact Function.bijective_id)
  refine ⟨fun b => (j (ψ b), Λ (ψ b)), ((j.prod Λ).isBigO_comp ψ _).trans hψ,
    hψ1.mono fun b hb => ⟨hj _, hb⟩, ?_⟩
  have h1 : Tendsto (fun p : suAlgebra n × (Fin g × Fin 2 → suAlgebra n) => T p.1 + p.2)
      (𝓝 0) (𝓝 0) := ((T.continuous.comp continuous_fst).add continuous_snd).tendsto' _ _ (by simp)
  filter_upwards [h1.eventually hψ2] with p hp h2 h3
  have h4 : j (T p.1 + p.2) = p.1 := hj' _ h2 _ h3
  have h5 : Λ (T p.1 + p.2) = p.2 := by
    show T p.1 + p.2 - T (j (T p.1 + p.2)) = p.2
    rw [h4, add_sub_cancel_left]
  rw [h4, h5] at hp
  rw [hp, h4, h5]

/-- **The family of the slice**: over every small harmonic velocity there is one small coclosed
velocity at which the logarithm `R` of the relator is in the infinitesimal stabiliser. -/
theorem exists_sliceFamily (hT : ∀ X, relatorMap a (orbitMap a X) = 0)
    {R : (Fin g × Fin 2 → suAlgebra n) → suAlgebra n} (hR0 : R 0 = 0)
    (hRs : ∀ᶠ u in 𝓝 0, ContDiffAt ℝ ∞ R u) (hRd : ∀ u, fderiv ℝ R 0 u = relatorMap a u)
    {q : (Fin g × Fin 2 → suAlgebra n) →L[ℝ] Harmonic a} (hq : ∀ w, q (Harmonic.incl a w) = w) :
    ∃ σ : Harmonic a → Fin g × Fin 2 → suAlgebra n,
      σ 0 = 0 ∧ HasFDerivAt σ (Harmonic.incl a) 0 ∧
      (∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ σ w ∧ σ w ∈ coclosed a ∧ q (σ w) = w ∧
        orbitMap a (R (σ w)) = 0) ∧
      ∀ᶠ u in 𝓝 0, u ∈ coclosed a → orbitMap a (R u) = 0 → σ (q u) = u := by
  refine exists_implicit hq (fun w => (mem_harmonic_iff.1 w.2).2)
    (W := LinearMap.ker (orbitMap a)) hR0 hRs (fun w => (hRd _).trans w.2.1)
    (fun u hu hqu h => ?_) fun Y => ?_
  · rw [hRd] at h
    have h1 : relatorMap a u = 0 := Submodule.disjoint_def.1 (isCompl_transverse a).disjoint _ h
      (range_relatorMap a ▸ ⟨u, rfl⟩)
    exact congrArg (Harmonic.incl a) ((hq ⟨u, mem_harmonic_iff.2 ⟨h1, hu⟩⟩).symm.trans hqu)
  · obtain ⟨Y, Z, hY, hZ, rfl⟩ :=
      Submodule.codisjoint_iff_exists_add_eq.1 (isCompl_transverse a).codisjoint Y
    rw [← range_relatorMap] at hZ
    obtain ⟨u, rfl⟩ := hZ
    obtain ⟨_, u, ⟨X, rfl⟩, hu, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1
      (isCompl_velocityForm (LinearMap.range (orbitMap a))).codisjoint u
    exact ⟨u, hu, by rwa [hRd, map_add, hT, zero_add, add_sub_cancel_right]⟩

/-- The family of the slice is equivariant. -/
theorem eventually_equivariant {R : (Fin g × Fin 2 → suAlgebra n) → suAlgebra n}
    (hRk : ∀ᶠ u in 𝓝 0, ∀ k ∈ stabiliser a, R (fun x => suAd n k (u x)) = suAd n k (R u))
    {q : (Fin g × Fin 2 → suAlgebra n) → Harmonic a}
    (hqk : ∀ (k : stabiliser a) u, q (fun x => suAd n k.1 (u x)) = harmonicAd k (q u))
    {σ : Harmonic a → Fin g × Fin 2 → suAlgebra n} (hσt : Tendsto σ (𝓝 0) (𝓝 0))
    (hσ : ∀ᶠ w in 𝓝 0, σ w ∈ coclosed a ∧ q (σ w) = w ∧ orbitMap a (R (σ w)) = 0)
    (hσu : ∀ᶠ u in 𝓝 0, u ∈ coclosed a → orbitMap a (R u) = 0 → σ (q u) = u) :
    ∀ᶠ w in 𝓝 0, ∀ k : stabiliser a, (σ (harmonicAd k w) = fun x => suAd n k.1 (σ w x)) ∧
      R (σ (harmonicAd k w)) = suAd n k.1 (R (σ w)) := by
  have h : ∀ᶠ u in 𝓝 (0 : Fin g × Fin 2 → suAlgebra n), ∀ k : specialUnitaryGroup (Fin n) ℂ,
      (fun x => suAd n k (u x)) ∈ coclosed a → orbitMap a (R fun x => suAd n k (u x)) = 0 →
        σ (q fun x => suAd n k (u x)) = fun x => suAd n k (u x) :=
    eventually_forall_of_norm_eq (φ := fun (k : specialUnitaryGroup (Fin n) ℂ)
      (u : Fin g × Fin 2 → suAlgebra n) x => suAd n k (u x)) norm_suAd_pi hσu
  filter_upwards [hσ, hσt.eventually hRk, hσt.eventually h] with w h1 h2 h3 k
  have h4 := h3 k.1 (suAd_mem_coclosed k.2 h1.1) (by
    rw [h2 k.1 k.2, orbitMap_suAd k.2, h1.2.2]
    exact funext fun x => map_zero _)
  rw [hqk, h1.2.1] at h4
  exact ⟨h4, by rw [h4, h2 k.1 k.2]⟩

attribute [local instance] compactSpace_su isTopologicalGroup_su

/-- A matrix near one of the stabiliser is a member of the stabiliser times the exponential of a
small transverse element. -/
theorem eventually_exists_mul {k : specialUnitaryGroup (Fin n) ℂ} (hk : k ∈ stabiliser a)
    {N : Set (suAlgebra n)} (hN : N ∈ 𝓝 0) :
    ∀ᶠ l in 𝓝 k, ∃ X ∈ N, X ∈ transverse a ∧ ∃ h ∈ stabiliser a, l = suExp X * h := by
  let i : suAlgebra n →L[ℝ] suAlgebra n := LinearMap.toContinuousLinearMap
    ((transverse a).projection _ (isCompl_transverse a).symm)
  have hi : ∀ X, i X ∈ transverse a := fun X => Submodule.projection_apply_mem _ _
  have hi' : ∀ X, orbitMap a (X - i X) = 0 := fun X =>
    (Submodule.projection_apply_eq_zero_iff (isCompl_transverse a).symm).1 (by
      rw [map_sub, sub_eq_zero]
      exact (Submodule.projection_apply_of_mem_left _ (hi X)).symm)
  have h1 := exists_suExp_mul (j := i) (j' := ContinuousLinearMap.id ℝ _ - i)
    (by
      convert Function.bijective_id with X
      exact add_sub_cancel _ _) (i.continuous.tendsto' 0 0 (map_zero i) hN)
  filter_upwards [((continuous_mul_const k⁻¹).tendsto' _ _ (mul_inv_cancel k)).eventually h1]
    with l ⟨X, hX, hl⟩
  refine ⟨i X, hX, hi X, _, mul_mem (suExp_mem_stabiliser (hi' X)) hk, ?_⟩
  rw [← mul_assoc]
  exact mul_inv_eq_iff_eq_mul.1 hl

/-- Small members of an equivariant family of coclosed velocities move a tuple to conjugate ones
only by the stabiliser. -/
theorem eventually_eq_of_conj {σ : Harmonic a → Fin g × Fin 2 → suAlgebra n}
    (hσt : Tendsto σ (𝓝 0) (𝓝 0)) {q : (Fin g × Fin 2 → suAlgebra n) → Harmonic a}
    (hσ : ∀ᶠ w in 𝓝 0, σ w ∈ coclosed a ∧ q (σ w) = w)
    (hσk : ∀ᶠ w in 𝓝 0, ∀ k : stabiliser a, σ (harmonicAd k w) = fun x => suAd n k.1 (σ w x)) :
    ∀ᶠ p in 𝓝 (0 : Harmonic a) ×ˢ 𝓝 (0 : Harmonic a), ∀ k,
      conjTuple k (moved a (σ p.1)) = moved a (σ p.2) →
        ∃ hk : k ∈ stabiliser a, p.2 = harmonicAd ⟨k, hk⟩ p.1 := by
  obtain ⟨ψ, -, -, hψ⟩ := exists_conj_moved a
  rw [nhds_prod_eq, eventually_prod_iff] at hψ
  obtain ⟨pa, hpa, pb, hpb, hψ⟩ := hψ
  replace hψ : ∀ X, pa X → ∀ u, pb u → X ∈ transverse a → u ∈ coclosed a →
      ψ (conjTuple (suExp X) (moved a u)) = (X, u) := fun X hX u hu => hψ hX hu
  rw [← nhds_prod_eq]
  refine (isCompact_univ.eventually_forall_of_forall_eventually fun k _ => ?_).mono
    fun p hp k => hp k (Set.mem_univ k)
  have h1 : Tendsto (fun z : (Harmonic a × Harmonic a) × specialUnitaryGroup (Fin n) ℂ => z.1.1)
      (𝓝 ((0, 0), k)) (𝓝 0) := (continuous_fst.comp continuous_fst).tendsto _
  have h2 : Tendsto (fun z : (Harmonic a × Harmonic a) × specialUnitaryGroup (Fin n) ℂ => z.1.2)
      (𝓝 ((0, 0), k)) (𝓝 0) := (continuous_snd.comp continuous_fst).tendsto _
  by_cases hk : k ∈ stabiliser a
  · have h5 : ∀ᶠ w in 𝓝 0, pb (σ w) ∧ σ w ∈ coclosed a ∧ q (σ w) = w := (hσt.eventually hpb).and hσ
    have h6 : ∀ᶠ w in 𝓝 (0 : Harmonic a), ∀ l : stabiliser a, pb (σ (harmonicAd l w)) ∧
        σ (harmonicAd l w) ∈ coclosed a ∧ q (σ (harmonicAd l w)) = harmonicAd l w :=
      eventually_forall_of_norm_eq (φ := fun l w => harmonicAd l w)
        (fun l w => (harmonicAd l).norm_map w) h5
    filter_upwards [(continuous_snd.tendsto ((0, 0), k)).eventually (eventually_exists_mul hk hpa),
      h1.eventually h6, h2.eventually h5, h1.eventually hσk]
      with z ⟨X, hX, hX', l, hl, hz⟩ h6 h7 h8 hc
    have h10 := hψ X hX _ (h6 ⟨l, hl⟩).1 hX' (h6 ⟨l, hl⟩).2.1
    have h11 := hψ 0 hpa.self_of_nhds _ h7.1 (transverse a).zero_mem h7.2.1
    rw [suExp_zero, conjTuple_one, ← hc, hz, conjTuple_mul, ← moved_suAd ⟨l, hl⟩, ← h8, h10,
      Prod.mk.injEq] at h11
    rw [h11.1, suExp_zero, one_mul] at hz
    subst hz
    exact ⟨hl, by rw [← (h6 _).2.2, h11.2, h7.2.2]⟩
  · have h3 : Tendsto (moved a) (𝓝 0) (𝓝 a) := isInducing_values.tendsto_nhds_iff.2
      (tendsto_pi_nhds.2 fun x => (contDiff_moved a x).continuous.tendsto' 0 _ (by simp [values]))
    have h4 := h3.comp hσt
    have h5 := (continuous_conjTuple.tendsto (k, a)).comp
      ((continuous_snd.tendsto ((0, 0), k)).prodMk_nhds (h4.comp h1))
    filter_upwards [(h5.prodMk_nhds (h4.comp h2)).eventually
      (isClosed_diagonal.isOpen_compl.mem_nhds hk)] with z hz hc using absurd hc hz

/-- **Every tuple with a central value at the relator has a slice.** -/
theorem exists_isSlice {a : Tuple g n} {z : ℂ}
    (hz : (FreeGroup.lift a (FreeGroup.mk (surfaceWord g))).1 = z • 1) :
    ∃ σ m, IsSlice a σ m := by
  obtain ⟨R, hRs, hRd, hRr, hR0, hRk⟩ := exists_relatorLog hz
  obtain ⟨q₀, hq, hqk⟩ := exists_harmonicProj a
  obtain ⟨ψ, hψ, hψ1, -⟩ := exists_conj_moved a
  let q : (Fin g × Fin 2 → suAlgebra n) →L[ℝ] Harmonic a := LinearMap.toContinuousLinearMap q₀
  set r : FreeGroup (Fin g × Fin 2) := FreeGroup.mk (surfaceWord g)
  have hzA : ∀ A : Matrix (Fin n) (Fin n) ℂ,
      (FreeGroup.lift a r).1 * A = A * (FreeGroup.lift a r).1 := fun A => by
    rw [hz, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  have hR00 : R 0 = 0 := hR0 0 (by rw [moved_zero])
  obtain ⟨σ, hσ0, hσd, hσ, hσu⟩ := exists_sliceFamily (q := q) (relatorMap_orbitMap fun X =>
    Subtype.ext (by rw [coe_suAd, hzA, mul_assoc, su_mul_star, mul_one])) hR00 hRs hRd hq
  have hσt : Tendsto σ (𝓝 0) (𝓝 0) := by
    have h := hσd.continuousAt.tendsto
    rwa [hσ0] at h
  have hσk := eventually_equivariant hRk hqk hσt (hσ.mono fun w h => h.2) hσu
  refine ⟨σ, fun w => R (σ w), hσ0, (congrArg R hσ0).trans hR00, hσd, ?_, ?_, hσk, ?_, ?_⟩
  · filter_upwards [hσ, hσt.eventually hRs] with w h1 h2
    exact ⟨h1.1, h2.comp w h1.1⟩
  · filter_upwards [hσ, hσt.eventually hRr] with w h1 h2
    exact ⟨h1.2.2.2, h2⟩
  · refine ⟨fun b => ((ψ b).1, q (ψ b).2), (((ContinuousLinearMap.id ℝ _).prodMap q).isBigO_comp
      ψ _).trans hψ, ?_⟩
    have h0 : Tendsto (fun b => (ψ b).2) (𝓝 a) (𝓝 0) := (continuous_snd.tendsto' 0 0 rfl).comp
      (hψ.trans_tendsto ((continuous_values.sub continuous_const).tendsto' _ _ (sub_self _)))
    filter_upwards [hψ1, h0.eventually hσu] with b h1 h2 hb
    have h4 := congrArg (conjTuple (suExp (ψ b).1)⁻¹) h1.2
    rw [← conjTuple_mul, inv_mul_cancel, conjTuple_one] at h4
    show conjTuple (suExp (ψ b).1) (moved a (σ (q (ψ b).2))) = b
    rw [h2 h1.1 (by
      rw [hR0 _ (by
        rw [h4, lift_conjTuple, hb, mul_inv_eq_iff_eq_mul]
        exact Subtype.ext (hzA _).symm), map_zero]), h1.2]
  · exact eventually_eq_of_conj hσt (hσ.mono fun w h => ⟨h.2.1, h.2.2.1⟩)
      (hσk.mono fun w h k => (h k).1)

end LaszloCone

end
