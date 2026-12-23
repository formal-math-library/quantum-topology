/-
Unit functions on a four-manifold with torus ends which change their sign by a character.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.UnitExtension

/-!
# Functions which change their sign

Let a finite group act on a connected four-manifold with torus ends.  For every character of the
group with values `±1` there is a function with values in the unit quaternions which changes its
sign by the character: a function in general position has isolated zeros, and these can be moved out
along the ends.

## Main definitions

* `FurtherProofs.PropertyP.IsSigned ε v`: the function `v` changes its sign by the character `ε`.

## Main results

* `FurtherProofs.PropertyP.IsTwist.exists_isSigned_isRegularAt`: general position.
* `FurtherProofs.PropertyP.IsTorusTime.exists_stop`: a map which stops the time on the ends.
* `FurtherProofs.PropertyP.IsEndSystem.exists_isSigned_unit`: the unit functions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [Finite G]
  [MulAction G M] {q : G → ℍ[ℝ]}

/-- The function `v` changes its sign by the character `ε`. -/
def IsSigned {V : Type*} [SMul ℝ V] (ε : G →* ℤˣ) (v : M → V) : Prop :=
  ∀ (g : G) x, v (g • x) = ((ε g : ℤ) : ℝ) • v x

theorem coe_mul_coe_units (s : ℤˣ) : ((s : ℤ) : ℝ) * ((s : ℤ) : ℝ) = 1 := by
  exact_mod_cast Int.units_coe_mul_self s

/-- A smooth function which is one near a point and changes its sign by a character. -/
theorem IsTwist.exists_isSigned (h : IsTwist e q) (ε : G →* ℤˣ) (x₀ : M) :
    ∃ σ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ σ ∧ IsSigned ε σ ∧ ∀ᶠ x in 𝓝 x₀, σ x = 1 := by
  cases nonempty_fintype G
  obtain ⟨V, -, hVo, hxV, hV⟩ := exists_disjoint_translates h (x := x₀) univ_mem
  obtain ⟨β, -, hβV⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.1
    (hVo.mem_nhds hxV)
  refine ⟨fun x => ∑ g : G, ((ε g : ℤ) : ℝ) * β (g • x), ContMDiff.sum fun g _ =>
    contMDiff_const.mul (β.contMDiff.comp (h.contMDiff_smul g)), fun k x => ?_, ?_⟩
  · simp only [smul_eq_mul, Finset.mul_sum, ← mul_smul]
    refine Fintype.sum_equiv (Equiv.mulRight k) _ _ fun g => ?_
    rw [Equiv.coe_mulRight, map_mul, Units.val_mul, Int.cast_mul]
    linear_combination (- ((ε g : ℤ) : ℝ) * β ((g * k) • x)) * coe_mul_coe_units (ε k)
  · filter_upwards [β.eventuallyEq_one, hVo.mem_nhds hxV] with x hx hxV
    rw [Finset.sum_eq_single 1 (fun g _ hg => ?_) fun h1 => (h1 (Finset.mem_univ _)).elim]
    · simpa using hx
    · rw [image_eq_zero_of_notMem_tsupport fun h1 => hg (hV g x hxV (hβV h1)), mul_zero]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- A point is no degenerate zero of a function if it is none of a multiple. -/
theorem IsRegularAt.of_smul {v : M → ℍ[ℝ]} {x : M} {c : ℝ}
    (hv : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) v x) (h : IsRegularAt I (fun x => c • v x) x) :
    IsRegularAt I v x := fun h0 => by
  have h1 : Function.Injective (mfderiv I 𝓘(ℝ, ℍ[ℝ]) (fun x => c • v x) x) := h (by simp [h0])
  have h2 : mfderiv I 𝓘(ℝ, ℍ[ℝ]) (fun x => c • v x) x = c • mfderiv I 𝓘(ℝ, ℍ[ℝ]) v x :=
    const_smul_mfderiv hv c
  intro a b hab
  refine h1 ?_
  rw [h2]
  exact congrArg (c • ·) hab

variable [I.Boundaryless]

/-- **Functions which change their sign get non-degenerate zeros near an orbit.** -/
theorem IsTwist.exists_isSigned_isRegularAt_near (h : IsTwist e q) (hE : finrank ℝ E = 4)
    (ε : G →* ℤˣ) (x₀ : M) :
    ∃ N ∈ 𝓝 x₀, ∀ v : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v → IsSigned ε v →
      ∃ w : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w ∧ IsSigned ε w ∧
        (∀ x ∈ N, IsRegularAt I w x) ∧ ∀ x, IsRegularAt I v x → IsRegularAt I w x := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨σ, hσ, hσε, hσ1⟩ := h.exists_isSigned ε x₀
  obtain ⟨O, hO, hOc, hOσ⟩ := exists_mem_nhds_isClosed_subset (eventually_eventually_nhds.2 hσ1)
  have ht : IsTwist e fun _ : G => (1 : ℍ[ℝ]) := ⟨h.contMDiff_smul, h.eq_one_of_smul_eq,
    h.mfderiv_smul, fun _ => norm_one, fun _ _ => Or.inl (one_mul 1).symm⟩
  obtain ⟨N, hN, hN'⟩ := ht.exists_isRegularAt_near (S := ⊤)
    (by rw [finrank_top, Quaternion.finrank_eq_four, hE]) (fun _ _ _ => Submodule.mem_top) hO
  refine ⟨N ∩ O, inter_mem hN hO, fun v hv hvε => ?_⟩
  have h0 (g : G) (x : M) : σ (g • x) • v (g • x) = σ x • v x := by
    rw [hσε, hvε, smul_eq_mul, smul_smul, mul_right_comm, coe_mul_coe_units, one_mul]
  obtain ⟨w, hw, hwG, -, hwO, hwN, hwv⟩ := hN' (fun x => σ x • v x) (hσ.smul hv) fun g x => by
    simp only [h0, one_mul, inv_one, mul_one]
  -- near the orbit of `O` the function `σ` is a sign
  have h1 (x : M) (g : G) (hx : g • x ∈ O) : ∀ᶠ y in 𝓝 x, σ y = ((ε g : ℤ) : ℝ) := by
    filter_upwards [(h.contMDiff_smul g).continuous.continuousAt.eventually (hOσ hx)] with y hy
    rw [hσε, smul_eq_mul] at hy
    rw [← mul_one ((ε g : ℤ) : ℝ), ← hy, ← mul_assoc, coe_mul_coe_units, one_mul]
  have hW : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => v x + σ x • (w x - σ x • v x) :=
    hv.add (hσ.smul (hw.sub (hσ.smul hv)))
  have h2 (x : M) (g : G) (hx : g • x ∈ O) (hx' : IsRegularAt I w x) :
      IsRegularAt I (fun x => v x + σ x • (w x - σ x • v x)) x := by
    refine IsRegularAt.of_smul (c := ((ε g : ℤ) : ℝ)) ((hW x).mdifferentiableAt (by simp))
      (hx'.congr ?_)
    filter_upwards [h1 x g hx] with y hy
    simp only [hy, smul_add, smul_sub, smul_smul, coe_mul_coe_units, one_smul]
    abel
  refine ⟨_, hW, fun g x => ?_, fun x hx => h2 x 1 (by simpa using hx.2) (hwN x hx.1),
    fun x hx => ?_⟩
  · have h3 := hwG g x
    rw [one_mul, inv_one, mul_one] at h3
    dsimp only
    rw [h0, h3, hσε, hvε, smul_eq_mul, smul_add, smul_smul]
  · by_cases h3 : ∃ g : G, g • x ∈ O
    · obtain ⟨g, hg⟩ := h3
      refine h2 x g hg (hwv x (IsRegularAt.of_smul (c := ((ε g : ℤ) : ℝ))
        (((hσ.smul hv) x).mdifferentiableAt (by simp)) (hx.congr ?_)))
      filter_upwards [h1 x g hg] with y hy
      simp only [hy, smul_smul, coe_mul_coe_units, one_smul]
    · refine hx.congr ?_
      have h4 : ∀ᶠ y in 𝓝 x, ∀ g : G, g • y ∉ O := eventually_all.2 fun g =>
        (h.contMDiff_smul g).continuous.continuousAt.eventually
          (hOc.isOpen_compl.mem_nhds fun h4 => h3 ⟨g, h4⟩)
      filter_upwards [h4] with y hy
      rw [hwO y hy, sub_self, smul_zero, add_zero]

/-- **General position on a compact set** for functions which change their sign. -/
theorem IsTwist.exists_isSigned_isRegularAt (h : IsTwist e q) (hE : finrank ℝ E = 4) (ε : G →* ℤˣ)
    {K : Set M} (hK : IsCompact K) :
    ∃ w : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w ∧ IsSigned ε w ∧ ∀ x ∈ K, IsRegularAt I w x := by
  have key : ∀ v : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v → IsSigned ε v →
      ∃ w : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w ∧ IsSigned ε w ∧
        (∀ x ∈ K, IsRegularAt I w x) ∧ ∀ x, IsRegularAt I v x → IsRegularAt I w x := by
    refine hK.induction_on (fun v hv hvε => ⟨v, hv, hvε, by simp, fun _ => id⟩)
      (fun s t hst ht v hv hvε => ?_) (fun s t hs ht v hv hvε => ?_) fun x _ => ?_
    · obtain ⟨w, h1, h2, h3, h4⟩ := ht v hv hvε
      exact ⟨w, h1, h2, fun x hx => h3 x (hst hx), h4⟩
    · obtain ⟨w, h1, h2, h3, h4⟩ := hs v hv hvε
      obtain ⟨w', h1', h2', h3', h4'⟩ := ht w h1 h2
      exact ⟨w', h1', h2', fun x hx => hx.elim (fun hx => h4' x (h3 x hx)) (h3' x),
        fun x hx => h4' x (h4 x hx)⟩
    · obtain ⟨N, hN, h1⟩ := h.exists_isSigned_isRegularAt_near hE ε x
      exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, h1⟩
  obtain ⟨w, h1, h2, h3, -⟩ := key 0 contMDiff_const fun g x => by simp
  exact ⟨w, h1, h2, h3⟩

omit [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
/-- There are finitely many non-degenerate zeros in a compact set. -/
theorem finite_setOf_mem_eq_zero {v : M → ℍ[ℝ]} (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v) {K : Set M}
    (hK : IsCompact K) (hr : ∀ x ∈ K, IsRegularAt I v x) : {x | x ∈ K ∧ v x = 0}.Finite := by
  refine hK.induction_on (p := fun s => {x | x ∈ s ∧ v x = 0}.Finite) (by simp)
    (fun s t hst ht => ht.subset fun x hx => ⟨hst hx.1, hx.2⟩)
    (fun s t hs ht => (hs.union ht).subset fun x hx =>
      hx.1.imp (fun h => ⟨h, hx.2⟩) fun h => ⟨h, hx.2⟩) fun x hx => ?_
  suffices h : ∀ᶠ z in 𝓝 x, v z = 0 → z = x from
    ⟨_, mem_nhdsWithin_of_mem_nhds h, (finite_singleton x).subset fun z hz => hz.1 hz.2⟩
  by_cases h0 : v x = 0
  · let L : E →L[ℝ] ℍ[ℝ] := mfderiv I 𝓘(ℝ, ℍ[ℝ]) v x
    have h1 : HasFDerivWithinAt (writtenInExtChartAt I 𝓘(ℝ, ℍ[ℝ]) x v) L (range I)
      (extChartAt I x x) := ((hv x).mdifferentiableAt (by simp)).hasMFDerivAt.2
    have h2 := eventually_nhdsWithin_iff.1 (h1.eventually_ne (c := 0)
      ((L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 (hr x hx h0))).imp
        fun C hC => hC.2))
    filter_upwards [(continuousAt_extChartAt (I := I) x).eventually h2,
      extChartAt_source_mem_nhds (I := I) x] with z h3 h4 hz
    by_contra hzx
    refine h3 ⟨⟨_, rfl⟩, fun h5 => hzx ((extChartAt I x).injOn h4 (mem_extChartAt_source x) h5)⟩ ?_
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.comp_apply, id_eq, (extChartAt I x).left_inv h4, hz]
  · filter_upwards [hv.continuous.continuousAt.eventually_ne h0] with z hz h1 using (hz h1).elim

omit [T2Space M] [Finite G] [I.Boundaryless] in
/-- **The time is stopped on the ends** by a smooth map which commutes with the group. -/
theorem IsTorusTime.exists_stop {κ : Type*} {τ : M → ℝ} {Φ : κ → TorusEnd e G} (h : IsTorusTime τ Φ)
    (he : IsLocalFrameOn I E ∞ e univ) {c : ℝ} (hc : 1 ≤ c) :
    ∃ σ : M → M, ContMDiff I I ∞ σ ∧ (∀ (g : G) x, σ (g • x) = g • σ x) ∧
      (∀ x, τ x < c + 1 → σ x = x) ∧ (∀ x, τ (σ x) < c + 2) ∧
      ∀ k t t' y, c + 2 < t → c + 2 < t' → σ ((Φ k).toFun (t, y)) = σ ((Φ k).toFun (t', y)) := by
  have hs (t : ℝ) (ht : 0 < t) : 0 < stopTime c t ∧ stopTime c t < c + 2 := by
    rcases le_or_gt t (c + 1) with h1 | h1
    · rw [stopTime_of_le h1]
      exact ⟨ht, by linarith⟩
    · have h2 := mapsTo_stopTime c (show c - 1 < t by linarith)
      exact ⟨by linarith [h2.1], h2.2⟩
  have h0 (x : M) : ∃ z, (0 < τ x → ∃ k y, (Φ k).toFun (τ x, y) = x ∧
      z = (Φ k).toFun (stopTime c (τ x), y)) ∧ (¬0 < τ x → z = x) := by
    by_cases hx : 0 < τ x
    · obtain ⟨k, y, hy⟩ := h.exists_eq x hx
      exact ⟨_, fun _ => ⟨k, y, hy, rfl⟩, fun h1 => (h1 hx).elim⟩
    · exact ⟨x, fun h1 => (hx h1).elim, fun _ => rfl⟩
  choose σ hσ1 hσ2 using h0
  have hσ (l : κ) (t : ℝ) (z : Fin 3 → ℝ) (ht : 0 < t) :
      σ ((Φ l).toFun (t, z)) = (Φ l).toFun (stopTime c t, z) := by
    have h1 := h.height l t z ht
    obtain ⟨k, y, h2, h3⟩ := hσ1 ((Φ l).toFun (t, z)) (by rwa [h1])
    rw [h1] at h2 h3
    obtain rfl := h.disjoint _ _ _ _ _ ht h2
    exact h3.trans (((Φ k).toFun_eq_iff _ _ _ _ (hs t ht).1 (hs t ht).1).2
      ⟨rfl, (((Φ k).toFun_eq_iff _ _ _ _ ht ht).1 h2).2⟩)
  have hσ0 (x : M) (hx : τ x < c + 1) : σ x = x := by
    by_cases h1 : 0 < τ x
    · obtain ⟨l, z, hz⟩ := h.exists_eq x h1
      conv_lhs => rw [← hz]
      rw [hσ l _ z h1, stopTime_of_le hx.le, hz]
    · exact hσ2 x h1
  refine ⟨σ, fun x => ?_, fun g x => ?_, hσ0, fun x => ?_, fun l t t' z ht ht' => ?_⟩
  · by_cases h1 : 0 < τ x
    · obtain ⟨l, z, hz⟩ := h.exists_eq x h1
      have hS : IsOpen {p : ℝ × (Fin 3 → ℝ) | 0 < p.1} := isOpen_lt continuous_const continuous_fst
      have hΦ := fun p (hp : 0 < p.1) => (Φ l).isLocalDiffeomorphAt he (p := p) hp
      obtain ⟨f, hf, -, hf'⟩ := exists_descend hS hΦ (K := I)
        (F := fun p => (Φ l).toFun (stopTime c p.1, p.2)) ((Φ l).contMDiffOn_toFun.comp
          (((contDiff_stopTime c).comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn
            fun p hp => (hs p.1 hp).1) (fun p hp p' hp' h1 => by
          rw [← hσ l _ _ hp, ← hσ l _ _ hp', h1]) id
      rw [← hz]
      refine (hf' (τ x, z) h1).congr_of_eventuallyEq ?_
      filter_upwards [image_mem_nhds hS hΦ (p := (τ x, z)) h1]
      rintro _ ⟨p, hp, rfl⟩
      exact (hσ l p.1 p.2 hp).trans (hf p hp).symm
    · refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [h.contMDiff.continuous.continuousAt.eventually_lt_const
        (show τ x < c + 1 by linarith)] using hσ0
  · by_cases h1 : 0 < τ x
    · obtain ⟨l, z, hz⟩ := h.exists_eq x h1
      rw [← hz, (Φ l).smul_toFun g _ _ h1, hσ l _ _ h1, hσ l _ _ h1,
        (Φ l).smul_toFun g _ _ (hs _ h1).1]
    · rw [hσ2 x h1, hσ2 _ (by rwa [h.smul])]
  · by_cases h1 : 0 < τ x
    · obtain ⟨l, z, hz⟩ := h.exists_eq x h1
      rw [← hz, hσ l _ _ h1, h.height l _ _ (hs _ h1).1]
      exact (hs _ h1).2
    · rw [hσ0 x (by linarith)]
      linarith
  · have h1 (t : ℝ) (ht : c + 2 < t) : stopTime c t = c + 1 := by
      rw [stopTime, Real.smoothTransition.one_of_one_le (by linarith)]
      ring
    rw [hσ l t z (by linarith), hσ l t' z (by linarith), h1 t ht, h1 t' ht']

/-- **Unit functions which change their sign by a given character** exist on every connected
manifold with torus ends, and do not depend on the time far out. -/
theorem IsEndSystem.exists_isSigned_unit {κ : Type*} [Nonempty κ] {τ : M → ℝ}
    {Φ : κ → TorusEnd e G} (h : IsEndSystem τ Φ) (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (hE : finrank ℝ E = 4) (hc : ∀ U : Set M, IsClopen U →
      (∀ (g : G), ∀ x ∈ U, g • x ∈ U) → U.Nonempty → U = univ) (ε : G →* ℤˣ) :
    ∃ (u : M → ℍ[ℝ]) (r : ℝ), ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u ∧ (∀ x, ‖u x‖ = 1) ∧ IsSigned ε u ∧
      ∀ k t t' y, r < t → r < t' → u ((Φ k).toFun (t, y)) = u ((Φ k).toFun (t', y)) := by
  have hτ : Continuous τ := h.contMDiff.continuous
  have hg (g : G) : Continuous fun x : M => g • x := (ht.contMDiff_smul g).continuous
  obtain ⟨w, hw, hwε, hwr⟩ := ht.exists_isSigned_isRegularAt hE ε (h.isCompact_le 5)
  -- the zeros in a compact part are moved far out on the ends
  have hS : {x | τ x < 5 ∧ w x = 0}.Finite :=
    (finite_setOf_mem_eq_zero hw (h.isCompact_le 5) hwr).subset fun x hx => ⟨hx.1.le, hx.2⟩
  obtain ⟨Ψ, hΨ, hΨW, hΨS⟩ := ht.exists_isOrbitMotion_forall_mem_of_subset (by omega)
    (O := {x | 3 < τ x}) (W := {x | τ x < 5}) (isOpen_lt continuous_const hτ)
    (fun g x hx => by simpa [h.smul] using hx) hS
    (fun g x hx => ⟨by simpa [h.smul] using hx.1, by rw [hwε, hx.2, smul_zero]⟩) fun x hx => by
      have : LocallyConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyConnectedSpace
      have := ChartedSpace.locallyConnectedSpace H M
      have hW : IsOpen {x | τ x < 5} := isOpen_lt hτ continuous_const
      refine ⟨_, connectedComponentIn_subset _ x, hW.connectedComponentIn,
        isPreconnected_connectedComponentIn, mem_connectedComponentIn hx.1, ?_⟩
      by_contra! h1
      set U := connectedComponentIn {x | τ x < 5} x
      have hxU : x ∈ U := mem_connectedComponentIn hx.1
      have h2 : ∀ y ∈ U, τ y ≤ 3 := fun y hy => by simpa using h1 y hy 1
      have h3 : IsClosed U := by
        have h3 : closure U ⊆ {x | τ x ≤ 3} := closure_minimal h2 (isClosed_le hτ continuous_const)
        refine isClosed_of_closure_subset
          (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
            (subset_closure hxU) fun y hy => ?_)
        have h4 : τ y ≤ 3 := h3 hy
        show τ y < 5
        linarith
      have h4 := hc (⋃ g : G, (fun y => g • y) ⁻¹' U) ⟨isClosed_iUnion_of_finite fun g =>
        h3.preimage (hg g), isOpen_iUnion fun g => hW.connectedComponentIn.preimage (hg g)⟩
        (fun g y hy => by
          obtain ⟨k, hk⟩ := mem_iUnion.1 hy
          exact mem_iUnion.2 ⟨k * g⁻¹, by simpa [mul_smul] using hk⟩)
        ⟨x, mem_iUnion.2 ⟨1, by simpa using hxU⟩⟩
      obtain ⟨k⟩ := ‹Nonempty κ›
      obtain ⟨g, hg'⟩ := mem_iUnion.1 (h4.ge (mem_univ ((Φ k).toFun (4, 0))))
      have h5 := h2 _ hg'
      rw [h.smul, h.height k _ _ (by norm_num)] at h5
      norm_num at h5
  have hne (x : M) (hx : τ x < 3) : w (Ψ.symm x) ≠ 0 := fun h0 => by
    by_cases h1 : τ (Ψ.symm x) < 5
    · obtain ⟨g, hg⟩ := hΨS _ ⟨h1, h0⟩
      have hg : 3 < τ (g • Ψ (Ψ.symm x)) := hg
      rw [h.smul, Ψ.apply_symm_apply] at hg
      exact lt_asymm hx hg
    · have h2 := hΨW _ h1
      rw [Ψ.apply_symm_apply] at h2
      rw [← h2] at h1
      linarith
  -- the time is stopped before them
  obtain ⟨σ, hσ, hσG, -, hσt, hσk⟩ := h.exists_stop he le_rfl
  have hne' (x : M) : w (Ψ.symm (σ x)) ≠ 0 := hne _ (by linarith [hσt x])
  have hw' : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => w (Ψ.symm (σ x)) :=
    hw.comp (Ψ.symm.contMDiff.comp hσ)
  refine ⟨fun x => ‖w (Ψ.symm (σ x))‖⁻¹ • w (Ψ.symm (σ x)), 3, fun x => ?_, fun x => ?_,
    fun g x => ?_, fun k t t' y ht ht' => ?_⟩
  · exact ContMDiffAt.smul (((contDiffAt_norm ℝ (hne' x)).contMDiffAt.comp x (hw' x)).inv₀
      (norm_ne_zero_iff.2 (hne' x))) (hw' x)
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne' x))]
  · have h1 : |((ε g : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (ε g) with h | h <;> simp [h]
    simp only [hσG, hΨ.symm.apply_smul, hwε g, norm_smul, Real.norm_eq_abs, h1, one_mul]
    exact smul_comm _ _ _
  · simp only [hσk k t t' y (by linarith) (by linarith)]

end FurtherProofs.PropertyP
