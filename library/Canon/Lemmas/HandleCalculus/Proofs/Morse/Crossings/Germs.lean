/-
Germs of links changed in the source, in the target frame, and off circles near a crossing.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Joined
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Periodic
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Push

/-!
# Germs near a crossing

A family of maps of the source gives a family of germs; a linear change of the normal frames of
the fixed tubes keeps the relation of being joined; a family which is off the circles except at
one crossing is off them after a small change when it is so near the crossing.

## Main results

* `HandleCalculus.Cerf.isGermJoined_comp`, `IsGermJoined.of_frame`, `eventually_off_of_local`,
  `bijective_fderiv_coord`.
-/

noncomputable section

open Set Filter Metric Function Real
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {m k : ℕ} {τ : Fin k → ℝ × ℂ → N}

omit [IsManifold (𝓡 3) ∞ N] in
/-- The coordinates of a map with bijective differential have bijective derivative. -/
theorem bijective_fderiv_coord (hτ : IsTubes τ) {G : ℝ × ℂ → N} {Γ : ℝ × ℂ → ℝ × ℂ} {p : ℝ × ℂ}
    {a : Fin k} (hb : Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) G p))
    (hΓ : ContDiffAt ℝ ∞ Γ p) (hev : ∀ᶠ q in 𝓝 p, τ a (Γ q) = G q) :
    Bijective (fderiv ℝ Γ p) := by
  have hΓm : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) Γ p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (hΓ.differentiableAt (by simp)).mdifferentiableAt
  have he : G =ᶠ[𝓝 p] τ a ∘ Γ := hev.mono fun q hq => hq.symm
  rw [he.mfderiv_eq, mfderiv_comp p ((hτ.contMDiff a).mdifferentiable (by simp) _) hΓm] at hb
  have hb' := (Bijective.of_comp_iff' (hτ.mfderiv_bijective a (Γ p)) _).1 hb
  rw [← mfderiv_prod_eq_fderiv]
  exact hb'

section Frame

variable {T T' : Fin m → ℝ × ℂ → N}

/-- The frames of the fixed tubes changed by a turn of the circles and a linear change of the
normal planes. -/
def frame {X : Type*} (τ : Fin k → ℝ × ℂ → X) (t₀ : ℝ) (c : ℂ) (σ : ℂ → ℂ) (a : Fin k)
    (p : ℝ × ℂ) : X :=
  τ a (t₀ + p.1, c * σ p.2)

omit [IsManifold (𝓡 3) ∞ N] in
/-- A linear change of frames gives tubes. -/
theorem IsTubes.frame (hτ : IsTubes τ) (t₀ : ℝ) {c : ℂ} (hc : c ≠ 0) {σ : ℂ → ℂ}
    (hσ : σ = id ∨ σ = starRingEnd ℂ) : IsTubes (frame τ t₀ c σ) := by
  obtain ⟨L, hL⟩ : ∃ L : ℂ ≃L[ℝ] ℂ, ∀ z, L z = σ z := by
    rcases hσ with rfl | rfl
    · exact ⟨ContinuousLinearEquiv.refl ℝ ℂ, fun z => rfl⟩
    · exact ⟨Complex.conjCLE, fun z => rfl⟩
  have hinj : Injective fun z => c * L z := fun z w e => L.injective (mul_left_cancel₀ hc e)
  refine isTubes_comp (T := τ) (Ψ := fun _ p => (t₀ + p.1, c * σ p.2)) (S := univ) hτ.contMDiff
    hτ.periodic (fun i s w _ => hτ.mfderiv_bijective i (s, w))
    (fun i j s t w _ w' _ => hτ.injective i j s t w w') (fun _ => ?_) (fun _ t w => ?_)
    (fun _ p q e => ?_) (fun _ p => ?_) fun _ _ => mem_univ _
  · simp only [← hL]
    exact (contDiff_const.add contDiff_fst).prodMk
      (contDiff_const.mul (L.contDiff.comp contDiff_snd))
  · simp only [Prod.mk_add_mk, add_zero, add_assoc]
  · obtain ⟨h1, h2⟩ := Prod.mk.inj e
    exact Prod.ext (add_left_cancel h1) (hinj (by simpa only [hL] using h2))
  · have hd : HasFDerivAt (fun p : ℝ × ℂ => (t₀ + p.1, c * σ p.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          (c • ((L : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))) p := by
      simp only [← hL]
      exact ((hasFDerivAt_fst).const_add t₀).prodMk
        ((L.hasFDerivAt.comp p hasFDerivAt_snd).const_mul c)
    rw [hd.fderiv]
    refine ⟨fun v v' e => ?_, fun b => ⟨(b.1, L.symm (c⁻¹ * b.2)), by simp [hc]⟩⟩
    exact Prod.ext (congrArg Prod.fst e :) (hinj (congrArg Prod.snd e :))

omit [IsManifold (𝓡 3) ∞ N] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A change of frames keeps the circles. -/
theorem isOff_frame_iff {t₀ : ℝ} {c : ℂ} {σ : ℂ → ℂ} (hσ : σ = id ∨ σ = starRingEnd ℂ) :
    IsOff (frame τ t₀ c σ) T ↔ IsOff τ T := by
  have h0 : σ 0 = 0 := by rcases hσ with rfl | rfl <;> simp
  refine ⟨fun h i a p t e => h i a p (t - t₀) ?_, fun h i a p t e => h i a p (t₀ + t) ?_⟩
  · rw [e, frame, h0, mul_zero, add_sub_cancel]
  · rw [e, frame, h0, mul_zero]

omit [IsManifold (𝓡 3) ∞ N] in
/-- Links joined off the circles in changed frames are joined in the given ones. -/
theorem IsJoinedOff.of_frame {t₀ : ℝ} {c : ℂ} (hc : c ≠ 0) {σ : ℂ → ℂ}
    (hσ : σ = id ∨ σ = starRingEnd ℂ) (h : IsJoinedOff (frame τ t₀ c σ) T T') :
    IsJoinedOff τ T T' := by
  refine Relation.EqvGen.mono ?_ T T' h
  rintro A B ⟨hA, hB, hoA, hoB, hAB⟩
  refine ⟨hA, hB, (isOff_frame_iff hσ).1 hoA, (isOff_frame_iff hσ).1 hoB, hAB.imp ?_ ?_⟩
  · rintro ⟨H, h1, h2, h3, h4⟩
    exact ⟨H, h1, h2, fun u => (isOff_frame_iff hσ).1 (h3 u), h4⟩
  · rintro ⟨i, a, θ₀, ε, c', σ', hε, hε1, hc', hσ', hrest⟩
    refine ⟨i, a, t₀ + θ₀, ε, c * σ c', σ ∘ σ', hε, hε1, ?_, ?_, ?_⟩
    · exact mul_ne_zero hc (by rcases hσ with rfl | rfl <;> simpa using hc')
    · rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (funext fun z => Complex.conj_conj z)
    · have e : stripMap (frame τ t₀ c σ a) θ₀ ε c' σ' =
          stripMap (τ a) (t₀ + θ₀) ε (c * σ c') (σ ∘ σ') := funext fun p => by
        rcases hσ with rfl | rfl <;> simp [stripMap, frame, add_assoc, mul_assoc]
      rwa [e] at hrest

omit [IsManifold (𝓡 3) ∞ N] in
/-- Germs joined in changed frames are joined in the given ones. -/
theorem IsGermJoined.of_frame {t₀ : ℝ} {c : ℂ} (hc : c ≠ 0) {σ : ℂ → ℂ}
    (hσ : σ = id ∨ σ = starRingEnd ℂ) (h : IsGermJoined (frame τ t₀ c σ) T T') :
    IsGermJoined τ T T' :=
  h.mono fun _ h => h.of_frame hc hσ

end Frame

variable [T2Space N]

/-- Germs in a family obtained by maps of the source are joined. -/
theorem isGermJoined_comp (hτ : IsTubes τ) {T : Fin m → ℝ × ℂ → N}
    (hT : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T i))
    (hper : ∀ i t w, T i (t + 2 * π, w) = T i (t, w)) {S : Set ℂ}
    (hbij : ∀ i s, ∀ w ∈ S, Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (s, w)))
    (hinj : ∀ i j s t, ∀ w ∈ S, ∀ w' ∈ S, T i (s, w) = T j (t, w') →
      i = j ∧ w = w' ∧ ∃ n : ℤ, s - t = n * (2 * π))
    {Ψ : ℝ → Fin m → ℝ × ℂ → ℝ × ℂ}
    (hΨ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => Ψ q.1 i q.2)
    (hΨp : ∀ v i t w, Ψ v i (t + 2 * π, w) = Ψ v i (t, w) + (2 * π, 0))
    (hΨi : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i, Injective fun s => Ψ v i (s, 0))
    (hΨd : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i s, Bijective (fderiv ℝ (Ψ v i) (s, 0)))
    (hΨS : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i s, (Ψ v i (s, 0)).2 ∈ S)
    (hoff : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i a s t, T i (Ψ v i (s, 0)) ≠ τ a (t, 0)) :
    IsGermJoined τ (fun i => T i ∘ Ψ 0 i) fun i => T i ∘ Ψ 1 i :=
  isGermJoined_of_family hτ (K := fun v i => T i ∘ Ψ v i)
    (fun i => (hT i).comp (contMDiff_triple_of_contDiff (hΨ i)))
    (fun v i t w => by rw [comp_apply, comp_apply, hΨp, Prod.mk_add_mk, hper, add_zero])
    (fun v hv => isCores_comp hT hper hbij hinj
      (fun i => (hΨ i).comp (contDiff_const.prodMk contDiff_id)) (hΨp v) (hΨi v hv) (hΨd v hv)
      (hΨS v hv)) hoff

omit [IsManifold (𝓡 3) ∞ N] in
/-- A family whose only crossing at the parameter zero is that of the core `i` at `0` is off the
circles at small nonzero parameters when it is so near that crossing. -/
theorem eventually_off_of_local (hτ : IsTubes τ) {F : ℝ × ℝ → Fin m → ℝ × ℂ → N}
    (hF : ∀ j, Continuous fun q : (ℝ × ℝ) × ℝ × ℂ => F q.1 j q.2)
    (hper : ∀ p j t w, F p j (t + 2 * π, w) = F p j (t, w)) {i : Fin m}
    (h0 : ∀ v ∈ Icc (0 : ℝ) 1, ∀ j b s t, F (v, 0) j (s, 0) = τ b (t, 0) →
      j = i ∧ ∃ n : ℤ, s = n * (2 * π))
    (hloc : ∀ v ∈ Icc (0 : ℝ) 1, ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((v, 0), 0),
      q.1.2 ≠ 0 → q.1.1 ∈ Icc (0 : ℝ) 1 → ∀ b t, F q.1 i (q.2, 0) ≠ τ b (t, 0)) :
    ∀ᶠ u in 𝓝[≠] (0 : ℝ), ∀ v ∈ Icc (0 : ℝ) 1, ∀ j b s t, F (v, u) j (s, 0) ≠ τ b (t, 0) := by
  set A := ⋃ b, range fun t : ℝ => τ b (t, 0)
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ ((univ : Set (Fin m)) ×ˢ Icc (-π) π),
      u ≠ 0 → y.1 ∈ Icc (0 : ℝ) 1 → F (y.1, u) y.2.1 (y.2.2, 0) ∉ A := by
    refine (isCompact_Icc.prod (isCompact_univ.prod isCompact_Icc))
      |>.eventually_forall_of_forall_eventually fun y hy => ?_
    obtain ⟨v, j, s⟩ := y
    obtain ⟨hv, -, hs⟩ := hy
    have hij : ∀ᶠ z : ℝ × ℝ × Fin m × ℝ in 𝓝 (0, v, j, s), z.2.2.1 = j :=
      (((continuous_fst.comp continuous_snd).comp continuous_snd).tendsto _).eventually
        (p := fun w => w = j) (by rw [nhds_discrete]; exact rfl)
    by_cases hA : F (v, 0) j (s, 0) ∈ A
    · obtain ⟨b, t, ht⟩ := mem_iUnion.1 hA
      obtain ⟨rfl, n, rfl⟩ := h0 v hv j b s t ht.symm
      obtain rfl : n = 0 := by
        rcases lt_trichotomy n 0 with h | h | h
        · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
          nlinarith [hs.1, pi_pos]
        · exact h
        · have : (1 : ℝ) ≤ n := by exact_mod_cast h
          nlinarith [hs.2, pi_pos]
      have hc : Continuous fun z : ℝ × ℝ × Fin m × ℝ => (((z.2.1, z.1), z.2.2.2) : (ℝ × ℝ) × ℝ) := by
        fun_prop
      have h' := (hc.tendsto (0, v, j, ((0 : ℤ) : ℝ) * (2 * π))).eventually
        (show ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 ((v, 0), ((0 : ℤ) : ℝ) * (2 * π)),
            q.1.2 ≠ 0 → q.1.1 ∈ Icc (0 : ℝ) 1 → ∀ b t, F q.1 j (q.2, 0) ≠ τ b (t, 0) by
          simpa using hloc v hv)
      filter_upwards [hij, h'] with z hz hz' hne hmemv hmem
      rw [hz] at hmem
      obtain ⟨b, t, ht⟩ := mem_iUnion.1 hmem
      exact hz' hne hmemv b t ht.symm
    · have hop : IsOpen {z : ℝ × ℝ × Fin m × ℝ | F (z.2.1, z.1) j (z.2.2.2, 0) ∉ A} :=
        (isCompact_circles hτ).isClosed.isOpen_compl.preimage ((hF j).comp (by fun_prop :
          Continuous fun z : ℝ × ℝ × Fin m × ℝ => ((z.2.1, z.1), z.2.2.2, (0 : ℂ))))
      filter_upwards [hij, hop.mem_nhds (x := (0, v, j, s)) hA] with z hz hz' _ _
      rw [hz]
      exact hz'
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hev, self_mem_nhdsWithin] with u hu hne
    v hv j b s t e
  obtain ⟨s', n, hs', rfl⟩ := exists_eq_add_int s
  refine hu (v, j, s') ⟨hv, mem_univ _, Ioc_subset_Icc_self hs'⟩ hne hv (mem_iUnion.2 ⟨b, t, ?_⟩)
  exact e.symm.trans (apply_add_int (hper _ j) n s' 0)

end HandleCalculus.Cerf

end
