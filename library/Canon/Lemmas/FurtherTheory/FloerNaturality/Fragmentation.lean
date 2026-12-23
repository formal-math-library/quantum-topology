import Canon.Lemmas.FurtherTheory.FloerNaturality.LocalIsotopy

open Function Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M]

/-- **Fragmentation of isotopies.**  What holds for the ends of isotopies supported in members of
an open cover, and for composites of what it holds for, holds for the end of every isotopy. -/
theorem isotopy_induction {ι : Type*} {U : ι → Set M} (hU : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = univ) {P : Set M} {C : (M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) → Prop}
    (hrefl : C (Diffeomorph.refl _ _ _)) (htrans : ∀ f g, C f → C g → C (f.trans g))
    (hfrag : ∀ i, ∀ K ⊆ U i, IsCompact K → ∀ Φ, IsIsotopyOn K P Φ → C (Φ 1))
    {Ψ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} (hΨ : IsIsotopyOn univ P Ψ) : C (Ψ 1) := by
  classical
  obtain ⟨V, hV, hΨV⟩ := exists_velocity hΨ.contMDiff
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ U hU hcov.ge
  -- the slowed evolutions
  let θ : Finset ι → M → ℝ := fun s x => ∑ i ∈ s, f i x
  have hθ : ∀ s, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (θ s) := fun s =>
    contMDiff_finsetSum fun i _ => (f i).contMDiff
  choose φ hφs hφ0 hφt hφu using fun s => exists_evolution (hV.smul (hθ s))
  have hI : Icc (0 : ℝ) 1 ⊆ Ioo (-1) 2 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcomp : ∀ s, ∀ a ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ∀ x,
      φ s u v (φ s a u x) = φ s a v x := fun s a ha u hu v hv x =>
    (hφu s _ (-1) 2 subset_rfl (hφt s a ha x) u (hI hu) v (hI hv)).symm
  have hφc : ∀ s, Continuous fun p : ℝ × ℝ × M => φ s p.1 p.2.1 p.2.2 := fun s => (hφs s).continuous
  have hφP : ∀ s, ∀ a ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ P, φ s a u x = x := by
    intro s a ha u hu x hx
    refine (hφu s (fun _ => x) (-1) 2 subset_rfl (fun t _ => ?_) a (hI ha) u (hI hu)).symm
    refine (hasMFDerivAt_const x t).congr_mfderiv (ContinuousLinearMap.ext fun (e : ℝ) => ?_)
    show (0 : E) = e • (θ s x • V (t, x))
    rw [hΨ.velocity_eq_zero hΨV t hx, smul_zero, smul_zero]
  have hφe : ∀ a ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, φ ∅ a u x = x := by
    intro a ha u hu x
    refine (hφu ∅ (fun _ => x) (-1) 2 subset_rfl (fun t _ => ?_) a (hI ha) u (hI hu)).symm
    refine (hasMFDerivAt_const x t).congr_mfderiv (ContinuousLinearMap.ext fun (e : ℝ) => ?_)
    show (0 : E) = e • (θ ∅ x • V (t, x))
    simp [θ]
  -- the evolutions as diffeomorphisms
  have hE : ∀ s, ∀ a ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      ∃ g : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, ∀ x, g x = φ s a u x := fun s a ha u hu =>
    ⟨{ toFun := φ s a u
       invFun := φ s u a
       left_inv := fun x => (hcomp s a ha u hu a ha x).trans (hφ0 s a x)
       right_inv := fun x => (hcomp s u hu a ha u hu x).trans (hφ0 s u x)
       contMDiff_toFun := (hφs s).comp
        (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id))
       contMDiff_invFun := (hφs s).comp
        (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)) }, fun x => rfl⟩
  -- the finite set of indices
  have hfin : {i | (support (f i)).Nonempty}.Finite :=
    f.locallyFinite.finite_nonempty_of_compact
  let s₀ : Finset ι := hfin.toFinset
  have hs₀ : ∀ x, θ s₀ x = 1 := by
    intro x
    rw [← f.sum_eq_one (mem_univ x)]
    refine (finsum_eq_sum_of_support_subset _ fun i hi => ?_).symm
    exact Finset.mem_coe.2 (hfin.mem_toFinset.2 ⟨x, hi⟩)
  -- a time in which no evolution leaves the members of the cover
  obtain ⟨h, hh, hstay⟩ : ∃ h > (0 : ℝ), ∀ s ∈ s₀.powerset, ∀ i ∈ s₀, ∀ a ∈ Icc (0 : ℝ) 1,
      ∀ u, |u - a| ≤ h → ∀ x ∈ tsupport (f i), φ s a u x ∈ U i := by
    have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ s ∈ s₀.powerset, ∀ i ∈ s₀,
        ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ tsupport (f i), φ s p.1 (p.1 + τ) p.2 ∈ U i := by
      refine (Filter.eventually_all_finset _).2 fun s _ => (Filter.eventually_all_finset _).2
        fun i _ => ?_
      have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ tsupport (f i)) :=
        isCompact_Icc.prod (isClosed_tsupport (f i)).isCompact
      refine hK.eventually_forall_of_forall_eventually fun p hp => ?_
      have hc : Continuous fun z : ℝ × (ℝ × M) => φ s z.2.1 (z.2.1 + z.1) z.2.2 :=
        (hφc s).comp (by fun_prop :
          Continuous fun z : ℝ × (ℝ × M) => (z.2.1, z.2.1 + z.1, z.2.2))
      refine hc.continuousAt.eventually ((hU i).mem_nhds ?_)
      show φ s p.1 (p.1 + 0) p.2 ∈ U i
      rw [add_zero, hφ0]
      exact hf i hp.2
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨ε / 2, half_pos hε, fun s hs i hi a ha u hu x hx => ?_⟩
    have := hball (y := u - a) (by rw [Real.dist_eq, sub_zero]; linarith) s hs i hi (a, x) ⟨ha, hx⟩
    simpa using this
  -- one more index
  have hinsert : ∀ s ⊆ s₀, ∀ i ∈ s₀, i ∉ s → ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b →
      b - a ≤ h → ∃ K ⊆ U i, IsCompact K ∧ ∃ Φ : ℝ → M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M,
        IsIsotopyOn K P Φ ∧ ∀ x, Φ 1 (φ s a b x) = φ (insert i s) a b x := by
    intro s hs i hi his a ha b hb hab hbh
    have hs' : insert i s ⊆ s₀ := Finset.insert_subset hi hs
    have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
    let K : Set M := (fun p : ℝ × ℝ × M => φ s p.1 p.2.1 p.2.2) ''
      (Icc a b ×ˢ Icc a b ×ˢ tsupport (f i))
    let τ : ℝ → ℝ := fun t => a + (b - a) * Real.smoothTransition t
    have hτ : ∀ t, τ t ∈ Icc a b := fun t => by
      have h0 := Real.smoothTransition.nonneg t
      have h1 := Real.smoothTransition.le_one t
      constructor <;> simp only [τ] <;> nlinarith
    have hτs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ τ :=
      (contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)).contMDiff
    have hK : IsCompact (Icc a b ×ˢ Icc a b ×ˢ tsupport (f i)) :=
      isCompact_Icc.prod (isCompact_Icc.prod (isClosed_tsupport (f i)).isCompact)
    refine ⟨K, ?_, hK.image (hφc s), fun t =>
      { toFun := fun x => φ (insert i s) a (τ t) (φ s (τ t) a x)
        invFun := fun x => φ s a (τ t) (φ (insert i s) (τ t) a x)
        left_inv := fun x => by
          show φ s a (τ t) (φ (insert i s) (τ t) a (φ (insert i s) a (τ t) (φ s (τ t) a x))) = x
          rw [hcomp _ a ha _ (hsub (hτ t)) a ha, hφ0, hcomp _ _ (hsub (hτ t)) a ha _ (hsub (hτ t)),
            hφ0]
        right_inv := fun x => by
          show φ (insert i s) a (τ t) (φ s (τ t) a (φ s a (τ t) (φ (insert i s) (τ t) a x))) = x
          rw [hcomp _ a ha _ (hsub (hτ t)) a ha, hφ0, hcomp _ _ (hsub (hτ t)) a ha _ (hsub (hτ t)),
            hφ0]
        contMDiff_toFun := (hφs _).comp (contMDiff_const.prodMk (contMDiff_const.prodMk
          ((hφs _).comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)))))
        contMDiff_invFun := (hφs _).comp (contMDiff_const.prodMk (contMDiff_const.prodMk
          ((hφs _).comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id))))) },
      ⟨?_, fun x => ?_, fun t x hx => ?_, fun t x hx => ?_⟩, fun x => ?_⟩
    · rintro _ ⟨⟨u, v, x⟩, ⟨hu, hv, hx⟩, rfl⟩
      refine hstay s (Finset.mem_powerset.2 hs) i hi u (hsub hu) v ?_ x hx
      rw [abs_le]
      constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
    · exact (hφs _).comp (contMDiff_const.prodMk ((hτs.comp contMDiff_fst).prodMk
        ((hφs _).comp ((hτs.comp contMDiff_fst).prodMk (contMDiff_const.prodMk contMDiff_snd)))))
    · show φ (insert i s) a (τ 0) (φ s (τ 0) a x) = x
      have h0 : τ 0 = a := by simp [τ]
      rw [h0, hφ0, hφ0]
    · show φ (insert i s) a (τ t) (φ s (τ t) a x) = x
      have hu := hτ t
      generalize τ t = u at hu
      have hu' := hsub hu
      -- the trajectory to `x` avoids the support of the new function
      have htr := hφt s u hu' x
      have hcc : Continuous fun v => φ s u v x :=
        (hφc s).comp (by fun_prop : Continuous fun v : ℝ => (u, v, x))
      have hoff : ∀ v ∈ Icc a u, φ s u v x ∉ tsupport (f i) := by
        intro v hv hmem
        have hv' : v ∈ Icc a b := ⟨hv.1, hv.2.trans hu.2⟩
        refine hx ⟨(v, u, φ s u v x), ⟨hv', hu, hmem⟩, ?_⟩
        show φ s v u (φ s u v x) = x
        rw [hcomp s u hu' v (hsub hv') u hu', hφ0]
      let A : Set ℝ := Ioo (-1) 2 ∩ (fun v => φ s u v x) ⁻¹' (tsupport (f i))ᶜ
      have hA : IsOpen A := isOpen_Ioo.inter ((isClosed_tsupport (f i)).isOpen_compl.preimage hcc)
      have hAI : Icc a u ⊆ A := fun v hv => ⟨hI ⟨ha.1.trans hv.1, hv.2.trans hu'.2⟩, hoff v hv⟩
      obtain ⟨l, hl, hlA⟩ := exists_Ioc_subset_of_mem_nhds (hA.mem_nhds (hAI (left_mem_Icc.2 hu.1)))
        ⟨a - 1, by linarith⟩
      obtain ⟨r, hr, hrA⟩ := exists_Ico_subset_of_mem_nhds
        (hA.mem_nhds (hAI (right_mem_Icc.2 hu.1))) ⟨u + 1, by linarith⟩
      have hlr : Ioo l r ⊆ A := by
        intro v hv
        rcases le_total v a with hva | hva
        · exact hlA ⟨hv.1, hva⟩
        rcases le_total u v with huv | huv
        · exact hrA ⟨huv, hv.2⟩
        exact hAI ⟨hva, huv⟩
      have htr' : IsTrajectory (fun p => θ (insert i s) p.2 • V p) (fun v => φ s u v x)
          (Ioo l r) := by
        intro v hv
        have h1 := htr v (hlr hv).1
        have h2 : θ (insert i s) (φ s u v x) = θ s (φ s u v x) := by
          simp only [θ]
          rw [Finset.sum_insert his, image_eq_zero_of_notMem_tsupport (hlr hv).2, zero_add]
        show HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun v => φ s u v x) v ((1 : ℝ →L[ℝ] ℝ).smulRight
          (θ (insert i s) (φ s u v x) • V (v, φ s u v x)))
        rw [h2]
        exact h1
      have h3 := hφu (insert i s) _ l r (hlr.trans inter_subset_left) htr' a
        ⟨hl, lt_of_le_of_lt hu.1 hr⟩ u ⟨lt_of_lt_of_le hl hu.1, hr⟩
      rw [← h3]
      exact hφ0 s u x
    · show φ (insert i s) a (τ t) (φ s (τ t) a x) = x
      rw [hφP _ _ (hsub (hτ t)) _ ha x hx, hφP _ _ ha _ (hsub (hτ t)) x hx]
    · show φ (insert i s) a (τ 1) (φ s (τ 1) a (φ s a b x)) = φ (insert i s) a b x
      have h1 : τ 1 = b := by simp [τ]
      rw [h1, hcomp _ a ha b hb a ha, hφ0]
  -- short times
  have hshort : ∀ s ⊆ s₀, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≤ b → b - a ≤ h →
      ∀ g : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, (∀ x, g x = φ s a b x) → C g := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ a ha b hb _ _ g hg
      have : g = Diffeomorph.refl _ _ _ := Diffeomorph.ext fun x => (hg x).trans (hφe a ha b hb x)
      rwa [this]
    | insert i s his ih =>
      intro hs a ha b hb hab hbh g hg
      have hs' : s ⊆ s₀ := (Finset.subset_insert i s).trans hs
      obtain ⟨K, hKU, hK, Φ, hΦ, hΦ1⟩ := hinsert s hs' i (hs (Finset.mem_insert_self i s)) his a ha
        b hb hab hbh
      obtain ⟨g', hg'⟩ := hE s a ha b hb
      have : g = g'.trans (Φ 1) := Diffeomorph.ext fun x => by
        rw [hg x, ← hΦ1 x, ← hg' x]
        rfl
      rw [this]
      exact htrans _ _ (ih hs' a ha b hb hab hbh g' hg') (hfrag i K hKU hK Φ hΦ)
  -- all times
  obtain ⟨N, hN⟩ := exists_nat_gt h⁻¹
  have hN0 : (0 : ℝ) < N := (inv_pos.2 hh).trans hN
  have hlong : ∀ k : ℕ, k ≤ N → ∀ g : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M,
      (∀ x, g x = φ s₀ 0 (k / N) x) → C g := by
    intro k
    induction k with
    | zero =>
      intro _ g hg
      have : g = Diffeomorph.refl _ _ _ := Diffeomorph.ext fun x => by
        rw [hg x]
        simp [hφ0]
      rwa [this]
    | succ k ih =>
      intro hk g hg
      have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
      have h1 : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hN0).2 (by linarith)⟩
      have h2 : ((k + 1 : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN0).2 (by push_cast; linarith)⟩
      have h3 : ((k + 1 : ℕ) : ℝ) / N - k / N = 1 / N := by push_cast; ring
      obtain ⟨g₁, hg₁⟩ := hE s₀ 0 h0 (k / N) h1
      obtain ⟨g₂, hg₂⟩ := hE s₀ (k / N) h1 ((k + 1 : ℕ) / N) h2
      have : g = g₁.trans g₂ := Diffeomorph.ext fun x => by
        rw [hg x, ← hcomp s₀ 0 h0 (k / N) h1 _ h2 x, ← hg₁ x, ← hg₂]
        rfl
      rw [this]
      refine htrans _ _ (ih (by omega) g₁ hg₁) (hshort s₀ subset_rfl _ h1 _ h2 ?_ ?_ g₂ hg₂)
      · have : (0 : ℝ) < 1 / N := by positivity
        linarith
      · rw [h3, one_div]
        exact (inv_lt_of_inv_lt₀ hh hN).le
  refine hlong N le_rfl (Ψ 1) fun x => ?_
  rw [div_self hN0.ne']
  have htr : IsTrajectory (fun p => θ s₀ p.2 • V p) (fun t => Ψ t x) (Ioo (-1) 2) := by
    intro t _
    have h1 := hΨV x t (mem_univ t)
    show HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => Ψ t x) t ((1 : ℝ →L[ℝ] ℝ).smulRight
      (θ s₀ (Ψ t x) • V (t, Ψ t x)))
    rwa [hs₀, one_smul]
  have h := hφu s₀ _ (-1) 2 subset_rfl htr 0 (by norm_num) 1 (by norm_num)
  rwa [hΨ.apply_zero] at h

end FurtherTheory.FloerNaturality
