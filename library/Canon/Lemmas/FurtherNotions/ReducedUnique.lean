/-
One atlas of a reduced space contains all others.
-/
import Canon.Lemmas.FurtherNotions.ReducedEquivariance
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.Patches

/-!
# The orbifold structure of a reduced space is unique

A chart of an orbit space that lifts to the total space as a slice, and to which the total space
projects smoothly, has smooth transitions from every small section of the orbits. So any two such
charts fit together, and at a regular value the atlases of the reduced space with the two-form
induced by reduction are all contained in one.

## Main results

* `FurtherNotions.ReducedAtlas.exists_transition_of_lift`: the transitions from sections.
* `FurtherNotions.ReducedAtlas.isReducedAtlas_dimension_eq`: all reduced atlases have one dimension.
* `FurtherNotions.ReducedAtlas.exists_isReducedAtlas_greatest`: one of them contains all others.
* `FurtherNotions.ReducedAtlas.exists_greatest_reducedAtlas`: the same for quasi-Hamiltonian spaces.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

universe u v w

noncomputable section

namespace FurtherNotions.ReducedAtlas

/-- Every point of the domain of a chart is the projection of a point of the cover. -/
theorem exists_chart_proj_eq {X : Type*} [TopologicalSpace X] {n : ℕ}
    {c : TopologicalOrbifold.Chart n X} {x : X} (hx : x ∈ c.domain) :
    ∃ w : c.cover, c.proj w = x := by
  obtain ⟨w, hw⟩ := Quotient.exists_rep (c.φ ⟨x, hx⟩)
  exact ⟨w, congrArg Subtype.val (c.φ.symm_apply_eq.2 hw)⟩

section Charts

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {S : Set M} {Q : Type*} [TopologicalSpace Q] {q : S → Q} {n m : ℕ}
  {c : TopologicalOrbifold.Chart n Q} {d : TopologicalOrbifold.Chart m Q}

/-- A smooth map from the cover of a chart has an injective differential if some smooth map back
makes up for it over the space. -/
theorem injective_mfderiv_of_comp_proj
    (hc : ∀ γ : c.Γ, ContMDiff (𝓡 n) (𝓡 n) ∞ fun w : c.cover => γ • w) {b : c.cover → M}
    {j : M → c.cover} {w : c.cover} (hb : ContMDiffAt (𝓡 n) J ∞ b w)
    (hj : ContMDiffAt J (𝓡 n) ∞ j (b w)) (hp : ∀ᶠ u in 𝓝 w, c.proj (j (b u)) = c.proj u) :
    Injective (mfderiv (𝓡 n) J b w) := by
  have h := injective_mfderiv_of_chart_proj (h := j ∘ b) hc (hj.comp w hb) hp
  rw [mfderiv_comp w (hj.mdifferentiableAt (by simp)) (hb.mdifferentiableAt (by simp))] at h
  exact Injective.of_comp (f := mfderiv J (𝓡 n) j (b w)) h

/-- From a smooth lift of one chart and smooth local projections to another one gets a smooth map of
the covers over the space, with any value that lies over the right point. -/
theorem exists_contMDiffAt_proj_eq
    (hc : ∀ γ : c.Γ, ContMDiff (𝓡 n) (𝓡 n) ∞ fun w : c.cover => γ • w)
    (hcp : ∀ z : S, q z ∈ c.domain → ∃ U ∈ 𝓝 (z : M), ∃ s : M → c.cover,
      ContMDiffOn J (𝓡 n) ∞ s U ∧ ∀ p : S, (p : M) ∈ U → q p = c.proj (s p))
    {f : d.cover → S} (hf : ContMDiff (𝓡 m) J ∞ fun u => (f u).1) (hfq : ∀ u, q (f u) = d.proj u)
    {v : d.cover} {w : c.cover} (h : d.proj v = c.proj w) :
    ∃ j : d.cover → c.cover, ContMDiffAt (𝓡 m) (𝓡 n) ∞ j v ∧ j v = w ∧
      ∀ᶠ u in 𝓝 v, c.proj (j u) = d.proj u := by
  obtain ⟨U, hU, s, hs, hsp⟩ := hcp (f v) (by rw [hfq, h]; exact (c.φ.symm _).2)
  obtain ⟨γ, hγ⟩ := exists_smul_eq_of_proj_eq
    ((hsp _ (mem_of_mem_nhds hU)).symm.trans ((hfq v).trans h))
  refine ⟨fun u => γ • s (f u).1, (hc γ _).comp v ((hs.contMDiffAt hU).comp v (hf v)), hγ, ?_⟩
  filter_upwards [hf.continuous.continuousAt.eventually_mem hU] with u hu
  rw [← hfq, hsp _ hu]
  exact congrArg (fun z => (c.φ.symm z).1) (Quotient.sound ⟨γ, rfl⟩)

/-- Two charts over one point have the same dimension. -/
theorem chart_dimension_eq (hc : ∀ γ : c.Γ, ContMDiff (𝓡 n) (𝓡 n) ∞ fun w : c.cover => γ • w)
    (hcp : ∀ z : S, q z ∈ c.domain → ∃ U ∈ 𝓝 (z : M), ∃ s : M → c.cover,
      ContMDiffOn J (𝓡 n) ∞ s U ∧ ∀ p : S, (p : M) ∈ U → q p = c.proj (s p))
    {f : c.cover → S} (hf : ContMDiff (𝓡 n) J ∞ fun u => (f u).1) (hfq : ∀ u, q (f u) = c.proj u)
    (hd : ∀ γ : d.Γ, ContMDiff (𝓡 m) (𝓡 m) ∞ fun w : d.cover => γ • w)
    (hdp : ∀ z : S, q z ∈ d.domain → ∃ U ∈ 𝓝 (z : M), ∃ s : M → d.cover,
      ContMDiffOn J (𝓡 m) ∞ s U ∧ ∀ p : S, (p : M) ∈ U → q p = d.proj (s p))
    {f' : d.cover → S} (hf' : ContMDiff (𝓡 m) J ∞ fun u => (f' u).1)
    (hfq' : ∀ u, q (f' u) = d.proj u) {v : d.cover} {w : c.cover} (h : d.proj v = c.proj w) :
    n = m := by
  obtain ⟨j, hj, hjv, hjp⟩ := exists_contMDiffAt_proj_eq hc hcp hf' hfq' h
  obtain ⟨b, hb, hbw, hbp⟩ := exists_contMDiffAt_proj_eq hd hdp hf hfq h.symm
  have h₁ := injective_mfderiv_of_comp_proj hc hb (hbw ▸ hj)
    ((hb.continuousAt.eventually (hbw ▸ hjp)).and hbp |>.mono fun u hu => hu.1.trans hu.2)
  have h₂ := injective_mfderiv_of_comp_proj hd hj (hjv ▸ hb)
    ((hj.continuousAt.eventually (hjv ▸ hbp)).and hjp |>.mono fun u hu => hu.1.trans hu.2)
  have key : ∀ {a b : ℕ} (L : EuclideanSpace ℝ (Fin a) →L[ℝ] EuclideanSpace ℝ (Fin b)),
      Injective L → a ≤ b := fun L hL => by
    simpa using LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) hL
  exact le_antisymm (key _ h₁) (key _ h₂)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [IsTopologicalGroup G] [T1Space G] [MulAction G M] {K : Subgroup G}
  {σ : Manifold.OrbifoldSection I J (EuclideanSpace ℝ (Fin n)) K S}

/-- **From sections to slices.** Around a parameter over a point of the chart `c`, small
restrictions of a section have smooth transitions to `c` with bijective differentials. -/
theorem exists_transition_of_lift (hq : Manifold.IsOrbitMap J K S q)
    (hc : ∀ γ : c.Γ, ContMDiff (𝓡 n) (𝓡 n) ∞ fun w : c.cover => γ • w)
    (hcp : ∀ z : S, q z ∈ c.domain → ∃ U ∈ 𝓝 (z : M), ∃ s : M → c.cover,
      ContMDiffOn J (𝓡 n) ∞ s U ∧ ∀ p : S, (p : M) ∈ U → q p = c.proj (s p))
    {f : c.cover → S} (hf : ContMDiff (𝓡 n) J ∞ fun u => (f u).1) (hfq : ∀ u, q (f u) = c.proj u)
    {ρ : c.Γ →* K} (hρ : Injective ρ)
    (hfρ : ∀ (w w' : c.cover) (g : K), g • (f w).1 = (f w').1 ↔ ∃ γ, ρ γ = g ∧ γ • w = w')
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ σ.V) {w : c.cover}
    (hvw : q ⟨σ.param v, (σ.proj_param v hv).1.1⟩ = c.proj w) :
    ∃ N ∈ 𝓝 v, ∀ e : Manifold.OrbifoldSection I J (EuclideanSpace ℝ (Fin n)) K S,
      e.param = σ.param → v ∈ e.V → e.V ⊆ σ.V ∩ N → ∀ le : e.group ≤ σ.group,
        (∀ g : e.group, e.rep g = σ.rep (Subgroup.inclusion le g) ∧ e.rep g v = v) →
        ∃ t : (e.chart hq).Transition c, ContMDiff (𝓡 n) (𝓡 n) ∞ t.lift ∧
          ∀ w, Bijective (mfderiv (𝓡 n) (𝓡 n) t.lift w) := by
  classical
  have := σ.finite_group
  obtain ⟨k, hk, hkw⟩ := (hq.apply_eq_iff (f w) ⟨σ.param v, (σ.proj_param v hv).1.1⟩).1
    ((hfq w).trans hvw.symm)
  -- the parameters of the section at the points of the lift
  let F : c.cover → M := fun u => k • (f u).1
  have hF : ContMDiff (𝓡 n) J ∞ F := (hq.contMDiff_smul k hk).comp hf
  have hFw : F w = σ.param v := hkw
  let O : Set c.cover := F ⁻¹' σ.U
  have hO : IsOpen O := σ.isOpen_U.preimage hF.continuous
  have hwO : w ∈ O := by
    show F w ∈ σ.U
    rw [hFw]
    exact (σ.proj_param v hv).1.2
  let b : c.cover → EuclideanSpace ℝ (Fin n) := fun u => σ.proj (F u)
  have hbw : b w = v := (congrArg σ.proj hFw).trans (σ.proj_param v hv).2.1
  have hspec : ∀ u ∈ O, b u ∈ σ.V ∧ σ.shift (F u) ∈ K ∧ σ.shift (F u) • σ.param (b u) = F u :=
    fun u hu => σ.shift_smul_param (F u) ⟨hq.smul_mem k hk _ (f u).2, hu⟩
  have hb : ∀ u ∈ O, ContMDiffAt (𝓡 n) (𝓡 n) ∞ b u := fun u hu =>
    (σ.contMDiffOn_proj.contMDiffAt (σ.isOpen_U.mem_nhds hu)).comp u (hF u)
  have hshift : ∀ u ∈ O, ContinuousAt (fun u => σ.shift (F u)) u := fun u hu =>
    ((σ.contMDiffOn_shift.contMDiffAt (σ.isOpen_U.mem_nhds hu)).comp u (hF u)).continuousAt
  have hinj : ∀ u ∈ O, Injective (mfderiv (𝓡 n) (𝓡 n) b u) := by
    intro u hu
    obtain ⟨hbV, hsK, hsb⟩ := hspec u hu
    set g : G := k⁻¹ * σ.shift (F u) with hg
    have hgK : g ∈ K := mul_mem (inv_mem hk) hsK
    have hgu : g • σ.param (b u) = (f u).1 := by rw [hg, mul_smul, hsb, inv_smul_smul]
    obtain ⟨U, hU, s, hs, hsp⟩ := hcp (f u) (by rw [hfq]; exact (c.φ.symm _).2)
    have hj : ContMDiffAt (𝓡 n) J ∞ (fun z => g • σ.param z) (b u) :=
      (hq.contMDiff_smul g hgK _).comp _
        (σ.contMDiffOn_param.contMDiffAt (σ.isOpen_V.mem_nhds hbV))
    refine injective_mfderiv_of_comp_proj (j := fun z => s (g • σ.param z)) hc (hb u hu)
      (ContMDiffAt.comp (g := s) _ (by rw [hgu]; exact hs.contMDiffAt hU) hj) ?_
    filter_upwards [(hb u hu).continuousAt.eventually
      (hj.continuousAt.eventually_mem (hgu.symm ▸ hU)), hO.mem_nhds hu] with z hz hzO
    obtain ⟨hzV, hzK, hzb⟩ := hspec z hzO
    refine (hsp ⟨g • σ.param (b z), hq.smul_mem _ hgK _ (σ.proj_param _ hzV).1.1⟩ hz).symm.trans
      (Eq.trans ((hq.apply_eq_iff _ _).2 ⟨k⁻¹ * σ.shift (F z) * g⁻¹,
        mul_mem (mul_mem (inv_mem hk) hzK) (inv_mem hgK), ?_⟩) (hfq z))
    show (k⁻¹ * σ.shift (F z) * g⁻¹) • g • σ.param (b z) = (f z).1
    rw [mul_smul, inv_smul_smul, mul_smul, hzb, inv_smul_smul]
  -- they depend equivariantly on the point
  have heq : ∀ᶠ u in 𝓝 w, ∀ (g : σ.group) (γ : c.Γ), (ρ γ : G) = k⁻¹ * g * k → γ • w = w →
      b (γ • u) = σ.rep g (b u) := by
    refine eventually_all.2 fun g => eventually_all.2 fun γ => ?_
    by_cases hγ : (ρ γ : G) = k⁻¹ * g * k ∧ γ • w = w
    swap
    · exact Eventually.of_forall fun _ h₁ h₂ => absurd ⟨h₁, h₂⟩ hγ
    obtain ⟨hγ, hγw⟩ := hγ
    have hγc : ContinuousAt (fun u : c.cover => γ • u) w := (hc γ).continuous.continuousAt
    set m : c.cover → G := fun u =>
      (σ.shift (F (γ • u)))⁻¹ * (g * σ.shift (F u) * (g : G)⁻¹) with hm
    have hmw : m w = 1 := by
      rw [hm]
      simp only [hγw, hFw, (σ.proj_param v hv).2.2]
      group
    have hmc : ContinuousAt m w :=
      (ContinuousAt.comp (g := fun u => σ.shift (F u)) (hγw.symm ▸ hshift w hwO) hγc).inv.mul
        ((continuousAt_const.mul (hshift w hwO)).mul continuousAt_const)
    have hfin : IsClosed ((σ.group : Set G) \ {1}) := ((toFinite (σ.group : Set G)).sdiff).isClosed
    filter_upwards [hmc.preimage_mem_nhds (hfin.isOpen_compl.mem_nhds (by simp [hmw])),
      hO.mem_nhds hwO, hγc.eventually_mem (hγw.symm ▸ hO.mem_nhds hwO)] with u hu huO hγO _ _
    obtain ⟨hbV, hsK, hsb⟩ := hspec u huO
    obtain ⟨hbV', hsK', hsb'⟩ := hspec _ hγO
    have hFγ : F (γ • u) = (g : G) • F u := by
      show k • (f (γ • u)).1 = (g : G) • k • (f u).1
      rw [← (hfρ u (γ • u) (ρ γ)).2 ⟨γ, rfl, rfl⟩]
      show k • (ρ γ : G) • (f u).1 = _
      rw [hγ, ← mul_smul, ← mul_smul]
      group
    obtain ⟨hrV, hr⟩ := σ.rep_mem g _ hbV
    obtain ⟨g', hg', hgw⟩ := σ.eq_of_smul _ hrV _ hbV' (m u)
      (mul_mem (inv_mem hsK') (mul_mem (mul_mem (σ.group_le g.2) hsK)
        (inv_mem (σ.group_le g.2)))) (by
        rw [← hr, hm]
        simp only [mul_smul, inv_smul_smul]
        rw [hsb, ← hFγ, inv_smul_eq_iff, hsb'])
    have hg1 : g' = 1 := Subtype.ext (hg'.trans (by
      by_contra hne
      exact hu ⟨hg' ▸ g'.2, hne⟩))
    rw [← hgw, hg1, map_one]
    rfl
  -- the inverse function theorem
  let B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z =>
    if hz : z ∈ c.cover then b ⟨z, hz⟩ else 0
  have hB : (fun u : c.cover => B u) = b := funext fun u => dif_pos u.2
  have hBs : ∀ u ∈ O, ContMDiffAt (𝓡 n) (𝓡 n) ∞ B (u : EuclideanSpace ℝ (Fin n)) :=
    fun u hu => contMDiffAt_subtype_iff.1 (hB.symm ▸ hb u hu)
  have hBd : ∀ x : EuclideanSpace ℝ (Fin n),
      fderiv ℝ B w x = @id (EuclideanSpace ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) b w x) := fun x => by
    have h := Manifold.mfderiv_comp_opens_val ((hBs w hwO).mdifferentiableAt (by simp)) x
    rw [hB, mfderiv_eq_fderiv] at h
    exact h.symm
  obtain ⟨τ, hτ, hwτ, -, hτB⟩ := QuantisationTheory.BVBFV.ClusterLimit.exists_isPatch (F := B)
    (T := Subtype.val '' O) (c.cover.isOpen.isOpenMap_subtype_val O hO)
    (fun z ⟨u, hu, huz⟩ => huz ▸ (hBs u hu).contDiffAt.contDiffWithinAt)
    (mem_image_of_mem _ hwO) (fun x y hxy => hinj w hwO ((hBd x).symm.trans (hxy.trans (hBd y))))
  have hτb : ∀ u : c.cover, τ u = b u := fun u => (hτB u).trans (congrFun hB u)
  have hval : map (Subtype.val : c.cover → EuclideanSpace ℝ (Fin n)) (𝓝 w) = 𝓝 w.1 :=
    c.cover.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq w
  have hmap : map b (𝓝 w) = 𝓝 v := by
    rw [show b = τ ∘ Subtype.val from (funext hτb).symm, ← map_map, hval, τ.map_nhds_eq hwτ, hτb,
      hbw]
  have hsrc : ∀ᶠ u : c.cover in 𝓝 w, u.1 ∈ τ.source :=
    continuous_subtype_val.continuousAt.eventually_mem (τ.open_source.mem_nhds hwτ)
  have hsrc' : ∀ᶠ u : c.cover in 𝓝 w, ∀ γ : c.Γ, γ • w = w → (γ • u).1 ∈ τ.source := by
    refine eventually_all.2 fun γ => ?_
    by_cases hγ : γ • w = w
    · exact ((hc γ).continuous.continuousAt.eventually (hγ.symm ▸ hsrc)).mono fun u hu _ => hu
    · exact Eventually.of_forall fun _ h => absurd h hγ
  refine ⟨_, hmap ▸ image_mem_map ((hO.eventually_mem hwO).and (heq.and (hsrc.and hsrc'))),
    fun e he hve heV le hle => ?_⟩
  choose L hL hLb using fun x : e.cover => (heV x.2).2
  have hLτ : ∀ x, (L x).1 = τ.symm x := fun x => by
    rw [← hLb x, ← hτb, τ.left_inv (hL x).2.2.1]
  have hψ : ∀ g : e.group, ∃ γ : c.Γ, (ρ γ : G) = k⁻¹ * g * k ∧ γ • w = w := fun g => by
    obtain ⟨γ, h₁, h₂⟩ := (hfρ w w ⟨k⁻¹ * g * k,
      mul_mem (mul_mem (inv_mem hk) (e.group_le g.2)) hk⟩).1 (by
        show (k⁻¹ * g * k) • (f w).1 = (f w).1
        rw [mul_smul, mul_smul, hkw, inv_smul_eq_iff, hkw]
        exact ((σ.rep_mem (Subgroup.inclusion le g) v hv).2.trans
          (congrArg σ.param ((hle g).1 ▸ (hle g).2))))
    exact ⟨γ, congrArg Subtype.val h₁, h₂⟩
  choose ψ hψ hψw using hψ
  have hLt : ∀ x : e.cover, x.1 ∈ τ.target := fun x => by
    rw [← hLb x, ← hτb]
    exact τ.map_source (hL x).2.2.1
  have hLs : ContMDiff (𝓡 n) (𝓡 n) ∞ L := (ContMDiff.subtypeVal_comp_iff _ _).1 fun x => by
    rw [show Subtype.val ∘ L = τ.symm ∘ Subtype.val from funext hLτ]
    exact ((hτ.contDiffOn_symm.contDiffAt (τ.open_target.mem_nhds (hLt x))).contMDiffAt).comp x
      (contMDiff_subtype_val x)
  have hLψ : ∀ (g : e.group) (x y : e.cover), y.1 = e.rep g x → L y = ψ g • L x :=
    fun g x y hy => Subtype.ext (by
      have hby : b (ψ g • L x) = y := by
        rw [(hL x).2.1 (Subgroup.inclusion le g) (ψ g) (hψ g) (hψw g), hLb, hy, (hle g).1]
      rw [hLτ, ← hby, ← hτb, τ.left_inv ((hL x).2.2.2 _ (hψw g))])
  have hLi : ∀ x : e.cover, Bijective (mfderiv (𝓡 n) (𝓡 n) L x) := fun x => by
    have h := mfderiv_comp x ((hb _ (hL x).1).mdifferentiableAt (by simp))
      (hLs.mdifferentiableAt (by simp))
    rw [show b ∘ L = Subtype.val from funext hLb, Manifold.mfderiv_opens_subtype_val] at h
    let D : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      (mfderiv (𝓡 n) (𝓡 n) L x :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).toLinearMap
    have hD : Injective D := fun y z hyz => (DFunLike.congr_fun h y).trans
      ((congrArg (mfderiv (𝓡 n) (𝓡 n) b (L x)) hyz).trans (DFunLike.congr_fun h z).symm)
    have hD' : Surjective D := LinearMap.injective_iff_surjective.1 hD
    exact ⟨hD, hD'⟩
  refine ⟨{
    f := (MonoidHom.mk' ψ fun g g' => hρ (Subtype.ext (by
      rw [map_mul, Subgroup.coe_mul, hψ, hψ, hψ, Subgroup.coe_mul]
      group))).comp e.groupEquiv.toMonoidHom
    injective_f := fun g g' h => e.groupEquiv.injective (Subtype.ext (by
      have h₁ := congrArg (fun γ => (ρ γ : G)) h
      exact mul_left_cancel (mul_right_cancel ((hψ _).symm.trans (h₁.trans (hψ _))))))
    lift := L
    isEmbedding_lift := ?_
    map_smul := fun γ x => Subtype.ext ?_
    proj_lift := fun x => ?_ }, hLs, fun x => ?_⟩
  · have hval : Topology.IsEmbedding fun x : e.cover => (L x).1 := by
      rw [show (fun x : e.cover => (L x).1) = fun x : e.cover => τ.symm x from funext hLτ]
      exact τ.symm.isOpenEmbedding_restrict.isEmbedding.comp
        (Topology.IsEmbedding.inclusion fun x hx => hLt ⟨x, hx⟩)
    exact Topology.IsEmbedding.of_comp hLs.continuous continuous_subtype_val hval
  · exact congrArg Subtype.val (hLψ (e.groupEquiv γ) x (γ • x) rfl)
  · obtain ⟨-, hK, hs⟩ := hspec (L x) (hL x).1
    refine (hfq (L x)).symm.trans ((hq.apply_eq_iff _ _).2
      ⟨(σ.shift (F (L x)))⁻¹ * k, mul_mem (inv_mem hK) hk, ?_⟩)
    show ((σ.shift (F (L x)))⁻¹ * k) • (f (L x)).1 = e.param x.1
    rw [mul_smul, show k • (f (L x)).1 = F (L x) from rfl, inv_smul_eq_iff, he, ← hLb x, hs]
  · exact hLi x

end Charts

section Atlases

open LieGroup

/-- Two reduced atlases of one space, even for different forms, have the same dimension, unless the
value is not taken. -/
theorem isReducedAtlas_dimension_eq {G : Type*} [Group G] {F K : Type w} {M : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [MulAction G M]
    {ν ν' : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G} {μ : G} {n m : ℕ}
    {𝒜 : Set (TopologicalOrbifold.Chart n (reducedSpace Φ μ))}
    {τ : (c : 𝒜) → (w : c.1.cover) → TangentSpace (𝓡 n) w [⋀^Fin 2]→L[ℝ] ℝ}
    {𝒜' : Set (TopologicalOrbifold.Chart m (reducedSpace Φ μ))}
    {τ' : (c : 𝒜') → (w : c.1.cover) → TangentSpace (𝓡 m) w [⋀^Fin 2]→L[ℝ] ℝ}
    (h : IsReducedAtlas J Φ μ ν τ) (h' : IsReducedAtlas J Φ μ ν' τ') (x : reducedSpace Φ μ) :
    n = m := by
  obtain ⟨c, hc, hxc⟩ := h.exists_mem_domain x
  obtain ⟨d, hd, hxd⟩ := h'.exists_mem_domain x
  obtain ⟨f, hf, hfq, -⟩ := h.exists_lift c hc
  obtain ⟨f', hf', hfq', -⟩ := h'.exists_lift d hd
  obtain ⟨w, hw⟩ := exists_chart_proj_eq hxc
  obtain ⟨v, hv⟩ := exists_chart_proj_eq hxd
  exact chart_dimension_eq (h.contMDiff_smul c hc) (h.exists_proj c hc) hf hfq
    (h'.contMDiff_smul d hd) (h'.exists_proj d hd) hf' hfq' (hv.trans hw.symm)

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] [TopologicalSpace M]
  [T2Space M] [ChartedSpace K M] [IsManifold J ∞ M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
  {ν : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G} {μ : G} {n : ℕ}
  {𝒜 : Set (TopologicalOrbifold.Chart n (reducedSpace Φ μ))}
  {τ : (c : 𝒜) → (w : c.1.cover) → TangentSpace (𝓡 n) w [⋀^Fin 2]→L[ℝ] ℝ}

/-- **The orbifold structure of a reduced space is unique**, with its two-form: under the
assumptions of reduction one reduced atlas contains all others. -/
theorem exists_isReducedAtlas_greatest (h : IsReducedAtlas J Φ μ ν τ)
    (hν : Manifold.IsSmoothForm J ν)
    (hinv : ∀ g : G, Manifold.pullback J J (fun x : M => g • x) ν = ν)
    (hΦ : ContMDiff J I ∞ Φ) (hΦs : ∀ (g : G) (x : M), Φ (g • x) = g * Φ x * g⁻¹)
    (hreg : ∀ x, Φ x = μ → Surjective (mfderiv J I Φ x))
    (hfree : ∀ x, Φ x = μ → Injective (infinitesimalAt (G := G) I J x))
    (horb : ∀ x, Φ x = μ → ∀ (ξ : E) (v : TangentSpace J x), momentDeriv I J Φ x v = 0 →
      (ν x).toBilin (infinitesimalAt (G := G) I J x ξ) v = 0) :
    ∃ (𝒞 : Set (TopologicalOrbifold.Chart n (reducedSpace Φ μ)))
      (σ : (c : 𝒞) → (w : c.1.cover) → TangentSpace (𝓡 n) w [⋀^Fin 2]→L[ℝ] ℝ),
      IsReducedAtlas J Φ μ ν σ ∧
        ∀ (𝒜 : Set (TopologicalOrbifold.Chart n (reducedSpace Φ μ)))
          (τ : (c : 𝒜) → (w : c.1.cover) → TangentSpace (𝓡 n) w [⋀^Fin 2]→L[ℝ] ℝ),
          IsReducedAtlas J Φ μ ν τ → ∃ hs : 𝒜 ⊆ 𝒞, ∀ c : 𝒜, σ ⟨c, hs c.2⟩ = τ c := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  set Γ : Subgroup G := Subgroup.centralizer ({μ} : Set G) with hΓ
  let π : {x : M // Φ x = μ} → reducedSpace Φ μ := Quotient.mk _
  have hq : Manifold.IsOrbitMap J Γ (Φ ⁻¹' {μ}) π := isOrbitMap_reducedSpace (I := I) hΦs
  let 𝒞 : Set (TopologicalOrbifold.Chart n (reducedSpace Φ μ)) := {c |
    (∀ γ : c.Γ, ContMDiff (𝓡 n) (𝓡 n) ∞ fun w : c.cover => γ • w) ∧
    (∀ z : {p : M // Φ p = μ}, Quotient.mk _ z ∈ c.domain →
      ∃ U ∈ 𝓝 z.1, ∃ s : M → c.cover, ContMDiffOn J (𝓡 n) ∞ s U ∧
        ∀ p : {p : M // Φ p = μ}, p.1 ∈ U → Quotient.mk _ p = c.proj (s p)) ∧
    ∃ f : c.cover → {p : M // Φ p = μ},
      ContMDiff (𝓡 n) J ∞ (fun w => (f w).1) ∧ (∀ w, Quotient.mk _ (f w) = c.proj w) ∧
      ∃ ρ : c.Γ →* Γ, Injective ρ ∧ ∀ w w' g, g • (f w).1 = (f w').1 ↔ ∃ γ, ρ γ = g ∧ γ • w = w'}
  choose hsm hpr f hf hfq ρ hρ hfρ using fun c : 𝒞 => c.2
  have hall : ∀ (c : 𝒞) (f' : c.1.cover → {p : M // Φ p = μ}),
      ContMDiff (𝓡 n) J ∞ (fun w => (f' w).1) → (∀ w, Quotient.mk _ (f' w) = c.1.proj w) →
        Manifold.pullback (𝓡 n) J (fun w => (f c w).1) ν =
          Manifold.pullback (𝓡 n) J (fun w => (f' w).1) ν := fun c f' hf' hfq' =>
    funext fun w => pullback_eq_of_mk_eq hν hinv hΦ hΦs hreg hfree horb isOpen_univ
      (hf c).contMDiffOn hf'.contMDiffOn (fun u _ => (hfq c u).trans (hfq' u).symm) (mem_univ w)
  have hsub : ∀ (𝒜 : Set (TopologicalOrbifold.Chart n (reducedSpace Φ μ)))
      (τ : (c : 𝒜) → (w : c.1.cover) → TangentSpace (𝓡 n) w [⋀^Fin 2]→L[ℝ] ℝ),
      IsReducedAtlas J Φ μ ν τ → 𝒜 ⊆ 𝒞 := fun 𝒜 τ h c hc =>
    ⟨h.contMDiff_smul c hc, h.exists_proj c hc, h.exists_lift c hc⟩
  refine ⟨𝒞, fun c => Manifold.pullback (𝓡 n) J (fun w => (f c w).1) ν,
    ⟨h.t2Space, fun x => ?_, fun c hc => hsm ⟨c, hc⟩, ?_, fun c hc => hpr ⟨c, hc⟩,
      fun c hc => ⟨_, hf ⟨c, hc⟩, hfq ⟨c, hc⟩, _, hρ ⟨c, hc⟩, hfρ ⟨c, hc⟩⟩, hall⟩,
    fun 𝒜 τ h => ⟨hsub 𝒜 τ h, fun c =>
      (h.eq_pullback c _ (hf ⟨c.1, hsub 𝒜 τ h c.2⟩) (hfq ⟨c.1, hsub 𝒜 τ h c.2⟩)).symm⟩⟩
  · obtain ⟨c, hc, hx⟩ := h.exists_mem_domain x
    exact ⟨c, hsub _ _ h hc, hx⟩
  · have hs : ∀ {k : ℕ} (s : Manifold.OrbifoldSection I J (EuclideanSpace ℝ (Fin k)) Γ (Φ ⁻¹' {μ})),
        ContMDiff (𝓡 k) J ∞ fun v : (s.chart hq).cover => s.param v := fun s v =>
      contMDiffAt_subtype_iff.2 (s.contMDiffOn_param.contMDiffAt (s.isOpen_V.mem_nhds v.2))
    intro c hc d hd x hxc hxd
    obtain ⟨z, rfl⟩ := Quotient.exists_rep x
    obtain ⟨k, -, hsec⟩ := exists_orbifoldSection hΦ hΦs hreg hfree
    obtain ⟨s, v, hv, hvz⟩ := hsec z z.2
    have hvz' : π ⟨s.param v, (s.proj_param v hv).1.1⟩ = π z := congrArg π (Subtype.ext hvz)
    obtain ⟨w, hw⟩ := exists_chart_proj_eq hxc
    obtain ⟨w', hw'⟩ := exists_chart_proj_eq hxd
    replace hw := hvz'.trans hw.symm
    replace hw' := hvz'.trans hw'.symm
    obtain rfl : n = k := chart_dimension_eq (c := c) (d := s.chart hq) (hsm ⟨c, hc⟩) (hpr ⟨c, hc⟩)
      (hf ⟨c, hc⟩) (hfq ⟨c, hc⟩) (s.contMDiff_chart_smul hq)
      (fun z hz => exists_contMDiffOn_proj hq s hz) (f' := fun v => ⟨s.param v, _⟩) (hs s)
      (fun v => rfl) (v := ⟨v, hv⟩) hw
    obtain ⟨N₁, hN₁, h₁⟩ := exists_transition_of_lift hq (hsm ⟨c, hc⟩) (hpr ⟨c, hc⟩)
      (hf ⟨c, hc⟩) (hfq ⟨c, hc⟩) (hρ ⟨c, hc⟩) (hfρ ⟨c, hc⟩) hv hw
    obtain ⟨N₂, hN₂, h₂⟩ := exists_transition_of_lift hq (hsm ⟨d, hd⟩) (hpr ⟨d, hd⟩)
      (hf ⟨d, hd⟩) (hfq ⟨d, hd⟩) (hρ ⟨d, hd⟩) (hfρ ⟨d, hd⟩) hv hw'
    obtain ⟨e, he, hve, heV, le, hle⟩ := s.exists_restrict hv (inter_mem hN₁ hN₂)
    obtain ⟨t₁, ht₁, ht₁'⟩ := h₁ e he hve (fun w hw => ⟨(heV hw).1, (heV hw).2.1⟩) le hle
    obtain ⟨t₂, ht₂, ht₂'⟩ := h₂ e he hve (fun w hw => ⟨(heV hw).1, (heV hw).2.2⟩) le hle
    have heC : e.chart hq ∈ 𝒞 := ⟨e.contMDiff_chart_smul hq,
      fun z hz => exists_contMDiffOn_proj hq e hz,
      fun v => ⟨e.param v, (e.proj_param v v.2).1.1⟩, hs e, fun v => rfl,
      AdditionalLemmas.exists_chart_hom hq e⟩
    have key : ∀ (d : 𝒞) (t : (e.chart hq).Transition d.1), ContMDiff (𝓡 n) (𝓡 n) ∞ t.lift →
        Manifold.pullback (𝓡 n) (𝓡 n) t.lift (Manifold.pullback (𝓡 n) J (fun w => (f d w).1) ν) =
          Manifold.pullback (𝓡 n) J (fun w => (f ⟨_, heC⟩ w).1) ν := fun d t ht => by
      rw [pullback_pullback_opens (hf d) ht]
      exact (hall ⟨_, heC⟩ (fun v => f d (t.lift v)) ((hf d).comp ht) fun v =>
        (hfq d _).trans (t.proj_lift v)).symm
    exact ⟨_, heC, ⟨⟨v, hve⟩, congrArg π (Subtype.ext ((congrFun he v).trans hvz))⟩, t₁, t₂,
      ⟨ht₁, ht₁', key ⟨c, hc⟩ t₁ ht₁⟩, ht₂, ht₂', key ⟨d, hd⟩ t₂ ht₂⟩

omit [ContMDiffSMul I J ∞ G M] in
/-- At a regular value of the moment map of a quasi-Hamiltonian space one reduced atlas contains all
others, with their two-forms. -/
theorem exists_greatest_reducedAtlas (m : OrthogonalStructure I G)
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (h : IsQuasiHamiltonian J m ν Φ)
    (hreg : Manifold.IsRegularValueOn J I Φ μ univ) :
    ∃ (n : ℕ) (𝒞 : Set (TopologicalOrbifold.Chart n (reducedSpace Φ μ)))
      (σ : (c : 𝒞) → (w : c.1.cover) → TangentSpace (𝓡 n) w [⋀^Fin 2]→L[ℝ] ℝ),
      IsReducedAtlas J Φ μ ν σ ∧
        ∀ (𝒜 : Set (TopologicalOrbifold.Chart n (reducedSpace Φ μ)))
          (τ : (c : 𝒜) → (w : c.1.cover) → TangentSpace (𝓡 n) w [⋀^Fin 2]→L[ℝ] ℝ),
          IsReducedAtlas J Φ μ ν τ → ∃ hs : 𝒜 ⊆ 𝒞, ∀ c : 𝒜, σ ⟨c, hs c.2⟩ = τ c := by
  have := h.contMDiffSMul
  have hs : ∀ x, Φ x = μ → Surjective (mfderiv J I Φ x) := fun x hx => (hreg x trivial hx).2
  have hfree : ∀ x, Φ x = μ → Injective (infinitesimalAt (G := G) I J x) := fun x hx =>
    h.injective_infinitesimalAt hm (hs x hx)
  have horb : ∀ x, Φ x = μ → ∀ (ξ : E) (v : TangentSpace J x), momentDeriv I J Φ x v = 0 →
      (ν x).toBilin (infinitesimalAt (G := G) I J x ξ) v = 0 := fun x _ ξ v hv =>
    h.toBilin_infinitesimalAt_eq_zero ξ hv
  obtain ⟨n, 𝒜, τ, hA, -⟩ := exists_isReducedAtlas h.isSmoothForm h.pullback_smul
    h.contMDiff_momentMap h.momentMap_smul hs hfree horb
  exact ⟨n, exists_isReducedAtlas_greatest hA h.isSmoothForm h.pullback_smul h.contMDiff_momentMap
    h.momentMap_smul hs hfree horb⟩

end Atlases

end FurtherNotions.ReducedAtlas
