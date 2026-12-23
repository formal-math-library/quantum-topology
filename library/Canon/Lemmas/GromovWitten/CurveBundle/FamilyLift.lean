/-
Lifts of ball families into a model family, with maps into the total space.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.IsoClasses
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Extend
import Canon.Lemmas.StableMappingClass.Recon.Framed.Family

/-!
# Lifts of ball families with maps into the total space

A ball family of any dimension through a curve of a model family is near it the pull-back of the
model family.  The isomorphisms of the fibres, as maps into the total space of the ball family, are
continuous in the parameter on the core.

## Main results

* `StableMappingClass.Moduli.CoverDiscs.Normalises.exists_lift_total`: lifts into the model family.
* `StableMappingClass.Moduli.CoverDiscs.Normalises.exists_lift_slice`: lifts into a slice of it.
-/

open Set Metric Filter Topology Function StableMappingClass.Recon
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n k : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C} {f : C.carrier → ℂ}
  {P : Finset C.carrier} {r : ℂ}

/-- **A ball family through a curve of the model family lifts**, by isomorphisms `i b` into its
total space which are continuous on the core. -/
theorem Normalises.exists_lift_total (hF : F.Normalises f P r) (hf0 : ∀ p ∈ P, f p = 0)
    (hN : ∃ f P r, F.Normalises f P r) {a : Fin F.paramDim → ℂ} (ha : ‖F.paramEquiv a‖ < 1 / 8)
    (hdim : hF.HasExpectedDimension (F.familyParam a) (F.norm_familyParam_lt a))
    (B : BallFamilyData g n k)
    {e₀ : RiemannSurface.Biholomorph (F.curveFamily hN a).carrier (B.curve (ballCentre k)).carrier}
    (he₀ : IsNodalIso (F.curveFamily hN a) (B.curve (ballCentre k)) e₀) :
    ∃ (ψ : (Fin k → ℂ) → Fin F.paramDim → ℂ)
      (i : ∀ b, (F.curveFamily hN (ψ b)).carrier → B.total), ψ 0 = a ∧
      (∀ᶠ b in 𝓝 0, DifferentiableAt ℂ ψ b ∧ ∃ hb e,
        IsNodalIso (F.curveFamily hN (ψ b)) (B.curve ⟨b, hb⟩) e ∧
          ∀ y, i b y = B.incl ⟨b, hb⟩ (e.toEquiv y)) ∧
      ∀ x ∈ F.core, Tendsto (fun q : (Fin k → ℂ) × C.carrier =>
          i q.1 (F.corePoint (F.familyParam (ψ q.1)) (F.norm_familyParam_lt _) q.2)) (𝓝 (0, x))
        (𝓝 (B.incl _ (e₀.toEquiv
          (F.corePoint (F.familyParam a) (F.norm_familyParam_lt a) x)))) := by
  obtain ⟨ρ, hρ, δ, hδ, w, hs, L, hwd, hw0, hLc, hL0, hfib⟩ :=
    hF.exists_lift hf0 (F.norm_familyParam_lt a) hdim B.curve B.nodes_eq B.mdifferentiable_proj
      B.surjective_mfderiv B.isCompact_preimage B.isSection_sect B.isFibre_incl he₀
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.1.ne'
  have hmem : ∀ b ∈ ball (0 : Fin k → ℂ) δ,
      (ρ : ℂ)⁻¹ • b ∈ unitBall k ∧ (ρ : ℂ) • ((ρ : ℂ)⁻¹ • b) = b := fun b hb =>
    exists_mem_unitBall_smul hρ.1 ((mem_ball_zero_iff.1 hb).trans_le hδ.2)
  have hparam : ∀ b ∈ ball (0 : Fin k → ℂ) δ, F.familyParam (F.paramEquiv.symm (w b)) = w b :=
    fun b hb => by
      rw [F.familyParam_eq, ContinuousLinearEquiv.apply_symm_apply]
      rw [ContinuousLinearEquiv.apply_symm_apply]
      have := hs.norm_lt _ (hmem b hb).1
      rwa [(hmem b hb).2] at this
  -- the map of one fibre
  have key : ∀ b ∈ ball (0 : Fin k → ℂ) δ, ∀ u (hu : ‖u‖ < 1 / 8), u = w b →
      ∃ i : (F.curve u hN hu).carrier → B.total,
        (∃ hb e, IsNodalIso (F.curve u hN hu) (B.curve ⟨b, hb⟩) e ∧
          ∀ y, i y = B.incl ⟨b, hb⟩ (e.toEquiv y)) ∧
        ∀ x : F.core, i (F.ofCore u hu x) = L (F.coreSection hs x ((ρ : ℂ)⁻¹ • b)) := by
    intro b hb u hu hub
    obtain ⟨h₁, h₂⟩ := hmem b hb
    obtain rfl : u = w ((ρ : ℂ) • ((ρ : ℂ)⁻¹ • b)) := hub.trans (congrArg w h₂.symm)
    have hb1 : b ∈ ball (0 : Fin k → ℂ) 1 := ball_subset_ball (hδ.2.trans hρ.2) hb
    obtain ⟨e, he, hei⟩ := hfib ⟨_, h₁⟩ ⟨b, hb1⟩ h₂ hb
    exact ⟨_, ⟨hb1, e, he, fun y => rfl⟩, fun x =>
      (hei _).trans (congrArg L (F.coreSection_eq hs x ⟨_, h₁⟩).symm)⟩
  have hex : ∀ b : Fin k → ℂ, ∃ i : (F.curveFamily hN (F.paramEquiv.symm (w b))).carrier → B.total,
      b ∈ ball (0 : Fin k → ℂ) δ →
        (∃ hb e, IsNodalIso (F.curveFamily hN (F.paramEquiv.symm (w b))) (B.curve ⟨b, hb⟩) e ∧
          ∀ y, i y = B.incl ⟨b, hb⟩ (e.toEquiv y)) ∧
        ∀ x : F.core, i (F.ofCore _ (F.norm_familyParam_lt _) x) =
          L (F.coreSection hs x ((ρ : ℂ)⁻¹ • b)) := fun b => by
    by_cases hb : b ∈ ball (0 : Fin k → ℂ) δ
    · exact (key b hb _ (F.norm_familyParam_lt _) (hparam b hb)).imp fun i hi _ => hi
    · exact ⟨fun _ => L (F.coreSection hs F.nonempty_core.some 0), fun h => absurd h hb⟩
  choose i hi using hex
  refine ⟨fun b => F.paramEquiv.symm (w b), i, ?_, ?_, fun x hx => ?_⟩
  · simp only [hw0, F.familyParam_eq ha, ContinuousLinearEquiv.symm_apply_apply]
  · filter_upwards [ball_mem_nhds (0 : Fin k → ℂ) hδ.1] with b hb
    exact ⟨F.paramEquiv.symm.differentiableAt.comp b (hwd.differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball hδ.2 hb))), (hi b hb).1⟩
  -- the unit ball times the core, scaled
  let E : unitBall k × F.core → (Fin k → ℂ) × C.carrier :=
    Prod.map (fun u => (ρ : ℂ) • (u : Fin k → ℂ)) Subtype.val
  have hE : IsOpenEmbedding E :=
    (((Homeomorph.smulOfNeZero (ρ : ℂ) hρ0).isOpenEmbedding.comp
      (unitBall k).2.isOpenEmbedding_subtypeVal).prodMap F.core.2.isOpenEmbedding_subtypeVal)
  let z : unitBall k := ⟨0, mem_ball_self one_pos⟩
  have hE0 : E (z, ⟨x, hx⟩) = (0, x) := Prod.ext (smul_zero _) rfl
  let S : unitBall k × F.core → F.TotalSpace hs := fun p => F.coreSection hs p.2 p.1
  have hS : Continuous S := by
    have h : S = fun p => F.toTotal hs ((F.family hs).inl p) := funext fun p => dif_pos p.1.2
    rw [h]
    exact (F.contMDiff_toTotal hs).1.continuous.comp (F.family hs).isOpenEmbedding_inl.continuous
  have hproj : ∀ p, F.totalProj hs (S p) = (p.1 : Fin k → ℂ) := fun p =>
    (congrArg (F.totalProj hs) (F.coreSection_eq hs p.2 p.1)).trans
      ((F.range_totalIncl hs p.1).subset (mem_range_self _))
  have hLS : ContinuousAt (fun p => L (S p)) (z, ⟨x, hx⟩) := by
    refine ContinuousAt.comp (hLc.continuousAt ?_) hS.continuousAt
    refine (isOpen_ball.preimage
      ((F.contMDiff_totalProj hs).continuous.const_smul (ρ : ℂ))).mem_nhds ?_
    show (ρ : ℂ) • F.totalProj hs (S (z, ⟨x, hx⟩)) ∈ ball 0 δ
    rw [hproj, show (ρ : ℂ) • (z : Fin k → ℂ) = 0 from smul_zero _]
    exact mem_ball_self hδ.1
  rw [← hE0, ← hE.map_nhds_eq, tendsto_map'_iff]
  have hlim : L (S (z, ⟨x, hx⟩)) =
      B.incl _ (e₀.toEquiv (F.corePoint (F.familyParam a) (F.norm_familyParam_lt a) x)) := by
    rw [F.corePoint_eq _ hx]
    exact hL0 ⟨x, hx⟩
  rw [← hlim]
  refine hLS.tendsto.congr' ?_
  have hball : ∀ᶠ p in 𝓝 (z, (⟨x, hx⟩ : F.core)), (ρ : ℂ) • (p.1 : Fin k → ℂ) ∈ ball 0 δ := by
    have hc : Continuous fun p : unitBall k × F.core => (ρ : ℂ) • (p.1 : Fin k → ℂ) := by fun_prop
    refine hc.continuousAt.eventually (isOpen_ball.mem_nhds ?_)
    show (ρ : ℂ) • (z : Fin k → ℂ) ∈ ball 0 δ
    rw [show (ρ : ℂ) • (z : Fin k → ℂ) = 0 from smul_zero _]
    exact mem_ball_self hδ.1
  filter_upwards [hball] with p hp
  have h := (hi _ hp).2 p.2
  rw [inv_smul_smul₀ hρ0] at h
  refine h.symm.trans (congrArg (i _) ?_)
  exact (F.corePoint_eq _ p.2.2).symm

/-- **Ball families lift into a slice** of the model family onto which it retracts, by isomorphisms
of one class that tend to the identity. -/
theorem Normalises.exists_lift_slice {d : ℕ} {G : Type*} [One G] (hF : F.Normalises f P r)
    (hf0 : ∀ p ∈ P, f p = 0) (hN : ∃ f P r, F.Normalises f P r)
    (hdim : hF.HasExpectedDimension (F.familyParam 0) (F.norm_familyParam_lt 0))
    {h : ∀ a, C.carrier → (F.curveFamily hN a).carrier} (hh : ∀ a, ∀ x ∈ F.testSet (3 / 2),
      h a x = F.corePoint (F.familyParam a) (F.norm_familyParam_lt a) x)
    (hspecial : Disjoint (F.testSet (3 / 2)) (C.branchSet ∪ range C.mark))
    {cls : ∀ a b, RiemannSurface.Biholomorph (F.curveFamily hN a).carrier
      (F.curveFamily hN b).carrier → G}
    (hone : ∀ (p p' : ℕ → Fin F.paramDim → ℂ) (e : ∀ k, RiemannSurface.Biholomorph
        (F.curveFamily hN (p k)).carrier (F.curveFamily hN (p' k)).carrier),
      Tendsto p atTop (𝓝 0) → Tendsto p' atTop (𝓝 0) → (∀ k, IsNodalIso _ _ (e k)) →
      (∀ k, cls _ _ (e k) = 1) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
        TendsToIso atTop h (p := p ∘ φ) (p' := p' ∘ φ) (fun k => ⇑(e (φ k)).toEquiv) id)
    {O : Set (Fin F.paramDim → ℂ)} (hO : IsOpen O) (h0O : 0 ∈ O) {S : Set (Fin d → ℂ)}
    {σ : (Fin d → ℂ) → Fin F.paramDim → ℂ} (hσ : ContinuousAt σ 0) (hσ0 : σ 0 = 0)
    {lift : (Fin F.paramDim → ℂ) → Fin d → ℂ} (hlift : DifferentiableOn ℂ lift O)
    (hlift0 : lift 0 = 0) (hS : MapsTo lift O S)
    (hretract : ∀ w ∈ O, ∃ e, IsNodalIso (F.curveFamily hN (σ (lift w))) (F.curveFamily hN w) e ∧
      cls _ _ e = 1) (B : BallFamilyData g n k)
    {e₀ : RiemannSurface.Biholomorph (F.curveFamily hN 0).carrier (B.curve (ballCentre k)).carrier}
    (he₀ : IsNodalIso (F.curveFamily hN 0) (B.curve (ballCentre k)) e₀) :
    ∃ (ψ : (Fin k → ℂ) → Fin d → ℂ) (i : ∀ b, (F.curveFamily hN (σ (ψ b))).carrier → B.total),
      ψ 0 = 0 ∧
      (∀ᶠ b in 𝓝 0, DifferentiableAt ℂ ψ b ∧ ψ b ∈ S ∧ ∃ hb e,
        IsNodalIso (F.curveFamily hN (σ (ψ b))) (B.curve ⟨b, hb⟩) e ∧
          ∀ y, i b y = B.incl ⟨b, hb⟩ (e.toEquiv y)) ∧
      ∀ x ∈ F.testSet (3 / 2), Tendsto (fun q : (Fin k → ℂ) × C.carrier =>
          i q.1 (F.corePoint (F.familyParam (σ (ψ q.1))) (F.norm_familyParam_lt _) q.2)) (𝓝 (0, x))
        (𝓝 (B.incl _ (e₀.toEquiv
          (F.corePoint (F.familyParam 0) (F.norm_familyParam_lt 0) x)))) := by
  classical
  obtain ⟨W, i, hW0, hW, hi⟩ := hF.exists_lift_total hf0 hN (a := 0) (by simp) hdim B he₀
  have hWc : Tendsto W (𝓝 0) (𝓝 0) := by
    have := hW.self_of_nhds.1.continuousAt
    rwa [ContinuousAt, hW0] at this
  have hWO : ∀ᶠ b in 𝓝 0, W b ∈ O := hWc.eventually (hO.eventually_mem h0O)
  have hex : ∀ b, ∃ e : (F.curveFamily hN (σ (lift (W b)))).carrier →
      (F.curveFamily hN (W b)).carrier, W b ∈ O → ∃ e',
        IsNodalIso (F.curveFamily hN (σ (lift (W b)))) (F.curveFamily hN (W b)) e' ∧
          cls _ _ e' = 1 ∧ ∀ y, e y = e'.toEquiv y := fun b => by
    by_cases hb : W b ∈ O
    · obtain ⟨e, he, hc⟩ := hretract _ hb
      exact ⟨_, fun _ => ⟨e, he, hc, fun y => rfl⟩⟩
    · exact ⟨fun _ => F.corePoint _ _ (F.nonempty_core.some : C.carrier), fun h => absurd h hb⟩
  choose e he using hex
  refine ⟨fun b => lift (W b), fun b y => i b (e b y), by simp only [hW0, hlift0], ?_,
    fun x hx => ?_⟩
  · filter_upwards [hW, hWO] with b ⟨h₁, hb, e₁, he₁, hi₁⟩ hbO
    obtain ⟨e', he', -, hee'⟩ := he b hbO
    refine ⟨(hlift.differentiableAt (hO.mem_nhds hbO)).comp b h₁, hS hbO, hb, biholTrans e' e₁,
      he'.trans he₁, fun y => ?_⟩
    rw [hi₁, hee']
    rfl
  intro V hV
  have hc := F.testSet_subset_core (by norm_num) hx
  obtain ⟨N₁, hN₁, N₂, hN₂, hN₁₂⟩ := mem_nhds_prod_iff.1 (hi x hc hV)
  have hE := (F.isOpen_testSet (ρ := 3 / 2) (by norm_num)).mem_nhds hx
  suffices hnear : ∀ᶠ q : (Fin k → ℂ) × C.carrier in 𝓝 (0, x), W q.1 ∈ O →
      e q.1 (F.corePoint _ (F.norm_familyParam_lt _) q.2) ∈ h (W q.1) '' (N₂ ∩ F.testSet (3 / 2)) by
    refine mem_map.2 ?_
    filter_upwards [hnear, (continuous_fst.tendsto (0, x)).eventually hWO,
      (continuous_fst.tendsto (0, x)).eventually hN₁] with q hq hqO hqN
    obtain ⟨y, ⟨hy, hyE⟩, hyq⟩ := hq hqO
    rw [hh _ _ hyE] at hyq
    show i q.1 (e q.1 _) ∈ V
    rw [← hyq]
    exact hN₁₂ (mk_mem_prod hqN hy)
  have := C.compactSpace
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ C.carrier
  by_contra hne
  simp only [not_eventually, Classical.not_imp] at hne
  obtain ⟨q, hq, hbad⟩ := exists_seq_forall_of_frequently hne
  have hq₁ : Tendsto (fun j => W (q j).1) atTop (𝓝 0) :=
    hWc.comp ((continuous_fst.tendsto (0, x)).comp hq)
  choose e' he' hcls hee' using fun j => he (q j).1 (hbad j).1
  have hl : ContinuousAt lift 0 := hlift.continuousOn.continuousAt (hO.mem_nhds h0O)
  have hσl : Tendsto (fun w => σ (lift w)) (𝓝 0) (𝓝 0) := by
    have : ContinuousAt (fun w => σ (lift w)) 0 := ContinuousAt.comp (by rwa [hlift0]) hl
    rwa [ContinuousAt, hlift0, hσ0] at this
  obtain ⟨φ, hφ, hlim⟩ := hone _ _ e' (hσl.comp hq₁) hq₁ he' hcls
  obtain ⟨N, hN', hev⟩ := hlim x (disjoint_left.1 hspecial hx) _ (inter_mem hN₂ hE)
  have hq₂ : Tendsto (fun j => (q (φ j)).2) atTop (𝓝 x) :=
    (continuous_snd.tendsto (0, x)).comp (hq.comp hφ.tendsto_atTop)
  obtain ⟨j, hj, hjN, hjE⟩ := (hev.and ((hq₂.eventually hN').and (hq₂.eventually hE))).exists
  refine (hbad (φ j)).2 ?_
  have := hj hjN
  simp only [hh _ _ hjE, comp_apply] at this
  exact mem_of_eq_of_mem (hee' _ _) this

end StableMappingClass.Moduli.CoverDiscs
