import Canon.Lemmas.HandleCalculus.Gamma4.SignFlow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Straightening a path of maps near a compact set which they fix

Let maps depending on a parameter in the unit interval fix a compact set `K`, with derivatives at
`K` joined to the identity by segments of invertible maps, and let the two ends be the identity
near `K`.  The field of velocities of the segments of maps integrates to isotopies, parameter by
parameter, after which the maps are the identity near `K`; the isotopies at the two ends are
trivial.

## Main result

* `HandleCalculus.Gamma4.exists_straighten_family`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace HandleCalculus.Gamma4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The velocities of the segments from a path of maps to the identity, near a compact set which
the maps fix, extend to a compactly supported field that does not move the parameter. -/
theorem exists_segmentField {f : ℝ → E → E} {O : Set E} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ (fun q : ℝ × E => f q.1 q.2) (univ ×ˢ O)) {K : Set E} (hK : IsCompact K)
    (hKO : K ⊆ O) (hfix : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, f p x = x)
    (hsum : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1,
      Injective ((1 - s) • fderiv ℝ (f p) x + s • ContinuousLinearMap.id ℝ E))
    {W : Set E} (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ w : ℝ × (ℝ × E) → ℝ × E, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ (∀ q, (w q).1 = 0) ∧
      (∃ C, IsCompact C ∧ C ⊆ W ∧ ∀ s p y, y ∉ C → w (s, (p, y)) = 0) ∧
      ∃ O', IsOpen O' ∧ K ⊆ O' ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ∈ O',
        w (s, (p, (1 - s) • f p x + s • x)) = (0, x - f p x) := by
  set Z : Set (ℝ × (ℝ × E)) := {z | z.2.2 ∈ O}
  have hZ : IsOpen Z := hO.preimage (continuous_snd.comp continuous_snd)
  have hfp : ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × E) => f z.2.1 z.2.2) Z :=
    hf.comp contDiff_snd.contDiffOn fun z hz => ⟨mem_univ _, hz⟩
  let F : ℝ × (ℝ × E) → E := fun z => (1 - z.1) • f z.2.1 z.2.2 + z.1 • z.2.2
  have hF : ContDiffOn ℝ ∞ F Z := ((contDiff_const.sub contDiff_fst).contDiffOn.smul hfp).add
    (contDiff_fst.smul (contDiff_snd.comp contDiff_snd)).contDiffOn
  let G : ℝ × (ℝ × E) → ℝ × (ℝ × E) := fun z => (z.1, (z.2.1, F z))
  have hG : ContDiffOn ℝ ∞ G Z := contDiff_fst.contDiffOn.prodMk
    ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk hF)
  set T : Set (ℝ × (ℝ × E)) := Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ K)
  have hT : IsCompact T := isCompact_Icc.prod (isCompact_Icc.prod hK)
  have hTZ : T ⊆ Z := fun z hz => hKO hz.2.2
  have hGT : ∀ z ∈ T, G z = z := fun z hz => by
    simp only [G, F, hfix _ hz.2.1 _ hz.2.2, sub_smul, one_smul, sub_add_cancel]
  have hker : ∀ z ∈ T, Injective (fderiv ℝ G z) := by
    rintro ⟨s, p, x⟩ ⟨hs, hp, hx⟩
    have hn := hZ.mem_nhds (show ((s, p, x) : ℝ × (ℝ × E)) ∈ Z from hKO hx)
    have hdF := ((hF.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
    have hdG := ((hG.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
    have hfx : DifferentiableAt ℝ (f p) x :=
      ((hf.contDiffAt ((isOpen_univ.prod hO).mem_nhds
        (show ((p, x) : ℝ × E) ∈ (univ : Set ℝ) ×ˢ O from ⟨mem_univ _, hKO hx⟩))).comp x
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hinc : HasFDerivAt (fun y : E => ((s, p, y) : ℝ × (ℝ × E)))
        ((ContinuousLinearMap.inr ℝ ℝ (ℝ × E)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
      (hasFDerivAt_prodMk_right s (p, x)).comp x (hasFDerivAt_prodMk_right p x)
    have hsl := (hdF.comp x hinc).unique
      ((hfx.hasFDerivAt.fun_const_smul (1 - s)).fun_add ((hasFDerivAt_id x).fun_const_smul s))
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hdG' := hdG.unique (hasFDerivAt_fst.prodMk
      (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := E)).comp _ hasFDerivAt_snd).prodMk hdF))
    rw [hdG'] at hv
    obtain ⟨v₁, v₂, u⟩ := v
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', Prod.mk_eq_zero] at hv
    obtain ⟨rfl, rfl, hu⟩ := hv
    have : ((1 - s) • fderiv ℝ (f p) x + s • ContinuousLinearMap.id ℝ E) u = 0 := by
      rw [← hsl]; exact hu
    rw [(injective_iff_map_eq_zero _).1 (hsum p hp x hx s hs) u this]
    rfl
  have hinj : InjOn G T := fun a ha b hb h => by rwa [hGT a ha, hGT b hb] at h
  have hstrict : ∀ z ∈ Z, Injective (fderiv ℝ G z) →
      ∃ L : (ℝ × (ℝ × E)) ≃L[ℝ] (ℝ × (ℝ × E)),
        HasFDerivAt G (L : ℝ × (ℝ × E) →L[ℝ] ℝ × (ℝ × E)) z := fun z hz hi => by
    let L := LinearEquiv.ofInjectiveEndo (fderiv ℝ G z).toLinearMap hi
    exact ⟨L.toContinuousLinearEquiv,
      (((hG.contDiffAt (hZ.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)⟩
  have hloc : ∀ z ∈ T, ∃ U ∈ 𝓝 z, InjOn G U := fun z hz => by
    obtain ⟨L, hL⟩ := hstrict z (hTZ hz) (hker z hz)
    have hs := (hG.contDiffAt (hZ.mem_nhds (hTZ hz))).hasStrictFDerivAt' hL (by simp)
    exact ⟨_, (hs.toOpenPartialHomeomorph G).open_source.mem_nhds
      hs.mem_toOpenPartialHomeomorph_source, (hs.toOpenPartialHomeomorph G).injOn⟩
  obtain ⟨U, hU, hTU, hUinj⟩ := hinj.exists_isOpen_superset hT
    (fun z hz => (hG.contDiffAt (hZ.mem_nhds (hTZ hz))).continuousAt) hloc
  set U' : Set (ℝ × (ℝ × E)) := U ∩ (Z ∩ fderiv ℝ G ⁻¹' {A | Injective A})
  have hU' : IsOpen U' := hU.inter ((hG.continuousOn_fderiv_of_isOpen hZ
    (by simp)).isOpen_inter_preimage hZ ContinuousLinearMap.isOpen_injective)
  have hTU' : T ⊆ U' := fun z hz => ⟨hTU hz, hTZ hz, hker z hz⟩
  have hinj' : InjOn G U' := hUinj.mono inter_subset_left
  set Gi := invFunOn G U'
  have hGi : ∀ z ∈ U', Gi (G z) = z := hinj'.leftInvOn_invFunOn
  have hVo : IsOpen (G '' U') := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨L, hL⟩ := hstrict z hz.2.1 hz.2.2
    rw [← ((hG.contDiffAt (hZ.mem_nhds hz.2.1)).hasStrictFDerivAt' hL
      (by simp)).map_nhds_eq_of_equiv]
    exact image_mem_map (hU'.mem_nhds hz)
  let vel : ℝ × (ℝ × E) → E := fun y => (Gi y).2.2 - f (Gi y).2.1 (Gi y).2.2
  have hvel : ∀ y ∈ G '' U', ContDiffAt ℝ ∞ vel y := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨L, hL⟩ := hstrict z hz.2.1 hz.2.2
    have hc := hG.contDiffAt (hZ.mem_nhds hz.2.1)
    have hli := hc.to_localInverse hL (by simp)
    have hGiG : ContDiffAt ℝ ∞ Gi (G z) := by
      refine hli.congr_of_eventuallyEq ?_
      filter_upwards [hli.continuousAt.preimage_mem_nhds
          (show U' ∈ 𝓝 (hc.localInverse hL (by simp) (G z)) by
            rw [hc.localInverse_apply_image hL (by simp)]; exact hU'.mem_nhds hz),
        (hc.hasStrictFDerivAt' hL (by simp)).eventually_right_inverse] with y hy hy'
      conv_lhs => rw [← hy']
      exact hGi _ hy
    have hq : ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × E) => q.2.2 - f q.2.1 q.2.2) (Gi (G z)) := by
      rw [hGi z hz]
      exact (contDiffAt_snd.snd').sub (hfp.contDiffAt (hZ.mem_nhds hz.2.1)) |>.of_le le_rfl
    exact hq.comp (G z) hGiG
  have hWo : IsOpen {z : ℝ × (ℝ × E) | z.2.2 ∈ W} :=
    hW.preimage (continuous_snd.comp continuous_snd)
  obtain ⟨C₁, hC₁, hTC, hC₁s⟩ := exists_compact_between hT (hVo.inter hWo)
    fun z hz => ⟨⟨z, hTU' hz, hGT z hz⟩, hKW hz.2.2⟩
  obtain ⟨c, hc1, hc0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘(ℝ, ℝ × (ℝ × E))) (n := (⊤ : ℕ∞)) hT.isClosed hTC
  obtain ⟨V, hV, hTV, hcV⟩ := eventually_nhdsSet_iff_exists.1 hc1
  let w : ℝ × (ℝ × E) → ℝ × E := fun y => (0, c y • vel y)
  have hw : ContDiff ℝ ∞ w := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ G '' U'
    · exact contDiffAt_const.prodMk (c.contMDiff.contDiff.contDiffAt.smul (hvel y hy))
    · refine (contDiffAt_const (c := (0 : ℝ × E))).congr_of_eventuallyEq ?_
      filter_upwards [hC₁.isClosed.isOpen_compl.mem_nhds
        (show y ∈ C₁ᶜ from fun h => hy (hC₁s h).1)] with z hz
      simp [w, hc0 z hz]
  refine ⟨w, hw, HasCompactSupport.intro hC₁ fun y hy => by simp [w, hc0 y hy], fun q => rfl,
    ⟨(fun y : ℝ × (ℝ × E) => y.2.2) '' C₁, hC₁.image (continuous_snd.comp continuous_snd),
      image_subset_iff.2 fun y hy => (hC₁s hy).2, fun s p y hy => by
        simp [w, hc0 _ fun h => hy ⟨(s, (p, y)), h, rfl⟩]⟩, ?_⟩
  set N : Set (ℝ × (ℝ × E)) := U' ∩ G ⁻¹' V
  have hN : IsOpen N :=
    (hG.continuousOn.mono fun z hz => hz.2.1).isOpen_inter_preimage hU' hV
  have hTN : T ⊆ N := fun z hz => ⟨hTU' hz, by
    show G z ∈ V
    rw [hGT z hz]
    exact hTV hz⟩
  obtain ⟨A, B, -, hB, hIA, hKB, hAB⟩ :=
    generalized_tube_lemma isCompact_Icc (isCompact_Icc.prod hK) hN hTN
  obtain ⟨B₁, B₂, -, hB₂, hIB, hKB₂, hBB⟩ := generalized_tube_lemma isCompact_Icc hK hB hKB
  refine ⟨B₂, hB₂, hKB₂, fun s hs p hp x hx => ?_⟩
  have hz : ((s, p, x) : ℝ × (ℝ × E)) ∈ N :=
    hAB (show (s, (p, x)) ∈ A ×ˢ B from ⟨hIA hs, hBB (show (p, x) ∈ B₁ ×ˢ B₂ from ⟨hIB hp, hx⟩)⟩)
  show ((0 : ℝ), c (G (s, p, x)) • vel (G (s, p, x))) = _
  rw [hcV _ hz.2, one_smul]
  simp only [vel, hGi _ hz.1]

/-- **Straightening a path of maps.** If maps fix a compact set, with derivatives there joined to
the identity by segments of invertible maps, and the ends of the path are the identity near it,
then isotopies fixing the set, trivial at both ends and supported in a given neighbourhood, end by
making all maps the identity near the set. -/
theorem exists_straighten_family {f : ℝ → E → E} {O : Set E} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ (fun q : ℝ × E => f q.1 q.2) (univ ×ˢ O)) {K : Set E} (hK : IsCompact K)
    (hKO : K ⊆ O) (hfix : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, f p x = x)
    (hsum : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1,
      Injective ((1 - s) • fderiv ℝ (f p) x + s • ContinuousLinearMap.id ℝ E))
    (hend : ∀ᶠ x in 𝓝ˢ K, f 0 x = x ∧ f 1 x = x)
    {W : Set E} (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ Θ : ℝ → ℝ → E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × E => Θ q.1.1 q.1.2 q.2) ∧
      ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × E => (Θ q.1.1 q.1.2).symm q.2) ∧
      (∀ p x, Θ 0 p x = x) ∧ (∀ s x, Θ s 0 x = x) ∧ (∀ s x, Θ s 1 x = x) ∧
      (∃ C, IsCompact C ∧ C ⊆ W ∧ ∀ s p, ∀ x ∉ C, Θ s p x = x) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, Θ s p x = x) ∧
      ∀ᶠ x in 𝓝ˢ K, ∀ p ∈ Icc (0 : ℝ) 1, Θ 1 p (f p x) = x := by
  obtain ⟨w, hw, hwc, hw0, ⟨C, hC, hCW, hwC⟩, O', hO', hKO', hwO⟩ :=
    exists_segmentField hO hf hK hKO hfix hsum hW hKW
  obtain ⟨θ, θi, hθ, hθi, hiθ, hθi', hθ0, hder, hpres, hθfix, -⟩ :=
    exists_isotopy_keeping_sign hw hwc
  have hp1 : ∀ s q, (θ s q).1 = q.1 := hpres (ContinuousLinearMap.fst ℝ ℝ E) hw0
  have hp1' : ∀ s q, (θi s q).1 = q.1 := fun s q => by
    rw [← hp1 s (θi s q), hθi']
  obtain ⟨κ, hκ⟩ := hw.lipschitzWith_of_hasCompactSupport hwc (by simp)
  have htrack : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ∈ O', ∀ s ∈ Icc (0 : ℝ) 1,
      θ s (p, f p x) = (p, (1 - s) • f p x + s • x) := by
    intro p hp x hx
    set a := f p x
    have hg : ∀ u, HasDerivAt (fun u : ℝ => ((p, (1 - u) • a + u • x) : ℝ × E))
        ((0 : ℝ), x - a) u := fun u => by
      refine ((hasDerivAt_const u p).prodMk ((((hasDerivAt_const u (1 : ℝ)).sub
        (hasDerivAt_id u)).smul_const a).add ((hasDerivAt_id u).smul_const x))).congr_deriv ?_
      simp only [zero_sub, neg_smul, one_smul, neg_add_eq_sub]
    refine ODE_solution_unique (v := fun u q => w (u, q)) (K := κ)
      (fun u => LipschitzWith.of_dist_le_mul fun q q' => by
        simpa [Prod.dist_eq] using hκ.dist_le_mul (u, q) (u, q'))
      (fun u _ => (hder u (p, a)).continuousAt.continuousWithinAt)
      (fun u _ => (hder u (p, a)).hasDerivWithinAt)
      (fun u _ => (hg u).continuousAt.continuousWithinAt) (fun u hu => ?_) (by simp [hθ0])
    show HasDerivWithinAt _ (w (u, (p, (1 - u) • a + u • x))) (Ici u) u
    rw [hwO u (Ico_subset_Icc_self hu) p hp x hx]
    exact (hg u).hasDerivWithinAt
  -- the motions parameter by parameter
  let R : ℝ → ℝ → E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := fun s p =>
    ⟨⟨fun y => (θ s (p, y)).2, fun y => (θi s (p, y)).2,
      fun y => by
        show (θi s (p, (θ s (p, y)).2)).2 = y
        rw [show ((p, (θ s (p, y)).2) : ℝ × E) = θ s (p, y) from
          Prod.ext (hp1 s (p, y)).symm rfl, hiθ],
      fun y => by
        show (θ s (p, (θi s (p, y)).2)).2 = y
        rw [show ((p, (θi s (p, y)).2) : ℝ × E) = θi s (p, y) from
          Prod.ext (hp1' s (p, y)).symm rfl, hθi']⟩,
      (contDiff_snd.comp (hθ.comp (contDiff_const.prodMk
        (contDiff_const.prodMk contDiff_id)))).contMDiff,
      (contDiff_snd.comp (hθi.comp (contDiff_const.prodMk
        (contDiff_const.prodMk contDiff_id)))).contMDiff⟩
  have hRs : ∀ {a b : (ℝ × ℝ) × E → ℝ} {y : (ℝ × ℝ) × E → E},
      ContDiff ℝ ∞ a → ContDiff ℝ ∞ b → ContDiff ℝ ∞ y →
      ContDiff ℝ ∞ (fun q => R (a q) (b q) (y q)) ∧
      ContDiff ℝ ∞ (fun q => (R (a q) (b q)).symm (y q)) :=
    fun ha hb hy => ⟨contDiff_snd.comp (hθ.comp (ha.prodMk (hb.prodMk hy))),
      contDiff_snd.comp (hθi.comp (ha.prodMk (hb.prodMk hy)))⟩
  have hR0 : ∀ p y, R 0 p y = y := fun p y => by
    show (θ 0 (p, y)).2 = y
    rw [hθ0]
  have hR0' : ∀ p y, (R 0 p).symm y = y := fun p y => by
    conv_lhs => rw [← hR0 p y]
    exact (R 0 p).symm_apply_apply y
  have hRC : ∀ s p, ∀ y ∉ C, R s p y = y := fun s p y hy =>
    congrArg Prod.snd (hθfix (p, y) (fun u => hwC u p y hy) s)
  have hRx : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ∈ O', f p x = x → ∀ s ∈ Icc (0 : ℝ) 1, R s p x = x :=
    fun p hp x hx hfx s hs => by
      have h := congrArg Prod.snd (htrack p hp x hx s hs)
      rw [hfx] at h
      exact h.trans (by simp [← add_smul])
  let D : ℝ → ℝ → E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := fun s p =>
    (R (s * p) 1).trans (R (s * (1 - p)) 0)
  have hDx : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ∈ O', f 0 x = x → f 1 x = x →
      D s p x = x := fun s hs p hp x hx h0 h1 => by
    show R (s * (1 - p)) 0 (R (s * p) 1 x) = x
    rw [hRx 1 ⟨zero_le_one, le_rfl⟩ x hx h1 _
        ⟨mul_nonneg hs.1 hp.1, mul_le_one₀ hs.2 hp.1 hp.2⟩,
      hRx 0 ⟨le_rfl, zero_le_one⟩ x hx h0 _
        ⟨mul_nonneg hs.1 (sub_nonneg.2 hp.2),
          mul_le_one₀ hs.2 (sub_nonneg.2 hp.2) (by linarith [hp.1])⟩]
  let Θ : ℝ → ℝ → E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := fun s p => (R s p).trans (D s p).symm
  have hDs : ∀ s p x, D s p x = x → (D s p).symm x = x := fun s p x h => by
    conv_lhs => rw [← h]
    exact (D s p).symm_apply_apply x
  refine ⟨Θ, ?_, ?_, fun p x => ?_, fun s x => ?_, fun s x => ?_,
    ⟨C, hC, hCW, fun s p x hx => ?_⟩, fun s hs p hp x hx => ?_, ?_⟩
  · have hs1 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × E => q.1.1 * q.1.2 :=
      contDiff_fst.fst.mul contDiff_fst.snd
    have hs2 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × E => q.1.1 * (1 - q.1.2) :=
      contDiff_fst.fst.mul (contDiff_const.sub contDiff_fst.snd)
    exact (hRs hs1 contDiff_const ((hRs hs2 contDiff_const
      (hRs contDiff_fst.fst contDiff_fst.snd contDiff_snd).1).2)).2
  · have hs1 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × E => q.1.1 * q.1.2 :=
      contDiff_fst.fst.mul contDiff_fst.snd
    have hs2 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × E => q.1.1 * (1 - q.1.2) :=
      contDiff_fst.fst.mul (contDiff_const.sub contDiff_fst.snd)
    exact (hRs contDiff_fst.fst contDiff_fst.snd
      ((hRs hs2 contDiff_const (hRs hs1 contDiff_const contDiff_snd).1).1)).2
  · show (D 0 p).symm (R 0 p x) = x
    rw [hR0]
    exact hDs _ _ _ (by show R _ 0 (R _ 1 x) = x; simp [hR0])
  · show (R (s * 0) 1).symm ((R (s * (1 - 0)) 0).symm (R s 0 x)) = x
    rw [sub_zero, mul_one, (R s 0).symm_apply_apply, mul_zero, hR0']
  · show (R (s * 1) 1).symm ((R (s * (1 - 1)) 0).symm (R s 1 x)) = x
    rw [sub_self, mul_zero, hR0', mul_one, (R s 1).symm_apply_apply]
  · show (D s p).symm (R s p x) = x
    rw [hRC s p x hx]
    exact hDs _ _ _ (by show R _ 0 (R _ 1 x) = x; rw [hRC _ _ x hx, hRC _ _ x hx])
  · show (D s p).symm (R s p x) = x
    rw [hRx p hp x (hKO' hx) (hfix p hp x hx) s hs]
    exact hDs _ _ _ (hDx s hs p hp x (hKO' hx) (hfix 0 ⟨le_rfl, zero_le_one⟩ x hx)
      (hfix 1 ⟨zero_le_one, le_rfl⟩ x hx))
  · filter_upwards [hO'.mem_nhdsSet.2 hKO', hend] with x hx hx01 p hp
    show (D 1 p).symm (R 1 p (f p x)) = x
    rw [show R 1 p (f p x) = x from
      (congrArg Prod.snd (htrack p hp x hx 1 ⟨zero_le_one, le_rfl⟩)).trans (by simp)]
    exact hDs _ _ _ (hDx 1 ⟨zero_le_one, le_rfl⟩ p hp x hx hx01.1 hx01.2)

end HandleCalculus.Gamma4

end
