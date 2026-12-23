/-
Peripheral deck transformations and the cusps of the universal cover.
-/
import Canon.Hyperbolic.PeripheralDeck
import Canon.Lemmas.FareySet.LiftEnds
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FundamentalGroup.Peripheral
import Canon.Lemmas.FundamentalGroup.PuncturedTorusLoop
import Canon.Lemmas.Surface.HomotopicallyAperiodic.PuncturedDiscs
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.PuncturedDisc
import Canon.Lemmas.Surface.PuncturedType

/-!
# Peripheral deck transformations

A deck transformation of the universal cover of a surface is peripheral exactly when it moves a
point along a path over a punctured disc.  Pushed towards the puncture, such paths run into a cusp
of the universal cover, which the deck transformation fixes.  On a punctured surface every deck
transformation that fixes a cusp is of this kind.

## Main results

* `Hyperbolic.isPeripheralDeck_iff`: the paths over punctured discs.
* `Hyperbolic.not_isPeripheralDeck`: closed surfaces.
* `Hyperbolic.IsPeripheralDeck.exists_smul_eq`: a peripheral deck transformation fixes a cusp.
* `Hyperbolic.exists_isCompact_isPeripheralDeck`: the paths off a compact set.
* `Hyperbolic.isPeripheralDeck_of_smul_eq`: the converse on a punctured surface.
-/

open Filter Topology Set MulOpposite FundamentalGroup Metric

namespace Hyperbolic

variable {S E G : Type*} [TopologicalSpace S] [TopologicalSpace E] [Group G] [MulAction G E]
  {p : E → S}

/-- A deck transformation is peripheral exactly when it moves a point along a path over a punctured
closed disc that is closed in the surface. -/
theorem isPeripheralDeck_iff (hp : IsQuotientCoveringMap p G) {g : G} :
    IsPeripheralDeck hp g ↔ ∃ f : ↥(closedBall (0 : ℂ) 1 \ {0}) → S, IsClosedEmbedding f ∧
      ∃ (e : E) (Γ : Path e (g • e)), ∀ t, p (Γ t) ∈ range f := by
  have cov := hp.isCoveringMap
  constructor
  · rintro ⟨e, _, ⟨f, hf, a, γ₀, rfl⟩, γ, hγ, hg⟩
    obtain ⟨l, rfl⟩ := (mem_peripheralSubgroup_iff_exists_loop _ a γ₀ γ).1 hγ
    rw [hp.fundamentalGroupToMulOpposite_apply_eq_Iff] at hg
    let l' : Path (a : S) a := l.map continuous_subtype_val
    let e₁ : p ⁻¹' {(a : S)} := cov.monodromy (.mk γ₀.symm) ⟨e, rfl⟩
    have h1 : cov.monodromy (.mk l') e₁ = hp.toPermFiber a g e₁ := by
      refine (cov.monodromy_bijective (.mk γ₀)).1 ?_
      have h2 : cov.monodromy (.mk γ₀) e₁ = ⟨e, rfl⟩ := by
        rw [← cov.monodromy_trans_apply, ← Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.eq.2 ⟨(Path.Homotopy.reflSymmTrans γ₀).symm⟩]
        exact congrFun cov.monodromy_refl _
      rw [hp.monodromy_toPermFiber, h2, ← cov.monodromy_trans_apply, ← cov.monodromy_trans_apply,
        ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
      exact Subtype.ext hg.symm
    have h0 : l' 0 = p e₁ := l'.source.trans e₁.2.symm
    exact ⟨f, hf, e₁, ⟨cov.liftPath l' e₁ h0, cov.liftPath_zero .., congrArg Subtype.val h1⟩,
      fun t => mem_of_eq_of_mem (congrFun (cov.liftPath_lifts l' e₁ h0) t) (l t).2⟩
  · rintro ⟨f, hf, e, Γ, hΓ⟩
    let Γ' : Path (p e) (p e) := (Γ.map hp.continuous).cast rfl (hp.map_smul g).symm
    let l : Path (⟨p e, by simpa using hΓ 0⟩ : range f) ⟨p e, by simpa using hΓ 0⟩ :=
      { toFun := fun t => ⟨Γ' t, hΓ t⟩
        continuous_toFun := Γ'.continuous.subtype_mk _
        source' := Subtype.ext Γ'.source
        target' := Subtype.ext Γ'.target }
    refine ⟨e, _, ⟨f, hf, ⟨p e, by simpa using hΓ 0⟩, .refl _, rfl⟩, fromPath (.mk Γ'), ?_, ?_⟩
    · rw [peripheralSubgroup_refl]
      exact ⟨fromPath (.mk l), rfl⟩
    · rw [hp.fundamentalGroupToMulOpposite_apply_eq_Iff]
      exact congrArg Subtype.val (cov.monodromy_eq_of_map_eq (ex := ⟨e, rfl⟩)
        (ey := ⟨g • e, hp.map_smul g⟩) (.mk Γ) rfl).symm

/-- A compact space has no peripheral deck transformation, as punctured discs are not compact. -/
theorem not_isPeripheralDeck [CompactSpace S] {hp : IsQuotientCoveringMap p G} (g : G) :
    ¬ IsPeripheralDeck hp g := fun h =>
  let ⟨_, hf, _⟩ := (isPeripheralDeck_iff hp).1 h
  PuncturedDisc.not_compactSpace hf.compactSpace

/-- **A peripheral deck transformation fixes a cusp.** -/
theorem IsPeripheralDeck.exists_smul_eq {C ι : Type*} [CircularOrder C] [MulAction G C]
    [SimplyConnectedSpace E] {cusp : C → Filter E} (T : FareySet.IdealTriangulation G p cusp ι)
    {g : G} (h : IsPeripheralDeck T.isQuotientCoveringMap g) : ∃ c : C, g • c = c := by
  obtain ⟨f, hf, e, Γ, hΓ⟩ := (isPeripheralDeck_iff _).1 h
  have hp := T.isQuotientCoveringMap
  have cov := hp.isCoveringMap
  -- the loop below, in the punctured disc, and its homotopy towards the puncture
  choose q hq using hΓ
  have hqc : Continuous q := hf.isInducing.continuous_iff.2 (by
    rw [show f ∘ q = p ∘ Γ from funext hq]
    exact hp.continuous.comp Γ.continuous)
  have hs (s : ℝ) : Real.exp (min s 0) ≤ 1 := Real.exp_le_one_iff.2 (min_le_right _ _)
  let w : ℝ × ℝ → ↥(closedBall (0 : ℂ) 1 \ {0}) := fun x =>
    ⟨(Real.exp (min x.2 0) : ℂ) * q (projIcc 0 1 zero_le_one x.1), by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_one₀ (hs _) (norm_nonneg _) (mem_closedBall_zero_iff.1 (q _).2.1),
      mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)) (q _).2.2⟩
  have hw : Continuous w := by
    have h1 : Continuous fun x : ℝ × ℝ => (q (projIcc 0 1 zero_le_one x.1) : ℂ) :=
      continuous_subtype_val.comp (hqc.comp (continuous_projIcc.comp continuous_fst))
    exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_snd.min continuous_const))).mul h1).subtype_mk _
  have hw0 (t : ℝ) : w (t, 0) = q (projIcc 0 1 zero_le_one t) := Subtype.ext (by simp [w])
  have hq01 : q 1 = q 0 := hf.injective (by rw [hq, hq, Γ.target, Γ.source, hp.map_smul])
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts ⟨f ∘ w, hf.continuous.comp hw⟩
    (0, 0) e (by
      show p e = f (w (0, 0))
      rw [hw0, hq]
      simp)
  have hF' (x : ℝ × ℝ) : p (F x) = f (w x) := congrFun hF x
  have hF1 : F (1, 0) = g • e := by
    refine (congrFun (cov.eq_of_comp_eq (g₁ := fun t : ℝ => F (t, 0))
      (g₂ := fun t => Γ (projIcc 0 1 zero_le_one t)) (by fun_prop)
      (Γ.continuous.comp continuous_projIcc) (funext fun t => ?_) 0 (by simp [hF0])) 1).trans
        (by simp)
    show p (F (t, 0)) = p (Γ _)
    rw [hF', hw0, hq]
  have hFg (s : ℝ) : F (1, s) = g • F (0, s) := by
    have := hp.toContinuousConstSMul
    refine congrFun (cov.eq_of_comp_eq (g₁ := fun s : ℝ => F (1, s)) (g₂ := fun s => g • F (0, s))
      (by fun_prop) (by fun_prop) (funext fun s => ?_) 0 (by rw [hF1, hF0])) s
    show p (F (1, s)) = p (g • F (0, s))
    rw [hp.map_smul, hF', hF']
    exact congrArg f (Subtype.ext (by simp [w, hq01]))
  -- the lift runs into one cusp
  let l : Filter (ℝ × ℝ) := comap Prod.snd atBot
  have hlb : l.HasBasis (fun _ : ℝ => True) fun R => {x : ℝ × ℝ | x.2 ∈ Iic R} :=
    atBot_basis.comap _
  have hl0 (t : ℝ) : Tendsto (fun s : ℝ => (t, s)) atBot l := tendsto_comap_iff.2 tendsto_id
  have : l.NeBot := (hl0 0).neBot
  obtain ⟨c, hc, -⟩ := T.existsUnique_tendsto_cusp (l := l) (L := F) (fun s hs => by
      obtain ⟨R, -, hR⟩ := hlb.mem_iff.1 hs
      refine ⟨_, hlb.mem_of_mem (i := R) trivial, hR, ?_⟩
      convert (isPreconnected_univ (α := ℝ)).prod (isPreconnected_Iic (a := R)) using 1
      ext x
      simp) F.continuous (hasBasis_cocompact.tendsto_right_iff.2 fun K hK => by
      obtain ⟨r, hr, -, hrK⟩ := PuncturedDisc.exists_forall_norm_le_notMem hf hK
      filter_upwards [hlb.mem_of_mem (i := Real.log r) trivial] with x hx
      rw [hF']
      refine hrK _ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      refine (mul_le_of_le_one_right (Real.exp_nonneg _)
        (mem_closedBall_zero_iff.1 (q _).2.1)).trans ?_
      rw [← Real.exp_log hr]
      exact Real.exp_le_exp.2 ((min_le_left _ _).trans hx))
  refine ⟨c, T.eq_of_tendsto_cusp (T.tendsto_smul_cusp g (hc.comp (hl0 0))) ?_⟩
  exact (hc.comp (hl0 1)).congr hFg

/-- On a punctured surface a deck transformation is peripheral when it moves a point along a path
that misses a suitable compact set. -/
theorem exists_isCompact_isPeripheralDeck {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar}
    {g₀ n : ℕ} (hS : Surface.IsPuncturedSurface ι g₀ n) (hp : IsQuotientCoveringMap p G) :
    ∃ K : Set S, IsCompact K ∧ ∀ (g : G) (e : E) (Γ : Path e (g • e)), (∀ t, p (Γ t) ∉ K) →
      IsPeripheralDeck hp g := by
  obtain ⟨K, hK, hKf⟩ := hS.exists_isCompact_isClosedEmbedding
  refine ⟨K, hK, fun g e Γ hΓ => ?_⟩
  obtain ⟨ℓ, hℓ⟩ := exists_circleMap ((Γ.map hp.continuous).cast rfl (hp.map_smul g).symm)
  have hℓ' (t : unitInterval) : ℓ (Circle.exp (2 * Real.pi * t)) = p (Γ t) := hℓ t
  obtain ⟨f, hf, hr⟩ := hKf ℓ fun z => by
    obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    exact hℓ' t ▸ hΓ t
  exact (isPeripheralDeck_iff hp).2 ⟨f, hf, e, Γ, fun t => hℓ' t ▸ hr _⟩

/-- On a punctured surface the deck transformations that fix a cusp are peripheral. -/
theorem isPeripheralDeck_of_smul_eq {C ι Sbar : Type*} [CircularOrder C] [MulAction G C]
    [SimplyConnectedSpace E] {cusp : C → Filter E} [TopologicalSpace Sbar] {ι₀ : S → Sbar}
    {g₀ k : ℕ} (hS : Surface.IsPuncturedSurface ι₀ g₀ k)
    (T : FareySet.IdealTriangulation G p cusp ι) {g : G} {c : C} (h : g • c = c) :
    IsPeripheralDeck T.isQuotientCoveringMap g := by
  have hp := T.isQuotientCoveringMap
  have := hS.isOfType.t2Space
  have := hS.isOfType.locallyPathConnectedSpace
  have := hp.isCoveringMap.locallyPathConnectedSpace
  have := T.cusp_neBot c
  obtain ⟨K, hK, hKg⟩ := exists_isCompact_isPeripheralDeck hS hp
  have hU : IsOpen (p ⁻¹' Kᶜ) := hK.isClosed.isOpen_compl.preimage hp.continuous
  obtain ⟨B, hB, hBU, hBc⟩ :=
    T.exists_isPreconnected_cusp c _ (T.tendsto_cusp c hK.compl_mem_cocompact)
  have hgB : (fun e => g • e) '' B ∈ cusp c := by
    have := image_mem_map (m := fun e : E => g • e) hB
    rwa [T.map_smul_cusp, h] at this
  obtain ⟨_, hgb, b, hb, rfl⟩ := Filter.nonempty_of_mem (inter_mem hB hgB)
  -- the component over the discs is path connected
  have hsub := hBc.subset_connectedComponentIn hb hBU
  obtain ⟨Γ, hΓ⟩ := (hU.connectedComponentIn.isConnected_iff_isPathConnected.1
    ⟨⟨b, mem_connectedComponentIn (hBU hb)⟩, isPreconnected_connectedComponentIn⟩).joinedIn b
      (hsub hb) (g • b) (hsub hgb)
  exact hKg g b Γ fun t => connectedComponentIn_subset _ _ (hΓ t)

end Hyperbolic
