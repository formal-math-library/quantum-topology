/-
Small moves that put loose data of a chart off countably many curves of the manifold.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Inverse
import Canon.Lemmas.LatticeConjectures.Skein.Removal.GenericTranslation
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.Moves

/-!
# Moving loose data off curves

Loose data in a chart are moved off countably many smooth curves of the manifold by a move of space
with compact support near the points that lie on the curves: the squares that meet the curves are
shrunk towards their centres and the whole is translated by a small generic vector.

## Main results

* `LatticeConjectures.Removal.exists_moveOff`: the move.
-/

open CategoryTheory MonoidalCategory Set Function Filter MeasureTheory RibbonGraphB
open RibbonGraphB.Exists LatticeConjectures.Skein
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Removal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A property that holds almost everywhere in space holds at a point of every ball. -/
theorem exists_near_of_ae {p : ℝ × ℝ × ℝ → Prop} (hp : ∀ᵐ c : ℝ × ℝ × ℝ, p c)
    (c₀ : ℝ × ℝ × ℝ) {η : ℝ} (hη : 0 < η) : ∃ c, p c ∧ ‖c - c₀‖ < η := by
  have := isAddHaarMeasure_volume
  obtain ⟨c, hc, hd⟩ := (Measure.dense_of_ae hp).exists_mem_open Metric.isOpen_ball
    ⟨c₀, Metric.mem_ball_self hη⟩
  exact ⟨c, hc, by rwa [← dist_eq_norm]⟩

/-- Smooth curves of the manifold are, where they run in a chart, differentiable curves of
space. -/
theorem exists_chartCurve {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)} (hψ : IsSpaceChart o ψ N)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    ∃ (a : ℝ → ℝ × ℝ × ℝ) (O : Set ℝ), IsOpen O ∧ DifferentiableOn ℝ a O ∧
      ∀ x ∈ N, ψ x ∈ range γ → ∃ z ∈ O, a z = x := by
  refine ⟨invFunOn ψ N ∘ γ, γ ⁻¹' (ψ '' N), hψ.inverse.1.preimage hγ.continuous,
    (contMDiffOn_iff_contDiffOn.1 (hψ.inverse.2.comp hγ.contMDiffOn Subset.rfl)).differentiableOn
      (by simp), fun x hx hmem => ?_⟩
  obtain ⟨z, hz⟩ := hmem
  exact ⟨z, show γ z ∈ _ by rw [hz]; exact mem_image_of_mem ψ hx,
    by rw [Function.comp_apply, hz, hψ.injOn.leftInvOn_invFunOn hx]⟩

/-- Countably many curves are missed by a translate of finitely many moving points, near a given
vector. -/
theorem exists_translate_ne {ι κ : Type*} [Finite ι] [Countable κ] {g : ι → ℝ → ℝ × ℝ × ℝ}
    (hg : ∀ i, Differentiable ℝ (g i)) {a : κ → ℝ → ℝ × ℝ × ℝ} {O : κ → Set ℝ}
    (hO : ∀ j, IsOpen (O j)) (ha : ∀ j, DifferentiableOn ℝ (a j) (O j)) (c₀ : ℝ × ℝ × ℝ) {η : ℝ}
    (hη : 0 < η) :
    ∃ c, ‖c - c₀‖ < η ∧ ∀ i j t, ∀ z ∈ O j, g i t + c ≠ a j z := by
  have hae : ∀ᵐ c : ℝ × ℝ × ℝ, ∀ i j t, ∀ z ∈ O j, g i t + c ≠ a j z :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_translate_moving_point_ne (hg i) (hO j) (ha j)
  obtain ⟨c, hc, hd⟩ := exists_near_of_ae hae c₀ hη
  exact ⟨c, hd, hc⟩

/-- A factor by which moving squares can be shrunk so that they stay near their centres. -/
theorem exists_small_moving_squares {n : ℕ} {κ : Fin n → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hκ : ∀ c, Continuous (κ c)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ μ ∈ Ioc (0 : ℝ) 1, ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare,
      ‖κ c (t, mid + μ • (q - mid)) - κ c (t, mid)‖ < δ := by
  have hev : ∀ᶠ μ : ℝ in 𝓝 0, ∀ c, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ unitSquare,
      ‖κ c (z.1, mid + μ • (z.2 - mid)) - κ c (z.1, mid)‖ < δ := by
    refine eventually_all.2 fun c => (isCompact_Icc.prod
      (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually fun z _ => ?_
    have hcont : Continuous fun p : ℝ × (ℝ × ℝ × ℝ) =>
        ‖κ c (p.2.1, mid + p.1 • (p.2.2 - mid)) - κ c (p.2.1, mid)‖ := by
      have := hκ c
      fun_prop
    exact hcont.continuousAt.eventually (gt_mem_nhds (by simpa using hδ))
  obtain ⟨μ, h1, h2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioc_mem_nhdsGT zero_lt_one)).exists
  exact ⟨μ, h2, fun c t ht q hq => h1 c (t, q) ⟨ht, hq⟩⟩

/-- A factor by which squares can be shrunk so that they stay near their centres. -/
theorem exists_small_squares {n : ℕ} {κ : Fin n → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hκ : ∀ c, Continuous (κ c)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ μ ∈ Ioc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare, ‖κ c (mid + μ • (q - mid)) - κ c mid‖ < δ := by
  obtain ⟨μ, hμ, h⟩ := exists_small_moving_squares (κ := fun c z => κ c z.2)
    (fun c => (hκ c).comp continuous_snd) hδ
  exact ⟨μ, hμ, fun c => h c 0 (left_mem_Icc.2 zero_le_one)⟩

/-- A move read off at one stage is a move. -/
theorem isMove_atStage {G : ℝ → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hG : IsMove G) :
    IsMove fun τ (_ : ℝ) x => G τ 0 x :=
  ⟨hG.contDiff.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd.snd)),
    fun τ hτ _ x => hG.eq_id τ hτ 0 x, fun τ _ => hG.injective τ 0, fun τ _ x => hG.immersion τ 0 x⟩

/-- Two compact layers of `V` round the points of loose data outside `U` and round given squares
in `V`, and a margin by which all other points can move inside `U`, if the other squares lie
in `U`. -/
theorem exists_moveOff_layers {S : Shape C} (hS : S.IsLoose) {U V : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (hV : IsOpen V) (hSV : shapePoints S \ U ⊆ V)
    {bad : Set (Fin S.graph.coupons)} (hbad : ∀ c ∈ bad, ∀ q ∈ unitSquare, S.plaque c q ∈ V)
    (hgood : ∀ c ∉ bad, ∀ q ∈ unitSquare, S.plaque c q ∈ U) :
    ∃ B₀ B₁, IsCompact B₀ ∧ B₀ ⊆ interior B₁ ∧ IsCompact B₁ ∧ B₁ ⊆ V ∧
      (∀ c ∈ bad, ∀ q ∈ unitSquare, S.plaque c q ∈ interior B₀) ∧
      IsClosed (⋃ c ∈ badᶜ, S.plaque c '' unitSquare) ∧ ∃ δ > 0, Metric.cthickening δ
        ((shapePoints S \ interior B₀) ∪ ⋃ c ∈ badᶜ, S.plaque c '' unitSquare) ⊆ U := by
  have hsqc : ∀ c, IsCompact (S.plaque c '' unitSquare) := fun c =>
    (isCompact_Icc.prod isCompact_Icc).image (hS.plaque_contDiff c).continuous
  have hcPts := isCompact_shapePoints hS
  set K₀ := (shapePoints S \ U) ∪ ⋃ c ∈ bad, S.plaque c '' unitSquare with hK₀
  have hK₀c : IsCompact K₀ :=
    (hcPts.diff hU).union ((toFinite bad).isCompact_biUnion fun c _ => hsqc c)
  have hK₀V : K₀ ⊆ V := union_subset hSV (iUnion₂_subset fun c hc => by
    rintro _ ⟨q, hq, rfl⟩
    exact hbad c hc q hq)
  obtain ⟨B₀, hB₀, hK₀B, hB₀V⟩ := exists_compact_between hK₀c hV hK₀V
  obtain ⟨B₁, hB₁, hB₀B, hB₁V⟩ := exists_compact_between hB₀ hV hB₀V
  have hgoodc : IsCompact (⋃ c ∈ badᶜ, S.plaque c '' unitSquare) :=
    (toFinite badᶜ).isCompact_biUnion fun c _ => hsqc c
  obtain ⟨δ, hδ, hsub⟩ := ((hcPts.diff isOpen_interior).union hgoodc).exists_cthickening_subset_open
    hU (union_subset (fun x hx => by_contra fun hxU => hx.2 (hK₀B (.inl ⟨hx.1, hxU⟩)))
      (iUnion₂_subset fun c hc => by
        rintro _ ⟨q, hq, rfl⟩
        exact hgood c hc q hq))
  exact ⟨B₀, B₁, hB₀, hB₀B, hB₁, hB₁V, fun c hc q hq => hK₀B (.inr
    (mem_biUnion hc (mem_image_of_mem _ hq))), hgoodc.isClosed, δ, hδ, hsub⟩

omit [TopologicalSpace M] in
/-- A point of a chart that is off the curves of space to which curves of the manifold pull back
in the chart is off a set covered by these curves. -/
theorem notMem_of_forall_ne {ψ : ℝ × ℝ × ℝ → M} {A : Set M} {κ : Type*} {γ : κ → ℝ → M}
    (hA : A ⊆ ⋃ j, range (γ j)) {a : κ → ℝ → ℝ × ℝ × ℝ} {O : κ → Set ℝ}
    {N : Set (ℝ × ℝ × ℝ)} (hcov : ∀ j, ∀ x ∈ N, ψ x ∈ range (γ j) → ∃ z ∈ O j, a j z = x)
    {y : ℝ × ℝ × ℝ} (hy : y ∈ N) (hne : ∀ j, ∀ z ∈ O j, y ≠ a j z) : ψ y ∉ A := fun h => by
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hA h)
  obtain ⟨z, hz, hz'⟩ := hcov j _ hy hj
  exact hne j z hz hz'.symm

/-- **Moving loose data off curves.** If the points that lie on countably many curves are in an
open set `V` and every square lies in `V` or misses the curves, a move with compact support in
`V` puts all points off the curves. -/
theorem exists_moveOff {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)} (hψ : IsSpaceChart o ψ N)
    {S : Shape C} (hS : S.IsLoose) (hSN : shapePoints S ⊆ N) {W A : Set M}
    (hU : IsOpen (W \ A)) {κ : Type*} [Countable κ] {γ : κ → ℝ → M}
    (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ j)) (hA : A ⊆ ⋃ j, range (γ j))
    (hSW : MapsTo ψ (shapePoints S) W) {V : Set (ℝ × ℝ × ℝ)} (hV : IsOpen V) (hVN : V ⊆ N)
    (hVW : MapsTo ψ V W) (hSA : ∀ x ∈ shapePoints S, ψ x ∈ A → x ∈ V)
    (hsq : ∀ c, (∀ q ∈ unitSquare, S.plaque c q ∈ V) ∨
      ∀ q ∈ unitSquare, ψ (S.plaque c q) ∉ A) :
    ∃ G B, IsMove G ∧ IsCompact B ∧ B ⊆ V ∧ (∀ τ s, ∀ x ∉ B, G τ s x = x) ∧
      (∀ τ s, G τ s = G τ 0) ∧ ∀ x ∈ shapePoints S, ψ (G 1 0 x) ∈ W \ A := by
  classical
  choose a O hO ha hcov using fun j => exists_chartCurve hψ (hγ j)
  set Nf := N ∩ ψ ⁻¹' (W \ A) with hNf
  have hNfo : IsOpen Nf := hψ.contMDiffOn.continuousOn.isOpen_inter_preimage hψ.isOpen hU
  -- the squares to be shrunk
  set bad := {c | ∃ q ∈ unitSquare, ψ (S.plaque c q) ∈ A} with hbad
  let e := (Fintype.equivFin bad).symm
  obtain ⟨B₀, B₁, hB₀, hB₀B, hB₁, hB₁V, hbadB, hgoodc, δQ, hδQ, hQsub⟩ :=
    exists_moveOff_layers hS hNfo hV
      (fun x ⟨hx, hxf⟩ => by_contra fun hxV =>
        hxf ⟨hSN hx, hSW hx, fun hxA => hxV (hSA x hx hxA)⟩)
      (bad := bad) (fun c ⟨q, hq, hqA⟩ => (hsq c).elim id fun h => absurd hqA (h q hq))
      fun c hc q hq => ⟨hSN (plaque_mem_shapePoints c hq), hSW (plaque_mem_shapePoints c hq),
        fun h => hc ⟨q, hq, h⟩⟩
  obtain ⟨ε, hε, hpush⟩ := exists_pushMove hB₀ (isOpen_interior (s := B₁)) hB₀B
  set good := ⋃ c ∈ badᶜ, S.plaque c '' unitSquare with hgood
  set Q := (shapePoints S \ interior B₀) ∪ good with hQ
  -- the centres are translated off the curves
  obtain ⟨c₀, hc₀, hcentre⟩ := exists_translate_ne (g := fun (c : bad) _ => S.plaque c mid)
    (fun _ => differentiable_const _) hO ha 0 (half_pos (lt_min hε hδQ))
  rw [sub_zero] at hc₀
  obtain ⟨G₀, hG₀, hG₀fix, hG₀eq⟩ := hpush c₀ (by linarith [min_le_left ε δQ, lt_min hε hδQ])
  have hcentref : (fun c : bad => S.plaque c mid + c₀) '' univ ⊆ Nf := by
    rintro _ ⟨c, -, rfl⟩
    have hmid : S.plaque c mid ∈ B₀ := interior_subset
      (hbadB c c.2 mid (by norm_num [mid, unitSquare]))
    have hin : S.plaque c mid + c₀ ∈ V := by
      have h := mem_of_isMove hG₀ (fun z hz => hG₀fix 1 0 z hz) (hB₀B hmid)
      rw [hG₀eq.2 1 0 _ hmid, Real.smoothTransition.one, one_smul] at h
      exact hB₁V (interior_subset h)
    exact ⟨hVN hin, hVW hin, notMem_of_forall_ne hA hcov (hVN hin) fun j => hcentre c j 0⟩
  obtain ⟨δ, hδ, hδsub⟩ :=
    ((toFinite (univ : Set bad)).image _).isCompact.exists_cthickening_subset_open hNfo hcentref
  obtain ⟨μ, hμ, hsmall⟩ := exists_small_squares (κ := fun i => S.plaque (e i))
    (fun i => (hS.plaque_contDiff _).continuous) (half_pos hδ)
  obtain ⟨G₁, hG₁, hG₁fix, hG₁sq⟩ := exists_shrinkMoves
    (κ := fun i p => S.plaque (e i) p.2) (fun i => (hS.plaque_contDiff _).comp contDiff_snd)
    (fun i _ _ q hq => hS.plaque_immersion _ q hq)
    (fun _ _ i i' q hq q' hq' h =>
      ⟨e.injective (Subtype.ext (hS.plaque_injective _ _ q hq q' hq' h).1),
        (hS.plaque_injective _ _ q hq q' hq' h).2⟩)
    (O := univ ×ˢ (interior B₀ \ good)) (isOpen_univ.prod (isOpen_interior.sdiff hgoodc))
    (fun i _ _ q hq => ⟨mem_univ _, hbadB _ (e i).2 q hq,
      fun hmem => by
        simp only [hgood, mem_iUnion] at hmem
        obtain ⟨c, hc, q', hq', h⟩ := hmem
        exact hc ((hS.plaque_injective _ _ q' hq' q hq h).1 ▸ (e i).2)⟩) hμ
  set g : Fin S.graph.ribbons → ℝ → ℝ × ℝ × ℝ := fun r t => G₁ 1 0 (S.strand r t) with hg
  obtain ⟨c, hc, hgen⟩ := exists_translate_ne (g := g)
    (fun r => ((hG₁.contDiff_apply 1 0).comp (hS.strand_contDiff r)).differentiable (by simp))
    hO ha c₀ (lt_min (half_pos hδ) (half_pos (lt_min hε hδQ)))
  have hcn : ‖c‖ < min ε δQ := by
    linarith [norm_le_norm_add_norm_sub' c c₀, min_le_right (δ / 2) (min ε δQ / 2)]
  obtain ⟨H, hH, hHfix, hHbd, hHeq⟩ := hpush c (hcn.trans_le (min_le_left _ _))
  have hH' := isMove_atStage hH
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hG₁out : ∀ τ x, x ∉ interior B₀ \ good → G₁ τ 0 x = x := fun τ x hx =>
    hG₁fix τ 0 h0 x fun h => hx h.2
  refine ⟨thenMove (fun τ _ x => G₁ τ 0 x) (fun τ _ x => H τ 0 x), B₁,
    (isMove_atStage hG₁).then_isMove hH', hB₁, hB₁V, fun τ s x hx => ?_, fun τ s => rfl,
    fun x hx => ?_⟩
  · change H _ 0 (G₁ _ 0 x) = x
    rw [hG₁out _ x fun h => hx (interior_subset (hB₀B (interior_subset h.1))),
      hHfix _ 0 x fun h => hx (interior_subset h)]
  rw [thenMove_one]
  show ψ (H 1 0 (G₁ 1 0 x)) ∈ W \ A
  have hfar : ∀ y ∈ Q, ψ (H 1 0 y) ∈ W \ A := fun y hy =>
    (hQsub (Metric.mem_cthickening_of_dist_le _ y δQ Q hy (by
      rw [dist_eq_norm]
      exact (hHbd 1 0 y).trans (hcn.le.trans (min_le_right _ _))))).2
  by_cases hxo : x ∈ interior B₀ \ good
  swap
  · rw [hG₁out 1 x hxo]
    refine hfar x ?_
    by_cases hxg : x ∈ good
    exacts [.inr hxg, .inl ⟨hx, fun h => hxo ⟨h, hxg⟩⟩]
  have hy : G₁ 1 0 x ∈ interior B₀ \ good :=
    mem_of_isMove (s := 0) hG₁ (fun z hz => hG₁out 1 z hz) hxo
  have hyc : H 1 0 (G₁ 1 0 x) = G₁ 1 0 x + c := by
    rw [hHeq 1 0 _ (interior_subset hy.1), Real.smoothTransition.one, one_smul]
  have hin : G₁ 1 0 x + c ∈ V := by
    rw [← hyc]
    exact hB₁V (interior_subset (mem_of_isMove hH (fun z hz => hHfix 1 0 z hz)
      (hB₀B (interior_subset hy.1))))
  rw [hyc]
  rcases hx with hx | hx
  · simp only [mem_iUnion, mem_image] at hx
    obtain ⟨r, t, -, rfl⟩ := hx
    exact ⟨hVW hin, notMem_of_forall_ne hA hcov (hVN hin) fun j => hgen r j t⟩
  · simp only [mem_iUnion, mem_image] at hx
    obtain ⟨k, q, hq, rfl⟩ := hx
    have hk : k ∈ bad := by
      by_contra hk
      exact hxo.2 (mem_biUnion (show k ∈ badᶜ from hk) (mem_image_of_mem _ hq))
    obtain ⟨i, hi⟩ := e.surjective ⟨k, hk⟩
    obtain rfl : k = e i := (congrArg Subtype.val hi).symm
    rw [hG₁sq i 0 h0 q hq]
    refine (hδsub (Metric.mem_cthickening_of_dist_le _ (S.plaque (e i) mid + c₀) δ _
      ⟨e i, mem_univ _, rfl⟩ ?_)).2
    rw [dist_eq_norm]
    have h1 : S.plaque (e i) (mid + μ • (q - mid)) + c - (S.plaque (e i) mid + c₀) =
        (S.plaque (e i) (mid + μ • (q - mid)) - S.plaque (e i) mid) + (c - c₀) := by abel
    rw [h1]
    linarith [norm_add_le (S.plaque (e i) (mid + μ • (q - mid)) - S.plaque (e i) mid) (c - c₀),
      hsmall i q hq, min_le_left (δ / 2) (min ε δQ / 2)]

end LatticeConjectures.Removal
