/-
Orbits which run from the lower end to the upper end.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Limits
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.UnitBand
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LinearBox

/-!
# Through orbits

If every zero of a standard pseudo-gradient of a tame Morse function is linear, of index neither
zero nor the dimension, then the points whose orbits come from the lower end and go to the upper
one form an open dense set: such an orbit reaches every height, and the others lie on the countably
many translates of the coordinate planes at the zeros.  So they are also dense in the level of
every cut.

## Main results

* `HandleCalculus.Ends.IsGradient.isOpen_setOf_through`, `dense_setOf_through`;
* `HandleCalculus.Ends.IsGradient.level_subset_closure_through`,
  `exists_mem_level_through`: through orbits in the level of a cut.
-/

noncomputable section

open Set Filter Function Canon Canon.MorseDynamics
open scoped Manifold ContDiff Topology

namespace HandleCalculus

namespace Ends

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : Ends n M} {f h : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M}

/-- The points whose orbits come from the lower end and go to the upper end. -/
abbrev through (E : Ends n M) (φ : ℝ → M → M) : Set M :=
  {x | Tendsto (fun t => φ t x) atBot E.bot ∧ Tendsto (fun t => φ t x) atTop E.top}

omit [T2Space M] in
/-- A through orbit stays one under the flow. -/
theorem flow_mem_through (hφ : IsFlowOf φ X) {x : M} (hx : x ∈ E.through φ) (s : ℝ) :
    φ s x ∈ E.through φ :=
  ⟨(hx.1.comp (tendsto_atBot_add_const_right _ s tendsto_id)).congr fun t => hφ.map_add t s x,
    (hx.2.comp (tendsto_atTop_add_const_right _ s tendsto_id)).congr fun t => hφ.map_add t s x⟩

omit [T2Space M] in
/-- A hyperplane of a chart, moved by one time of the flow, has no interior. -/
private theorem interior_preimage_eq_empty (hφ : IsFlowOf φ X) (τ : ℝ)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (l : Fin n)
    {Z : Set (EuclideanSpace ℝ (Fin n))} (hZt : Z ⊆ e.target) (hZ : ∀ y ∈ Z, y l = 0) :
    interior (φ τ ⁻¹' (e.symm '' Z)) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  set U := φ (-τ) ⁻¹' interior (φ τ ⁻¹' (e.symm '' Z)) with hUdef
  have hU : IsOpen U := isOpen_interior.preimage
    (hφ.continuous.comp (continuous_const.prodMk continuous_id))
  have hUsub : U ⊆ e.symm '' Z := fun y hy => by
    have h : φ (-τ) y ∈ φ τ ⁻¹' (e.symm '' Z) := interior_subset hy
    rwa [mem_preimage, ← hφ.map_add, add_neg_cancel, hφ.map_zero] at h
  have hxU : φ τ x ∈ U := by
    rwa [hUdef, mem_preimage, hφ.neg_apply]
  have hV : IsOpen (e '' U) := e.isOpen_image_of_subset_source hU
    (hUsub.trans (image_subset_iff.2 fun z hz => e.map_target (hZt hz)))
  obtain ⟨z, hz, hzx⟩ := hUsub hxU
  have hzV : z ∈ e '' U := ⟨φ τ x, hxU, by rw [← hzx, e.right_inv (hZt hz)]⟩
  have hlim : Tendsto (fun c : ℝ => z + c • EuclideanSpace.single l (1 : ℝ)) (𝓝 0) (𝓝 z) :=
    (by fun_prop : Continuous fun c : ℝ => z + c • EuclideanSpace.single l (1 : ℝ)).tendsto' _ _
      (by simp)
  obtain ⟨c, hc, hc0⟩ := (((hlim.eventually (hV.mem_nhds hzV)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  obtain ⟨y, hy, hye⟩ := hc
  obtain ⟨w, hw, rfl⟩ := hUsub hy
  rw [e.right_inv (hZt hw)] at hye
  have := hZ w hw
  rw [hye] at this
  simp [hZ z hz] at this
  exact hc0 this

/-- The points whose orbits, run in the direction `d`, tend to a linear zero with a coordinate
growing in that direction lie in countably many closed sets with empty interior. -/
private theorem exists_closed_cover (hφ : IsFlowOf φ X)
    (hXs : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    {p : M} {i : ℕ} (hp : IsLinearZero X p i) {d : ℝ} (hd : d = 1 ∨ d = -1) {l : Fin n}
    (hl : morseSign i l = d) :
    ∃ C : ℤ → Set M, (∀ m, IsClosed (C m) ∧ interior (C m) = ∅) ∧
      {x | Tendsto (fun t => φ (d * t) x) atTop (𝓝 p)} ⊆ ⋃ m, C m := by
  obtain ⟨e, hc⟩ := hp.exists_chart
  obtain ⟨r, hr0, hr⟩ := exists_coordBox_subset (e.open_target.mem_nhds
    (hc.map_center ▸ e.map_source hc.mem_source))
  set Z : Set (EuclideanSpace ℝ (Fin n)) :=
    coordBox r ∩ {y | ∀ k, morseSign i k = d → y k = 0} with hZ
  have hbox : IsCompact (coordBox r : Set (EuclideanSpace ℝ (Fin n))) := by
    have heq : (coordBox r : Set (EuclideanSpace ℝ (Fin n))) =
        EuclideanSpace.equiv (Fin n) ℝ ⁻¹' Set.pi univ fun _ => Icc (-r) r := by
      ext y
      simp [coordBox, abs_le, Pi.le_def, forall_and]
    rw [heq]
    exact (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isCompact_preimage.2
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hZc : IsCompact Z := hbox.inter_right (by
    simp only [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const)
  refine ⟨fun m => φ m ⁻¹' (e.symm '' Z), fun m => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · exact (hZc.image_of_continuousOn (e.continuousOn_symm.mono (inter_subset_left.trans hr))
      ).isClosed.preimage (hφ.continuous.comp (continuous_const.prodMk continuous_id))
  · exact interior_preimage_eq_empty hφ m e l (inter_subset_left.trans hr)
      fun y hy => hy.2 l hl
  obtain ⟨t₀, hs, hbox, hzero⟩ := (hc.tendsto_iff hφ hXs hd hr0 hr).1 hx
  set y := e (φ t₀ x)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, 0 ≤ d * (m - t₀) := by
    rcases hd with rfl | rfl
    exacts [⟨⌈t₀⌉, by linarith [Int.le_ceil t₀]⟩, ⟨⌊t₀⌋, by linarith [Int.floor_le t₀]⟩]
  have hdd : d * d = 1 := by rcases hd with e | e <;> simp [e]
  have hmem : linFlow i (m - t₀) y ∈ Z := by
    refine ⟨fun k => ?_, fun k hk => by simp [y, hzero k hk]⟩
    by_cases hk : morseSign i k = d
    · simp [y, hzero k hk, hr0.le]
    refine le_trans ?_ (hbox k)
    rw [linFlow_apply, abs_mul, Real.abs_exp]
    refine mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
    have hsign : morseSign i k = -d := by
      rcases morseSign_eq_or i k with h | h <;> rcases hd with h' | h' <;>
        simp [h, h'] at hk ⊢
    rw [hsign]
    linarith
  refine mem_iUnion.2 ⟨m, linFlow i (m - t₀) y, hmem, ?_⟩
  rw [← hc.flow_eq hφ hXs hr hs hbox hmem.1, ← hφ.map_add, sub_add_cancel]

namespace IsGradient

variable (hX : E.IsGradient f X) (hf : E.IsMorse f) (hφ : IsFlowOf φ X)
include hX hf hφ

/-- The through orbits form an open set. -/
theorem isOpen_setOf_through : IsOpen (E.through φ) := by
  have hc := hf.isMorse.1.continuous
  obtain ⟨lo, hlo⟩ := ((hX.finite_setOf_eq_zero hf).image f).bddBelow
  obtain ⟨hi, hhi⟩ := ((hX.finite_setOf_eq_zero hf).image f).bddAbove
  have hmono := fun x => monotone_height hX.pseudo hφ hf.isMorse.1 x
  have heq : E.through φ =
      (⋃ t, (fun x => f (φ t x)) ⁻¹' Iio lo) ∩ ⋃ t, (fun x => f (φ t x)) ⁻¹' Ioi hi := by
    ext x
    simp only [through, mem_inter_iff, mem_iUnion, mem_preimage, mem_Iio, mem_Ioi, mem_ofPred_eq]
    refine and_congr
      ⟨fun h => ((hf.isTame.tendsto_bot.comp h).eventually (eventually_lt_atBot lo)).exists,
        fun ⟨t, ht⟩ => ?_⟩
      ⟨fun h => ((hf.isTame.tendsto_top.comp h).eventually (eventually_gt_atTop hi)).exists,
        fun ⟨t, ht⟩ => ?_⟩
    · refine (hX.backward_limit hf hφ x).resolve_left fun ⟨a, ha, hlim⟩ => ?_
      have hle := le_of_tendsto ((hc.tendsto a).comp hlim)
        ((eventually_le_atBot t).mono fun s hs => hmono x hs)
      linarith [hlo (mem_image_of_mem f ha)]
    · refine (hX.forward_limit hf hφ x).resolve_left fun ⟨b, hb, hlim⟩ => ?_
      have hle := ge_of_tendsto ((hc.tendsto b).comp hlim)
        ((eventually_ge_atTop t).mono fun s hs => hmono x hs)
      linarith [hhi (mem_image_of_mem f hb)]
  have hcont : ∀ t, Continuous fun x => f (φ t x) := fun t =>
    hc.comp (hφ.continuous.comp (continuous_const.prodMk continuous_id))
  rw [heq]
  exact (isOpen_iUnion fun t => isOpen_Iio.preimage (hcont t)).inter
    (isOpen_iUnion fun t => isOpen_Ioi.preimage (hcont t))

/-- The through orbits are dense if every zero is linear of middle index. -/
theorem dense_setOf_through (hlin : ∀ p, X p = 0 → ∃ i, 0 < i ∧ i < n ∧ IsLinearZero X p i) :
    Dense (E.through φ) := by
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 n) (M := M)
  have := (hX.finite_setOf_eq_zero hf).to_subtype
  have hXs := hX.pseudo.contMDiff_field
  choose i hi0 hin hi using hlin
  have hd : ∀ σ : Bool, (if σ then (1 : ℝ) else -1) = 1 ∨ (if σ then (1 : ℝ) else -1) = -1 :=
    fun σ => by cases σ <;> simp
  have hl : ∀ (p : {p | X p = 0}) (σ : Bool),
      ∃ l : Fin n, morseSign (i p.1 p.2) l = if σ then (1 : ℝ) else -1 := fun p σ => by
    have := hi0 p.1 p.2
    have := hin p.1 p.2
    cases σ
    · exact ⟨⟨0, by omega⟩, by simp [morseSign, hi0 p.1 p.2]⟩
    · exact ⟨⟨i p.1 p.2, hin p.1 p.2⟩, by simp [morseSign]⟩
  choose l hl using hl
  choose C hC hsub using fun (p : {p | X p = 0}) (σ : Bool) =>
    exists_closed_cover hφ hXs (hi p.1 p.2) (hd σ) (hl p σ)
  refine (dense_iInter_of_isOpen (ι := {p | X p = 0} × Bool × ℤ)
    (f := fun c => (C c.1 c.2.1 c.2.2)ᶜ) (fun c => (hC c.1 c.2.1 c.2.2).1.isOpen_compl)
    fun c => interior_eq_empty_iff_dense_compl.1 (hC c.1 c.2.1 c.2.2).2).mono fun x hx => ?_
  simp only [mem_iInter, mem_compl_iff] at hx
  have key : ∀ (p : {p | X p = 0}) (σ : Bool),
      ¬ Tendsto (fun t => φ ((if σ then (1 : ℝ) else -1) * t) x) atTop (𝓝 p.1) := fun p σ h => by
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hsub p σ h)
    exact hx (p, σ, m) hm
  exact ⟨(hX.backward_limit hf hφ x).resolve_left fun ⟨a, ha, h⟩ => key ⟨a, ha⟩ false
      (by simpa [comp_def] using h.comp tendsto_neg_atTop_atBot),
    (hX.forward_limit hf hφ x).resolve_left fun ⟨b, hb, h⟩ => key ⟨b, hb⟩ true (by simpa using h)⟩

/-- The through orbits are dense in the level of a cut. -/
theorem level_subset_closure_through
    (hlin : ∀ p, X p = 0 → ∃ i, 0 < i ∧ i < n ∧ IsLinearZero X p i) (hh : IsFlowCut X h) :
    {x | h x = 0} ⊆ closure ({x | h x = 0} ∩ E.through φ) := by
  intro x (hx : h x = 0)
  rw [mem_closure_iff]
  intro U hU hxU
  have hnear : ∀ᶠ q in 𝓝 ((0 : ℝ), x), φ q.1 q.2 ∈ U :=
    hφ.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa [hφ.map_zero] using hxU))
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hnear
  obtain ⟨ε, hε, hεA⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hA
  have h0 : h (φ 0 x) = 0 := by rw [hφ.map_zero, hx]
  have hplus : 0 < h (φ ε x) := hh.pos_of_lt hφ h0.ge hε
  have hminus : h (φ (-ε) x) < 0 := lt_of_not_ge fun hge => by
    have := hh.pos_of_lt hφ hge (neg_lt_zero.2 hε)
    linarith
  have hcont : ∀ t, Continuous fun y => h (φ t y) := fun t =>
    hh.contMDiff.continuous.comp (hφ.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨y, hyS, ⟨hyB, hy1⟩, hy2⟩ := (mem_closure_iff_nhds.1
    (hX.dense_setOf_through hf hφ hlin x) _ (inter_mem (inter_mem hB
      ((hcont ε).tendsto x (eventually_gt_nhds hplus)))
      ((hcont (-ε)).tendsto x (eventually_lt_nhds hminus)))).imp fun y hy => And.intro hy.2 hy.1
  obtain ⟨t, ht, ht0⟩ : ∃ t ∈ Icc (-ε) ε, h (φ t y) = 0 :=
    intermediate_value_Icc (by linarith)
      (hh.contMDiff.continuous.comp
        (hφ.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn
      ⟨hy2.le, hy1.le⟩
  refine ⟨φ t y, hAB (show (t, y) ∈ A ×ˢ B from ⟨hεA ?_, hyB⟩), ht0, flow_mem_through hφ hyS t⟩
  simpa [Real.dist_eq, abs_le] using ht

/-- A level of a cut which is not empty has a through orbit. -/
theorem exists_mem_level_through
    (hlin : ∀ p, X p = 0 → ∃ i, 0 < i ∧ i < n ∧ IsLinearZero X p i) (hh : IsFlowCut X h)
    (hne : ∃ x, h x = 0) : ∃ x, h x = 0 ∧ x ∈ E.through φ := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, -, hy⟩ := mem_closure_iff.1 (hX.level_subset_closure_through hf hφ hlin hh hx)
    univ isOpen_univ (mem_univ x)
  exact ⟨y, hy⟩

end IsGradient

end Ends

end HandleCalculus

end
