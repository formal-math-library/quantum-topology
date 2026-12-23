/-
Two points at infinity.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Flow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The two points at infinity of a proper function

A proper function `f` to the line adds to a manifold a point where it is `+∞` and one where it is
`-∞`.  A flow extends by fixing them, and a standard pseudo-gradient of a tame Morse function
becomes a flow on a compact space with a strict Lyapunov function, the arctangent of `f`, whose
rest points are the zeros and the two added points.

## Main definitions

* `HandleCalculus.Ends.Completion f`: the manifold with the two points added;
* `HandleCalculus.Ends.Completion.extend φ`: the extended flow.

## Main results

* `HandleCalculus.Ends.Completion.isCompact`: the completion of a proper function is compact;
* `HandleCalculus.Ends.IsGradient.isLyapunovFlow`: the extended flow has a Lyapunov function.
-/

noncomputable section

open Set Filter Function Real Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

namespace Ends

variable {M : Type*} [TopologicalSpace M]

/-- The graph of the arctangent of `f`, with two points over infinity. -/
def completionSet (f : M → ℝ) : Set (OnePoint M × ℝ) :=
  insert (OnePoint.infty, π / 2) (insert (OnePoint.infty, -(π / 2))
    (range fun x : M => ((x : OnePoint M), arctan (f x))))

/-- The manifold with a point at `+∞` and one at `-∞`. -/
abbrev Completion (f : M → ℝ) : Type _ := completionSet f

namespace Completion

variable {f : M → ℝ}

/-- The inclusion of the manifold. -/
def of (f : M → ℝ) (x : M) : Completion f :=
  ⟨((x : OnePoint M), arctan (f x)), mem_insert_of_mem _ (mem_insert_of_mem _ (mem_range_self x))⟩

/-- The point at `+∞`. -/
def upper (f : M → ℝ) : Completion f := ⟨(OnePoint.infty, π / 2), mem_insert _ _⟩

/-- The point at `-∞`. -/
def lower (f : M → ℝ) : Completion f :=
  ⟨(OnePoint.infty, -(π / 2)), mem_insert_of_mem _ (mem_insert _ _)⟩

/-- The height on the completion. -/
def height (y : Completion f) : ℝ := y.1.2

/-- The extension of a flow fixing the two added points. -/
def extend (φ : ℝ → M → M) (t : ℝ) (y : Completion f) : Completion f :=
  y.1.1.elim y fun x => of f (φ t x)

omit [TopologicalSpace M] in
/-- Every point is one of the manifold or one of the two added ones. -/
theorem cases (y : Completion f) : (∃ x, of f x = y) ∨ y = upper f ∨ y = lower f := by
  obtain ⟨y, h | h | ⟨x, h⟩⟩ := y
  exacts [.inr (.inl (Subtype.ext h)), .inr (.inr (Subtype.ext h)), .inl ⟨x, Subtype.ext h⟩]

omit [TopologicalSpace M] in
/-- The inclusion is injective. -/
theorem of_injective : Injective (of f) := fun _ _ h =>
  OnePoint.coe_injective (congrArg (fun y => y.1.1) h)

omit [TopologicalSpace M] in
/-- The added points are outside the manifold. -/
theorem of_ne (x : M) : of f x ≠ upper f ∧ of f x ≠ lower f :=
  ⟨fun h => OnePoint.coe_ne_infty x (congrArg (fun y => y.1.1) h),
    fun h => OnePoint.coe_ne_infty x (congrArg (fun y => y.1.1) h)⟩

omit [TopologicalSpace M] in
/-- The two added points are different. -/
theorem upper_ne_lower : upper f ≠ lower f := fun h => by
  have := congrArg (fun y => y.1.2) h
  simp only [upper, lower] at this
  linarith [pi_pos]

omit [TopologicalSpace M] in
/-- The extension on the manifold. -/
@[simp] theorem extend_of (φ : ℝ → M → M) (t : ℝ) (x : M) :
    extend φ t (of f x) = of f (φ t x) := rfl

omit [TopologicalSpace M] in
/-- The extension at `+∞`. -/
@[simp] theorem extend_upper (φ : ℝ → M → M) (t : ℝ) : extend φ t (upper f) = upper f := rfl

omit [TopologicalSpace M] in
/-- The extension at `-∞`. -/
@[simp] theorem extend_lower (φ : ℝ → M → M) (t : ℝ) : extend φ t (lower f) = lower f := rfl

/-- The inclusion of the manifold is an open embedding. -/
theorem isOpenEmbedding_of (hc : Continuous f) : Topology.IsOpenEmbedding (of f) := by
  have hcont : Continuous (of f) :=
    (OnePoint.continuous_coe.prodMk (continuous_arctan.comp hc)).subtype_mk _
  refine ⟨⟨Topology.IsInducing.of_comp hcont (g := fun y : Completion f => y.1.1)
    (continuous_fst.comp continuous_subtype_val)
    OnePoint.isOpenEmbedding_coe.isInducing, of_injective⟩, ?_⟩
  have e : range (of f) = (fun y : Completion f => y.1.1) ⁻¹' range ((↑) : M → OnePoint M) := by
    ext y
    rcases cases y with ⟨x, rfl⟩ | rfl | rfl
    · exact iff_of_true (mem_range_self x) ⟨x, rfl⟩
    · exact iff_of_false (fun ⟨x, hx⟩ => (of_ne x).1 hx) OnePoint.infty_notMem_range_coe
    · exact iff_of_false (fun ⟨x, hx⟩ => (of_ne x).2 hx) OnePoint.infty_notMem_range_coe
  rw [e]
  exact OnePoint.isOpen_range_coe.preimage (continuous_fst.comp continuous_subtype_val)

section Proper

variable [T2Space M]

omit [T2Space M] in
/-- A map along which `f` tends to `+∞` leaves every compact set. -/
theorem tendsto_cocompact_of_atTop (hc : Continuous f) {α : Type*} {u : α → M} {l : Filter α}
    (h : Tendsto (fun a => f (u a)) l atTop) : Tendsto u l (cocompact M) := by
  refine hasBasis_cocompact.tendsto_right_iff.2 fun K hK => ?_
  obtain ⟨c, hcK⟩ := (hK.image hc).bddAbove
  filter_upwards [h.eventually_gt_atTop c] with a ha hK'
  exact (hcK (mem_image_of_mem f hK')).not_gt ha

omit [T2Space M] in
/-- A map along which `f` tends to `-∞` leaves every compact set. -/
theorem tendsto_cocompact_of_atBot (hc : Continuous f) {α : Type*} {u : α → M} {l : Filter α}
    (h : Tendsto (fun a => f (u a)) l atBot) : Tendsto u l (cocompact M) :=
  tendsto_cocompact_of_atTop (f := fun x => -f x) hc.neg (tendsto_neg_atBot_atTop.comp h)

/-- A map tends to `+∞` if and only if `f` does along it. -/
theorem tendsto_upper_iff (hc : Continuous f) {α : Type*} {u : α → M} {l : Filter α} :
    Tendsto (fun a => of f (u a)) l (𝓝 (upper f)) ↔ Tendsto (fun a => f (u a)) l atTop := by
  rw [tendsto_subtype_rng]
  constructor
  · intro h
    have h2 : Tendsto (fun a => arctan (f (u a))) l (𝓝 (π / 2)) := h.snd_nhds
    exact tendsto_atTop.2 fun c => ((h2.eventually (eventually_gt_nhds
      (arctan_lt_pi_div_two c))).mono fun a ha => (arctan_strictMono.lt_iff_lt.1 ha).le)
  · intro h
    refine Tendsto.prodMk_nhds (OnePoint.tendsto_coe_infty.comp ?_)
      ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h)
    rw [coclosedCompact_eq_cocompact]
    exact tendsto_cocompact_of_atTop hc h

/-- A map tends to `-∞` if and only if `f` does along it. -/
theorem tendsto_lower_iff (hc : Continuous f) {α : Type*} {u : α → M} {l : Filter α} :
    Tendsto (fun a => of f (u a)) l (𝓝 (lower f)) ↔ Tendsto (fun a => f (u a)) l atBot := by
  rw [tendsto_subtype_rng]
  constructor
  · intro h
    have h2 : Tendsto (fun a => arctan (f (u a))) l (𝓝 (-(π / 2))) := h.snd_nhds
    exact tendsto_atBot.2 fun c => ((h2.eventually (eventually_lt_nhds
      (neg_pi_div_two_lt_arctan c))).mono fun a ha => (arctan_strictMono.lt_iff_lt.1 ha).le)
  · intro h
    refine Tendsto.prodMk_nhds (OnePoint.tendsto_coe_infty.comp ?_)
      ((tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h)
    rw [coclosedCompact_eq_cocompact]
    exact tendsto_cocompact_of_atBot hc h

/-- The completion of a proper function is compact. -/
theorem isCompact (hc : Continuous f) (hp : Tendsto (fun x => |f x|) (cocompact M) atTop) :
    IsCompact (completionSet f) := by
  have hsub : completionSet f ⊆ univ ×ˢ Icc (-(π / 2)) (π / 2) := by
    rintro q (rfl | rfl | ⟨x, rfl⟩)
    · exact ⟨trivial, by linarith [pi_pos], le_rfl⟩
    · exact ⟨trivial, le_rfl, by linarith [pi_pos]⟩
    · exact ⟨trivial, (neg_pi_div_two_lt_arctan _).le, (arctan_lt_pi_div_two _).le⟩
  refine (isCompact_univ.prod isCompact_Icc).of_isClosed_subset ?_ hsub
  set ι : M → OnePoint M × ℝ := fun x => ((x : OnePoint M), arctan (f x))
  suffices H : closure (range ι) ⊆ completionSet f by
    refine isClosed_of_closure_subset ?_
    rw [completionSet, insert_eq, insert_eq, closure_union, closure_union, closure_singleton,
      closure_singleton]
    exact union_subset (fun q hq => .inl hq)
      (union_subset (fun q hq => .inr (.inl hq)) H)
  rintro ⟨p, r⟩ hq
  set l := comap ι (𝓝 (p, r))
  have hne : l.NeBot := comap_neBot_iff_frequently.2 (mem_closure_iff_frequently.1 hq)
  have h1 : Tendsto (fun x : M => (x : OnePoint M)) l (𝓝 p) :=
    (continuous_fst.tendsto _).comp (tendsto_comap (f := ι))
  have h2 : Tendsto (fun x => arctan (f x)) l (𝓝 r) :=
    (continuous_snd.tendsto _).comp (tendsto_comap (f := ι))
  induction p using OnePoint.rec with
  | infty =>
    have hl : l ≤ cocompact M := by
      rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
      exact tendsto_iff_comap.1 h1
    have h3 : Tendsto (fun x => |arctan (f x)|) l (𝓝 (π / 2)) := by
      refine ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (hp.mono_left hl)).congr fun x => ?_
      rcases le_total 0 (f x) with h | h
      · simp [abs_of_nonneg h,
          abs_of_nonneg (arctan_zero.ge.trans (arctan_strictMono.monotone h))]
      · simp [abs_of_nonpos h, arctan_neg,
          abs_of_nonpos ((arctan_strictMono.monotone h).trans_eq arctan_zero)]
    rcases eq_or_eq_neg_of_abs_eq (tendsto_nhds_unique h2.abs h3) with rfl | rfl
    exacts [.inl rfl, .inr (.inl rfl)]
  | coe x =>
    have hl : l ≤ 𝓝 x := by
      rw [← OnePoint.comap_coe_nhds]
      exact tendsto_iff_comap.1 h1
    exact .inr (.inr ⟨x, Prod.ext rfl (tendsto_nhds_unique
      (((continuous_arctan.comp hc).tendsto x).mono_left hl) h2)⟩)

/-- The completion of a proper function is compact. -/
theorem compactSpace (hc : Continuous f) (hp : Tendsto (fun x => |f x|) (cocompact M) atTop) :
    CompactSpace (Completion f) :=
  isCompact_iff_compactSpace.1 (isCompact hc hp)

variable {n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M}

omit [T2Space M] in
/-- Points of large height keep a large height for a bounded time under any flow. -/
theorem eventually_flow_atTop (hc : Continuous f)
    (hp : ∀ c, IsCompact (f ⁻¹' {c})) (hφ : IsFlowOf φ X) (T c : ℝ) :
    ∃ c', ∀ x, c' < f x → ∀ t, |t| ≤ T → c < f (φ t x) := by
  obtain ⟨b, hb⟩ := (((isCompact_Icc (a := -T) (b := T)).prod (hp c)).image
    hφ.continuous).image hc |>.bddAbove
  refine ⟨max b c, fun x hx t ht => by_contra fun hle => ?_⟩
  obtain ⟨s, hs, hfs⟩ := intermediate_value_uIcc (f := fun s => f (φ s x)) (a := t) (b := 0)
    (hc.comp (hφ.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn
    (show c ∈ uIcc (f (φ t x)) (f (φ 0 x)) by
      rw [hφ.map_zero]
      exact Icc_subset_uIcc ⟨not_lt.1 hle, ((le_max_right b c).trans_lt hx).le⟩)
  have hsT : |s| ≤ T := le_trans (by simpa using abs_sub_right_of_mem_uIcc hs) ht
  have := hb (mem_image_of_mem f (mem_image_of_mem (fun q : ℝ × M => φ q.1 q.2)
    (show (-s, φ s x) ∈ Icc (-T) T ×ˢ (f ⁻¹' {c}) from
      ⟨abs_le.1 (by rwa [abs_neg]), hfs⟩)))
  simp only [hφ.neg_apply] at this
  linarith [le_max_left b c]

omit [T2Space M] in
/-- The extended flow is continuous at an added point through which the flow tends to it. -/
private theorem continuousAt_extend {P : Completion f} (hP : ∀ t, extend φ t P = P) {l : Filter M}
    (hin : Tendsto (of f) l (𝓝 P))
    (hout : ∀ s ∈ l, ∀ᶠ y in 𝓝 P, y = P ∨ y ∈ of f '' s) {t₀ : ℝ}
    (hflow : Tendsto (fun q : ℝ × M => φ q.1 q.2) (𝓝 t₀ ×ˢ l) l) :
    ContinuousAt (fun q : ℝ × Completion f => extend φ q.1 q.2) (t₀, P) := by
  intro U hU
  simp only [hP] at hU
  rw [mem_map, nhds_prod_eq, mem_prod_iff]
  obtain ⟨I, hI, s, hs, hIs⟩ := mem_prod_iff.1 (hflow (hin hU))
  refine ⟨I, hI, _, hout s hs, fun q ⟨hq, hq'⟩ => ?_⟩
  rcases hq' with h | ⟨x, hx, h⟩
  · simpa only [mem_preimage, h, hP] using mem_of_mem_nhds hU
  · simpa only [mem_preimage, ← h, extend_of] using hIs (mk_mem_prod hq hx)

/-- The extended flow is continuous. -/
theorem continuous_extend (hc : Continuous f)
    (hp : Tendsto (fun x => |f x|) (cocompact M) atTop) (hφ : IsFlowOf φ X) :
    Continuous fun q : ℝ × Completion f => extend φ q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨t₀, y⟩ => ?_
  have hlev : ∀ c, IsCompact (f ⁻¹' {c}) := fun c => by
    obtain ⟨K, hK, hKf⟩ := mem_cocompact.1 (hp.eventually_gt_atTop |c|)
    exact hK.of_isClosed_subset (isClosed_singleton.preimage hc)
      fun x (hx : f x = c) => by_contra fun h => (hx ▸ hKf h : |c| < |c|).ne rfl
  have ht : ∀ᶠ t in 𝓝 t₀, |t| ≤ |t₀| + 1 :=
    (continuous_abs.tendsto t₀).eventually (eventually_le_nhds (lt_add_one _))
  have hne : -(π / 2) < π / 2 := by linarith [pi_pos]
  rcases cases y with ⟨x, rfl⟩ | rfl | rfl
  · refine ((Topology.IsOpenEmbedding.id.prodMap (isOpenEmbedding_of hc)).continuousAt_iff
      (x := (t₀, x))).1 ?_
    exact ((isOpenEmbedding_of hc).continuous.comp hφ.continuous).continuousAt
  · refine continuousAt_extend (fun _ => rfl) (l := comap f atTop)
      ((tendsto_upper_iff hc (u := id)).2 tendsto_comap) (fun s hs => ?_) ?_
    · obtain ⟨S, hS, hSs⟩ := mem_comap.1 hs
      obtain ⟨c, hcS⟩ := mem_atTop_sets.1 hS
      filter_upwards [((continuous_snd.comp continuous_subtype_val).tendsto (upper f)).eventually
        (eventually_gt_nhds (show arctan c < (upper f).1.2 from arctan_lt_pi_div_two c)),
        ((continuous_snd.comp continuous_subtype_val).tendsto (upper f)).eventually
        (eventually_gt_nhds (show -(π / 2) < (upper f).1.2 from hne))] with z hz hz'
      rcases cases z with ⟨x, rfl⟩ | rfl | rfl
      · exact .inr ⟨x, hSs (hcS _ (arctan_strictMono.lt_iff_lt.1 hz).le), rfl⟩
      · exact .inl rfl
      · exact absurd hz' (lt_irrefl _)
    · refine tendsto_comap_iff.2 (tendsto_atTop.2 fun c => ?_)
      obtain ⟨c', hc'⟩ := eventually_flow_atTop hc hlev hφ (|t₀| + 1) c
      filter_upwards [ht.prod_mk ((tendsto_comap (f := f)).eventually_gt_atTop c')]
        with q hq using (hc' q.2 hq.2 q.1 hq.1).le
  · refine continuousAt_extend (fun _ => rfl) (l := comap f atBot)
      ((tendsto_lower_iff hc (u := id)).2 tendsto_comap) (fun s hs => ?_) ?_
    · obtain ⟨S, hS, hSs⟩ := mem_comap.1 hs
      obtain ⟨c, hcS⟩ := mem_atBot_sets.1 hS
      filter_upwards [((continuous_snd.comp continuous_subtype_val).tendsto (lower f)).eventually
        (eventually_lt_nhds (show (lower f).1.2 < arctan c from neg_pi_div_two_lt_arctan c)),
        ((continuous_snd.comp continuous_subtype_val).tendsto (lower f)).eventually
        (eventually_lt_nhds (show (lower f).1.2 < π / 2 from hne))] with z hz hz'
      rcases cases z with ⟨x, rfl⟩ | rfl | rfl
      · exact .inr ⟨x, hSs (hcS _ (arctan_strictMono.lt_iff_lt.1 hz).le), rfl⟩
      · exact absurd hz' (lt_irrefl _)
      · exact .inl rfl
    · refine tendsto_comap_iff.2 (tendsto_atBot.2 fun c => ?_)
      obtain ⟨c', hc'⟩ := eventually_flow_atTop (f := fun x => -f x) hc.neg (fun d => by
        simpa [Set.preimage, neg_eq_iff_eq_neg] using hlev (-d)) hφ (|t₀| + 1) (-c)
      filter_upwards [ht.prod_mk ((tendsto_comap (f := f)).eventually_lt_atBot (-c'))]
        with q hq
      exact (neg_lt_neg_iff.1 (hc' q.2 (by linarith [hq.2]) q.1 hq.1)).le

end Proper

end Completion

open Completion in
/-- The extended flow of a standard pseudo-gradient of a tame Morse function has a strict
Lyapunov function. -/
theorem IsGradient.isLyapunovFlow {n : ℕ} [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] {E : Ends n M} {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → M → M} (hX : E.IsGradient f X) (hf : E.IsMorse f) (hφ : IsFlowOf φ X) :
    IsLyapunovFlow (extend (f := f) φ) Completion.height
      (of f '' {p | X p = 0} ∪ {upper f, lower f}) where
  continuous := continuous_extend hf.isMorse.1.continuous hf.isTame.tendsto_abs hφ
  map_zero y := by rcases cases y with ⟨x, rfl⟩ | rfl | rfl <;> simp [hφ.map_zero]
  map_add s t y := by rcases cases y with ⟨x, rfl⟩ | rfl | rfl <;> simp [hφ.map_add]
  continuous_height := continuous_snd.comp continuous_subtype_val
  finite := ((hX.finite_setOf_eq_zero hf).image _).union (toFinite _)
  fixed p hp t := by
    rcases hp with ⟨x, hx, rfl⟩ | rfl | rfl
    · rw [extend_of, hφ.eq_self_of_field_eq_zero hX.pseudo.contMDiff_field hx]
    all_goals simp
  strictMono y hy := by
    rcases cases y with ⟨x, rfl⟩ | rfl | rfl
    · exact arctan_strictMono.comp (hX.pseudo.strictMono_height hφ hf.isMorse.1 fun hc =>
        hy (.inl ⟨x, hX.pseudo.eq_zero x hc, rfl⟩))
    all_goals exact absurd (.inr (by simp)) hy

end Ends

end HandleCalculus

end
