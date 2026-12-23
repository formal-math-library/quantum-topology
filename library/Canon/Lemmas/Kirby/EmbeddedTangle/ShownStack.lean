/-
Products of Kirby tangles are shown by stacks of Kirby tangles in the cube.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Shown
import Canon.Lemmas.Kirby.EmbeddedTangle.Stack
import Canon.Lemmas.StatementNotions.KirbyUpright

/-!
# Stacks that show products

Let a Kirby tangle consist of two Kirby tangles on top of each other, in any boxes.  Near all the
points at which the two end, one map of space sets them upright.  It does so with the whole Kirby
tangle, too.  Therefore these three Kirby tangles are shown by two Kirby tangles in the cube and a
stack of them.

## Main results

* `StatementNotions.KirbyTangle.exists_isProduct_hasVerticalEnds`: the factors become upright.
* `Kirby.CubeTangle.exists_shows_isStack`: products are shown by stacks.
-/

open Filter Function Metric Set StatementNotions TangleB Topology
open scoped ContDiff

noncomputable section

namespace TangleB

variable {a c a₁ c₁ a₂ c₂ : ℕ} {S₁ : TangleB a₁ c₁} {S₂ : TangleB a₂ c₂} {T : TangleB a c}

section Sparse

variable {ι : Type*} [Fintype ι] {E : ι → ℝ × ℝ × ℝ} {φ : ∀ e, ContDiffBump (E e)} {k : ι → ℝ}
  {r u : ℝ}

/-- Points whose images are far from the points `E e` do not move. -/
theorem IsSparse.eventually_upright_eq (h : IsSparse φ r) (hk : ∀ e, |k e| ≤ 1)
    (hu : u ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ × ℝ} (hp : ∀ e, 4 * r ≤ dist (upright φ k u p) (E e)) :
    ∀ᶠ q in 𝓝 p, upright φ k u q = q := by
  refine h.eventuallyEq fun e => ?_
  by_contra! hlt
  exact (h.dist_upright_lt (hk e) hu (hlt.trans_lt (by linarith [h.pos]))).not_ge (hp e)

/-- The map that sets ends upright, between translations. -/
theorem IsSparse.exists_sub (h : IsSparse φ r) (v : ℝ × ℝ × ℝ) :
    ∃ φ' : ∀ e, ContDiffBump (E e - v), IsSparse φ' r ∧
      ∀ k u q, upright φ' k u q = upright φ k u (q + v) - v := by
  refine ⟨fun e => ⟨(φ e).rIn, (φ e).rOut, (φ e).rIn_pos, (φ e).rIn_lt_rOut⟩,
    ⟨h.pos, h.rOut_eq, fun e e' he => (h.sep e e' he).trans_eq (dist_sub_right _ _ _).symm⟩,
    fun k u q => ?_⟩
  have hφ : ∀ e, (⟨(φ e).rIn, (φ e).rOut, (φ e).rIn_pos, (φ e).rIn_lt_rOut⟩ :
      ContDiffBump (E e - v)) q = φ e (q + v) := fun e => by
    rw [ContDiffBump.apply, ContDiffBump.apply, sub_sub_eq_add_sub]
  simp only [upright, hφ, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    sub_sub_eq_add_sub]
  abel

end Sparse

theorem endPoint_mem_orientedCarrier (S : TangleB a c) (e : Fin a × Bool) :
    (S.endPoint e, (if e.2 then (-1 : ℝ) else 1) • S.inward e) ∈ S.orientedCarrier := by
  obtain ⟨i, b⟩ := e
  cases b
  · simpa [inward, endPoint] using S.mem_orientedCarrier_arc i (t := 0) (by simp) one_pos
  · simpa [inward, endPoint] using S.mem_orientedCarrier_arc i (t := 1) (by simp) one_pos

/-- Where two tangles on top of each other meet, the velocities directed into them are opposite. -/
theorem IsProduct.exists_inward_eq (h : IsProduct S₁ S₂ T) {i : Fin a₁ × Bool} {j : Fin a₂ × Bool}
    (he : S₂.endPoint j = S₁.endPoint i + (0, 0, S₂.height)) :
    (S₁.endPoint i).2.2 = 0 ∧ ∃ κ : ℝ, 0 < κ ∧ S₂.inward j = -κ • S₁.inward i := by
  obtain ⟨i, b⟩ := i
  have hz : (S₁.endPoint (i, b)).2.2 = 0 := by
    have h1 := (S₂.endPoint_mem_endLines j).2.2.2
    have h3 : (S₂.endPoint j).2.2 = (S₁.endPoint (i, b)).2.2 + S₂.height := by rw [he]; rfl
    have := S₁.height_pos
    have := S₂.height_pos
    rcases h1 with h1 | h1 <;> rcases (S₁.endPoint_mem_endLines (i, b)).2.2.2 with h2 | h2 <;>
      linarith
  obtain ⟨j', hj⟩ := h.exists_endPoint_eq_add i b hz
  obtain rfl : j = (j', !b) := S₂.endPoint_injective (he.trans hj.symm)
  have h1 := S₁.endPoint_mem_orientedCarrier (i, b)
  have h2 := S₂.endPoint_mem_orientedCarrier (j', !b)
  have hp : S₁.endPoint (i, b) = ((S₁.endPoint (i, b)).1, 0, 0) :=
    Prod.ext rfl (Prod.ext (S₁.endPoint_mem_endLines (i, b)).2.2.1 hz)
  rw [hp, h.ends_iff] at h1
  rw [hj, hp, show ((S₁.endPoint (i, b)).1, (0 : ℝ), (0 : ℝ)) + (0, 0, S₂.height) =
    ((S₁.endPoint (i, b)).1, 0, S₂.height) by simp] at h2
  obtain ⟨κ, hκ, e⟩ := S₂.exists_pos_smul_eq_of_mem_orientedCarrier h1 h2
  exact ⟨hz, κ, hκ, by cases b <;> simpa [neg_eq_iff_eq_neg] using e⟩

/-- Near a point at which one of two tangles on top of each other ends, both are steep. -/
theorem IsProduct.exists_isSteep (h : IsProduct S₁ S₂ T) (h₁ : ∀ i, proj (S₁.inward i) ≠ 0)
    (h₂ : ∀ i, proj (S₂.inward i) ≠ 0) {e : ℝ × ℝ × ℝ} (he : e ∈ stackPoints S₁ S₂) :
    ∃ k : ℝ, |k| ≤ 1 ∧ ∀ᶠ R in 𝓝 (0 : ℝ),
      ((∃ p ∈ S₂.carrier, dist p e < R) → e ∈ endLines S₂.width S₂.height ∧ IsSteep S₂ e k R) ∧
      ((∃ p ∈ S₁.carrier, dist p (e - (0, 0, S₂.height)) < R) →
        e - (0, 0, S₂.height) ∈ endLines S₁.width S₁.height ∧
          IsSteep S₁ (e - (0, 0, S₂.height)) k R) := by
  obtain ⟨k, hk, k₁, k₂⟩ : ∃ k : ℝ, |k| ≤ 1 ∧
      (∀ i, S₁.endPoint i = e - (0, 0, S₂.height) →
        0 < (S₁.height - 2 * (S₁.endPoint i).2.2) * slopeHeight k (S₁.inward i)) ∧
      ∀ j, S₂.endPoint j = e →
        0 < (S₂.height - 2 * (S₂.endPoint j).2.2) * slopeHeight k (S₂.inward j) := by
    by_cases h' : ∃ i, S₁.endPoint i = e - (0, 0, S₂.height)
    · obtain ⟨i, hi⟩ := h'
      refine ⟨S₁.slope i, S₁.abs_slope_le i, fun i' hi' => ?_, fun j hj => ?_⟩
      · rw [S₁.endPoint_injective (hi'.trans hi.symm)]
        exact S₁.slope_pos i (h₁ i)
      · obtain ⟨h0, κ, hκ, e'⟩ := h.exists_inward_eq (hj.trans (eq_add_of_sub_eq hi.symm))
        have h3 := S₁.slope_pos i (h₁ i)
        have h4 : (S₂.endPoint j).2.2 = S₂.height := by
          rw [hj, eq_add_of_sub_eq hi.symm, Prod.snd_add, Prod.snd_add, h0, zero_add]
        rw [h0, mul_zero, sub_zero, mul_pos_iff_of_pos_left S₁.height_pos] at h3
        rw [e', h4, map_smul, smul_eq_mul]
        nlinarith [mul_pos (mul_pos hκ h3) S₂.height_pos]
    · obtain ⟨j, rfl⟩ := he.resolve_right fun ⟨i, hi⟩ => h' ⟨i, eq_sub_of_add_eq hi⟩
      refine ⟨S₂.slope j, S₂.abs_slope_le j, fun i hi => (h' ⟨i, hi⟩).elim, fun j' hj' => ?_⟩
      rw [S₂.endPoint_injective hj']
      exact S₂.slope_pos j (h₂ j)
  have key : ∀ {a c : ℕ} {S : TangleB a c} {p : ℝ × ℝ × ℝ}, (∀ i, S.endPoint i = p →
      0 < (S.height - 2 * (S.endPoint i).2.2) * slopeHeight k (S.inward i)) →
        ∀ᶠ R in 𝓝 (0 : ℝ), ∀ i, S.endPoint i = p → IsSteep S p k R := fun {a c S p} hS =>
    eventually_all.2 fun i => by
      by_cases hi : S.endPoint i = p
      · filter_upwards [(isSmoothFamily_const S).eventually_isSteep i continuous_const
          fun _ _ => hS i hi] with R hR _
        exact hi ▸ hR 0 (by simp)
      · exact .of_forall fun _ h => (hi h).elim
  refine ⟨k, hk, ?_⟩
  filter_upwards [key k₁, key k₂, ge_mem_nhds S₁.height_pos, ge_mem_nhds S₂.height_pos]
    with R r₁ r₂ l₁ l₂
  refine ⟨fun ⟨p, hp, hd⟩ => ?_, fun ⟨p, hp, hd⟩ => ?_⟩
  · obtain ⟨j, hj⟩ := h.exists_endPoint_eq_of_dist_lt he l₁ hp hd
    exact ⟨hj ▸ S₂.endPoint_mem_endLines j, r₂ j hj.symm⟩
  · obtain ⟨i, hi⟩ := h.exists_endPoint_eq_sub_of_dist_lt he l₂ hp hd
    exact ⟨hi ▸ S₁.endPoint_mem_endLines i, r₁ i hi.symm⟩

/-- The points at which two tangles on top of each other end are not between their faces. -/
theorem notMem_Ioo_of_mem_stackPoints {e : ℝ × ℝ × ℝ} (he : e ∈ stackPoints S₁ S₂) :
    e.2.2 ∉ Ioo 0 S₂.height ∧ (e - (0, 0, S₂.height)).2.2 ∉ Ioo 0 S₁.height := by
  have := S₁.height_pos
  have := S₂.height_pos
  have h : (e - (0, 0, S₂.height)).2.2 = e.2.2 - S₂.height := rfl
  rw [h, mem_Ioo, mem_Ioo]
  rcases he with ⟨j, rfl⟩ | ⟨i, rfl⟩
  · rcases (S₂.endPoint_mem_endLines j).2.2.2 with hz | hz <;> rw [hz] <;>
      constructor <;> rintro ⟨h1, h2⟩ <;> linarith
  · simp only [Prod.snd_add]
    rcases (S₁.endPoint_mem_endLines i).2.2.2 with hz | hz <;> rw [hz] <;>
      constructor <;> rintro ⟨h1, h2⟩ <;> linarith

end TangleB

variable {a c m a₁ c₁ m₁ a₂ c₂ m₂ : ℕ} {K₁ : KirbyTangle a₁ c₁ m₁} {K₂ : KirbyTangle a₂ c₂ m₂}
  {K : KirbyTangle a c m}

namespace StatementNotions.KirbyTangle

/-- **The factors of a product become upright** together with the product. -/
theorem exists_isProduct_hasVerticalEnds
    (h : K₂.toTangleB.IsProduct K₁.toTangleB K.toTangleB)
    (hd : range K.disk = range K₁.disk ∪ (fun Δ w => Δ w + (0, 0, K₁.height)) '' range K₂.disk) :
    ∃ (M₁ : KirbyTangle a₁ c₁ m₁) (M₂ : KirbyTangle a₂ c₂ m₂) (M : KirbyTangle a c m),
      (K₁.FreeEndIsotopic M₁ ∧ K₂.FreeEndIsotopic M₂ ∧ K.FreeEndIsotopic M) ∧
      (M₁.disk = K₁.disk ∧ M₂.disk = K₂.disk ∧ M.disk = K.disk) ∧
      M₁.width = K₁.width ∧ M₁.height = K₁.height ∧ M₂.height = K₂.height ∧
      M₁.toTangleB.HasVerticalEnds ∧ M₂.toTangleB.HasVerticalEnds ∧
      M₂.toTangleB.IsProduct M₁.toTangleB M.toTangleB := by
  have : Fintype (stackPoints K₂.toTangleB K₁.toTangleB) := (finite_stackPoints _ _).fintype
  choose k hk hst using fun e : stackPoints K₂.toTangleB K₁.toTangleB =>
    h.exists_isSteep K₂.proj_inward_ne_zero K₁.proj_inward_ne_zero e.2
  -- the radius
  have hsep : ∀ e e' : stackPoints K₂.toTangleB K₁.toTangleB, ∀ᶠ R in 𝓝 (0 : ℝ),
      e ≠ e' → 2 * R ≤ dist (e : ℝ × ℝ × ℝ) e' := fun e e' => by
    rcases eq_or_ne e e' with rfl | hne
    · exact .of_forall fun _ h => (h rfl).elim
    · filter_upwards [ge_mem_nhds (half_pos (dist_pos.2 (Subtype.coe_ne_coe.2 hne)))] with R hR _
      linarith
  have hdisk : ∀ {a c m : ℕ} (K : KirbyTangle a c m) {e : ℝ × ℝ × ℝ}, e.2.2 ∉ Ioo 0 K.height →
      ∀ᶠ R in 𝓝 (0 : ℝ), ∀ i, ∀ w ∈ closedBall (0 : ℂ) 1, R < dist (K.disk i w) e :=
    fun {a c m} K e he => eventually_all.2 fun i => eventually_forall_lt (isCompact_closedBall 0 1)
      ((K.areSpanningDisks.1 i).continuous.dist continuous_const) fun w hw => dist_pos.2 fun h => by
        obtain ⟨-, -, -, -, b5, b6⟩ := (K.areSpanningDisks.2.2.1 i w hw).2
        exact he (h ▸ ⟨b5, b6⟩)
  have hdisk₁ := eventually_all.2 fun e : stackPoints K₂.toTangleB K₁.toTangleB =>
    hdisk K₁ (notMem_Ioo_of_mem_stackPoints e.2).1
  have hdisk₂ := eventually_all.2 fun e : stackPoints K₂.toTangleB K₁.toTangleB =>
    hdisk K₂ (notMem_Ioo_of_mem_stackPoints e.2).2
  obtain ⟨R, ⟨⟨⟨hst, hsep⟩, hd₁, hd₂⟩, l₁, l₂⟩, hR⟩ :=
    ((((((eventually_all.2 hst).and (eventually_all.2 fun e => eventually_all.2 (hsep e))).and
      (hdisk₁.and hdisk₂)).and ((ge_mem_nhds K₁.height_pos).and
        (ge_mem_nhds K₂.height_pos))).filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (s := Ioi 0))).exists
  obtain ⟨r, rfl⟩ : ∃ r, R = 4 * r := ⟨R / 4, by ring⟩
  have hr : 0 < r := by linarith [show (0 : ℝ) < 4 * r from hR]
  obtain ⟨φ, hφ, -⟩ := exists_isSparse (E := Subtype.val) hr fun e e' hne => by
    linarith [hsep e e' hne]
  obtain ⟨φ', hφ', hφφ'⟩ := hφ.exists_sub (0, 0, K₁.height)
  -- the maps
  have hend₁ : ∀ i, K₁.endPoint i ∈
      range (Subtype.val : stackPoints K₂.toTangleB K₁.toTangleB → ℝ × ℝ × ℝ) :=
    fun i => ⟨⟨_, Or.inl ⟨i, rfl⟩⟩, rfl⟩
  have hc₁ : ∀ u ∈ Icc (0 : ℝ) 1, K₁.IsCarriedBy (upright φ k u) := fun u hu =>
    isCarriedBy_upright hφ hk hu l₁ (fun e => (hst e).1) hend₁ fun e i w hw => (hd₁ e i w hw).le
  have hend₂ : ∀ i, K₂.endPoint i ∈
      range fun e : stackPoints K₂.toTangleB K₁.toTangleB => e.1 - (0, 0, K₁.height) :=
    fun i => ⟨⟨_, Or.inr ⟨i, rfl⟩⟩, add_sub_cancel_right _ _⟩
  have hc₂' : ∀ u ∈ Icc (0 : ℝ) 1, K₂.IsCarriedBy (upright φ' k u) := fun u hu =>
    isCarriedBy_upright hφ' hk hu l₂ (fun e => (hst e).2) hend₂ fun e i w hw => (hd₂ e i w hw).le
  have hc₂ : ∀ u ∈ Icc (0 : ℝ) 1, K₂.IsCarriedBy fun q =>
      upright φ k u (q + (0, 0, K₁.height)) - (0, 0, K₁.height) := fun u hu =>
    funext (hφφ' k u) ▸ hc₂' u hu
  have hc : ∀ u ∈ Icc (0 : ℝ) 1, K.IsCarriedBy (upright φ k u) := fun u hu => by
    refine isCarriedBy_of_proj (h.isCarriedBy (hc₁ u hu).toFramedTangleB.toTangleB
      (hc₂ u hu).toFramedTangleB.toTangleB) (fun j hj => ?_) fun p _ i ⟨w, hw, e'⟩ =>
        hφ.eventually_upright_eq hk hu fun e => ?_
    · have hj' := isProjImmersed_of_isBlackboard K.isBlackboard j hj
      rcases h.mem_orientedCarrier_iff.1 (K.jets_subset_orientedCarrier hj) with hj | hj
      · exact hφ.proj_fderiv_ne_zero (fun e he => ((hst e).1 he).2) hj hj'
      · have := hφ'.proj_fderiv_ne_zero (u := u) (fun e he => ((hst e).2 he).2) hj hj'
        rwa [funext (hφφ' k u), fderiv_conj_add, sub_add_cancel] at this
    · rw [← e']
      rcases hd.subset (mem_range_self i) with ⟨j, e⟩ | ⟨_, ⟨j, rfl⟩, e⟩
      · exact e ▸ (hd₁ _ j w hw).le
      · have := (hd₂ ‹_› j w hw).le
        rwa [← dist_add_right _ _ ((0 : ℝ), (0 : ℝ), K₁.height), sub_add_cancel,
          show K₂.disk j w + (0, 0, K₁.height) = K.disk i w from congrFun e w] at this
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => upright φ k p.1 p.2 :=
    contDiff_upright (k := fun _ => k) (fun _ => contDiff_const) contDiff_fst contDiff_snd
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨(hc₁ 1 h01).image, (hc₂ 1 h01).image, (hc 1 h01).image,
    ⟨freeEndIsotopic_image hsm (fun p _ => upright_zero p) hc₁,
      freeEndIsotopic_image ?_ (fun p _ => by simp) hc₂,
      freeEndIsotopic_image hsm (fun p _ => upright_zero p) hc⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl,
    ?_, ?_, ?_⟩
  · exact (hsm.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const))).sub contDiff_const
  · exact hφ.hasVerticalEnds_image hend₁ (hc₁ 1 h01).toFramedTangleB.toTangleB
  · have key : ∀ Φ, Φ = upright φ' k 1 → ∀ hc : K₂.toTangleB.IsCarriedBy Φ,
        hc.image.HasVerticalEnds := by
      rintro _ rfl hc
      exact hφ'.hasVerticalEnds_image hend₂ hc
    exact key _ (funext (hφφ' k 1)).symm (hc₂ 1 h01).toFramedTangleB.toTangleB
  · exact h.image (hc₁ 1 h01).toFramedTangleB.toTangleB (hc₂ 1 h01).toFramedTangleB.toTangleB
      (hc 1 h01).toFramedTangleB.toTangleB

end StatementNotions.KirbyTangle

namespace Kirby.CubeTangle

/-- **Products are shown by stacks.**  If a Kirby tangle consists of two Kirby tangles on top of
each other, then it is shown by a stack of Kirby tangles in the cube that show these two. -/
theorem exists_shows_isStack (h : K₂.toTangleB.IsProduct K₁.toTangleB K.toTangleB)
    (hd : range K.disk = range K₁.disk ∪ (fun Δ w => Δ w + (0, 0, K₁.height)) '' range K₂.disk) :
    ∃ (X Y Z : Finset ℝ) (L₁ : CubeTangle X Y) (L₂ : CubeTangle Y Z) (L : CubeTangle X Z),
      L₁.Shows K₁ ∧ L₂.Shows K₂ ∧ L.Shows K ∧ L₁.IsStack L₂ L := by
  -- the factors are made upright, and their boxes are rescaled to the cube
  obtain ⟨M₁, M₂, M, ⟨i₁, i₂, i⟩, ⟨d₁, d₂, d⟩, hw, hh₁, hh₂, hv₁, hv₂, hM⟩ :=
    KirbyTangle.exists_isProduct_hasVerticalEnds h hd
  rw [← d₁, ← d₂, ← d, ← hh₁] at hd
  obtain ⟨f, g, g₁, hf, hg, hg₁, hf0, hg0, hg₁0, hfw, hgh, hg₁h, hgg⟩ := exists_isIncrDiffeo_stack
    M₁.width_pos one_pos M₂.height_pos M₁.height_pos one_pos one_pos
  have hP := hM.rescale hf hg hg₁ hf0 hg0 hg₁0 hgg
  have hfw₂ : f M₂.width = 1 := (congrArg f hM.1).trans hfw
  have hsrc : (M₂.rescale hf hg₁ hf0 hg₁0).source = (M₁.rescale hf hg hf0 hg0).target := by
    ext x
    rw [KirbyTangle.mem_source_iff, KirbyTangle.mem_target_iff]
    exact (mem_carrier_iff_exists _).trans ((exists_congr fun v => hP.ends_iff x v).trans
      (mem_carrier_iff_exists _).symm)
  let L₁ : CubeTangle _ _ := ⟨M₁.rescale hf hg hf0 hg0, hfw, hgh, rfl, rfl,
    hv₁.rescale hf hg hf0 hg0⟩
  let L₂ : CubeTangle _ _ := ⟨M₂.rescale hf hg₁ hf0 hg₁0, hfw₂, hg₁h, hsrc, rfl,
    hv₂.rescale hf hg₁ hf0 hg₁0⟩
  obtain ⟨L, hL⟩ := L₁.exists_isStack L₂
  have e₁ : (fun q : ℝ × ℝ × ℝ => (f q.1, q.2.1, 1 / 2 * g q.2.2)) =
      fun q => (f q.1, q.2.1, g q.2.2 / 2) := funext fun q => by rw [one_div_mul_eq_div]
  have e₂ : (fun q : ℝ × ℝ × ℝ => (f q.1, q.2.1, 1 / 2 * g q.2.2)) ∘ (· + (0, 0, M₁.height)) =
      fun q => (f q.1, q.2.1, (g₁ q.2.2 + 1) / 2) := funext fun q => by
    simp [hgg, hgh, inv_mul_eq_div]
  have hg' := FramedTangleB.isIncrDiffeo_const_mul (show (0 : ℝ) < 1 / 2 by norm_num)
  have hR := M.isRescaling_rescale hf hg hf0 hg0
  refine ⟨_, _, _, L₁, L₂, L, L₁.shows_self.of_freeEndIsotopic
    (i₁.trans (.of_isRescaling (M₁.isRescaling_rescale hf hg hf0 hg0))).symm,
    L₂.shows_self.of_freeEndIsotopic
      (i₂.trans (.of_isRescaling (M₂.isRescaling_rescale hf hg₁ hf0 hg₁0))).symm,
    ⟨_, i.trans (.of_isRescaling (hR.trans_rescale isIncrDiffeo_id hg' rfl (mul_zero _))), ?_, ?_,
      ?_, ?_⟩, hL⟩
  · exact (congrArg f hM.width_left).trans hfw₂
  · have hh : g M.height = _ := hP.height_eq
    have hg₁h' : (M₂.toTangleB.rescale f g₁ hf hg₁ hf0 hg₁0).height = 1 := hg₁h
    have hgh' : (M₁.toTangleB.rescale f g hf hg hf0 hg0).height = 1 := hgh
    change 1 / 2 * g M.height = 1
    rw [hh, hg₁h', hgh']
    norm_num
  · have c₁ : L₁.undotted = _ := M₁.toTangleB.image_carrier_rescale hf hg hf0 hg0
    have c₂ : L₂.undotted = _ := M₂.toTangleB.image_carrier_rescale hf hg₁ hf0 hg₁0
    have c₃ : M.carrier = _ := hM.carrier_eq
    refine (image_carrier_rescale _ isIncrDiffeo_id hg' rfl (mul_zero _)).trans ?_
    refine (congrArg _ (image_carrier_rescale M.toTangleB hf hg hf0 hg0)).trans ?_
    rw [hL.1, c₁, c₂, c₃, image_image, image_image, image_image]
    exact (image_union _ _ _).trans (congrArg₂ _ (congrArg (· '' _) e₁)
      ((image_comp _ _ _).symm.trans (congrArg (· '' _) e₂)))
  · have c₁ : L₁.disks = _ := M₁.range_image_disk_rescale hf hg hf0 hg0
    have c₂ : L₂.disks = _ := M₂.range_image_disk_rescale hf hg₁ hf0 hg₁0
    have c₃ : (range fun i => M.disk i '' closedBall 0 1) =
        (range fun i => M₁.disk i '' closedBall 0 1) ∪
          ((· + (0, 0, M₁.height)) '' ·) '' range fun i => M₂.disk i '' closedBall 0 1 := by
      refine (range_comp (· '' closedBall 0 1) _).trans ?_
      rw [hd, image_union, ← range_comp, image_image, ← range_comp, ← range_comp]
      exact congrArg _ (congrArg range (funext fun i => (image_image (· + _) _ _).symm))
    rw [KirbyTangle.range_image_disk_rescale, KirbyTangle.range_image_disk_rescale, hL.2, c₁, c₂,
      c₃]
    simp only [image_union, image_image]
    exact congrArg₂ _ (congrArg (fun F => (F '' ·) '' _) e₁) (congrArg (fun F => (F '' ·) '' _) e₂)

end Kirby.CubeTangle

end
