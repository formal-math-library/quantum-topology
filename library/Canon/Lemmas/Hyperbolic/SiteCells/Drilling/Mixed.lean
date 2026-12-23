/-
Mixed cells of a drilling and the directions at them.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.Drilling.Basic

/-!
# Mixed cells

At the centre of a mixed cell `A` the direction `N` away from the axis separates the outer sites
of `A` from the others. So in the space of directions the mixed sets of minimisers among `A` are a
graph over the quotient by the agreement subspace of `A` and the line of `N`; in particular a
mixed cell has a smaller one unless it is cut out by a single equation.

## Main results

* `Drilling.mem_cellSpace_of_isMixed_minAt`: the graph property.
* `Drilling.exists_isMixed_minAt`: a mixed set of minimisers over every direction.
* `Drilling.exists_isMixed_subset_finrank`: a mixed cell contains one cut out by one equation.
-/

noncomputable section

open Filter Set
open scoped Topology Pointwise

namespace Hyperbolic.SiteCells.Sites

variable {ι : Type*} (S : Sites ι)

open Classical in
/-- The members of a set of sites whose values in a direction are least among the set. -/
def minAt (A : Finset ι) (ξ : Space) : Finset ι :=
  A.filter fun a => ∀ b ∈ A, S.value a ξ ≤ S.value b ξ

/-- Membership in the least members. -/
theorem mem_minAt {A : Finset ι} {ξ : Space} {a : ι} :
    a ∈ S.minAt A ξ ↔ a ∈ A ∧ ∀ b ∈ A, S.value a ξ ≤ S.value b ξ := by
  simp [minAt]

/-- The least members belong to the set. -/
theorem minAt_subset (A : Finset ι) (ξ : Space) : S.minAt A ξ ⊆ A := fun _ h =>
  (S.mem_minAt.1 h).1

/-- Adding a direction of agreement does not change the least members. -/
theorem minAt_congr {A : Finset ι} {ξ η : Space} (h : η - ξ ∈ S.cellSpace A) :
    S.minAt A η = S.minAt A ξ := by
  ext a
  simp only [mem_minAt]
  refine and_congr_right fun ha => forall₂_congr fun b hb => ?_
  have := S.mem_cellSpace.1 h a ha b hb
  simp only [value, map_sub] at this ⊢
  constructor <;> intro <;> linarith

/-- A scaled direction has the same least members. -/
theorem minAt_smul {A : Finset ι} {ξ : Space} {c : ℝ} (hc : 0 < c) :
    S.minAt A (c • ξ) = S.minAt A ξ := by
  ext a
  simp [mem_minAt, mul_le_mul_iff_right₀ hc]

/-- All members are least exactly in the directions of agreement. -/
theorem minAt_eq_self_iff {A : Finset ι} {ξ : Space} :
    S.minAt A ξ = A ↔ ξ ∈ S.cellSpace A := by
  refine ⟨fun h => S.mem_cellSpace.2 fun a ha b hb =>
    le_antisymm ((S.mem_minAt.1 (h.symm ▸ ha)).2 b hb) ((S.mem_minAt.1 (h.symm ▸ hb)).2 a ha),
    fun h => Finset.Subset.antisymm (S.minAt_subset A ξ) fun a ha => S.mem_minAt.2
      ⟨ha, fun b hb => (S.mem_cellSpace.1 h a ha b hb).le⟩⟩

/-- The minimisers at a point near `y` are the least members in the direction to it of the
minimisers at `y`. -/
theorem eventually_minimisers_eq_minAt {y : Space} (hy : y ∈ future) :
    ∀ᶠ x in 𝓝 y, x ∈ future ∧ S.minimisers x = S.minAt (S.minimisers y) (x - y) := by
  filter_upwards [S.eventually_minimisers_subset hy, isOpen_future.mem_nhds hy] with x hsub hx
  refine ⟨hx, Finset.ext fun a => ?_⟩
  have heq : ∀ a ∈ S.minimisers y, ∀ b ∈ S.minimisers y, S.value a y = S.value b y :=
    fun a ha b hb => le_antisymm ((S.mem_minimisers hy).1 ha b) ((S.mem_minimisers hy).1 hb a)
  constructor
  · intro ha
    refine S.mem_minAt.2 ⟨hsub ha, fun b hb => ?_⟩
    have h1 := (S.mem_minimisers hx).1 ha b
    have h2 := heq a (hsub ha) b hb
    simp only [value, map_sub] at h1 h2 ⊢
    linarith
  · intro ha
    obtain ⟨haA, hle⟩ := S.mem_minAt.1 ha
    obtain ⟨b, hb⟩ := S.minimisers_nonempty hx
    refine (S.mem_minimisers hx).2 fun t => ?_
    have h1 := (S.mem_minimisers hx).1 hb t
    have h2 := heq a haA b (hsub hb)
    have h3 := hle b (hsub hb)
    simp only [value, map_sub] at h1 h2 h3 ⊢
    linarith

/-- The least members of a cell in any direction form a cell. -/
theorem isCell_minAt {A : Finset ι} (C : S.Centres) (hA : S.IsCell A) (h1 : 1 < A.card)
    (ξ : Space) : S.IsCell (S.minAt A ξ) := by
  obtain ⟨hy, hmin⟩ := C.centre_spec A hA h1
  have ht : Tendsto (fun ε : ℝ => C.centre A + ε • ξ) (𝓝[>] 0) (𝓝 (C.centre A)) := by
    have : Continuous fun ε : ℝ => C.centre A + ε • ξ := by fun_prop
    exact (by simpa using this.tendsto 0 : Tendsto _ (𝓝 (0 : ℝ)) _).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, ⟨hf, he⟩, hε⟩ :=
    ((ht.eventually (S.eventually_minimisers_eq_minAt hy)).and self_mem_nhdsWithin).exists
  rw [hmin, add_sub_cancel_left, S.minAt_smul hε] at he
  exact ⟨_, hf, he⟩

namespace Action.Drilling

variable {G : Type*} [Group G] [MulAction G ι] {S : Sites ι} {ρ : S.Action G} (D : Drilling ρ)
  (C : S.Centres)

/-- The direction away from the axis at the centre of a cell. -/
def away (A : Finset ι) : Space := C.centre A - D.base (C.centre A)

variable {A : Finset ι} (hA : S.IsCell A) (hm : D.IsMixed A)

include hA hm in
/-- The centre of a mixed cell is both kept and deep. -/
theorem centre_spec_of_isMixed :
    C.centre A ∈ D.region ∧ D.IsKept (C.centre A) ∧ D.IsDeep (C.centre A) := by
  obtain ⟨hy, hmin⟩ := C.centre_spec A hA hm.one_lt_card
  obtain ⟨⟨q, hq, hqo⟩, w, hw, hwo⟩ := hm
  have hd : D.IsDeep (C.centre A) := ⟨w, hwo, (S.mem_minimisers hy).1 (hmin.symm ▸ hw)⟩
  exact ⟨hd.mem_region hy, ⟨q, hqo, (S.mem_minimisers hy).1 (hmin.symm ▸ hq)⟩, hd⟩

include hA hm in
/-- **Separation**: away from the axis each outer member of a mixed cell falls faster than each
other member. -/
theorem value_away_lt {q w : ι} (hq : q ∈ A) (hqo : q ∈ D.outer) (hw : w ∈ A)
    (hwo : w ∉ D.outer) : S.value q (D.away C A) < S.value w (D.away C A) := by
  obtain ⟨hy, hmin⟩ := C.centre_spec A hA hm.one_lt_card
  have hreg := (D.centre_spec_of_isMixed C hA hm).1
  exact D.value_lt _ hreg q hqo ((S.mem_minimisers hy).1 (hmin.symm ▸ hq)) 1 zero_le_one
    (by simpa using hreg) (by simp) w hwo (by simpa using (S.mem_minimisers hy).1 (hmin.symm ▸ hw))

include hA hm in
/-- **The graph property**: two directions with mixed sets of least members that differ by a
direction of agreement and a multiple of the direction away from the axis differ by a direction
of agreement. -/
theorem mem_cellSpace_of_isMixed_minAt {ξ η : Space} (hξ : D.IsMixed (S.minAt A ξ))
    (hη : D.IsMixed (S.minAt A η)) {e : Space} (he : e ∈ S.cellSpace A) {s : ℝ}
    (h : η - ξ = e + s • D.away C A) : η - ξ ∈ S.cellSpace A := by
  suffices s = 0 by simpa [h, this] using he
  obtain ⟨⟨q, hq, hqo⟩, w, hw, hwo⟩ := hξ
  obtain ⟨⟨q', hq', hqo'⟩, w', hw', hwo'⟩ := hη
  obtain ⟨hqA, hqmin⟩ := S.mem_minAt.1 hq
  obtain ⟨hwA, hwmin⟩ := S.mem_minAt.1 hw
  obtain ⟨hqA', hqmin'⟩ := S.mem_minAt.1 hq'
  obtain ⟨hwA', hwmin'⟩ := S.mem_minAt.1 hw'
  have key : ∀ a ∈ A, ∀ b ∈ A,
      S.value a η - S.value b η =
        S.value a ξ - S.value b ξ + s * (S.value a (D.away C A) - S.value b (D.away C A)) := by
    intro a ha b hb
    have hab := S.mem_cellSpace.1 he a ha b hb
    rw [sub_eq_iff_eq_add] at h
    simp only [value, h, map_add, map_smul, smul_eq_mul] at hab ⊢
    linarith
  rcases lt_trichotomy s 0 with hs | hs | hs
  · nlinarith [key q' hqA' w hwA, hqmin' w hwA, hwmin q' hqA',
      mul_pos_of_neg_of_neg hs (sub_neg.2 (D.value_away_lt C hA hm hqA' hqo' hwA hwo))]
  · exact hs
  · nlinarith [key q hqA w' hwA', hqmin w' hwA', hwmin' q hqA,
      mul_pos hs (sub_pos.2 (D.value_away_lt C hA hm hqA hqo hwA' hwo'))]

include hA hm in
/-- The direction away from the axis is no direction of agreement. -/
theorem away_notMem_cellSpace : D.away C A ∉ S.cellSpace A := fun h =>
  let ⟨⟨q, hq, hqo⟩, w, hw, hwo⟩ := hm
  (D.value_away_lt C hA hm hq hqo hw hwo).ne (S.mem_cellSpace.1 h q hq w hw)

include hA hm in
/-- **Existence**: some translate of a direction along the line away from the axis has a mixed
set of least members. -/
theorem exists_isMixed_minAt (η : Space) :
    ∃ s : ℝ, D.IsMixed (S.minAt A (η + s • D.away C A)) := by
  classical
  set P := A.filter (· ∈ D.outer) with hP
  set Q := A.filter (· ∉ D.outer) with hQ
  obtain ⟨⟨q₀, hq₀, hq₀o⟩, w₀, hw₀, hw₀o⟩ := id hm
  have hPne : P.Nonempty := ⟨q₀, by simp [hP, hq₀, hq₀o]⟩
  have hQne : Q.Nonempty := ⟨w₀, by simp [hQ, hw₀, hw₀o]⟩
  let v : ι → ℝ → ℝ := fun a s => S.value a (η + s • D.away C A)
  have hv : ∀ a s, v a s = S.value a η + s * S.value a (D.away C A) := fun a s => by
    simp [v]
  let F : ℝ → ℝ := fun s => P.inf' hPne (fun a => v a s) - Q.inf' hQne (fun a => v a s)
  have hF : Continuous F := by
    have hc : ∀ a, Continuous (v a) := fun a => by simp only [funext (hv a)]; fun_prop
    exact (Continuous.finset_inf'_apply _ fun a _ => hc a).sub
      (Continuous.finset_inf'_apply _ fun a _ => hc a)
  -- the outer members win far out, and lose far back
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ q ∈ P, ∀ w ∈ Q,
      |S.value q η - S.value w η| < R * (S.value w (D.away C A) - S.value q (D.away C A)) := by
    have hpos : ∀ x ∈ P ×ˢ Q, 0 < S.value x.2 (D.away C A) - S.value x.1 (D.away C A) := by
      intro x hx
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
      simp only [hP, hQ, Finset.mem_filter] at h1 h2
      exact sub_pos.2 (D.value_away_lt C hA hm h1.1 h1.2 h2.1 h2.2)
    let f : ι × ι → ℝ := fun x => |S.value x.1 η - S.value x.2 η| /
      (S.value x.2 (D.away C A) - S.value x.1 (D.away C A))
    have hsum : 0 ≤ ∑ x ∈ P ×ˢ Q, f x :=
      Finset.sum_nonneg fun x hx => div_nonneg (abs_nonneg _) (hpos x hx).le
    refine ⟨(∑ x ∈ P ×ˢ Q, f x) + 1, by linarith, fun q hq w hw => ?_⟩
    have hx := Finset.mem_product.2 (⟨hq, hw⟩ : (q, w).1 ∈ P ∧ (q, w).2 ∈ Q)
    rw [← div_lt_iff₀ (hpos _ hx)]
    exact lt_of_le_of_lt (Finset.single_le_sum (f := f)
      (fun x hx => div_nonneg (abs_nonneg _) (hpos x hx).le) hx) (lt_add_one _)
  have hhi : F R ≤ 0 := by
    obtain ⟨w, hw, hwe⟩ := Q.exists_mem_eq_inf' hQne (fun a => v a R)
    obtain ⟨q, hq⟩ := hPne
    have h := Finset.inf'_le (fun a => v a R) hq
    simp only [F]
    rw [hwe]
    simp only [hv] at h ⊢
    nlinarith [hR q hq w hw, le_abs_self (S.value q η - S.value w η)]
  have hlo : 0 ≤ F (-R) := by
    obtain ⟨q, hq, hqe⟩ := P.exists_mem_eq_inf' hPne (fun a => v a (-R))
    obtain ⟨w, hw⟩ := hQne
    have h := Finset.inf'_le (fun a => v a (-R)) hw
    simp only [F]
    rw [hqe]
    simp only [hv] at h ⊢
    nlinarith [hR q hq w hw, neg_abs_le (S.value q η - S.value w η)]
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc' (show -R ≤ R by linarith) hF.continuousOn ⟨hhi, hlo⟩
  obtain ⟨q, hq, hqe⟩ := P.exists_mem_eq_inf' hPne (fun a => v a s)
  obtain ⟨w, hw, hwe⟩ := Q.exists_mem_eq_inf' hQne (fun a => v a s)
  have heq : v q s = v w s := by simpa [F, hqe, hwe, sub_eq_zero] using hs
  have hmin : ∀ b ∈ A, v q s ≤ v b s := fun b hb => by
    by_cases hbo : b ∈ D.outer
    · exact hqe ▸ Finset.inf'_le _ (by simp [hP, hb, hbo])
    · rw [heq, ← hwe]
      exact Finset.inf'_le _ (by simp [hQ, hb, hbo])
  simp only [hP, hQ, Finset.mem_filter] at hq hw
  exact ⟨s, ⟨q, S.mem_minAt.2 ⟨hq.1, hmin⟩, hq.2⟩, w,
    S.mem_minAt.2 ⟨hw.1, fun b hb => heq.symm.le.trans (hmin b hb)⟩, hw.2⟩

omit hA in
include C hm in
/-- A mixed cell is cut out by at least one equation. -/
theorem finrank_cellSpace_le_three : Module.finrank ℝ (S.cellSpace A) ≤ 3 := by
  obtain ⟨⟨q, hq, hqo⟩, w, hw, hwo⟩ := hm
  have hlt := Submodule.finrank_lt_finrank_of_lt (C.cellSpace_lt (S.isCell_singleton q)
    (Finset.ssubset_iff_subset_ne.2 ⟨Finset.singleton_subset_iff.2 hq, fun h => by
      rw [← h, Finset.mem_singleton] at hw
      exact hwo (hw ▸ hqo)⟩))
  have := (Submodule.finrank_le (S.cellSpace {q})).trans_eq finrank_space
  omega

include C hA hm in
/-- A mixed cell cut out by several equations contains a smaller one. -/
theorem exists_isMixed_ssubset (h : Module.finrank ℝ (S.cellSpace A) ≤ 2) :
    ∃ B ⊂ A, S.IsCell B ∧ D.IsMixed B := by
  set W := S.cellSpace A ⊔ Submodule.span ℝ {D.away C A}
  have hW : W ≠ ⊤ := fun htop => by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (S.cellSpace A)
      (Submodule.span ℝ {D.away C A})
    have h2 : Module.finrank ℝ (Submodule.span ℝ ({D.away C A} : Set Space)) ≤ 1 := by
      simpa using finrank_span_le_card ({D.away C A} : Set Space) (R := ℝ)
    have h4 : Module.finrank ℝ ↥(S.cellSpace A ⊔ Submodule.span ℝ {D.away C A}) = 4 := by
      rw [show S.cellSpace A ⊔ Submodule.span ℝ {D.away C A} = ⊤ from htop, finrank_top,
        finrank_space]
    omega
  obtain ⟨η, -, hη⟩ := SetLike.exists_of_lt hW.lt_top
  obtain ⟨s, hs⟩ := D.exists_isMixed_minAt C hA hm η
  refine ⟨_, Finset.ssubset_iff_subset_ne.2 ⟨S.minAt_subset A _, fun he => hη ?_⟩,
    S.isCell_minAt C hA hm.one_lt_card _, hs⟩
  exact (Submodule.add_mem_iff_left _ (Submodule.mem_sup_right
    (Submodule.smul_mem _ s (Submodule.mem_span_singleton_self _)))).1
      (Submodule.mem_sup_left (S.minAt_eq_self_iff.1 he))

include C hA hm in
/-- **A mixed cell contains a mixed cell cut out by one equation.** -/
theorem exists_isMixed_subset_finrank :
    ∃ B ⊆ A, S.IsCell B ∧ D.IsMixed B ∧ Module.finrank ℝ (S.cellSpace B) = 3 := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  by_cases h : Module.finrank ℝ (S.cellSpace A) ≤ 2
  · obtain ⟨B, hBA, hB, hBm⟩ := D.exists_isMixed_ssubset C hA hm h
    obtain ⟨B', h1, h2⟩ := ih _ (hn ▸ Finset.card_lt_card hBA) hB hBm rfl
    exact ⟨B', h1.trans hBA.subset, h2⟩
  · exact ⟨A, subset_rfl, hA, hm,
      le_antisymm (D.finrank_cellSpace_le_three C hm) (Nat.not_le.1 h)⟩

end Action.Drilling

end Hyperbolic.SiteCells.Sites
