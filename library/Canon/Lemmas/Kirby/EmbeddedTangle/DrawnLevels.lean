/-
Framed tangles with flat disks in different levels are cut between these.
-/
import Canon.Lemmas.RibbonGraph.EmbeddedDisc
import Canon.Lemmas.Tangle.SlabOf

/-!
# Tangles with disks in level position

A framed tangle with flat round disks in different levels, near which it is vertical, is cut into
pieces without disks and rows of vertical strands with one disk.

## Main definitions

* `Kirby.IsInductive Q`: properties of such pieces and their products.

## Main results

* `Kirby.IsInductive.of_levels`
-/

open Function Metric Set TangleB
open RibbonGraphB (discCoords)
open scoped Topology

noncomputable section

namespace Kirby

variable {a c : ℕ} {T : FramedTangleB a c}

/-- A framed tangle that is vertical and flat near a level is so near all levels close to it. -/
theorem exists_forall_isVerticalAt {ζ : ℝ} (hv : T.toTangleB.IsVerticalAt ζ) (hf : T.IsFlatAt ζ) :
    ∃ δ > 0, (∀ ζ', |ζ' - ζ| < δ → T.toTangleB.IsVerticalAt ζ' ∧ T.IsFlatAt ζ') ∧
      (∀ q ∈ T.orientedCarrier, |q.1.2.2 - ζ| < δ → q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0) ∧
      ∀ q ∈ T.framing, |q.1.2.2 - ζ| < δ → q.2 = (0, -1, 0) := by
  obtain ⟨δ₁, h₁, H₁⟩ := hv.exists_forall_orientedCarrier
  obtain ⟨δ₂, h₂, H₂⟩ := hf
  have key : ∀ {δ ζ' z : ℝ}, |z - ζ'| < δ - |ζ' - ζ| → |z - ζ| < δ := fun {δ ζ' z} h => by
    linarith [abs_sub_le z ζ' ζ]
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun ζ' h => ⟨⟨_, sub_pos.2 (h.trans_le (min_le_left _ _)),
    fun j hj hz => H₁ j (T.jets_subset_orientedCarrier hj) (key hz)⟩,
    ⟨_, sub_pos.2 (h.trans_le (min_le_right _ _)), fun q hq hz => H₂ q hq (key hz)⟩⟩,
    fun q hq hz => H₁ q hq (hz.trans_le (min_le_left _ _)),
    fun q hq hz => H₂ q hq (hz.trans_le (min_le_right _ _))⟩

/-- Vertical strands have no closed components. -/
theorem eq_zero_of_forall_jets (hT : ∀ j ∈ T.jets, j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0) :
    c = 0 := by
  by_contra h
  let j : Fin c := ⟨0, Nat.pos_of_ne_zero h⟩
  have hd : Differentiable ℝ (T.circle j) := (T.circle_contDiff j).differentiable (by simp)
  have hd' : ∀ t, HasDerivAt (fun t => (T.circle j t).2.2) (deriv (T.circle j) t).2.2 t := fun t =>
    (hd t).hasDerivAt.snd.snd
  obtain ⟨t, -, ht⟩ := exists_deriv_eq_zero (f := fun t => (T.circle j t).2.2) one_pos
    (fun t _ => (hd' t).continuousAt.continuousWithinAt)
    (by simp only [show T.circle j 1 = T.circle j 0 by simpa using T.circle_periodic j 0])
  have h := hT (T.circle j t, deriv (T.circle j) t) (Or.inr ⟨j, t, rfl⟩)
  exact T.circle_deriv_ne_zero j t (Prod.ext h.2.1 (Prod.ext h.2.2 ((hd' t).deriv.symm.trans ht)))

/-- A property of framed tangles with disks is inductive if it holds for tangles without disks and
for rows of vertical strands with one flat disk, and passes to products. -/
structure IsInductive (Q : ∀ {a c : ℕ}, FramedTangleB a c → Set (Set (ℝ × ℝ × ℝ)) → Prop) :
    Prop where
  /-- Tangles without disks, in normal form near their ends. -/
  strands {a c : ℕ} {T : FramedTangleB a c} (hv : T.toTangleB.HasVerticalEnds)
    (hb : T.HasBlackboardEnds) : Q T ∅
  /-- Rows of vertical strands with one flat disk, the rim of which meets no strand. -/
  row {a : ℕ} {T : FramedTangleB a 0} (hT : ∀ j ∈ T.jets, j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0)
    (hb : T.IsBlackboard) {x r : ℝ} (hr : r ∈ Ioo 0 1) (hx : r < x ∧ x + r < T.width)
    (hTx : ∀ p ∈ T.carrier, |p.1 - x| ≠ r) :
    Q T {(fun u => discCoords (T.height / 2, u)) '' closedBall (x : ℂ) r}
  /-- Products. -/
  stack {a₁ c₁ a₂ c₂ a c : ℕ} {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
    {T : FramedTangleB a c} {𝒟₁ 𝒟₂ : Set (Set (ℝ × ℝ × ℝ))} (h₁ : Q T₁ 𝒟₁) (h₂ : Q T₂ 𝒟₂)
    (h : T₂.IsProduct T₁ T) : Q T (𝒟₁ ∪ ((· + (0, 0, T₁.height)) '' ·) '' 𝒟₂)

/-- **Tangles with flat disks in different levels have every inductive property**, if they are
vertical and flat near these levels and near their ends and meet no rim of a disk. -/
theorem IsInductive.of_levels
    {Q : ∀ {a c : ℕ}, FramedTangleB a c → Set (Set (ℝ × ℝ × ℝ)) → Prop} (hQ : IsInductive Q)
    {ι : Type*} {H x r : ι → ℝ} (s : Finset ι) :
    ∀ {a c : ℕ} {T : FramedTangleB a c}, T.toTangleB.HasVerticalEnds → T.IsFlatAt 0 →
      T.IsFlatAt T.height → InjOn H s →
      (∀ i ∈ s, H i ∈ Ioo 0 T.height ∧ T.toTangleB.IsVerticalAt (H i) ∧ T.IsFlatAt (H i) ∧
        r i ∈ Ioo 0 1 ∧ (r i < x i ∧ x i + r i < T.width) ∧
          ∀ p ∈ T.carrier, p.2.2 = H i → |p.1 - x i| ≠ r i) →
      Q T ((fun i => (fun u => discCoords (H i, u)) '' closedBall (x i : ℂ) (r i)) '' s) := by
  classical
  have hb : ∀ {a c : ℕ} {T : FramedTangleB a c}, T.IsFlatAt 0 → T.IsFlatAt T.height →
      T.HasBlackboardEnds := by
    rintro a c T ⟨δ₀, h₀, H₀⟩ ⟨δ₁, h₁, H₁⟩
    refine FramedTangleB.hasBlackboardEnds_of_forall_mem_framing (lt_min h₀ h₁) fun q hq hz => ?_
    obtain ⟨hz₀, hz₁⟩ := T.snd_snd_mem_Icc_of_mem_framing hq
    rcases hz with hz | hz
    · exact H₀ q hq (by rw [sub_zero, abs_of_nonneg hz₀]; exact hz.trans_le (min_le_left _ _))
    · refine H₁ q hq ?_
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hz₁)]
      linarith [min_le_right δ₀ δ₁]
  induction s using Finset.induction_on_max_value H with
  | empty =>
    intro a c T hv h0 h1 _ _
    rw [Finset.coe_empty, image_empty]
    exact hQ.strands hv (hb h0 h1)
  | insert i s hi hmax ih =>
    intro a c T hv h0 h1 hinj hs
    obtain ⟨hH, hvi, hfi, hr, hx, hrim⟩ := hs i (Finset.mem_insert_self i s)
    have hlt : ∀ k ∈ s, H k < H i := fun k hk => (hmax k hk).lt_of_ne fun e => hi
      (hinj (Finset.mem_insert_of_mem hk) (Finset.mem_insert_self i s) e ▸ hk)
    obtain ⟨δ, hδ, hδ₁, hδ₂, hδ₃⟩ := exists_forall_isVerticalAt hvi hfi
    -- a slab that meets no rim
    have hK : IsCompact (T.carrier ∩ {p | |p.1 - x i| = r i}) :=
      T.isCompact_carrier.inter_right (isClosed_eq (by fun_prop) continuous_const)
    obtain ⟨ρ, hρ, hρK⟩ := hK.exists_forall_le' (f := fun p => |p.2.2 - H i|) (a := 0)
      (by fun_prop) fun p hp => abs_pos.2 fun h => hrim p hp.1 (sub_eq_zero.1 h) hp.2
    have hsmall : ∀ {y : ℝ}, 0 < y → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < y := fun hy =>
      (eventually_lt_nhds hy).filter_mono nhdsWithin_le_nhds
    obtain ⟨ε, ⟨⟨⟨⟨⟨hεδ, hε₁⟩, hε₂⟩, hε₃⟩, hερ⟩, (hε : 0 < ε)⟩⟩ :=
      ((((((hsmall hδ).and (hsmall hH.1)).and (hsmall (sub_pos.2 hH.2))).and
        ((Filter.eventually_all_finset s).2 fun k hk => hsmall (sub_pos.2 (hlt k hk)))).and
          (hsmall hρ)).and self_mem_nhdsWithin).exists
    -- the parts of the tangle
    have hv₀ := hv.isVerticalAt (Or.inl rfl)
    have hv₁ := hv.isVerticalAt (Or.inr rfl)
    obtain ⟨hm, hm'⟩ := hδ₁ (H i - ε) (by simpa [abs_of_pos hε] using hεδ)
    obtain ⟨hp, hp'⟩ := hδ₁ (H i + ε) (by simpa [abs_of_pos hε] using hεδ)
    obtain ⟨a₁, c₁, X₁, hX₁⟩ := FramedTangleB.exists_isSlabOf le_rfl (by linarith : 0 < H i - ε)
      (by linarith) hv₀ hm h0 hm'
    obtain ⟨a₂, c₂, X₂, hX₂⟩ := FramedTangleB.exists_isSlabOf (by linarith)
      (by linarith : H i - ε < H i + ε) (by linarith) hm hp hm' hp'
    obtain ⟨a₃, c₃, X₃, hX₃⟩ := FramedTangleB.exists_isSlabOf (by linarith)
      (by linarith : H i + ε < T.height) le_rfl hp hv₁ hp' h1
    obtain ⟨a₄, c₄, X₄, hX₄⟩ := FramedTangleB.exists_isSlabOf le_rfl (by linarith : 0 < H i + ε)
      (by linarith) hv₀ hp h0 hp'
    have hV : ∀ {a' c' : ℕ} {X : FramedTangleB a' c'} {z₀ z₁ : ℝ}, X.IsSlabOf T z₀ z₁ → ∀ {ζ : ℝ},
        T.toTangleB.IsVerticalAt (ζ + z₀) → X.toTangleB.IsVerticalAt ζ := fun h =>
      isVerticalAt_of_forall_mem_orientedCarrier fun p v hq => ((h.2.2.1 p v).1 hq).1
    have hF : ∀ {a' c' : ℕ} {X : FramedTangleB a' c'} {z₀ z₁ : ℝ}, X.IsSlabOf T z₀ z₁ → ∀ {ζ : ℝ},
        T.IsFlatAt (ζ + z₀) → X.IsFlatAt ζ := fun h =>
      FramedTangleB.isFlatAt_of_forall_mem_framing fun p v hq => ((h.2.2.2 p v).1 hq).1
    have hC : ∀ {a' c' : ℕ} {X : FramedTangleB a' c'} {z₀ z₁ : ℝ}, X.IsSlabOf T z₀ z₁ →
        ∀ p ∈ X.carrier, p + (0, 0, z₀) ∈ T.carrier ∧ p.2.2 ∈ Icc 0 (z₁ - z₀) := by
      intro a' c' X z₀ z₁ h p hp
      rw [carrier_eq_image_jets] at hp
      obtain ⟨j, hj, rfl⟩ := hp
      obtain ⟨h₁, h₂⟩ := (h.2.2.1 j.1 j.2).1 (X.jets_subset_orientedCarrier hj)
      obtain ⟨v, hv, -⟩ := T.exists_mem_jets_of_mem_orientedCarrier h₁
      exact ⟨T.carrier_eq_image_jets ▸ ⟨_, hv, rfl⟩, h₂⟩
    have hv' : ∀ {a' c' : ℕ} {X : FramedTangleB a' c'} {z₀ z₁ : ℝ}, X.IsSlabOf T z₀ z₁ →
        T.toTangleB.IsVerticalAt z₀ → T.toTangleB.IsVerticalAt z₁ → X.toTangleB.HasVerticalEnds :=
      fun h h₀ h₁ => hasVerticalEnds_of_isVerticalAt (hV h (by rwa [zero_add]))
        (hV h (by rwa [h.2.1, sub_add_cancel]))
    -- the lower part
    have D₁ := ih (hv' hX₁ hv₀ hm) (hF hX₁ (by rwa [zero_add]))
      (hF hX₁ (by rwa [hX₁.2.1, sub_add_cancel]))
      (hinj.mono (Finset.coe_subset.2 (Finset.subset_insert i s))) fun k hk => by
        obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := hs k (Finset.mem_insert_of_mem hk)
        refine ⟨⟨k₁.1, ?_⟩, hV hX₁ (by rwa [add_zero]), hF hX₁ (by rwa [add_zero]), k₄,
          by rwa [hX₁.1], fun p hp hz => ?_⟩
        · rw [hX₁.2.1]
          linarith [hε₃ k hk]
        · have h := k₆ _ (hC hX₁ p hp).1
          simpa using h (by simpa using hz)
    -- the row
    have hε' : ∀ {z : ℝ}, z ∈ Icc (H i - ε) (H i + ε) → |z - H i| < δ := fun hz =>
      (abs_sub_le_iff.2 ⟨by linarith [hz.2], by linarith [hz.1]⟩).trans_lt hεδ
    have hrow : ∀ j ∈ X₂.jets, j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0 := fun j hj =>
      hX₂.forall_mem_orientedCarrier (fun q hq hz => hδ₂ q hq (hε' hz)) j
        (X₂.jets_subset_orientedCarrier hj)
    obtain rfl := eq_zero_of_forall_jets hrow
    have D₂ := hQ.row hrow (hX₂.isBlackboard fun q hq hz => hδ₃ q hq (hε' hz)) hr
      (x := x i) (by rwa [hX₂.1]) fun p hp h => by
        obtain ⟨h₁, h₂⟩ := hC hX₂ p hp
        have h₃ := hρK _ ⟨h₁, by simpa using h⟩
        have h₄ : |p.2.2 + (H i - ε) - H i| ≤ ε :=
          abs_sub_le_iff.2 ⟨by linarith [h₂.2], by linarith [h₂.1]⟩
        exact absurd (h₃.trans h₄) (not_le.2 hερ)
    -- the upper part
    have D₃ := hQ.strands (hv' hX₃ hp hv₁) (hb (hF hX₃ (by rwa [zero_add]))
      (hF hX₃ (by rwa [hX₃.2.1, sub_add_cancel])))
    have D₄ := hQ.stack (hQ.stack D₁ D₂ (hX₁.isProduct hX₂ hX₄ (by linarith) (by linarith))) D₃
      (hX₄.isProduct hX₃ T.isSlabOf_self (by linarith) (by linarith))
    convert D₄ using 1
    rw [image_empty, union_empty, image_singleton, Finset.coe_insert, image_insert_eq,
      union_singleton, image_image, hX₁.2.1, hX₂.2.1]
    congr 1
    refine image_congr fun u _ => ?_
    simp only [RibbonGraphB.discCoords_apply, Prod.mk_add_mk, add_zero, Prod.mk.injEq, true_and]
    ring

end Kirby

end
