/-
The value of an oriented link diagram that agrees with the target of a stacking.
-/
import Canon.Lemmas.LinkPoly.DescentInvariance
import Canon.Lemmas.LinkPoly.KauffmanLevels
import Canon.Lemmas.LinkPoly.KauffmanStacking

/-!
# The HOMFLY-PT value of a stacked diagram

An oriented planar diagram is descending when, along every component, the height of the passages
increases from the first passage to the last one and the smaller height is on top.  A stacking
(`LinkPoly.KauffmanDescent.IsStacking`) only asks for one local minimum of the height along every
component.  This file shows that a planar diagram in which the smaller height of a stacking is on
top still has the value `δ ^ (c - 1)` of a trivial link with `c` components, for every choice of
directions (`LinkPoly.Descent.homflyValue_of_isStacking`).

On a component on which the height is not monotone, the passage before the lowest one is moved
down by an exchange with the passage just below it, which keeps the stacking and lowers the sum
`LinkPoly.Descent.fallSum`.  An exchange only matters when the two passages meet at a crossing,
and then the two smoothings inherit the stacking and the skein relation gives the same value
again.

## Main statements

* `LinkPoly.Descent.exists_exchange_of_not_monotone`: the exchange.
* `LinkPoly.Descent.homflyValue_of_isStacking`: the value of a stacked diagram.
-/

namespace LinkPoly

namespace Descent

open Diagram
open KauffmanDescent (IsStacking IsAdjacent target exchange arrival)

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}

/-- In a diagram that agrees with the target of a stacking, an over passage is lower than the
under passage at the same crossing. -/
theorem height_over_lt_under {D : PD} {h : D.Dart → ℕ} (hh : IsStacking D h)
    (hstd : ∀ c, D.oddOver c = target D h c) {c : D.Crossing} {i j : ZMod 4}
    (hi : D.isOver (c, i) = true) (hj : D.isOver (c, j) = false) : h (c, i) < h (c, j) := by
  have hlt := hh.over_lt_under hstd c
  have h2 : h (c, 2) = h (c, 0) := hh.opp (c, 0)
  have h3 : h (c, 3) = h (c, 1) := hh.opp (c, 1)
  rw [D.isOver_eq] at hi hj
  have hk : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases hk i with rfl | rfl | rfl | rfl <;> rcases hk j with rfl | rfl | rfl | rfl <;>
    cases ho : D.oddOver c <;> rw [ho] at hi hj hlt <;>
    simp_all +decide

/-- Two arriving darts with the same height are equal. -/
theorem eq_of_height_eq {X : Σ D : PD, D.Orientation} {h : X.1.Dart → ℕ}
    (hh : IsStacking X.1 h) {i j : X.1.Dart} (hi : X.2.out i = false) (hj : X.2.out j = false)
    (he : h i = h j) : i = j := by
  rcases hh.injective i j he with h' | h'
  · exact h'.symm
  · rw [h', X.2.out_opp, hi] at hj
    exact absurd hj (by simp)

/-- A strand stays on its component from one passage to the next. -/
theorem componentOf_nextPass (D : PD) (i : D.Dart) :
    D.componentOf (nextPass D i) = D.componentOf i := by
  rw [nextPass_apply, D.componentOf_edge, D.componentOf_opp]

/-- The arriving darts of one component lie on one cycle of passages. -/
theorem sameCycle_of_componentOf_eq {X : Σ D : PD, D.Orientation} {i j : X.1.Dart}
    (hi : X.2.out i = false) (hj : X.2.out j = false)
    (h : X.1.componentOf i = X.1.componentOf j) : (nextPass X.1).SameCycle i j := by
  have := (KauffmanDescent.componentOf_eq_iff_sameCycle_arrival X.2 i j).1 h
  rwa [KauffmanDescent.arrival_of_out_eq_false _ hi,
    KauffmanDescent.arrival_of_out_eq_false _ hj] at this

/-- The target changes under the exchange of two passages that are neighbours in height only at
a crossing at which these two passages meet. -/
theorem target_exchange {D : PD} {h : D.Dart → ℕ} (hh : IsStacking D h) {u p : D.Dart}
    (hup : h u < h p) (hadj : ∀ d, ¬ (h u < h d ∧ h d < h p)) (c : D.Crossing) :
    target D (exchange h (h u) (h p)) c =
      if c = u.1 ∧ c = p.1 then !target D h c else target D h c := by
  have hne := hh.ne_of_crossing c
  have hval : ∀ d : D.Dart, d.1 = c → h d = h (c, 0) ∨ h d = h (c, 1) := by
    rintro ⟨c', i⟩ rfl
    have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 0 + 2 ∨ i = 1 + 2 := by decide
    rcases hi i with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl (hh.opp (c', 0))
    · exact Or.inr (hh.opp (c', 1))
  have hwhere : ∀ (d : D.Dart) (k : ZMod 4), h (c, k) = h d → c = d.1 := fun d k e => by
    rcases hh.injective _ _ e with h' | h' <;> rw [h']
    rfl
  have h0u := hadj (c, 0)
  have h1u := hadj (c, 1)
  unfold target
  by_cases hc : c = u.1 ∧ c = p.1
  · rw [if_pos hc, ← decide_not, decide_eq_decide]
    simp only [exchange]
    rcases hval u hc.1.symm with e | e <;> rcases hval p hc.2.symm with e' | e'
    · omega
    · rw [← e, ← e', Equiv.swap_apply_left, Equiv.swap_apply_right]
      omega
    · rw [← e, ← e', Equiv.swap_apply_left, Equiv.swap_apply_right]
      omega
    · omega
  · rw [if_neg hc, decide_eq_decide]
    simp only [exchange]
    have hnot : ¬ (h (c, 0) = h u ∧ h (c, 1) = h p) ∧ ¬ (h (c, 1) = h u ∧ h (c, 0) = h p) :=
      ⟨fun e => hc ⟨hwhere u 0 e.1, hwhere p 1 e.2⟩, fun e => hc ⟨hwhere u 1 e.1, hwhere p 0 e.2⟩⟩
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega

/-- A stacking whose height rises along every component, in the given directions, from the lowest
passage to the highest one is a marking without bad crossings. -/
theorem homflyValue_of_monotone (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    {X : Σ D : PD, D.Orientation} (hX : X.1.IsPlanar) {h : X.1.Dart → ℕ} (hh : IsStacking X.1 h)
    (hstd : ∀ c, X.1.oddOver c = target X.1 h c)
    (hmono : ∀ i, X.2.out i = false → h i < h (nextPass X.1 i) ∨
      ∀ j, X.1.componentOf j = X.1.componentOf i → h (nextPass X.1 i) ≤ h j) :
    homflyValue a z δ X = δ ^ (X.1.numComponentsB - 1) := by
  classical
  have hcomp : ∀ {i j : X.1.Dart}, (nextPass X.1).SameCycle i j →
      X.1.componentOf j = X.1.componentOf i := by
    rintro i j ⟨k, rfl⟩
    exact KauffmanDescent.componentOf_zpow_nextPass _ k i
  have hmark : IsMarking X h := by
    refine ⟨fun i j hi hj => eq_of_height_eq hh hi hj, fun i hi => ?_, ?_⟩
    · rcases hmono i hi with h1 | h1
      · exact Or.inl h1
      · refine Or.inr fun j hj => ⟨h1 j (hcomp hj), ?_⟩
        obtain ⟨M, hM, hmax⟩ := (Finset.univ.filter fun x => X.2.out x = false ∧
          X.1.componentOf x = X.1.componentOf i).exists_max_image h ⟨i, by simp [hi]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM hmax
        have hMn : X.2.out (nextPass X.1 M) = false := (out_nextPass X.2 M).trans hM.1
        have hcn : X.1.componentOf (nextPass X.1 M) = X.1.componentOf i :=
          (componentOf_nextPass _ M).trans hM.2
        have h2 : ∀ j, X.1.componentOf j = X.1.componentOf M → h (nextPass X.1 M) ≤ h j := by
          rcases hmono M hM.1 with h2 | h2
          · exact absurd h2 (not_lt.2 (hmax _ ⟨hMn, hcn⟩))
          · exact h2
        have e : nextPass X.1 i = nextPass X.1 M :=
          eq_of_height_eq hh ((out_nextPass X.2 i).trans hi) hMn <| le_antisymm (h1 _ hcn)
            (h2 _ ((componentOf_nextPass _ i).trans hM.2.symm))
        rw [(nextPass X.1).injective e]
        exact hmax j ⟨(out_of_sameCycle X.2 hj).trans hi, hcomp hj⟩
    · intro i j hi hj hij hlt i' j' hi' hj'
      have hne : X.1.componentOf j ≠ X.1.componentOf i := fun e =>
        hij (sameCycle_of_componentOf_eq hi hj e.symm)
      have h1 := hh.separated i i' j (hcomp hi') hne hlt
      rcases lt_trichotomy (h i') (h j') with h2 | h2 | h2
      · exact h2
      · rcases hh.injective _ _ h2 with e | e
        · exact absurd ((hcomp hj').symm.trans ((congrArg _ e).trans (hcomp hi'))) hne
        · exact absurd ((hcomp hj').symm.trans
            ((congrArg _ e).trans ((X.1.componentOf_opp _).trans (hcomp hi')))) hne
      · have := hh.separated j' j i' (hcomp hj').symm
          (by rw [hcomp hi', hcomp hj']; exact hne.symm) h2
        omega
  rw [← (invariantUpTo hδ _).marking X hX le_rfl h hmark]
  refine descentValue_of_forall_not_isBad a z δ _ X h fun c hc => ?_
  obtain ⟨i, j, -, -, hio, hju, hlt⟩ := hc
  exact absurd hlt (not_lt.2 (height_over_lt_under hh hstd hio hju).le)

/-- The sum, over the passages from which the height falls, of the number of darts of smaller
height. -/
def fallSum (X : Σ D : PD, D.Orientation) (h : X.1.Dart → ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => X.2.out i = false ∧ h (nextPass X.1 i) < h i),
    (Finset.univ.filter fun d => h d < h i).card

/-- The exchange of the lowest passage of a component with the passage just above it, from which
the strand arrives, keeps the stacking. -/
theorem isStacking_exchange_lowest {D : PD} {g : D.Dart → ℕ} (hg : IsStacking D g)
    {m p : D.Dart} (hem : D.edge m = D.opp p) (hmp : g m < g p)
    (hadj : ∀ d, ¬ (g m < g d ∧ g d < g p))
    (hmin : ∀ j, D.componentOf j = D.componentOf m → g m ≤ g j) :
    IsStacking D (exchange g (g m) (g p)) := by
  have hpc : D.componentOf p = D.componentOf m := by
    rw [← D.componentOf_opp p, ← hem, D.componentOf_edge]
  have hother : ∀ d, D.componentOf d ≠ D.componentOf m → g d ≠ g m ∧ g d ≠ g p := by
    intro d hd
    constructor <;> intro e <;> rcases hg.injective _ _ e with e' | e' <;> apply hd
    · rw [← e']
    · rw [← D.componentOf_opp d, ← e']
    · rw [← e', hpc]
    · rw [← D.componentOf_opp d, ← e', hpc]
  refine ⟨fun d => by simp only [exchange, hg.opp],
    fun d d' e => hg.injective d d' ((Equiv.swap _ _).injective e), fun d => ?_,
    fun d₁ d₂ d' h2 h' hlt => ?_⟩
  · have h01 := hadj (D.edge d)
    have h02 := hadj (D.edge (D.opp d))
    have h03 := hadj d
    rcases eq_or_ne (g d) (g p) with e | e
    · refine Or.inr (Or.inr fun d' hd' => ?_)
      have hdc : D.componentOf d = D.componentOf m := by
        by_contra hc
        exact (hother d hc).2 e
      have := hmin d' (hd'.trans hdc)
      simp only [exchange, Equiv.swap_apply_def]
      split_ifs <;> omega
    rcases eq_or_ne (g d) (g m) with e' | e'
    · have key : g (D.edge d) = g p ∨ g (D.edge (D.opp d)) = g p := by
        rcases hg.injective d m e' with e'' | e''
        · left
          rw [← e'', hem, hg.opp]
        · right
          rw [← e'', hem, hg.opp]
      simp only [exchange, Equiv.swap_apply_def]
      rcases key with k | k
      · left; split_ifs <;> omega
      · right; left; split_ifs <;> omega
    · rcases hg.unimodal d with h1 | h1 | h1
      · left
        simp only [exchange, Equiv.swap_apply_def]
        split_ifs <;> omega
      · right; left
        simp only [exchange, Equiv.swap_apply_def]
        split_ifs <;> omega
      · refine Or.inr (Or.inr fun d' hd' => ?_)
        have := h1 d' hd'
        have := hadj d'
        simp only [exchange, Equiv.swap_apply_def]
        split_ifs <;> omega
  · have h6 : g d₁ < g d' := by
      have ha := hadj d₁
      have hb := hadj d'
      simp only [exchange, Equiv.swap_apply_def] at hlt
      by_cases hc : D.componentOf d₁ = D.componentOf m
      · have := hother d' (fun e => h' (e.trans hc.symm))
        split_ifs at hlt <;> omega
      · have := hother d₁ hc
        split_ifs at hlt <;> omega
    have h7 := hg.separated d₁ d₂ d' h2 h' h6
    have ha := hadj d₂
    have hb := hadj d'
    simp only [exchange, Equiv.swap_apply_def]
    by_cases hc : D.componentOf d₁ = D.componentOf m
    · have := hother d' (fun e => h' (e.trans hc.symm))
      split_ifs <;> omega
    · have := hother d₂ (fun e => hc (h2.symm.trans e))
      split_ifs <;> omega

/-- When the height falls from a passage that is not the last one before the lowest passage of its
component, two passages of this component that are neighbours in height can be exchanged, keeping
the stacking and lowering `fallSum`. -/
theorem exists_exchange_of_not_monotone {X : Σ D : PD, D.Orientation} (hX : X.1.IsPlanar)
    {h : X.1.Dart → ℕ} (hh : IsStacking X.1 h) {i₀ j₀ : X.1.Dart} (hi₀ : X.2.out i₀ = false)
    (hfall : h (nextPass X.1 i₀) ≤ h i₀) (hj₀ : X.1.componentOf j₀ = X.1.componentOf i₀)
    (hlow : h j₀ < h (nextPass X.1 i₀)) :
    ∃ u p, X.2.out u = false ∧ X.2.out p = false ∧ X.1.componentOf u = X.1.componentOf p ∧
      h u < h p ∧ (∀ d, ¬ (h u < h d ∧ h d < h p)) ∧
      IsStacking X.1 (exchange h (h u) (h p)) ∧
      fallSum X (exchange h (h u) (h p)) < fallSum X h := by
  classical
  -- the lowest passage `m` of the component and the passage `p` before it
  obtain ⟨m, hm, hmin⟩ := (Finset.univ.filter fun x => X.2.out x = false ∧
    X.1.componentOf x = X.1.componentOf i₀).exists_min_image h ⟨i₀, by simp [hi₀]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm hmin
  have hmin' : ∀ j, X.1.componentOf j = X.1.componentOf m → h m ≤ h j := by
    intro j hj
    rcases KauffmanDescent.arrival_eq_or X.2 j with e | e
    · exact hmin j ⟨e ▸ KauffmanDescent.out_arrival X.2 j, hj.trans hm.2⟩
    · have := hmin (X.1.opp j)
        ⟨e ▸ KauffmanDescent.out_arrival X.2 j, (X.1.componentOf_opp j).trans (hj.trans hm.2)⟩
      rwa [hh.opp] at this
  have hlow' : h m < h (nextPass X.1 i₀) :=
    (hmin' j₀ (hj₀.trans hm.2.symm)).trans_lt hlow
  set p := (nextPass X.1).symm m with hp_def
  have hpm : nextPass X.1 p = m := (nextPass X.1).apply_symm_apply m
  have hp : X.2.out p = false := by rw [← out_nextPass X.2 p, hpm]; exact hm.1
  have hpc : X.1.componentOf p = X.1.componentOf m := by
    rw [← componentOf_nextPass, hpm]
  set y := (nextPass X.1).symm p with hy_def
  have hyp : nextPass X.1 y = p := (nextPass X.1).apply_symm_apply p
  have hfix : ∀ x, X.2.out x = false → X.1.componentOf x = X.1.componentOf m →
      nextPass X.1 x ≠ x := by
    intro x hx hxc e
    have hc : (nextPass X.1).SameCycle x i₀ := sameCycle_of_componentOf_eq hx hi₀ (hxc.trans hm.2)
    have hc' : (nextPass X.1).SameCycle x m := sameCycle_of_componentOf_eq hx hm.1 hxc
    rw [← hc.eq_of_left e, e, hc'.eq_of_left e] at hlow'
    omega
  have hmp : h m < h p := lt_of_le_of_ne (hmin' p hpc) fun e =>
    hfix p hp hpc (hpm.trans (eq_of_height_eq hh hm.1 hp e))
  -- the height falls without a break from a passage from which it falls down to `m`
  have hchain : ∀ x, X.2.out x = false → X.1.componentOf x = X.1.componentOf m →
      h (nextPass X.1 x) < h x → nextPass X.1 x ≠ m → h p < h y ∧ h p < h x := by
    intro x₀ hx₀ hx₀c hx₀f hx₀m
    obtain ⟨x, hx, hxmin⟩ := (Finset.univ.filter fun x => X.2.out x = false ∧
      X.1.componentOf x = X.1.componentOf m ∧ h (nextPass X.1 x) < h x ∧
        nextPass X.1 x ≠ m).exists_min_image h ⟨x₀, by simp [hx₀, hx₀c, hx₀f, hx₀m]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hxmin
    obtain ⟨hxo, hxc, hxlt, hxm⟩ := hx
    have hnc : X.1.componentOf (nextPass X.1 x) = X.1.componentOf m :=
      (componentOf_nextPass _ x).trans hxc
    have hno : X.2.out (nextPass X.1 x) = false := (out_nextPass X.2 x).trans hxo
    have hnf : h (nextPass X.1 (nextPass X.1 x)) < h (nextPass X.1 x) := by
      rcases hh.unimodal (nextPass X.1 x) with h1 | h1 | h1
      · exfalso
        have e : X.1.edge (nextPass X.1 x) = X.1.opp x := by
          rw [nextPass_apply, X.1.edge_edge]
        rw [e, hh.opp] at h1
        omega
      · exact h1
      · exact absurd (eq_of_height_eq hh hno hm.1
          (le_antisymm (h1 m hnc.symm) (hmin' _ hnc))) hxm
    by_cases he : nextPass X.1 (nextPass X.1 x) = m
    · have e1 : nextPass X.1 x = p := by
        rw [hp_def, ← he, Equiv.symm_apply_apply]
      have e2 : x = y := by rw [hy_def, ← e1, Equiv.symm_apply_apply]
      have := hxmin x₀ ⟨hx₀, hx₀c, hx₀f, hx₀m⟩
      rw [e1] at hxlt
      exact ⟨e2 ▸ hxlt, by omega⟩
    · have := hxmin _ ⟨hno, hnc, hnf, he⟩
      omega
  have hfall' : h (nextPass X.1 i₀) < h i₀ := lt_of_le_of_ne hfall fun e =>
    hfix i₀ hi₀ hm.2.symm (eq_of_height_eq hh ((out_nextPass X.2 i₀).trans hi₀) hi₀ e)
  have hy_gt : h p < h y :=
    (hchain i₀ hi₀ hm.2.symm hfall' fun e => by rw [e] at hlow'; omega).1
  -- the passage `u` just below `p`
  obtain ⟨u', hu', hmax⟩ := (Finset.univ.filter fun d =>
    h d < h p ∧ h m ≤ h d).exists_max_image h ⟨m, by simp [hmp]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu' hmax
  set u := arrival X.2 u' with hu_def
  have hu : X.2.out u = false := KauffmanDescent.out_arrival X.2 u'
  have hue : h u = h u' := by
    rcases KauffmanDescent.arrival_eq_or X.2 u' with e | e <;> rw [hu_def, e]
    exact hh.opp u'
  rw [← hue] at hu' hmax
  have hadj : ∀ d, ¬ (h u < h d ∧ h d < h p) := fun d hd => by
    have := hmax d ⟨hd.2, by omega⟩
    omega
  have huc : X.1.componentOf u = X.1.componentOf m := by
    by_contra hne
    have hlt : h m < h u := lt_of_le_of_ne hu'.2 fun e =>
      hne (by rw [eq_of_height_eq hh hm.1 hu e])
    have := hh.separated m p u hpc hne hlt
    omega
  have hstack : IsStacking X.1 (exchange h (h u) (h p)) := by
    rcases hu'.2.eq_or_lt with e | hlt
    · rw [← e] at hadj ⊢
      exact isStacking_exchange_lowest hh (by rw [← hpm, nextPass_apply, X.1.edge_edge]) hmp hadj
        hmin'
    · have := KauffmanDescent.isStacking_exchange hX hh (b := X.1.opp p) (m := u)
        (fun d => by
          rw [hh.opp]
          have := hadj d
          omega)
        (Or.inr ⟨by rw [← nextPass_apply, hpm]; exact hlt, by rw [hh.opp]; exact hu'.1⟩)
      rw [hh.opp] at this
      unfold exchange at this ⊢
      rwa [Equiv.swap_comm] at this
  have hunot : ¬ h (nextPass X.1 u) < h u := by
    intro hf
    by_cases he : nextPass X.1 u = m
    · have : u = p := by rw [hp_def, ← he, Equiv.symm_apply_apply]
      rw [this] at hu'
      omega
    · have := (hchain u hu huc hf he).2
      omega
  refine ⟨u, p, hu, hp, huc.trans hpc.symm, hu'.1, hadj, hstack, ?_⟩
  -- the passages from which the height falls, and the darts below them
  set g := exchange h (h u) (h p) with hg_def
  have hgu : g u = h p := Equiv.swap_apply_left _ _
  have hgp : g p = h u := Equiv.swap_apply_right _ _
  have hsub : ∀ i, X.2.out i = false → g (nextPass X.1 i) < g i →
      h (nextPass X.1 i) < h i ∧ i ≠ u := by
    intro i hi hlt
    have hni : X.2.out (nextPass X.1 i) = false := (out_nextPass X.2 i).trans hi
    have h1 : ¬ (h (nextPass X.1 i) = h p ∧ h i = h u) := by
      rintro ⟨e, e'⟩
      have e1 := eq_of_height_eq hh hni hp e
      have e2 : i = y := by rw [hy_def, ← e1, Equiv.symm_apply_apply]
      rw [e2] at e'
      omega
    have h3 := hadj i
    have h4 := hadj (nextPass X.1 i)
    simp only [hg_def, exchange, Equiv.swap_apply_def] at hlt
    have h5 : h (nextPass X.1 i) < h i := by split_ifs at hlt <;> omega
    exact ⟨h5, fun e => hunot (e ▸ h5)⟩
  have hrank : ∀ i, X.2.out i = false → i ≠ u → i ≠ p →
      (Finset.univ.filter fun d => g d < g i).card = (Finset.univ.filter fun d => h d < h i).card := by
    intro i hi hiu hip
    congr 1
    ext d
    have h1 : h i ≠ h u := fun e => hiu (eq_of_height_eq hh hi hu e)
    have h2 : h i ≠ h p := fun e => hip (eq_of_height_eq hh hi hp e)
    have h3 := hadj i
    have h4 := hadj d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hg_def, exchange, Equiv.swap_apply_def]
    split_ifs <;> omega
  have hrankp : (Finset.univ.filter fun d => g d < g p).card <
      (Finset.univ.filter fun d => h d < h p).card := by
    refine Finset.card_lt_card ⟨fun d hd => ?_, fun hs => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hgp] at hd ⊢
      simp only [hg_def, exchange, Equiv.swap_apply_def] at hd
      split_ifs at hd <;> omega
    · have hmem : u ∈ Finset.univ.filter fun d => h d < h p := by simp [hu'.1]
      have := hs hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hgp, hgu] at this
      omega
  unfold fallSum
  have hpF : p ∈ Finset.univ.filter fun i => X.2.out i = false ∧ h (nextPass X.1 i) < h i := by
    simp [hp, hpm, hmp]
  rw [← Finset.sum_erase_add _ _ hpF]
  by_cases hpG : g (nextPass X.1 p) < g p
  · have hpG' : p ∈ Finset.univ.filter fun i => X.2.out i = false ∧ g (nextPass X.1 i) < g i := by
      simp [hp, hpG]
    rw [← Finset.sum_erase_add _ _ hpG']
    refine Nat.add_lt_add_of_le_of_lt ?_ hrankp
    refine le_of_eq_of_le (Finset.sum_congr rfl fun i hi => ?_)
      (Finset.sum_le_sum_of_subset fun i hi => ?_)
    · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hrank i hi.2.1 (hsub i hi.2.1 hi.2.2).2 hi.1
    · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨hi.1, hi.2.1, (hsub i hi.2.1 hi.2.2).1⟩
  · refine lt_of_le_of_lt (le_of_eq_of_le (Finset.sum_congr rfl fun i hi => ?_)
      (Finset.sum_le_sum_of_subset fun i hi => ?_)) (lt_add_of_pos_right _ (by omega))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact hrank i hi.1 (hsub i hi.1 hi.2).2 fun e => hpG (e ▸ hi.2)
    · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨fun e => hpG (e ▸ hi.2), hi.1, (hsub i hi.1 hi.2).1⟩

/-- **The value of a stacked diagram.**  A planar diagram in which, at every crossing, the
passage of smaller height of a stacking is on top has the value `δ ^ (c - 1)` of a trivial link
with as many components, whatever the directions of its components. -/
theorem homflyValue_of_isStacking (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    (X : Σ D : PD, D.Orientation) (hX : X.1.IsPlanar) {h : X.1.Dart → ℕ}
    (hh : IsStacking X.1 h) (hstd : ∀ c, X.1.oddOver c = target X.1 h c) :
    homflyValue a z δ X = δ ^ (X.1.numComponentsB - 1) := by
  classical
  induction hN : X.1.numCrossings using Nat.strong_induction_on generalizing X with
  | _ N ihN =>
  subst hN
  induction hK : fallSum X h using Nat.strong_induction_on generalizing X h with
  | _ K ihK =>
  subst hK
  by_cases hmono : ∀ i, X.2.out i = false → h i < h (nextPass X.1 i) ∨
      ∀ j, X.1.componentOf j = X.1.componentOf i → h (nextPass X.1 i) ≤ h j
  · exact homflyValue_of_monotone hδ hX hh hstd hmono
  push Not at hmono
  obtain ⟨i₀, hi₀, hfall, j₀, hj₀, hlow⟩ := hmono
  obtain ⟨u, p, hu, hp, huc, hlt, hadj, hh', hsum⟩ :=
    exists_exchange_of_not_monotone hX hh hi₀ hfall hj₀ hlow
  by_cases hup : u.1 = p.1
  · -- the two passages meet at a crossing
    have hne : p ≠ u := fun e => by rw [e] at hlt; omega
    have hsw := ihK _ hsum (switched X p.1) (isPlanar_switched hX p.1)
      ⟨hh'.opp, hh'.injective, hh'.unimodal, hh'.separated⟩
      (fun c => by
        change (switched X p.1).1.oddOver c = target X.1 (exchange h (h u) (h p)) c
        rw [target_exchange hh hlt hadj c, ← hstd c, hup]
        simp only [and_self]
        rfl)
      (fun n hn => ihN n hn) rfl
    have hadj' : IsAdjacent X.1 h p.1 := by
      have hval : ∀ d : X.1.Dart, d.1 = p.1 → h d = h u ∨ h d = h p := by
        intro d hd
        rcases Descent.eq_or_eq_or_eq_opp_or_eq_opp X.2 (z := u) (z' := p) hup.symm
          (hd.trans hup.symm) hne.symm (hp.trans hu.symm) with e | e | e | e <;> rw [e]
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl (hh.opp u)
        · exact Or.inr (hh.opp p)
      intro d
      have h0 := hval (p.1, 0) rfl
      have h1 := hval (p.1, 1) rfl
      have hd := hadj d
      omega
    have hs := hh.resolve hX hadj' (X.1.orientedState X.2 p.1)
    have hn : (smoothed X p.1).1.numCrossings < X.1.numCrossings := by
      have := numCrossings_smoothed_add_one X p.1
      omega
    have h0 := ihN _ hn (smoothed X p.1) (IsPlanar.smoothed hX p.1) hs
      (fun x => hstd (PD.skip p.1 x)) rfl
    rw [numComponents_smoothed_of_sameCycle hne hup hp hu
      (sameCycle_of_componentOf_eq hp hu huc.symm), Nat.add_sub_cancel] at h0
    rw [(invariantUpTo hδ _).skein X hX le_rfl p.1, h0,
      show homflyValue a z δ (switched X p.1) = δ ^ (X.1.numComponentsB - 1) from hsw,
      coeff_identity hδ]
  · exact ihK _ hsum X hX hh'
      (fun c => by
        rw [target_exchange hh hlt hadj c, if_neg fun hc => hup (hc.1.symm.trans hc.2)]
        exact hstd c)
      ihN rfl

end Descent

end LinkPoly
