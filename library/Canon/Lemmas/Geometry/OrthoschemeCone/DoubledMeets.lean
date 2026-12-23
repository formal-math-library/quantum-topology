/-
Doubled intervals cut out by the ranks of two meets.
-/
import Canon.Lemmas.Geometry.OrthoschemeCone.DoubledLoops

/-!
# Doubled intervals from meets

Let `v` of rank one and `w` have meets `m` whose ranks add up to at most the rank, with equality
on a set `S` ordered by the two meets, in which every pair of `v` and an element below `w` occurs.
Then `S` lies in a doubled interval over `w`. When every chain lies with `v`, and with `w`, in
apartments, the sum of the two ranks is concave along local geodesics.

## Main results

* `Geometry.OrthoschemeCone.exists_isDoubling_of_meets`: the doubled interval.
* `Geometry.OrthoschemeCone.not_forall_mem_and_add_of_meets`: a short loop has no two points
  half a period apart in `S`.
-/

open Set Function

namespace Geometry.OrthoschemeCone

variable {P : Type*} [PartialOrder P] {N : ℕ} {r : P → ℕ} {a b v w : P} {m : P → P → P} {S : Set P}

/-- Every chain lies with `u` in an apartment in which the rank of the meet with `u` counts
places. -/
def HasMeetApartments (N : ℕ) (r : P → ℕ) (a b : P) (m : P → P → P) (u : P) : Prop :=
  ∃ join : P → P → P, ∀ C : Set P, IsChain (· ≤ ·) C → (∀ z ∈ C, a < z ∧ z ≤ b) →
    ∃ (β : Finset (Fin N) → P) (A : Finset (Fin N)), IsApartment r a b β ∧ C ⊆ range β ∧
      (∀ B, ((r (m u (β B)) : ℕ) : ℝ) = (A ∩ B).card) ∧
      ∀ B₁ B₂, B₁ ⊆ B₂ → β (B₁ ∪ (A ∩ B₂)) = join (β B₁) (β B₂)

/-- The two meets cut out the product set `S`. -/
structure IsMeetProduct (r : P → ℕ) (a b : P) (m : P → P → P) (v w : P) (S : Set P) : Prop where
  rank_v : r v = 1
  add_le : ∀ z, r (m v z) + r (m w z) ≤ r z
  eq_iff : ∀ z, r (m v z) + r (m w z) = r z ↔ z ∈ S
  le_of_le : ∀ z ∈ S, ∀ z' ∈ S, m v z ≤ m v z' → m w z ≤ m w z' → z ≤ z'
  exists_mem : ∀ y ≤ w, ∃ z ∈ S, m v z = v ∧ m w z = y
  top_mem : b ∈ S

/-- **The doubled interval of two meets.** -/
theorem exists_isDoubling_of_meets (hr : StrictMono r) (ha : ∀ z, a ≤ z) (htop : ∀ z, z ≤ b)
    (hm : ∀ {x y z}, x ≤ m y z ↔ x ≤ y ∧ x ≤ z) (h : IsMeetProduct r a b m v w S) :
    ∃ j, IsDoubling r a w b j ∧ S ⊆ Icc a w ∪ j '' Icc a w := by
  classical
  have hl : ∀ y z, m y z ≤ y := fun y z => (hm.1 le_rfl).1
  have hright : ∀ y z, m y z ≤ z := fun y z => (hm.1 le_rfl).2
  have hmeet : ∀ {y z}, y ≤ z → m y z = y := fun {y z} hyz =>
    le_antisymm (hl y z) (hm.2 ⟨le_rfl, hyz⟩)
  let j : P → P := fun y => if h' : ∃ z ∈ S, m v z = v ∧ m w z = y then h'.choose else b
  have hj : ∀ x ∈ Icc a w, j x ∈ S ∧ m v (j x) = v ∧ m w (j x) = x := fun x hx => by
    have h' := h.exists_mem x hx.2
    simp only [j, dif_pos h']
    exact h'.choose_spec
  have heq : ∀ z ∈ S, ∀ z' ∈ S, m v z = m v z' → m w z = m w z' → z = z' :=
    fun z hz z' hz' e e' => le_antisymm (h.le_of_le z hz z' hz' e.le e'.le)
      (h.le_of_le z' hz' z hz e.ge e'.ge)
  have hw : a ≤ w := ha w
  refine ⟨j, ⟨hw, ?_, fun x hx => ?_, fun x hx y hy => ?_, fun x hx y hy => ?_,
    fun x hx y hy hxy => ?_⟩, fun z hz => ?_⟩
  · obtain ⟨hS, hv, hw'⟩ := hj w ⟨hw, le_rfl⟩
    exact heq _ hS _ h.top_mem (hv.trans (hmeet (htop v)).symm) (hw'.trans (hmeet (htop w)).symm)
  · obtain ⟨hS, hv, hw'⟩ := hj x hx
    have := (h.eq_iff (j x)).2 hS
    rw [hv, hw', h.rank_v] at this
    omega
  · obtain ⟨hS, hv, hw'⟩ := hj x hx
    obtain ⟨hS', hv', hw''⟩ := hj y hy
    refine ⟨fun hxy => ?_, fun hxy => h.le_of_le _ hS _ hS' (hv.trans hv'.symm).le
      (by rwa [hw', hw''])⟩
    rw [← hw', ← hw'']
    exact hm.2 ⟨hl _ _, (hright _ _).trans hxy⟩
  · obtain ⟨-, -, hw'⟩ := hj y hy
    refine ⟨fun hxy => hw' ▸ hm.2 ⟨hx.2, hxy⟩, fun hxy => hxy.trans ?_⟩
    exact (congrArg (· ≤ j y) hw').mp (hright w (j y))
  · obtain ⟨-, hv, -⟩ := hj x hx
    have hvw : v ≤ w := (hv.ge.trans (hright _ _)).trans (hxy.trans hy.2)
    have := h.add_le w
    rw [hmeet hvw, hmeet le_rfl, h.rank_v] at this
    omega
  · have hq : m w z ∈ Icc a w := ⟨ha _, hl w z⟩
    rcases eq_or_ne (m v z) v with e | e
    · obtain ⟨hS, hv, hw'⟩ := hj _ hq
      exact .inr ⟨_, hq, heq _ hS _ hz (hv.trans e.symm) hw'⟩
    · refine .inl ?_
      have h₀ := hr (lt_of_le_of_ne (hl v z) e)
      have e' := (h.eq_iff z).2 hz
      rw [h.rank_v] at h₀
      have hwz : m w z = z := by_contra fun hne => by
        have := hr (lt_of_le_of_ne (hright w z) hne)
        omega
      rwa [hwz] at hq

variable [Fintype P]

/-- The sum of the ranks of two meets is concave along local geodesics. -/
theorem concaveOn_height_add_of_meets (hr : StrictMono r) (hN : ∀ z, r z ≤ N)
    (hv : HasMeetApartments N r a b m v) (hw : HasMeetApartments N r a b m w)
    (γ : ℝ → OrthoschemeCone N r a b) (s : ℝ) (hγ : Metric.IsLocalGeodesicOn γ s univ) :
    ConcaveOn ℝ univ fun t => height (fun z => (r (m v z) : ℝ) + r (m w z)) (γ t) := by
  obtain ⟨j₁, hj₁⟩ := hv
  obtain ⟨j₂, hj₂⟩ := hw
  have e : (fun t => height (fun z => (r (m v z) : ℝ) + r (m w z)) (γ t)) =
      (fun t => height (fun z => (r (m v z) : ℝ)) (γ t)) +
        fun t => height (fun z => (r (m w z) : ℝ)) (γ t) := by
    funext t
    simp only [height, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [e]
  exact (concaveOn_height hr hN hj₁ convex_univ hγ).add
    (concaveOn_height hr hN hj₂ convex_univ hγ)

/-- **No two points half a period apart in one product set.** -/
theorem not_forall_mem_and_add_of_meets {hr : StrictMono r} {hN : ∀ z, r z ≤ N} (hra : r a = 0)
    (ha : ∀ z, a ≤ z) (htop : ∀ z, z ≤ b) (hm : ∀ {x y z}, x ≤ m y z ↔ x ≤ y ∧ x ≤ z)
    (h : IsMeetProduct r a b m v w S)
    (hv : HasMeetApartments N r a b m v) (hw : HasMeetApartments N r a b m w) {θ : ℝ}
    {ζ : ℝ → Slice N r a b} (hζ : (sliceRadial hr hN).IsShortLoop θ ζ)
    (hG : Metric.HasGeodesics (Slice N r a b))
    (hQ : Metric.HasGeodesics (OrthoschemeCone N r a w))
    (hQ' : Metric.IsCATZeroSet (univ : Set (OrthoschemeCone N r a w))) (t : ℝ) :
    ¬ (support (ζ t).1.weight ⊆ S ∧ support (ζ (t + θ)).1.weight ⊆ S) := fun ⟨hu, hu'⟩ => by
  obtain ⟨j, hj, hS⟩ := exists_isDoubling_of_meets hr ha htop hm h
  have hiff : ∀ z, ((r (m v z) : ℝ) + r (m w z) = r z ↔ z ∈ S) := fun z => by
    rw [← h.eq_iff]
    norm_cast
  exact not_forall_eq_rank_and_add hra hζ hG hj hQ hQ' (fun z _ _ => by exact_mod_cast h.add_le z)
    ((hiff b).2 h.top_mem) (fun z hz => hS ((hiff z).1 hz))
    (concaveOn_height_add_of_meets hr hN hv hw) t
    ⟨fun z hz => (hiff z).2 (hu hz), fun z hz => (hiff z).2 (hu' hz)⟩

end Geometry.OrthoschemeCone
