/-
Roads through whole points of the plane.
-/
import Canon.Lemmas.FoamCategories.Lasagna.Sheets.Walls
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleDiagrams

/-!
# Roads through whole points

For paths through whole points it is a finite check that a web runs along them.

* `FoamCat.trail`: the segments of a path.
* `FoamCat.isRouted_of_table`: a web whose segments inside are known runs along paths.
* `FoamCat.IsRouted.polygonStep`: the paths after a step round a polygon.
* `FoamCat.IsOff`, `FoamCat.RunsAlong`, `FoamCat.MeetInSteps`: where paths meet points, bands and
  each other.
-/

namespace FoamCat

open GlFoam GlFoam.Witness

variable {n : ℕ} {U : Set (ℝ × ℝ)} {Γ : PlaneWeb}

/-- The steps of a path. -/
abbrev steps (l : List (ℤ × ℤ)) : List ((ℤ × ℤ) × (ℤ × ℤ)) := l.zip l.tail

/-- The segments of the path through the whole points of the list. -/
def trail (l : List (ℤ × ℤ)) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  Prod.map intPoint intPoint '' {x | x ∈ steps l}

/-- A segment between whole points is on the path if its ends follow each other in the list. -/
theorem mem_trail {l : List (ℤ × ℤ)} {p q : ℤ × ℤ} :
    (intPoint p, intPoint q) ∈ trail l ↔ (p, q) ∈ steps l := by
  refine ⟨?_, fun h => ⟨_, h, rfl⟩⟩
  rintro ⟨⟨a, b⟩, h, e⟩
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  rwa [← intPoint_injective e₁, ← intPoint_injective e₂]

/-- The points of a path. -/
theorem mem_road_trail {l : List (ℤ × ℤ)} {x : ℝ × ℝ} :
    x ∈ road (trail l) ↔ ∃ s ∈ steps l, x ∈ segment ℝ (intPoint s.1) (intPoint s.2) := by
  constructor
  · intro hx
    obtain ⟨_, ⟨s, hs, rfl⟩, hx⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨s, hs, hx⟩
  · rintro ⟨s, hs, hx⟩
    exact Set.mem_iUnion₂.2 ⟨_, ⟨s, hs, rfl⟩, hx⟩

/-- A path is connected and begins at its first point. -/
theorem isConnected_road_trail (a b : ℤ × ℤ) (l : List (ℤ × ℤ)) :
    IsConnected (road (trail (a :: b :: l))) ∧ intPoint a ∈ road (trail (a :: b :: l)) := by
  induction l generalizing a b with
  | nil =>
    have e : road (trail [a, b]) = segment ℝ (intPoint a) (intPoint b) := by
      ext x
      simp [mem_road_trail, steps]
    rw [e]
    exact ⟨⟨⟨_, left_mem_segment ℝ _ _⟩, (convex_segment _ _).isPreconnected⟩,
      left_mem_segment ℝ _ _⟩
  | cons c l ih =>
    have e : road (trail (a :: b :: c :: l)) =
        segment ℝ (intPoint a) (intPoint b) ∪ road (trail (b :: c :: l)) := by
      ext x
      simp only [mem_road_trail, steps, List.tail_cons, List.zip_cons_cons, List.mem_cons,
        exists_eq_or_imp, Set.mem_union]
    rw [e]
    obtain ⟨h₁, h₂⟩ := ih b c
    exact ⟨⟨⟨_, .inl (left_mem_segment ℝ _ _)⟩, (convex_segment _ _).isPreconnected.union _
      (right_mem_segment ℝ _ _) h₂ h₁.isPreconnected⟩, .inl (left_mem_segment ℝ _ _)⟩

/-- A path with a step is connected. -/
theorem isConnected_trail {l : List (ℤ × ℤ)} (hl : 2 ≤ l.length) :
    IsConnected (road (trail l)) := by
  match l, hl with
  | a :: b :: r, _ => exact (isConnected_road_trail a b r).1

/-- Every step of the path is to one side of the point in one of the coordinates. -/
def IsOff (c : ℤ × ℤ) (l : List (ℤ × ℤ)) : Prop :=
  ∀ x ∈ steps l, (x.1.1 < c.1 ∧ x.2.1 < c.1 ∨ c.1 < x.1.1 ∧ c.1 < x.2.1) ∨
    (x.1.2 < c.2 ∧ x.2.2 < c.2 ∨ c.2 < x.1.2 ∧ c.2 < x.2.2)

instance (c : ℤ × ℤ) (l : List (ℤ × ℤ)) : Decidable (IsOff c l) := by
  unfold IsOff
  infer_instance

/-- Then the point is not on the path. -/
theorem IsOff.notMem {l : List (ℤ × ℤ)} {c : ℤ × ℤ} (h : IsOff c l) :
    intPoint c ∉ road (trail l) := by
  intro hc
  obtain ⟨x, hx, hc⟩ := mem_road_trail.1 hc
  have half : ∀ {s : Set (ℝ × ℝ)}, Convex ℝ s → intPoint x.1 ∈ s → intPoint x.2 ∈ s →
      intPoint c ∈ s := fun hs h₁ h₂ => hs.segment_subset h₁ h₂ hc
  have real : ∀ {a b : ℤ}, a < b → (a : ℝ) < b := fun h => by exact_mod_cast h
  rcases h x hx with (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) | (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
  · exact lt_irrefl (c.1 : ℝ) (half (s := {y | y.1 < (c.1 : ℝ)})
      (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear _) (real h₁) (real h₂))
  · exact lt_irrefl (c.1 : ℝ) (half (s := {y | (c.1 : ℝ) < y.1})
      (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear _) (real h₁) (real h₂))
  · exact lt_irrefl (c.2 : ℝ) (half (s := {y | y.2 < (c.2 : ℝ)})
      (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear _) (real h₁) (real h₂))
  · exact lt_irrefl (c.2 : ℝ) (half (s := {y | (c.2 : ℝ) < y.2})
      (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear _) (real h₁) (real h₂))

/-- Between the heights `a` and `b` the first path runs along the second: a step that is not in both
goes up below `a` or above `b`, and if it ends at `a` or starts at `b`, then a common step goes on
from there. -/
def RunsAlong (l : Fin 2 → List (ℤ × ℤ)) (a b : ℤ) : Prop :=
  ∀ x ∈ steps (l 0), x ∈ steps (l 1) ∨ x.1.2 < x.2.2 ∧
    ((x.2.2 < a ∨ x.2.2 = a ∧ ∃ z ∈ steps (l 0), z ∈ steps (l 1) ∧ z.1 = x.2) ∨
      (b < x.1.2 ∨ x.1.2 = b ∧ ∃ z ∈ steps (l 0), z ∈ steps (l 1) ∧ z.2 = x.1))

instance (l : Fin 2 → List (ℤ × ℤ)) (a b : ℤ) : Decidable (RunsAlong l a b) := by
  unfold RunsAlong
  infer_instance

/-- A point of a segment upwards at the height of an end is this end. -/
theorem eq_end_of_height {u v p : ℝ × ℝ} (huv : u.2 < v.2) (hp : p ∈ segment ℝ u v) :
    (u.2 ≤ p.2 ∧ p.2 ≤ v.2) ∧ (p.2 = v.2 → p = v) ∧ (p.2 = u.2 → p = u) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  obtain rfl : a = 1 - b := by linarith
  have e : ((1 - b) • u + b • v).2 = u.2 + b * (v.2 - u.2) := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring
  refine ⟨⟨?_, ?_⟩, fun h => ?_, fun h => ?_⟩
  · rw [e]; nlinarith
  · rw [e]; nlinarith
  · rw [e] at h
    obtain rfl : b = 1 := by
      have : (b - 1) * (v.2 - u.2) = 0 := by linarith
      rcases mul_eq_zero.1 this with q | q <;> linarith
    simp
  · rw [e] at h
    obtain rfl : b = 0 := by
      have : b * (v.2 - u.2) = 0 := by linarith
      rcases mul_eq_zero.1 this with q | q <;> linarith
    simp

/-- Points of the first path between the two heights are on common steps. -/
theorem RunsAlong.mem {l : Fin 2 → List (ℤ × ℤ)} {a b : ℤ} (h : RunsAlong l a b) {p : ℝ × ℝ}
    (hp : p ∈ road (trail (l 0))) (ha : (a : ℝ) ≤ p.2) (hb : p.2 ≤ b) :
    p ∈ road (trail (l 0) ∩ trail (l 1)) := by
  obtain ⟨x, hx, hpx⟩ := mem_road_trail.1 hp
  have common : ∀ z ∈ steps (l 0), z ∈ steps (l 1) → p ∈ segment ℝ (intPoint z.1) (intPoint z.2) →
      p ∈ road (trail (l 0) ∩ trail (l 1)) := fun z h₀ h₁ hz =>
    Set.mem_iUnion₂.2 ⟨_, ⟨⟨z, h₀, rfl⟩, z, h₁, rfl⟩, hz⟩
  rcases h x hx with h₁ | ⟨hup, k⟩
  · exact common x hx h₁ hpx
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := eq_end_of_height (u := intPoint x.1) (v := intPoint x.2)
    (show (x.1.2 : ℝ) < x.2.2 by exact_mod_cast hup) hpx
  change (x.1.2 : ℝ) ≤ p.2 at h₁
  change p.2 ≤ (x.2.2 : ℝ) at h₂
  rcases k with (k | ⟨k, z, hz, hz', e⟩) | (k | ⟨k, z, hz, hz', e⟩)
  · have : (x.2.2 : ℝ) < a := by exact_mod_cast k
    linarith
  · have ea : (x.2.2 : ℝ) = a := by exact_mod_cast k
    obtain rfl := h₃ (le_antisymm h₂ (ea.le.trans ha))
    exact common z hz hz' (e ▸ left_mem_segment ℝ _ _)
  · have : (b : ℝ) < x.1.2 := by exact_mod_cast k
    linarith
  · have eb : (x.1.2 : ℝ) = b := by exact_mod_cast k
    obtain rfl := h₄ (le_antisymm (hb.trans eb.ge) h₁)
    exact common z hz hz' (e ▸ right_mem_segment ℝ _ _)

/-- Two of the paths that have a point in common have a step with this end in common. -/
def MeetInSteps (l : Fin n → List (ℤ × ℤ)) : Prop :=
  ∀ i j, ∀ x ∈ steps (l i), ∀ y ∈ steps (l j), ∀ p ∈ [x.1, x.2], p ∈ [y.1, y.2] →
    ∃ z ∈ steps (l i), z ∈ steps (l j) ∧ (p = z.1 ∨ p = z.2)

instance (l : Fin n → List (ℤ × ℤ)) : Decidable (MeetInSteps l) := by
  unfold MeetInSteps
  infer_instance

/-- Paths along segments of a web meet only where they run together. -/
theorem MeetInSteps.inter_subset {l : Fin n → List (ℤ × ℤ)} (h : MeetInSteps l)
    (hedge : ∀ i, ∀ s ∈ trail (l i), ∃ e, s = (Γ.tail e, Γ.head e)) (i j : Fin n) :
    road (trail (l i)) ∩ road (trail (l j)) ⊆ road (trail (l i) ∩ trail (l j)) := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨a, ha, hxa⟩ := mem_road_trail.1 hx
  obtain ⟨b, hb, hxb⟩ := mem_road_trail.1 hx'
  have common : ∀ z ∈ steps (l i), z ∈ steps (l j) → x ∈ segment ℝ (intPoint z.1) (intPoint z.2) →
      x ∈ road (trail (l i) ∩ trail (l j)) := fun z hi hj hz =>
    Set.mem_iUnion₂.2 ⟨_, ⟨⟨z, hi, rfl⟩, z, hj, rfl⟩, hz⟩
  obtain ⟨e, he⟩ := hedge i _ ⟨a, ha, rfl⟩
  obtain ⟨f, hf⟩ := hedge j _ ⟨b, hb, rfl⟩
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj he
  obtain ⟨f₁, f₂⟩ := Prod.mk.inj hf
  by_cases hef : e = f
  · subst hef
    obtain rfl : a = b := Prod.ext (intPoint_injective (e₁.trans f₁.symm))
      (intPoint_injective (e₂.trans f₂.symm))
    exact common a ha hb hxa
  · obtain ⟨h₁, h₂⟩ := Γ.meet e f hef ⟨by rwa [← e₁, ← e₂], by rwa [← f₁, ← f₂]⟩
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ [a.1, a.2], x = intPoint p := by
      rcases h₁ with q | q
      exacts [⟨a.1, by simp, q.trans e₁.symm⟩, ⟨a.2, by simp, q.trans e₂.symm⟩]
    have hp' : p ∈ [b.1, b.2] := by
      rcases h₂ with q | q
      · simp [intPoint_injective (q.trans f₁.symm)]
      · simp [intPoint_injective ((show intPoint p = Γ.head f from q).trans f₂.symm)]
    obtain ⟨z, hz, hz', q | q⟩ := h i j a ha b hb p hp hp' <;> subst q
    exacts [common z hz hz' (left_mem_segment ℝ _ _), common z hz hz' (right_mem_segment ℝ _ _)]

/-- **Roads of a web known by whole points**: the segments inside are those of the table, each on
as many paths as its thickness, and every step of a path is in the table. -/
theorem isRouted_of_table {S : Finset ((ℤ × ℤ) × (ℤ × ℤ) × ℕ)}
    (hS : innerSegments U Γ =
      (fun s : (ℤ × ℤ) × (ℤ × ℤ) × ℕ => (intPoint s.1, intPoint s.2.1, s.2.2)) '' ↑S)
    {l : Fin n → List (ℤ × ℤ)} (hl : ∀ i, 2 ≤ (l i).length)
    (hstep : ∀ i, ∀ x ∈ steps (l i), ∃ s ∈ S, s.1 = x.1 ∧ s.2.1 = x.2)
    (hcount : ∀ s ∈ S, s.2.2 = (Finset.univ.filter fun i => (s.1, s.2.1) ∈ steps (l i)).card)
    (hmeet : MeetInSteps l) : IsRouted U Γ fun i => trail (l i) := by
  have edge : ∀ i, ∀ s ∈ trail (l i), ∃ e, Γ.tail e ∈ U ∧ Γ.head e ∈ U ∧
      s = (Γ.tail e, Γ.head e) := by
    rintro i _ ⟨x, hx, rfl⟩
    obtain ⟨s, hs, e₁, e₂⟩ := hstep i x hx
    obtain ⟨e, h₁, h₂, he⟩ := hS.ge ⟨s, hs, rfl⟩
    obtain ⟨q₁, q₂⟩ := Prod.mk.inj he
    refine ⟨e, h₁, h₂, Prod.ext ?_ ?_⟩
    · rw [← q₁, e₁]; rfl
    · rw [← (Prod.mk.inj q₂).1, e₂]; rfl
  refine ⟨edge, fun e h₁ h₂ => ?_, fun i => isConnected_trail (hl i),
    hmeet.inter_subset fun i s hs => (edge i s hs).imp fun _ h => h.2.2⟩
  obtain ⟨s, hs, he⟩ := hS.le ⟨e, h₁, h₂, rfl⟩
  obtain ⟨q₁, q₂⟩ := Prod.mk.inj he
  obtain ⟨q₂, q₃⟩ := Prod.mk.inj q₂
  rw [← q₁, ← q₂, ← q₃, hcount s hs, ← Set.ncard_coe_finset]
  simp only [mem_trail, Finset.coe_filter, Finset.mem_univ, true_and]

/-- No segment of a web runs back along another. -/
theorem not_reversed (e f : Fin Γ.numEdges) : ¬(Γ.tail f = Γ.head e ∧ Γ.head f = Γ.tail e) := by
  rintro ⟨h₁, h₂⟩
  obtain rfl : f = e := Γ.segmentMiddle_injective (by
    simp only [PlaneWeb.segmentMiddle, h₁, h₂, add_comm])
  exact Γ.tail_ne_head f h₁

/-- The flow between the ends of a segment is its thickness, and it is zero without a segment. -/
theorem netFlow_cases (p q : ℝ × ℝ) :
    (∀ e, Γ.tail e = p → Γ.head e = q → Γ.netFlow p q = Γ.thickness e) ∧
      (∀ e, Γ.tail e = q → Γ.head e = p → Γ.netFlow p q = -(Γ.thickness e : ℤ)) ∧
      ((∀ e, ¬(Γ.tail e = p ∧ Γ.head e = q)) → (∀ e, ¬(Γ.tail e = q ∧ Γ.head e = p)) →
        Γ.netFlow p q = 0) := by
  classical
  have one : ∀ e, (Finset.univ.filter fun f => Γ.tail f = Γ.tail e ∧ Γ.head f = Γ.head e) = {e} :=
    fun e => by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => edge_eq_of_ends h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩
  have none : ∀ e, (Finset.univ.filter fun f => Γ.tail f = Γ.head e ∧ Γ.head f = Γ.tail e) = ∅ :=
    fun e => Finset.filter_false_of_mem fun f _ => not_reversed e f
  refine ⟨?_, ?_, fun h₁ h₂ => ?_⟩
  · rintro e rfl rfl
    simp [PlaneWeb.netFlow, one, none]
  · rintro e rfl rfl
    simp [PlaneWeb.netFlow, one, none]
  · simp [PlaneWeb.netFlow, Finset.filter_false_of_mem fun e _ => h₁ e,
      Finset.filter_false_of_mem fun e _ => h₂ e]

/-- The flow of a web along roads. -/
theorem IsRouted.netFlow_eq {t : Fin n → Set ((ℝ × ℝ) × (ℝ × ℝ))} (h : IsRouted U Γ t)
    {p q : ℝ × ℝ} (hp : p ∈ U) (hq : q ∈ U) :
    Γ.netFlow p q = ({i | (p, q) ∈ t i}.ncard : ℤ) - {i | (q, p) ∈ t i}.ncard := by
  have none : ∀ {p q : ℝ × ℝ}, (∀ e, ¬(Γ.tail e = p ∧ Γ.head e = q)) →
      {i | (p, q) ∈ t i} = ∅ := fun hno => Set.eq_empty_iff_forall_notMem.2 fun i hi => by
    obtain ⟨e, -, -, he⟩ := h.exists_edge i _ hi
    obtain ⟨q₁, q₂⟩ := Prod.mk.inj he
    exact hno e ⟨q₁.symm, q₂.symm⟩
  obtain ⟨h₁, h₂, h₃⟩ := netFlow_cases (Γ := Γ) p q
  by_cases k₁ : ∃ e, Γ.tail e = p ∧ Γ.head e = q
  · obtain ⟨e, rfl, rfl⟩ := k₁
    rw [h₁ e rfl rfl, h.thickness e hp hq, none (fun f => not_reversed e f)]
    simp
  · by_cases k₂ : ∃ e, Γ.tail e = q ∧ Γ.head e = p
    · obtain ⟨e, rfl, rfl⟩ := k₂
      rw [h₂ e rfl rfl, h.thickness e hq hp, none (fun f => not_reversed e f)]
      simp
    · rw [h₃ (not_exists.1 k₁) (not_exists.1 k₂), none (not_exists.1 k₁), none (not_exists.1 k₂)]
      simp

/-- How many more of the paths run along the step than against it. -/
def trailFlow (l : Fin n → List (ℤ × ℤ)) (x : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ :=
  ((Finset.univ.filter fun i => x ∈ steps (l i)).card : ℤ) -
    (Finset.univ.filter fun i => x.swap ∈ steps (l i)).card

/-- How often the polygon runs along the step, less how often it runs against it. -/
def polygonFlow {k : ℕ} [NeZero k] (Q : Fin k → ℤ × ℤ) (x : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ :=
  ((Finset.univ.filter fun j => (Q j, Q (j + 1)) = x).card : ℤ) -
    (Finset.univ.filter fun j => (Q j, Q (j + 1)) = x.swap).card

/-- A web with the flow of paths runs along them. -/
theorem isRouted_of_netFlow {l : Fin n → List (ℤ × ℤ)} (hl : ∀ i, 2 ≤ (l i).length)
    (hU : ∀ i, ∀ x ∈ steps (l i), intPoint x.1 ∈ U ∧ intPoint x.2 ∈ U)
    (hopp : ∀ i j, ∀ x ∈ steps (l i), x.swap ∉ steps (l j)) (hmeet : MeetInSteps l)
    (hflow : ∀ p ∈ U, ∀ q ∈ U, Γ.netFlow p q =
      ({i | (p, q) ∈ trail (l i)}.ncard : ℤ) - {i | (q, p) ∈ trail (l i)}.ncard) :
    IsRouted U Γ fun i => trail (l i) := by
  have back : ∀ {p q : ℝ × ℝ}, {i | (p, q) ∈ trail (l i)}.Nonempty →
      {i | (q, p) ∈ trail (l i)} = ∅ := by
    rintro p q ⟨i, x, hx, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact Set.eq_empty_iff_forall_notMem.2 fun j hj => hopp i j x hx (mem_trail.1 hj)
  have edge : ∀ i, ∀ s ∈ trail (l i), ∃ e, Γ.tail e ∈ U ∧ Γ.head e ∈ U ∧
      s = (Γ.tail e, Γ.head e) := by
    rintro i _ ⟨x, hx, rfl⟩
    obtain ⟨hp, hq⟩ := hU i x hx
    have hi : i ∈ {i | (intPoint x.1, intPoint x.2) ∈ trail (l i)} := ⟨x, hx, rfl⟩
    have hpos : 0 < Γ.netFlow (intPoint x.1) (intPoint x.2) := by
      rw [hflow _ hp _ hq, back ⟨i, hi⟩, Set.ncard_empty, Nat.cast_zero, sub_zero, Nat.cast_pos,
        Set.ncard_pos]
      exact ⟨i, hi⟩
    obtain ⟨-, h₂, h₃⟩ := netFlow_cases (Γ := Γ) (intPoint x.1) (intPoint x.2)
    by_contra hno
    push Not at hno
    have k₁ : ∀ e, ¬(Γ.tail e = intPoint x.1 ∧ Γ.head e = intPoint x.2) := fun e he =>
      hno e (he.1 ▸ hp) (he.2 ▸ hq) (Prod.ext he.1.symm he.2.symm)
    by_cases k₂ : ∃ e, Γ.tail e = intPoint x.2 ∧ Γ.head e = intPoint x.1
    · obtain ⟨e, q₁, q₂⟩ := k₂
      rw [h₂ e q₁ q₂] at hpos
      omega
    · rw [h₃ k₁ (not_exists.1 k₂)] at hpos
      exact lt_irrefl _ hpos
  refine ⟨edge, fun e h₁ h₂ => ?_, fun i => isConnected_trail (hl i),
    hmeet.inter_subset fun i s hs => (edge i s hs).imp fun _ h => h.2.2⟩
  have he := (netFlow_cases (Γ := Γ) _ _).1 e rfl rfl
  rw [hflow _ h₁ _ h₂] at he
  have hne : {i | (Γ.tail e, Γ.head e) ∈ trail (l i)}.Nonempty := by
    by_contra hno
    rw [Set.not_nonempty_iff_eq_empty.1 hno, Set.ncard_empty] at he
    have := Γ.thickness_pos e
    omega
  rw [back hne, Set.ncard_empty, Nat.cast_zero, sub_zero] at he
  exact_mod_cast he.symm

/-- The counts of paths in whole points. -/
theorem ncard_trail (l : Fin n → List (ℤ × ℤ)) (p q : ℤ × ℤ) :
    {i | (intPoint p, intPoint q) ∈ trail (l i)}.ncard =
      (Finset.univ.filter fun i => (p, q) ∈ steps (l i)).card := by
  rw [← Set.ncard_coe_finset]
  simp only [mem_trail, Finset.coe_filter, Finset.mem_univ, true_and]

open Classical in
/-- **Paths after a step round a polygon.**  If the flow of the new paths is that of the old ones
and of the polygon, which is checked at the steps of the paths and the sides of the polygon, then
the new web runs along the new paths. -/
theorem IsRouted.polygonStep {Γ' : PlaneWeb} {k m : ℕ} [NeZero k] {P : Fin k → ℝ × ℝ}
    {Q : Fin k → ℤ × ℤ} (hPQ : ∀ j, P j = intPoint (Q j)) {l l' : Fin n → List (ℤ × ℤ)}
    (h : IsRouted U Γ fun i => trail (l i))
    (hstep : ∀ p q, Γ'.netFlow p q = Γ.netFlow p q + (m : ℤ) *
      (((Finset.univ.filter fun j => P j = p ∧ P (j + 1) = q).card : ℤ) -
        (Finset.univ.filter fun j => P j = q ∧ P (j + 1) = p).card))
    (hl' : ∀ i, 2 ≤ (l' i).length)
    (hU : ∀ i, ∀ x ∈ steps (l' i), intPoint x.1 ∈ U ∧ intPoint x.2 ∈ U)
    (hopp : ∀ i j, ∀ x ∈ steps (l' i), x.swap ∉ steps (l' j)) (hmeet : MeetInSteps l')
    (hold : ∀ i, ∀ x ∈ steps (l i), trailFlow l' x = trailFlow l x + m * polygonFlow Q x)
    (hnew : ∀ i, ∀ x ∈ steps (l' i), trailFlow l' x = trailFlow l x + m * polygonFlow Q x)
    (hside : ∀ j, trailFlow l' (Q j, Q (j + 1)) =
      trailFlow l (Q j, Q (j + 1)) + m * polygonFlow Q (Q j, Q (j + 1))) :
    IsRouted U Γ' fun i => trail (l' i) := by
  -- the equation of flows holds at every pair of whole points
  have swap : ∀ x, trailFlow l' x = trailFlow l x + m * polygonFlow Q x →
      trailFlow l' x.swap = trailFlow l x.swap + m * polygonFlow Q x.swap := fun x hx => by
    simp only [trailFlow, polygonFlow, Prod.swap_swap] at hx ⊢
    linarith
  have zero : ∀ x : (ℤ × ℤ) × (ℤ × ℤ), (∀ i, x ∉ steps (l i)) → (∀ i, x ∉ steps (l' i)) →
      (∀ j, (Q j, Q (j + 1)) ≠ x) → (Finset.univ.filter fun i => x ∈ steps (l i)).card = 0 ∧
        (Finset.univ.filter fun i => x ∈ steps (l' i)).card = 0 ∧
        (Finset.univ.filter fun j => (Q j, Q (j + 1)) = x).card = 0 := fun x h₁ h₂ h₃ => by
    simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left]
    exact ⟨fun i => h₁ i, fun i => h₂ i, fun j => h₃ j⟩
  have key : ∀ x, trailFlow l' x = trailFlow l x + m * polygonFlow Q x := fun x => by
    have known : ∀ x, ((∃ i, x ∈ steps (l i)) ∨ (∃ i, x ∈ steps (l' i)) ∨
        ∃ j, (Q j, Q (j + 1)) = x) → trailFlow l' x = trailFlow l x + m * polygonFlow Q x := by
      rintro x (⟨i, hi⟩ | ⟨i, hi⟩ | ⟨j, rfl⟩)
      exacts [hold i x hi, hnew i x hi, hside j]
    by_cases h₁ : (∃ i, x ∈ steps (l i)) ∨ (∃ i, x ∈ steps (l' i)) ∨ ∃ j, (Q j, Q (j + 1)) = x
    · exact known x h₁
    · by_cases h₂ : (∃ i, x.swap ∈ steps (l i)) ∨ (∃ i, x.swap ∈ steps (l' i)) ∨
          ∃ j, (Q j, Q (j + 1)) = x.swap
      · simpa using swap _ (known _ h₂)
      · simp only [not_or, not_exists] at h₁ h₂
        obtain ⟨a₁, a₂, a₃⟩ := zero x h₁.1 h₁.2.1 h₁.2.2
        obtain ⟨b₁, b₂, b₃⟩ := zero x.swap h₂.1 h₂.2.1 h₂.2.2
        rw [trailFlow, trailFlow, polygonFlow, a₁, a₂, a₃, b₁, b₂, b₃]
        simp
  refine isRouted_of_netFlow hl' hU hopp hmeet fun p hp q hq => ?_
  rw [hstep, h.netFlow_eq hp hq]
  by_cases hpq : ∃ x : (ℤ × ℤ) × (ℤ × ℤ), p = intPoint x.1 ∧ q = intPoint x.2
  · obtain ⟨x, rfl, rfl⟩ := hpq
    have turn : ∀ a b : ℤ × ℤ,
        (Finset.univ.filter fun j => P j = intPoint a ∧ P (j + 1) = intPoint b).card =
          (Finset.univ.filter fun j => (Q j, Q (j + 1)) = (a, b)).card := fun a b => by
      congr 1
      ext j
      simp [hPQ, intPoint_injective.eq_iff]
    rw [ncard_trail, ncard_trail, ncard_trail, ncard_trail, turn, turn]
    have := key x
    rw [trailFlow, trailFlow, polygonFlow] at this
    exact this.symm
  · have none : ∀ (l : Fin n → List (ℤ × ℤ)) {a b : ℝ × ℝ},
        (¬∃ x : (ℤ × ℤ) × (ℤ × ℤ), a = intPoint x.1 ∧ b = intPoint x.2) →
          {i | (a, b) ∈ trail (l i)} = ∅ := fun l a b hno =>
      Set.eq_empty_iff_forall_notMem.2 fun i ⟨x, _, he⟩ =>
        hno ⟨x, (Prod.mk.inj he).1.symm, (Prod.mk.inj he).2.symm⟩
    have hqp : ¬∃ x : (ℤ × ℤ) × (ℤ × ℤ), q = intPoint x.1 ∧ p = intPoint x.2 :=
      fun ⟨x, h₁, h₂⟩ => hpq ⟨x.swap, h₂, h₁⟩
    rw [none l hpq, none l' hpq, none l hqp, none l' hqp, Finset.filter_false_of_mem,
      Finset.filter_false_of_mem]
    · simp
    · exact fun j _ hj => hqp ⟨(Q j, Q (j + 1)), by rw [← hj.1, hPQ], by rw [← hj.2, hPQ]⟩
    · exact fun j _ hj => hpq ⟨(Q j, Q (j + 1)), by rw [← hj.1, hPQ], by rw [← hj.2, hPQ]⟩

end FoamCat
