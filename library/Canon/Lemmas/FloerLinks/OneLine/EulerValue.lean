/-
Euler characteristics of finite unions of simplices as valuations.
-/
import Canon.LinkPoly.FoamEvaluation.Evaluation
import Canon.LinkPoly.FoamEvaluation.Embedded
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Sym.Sym2

/-!
# The Euler characteristic of a point set

A vanishing combination of indicators of compact convex sets has weights adding up to zero, so
the sum of the weights is a valuation on the sets that are such combinations.  A simplicial
complex has as value its alternating count of cells; so that count depends on the union of the
cells alone, however this is subdivided.

* `FloerLinks.OneLine.HasEulerValue`: a set is a combination with that sum of weights.
* `FloerLinks.OneLine.HasEulerValue.eq`: the sum is unique.
* `FloerLinks.OneLine.hasEulerValue_simplices`: the value of a simplicial complex.
* `FloerLinks.OneLine.hasEulerValue_triangles`: the value of triangles in space.
-/

namespace FloerLinks.OneLine

open Set

section Vanishing

variable {ι : Type}

open Classical in
/-- A vanishing combination of indicators of nonempty compact intervals has weights adding up to
zero: at every point the jump to the right is the sum of the weights of the intervals ending
there. -/
theorem sum_eq_zero_intervals (s : Finset ι) (a b : ι → ℝ) (w : ι → ℤ)
    (hab : ∀ i ∈ s, a i ≤ b i)
    (h : ∀ x, ∑ i ∈ s.filter (fun i => x ∈ Icc (a i) (b i)), w i = 0) :
    ∑ i ∈ s, w i = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := b) (t := s.image b)
    fun i hi => Finset.mem_image_of_mem b hi]
  refine Finset.sum_eq_zero fun x _ => ?_
  obtain ⟨y, hxy, hy⟩ : ∃ y, x < y ∧ ∀ v ∈ s.image a ∪ s.image b, x < v → y < v := by
    by_cases hne : ((s.image a ∪ s.image b).filter (x < ·)).Nonempty
    · have hm := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
      refine ⟨(x + Finset.min' _ hne) / 2, by linarith, fun v hv hxv => ?_⟩
      have := Finset.min'_le _ v (Finset.mem_filter.2 ⟨hv, hxv⟩)
      linarith
    · exact ⟨x + 1, by linarith, fun v hv hxv => absurd ⟨v, Finset.mem_filter.2 ⟨hv, hxv⟩⟩ hne⟩
  have hdiff := congrArg₂ (· - ·) (h x) (h y)
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib, sub_zero] at hdiff
  rw [Finset.sum_filter]
  refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) hdiff
  have hai : x < a i → y < a i :=
    hy _ (Finset.mem_union_left _ (Finset.mem_image_of_mem a hi))
  have hbi : x < b i → y < b i :=
    hy _ (Finset.mem_union_right _ (Finset.mem_image_of_mem b hi))
  have := hab i hi
  by_cases hb : b i = x
  · rw [if_pos hb, if_pos ⟨by linarith, by linarith⟩, if_neg (fun m => by linarith [m.2]), sub_zero]
  · rw [if_neg hb]
    by_cases hx : x ∈ Icc (a i) (b i)
    · rw [if_pos hx, if_pos ⟨by linarith [hx.1],
        (hbi (lt_of_le_of_ne hx.2 (Ne.symm hb))).le⟩, sub_self]
    · rw [if_neg hx, if_neg (fun m => ?_), sub_zero]
      refine hx ⟨?_, by linarith [m.2]⟩
      by_contra hlt
      linarith [hai (not_le.1 hlt), m.1]

/-- In a space, vanishing combinations of indicators of nonempty compact convex sets have weights
adding up to zero. -/
def HasUniqueWeights (E : Type) [TopologicalSpace E] [AddCommGroup E] [Module ℝ E] : Prop :=
  ∀ {ι : Type} (s : Finset ι) (K : ι → Set E) (w : ι → ℤ),
    (∀ i ∈ s, Convex ℝ (K i) ∧ IsCompact (K i) ∧ (K i).Nonempty) →
    (∀ x, open Classical in ∑ i ∈ s.filter (fun i => x ∈ K i), w i = 0) → ∑ i ∈ s, w i = 0

/-- The line has unique weights. -/
theorem hasUniqueWeights_real : HasUniqueWeights ℝ := by
  classical
  intro ι s K w hK h
  have hIcc : ∀ i ∈ s, K i = Icc (sInf (K i)) (sSup (K i)) := fun i hi =>
    eq_Icc_of_connected_compact ⟨(hK i hi).2.2, (hK i hi).1.isPreconnected⟩ (hK i hi).2.1
  refine sum_eq_zero_intervals s (fun i => sInf (K i)) (fun i => sSup (K i)) w (fun i hi => ?_)
    fun x => ?_
  · obtain ⟨z, hz⟩ := (hK i hi).2.2
    rw [hIcc i hi] at hz
    exact hz.1.trans hz.2
  · rw [← h x]
    exact Finset.sum_congr (Finset.filter_congr fun i hi => by rw [← hIcc i hi]) fun _ _ => rfl

/-- Unique weights pass to the product with a line. -/
theorem HasUniqueWeights.prod {F : Type} [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    [T2Space F] [ContinuousAdd F] [ContinuousSMul ℝ F] (hF : HasUniqueWeights F) :
    HasUniqueWeights (ℝ × F) := by
  classical
  intro ι s K w hK h
  refine hasUniqueWeights_real s (fun i => Prod.fst '' K i) w (fun i hi =>
    ⟨(hK i hi).1.linear_image (LinearMap.fst ℝ ℝ F), (hK i hi).2.1.image continuous_fst,
      (hK i hi).2.2.image _⟩) fun t => ?_
  refine hF _ (fun i => Prod.mk t ⁻¹' K i) w (fun i hi => ?_) fun y => ?_
  · obtain ⟨hs, ⟨x, z⟩, hz, rfl⟩ := Finset.mem_filter.1 hi
    refine ⟨?_, ?_, ⟨z, hz⟩⟩
    · intro p hp q hq a b ha hb hab
      have := (hK i hs).1 hp hq ha hb hab
      simpa [← add_mul, hab] using this
    · have : Prod.mk x ⁻¹' K i = Prod.snd '' (K i ∩ Prod.fst ⁻¹' {x}) :=
        Set.ext fun v => ⟨fun hv => ⟨(x, v), ⟨hv, rfl⟩, rfl⟩, by
          rintro ⟨⟨u, v⟩, ⟨hu, (rfl : u = x)⟩, rfl⟩; exact hu⟩
      rw [this]
      exact ((hK i hs).2.1.inter_right (isClosed_singleton.preimage continuous_fst)).image
        continuous_snd
  · rw [← h (t, y), Finset.filter_filter]
    exact Finset.sum_congr (Finset.filter_congr fun i _ =>
      ⟨And.right, fun m => ⟨⟨(t, y), m, rfl⟩, m⟩⟩) fun _ _ => rfl

/-- The plane has unique weights. -/
theorem hasUniqueWeights_plane : HasUniqueWeights (ℝ × ℝ) :=
  hasUniqueWeights_real.prod

/-- Space, as plane and height, has unique weights. -/
theorem hasUniqueWeights_space : HasUniqueWeights ((ℝ × ℝ) × ℝ) := by
  classical
  intro ι s K w hK h
  refine hasUniqueWeights_plane.prod s (fun i => Prod.swap '' K i) w (fun i hi =>
    ⟨(hK i hi).1.linear_image (LinearEquiv.prodComm ℝ (ℝ × ℝ) ℝ).toLinearMap,
      (hK i hi).2.1.image continuous_swap, (hK i hi).2.2.image _⟩) fun x => ?_
  rw [← h x.swap]
  refine Finset.sum_congr (Finset.filter_congr fun i _ => ⟨?_, fun m => ⟨_, m, x.swap_swap⟩⟩)
    fun _ _ => rfl
  rintro ⟨v, hv, rfl⟩
  rwa [Prod.swap_swap]

end Vanishing

variable {E : Type} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]

open Classical in
/-- The set is a combination of indicators of nonempty compact convex sets whose weights add up
to `n`. -/
def HasEulerValue (S : Set E) (n : ℤ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (K : ι → Set E) (w : ι → ℤ),
    (∀ i, Convex ℝ (K i) ∧ IsCompact (K i) ∧ (K i).Nonempty) ∧
      (∀ x, ∑ i ∈ Finset.univ.filter (fun i => x ∈ K i), w i = if x ∈ S then 1 else 0) ∧
      ∑ i, w i = n

namespace HasEulerValue

variable {S T : Set E} {m n k : ℤ}

/-- The value of a set is unique. -/
theorem eq (hE : HasUniqueWeights E) (hm : HasEulerValue S m) (hn : HasEulerValue S n) :
    m = n := by
  classical
  obtain ⟨ι, _, K, w, hK, hx, rfl⟩ := hm
  obtain ⟨κ, _, L, v, hL, hy, rfl⟩ := hn
  have := hE (Finset.univ : Finset (ι ⊕ κ)) (Sum.elim K L) (Sum.elim w fun j => -v j)
    (fun i _ => i.rec hK hL) fun x => by
      rw [show Finset.univ.filter (fun i => x ∈ Sum.elim K L i) =
          (Finset.univ.filter fun i => x ∈ K i).disjSum (Finset.univ.filter fun i => x ∈ L i) from
          Finset.ext fun i => by rcases i with i | i <;> simp, Finset.sum_disjSum]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [Finset.sum_neg_distrib, hx x, hy x, add_neg_cancel]
  rw [Fintype.sum_sum_type] at this
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib] at this
  omega

/-- **Inclusion and exclusion.** -/
theorem union (hS : HasEulerValue S m) (hT : HasEulerValue T n)
    (hST : HasEulerValue (S ∩ T) k) : HasEulerValue (S ∪ T) (m + n - k) := by
  classical
  obtain ⟨ι, _, K, u, hK, hx, rfl⟩ := hS
  obtain ⟨κ, _, L, v, hL, hy, rfl⟩ := hT
  obtain ⟨μ, _, M, w, hM, hz, rfl⟩ := hST
  refine ⟨ι ⊕ κ ⊕ μ, inferInstance, Sum.elim K (Sum.elim L M),
    Sum.elim u (Sum.elim v fun i => -w i), fun i => ?_, fun x => ?_, ?_⟩
  · rcases i with i | i | i
    exacts [hK i, hL i, hM i]
  · rw [show Finset.univ.filter (fun i => x ∈ Sum.elim K (Sum.elim L M) i) =
        (Finset.univ.filter fun i => x ∈ K i).disjSum ((Finset.univ.filter fun i => x ∈ L i).disjSum
          (Finset.univ.filter fun i => x ∈ M i)) from
        Finset.ext fun i => by rcases i with i | i | i <;> simp, Finset.sum_disjSum,
      Finset.sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_neg_distrib, hx x, hy x, hz x]
    by_cases h₁ : x ∈ S <;> by_cases h₂ : x ∈ T <;> simp [h₁, h₂]
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib]
    ring

/-- The empty set has the value zero. -/
theorem empty : HasEulerValue (∅ : Set E) 0 :=
  ⟨PEmpty, inferInstance, PEmpty.elim, PEmpty.elim, fun i => i.elim, fun x => by simp, by simp⟩

/-- Cutting with a closed convex set keeps having a value. -/
theorem inter_convex (hS : HasEulerValue S m) {H : Set E} (hc : Convex ℝ H) (hH : IsClosed H) :
    ∃ k, HasEulerValue (S ∩ H) k := by
  classical
  obtain ⟨ι, _, K, w, hK, hx, -⟩ := hS
  refine ⟨_, {i // (K i ∩ H).Nonempty}, inferInstance, fun i => K i.1 ∩ H, fun i => w i.1,
    fun i => ⟨(hK _).1.inter hc, (hK _).2.1.inter_right hH, i.2⟩, fun x => ?_, rfl⟩
  by_cases hxH : x ∈ H
  · have e : ∀ P : Prop, (P ∧ True) = P := fun P => and_true P
    simp only [mem_inter_iff, hxH, and_true]
    rw [← hx x]
    exact Finset.sum_bij (fun i _ => i.1)
      (fun i hi => by simpa using hi) (fun i _ j _ h => Subtype.ext h)
      (fun i hi => ⟨⟨i, x, by simpa using hi, hxH⟩, by simpa using hi, rfl⟩) fun _ _ => rfl
  · simp [hxH]

/-- The product with a compact interval has the same value. -/
theorem prod_Icc {S : Set (ℝ × ℝ)} (hS : HasEulerValue S m) {a b : ℝ} (hab : a ≤ b) :
    HasEulerValue (S ×ˢ Icc a b) m := by
  classical
  obtain ⟨ι, _, K, w, hK, hx, rfl⟩ := hS
  refine ⟨ι, inferInstance, fun i => K i ×ˢ Icc a b, w, fun i =>
    ⟨(hK i).1.prod (convex_Icc a b), (hK i).2.1.prod isCompact_Icc,
      (hK i).2.2.prod (nonempty_Icc.2 hab)⟩, fun x => ?_, rfl⟩
  by_cases h : x.2 ∈ Icc a b
  · simp only [mem_prod, h, and_true]
    exact hx x.1
  · simp [h]

end HasEulerValue

/-- The alternating sum over the sets between two finite sets. -/
theorem sum_between {P : Type} [DecidableEq P] {σ d : Finset P} (h : σ ⊆ d) :
    ∑ c ∈ d.powerset.filter (σ ⊆ ·), (-1 : ℤ) ^ (d.card + c.card) = if σ = d then 1 else 0 := by
  have e : d.powerset.filter (σ ⊆ ·) = (d \ σ).powerset.image (σ ∪ ·) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hc, hs⟩
      exact ⟨c \ σ, Finset.sdiff_subset_sdiff hc (le_refl σ), Finset.union_sdiff_of_subset hs⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨Finset.union_subset h (hu.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  have hd : ∀ u ∈ (d \ σ).powerset, Disjoint σ u := fun u hu =>
    Finset.disjoint_of_subset_right (Finset.mem_powerset.1 hu) Finset.disjoint_sdiff
  rw [e, Finset.sum_image fun u hu v hv huv => ?_]
  · rw [Finset.sum_congr rfl fun u hu => show (-1 : ℤ) ^ (d.card + (σ ∪ u).card) =
      (-1) ^ (d.card + σ.card) * (-1) ^ u.card by
        rw [Finset.card_union_of_disjoint (hd u hu), ← pow_add, add_assoc],
      ← Finset.mul_sum, Finset.sum_powerset_neg_one_pow_card]
    by_cases hσ : σ = d
    · subst hσ; simp [← two_mul, pow_mul]
    · rw [if_neg hσ, if_neg, mul_zero]
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact fun hds => hσ (h.antisymm hds)
  · have h₁ := hd u hu
    have h₂ := hd v hv
    ext z
    have := congrArg (z ∈ ·) huv
    simp only [Finset.mem_union, eq_iff_iff] at this
    constructor <;> intro hz
    · exact (this.1 (Or.inr hz)).resolve_left fun hs => Finset.disjoint_left.1 h₁ hs hz
    · exact (this.2 (Or.inr hz)).resolve_left fun hs => Finset.disjoint_left.1 h₂ hs hz

/-- **The value of a simplicial complex.**  Finite point sets, closed under nonempty parts, whose
hulls meet in the hull of their common points: the union of the hulls has as value the
alternating number of the sets. -/
theorem hasEulerValue_simplices [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [DecidableEq E]
    (K : Finset (Finset E)) (hne : ∅ ∉ K)
    (hdown : ∀ c ∈ K, ∀ d ⊆ c, d ≠ ∅ → d ∈ K)
    (hinter : ∀ c ∈ K, ∀ d ∈ K,
      convexHull ℝ (c : Set E) ∩ convexHull ℝ (d : Set E) ⊆ convexHull ℝ ((c ∩ d : Finset E) : Set E)) :
    HasEulerValue (⋃ c ∈ K, convexHull ℝ (c : Set E)) (∑ c ∈ K, (-1 : ℤ) ^ (c.card + 1)) := by
  classical
  refine ⟨{c // c ∈ K}, inferInstance, fun c => convexHull ℝ (c.1 : Set E),
    fun c => ∑ d ∈ K.filter (c.1 ⊆ ·), (-1 : ℤ) ^ (d.card + c.1.card), fun c => ?_, fun x => ?_, ?_⟩
  · refine ⟨convex_convexHull ℝ _, c.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ), ?_⟩
    have h0 : c.1 ≠ ∅ := fun h => hne (by rw [← h]; exact c.2)
    obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.2 h0
    exact ⟨z, subset_convexHull ℝ _ hz⟩
  · set X := K.filter fun c : Finset E => x ∈ convexHull ℝ (c : Set E) with hX
    have hsum : ∑ c ∈ Finset.univ.filter (fun c : {c // c ∈ K} => x ∈ convexHull ℝ (c.1 : Set E)),
        (∑ d ∈ K.filter (c.1 ⊆ ·), (-1 : ℤ) ^ (d.card + c.1.card)) =
        ∑ c ∈ X, ∑ d ∈ K.filter (c ⊆ ·), (-1 : ℤ) ^ (d.card + c.card) :=
      Finset.sum_bij (fun c _ => c.1) (fun c hc => by
        simpa [hX] using Finset.mem_filter.1 hc |>.2) (fun a _ b _ h => Subtype.ext h)
        (fun c hc => ⟨⟨c, (Finset.mem_filter.1 hc).1⟩, by simpa using (Finset.mem_filter.1 hc).2,
          rfl⟩) fun _ _ => rfl
    refine hsum.trans ?_
    by_cases hne' : X.Nonempty
    · obtain ⟨σ, hσX, hmin⟩ := X.exists_min_image Finset.card hne'
      obtain ⟨hσK, hσx⟩ := Finset.mem_filter.1 hσX
      have hle : ∀ c ∈ X, σ ⊆ c := fun c hc => by
        obtain ⟨hcK, hcx⟩ := Finset.mem_filter.1 hc
        have hx := hinter σ hσK c hcK ⟨hσx, hcx⟩
        have hmem : σ ∩ c ∈ X := Finset.mem_filter.2 ⟨hdown σ hσK _ Finset.inter_subset_left
          fun h0 => by simp [h0] at hx, hx⟩
        exact Finset.inter_eq_left.1
          (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hmin _ hmem))
      have heq : X = K.filter (σ ⊆ ·) := Finset.ext fun c =>
        ⟨fun hc => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hc).1, hle c hc⟩,
          fun hc => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hc).1,
            convexHull_mono (Finset.coe_subset.2 (Finset.mem_filter.1 hc).2) hσx⟩⟩
      rw [if_pos (mem_iUnion₂.2 ⟨σ, hσK, hσx⟩), heq,
        Finset.sum_comm' (s' := fun d => d.powerset.filter (σ ⊆ ·)) (t' := K.filter (σ ⊆ ·))
          fun c d => ?_]
      · rw [Finset.sum_congr rfl fun d hd => sum_between (Finset.mem_filter.1 hd).2,
          Finset.sum_eq_single σ (fun d _ hd => if_neg (Ne.symm hd))
            (fun h => absurd (Finset.mem_filter.2 ⟨hσK, subset_rfl⟩) h), if_pos rfl]
      · simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun ⟨⟨_, hs⟩, hd, hcd⟩ => ⟨⟨hcd, hs⟩, hd, hs.trans hcd⟩,
          fun ⟨⟨hcd, hs⟩, hd, _⟩ => ⟨⟨hdown d hd c hcd fun h0 => hne
            (by rw [h0, Finset.subset_empty] at hs; exact hs ▸ hσK), hs⟩, hd, hcd⟩⟩
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne', Finset.sum_empty, if_neg]
      simp only [mem_iUnion, not_exists]
      exact fun c hc hx => hne' ⟨c, Finset.mem_filter.2 ⟨hc, hx⟩⟩
  · rw [Finset.sum_coe_sort K fun c => ∑ d ∈ K.filter (c ⊆ ·), (-1 : ℤ) ^ (d.card + c.card),
      Finset.sum_comm' (s' := fun d => d.powerset.erase ∅) (t' := K) fun c d => ?_]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hpow := sum_between (Finset.empty_subset d)
      simp only [Finset.empty_subset, Finset.filter_true] at hpow
      rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset d),
        if_neg (fun h => hne (by rw [h]; exact hd))] at hpow
      rw [Finset.card_empty, add_zero] at hpow
      rw [pow_succ]
      linarith
    · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]
      exact ⟨fun ⟨hc, hd, hcd⟩ => ⟨⟨fun h => hne (h ▸ hc), hcd⟩, hd⟩,
        fun ⟨⟨hc, hcd⟩, hd⟩ => ⟨hdown d hd c hcd hc, hd, hcd⟩⟩

open GlFoam GlFoam.Triangulation in
/-- **The value of triangles in space.**  Triangles in general position that meet in common faces
have as value their Euler characteristic. -/
theorem hasEulerValue_triangles {T : ℕ} (vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ)
    (hinj : Function.Injective fun t => Finset.univ.image (vertex t))
    (haff : ∀ t, AffineIndependent ℝ (vertex t))
    (hmeet : ∀ t t', convexHull ℝ (range (vertex t)) ∩ convexHull ℝ (range (vertex t')) ⊆
      convexHull ℝ (range (vertex t) ∩ range (vertex t')))
    (A : Finset (Fin T)) :
    HasEulerValue (⋃ t ∈ A, convexHull ℝ (range (vertex t))) (eulerChar vertex A) := by
  classical
  set tri : Fin T → Finset ((ℝ × ℝ) × ℝ) := fun t => Finset.univ.image (vertex t) with htri
  have hcoe : ∀ t, (tri t : Set ((ℝ × ℝ) × ℝ)) = range (vertex t) := fun t => by simp [htri]
  have hcard : ∀ t, (tri t).card = 3 := fun t => by
    rw [htri, Finset.card_image_of_injective _ (haff t).injective, Finset.card_univ,
      Fintype.card_fin]
  have hface : ∀ t (c d : Finset ((ℝ × ℝ) × ℝ)), c ⊆ tri t → d ⊆ tri t →
      convexHull ℝ (c : Set ((ℝ × ℝ) × ℝ)) ∩ convexHull ℝ (d : Set _) ⊆
        convexHull ℝ ((c ∩ d : Finset _) : Set _) := fun t c d hc hd => by
    have hs : AffineIndependent ℝ (Subtype.val : {x // x ∈ tri t} → (ℝ × ℝ) × ℝ) :=
      (haff t).range.mono (s := (tri t : Set ((ℝ × ℝ) × ℝ))) (hcoe t).subset
    rw [← AffineIndependent.convexHull_inter (s := tri t) hs hc hd, Finset.coe_inter]
  set K := (A.biUnion fun t => (tri t).powerset).erase ∅ with hK
  have hmem : ∀ c, c ∈ K ↔ c ≠ ∅ ∧ ∃ t ∈ A, c ⊆ tri t := fun c => by simp [hK]
  have h := hasEulerValue_simplices K (by simp [hK])
    (fun c hc d hdc hd => (hmem d).2 ⟨hd, ((hmem c).1 hc).2.imp fun t h => ⟨h.1, hdc.trans h.2⟩⟩)
    fun c hc d hd x hx => by
      obtain ⟨-, t, -, hct⟩ := (hmem c).1 hc
      obtain ⟨-, t', -, hdt⟩ := (hmem d).1 hd
      have hcommon : x ∈ convexHull ℝ ((tri t ∩ tri t' : Finset _) : Set _) := by
        rw [Finset.coe_inter, hcoe, hcoe]
        exact hmeet t t' ⟨convexHull_mono (hcoe t ▸ Finset.coe_subset.2 hct) hx.1,
          convexHull_mono (hcoe t' ▸ Finset.coe_subset.2 hdt) hx.2⟩
      have h₁ := hface t c _ hct Finset.inter_subset_left ⟨hx.1, hcommon⟩
      have h₂ := hface t' (c ∩ (tri t ∩ tri t')) d
        (Finset.inter_subset_right.trans Finset.inter_subset_right) hdt ⟨h₁, hx.2⟩
      exact convexHull_mono (Finset.coe_subset.2
        (Finset.inter_subset_inter_right Finset.inter_subset_left)) h₂
  have hset : (⋃ c ∈ K, convexHull ℝ (c : Set ((ℝ × ℝ) × ℝ))) =
      ⋃ t ∈ A, convexHull ℝ (range (vertex t)) := by
    refine subset_antisymm (iUnion₂_subset fun c hc => ?_) (iUnion₂_subset fun t ht => ?_)
    · obtain ⟨-, t, ht, hct⟩ := (hmem c).1 hc
      exact (convexHull_mono (hcoe t ▸ Finset.coe_subset.2 hct)).trans
        (subset_biUnion_of_mem (u := fun t => convexHull ℝ (range (vertex t))) ht)
    · rw [← hcoe]
      refine subset_iUnion₂_of_subset (tri t) ((hmem _).2 ⟨fun h0 => ?_, t, ht, subset_rfl⟩)
        subset_rfl
      simpa [h0] using hcard t
  rw [hset] at h
  convert h using 1
  have hpts : ∀ t, tri t = {vertex t 0, vertex t 1, vertex t 2} := fun t => by
    ext v; simp [htri, Fin.exists_fin_succ, eq_comm]
  have e₁ : (K.filter fun c => c.card = 1) =
      ((A ×ˢ Finset.univ).image fun s => tail vertex s).image fun v => {v} := by
    ext c
    simp only [Finset.mem_filter, hmem, Finset.card_eq_one, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, and_true]
    constructor
    · rintro ⟨⟨-, t, ht, hc⟩, v, rfl⟩
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (Finset.singleton_subset_iff.1 hc)
      exact ⟨v, ⟨(t, k), ht, hk⟩, rfl⟩
    · rintro ⟨v, ⟨⟨t, k⟩, ht, rfl⟩, rfl⟩
      exact ⟨⟨Finset.singleton_ne_empty _, t, ht,
        Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩, _, rfl⟩
  have e₂ : (K.filter fun c => c.card = 2) =
      ((A ×ˢ Finset.univ).image fun s => edge vertex s).image Sym2.toFinset := by
    ext c
    simp only [Finset.mem_filter, hmem, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      and_true]
    constructor
    · rintro ⟨⟨-, t, ht, hc⟩, hc2⟩
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 hc2
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hc (Finset.mem_insert_self _ _))
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (hc (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self v)))
      rcases (show j = i + 1 ∨ i = j + 1 by fin_cases i <;> fin_cases j <;> simp_all) with rfl | rfl
      · exact ⟨_, ⟨(t, i), ht, rfl⟩, by simp [edge, tail, head, Sym2.toFinset_mk_eq]⟩
      · exact ⟨_, ⟨(t, j), ht, rfl⟩,
          by simp [edge, tail, head, Sym2.toFinset_mk_eq, Finset.pair_comm]⟩
    · rintro ⟨_, ⟨⟨t, k⟩, ht, rfl⟩, rfl⟩
      have hne : vertex t k ≠ vertex t (k + 1) := fun e => by simpa using (haff t).injective e
      have e : (edge vertex (t, k)).toFinset = {vertex t k, vertex t (k + 1)} := by
        simp [edge, tail, head, Sym2.toFinset_mk_eq]
      rw [e]
      refine ⟨⟨Finset.insert_ne_empty _ _, t, ht, ?_⟩, Finset.card_pair hne⟩
      intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · rw [Finset.mem_singleton.1 hv]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have e₃ : (K.filter fun c => c.card = 3) = A.image tri := by
    ext c
    simp only [Finset.mem_filter, hmem, Finset.mem_image]
    constructor
    · rintro ⟨⟨-, t, ht, hc⟩, hc3⟩
      exact ⟨t, ht, (Finset.eq_of_subset_of_card_le hc (by rw [hcard, hc3])).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨fun h0 => by simpa [h0] using hcard t, t, ht, subset_rfl⟩, hcard t⟩
  have hbound : ∀ c ∈ K, c.card ∈ ({1, 2, 3} : Finset ℕ) := fun c hc => by
    obtain ⟨h0, t, -, hct⟩ := (hmem c).1 hc
    have h1 := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h0)
    have h3 := (Finset.card_le_card hct).trans_eq (hcard t)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hbound]
  simp only [Finset.sum_insert (show (1 : ℕ) ∉ ({2, 3} : Finset ℕ) by decide),
    Finset.sum_insert (show (2 : ℕ) ∉ ({3} : Finset ℕ) by decide), Finset.sum_singleton]
  have hconst : ∀ n : ℕ, ∑ c ∈ K.filter (fun c => c.card = n), (-1 : ℤ) ^ (c.card + 1) =
      (-1) ^ (n + 1) * (K.filter fun c => c.card = n).card := fun n => by
    rw [Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.1 hc).2], Finset.sum_const,
      nsmul_eq_mul, mul_comm]
  rw [hconst, hconst, hconst, e₁, e₂, e₃,
    Finset.card_image_of_injective _ Finset.singleton_injective,
    Finset.card_image_of_injective _ fun z z' e => Sym2.ext fun v => by
      rw [← Sym2.mem_toFinset, e, Sym2.mem_toFinset],
    Finset.card_image_of_injective _ hinj]
  unfold eulerChar
  ring

end FloerLinks.OneLine
