/-
Nudged foams still lie in space.
-/
import Canon.LinkPoly.FoamEvaluation.Embedded
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Nudged foams

A finite triangulation lies in space for all places of its vertices near places for which it lies
in space: the triangles stay non-degenerate, two of them gain no new common points, and the
strict orders at the bindings stay.  The point is that a new common point gives an affine
relation between the vertices with signs, and the normalised ones form a compact set.

* `FloerLinks.MorseFlat.eventually_inter_subset`: two nudged triangles meet in a common face.
* `FloerLinks.MorseFlat.eventually_isEmbedded`: nudged foams lie in space.
-/

open GlFoam GlFoam.Triangulation Filter Topology Set

noncomputable section

namespace FloerLinks.MorseFlat

variable {α E : Type} [DecidableEq α] [NormedAddCommGroup E] [NormedSpace ℝ E] {p : α → E}
  {v v' : Fin 3 → α}

/-- Combinations of points at the places. -/
theorem exists_weights {S : Finset α} {x : E} (hx : x ∈ convexHull ℝ (p '' S)) :
    ∃ a : α → ℝ, (∀ y, 0 ≤ a y) ∧ (∀ y ∉ S, a y = 0) ∧ ∑ y ∈ S, a y = 1 ∧
      ∑ y ∈ S, a y • p y = x := by
  refine convexHull_min (t := {x | ∃ a : α → ℝ, (∀ y, 0 ≤ a y) ∧ (∀ y ∉ S, a y = 0) ∧
    ∑ y ∈ S, a y = 1 ∧ ∑ y ∈ S, a y • p y = x}) ?_ ?_ hx
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨Pi.single y 1, fun z => ?_, fun z hz => ?_, Finset.sum_pi_single' y 1 S |>.trans
      (if_pos hy), ?_⟩
    · rcases eq_or_ne z y with rfl | h <;> simp [*]
    · exact Pi.single_eq_of_ne (fun h => hz (by rwa [h])) 1
    · rw [Finset.sum_eq_single y (fun z _ hz => by simp [hz]) (fun h => absurd hy h)]
      simp
  · rintro _ ⟨a, a0, aS, a1, rfl⟩ _ ⟨b, b0, bS, b1, rfl⟩ μ ν hμ hν hμν
    refine ⟨fun y => μ * a y + ν * b y, fun y => ?_, fun y hy => by simp [aS y hy, bS y hy], ?_, ?_⟩
    · nlinarith [a0 y, b0 y, mul_nonneg hμ (a0 y), mul_nonneg hν (b0 y)]
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, a1, b1, hμν]
    · simp [add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]

/-- Weights on the vertices of a non-degenerate triangle are determined by their point. -/
theorem weights_eq (hv : AffineIndependent ℝ (p ∘ v)) {a b : α → ℝ}
    (h₁ : ∑ y ∈ Finset.univ.image v, a y = ∑ y ∈ Finset.univ.image v, b y)
    (h₂ : ∑ y ∈ Finset.univ.image v, a y • p y = ∑ y ∈ Finset.univ.image v, b y • p y) :
    ∀ y ∈ Finset.univ.image v, a y = b y := by
  have hinj : Set.InjOn v (Finset.univ : Finset (Fin 3)) := hv.injective.of_comp.injOn
  rw [Finset.sum_image hinj, Finset.sum_image hinj] at h₁ h₂
  have h := affineIndependent_iff.1 hv Finset.univ (fun i => a (v i) - b (v i))
    (by rw [Finset.sum_sub_distrib, h₁, sub_self])
    (by simp only [Function.comp_apply, sub_smul, Finset.sum_sub_distrib, h₂, sub_self])
  intro y hy
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
  exact sub_eq_zero.1 (h i (Finset.mem_univ i))

/-- The vertices of two triangles. -/
abbrev pairPoints (v v' : Fin 3 → α) : Finset α := Finset.univ.image v ∪ Finset.univ.image v'

/-- The normalised relations with signs between the vertices of two triangles. -/
def relations (v v' : Fin 3 → α) : Set (pairPoints v v' → ℝ) :=
  Metric.sphere 0 1 ∩ ({d | ∀ y : pairPoints v v', (y : α) ∉ Finset.univ.image v' → 0 ≤ d y} ∩
    {d | ∀ y : pairPoints v v', (y : α) ∉ Finset.univ.image v → d y ≤ 0} ∩ {d | ∑ y, d y = 0})

theorem isCompact_relations (v v' : Fin 3 → α) : IsCompact (relations v v') := by
  refine (isCompact_sphere _ _).inter_right (((?_ : IsClosed _).inter ?_).inter
    (isClosed_eq (continuous_finsetSum _ fun y _ => continuous_apply y) continuous_const)) <;>
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)

/-- Non-degenerate triangles that meet in a common face have no relation with signs. -/
theorem sum_relation_ne_zero (hv : AffineIndependent ℝ (p ∘ v))
    (hv' : AffineIndependent ℝ (p ∘ v'))
    (hvv : convexHull ℝ (range (p ∘ v)) ∩ convexHull ℝ (range (p ∘ v')) ⊆
      convexHull ℝ (p '' (range v ∩ range v')))
    {d} (hd : d ∈ relations v v') : ∑ y, d y • p y ≠ 0 := by
  classical
  intro hsum
  obtain ⟨hnorm, ⟨hpos, hneg⟩, hzero⟩ := hd
  set s := Finset.univ.image v
  set s' := Finset.univ.image v'
  have hl : s ⊆ s ∪ s' := Finset.subset_union_left
  have hr : s' ⊆ s ∪ s' := Finset.subset_union_right
  let D : α → ℝ := fun y => if hy : y ∈ s ∪ s' then d ⟨y, hy⟩ else 0
  have hD : ∀ y : (s ∪ s' : Finset α), D y = d y := fun y => dif_pos y.2
  have hpos' : ∀ y ∉ s', 0 ≤ D y := fun y hy => by
    show 0 ≤ dite _ _ _
    split_ifs with h
    exacts [hpos ⟨y, h⟩ hy, le_rfl]
  have hneg' : ∀ y ∉ s, D y ≤ 0 := fun y hy => by
    show dite _ _ _ ≤ 0
    split_ifs with h
    exacts [hneg ⟨y, h⟩ hy, le_rfl]
  have hs1 : ∑ y ∈ s ∪ s', D y = 0 := by
    rw [← Finset.sum_coe_sort]; simpa only [hD, mem_ofPred_eq] using hzero
  have hs2 : ∑ y ∈ s ∪ s', D y • p y = 0 := by
    rw [← Finset.sum_coe_sort]; simpa only [hD] using hsum
  set P : α → ℝ := fun y => max (D y) 0 with hP
  set M : α → ℝ := fun y => max (-D y) 0 with hM
  have hPM : ∀ y, D y = P y - M y := fun y => by
    rcases le_total (D y) 0 with h | h <;> simp [hP, hM, h]
  have hPs : ∀ y ∉ s, P y = 0 := fun y hy => max_eq_right (hneg' y hy)
  have hMs : ∀ y ∉ s', M y = 0 := fun y hy => max_eq_right (neg_nonpos.2 (hpos' y hy))
  have e₁ : ∑ y ∈ s, P y = ∑ y ∈ s', M y := by
    rw [Finset.sum_subset hl (fun y _ hy => hPs y hy),
      Finset.sum_subset hr (fun y _ hy => hMs y hy), ← sub_eq_zero,
      ← Finset.sum_sub_distrib]
    simpa only [← hPM] using hs1
  have e₂ : ∑ y ∈ s, P y • p y = ∑ y ∈ s', M y • p y := by
    rw [Finset.sum_subset hl (fun y _ hy => by rw [hPs y hy, zero_smul]),
      Finset.sum_subset hr (fun y _ hy => by rw [hMs y hy, zero_smul]),
      ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simpa only [← sub_smul, ← hPM] using hs2
  have hP0 : ∀ y, 0 ≤ P y := fun y => le_max_right _ _
  have hM0 : ∀ y, 0 ≤ M y := fun y => le_max_right _ _
  have hall : (∀ y, D y = 0) → False := fun h => by
    have hd0 : d = 0 := funext fun y => by rw [← hD, h]; rfl
    simp [hd0] at hnorm
  have hcommon : ∀ y ∈ s ∪ s', D y ≠ 0 → y ∈ s ∧ y ∈ s' := by
    rcases (Finset.sum_nonneg fun y _ => hP0 y : 0 ≤ ∑ y ∈ s, P y).eq_or_lt with h | h
    · refine absurd (fun y => ?_) hall
      have hPy : P y = 0 := (em (y ∈ s)).elim
        (fun hy => (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hP0 y).1 h.symm y hy) (hPs y)
      have hMy : M y = 0 := (em (y ∈ s')).elim
        (fun hy => (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hM0 y).1 (e₁.symm.trans h.symm)
          y hy) (hMs y)
      rw [hPM, hPy, hMy, sub_zero]
    set S := ∑ y ∈ s, P y
    set x := ∑ y ∈ s, (P y / S) • p y
    have hdiv : ∀ (u : Finset α) (R : α → ℝ), ∑ y ∈ u, R y / S = (∑ y ∈ u, R y) / S := fun u R => by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
    have hx' : x = ∑ y ∈ s', (M y / S) • p y := by
      simp only [x, div_eq_inv_mul, mul_smul, ← Finset.smul_sum, e₂]
    have hmem : x ∈ convexHull ℝ (range (p ∘ v)) ∩ convexHull ℝ (range (p ∘ v')) := by
      refine ⟨(convex_convexHull ℝ _).sum_mem (fun y _ => div_nonneg (hP0 y) h.le)
        (by rw [hdiv, div_self h.ne']) fun y hy => ?_,
        hx' ▸ (convex_convexHull ℝ _).sum_mem (fun y _ => div_nonneg (hM0 y) h.le)
        (by rw [hdiv, ← e₁, div_self h.ne']) fun y hy => ?_⟩ <;>
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
        exact subset_convexHull ℝ _ ⟨i, rfl⟩
    obtain ⟨c, -, hc, hc1, hcx⟩ := exists_weights (S := s ∩ s')
      (by simpa [s, s', Finset.coe_inter] using hvv hmem)
    have key : ∀ (w : Fin 3 → α), AffineIndependent ℝ (p ∘ w) →
        s ∩ s' ⊆ Finset.univ.image w → ∀ R : α → ℝ, ∑ y ∈ Finset.univ.image w, R y = S →
        ∑ y ∈ Finset.univ.image w, (R y / S) • p y = x → ∀ y ∈ Finset.univ.image w,
        y ∉ s ∩ s' → R y = 0 := by
      intro w hw hsub R hR hRx y hy hn
      have := weights_eq hw (a := fun y => R y / S) (b := c)
        (by rw [hdiv, hR, div_self h.ne', ← Finset.sum_subset hsub fun y _ => hc y, hc1])
        (by rw [hRx, ← Finset.sum_subset hsub fun y _ hy => by rw [hc y hy, zero_smul], hcx]) y hy
      simpa [hc y hn, h.ne'] using this
    intro y hy hne
    by_contra hn
    rw [← Finset.mem_inter] at hn
    refine hne ?_
    have hPy : P y = 0 := (em (y ∈ s)).elim
      (fun hy => key v hv Finset.inter_subset_left P rfl rfl y hy hn) (hPs y)
    have hMy : M y = 0 := (em (y ∈ s')).elim
      (fun hy => key v' hv' Finset.inter_subset_right M e₁.symm hx'.symm y hy hn) (hMs y)
    rw [hPM, hPy, hMy, sub_zero]
  refine hall fun y => ?_
  by_cases hy : y ∈ s
  · refine weights_eq hv (a := D) (b := 0) ?_ ?_ y hy <;>
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
    · rw [Finset.sum_subset hl fun y hy hn =>
        by_contra fun h => hn (hcommon y hy h).1, hs1]
    · rw [Finset.sum_subset hl fun y hy hn => by
        rw [by_contra fun h => hn (hcommon y hy h).1, zero_smul], hs2]
  · by_cases hy' : y ∈ s'
    · exact by_contra fun h => hy (hcommon y (Finset.mem_union_right _ hy') h).1
    · exact dif_neg (by simp [hy, hy'])

variable {ι : Type} {l : Filter ι} {φ : ι → α → E}

/-- **Two nudged triangles meet only in a common face.** -/
theorem eventually_inter_subset (hv : AffineIndependent ℝ (p ∘ v))
    (hv' : AffineIndependent ℝ (p ∘ v'))
    (hvv : convexHull ℝ (range (p ∘ v)) ∩ convexHull ℝ (range (p ∘ v')) ⊆
      convexHull ℝ (p '' (range v ∩ range v')))
    (hφ : ∀ y ∈ range v ∪ range v', Tendsto (fun i => φ i y) l (𝓝 (p y))) :
    ∀ᶠ i in l, convexHull ℝ (range (φ i ∘ v)) ∩ convexHull ℝ (range (φ i ∘ v')) ⊆
      convexHull ℝ (φ i '' (range v ∩ range v')) := by
  classical
  set s := Finset.univ.image v
  set s' := Finset.univ.image v'
  have hl : s ⊆ s ∪ s' := Finset.subset_union_left
  have hr : s' ⊆ s ∪ s' := Finset.subset_union_right
  have ht : Tendsto (fun i (y : (s ∪ s' : Finset α)) => φ i y) l (𝓝 fun y => p y) :=
    tendsto_pi_nhds.2 fun y => hφ y <| (Finset.mem_union.1 y.2).imp
      (fun h => by simpa [s] using h) fun h => by simpa [s'] using h
  have hev := ht.eventually ((isCompact_relations v v').eventually_forall_of_forall_eventually
    (P := fun q d => ∑ y, d y • q y ≠ 0) fun d hd =>
      (isOpen_ne_fun (f := fun z : (pairPoints v v' → E) × (pairPoints v v' → ℝ) =>
        ∑ y, z.2 y • z.1 y) (g := fun _ => 0) (by fun_prop) continuous_const).mem_nhds
        (sum_relation_ne_zero hv hv' hvv hd))
  filter_upwards [hev] with i hi
  rintro x ⟨hx, hx'⟩
  obtain ⟨a, a0, aS, a1, ax⟩ := exists_weights (S := s) (p := φ i) (x := x)
    (by simpa [s, ← range_comp] using hx)
  obtain ⟨b, b0, bS, b1, bx⟩ := exists_weights (S := s') (p := φ i) (x := x)
    (by simpa [s', ← range_comp] using hx')
  by_cases heq : ∀ y ∈ s ∪ s', a y = b y
  · rw [← ax]
    have hsub : ∀ y ∈ s, y ∉ s ∩ s' → a y = 0 := fun y hy hn => by
      rw [heq y (Finset.mem_union_left _ hy)]
      exact bS y fun h => hn (Finset.mem_inter.2 ⟨hy, h⟩)
    rw [← Finset.sum_subset Finset.inter_subset_left fun y hy hn => by
      rw [hsub y hy hn, zero_smul]]
    refine (convex_convexHull ℝ _).sum_mem (fun y _ => a0 y)
      (by rw [Finset.sum_subset Finset.inter_subset_left hsub, a1]) fun y hy =>
      subset_convexHull ℝ _ ⟨y, by simpa [s, s'] using hy, rfl⟩
  exfalso
  set d : (s ∪ s' : Finset α) → ℝ := fun y => a y - b y with hd
  have hne : d ≠ 0 := fun h => heq fun y hy => sub_eq_zero.1 (congrFun h ⟨y, hy⟩)
  refine hi (‖d‖⁻¹ • d) ⟨by simp [norm_smul, norm_ne_zero_iff.2 hne],
    ⟨fun y hy => ?_, fun y hy => ?_⟩, ?_⟩ ?_
  · exact mul_nonneg (by positivity) (by simpa [hd, bS _ hy] using a0 _)
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by simpa [hd, aS _ hy] using b0 _)
  · show ∑ y, ‖d‖⁻¹ * d y = 0
    rw [← Finset.mul_sum, hd, Finset.sum_coe_sort (s ∪ s') fun y => a y - b y,
      Finset.sum_sub_distrib, ← Finset.sum_subset hl fun y _ => aS y,
      ← Finset.sum_subset hr fun y _ => bS y, a1, b1, sub_self, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hd, sub_smul]
    rw [Finset.sum_coe_sort (s ∪ s') fun y => a y • φ i y - b y • φ i y,
      Finset.sum_sub_distrib,
      ← Finset.sum_subset hl fun y _ h => by rw [aS y h, zero_smul],
      ← Finset.sum_subset hr fun y _ h => by rw [bS y h, zero_smul],
      ax, bx, sub_self, smul_zero]

/-- **Nudged foams lie in space.** -/
theorem eventually_isEmbedded {F : Foam α} {place : α → (ℝ × ℝ) × ℝ}
    (h : F.IsEmbedded place) {φ : ι → α → (ℝ × ℝ) × ℝ}
    (hφ : ∀ y ∈ points F.vertex, Tendsto (fun i => φ i y) l (𝓝 (place y))) :
    ∀ᶠ i in l, F.IsEmbedded (φ i) := by
  obtain ⟨hinj, haff, hinter, hturn⟩ := h
  have mem : ∀ t k, F.vertex t k ∈ points F.vertex := fun t k =>
    Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩
  have hpair : ∀ᶠ i in l, ∀ q ∈ points F.vertex ×ˢ points F.vertex,
      φ i q.1 = φ i q.2 → q.1 = q.2 := by
    refine (eventually_all_finset _).2 fun q hq => ?_
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hq
    rcases eq_or_ne q.1 q.2 with e | e
    · exact .of_forall fun _ _ => e
    filter_upwards [((hφ _ h₁).prodMk_nhds (hφ _ h₂)).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (hinj.ne h₁ h₂ e))] with i hi e'
    exact absurd e' hi
  have haff' : ∀ᶠ i in l, ∀ t, AffineIndependent ℝ (φ i ∘ F.vertex t) := eventually_all.2 fun t =>
    (tendsto_pi_nhds.2 fun k => hφ _ (mem t k)).eventually
      (isOpen_setOfPred_affineIndependent.mem_nhds (haff t))
  have hinter' : ∀ᶠ i in l, ∀ t t', convexHull ℝ (range (φ i ∘ F.vertex t)) ∩
      convexHull ℝ (range (φ i ∘ F.vertex t')) ⊆
      convexHull ℝ (φ i '' (range (F.vertex t) ∩ range (F.vertex t'))) :=
    eventually_all.2 fun t => eventually_all.2 fun t' =>
      eventually_inter_subset (haff t) (haff t') (hinter t t') (by
        rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩) <;> exact hφ _ (mem _ k))
  have hdet : Continuous fun x : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × ℝ) =>
      det3 x.1 x.2.1 x.2.2 := by unfold det3; fun_prop
  have hturn' : ∀ᶠ i in l, ∀ s, IsThick F.vertex F.prev s →
      LeftHandOrder (φ i (tail F.vertex s) - φ i (head F.vertex s))
        (φ i (F.vertex s.1 (s.2 + 2)) - φ i (head F.vertex s))
        (φ i (F.vertex (F.prev (F.prev s)).1 ((F.prev (F.prev s)).2 + 2)) - φ i (head F.vertex s))
        (φ i (F.vertex (F.prev s).1 ((F.prev s).2 + 2)) - φ i (head F.vertex s)) := by
    refine eventually_all.2 fun s => ?_
    by_cases hs : IsThick F.vertex F.prev s
    · have hd : ∀ a b c d : α, a ∈ points F.vertex → b ∈ points F.vertex → c ∈ points F.vertex →
          d ∈ points F.vertex → 0 < det3 (place a - place d) (place b - place d) (place c - place d)
          → ∀ᶠ i in l, 0 < det3 (φ i a - φ i d) (φ i b - φ i d) (φ i c - φ i d) :=
        fun a b c d ha hb hc hd hpos => ((hdet.tendsto _).comp
          (((hφ a ha).sub (hφ d hd)).prodMk_nhds
            (((hφ b hb).sub (hφ d hd)).prodMk_nhds ((hφ c hc).sub (hφ d hd))))).eventually
              (eventually_gt_nhds hpos)
      rcases hturn s hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · filter_upwards [hd _ _ _ _ (mem _ _) (mem _ _) (mem _ _) (mem _ _) h₁,
          hd _ _ _ _ (mem _ _) (mem _ _) (mem _ _) (mem _ _) h₂] with i e₁ e₂ _
        exact .inl ⟨e₁, e₂⟩
      · filter_upwards [hd _ _ _ _ (mem _ _) (mem _ _) (mem _ _) (mem _ _) h₁,
          hd _ _ _ _ (mem _ _) (mem _ _) (mem _ _) (mem _ _) h₂] with i e₁ e₂ _
        exact .inr (.inl ⟨e₁, e₂⟩)
      · filter_upwards [hd _ _ _ _ (mem _ _) (mem _ _) (mem _ _) (mem _ _) h₁,
          hd _ _ _ _ (mem _ _) (mem _ _) (mem _ _) (mem _ _) h₂] with i e₁ e₂ _
        exact .inr (.inr ⟨e₁, e₂⟩)
    · exact .of_forall fun _ h => absurd h hs
  filter_upwards [hpair, haff', hinter', hturn'] with i h₁ h₂ h₃ h₄
  exact ⟨fun x hx y hy e => h₁ (x, y) (Finset.mem_product.2 ⟨hx, hy⟩) e, h₂, h₃, h₄⟩

end FloerLinks.MorseFlat

end
