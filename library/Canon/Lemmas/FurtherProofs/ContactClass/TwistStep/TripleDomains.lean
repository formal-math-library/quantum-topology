/-
Domains of three families that cross one another in windows of bands.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.BandDomains
import Canon.Lemmas.FloerAnalysis.HS.TranslateTriangles
import Canon.Lemmas.FloerAnalysis.SURG.TriangleExtension
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.TripleWindow

/-!
# Domains of three families in windows

Let three families cross one another in windows of bands.  A domain of a triangle without negative
coefficients that vanishes at the basepoint and begins at the crossings of the first and the second
family in the windows ends at the crossings of the first and the third there.

A multi-periodic domain that vanishes at the basepoint is zero if it has no negative coefficients
on one fibre before and one after the crossings of every window.

## Main results

* `FurtherProofs.ContactClass.IsTripleWindow.eq_of_isTriangleDomain`: the end of a triangle.
* `FurtherProofs.ContactClass.IsTripleWindow.apply_eq_zero`: multi-periodic domains vanish.
* `FurtherProofs.ContactClass.IsTripleWindow.isAdmissible`: the diagram is admissible.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.HS

namespace FurtherProofs.ContactClass

/-- An angle that counts in a window lies in it, up to full turns. -/
theorem exists_mem_Ico_of_windowCount {θ₁ θ₂ x : ℝ} (h : θ₁ ≤ θ₂)
    (hx : windowCount θ₁ θ₂ x ≠ 0) : ∃ y ∈ Ico θ₁ θ₂, Circle.exp y = Circle.exp x := by
  set y := toIcoMod Real.two_pi_pos θ₁ x with hy
  have he : Circle.exp y = Circle.exp x := by
    rw [hy, toIcoMod, Circle.exp_eq_exp]
    exact ⟨-toIcoDiv Real.two_pi_pos θ₁ x, by simp [sub_eq_add_neg]⟩
  obtain ⟨h1, h2⟩ := toIcoMod_mem_Ico Real.two_pi_pos θ₁ x
  refine ⟨y, ⟨h1, ?_⟩, he⟩
  by_contra hlt
  exact hx (by rw [← windowCount_eq_of_exp_eq he, windowCount_eq_zero h ⟨not_lt.1 hlt, h2⟩])

namespace IsTripleWindow

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {C : Fin 3 → Fin d → Circle → S} {G : Fin d → ℝ × ℝ → S}
  {w : Fin 3 → Fin d → ℝ → ℝ} {lo hi : ℝ} {τ : Fin 3 → Fin d → ℝ} {z : S}
  (h : IsTripleWindow C G w lo hi τ z) (hC : ∀ i, IsCurveFamily (C i))
include h hC

/-- **The end of a triangle.**  A domain without negative coefficients that vanishes at the
basepoint leads from the crossings of the first two families in the windows to those of the first
and the third. -/
theorem eq_of_isTriangleDomain {y v : SymmetricProductSpace S d} {f : S → ℤ}
    (hf : IsTriangleDomain (C 0) (C 1) (C 2)
      (SymmetricProductSpace.mk fun k => C 0 k (Circle.exp (τ 1 k))) y v f)
    (h0 : ∀ p ∈ (univ \ (circleSet (C 0) ∪ circleSet (C 1))) \ circleSet (C 2), 0 ≤ f p)
    (hz : f z = 0) (hv : v ∈ torus fun k => range (C 2 k)) :
    v = SymmetricProductSpace.mk fun k => C 0 k (Circle.exp (τ 2 k)) := by
  have hU : (⋃ i, circleSet (C i))ᶜ =
      (univ \ (circleSet (C 0) ∪ circleSet (C 1))) \ circleSet (C 2) := by
    ext p
    simp [Fin.forall_fin_succ]
    tauto
  have hreg : ∀ u ∈ (⋃ i, circleSet (C i))ᶜ,
      ∀ v ∈ connectedComponentIn (⋃ i, circleSet (C i))ᶜ u, f v = f u := by
    rw [hU]
    exact hf.const
  obtain ⟨s, t, hs, ht, hj⟩ := hf.lower
  obtain ⟨s₁, t₁, -, -, hj₁⟩ := hf.upper
  obtain ⟨s₂, t₂, -, -, hj₂⟩ := hf.third
  rw [← ht]
  refine congrArg _ (funext fun k => congrArg _ ?_)
  obtain ⟨l1, l2, l3, l4⟩ := h.times k
  obtain ⟨a₀, ha₀⟩ := exists_between l1
  obtain ⟨b₀, hb₀⟩ := exists_between l4
  -- the jumps on a fibre on which the three heights differ
  have hjump : ∀ r ∈ Ioo lo hi, (∀ i j, i ≠ j → w i k r ≠ w j k r) →
      ∀ i : Fin 3, HasJump f (C i k) r (![crossCount r (s k) (t k), crossCount r (s₁ k) (t₁ k),
        crossCount r (s₂ k) (t₂ k)] i) := by
    intro r hr hne i
    have hnot : ∀ i j, i ≠ j → C i k (Circle.exp r) ∉ circleSet (C j) := fun i j hij hm => by
      rw [h.apply_eq i k r hr] at hm
      exact hne i j hij ((h.mem_iff j k r hr _ (h.abs_height_lt i k r hr)).1 hm)
    fin_cases i
    · exact hj k r fun hm => hm.elim (hnot 0 1 (by decide)) (hnot 0 2 (by decide))
    · exact hj₁ k r fun hm => hm.elim (hnot 1 0 (by decide)) (hnot 1 2 (by decide))
    · exact hj₂ k r fun hm => hm.elim (hnot 2 0 (by decide)) (hnot 2 1 (by decide))
  have hpos : ∀ r y, G k (r, y) ∉ ⋃ i, circleSet (C i) → 0 ≤ f (G k (r, y)) := fun r y hm =>
    h0 _ (hU ▸ hm)
  have hlo := (h.before_crossings hC hreg ha₀ (fun y _ => hpos a₀ y) hz
    (hjump a₀ ⟨ha₀.1, by linarith [ha₀.2]⟩ fun i j hij => by
      have := h.before k a₀ ha₀
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith)).1
  have hup := (h.after_crossings hC hreg hb₀ (fun y _ => hpos b₀ y) hz
    (hjump b₀ ⟨(((ha₀.1.le.trans ha₀.2.le).trans l2.le).trans l3.le).trans_lt hb₀.1, hb₀.2⟩ fun i j
        hij => by
      have := h.after k b₀ hb₀
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith)).2.1
  rw [Matrix.cons_val_zero] at hlo hup
  have hwin := crossCount_sub_crossCount a₀ b₀ (s k) (t k)
  rw [windowCount_eq_of_exp_eq (exp_eq_of_mk_eq (hC 0) hs k),
    windowCount_eq_one (sub_lt_iff_lt_add'.1 ((sub_lt_sub hb₀.2 ha₀.1).trans_le h.width))
      ⟨ha₀.2.le.trans l2.le, l3.le.trans_lt hb₀.1⟩] at hwin
  obtain ⟨r, hr, he⟩ := exists_mem_Ico_of_windowCount (θ₁ := a₀) (θ₂ := b₀) (x := t k)
    (ha₀.2.le.trans ((l2.le.trans l3.le).trans hb₀.1.le)) (by omega)
  have hr' : r ∈ Ioo lo hi := ⟨ha₀.1.trans_le hr.1, hr.2.le.trans_lt hb₀.2⟩
  obtain ⟨q, hq, hqv⟩ := hv
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hqv.trans ht.symm)
  have hmem : C 0 k (Circle.exp r) ∈ circleSet (C 2) := by
    rw [he, show C 0 k (Circle.exp (t k)) = q (σ k) from congrFun hσ k]
    exact mem_iUnion.2 ⟨_, hq _⟩
  rw [h.apply_eq 0 k r hr', h.mem_iff 2 k r hr' _ (h.abs_height_lt 0 k r hr')] at hmem
  rw [← he, h.third k r hr' hmem]

end IsTripleWindow

/-- **Multi-periodic domains vanish** if they have no negative coefficients on a fibre before the
crossings and on one after them in every window. -/
theorem IsTripleWindow.apply_eq_zero {N : FarFloer.Based.MultiDiagram 3}
    {G : Fin N.d → ℝ × ℝ → N.Surface} {w : Fin 3 → Fin N.d → ℝ → ℝ} {lo hi : ℝ}
    {τ : Fin 3 → Fin N.d → ℝ} {m : Fin N.k} (h : IsTripleWindow N.curve G w lo hi τ (N.w m))
    {φ : N.Surface → ℤ} (hφ : N.IsMultiPeriodicDomain φ)
    (h0 : ∀ k, ∃ t₀ ∈ Ioo lo (τ 0 k), ∃ t₁ ∈ Ioo (τ 2 k) hi, ∀ t, t = t₀ ∨ t = t₁ →
      ∀ y, |y| < 1 → G k (t, y) ∉ ⋃ i, circleSet (N.curve i) → 0 ≤ φ (G k (t, y))) :
    ∀ p ∉ ⋃ i, circleSet (N.curve i), φ p = 0 := by
  have hC := N.isCurveFamily_curve
  have hcl : ∀ i, IsClosed (⋃ j ∈ {j | j ≠ i}, ⋃ c, range (N.curve j c)) := fun i =>
    (Set.toFinite _).isClosed_biUnion fun j _ => isClosed_iUnion_of_finite fun c =>
      (isCompact_range ((hC j).continuous c)).isClosed
  have hfin : ∀ i, (circleSet (N.curve i) ∩
      ⋃ j ∈ {j | j ≠ i}, ⋃ c, range (N.curve j c)).Finite := fun i => by
    rw [inter_iUnion₂]
    exact (Set.toFinite _).biUnion fun j hj => N.finite_inter (Ne.symm hj)
  choose n hn using fun i k => Surgery.exists_hasJump_of_isSplit (hC i) (hcl i) (hfin i)
    (hφ.isSplit i) k
  have hreg : ∀ u ∈ (⋃ i, circleSet (N.curve i))ᶜ,
      ∀ v ∈ connectedComponentIn (⋃ i, circleSet (N.curve i))ᶜ u, φ v = φ u := by
    have hU : ⋃ i, circleSet (N.curve i) = (⋃ c, range (N.curve 0 c)) ∪
        ⋃ j ∈ {j | j ≠ (0 : Fin 3)}, ⋃ c, range (N.curve j c) := by
      refine Subset.antisymm (iUnion_subset fun i => ?_) (union_subset
        (subset_iUnion (fun i => circleSet (N.curve i)) 0)
        (iUnion₂_subset fun j _ => subset_iUnion (fun i => circleSet (N.curve i)) j))
      rcases eq_or_ne i 0 with rfl | hi
      · exact subset_union_left
      · exact (subset_biUnion_of_mem (u := fun j => circleSet (N.curve j)) hi).trans
          subset_union_right
    rw [hU]
    exact fun u hu v hv => (hφ 0).1 u ⟨mem_univ u, hu⟩ v (by rwa [← compl_eq_univ_sdiff])
  have hz : φ (N.w m) = 0 := (hφ 0).2.1 _ (mem_range_self m)
  -- all jumps vanish
  have hjump : ∀ k, ∀ r ∈ Ioo lo hi, (∀ i j, i ≠ j → w i k r ≠ w j k r) →
      ∀ i, HasJump φ (N.curve i k) r (n i k) := by
    refine fun k r hr hne i => hn i k r fun hm => ?_
    obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 hm
    rw [h.apply_eq i k r hr] at hm
    exact hne i j (Ne.symm hj) ((h.mem_iff j k r hr _ (h.abs_height_lt i k r hr)).1 hm)
  have hzero : ∀ i k, n i k = 0 := fun i k => by
    obtain ⟨t₀, ht₀, t₁, ht₁, hpos⟩ := h0 k
    obtain ⟨l1, l2, l3, l4⟩ := h.times k
    have h₁ := h.before_crossings hC hreg ht₀ (hpos t₀ (Or.inl rfl)) hz
      (hjump k t₀ ⟨ht₀.1, ht₀.2.trans_le (l2.le.trans (l3.le.trans l4.le))⟩ fun i j hij => by
        have := h.before k t₀ ht₀
        fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith)
    have h₂ := h.after_crossings hC hreg ht₁ (hpos t₁ (Or.inr rfl)) hz
      (hjump k t₁ ⟨(l1.le.trans (l2.le.trans l3.le)).trans_lt ht₁.1, ht₁.2⟩ fun i j hij => by
        have := h.after k t₁ ht₁
        fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith)
    have : n 0 k = 0 ∧ n 1 k = 0 ∧ n 2 k = 0 := by omega
    fin_cases i
    exacts [this.1, this.2.1, this.2.2]
  set Z := ⋃ i, circleSet (N.curve i) ∩ ⋃ j ∈ {j | j ≠ i}, ⋃ c, range (N.curve j c)
  have hZ : Z ⊆ ⋃ i, circleSet (N.curve i) := iUnion_mono fun i => inter_subset_left
  have : ConnectedSpace N.Surface := N.isOfType.connectedSpace
  refine fun p hp => eq_zero_of_hasJump_zero hC (finite_iUnion hfin) (fun i i' hne => ?_) hreg
    (fun i k θ hθ => ?_) (y₀ := N.w m) ?_ (fun hm => ?_) hz p
    fun hm => hm.elim hp fun hm => hp (hZ hm)
  · exact subset_iUnion_of_subset i (inter_subset_inter_right _
      (subset_biUnion_of_mem (u := fun j => circleSet (N.curve j)) hne.symm))
  · rw [← hzero i k]
    exact hn i k θ fun hm => hθ (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨k, mem_range_self _⟩, hm⟩)
  · exact fun hm => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact N.w_notMem m i hi
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hZ hm)
    exact N.w_notMem m i hi

/-- The diagram of the three families is admissible. -/
theorem IsTripleWindow.isAdmissible {N : FarFloer.Based.MultiDiagram 3}
    {G : Fin N.d → ℝ × ℝ → N.Surface} {w : Fin 3 → Fin N.d → ℝ → ℝ} {lo hi : ℝ}
    {τ : Fin 3 → Fin N.d → ℝ} {m : Fin N.k} (h : IsTripleWindow N.curve G w lo hi τ (N.w m)) :
    N.IsAdmissible := by
  have hzero : ∀ φ, N.IsMultiPeriodicDomain φ → (∀ p ∉ ⋃ i, circleSet (N.curve i), 0 ≤ φ p) →
      ∀ p ∉ ⋃ i, circleSet (N.curve i), φ p = 0 := fun φ hφ h0 => by
    refine h.apply_eq_zero hφ fun i => ?_
    obtain ⟨t₀, ht₀⟩ := exists_between (h.times i).1
    obtain ⟨t₁, ht₁⟩ := exists_between (h.times i).2.2.2
    exact ⟨t₀, ht₀, t₁, ht₁, fun t _ y _ hm => h0 _ hm⟩
  rintro φ hφ ⟨p, hp, hne⟩
  constructor
  · by_contra! hle
    exact hne (neg_eq_zero.1 (hzero _ hφ.neg (fun q hq => neg_nonneg.2 (hle q hq)) p hp))
  · by_contra! hge
    exact hne (hzero φ hφ hge p hp)

end FurtherProofs.ContactClass
