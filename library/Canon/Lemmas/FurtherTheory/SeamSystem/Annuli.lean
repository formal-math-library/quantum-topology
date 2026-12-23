/-
The ends of a punctured surface cut along disjoint curves.
-/
import Canon.Lemmas.FurtherTheory.SeamSystem.Ends

/-!
# Ends of a cut surface

Cut a punctured surface along finitely many disjoint simple closed curves.  The ends of the rest
are half-open annuli, two at each curve, the halves of a collar, and one at each puncture.

## Main results

* `FurtherTheory.SeamSystem.exists_ends`
-/

open Set Topology Metric Surface Function

noncomputable section

namespace FurtherTheory.SeamSystem

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {g : ℕ} {κ : Type*} [Finite κ]

/-- **The ends.** -/
theorem exists_ends (hX : IsOfType X g 0 0) {ι : S → X} (hι : IsOpenEmbedding ι)
    (hfin : (range ι)ᶜ.Finite) {c : κ → C(Circle, S)} (hc : ∀ i, IsEmbedding (c i))
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) :
    ∃ (a : κ → Circle × ℝ → S) (k : (κ × ℤˣ) ⊕ ↥((range ι)ᶜ) → Circle × ℝ → S),
      (∀ i, IsOpenEmbedding (a i)) ∧ (Pairwise fun i j => Disjoint (range (a i)) (range (a j))) ∧
      (∀ i z, a i (z, 0) = c i z) ∧
      (∀ i (ε : ℤˣ) q, k (Sum.inl (i, ε)) q = a i (q.1, (ε : ℤ) * q.2)) ∧
      (∀ j, ContinuousOn (k j) (univ ×ˢ Ioo 0 1)) ∧ (∀ j, InjOn (k j) (univ ×ˢ Ioo 0 1)) ∧
      (∀ j, MapsTo (k j) (univ ×ˢ Ioo 0 1) (⋃ i, range (c i))ᶜ) ∧
      (Pairwise fun i j => Disjoint (k i '' (univ ×ˢ Ioo 0 1)) (k j '' (univ ×ˢ Ioo 0 1))) ∧
      (∀ j, ∀ L ⊆ (⋃ i, range (c i))ᶜ, IsCompact L →
        ∃ δ > 0, ∀ z : Circle, ∀ t ∈ Ioo 0 δ, t < 1 → k j (z, t) ∉ L) ∧
      ∀ δ ∈ Ioc (0 : ℝ) 1,
        IsCompact ((⋃ i, range (c i))ᶜ \ ⋃ j, k j '' (univ ×ˢ Ioo 0 δ)) := by
  classical
  obtain ⟨Ψ⟩ := nonempty_homeomorph_curve hX
  have : T2Space X := Ψ.symm.t2Space
  have : CompactSpace X := Ψ.symm.compactSpace
  have : T2Space S := hι.isEmbedding.t2Space
  obtain ⟨a', D, ha', hD, had, hDd, haD, ha0, hD0⟩ := exists_collars hX (γ := fun i => ι ∘ c i)
    (fun i => hι.isEmbedding.comp (hc i)) (fun i j hij => by
      simp only [range_comp]
      exact disjoint_image_of_injective hι.injective (hd hij)) (Q := (range ι)ᶜ) hfin
    (fun i => disjoint_compl_right.mono_left (range_comp_subset_range _ _))
  -- the collars and the punctured discs lie in the punctured surface
  have haι : ∀ i p, a' i p ∈ range ι := fun i p => by_contra fun h =>
    disjoint_left.1 (haD i ⟨_, h⟩) (mem_range_self p) ⟨0, hD0 _⟩
  have hDι : ∀ q v, D q v ∈ range ι ↔ v ≠ 0 := fun q v => by
    refine ⟨fun h hv => q.2 (by rwa [hv, hD0] at h), fun hv => by_contra fun h => hv ?_⟩
    by_cases hq : (⟨D q v, h⟩ : ↥((range ι)ᶜ)) = q
    · exact (hD q).injective ((Subtype.ext_iff.1 hq).trans (hD0 q).symm)
    · exact (disjoint_left.1 (hDd hq) ⟨0, hD0 _⟩ (mem_range_self v)).elim
  choose a ha using haι
  have hb : ∀ q v, ∃ s, v ≠ 0 → ι s = D q v := fun q v => by
    by_cases hv : v = 0
    · exact ⟨((hDι q 1).2 one_ne_zero).choose, fun h => (h hv).elim⟩
    · exact ⟨((hDι q v).2 hv).choose, fun _ => ((hDι q v).2 hv).choose_spec⟩
  choose b hb using hb
  let k : (κ × ℤˣ) ⊕ ↥((range ι)ᶜ) → Circle × ℝ → S :=
    Sum.elim (fun j q => a j.1 (q.1, (j.2 : ℤ) * q.2)) fun j q => b j ((q.2 : ℂ) * q.1)
  have hane : ∀ i, IsOpenEmbedding (a i) := fun i =>
    (IsOpenEmbedding.of_comp_iff _ hι).1 (by convert ha' i using 1; exact funext (ha i))
  have haeq : ∀ {i j p q}, a i p = a j q → i = j ∧ p = q := fun {i j p q} h => by
    have h' : a' i p = a' j q := by rw [← ha, ← ha, h]
    obtain rfl : i = j := by_contra fun hij =>
      disjoint_left.1 (had hij) (mem_range_self p) ⟨q, h'.symm⟩
    exact ⟨rfl, (ha' i).injective h'⟩
  have ha0' : ∀ i z, a i (z, 0) = c i z := fun i z => hι.injective ((ha i _).trans (ha0 i z))
  have hε : ∀ ε : ℤˣ, ((ε : ℤ) : ℝ) = 1 ∨ ((ε : ℤ) : ℝ) = -1 := fun ε => by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  -- the punctured discs in polar coordinates
  have hu : ∀ {p : Circle × ℝ}, 0 < p.2 → ((p.2 : ℂ) * p.1 ≠ 0 ∧ ‖(p.2 : ℂ) * p.1‖ = p.2) :=
    fun {p} hp => ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 hp.ne') (Circle.coe_ne_zero _), by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg hp.le]⟩
  have hbD : ∀ q {p : Circle × ℝ}, 0 < p.2 → ι (b q ((p.2 : ℂ) * p.1)) = D q ((p.2 : ℂ) * p.1) :=
    fun q p hp => hb q _ (hu hp).1
  have hab : ∀ i p q {r : Circle × ℝ}, 0 < r.2 → a i p ≠ b q ((r.2 : ℂ) * r.1) :=
    fun i p q r hr h => disjoint_left.1 (haD i q) (mem_range_self p)
      ⟨(r.2 : ℂ) * r.1, by rw [← hbD q hr, ← h, ha]⟩
  have hcS : ∀ i z, c i z ∈ ⋃ i, range (c i) := fun i z => mem_iUnion.2 ⟨i, mem_range_self z⟩
  have hmem : ∀ {i p}, a i p ∈ (⋃ i, range (c i))ᶜ ↔ p.2 ≠ 0 := fun {i p} => by
    obtain ⟨z, t⟩ := p
    refine ⟨fun h h0 => h ?_, fun h h' => h ?_⟩
    · rw [show t = 0 from h0, ha0']
      exact hcS i z
    · obtain ⟨j, w, hw⟩ := mem_iUnion.1 h'
      rw [← ha0'] at hw
      exact (congrArg Prod.snd (haeq hw).2).symm
  refine ⟨a, k, hane, fun i j hij => disjoint_left.2 ?_, ha0', fun i ε q => rfl, fun j => ?_,
    fun j => ?_, fun j => ?_, fun i j hij => disjoint_left.2 ?_, fun j L hL hLc => ?_,
    fun δ hδ => ?_⟩
  · rintro _ ⟨p, rfl⟩ ⟨q, h⟩
    exact hij (haeq h).1.symm
  · rcases j with ⟨i, ε⟩ | q
    · exact ((hane i).continuous.comp (by fun_prop)).continuousOn
    · refine hι.isInducing.continuousOn_iff.2 (ContinuousOn.congr (f := fun p : Circle × ℝ =>
        D q ((p.2 : ℂ) * p.1)) ?_ fun p hp => hbD q hp.2.1)
      exact ((hD q).continuous.comp (by fun_prop)).continuousOn
  · rintro p hp q hq h
    rcases j with ⟨i, ε⟩ | r
    · have h' := Prod.ext_iff.1 (haeq h).2
      refine Prod.ext h'.1 (mul_left_cancel₀ (a := ((ε : ℤ) : ℝ)) ?_ h'.2)
      rcases hε ε with h | h <;> rw [h] <;> norm_num
    · have h1 : (p.2 : ℂ) * p.1 = (q.2 : ℂ) * q.1 := (hD r).injective (by
        rw [← hbD r hp.2.1, ← hbD r hq.2.1]
        exact congrArg ι h)
      have h2 : p.2 = q.2 := by rw [← (hu hp.2.1).2, h1, (hu hq.2.1).2]
      refine Prod.ext (Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hp.2.1.ne') ?_)) h2
      rw [h1, h2]
  · rintro p hp
    rcases j with ⟨i, ε⟩ | q
    · refine hmem.2 (mul_ne_zero ?_ hp.2.1.ne')
      rcases hε ε with h | h <;> rw [h] <;> norm_num
    · intro h
      obtain ⟨i, z, hz⟩ := mem_iUnion.1 h
      rw [← ha0'] at hz
      exact hab _ _ _ hp.2.1 hz
  · rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    rcases i with ⟨i, ε⟩ | r <;> rcases j with ⟨j, ε'⟩ | r'
    · obtain ⟨rfl, h'⟩ := haeq h
      have h2 : ((ε' : ℤ) : ℝ) * q.2 = (ε : ℤ) * p.2 := congrArg Prod.snd h'
      refine hij (congrArg Sum.inl (Prod.ext rfl (Units.ext ?_)))
      have hp1 := hp.2.1
      have hq1 := hq.2.1
      rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or ε' with rfl | rfl
      · rfl
      · simp at h2; linarith
      · simp at h2; linarith
      · rfl
    · exact hab _ _ _ hq.2.1 h.symm
    · exact hab _ _ _ hp.2.1 h
    · refine disjoint_left.1 (hDd fun hr => hij (congrArg Sum.inr hr))
        (mem_range_self ((p.2 : ℂ) * p.1)) ⟨(q.2 : ℂ) * q.1, ?_⟩
      rw [← hbD r hp.2.1, ← hbD r' hq.2.1]
      exact congrArg ι h
  · rcases j with ⟨i, ε⟩ | q
    · have hT : IsCompact (Prod.snd '' ((univ ×ˢ Icc (-1 : ℝ) 1) ∩ a i ⁻¹' L)) :=
        ((isCompact_univ.prod isCompact_Icc).inter_right
          (hLc.isClosed.preimage (hane i).continuous)).image continuous_snd
      obtain ⟨δ, hδ, hδT⟩ := Metric.isOpen_iff.1 hT.isClosed.isOpen_compl 0 (by
        rintro ⟨p, hp, hp0⟩
        exact hmem.1 (hL hp.2) hp0)
      refine ⟨δ, hδ, fun z t ht ht1 h => ?_⟩
      have habs : |((ε : ℤ) : ℝ) * t| = t := by
        rw [abs_mul, abs_of_pos ht.1]
        rcases hε ε with h | h <;> rw [h] <;> simp
      refine hδT (show ((ε : ℤ) : ℝ) * t ∈ ball 0 δ by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, habs]; exact ht.2)
        ⟨(z, (ε : ℤ) * t), ⟨⟨mem_univ _, abs_le.1 (habs.trans_le ht1.le)⟩, h⟩, rfl⟩
    · have hT : IsClosed (ι '' L) := (hLc.image hι.continuous).isClosed
      obtain ⟨δ, hδ, hδT⟩ := Metric.isOpen_iff.1
        (hT.isOpen_compl.preimage (hD q).continuous) 0 (by
          rintro ⟨x, -, hx⟩
          exact q.2 (by rw [← hD0 q, ← hx]; exact mem_range_self x))
      refine ⟨δ, hδ, fun z t ht ht1 h => ?_⟩
      have hz : 0 < ((z, t) : Circle × ℝ).2 := ht.1
      exact hδT (mem_ball_zero_iff.2 ((hu hz).2.trans_lt ht.2)) ⟨_, h, hbD q hz⟩
  · have hC : IsClosed ((⋃ i, a' i '' (univ ×ˢ Ioo (-δ) δ)) ∪ ⋃ q, D q '' ball 0 δ)ᶜ :=
      ((isOpen_iUnion fun i => (ha' i).isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).union
        (isOpen_iUnion fun q => (hD q).isOpenMap _ isOpen_ball)).isClosed_compl
    rw [hι.isInducing.isCompact_iff]
    convert hC.isCompact using 1
    ext y
    constructor
    · rintro ⟨x, ⟨hxV, hxk⟩, rfl⟩ (h | h)
      · obtain ⟨i, ⟨z, t⟩, ⟨-, ht⟩, h⟩ := mem_iUnion.1 h
        obtain rfl : a i (z, t) = x := hι.injective ((ha i _).trans h)
        have ht0 : t ≠ 0 := hmem.1 hxV
        obtain ⟨ε, hεt⟩ : ∃ ε : ℤˣ, ((ε : ℤ) : ℝ) * |t| = t := by
          rcases ht0.lt_or_gt with h | h
          · exact ⟨-1, by simp [abs_of_neg h]⟩
          · exact ⟨1, by simp [abs_of_pos h]⟩
        refine hxk (mem_iUnion.2 ⟨Sum.inl (i, ε), (z, |t|), ⟨mem_univ _, abs_pos.2 ht0,
          abs_lt.2 ht⟩, ?_⟩)
        simp only [k, Sum.elim_inl, hεt]
      · obtain ⟨q, v, hv, h⟩ := mem_iUnion.1 h
        have hv0 : v ≠ 0 := (hDι q v).1 ⟨x, h.symm⟩
        refine hxk (mem_iUnion.2 ⟨Sum.inr q, (⟨v / ‖v‖, ?_⟩, ‖v‖), ⟨mem_univ _,
          norm_pos_iff.2 hv0, mem_ball_zero_iff.1 hv⟩, ?_⟩)
        · simp [Submonoid.unitSphere, hv0]
        · refine hι.injective ((hbD q (norm_pos_iff.2 hv0)).trans (h ▸ congrArg _ ?_))
          exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv0))
    · intro hy
      obtain ⟨x, rfl⟩ : y ∈ range ι := by_contra fun h => hy (Or.inr (mem_iUnion.2
        ⟨⟨y, h⟩, 0, mem_ball_self hδ.1, hD0 _⟩))
      refine ⟨x, ⟨fun h => hy (Or.inl ?_), fun h => hy ?_⟩, rfl⟩
      · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨i, (z, 0), ⟨mem_univ _, by linarith [hδ.1], hδ.1⟩, ha0 i z⟩
      · obtain ⟨⟨i, ε⟩ | q, p, hp, rfl⟩ := mem_iUnion.1 h
        · refine Or.inl (mem_iUnion.2 ⟨i, _, ⟨mem_univ _, ?_⟩, (ha i _).symm⟩)
          have hp1 := hp.2
          rcases hε ε with h | h <;> rw [h] <;> constructor <;> linarith [hp1.1, hp1.2]
        · exact Or.inr (mem_iUnion.2 ⟨q, _, mem_ball_zero_iff.2 ((hu hp.2.1).2.trans_lt hp.2.2),
            (hbD q hp.2.1).symm⟩)

end FurtherTheory.SeamSystem
