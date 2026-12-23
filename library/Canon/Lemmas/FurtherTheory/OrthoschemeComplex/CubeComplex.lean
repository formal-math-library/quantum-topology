/-
Orthoscheme complexes of face posets of cube complexes.
-/
import Canon.Lemmas.FurtherTheory.OrthoschemeComplex.Segments
import Canon.Lemmas.Geometry.OrthoschemeComplex.Weights
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Face posets of cube complexes

A face of the cube `[-1, 1]ⁿ` has as centre a vector with entries `-1`, `0` and `1`. For a family
of faces closed downward, sending each face to its centre extends affinely to a bijection of the
orthoscheme complex of the face poset onto the union of the faces, which keeps the length of
every segment inside a face.
-/

open scoped ENNReal

namespace FurtherTheory.Orthoscheme

open Geometry Geometry.OrthoschemeComplex

variable {n : ℕ} {P : Type*} [PartialOrder P] {σ : P → Fin n → ℝ}
  {K : AbstractSimplicialComplex P} {rank : P → ℤ}

/-- The hypotheses: `σ` gives the centres of a downward closed family of faces of the cube,
ordered by inclusion and ranked by dimension, and `K` is the complex of its chains. -/
structure IsCubeFaces (σ : P → Fin n → ℝ) (K : AbstractSimplicialComplex P) (rank : P → ℤ) :
    Prop where
  sign : ∀ g j, σ g j = -1 ∨ σ g j = 0 ∨ σ g j = 1
  le_iff : ∀ f g, f ≤ g ↔ ∀ j, σ g j = 0 ∨ σ g j = σ f j
  lower : ∀ g j s, σ g j = 0 → s = -1 ∨ s = 1 → ∃ f, σ f = Function.update (σ g) j s
  faces : ∀ t, t ∈ K.faces ↔ t.Nonempty ∧ ∀ a ∈ t, ∀ b ∈ t, a ≤ b ∨ b ≤ a
  rank_eq : ∀ g, rank g = (Finset.univ.filter fun j => σ g j = 0).card

/-- The place in the cube of a point of the complex. -/
noncomputable def centre (σ : P → Fin n → ℝ) (p : OrthoschemeComplex K rank) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j => p.weight.sum fun f w => w * σ f j

/-- A vector lies in the closed face with centre `σ g`. -/
def InFace (σ : P → Fin n → ℝ) (g : P) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ j, |x j| ≤ 1 ∧ (σ g j ≠ 0 → x j = σ g j)

variable (H : IsCubeFaces σ K rank)

include H

/-- On a chain the nonzero entries in one place agree. -/
theorem sign_eq {t : Finset P} (ht : t ∈ K.faces) {a b : P} (ha : a ∈ t) (hb : b ∈ t) {j : Fin n}
    (ha' : σ a j ≠ 0) (hb' : σ b j ≠ 0) : σ a j = σ b j := by
  rcases ((H.faces t).1 ht).2 a ha b hb with h | h
  · exact (((H.le_iff a b).1 h j).resolve_left hb').symm
  · exact ((H.le_iff b a).1 h j).resolve_left ha'

/-- The ranks are monotone. -/
theorem rank_mono {a b : P} (h : a ≤ b) : rank a ≤ rank b := by
  rw [H.rank_eq, H.rank_eq]
  refine Int.ofNat_le.2 (Finset.card_le_card fun j hj => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  rcases (H.le_iff a b).1 h j with h' | h'
  exacts [h', h'.trans hj]

/-- Comparable faces of one dimension are equal. -/
theorem rank_injOn {t : Finset P} (ht : t ∈ K.faces) : Set.InjOn rank (t : Set P) := by
  have key : ∀ a b, a ≤ b → rank a = rank b → a = b := fun a b h hr => by
    rw [H.rank_eq, H.rank_eq, Int.ofNat_inj] at hr
    have hsub : (Finset.univ.filter fun j => σ a j = 0) ⊆
        Finset.univ.filter fun j => σ b j = 0 := fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases (H.le_iff a b).1 h j with h' | h'
      exacts [h', h'.trans hj]
    have heq := Finset.eq_of_subset_of_card_le hsub hr.ge
    refine le_antisymm h ((H.le_iff b a).2 fun j => ?_)
    rcases (H.le_iff a b).1 h j with h' | h'
    · left
      have : j ∈ Finset.univ.filter fun j => σ b j = 0 := by simp [h']
      rw [← heq] at this
      simpa using this
    · exact Or.inr h'.symm
  intro a ha b hb hr
  rcases ((H.faces t).1 ht).2 a ha b hb with h | h
  exacts [key a b h hr, (key b a h hr.symm).symm]

/-- In a simplex the distance in coordinates is the straight one in the cube. -/
theorem dist_centre_eq {p q : OrthoschemeComplex K rank} {t : Finset P} (ht : t ∈ K.faces)
    (hp : p.weight.support ⊆ t) (hq : q.weight.support ⊆ t) :
    dist (centre σ p) (centre σ q) = coordDist p q := by
  classical
  refine (sq_eq_sq₀ dist_nonneg (show 0 ≤ coordDist p q from Real.sqrt_nonneg _)).1 ?_
  rw [EuclideanSpace.dist_sq_eq, sq_coordDist_eq_sum_min hp hq]
  set a : P → ℝ := fun v => p.weight v - q.weight v with ha
  have hsum : ∀ φ : P → ℝ, (p.weight.sum fun v x => x * φ v) - (q.weight.sum fun v x => x * φ v) =
      ∑ v ∈ t, a v * φ v := fun φ => by
    rw [Finsupp.sum_of_support_subset _ hp (fun v x => x * φ v) fun _ _ => zero_mul _,
      Finsupp.sum_of_support_subset _ hq (fun v x => x * φ v) fun _ _ => zero_mul _,
      ← Finset.sum_sub_distrib]
    simp only [a, sub_mul]
  have hzero : ∑ v ∈ t, a v = 0 := by
    have h := hsum fun _ => 1
    simp only [mul_one] at h
    rw [← h, p.sum_weight, q.sum_weight, sub_self]
  have hj : ∀ j, dist (centre σ p j) (centre σ q j) ^ 2 =
      ∑ v ∈ t, ∑ w ∈ t, a v * a w * (σ v j * σ w j) := fun j => by
    rw [Real.dist_eq, sq_abs, show centre σ p j - centre σ q j = ∑ v ∈ t, a v * σ v j from
      hsum fun v => σ v j, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring
  have hmin : ∀ v ∈ t, ∀ w ∈ t, ∑ j, σ v j * σ w j =
      ((min (rank v) (rank w) : ℤ) : ℝ) - rank v - rank w + n := by
    intro v hv w hw
    have hone : ∀ b : P, ∑ j, (if σ b j = 0 then (1 : ℝ) else 0) = rank b := fun b => by
      rw [Finset.sum_boole, H.rank_eq, Int.cast_natCast]
    have key : ∀ a b : P, a ∈ t → b ∈ t → a ≤ b →
        ∑ j, σ a j * σ b j = (n : ℝ) - rank b := fun a b _ _ hab => by
      rw [← hone b, Finset.sum_congr rfl fun j _ => show σ a j * σ b j =
        1 - if σ b j = 0 then (1 : ℝ) else 0 from ?_, Finset.sum_sub_distrib]
      · simp
      · split_ifs with h
        · simp [h]
        · rw [← ((H.le_iff a b).1 hab j).resolve_left h]
          rcases H.sign b j with h' | h' | h'
          exacts [by rw [h']; norm_num, absurd h' h, by rw [h']; norm_num]
    rcases ((H.faces t).1 ht).2 v hv w hw with h | h
    · rw [key v w hv hw h, min_eq_left (rank_mono H h)]
      ring
    · rw [Finset.sum_congr rfl fun j _ => mul_comm (σ v j) _, key w v hw hv h,
        min_eq_right (rank_mono H h)]
      ring
  rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_comm]
  calc ∑ v ∈ t, ∑ j, ∑ w ∈ t, a v * a w * (σ v j * σ w j)
      = ∑ v ∈ t, ∑ w ∈ t, (a v * a w * (min (rank v) (rank w) : ℤ) -
          (a v * rank v * a w + a v * (a w * rank w) - a v * n * a w)) :=
        Finset.sum_congr rfl fun v hv => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w hw => ?_
          rw [← Finset.mul_sum, hmin v hv w hw]
          ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        hzero, mul_zero, zero_mul, add_zero, sub_zero, Finset.sum_const_zero]
      rfl

/-- The place of a point is in the face of each element above its chain. -/
theorem inFace_centre {p : OrthoschemeComplex K rank} {g : P}
    (hg : ∀ f ∈ p.weight.support, f ≤ g) : InFace σ g (centre σ p) := by
  intro j
  have habs : ∀ f, |σ f j| ≤ 1 := fun f => by
    rcases H.sign f j with h | h | h <;> rw [h] <;> norm_num
  refine ⟨?_, fun hj => ?_⟩
  · rw [show centre σ p j = p.weight.sum fun f w => w * σ f j from rfl]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_le_of_eq (Finset.sum_le_sum fun f _ => ?_)
      p.sum_weight)
    rw [abs_mul, abs_of_nonneg (p.weight_nonneg f)]
    exact mul_le_of_le_one_right (p.weight_nonneg f) (habs f)
  · calc centre σ p j = p.weight.sum fun _ w => w * σ g j :=
          Finset.sum_congr rfl fun f hf => by
            rw [((H.le_iff f g).1 (hg f hf) j).resolve_left hj]
      _ = σ g j := by rw [← Finsupp.sum_mul, p.sum_weight, one_mul]

/-- The points of a simplex go into the face of its greatest element. -/
theorem exists_inFace_of_face {t : Finset P} (ht : t ∈ K.faces) :
    ∃ g, ∀ p : OrthoschemeComplex K rank, p.weight.support ⊆ t → InFace σ g (centre σ p) := by
  obtain ⟨hne, hc⟩ := (H.faces t).1 ht
  obtain ⟨g, hg⟩ := t.exists_maximal hne
  exact ⟨g, fun p hp => inFace_centre H fun f hf =>
    (hc f (hp hf) g hg.1).elim id fun h => hg.2 (hp hf) h⟩

/-- The absolute value of a coordinate is the total weight of the faces whose centre is not zero
there. -/
theorem abs_centre_eq {p : OrthoschemeComplex K rank} (j : Fin n) :
    |centre σ p j| = ∑ f ∈ p.weight.support, if σ f j = 0 then 0 else p.weight f := by
  classical
  by_cases h : ∃ f ∈ p.weight.support, σ f j ≠ 0
  · obtain ⟨f₀, hf₀, hj⟩ := h
    have e : centre σ p j =
        (∑ f ∈ p.weight.support, if σ f j = 0 then 0 else p.weight f) * σ f₀ j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun f hf => ?_
      split_ifs with hfj
      · simp [hfj]
      · simp only [sign_eq H p.support_mem hf hf₀ hfj hj]
    have h0 : 0 ≤ ∑ f ∈ p.weight.support, if σ f j = 0 then 0 else p.weight f :=
      Finset.sum_nonneg fun f _ => by
        split_ifs
        exacts [le_rfl, p.weight_nonneg f]
    rw [e, abs_mul, abs_of_nonneg h0]
    rcases H.sign f₀ j with h' | h' | h'
    exacts [by rw [h']; simp, absurd h' hj, by rw [h']; simp]
  · push Not at h
    rw [show centre σ p j = p.weight.sum fun f w => w * σ f j from rfl, Finsupp.sum,
      Finset.sum_eq_zero fun f hf => by simp [h f hf],
      Finset.sum_eq_zero fun f hf => if_pos (h f hf), abs_zero]

/-- An entry that is not zero in a vertex of a point gives the strict sign of the coordinate. -/
theorem centre_mul_sign_pos {p : OrthoschemeComplex K rank} {f₀ : P}
    (hf₀ : f₀ ∈ p.weight.support) {j : Fin n} (hj : σ f₀ j ≠ 0) :
    0 < centre σ p j * σ f₀ j := by
  classical
  rw [show centre σ p j = ∑ f ∈ p.weight.support, p.weight f * σ f j from rfl, Finset.sum_mul]
  refine Finset.sum_pos' (fun f hf => ?_) ⟨f₀, hf₀, ?_⟩
  · rcases eq_or_ne (σ f j) 0 with h | h
    · simp [h]
    · rw [sign_eq H p.support_mem hf hf₀ h hj, mul_assoc]
      exact mul_nonneg (p.weight_nonneg f) (mul_self_nonneg _)
  · rw [mul_assoc]
    exact mul_pos ((p.weight_nonneg f₀).lt_of_ne (Finsupp.mem_support_iff.1 hf₀).symm)
      (mul_self_pos.2 hj)

/-- Two points whose coordinates have no opposite signs and no crossing absolute values lie in
one simplex. -/
theorem exists_face_of_signs {p q : OrthoschemeComplex K rank}
    (hsign : ∀ j, ¬ (centre σ p j < 0 ∧ 0 < centre σ q j) ∧
      ¬ (0 < centre σ p j ∧ centre σ q j < 0))
    (habs : ∀ i j, |centre σ p i| < |centre σ p j| → ¬ |centre σ q j| < |centre σ q i|) :
    ∃ t ∈ K.faces, p.weight.support ⊆ t ∧ q.weight.support ⊆ t := by
  classical
  obtain ⟨hne, hpc⟩ := (H.faces _).1 p.support_mem
  obtain ⟨-, hqc⟩ := (H.faces _).1 q.support_mem
  have hlt : ∀ (r : OrthoschemeComplex K rank) (S : P), S ∈ r.weight.support → ∀ i j,
      σ S i = 0 → σ S j ≠ 0 → |centre σ r i| < |centre σ r j| := by
    intro r S hS i j hi hj
    rw [abs_centre_eq H, abs_centre_eq H]
    refine Finset.sum_lt_sum (fun f hf => ?_) ⟨S, hS, ?_⟩
    · split_ifs with h1 h2 h2
      · exact le_rfl
      · exact r.weight_nonneg f
      · rcases ((H.faces _).1 r.support_mem).2 f hf S hS with h | h
        · exact absurd ((((H.le_iff f S).1 h j).resolve_left hj).trans h2) hj
        · exact absurd (((H.le_iff S f).1 h i).elim id fun he => he.trans hi) h1
      · exact le_rfl
    · rw [if_pos hi, if_neg hj]
      exact (r.weight_nonneg S).lt_of_ne (Finsupp.mem_support_iff.1 hS).symm
  have hle : ∀ (r s : OrthoschemeComplex K rank) (S T : P), S ∈ r.weight.support →
      T ∈ s.weight.support → (∀ j, σ S j = 0 → σ T j = 0) →
      (∀ j, ¬ (centre σ r j < 0 ∧ 0 < centre σ s j) ∧
        ¬ (0 < centre σ r j ∧ centre σ s j < 0)) → S ≤ T := by
    intro r s S T hS hT hz hrs
    refine (H.le_iff S T).2 fun j => ?_
    rcases eq_or_ne (σ T j) 0 with h | h
    · exact Or.inl h
    have hSj : σ S j ≠ 0 := fun h' => h (hz j h')
    have h1 := centre_mul_sign_pos H hS hSj
    have h2 := centre_mul_sign_pos H hT h
    obtain ⟨n1, n2⟩ := hrs j
    rcases H.sign S j with a | a | a <;> rcases H.sign T j with b | b | b <;>
      first
      | exact absurd a hSj
      | exact absurd b h
      | exact Or.inr (b.trans a.symm)
      | (exfalso
         rw [a] at h1
         rw [b] at h2
         first
         | exact n1 ⟨by linarith, by linarith⟩
         | exact n2 ⟨by linarith, by linarith⟩)
  have hpq : ∀ S ∈ p.weight.support, ∀ T ∈ q.weight.support, S ≤ T ∨ T ≤ S := by
    intro S hS T hT
    rcases em (∀ j, σ S j = 0 → σ T j = 0) with h | h
    · exact Or.inl (hle p q S T hS hT h hsign)
    rcases em (∀ j, σ T j = 0 → σ S j = 0) with h' | h'
    · exact Or.inr (hle q p T S hT hS h' fun j =>
        ⟨fun hh => (hsign j).2 ⟨hh.2, hh.1⟩, fun hh => (hsign j).1 ⟨hh.2, hh.1⟩⟩)
    push Not at h h'
    obtain ⟨i, hi, hi'⟩ := h
    obtain ⟨j, hj, hj'⟩ := h'
    exact absurd (hlt q T hT j i hj hi') (habs i j (hlt p S hS i j hi hj'))
  refine ⟨p.weight.support ∪ q.weight.support, (H.faces _).2
    ⟨hne.mono Finset.subset_union_left, fun S hS T hT => ?_⟩,
    Finset.subset_union_left, Finset.subset_union_right⟩
  rcases Finset.mem_union.1 hS with h1 | h1 <;> rcases Finset.mem_union.1 hT with h2 | h2
  exacts [hpc S h1 T h2, hpq S h1 T h2, (hpq T h2 S h1).symm, hqc S h1 T h2]

/-- The map to the cube is injective. -/
theorem injective_centre : Function.Injective (centre (K := K) (rank := rank) σ) := by
  intro p q h
  obtain ⟨t, ht, hp, hq⟩ := exists_face_of_signs H (p := p) (q := q)
    (fun j => by
      rw [h]
      exact ⟨fun hh => by linarith [hh.1, hh.2], fun hh => by linarith [hh.1, hh.2]⟩)
    (fun i j hij => by
      rw [h] at hij
      exact hij.le.not_gt)
  refine eq_of_edist_eq_zero (fun t ht => rank_injOn H ht) (le_antisymm ?_ bot_le)
  refine (edist_le_coordDist ht hp hq).trans (le_of_eq ?_)
  rw [← dist_centre_eq H ht hp hq, h, dist_self, ENNReal.ofReal_zero]

/-- Every vector of a face comes from a chain below that face. -/
theorem exists_centre_eq (g : P) : ∀ x : EuclideanSpace ℝ (Fin n), InFace σ g x →
    ∃ p : OrthoschemeComplex K rank, centre σ p = x ∧ ∀ f ∈ p.weight.support, f ≤ g := by
  classical
  induction h : (Finset.univ.filter fun j => σ g j = 0).card using Nat.strong_induction_on
    generalizing g with
  | _ k ih =>
    subst h
    intro x hx
    by_cases hfree : ∀ j, σ g j = 0 → x j = 0
    · refine ⟨vertex K rank g, ?_, fun f hf => (Finset.mem_singleton.1 (by simpa using hf)).le⟩
      ext j
      change (Finsupp.single g (1 : ℝ)).sum (fun f w => w * σ f j) = x j
      rw [Finsupp.sum_single_index (zero_mul _), one_mul]
      rcases eq_or_ne (σ g j) 0 with h | h
      exacts [h.trans (hfree j h).symm, ((hx j).2 h).symm]
    push Not at hfree
    obtain ⟨j₁, hj₁, hx₁⟩ := hfree
    obtain ⟨j, hj, hmax⟩ := (Finset.univ.filter fun j => σ g j = 0).exists_max_image
      (fun j => |x j|) ⟨j₁, by simp [hj₁]⟩
    replace hj := (Finset.mem_filter.1 hj).2
    set m := |x j| with hm
    have hm0 : 0 < m := (abs_pos.2 hx₁).trans_le (hmax j₁ (by simp [hj₁]))
    have hm1 : m ≤ 1 := (hx j).1
    have hs : x j / m = -1 ∨ x j / m = 1 := by
      rcases abs_choice (x j) with h | h
      · right
        rw [hm, h, div_self (fun h0 => hm0.ne' (by rw [hm, h, h0]))]
      · left
        rw [hm, h, div_neg, div_self (fun h0 => hm0.ne' (by rw [hm, h, h0, neg_zero]))]
    obtain ⟨f, hf⟩ := H.lower g j (x j / m) hj hs
    have hfg : f ≤ g := (H.le_iff f g).2 fun i => by
      rcases eq_or_ne i j with rfl | hij
      · exact Or.inl hj
      · exact Or.inr (by rw [hf, Function.update_of_ne hij])
    have hlt : (Finset.univ.filter fun i => σ f i = 0).card <
        (Finset.univ.filter fun i => σ g i = 0).card := by
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i hi => ?_).2
        ⟨j, by simp [hj], ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rcases (H.le_iff f g).1 hfg i with h | h
        exacts [h, h.trans hi]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf, Function.update_self]
        rcases hs with h | h <;> rw [h] <;> norm_num
    let y : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i => if σ g i = 0 then x i / m else σ g i
    have hy : InFace σ f y := fun i => by
      change |if σ g i = 0 then x i / m else σ g i| ≤ 1 ∧
        (σ f i ≠ 0 → (if σ g i = 0 then x i / m else σ g i) = σ f i)
      split_ifs with h
      · refine ⟨?_, fun hfi => ?_⟩
        · rw [abs_div, abs_of_pos hm0, div_le_one hm0]
          exact hmax i (by simp [h])
        · rcases eq_or_ne i j with rfl | hij
          · rw [hf, Function.update_self]
          · exact absurd (by rw [hf, Function.update_of_ne hij, h]) hfi
      · refine ⟨?_, fun _ => ((H.le_iff f g).1 hfg i).resolve_left h⟩
        rcases H.sign g i with h' | h' | h' <;> rw [h'] <;> norm_num
    obtain ⟨p, hp, hpf⟩ := ih _ hlt f rfl y hy
    have hpg : ∀ u ∈ p.weight.support, u ≤ g := fun u hu => (hpf u hu).trans hfg
    have hface : ∃ t ∈ K.faces, (vertex K rank g).weight.support ⊆ t ∧ p.weight.support ⊆ t := by
      refine ⟨insert g p.weight.support, (H.faces _).2 ⟨Finset.insert_nonempty _ _,
        fun a ha b hb => ?_⟩, by simp, Finset.subset_insert _ _⟩
      rcases Finset.mem_insert.1 ha with ha' | ha' <;> rcases Finset.mem_insert.1 hb with hb' | hb'
      · exact Or.inl (ha'.trans hb'.symm).le
      · exact Or.inr (ha' ▸ hpg b hb')
      · exact Or.inl (hb' ▸ hpg a ha')
      · exact ((H.faces _).1 p.support_mem).2 a ha' b hb'
    refine ⟨mix _ _ hface ⟨m, hm0.le, hm1⟩, ?_, fun u hu => ?_⟩
    · ext i
      have hpi : p.weight.sum (fun v w => w * σ v i) = y i :=
        congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i) hp
      change (mix _ _ hface ⟨m, hm0.le, hm1⟩).weight.sum (fun v w => w * σ v i) = x i
      rw [sum_mix, hpi]
      change (1 - m) * (Finsupp.single g (1 : ℝ)).sum (fun v w => w * σ v i) +
        m * (if σ g i = 0 then x i / m else σ g i) = x i
      rw [Finsupp.sum_single_index (zero_mul _)]
      split_ifs with h
      · rw [h, mul_div_cancel₀ _ hm0.ne']
        ring
      · rw [(hx i).2 h]
        ring
    · have := support_mix hface ⟨m, hm0.le, hm1⟩ (t := insert g p.weight.support) (by simp)
        (Finset.subset_insert _ _) hu
      exact (Finset.mem_insert.1 this).elim (fun h => h.le) (hpg u)

/-- Inside a face the straight segment is as long in the complex as in the cube. -/
theorem edist_le_dist_centre {p q : OrthoschemeComplex K rank} {g : P}
    (hp : InFace σ g (centre σ p)) (hq : InFace σ g (centre σ q)) :
    edist p q ≤ ENNReal.ofReal (dist (centre σ p) (centre σ q)) := by
  classical
  have hconv : ∀ s : Set.Icc (0 : ℝ) 1,
      InFace σ g ((1 - (s : ℝ)) • centre σ p + (s : ℝ) • centre σ q) := fun s j => by
    have h1 := hp j
    have h2 := hq j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨?_, fun h => by rw [h1.2 h, h2.2 h]; ring⟩
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith [s.2.1, s.2.2, h1.1.1, h1.1.2, h2.1.1, h2.1.2]
  choose z hz hzg using fun s : ℝ => exists_centre_eq H g _
    (hconv (Set.projIcc 0 1 zero_le_one s))
  have e0 : z 0 = p := injective_centre H (by
    rw [hz, Set.projIcc_left]
    simp)
  have e1 : z 1 = q := injective_centre H (by
    rw [hz, Set.projIcc_right]
    simp)
  have hcoord : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j,
      centre σ (z s) j = centre σ p j + s * (centre σ q j - centre σ p j) := fun s hs j => by
    rw [hz, Set.projIcc_of_mem _ hs]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  let L : Fin n ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun d x => d.elim (fun j => x j)
      (Sum.elim (fun ij => x ij.1 - x ij.2) fun ij => x ij.1 + x ij.2)
  have key := edist_le_of_path z Finset.univ (fun d => L d (centre σ p))
    (fun d => L d (centre σ q) - L d (centre σ p))
    (dist_nonneg (x := centre σ p) (y := centre σ q)) fun s u hs hsu hu hno => ?_
  · rwa [e0, e1] at key
  have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs, hsu.trans hu⟩
  have hu' : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.trans hsu, hu⟩
  obtain ⟨t, ht, hst, hut⟩ := exists_face_of_signs H (p := z s) (q := z u)
    (fun j => by
      have h := hno (Sum.inl j) (Finset.mem_univ _)
      simp only [L, Sum.elim_inl] at h
      rw [hcoord s hs' j, hcoord u hu' j]
      exact h)
    (fun i j h1 h2 => by
      have hi := hno (Sum.inl i) (Finset.mem_univ _)
      have hj := hno (Sum.inl j) (Finset.mem_univ _)
      have hd := hno (Sum.inr (Sum.inl (i, j))) (Finset.mem_univ _)
      have he := hno (Sum.inr (Sum.inr (i, j))) (Finset.mem_univ _)
      simp only [L, Sum.elim_inl, Sum.elim_inr] at hi hj hd he
      set x := centre σ p
      set y := centre σ q
      rw [hcoord s hs' i, hcoord s hs' j] at h1
      rw [hcoord u hu' i, hcoord u hu' j] at h2
      rcases abs_cases (x i + s * (y i - x i)) with ⟨a, a'⟩ | ⟨a, a'⟩ <;>
        rcases abs_cases (x j + s * (y j - x j)) with ⟨b, b'⟩ | ⟨b, b'⟩ <;>
        rcases abs_cases (x i + u * (y i - x i)) with ⟨c, c'⟩ | ⟨c, c'⟩ <;>
        rcases abs_cases (x j + u * (y j - x j)) with ⟨d, d'⟩ | ⟨d, d'⟩ <;>
        rw [a, b] at h1 <;> rw [c, d] at h2 <;>
        first
        | exact hi.1 ⟨by linarith, by linarith⟩
        | exact hj.1 ⟨by linarith, by linarith⟩
        | exact hj.2 ⟨by linarith, by linarith⟩
        | exact hd.1 ⟨by linarith, by linarith⟩
        | exact hd.2 ⟨by linarith, by linarith⟩
        | exact he.1 ⟨by linarith, by linarith⟩
        | exact he.2 ⟨by linarith, by linarith⟩)
  refine (edist_le_coordDist ht hst hut).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [← dist_centre_eq H ht hst hut, hz, hz, Set.projIcc_of_mem _ hs', Set.projIcc_of_mem _ hu',
    dist_eq_norm, dist_eq_norm, show (1 - s) • centre σ p + s • centre σ q -
      ((1 - u) • centre σ p + u • centre σ q) = (u - s) • (centre σ p - centre σ q) by module,
    norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hsu)]

end FurtherTheory.Orthoscheme
