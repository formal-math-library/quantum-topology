/-
Segments in orthoscheme complexes.
-/
import Canon.Lemmas.Geometry.OrthoschemeComplex
import Mathlib.Order.Interval.Set.ProjIcc

/-!
# Segments in orthoscheme complexes

A path that is short on every interval free of sign changes of finitely many affine functions is
short; the distance in coordinates is a quadratic form in the minima of ranks; maps of vertices
that keep the ranks and send simplices into simplices do not increase distances.
-/

open scoped ENNReal

namespace FurtherTheory.Orthoscheme

open Geometry Geometry.OrthoschemeComplex

/-- If a path has length at most `c` times the parameter on every interval on which none of
finitely many affine functions changes sign, then its ends are at most `c` apart. -/
theorem edist_le_of_path {X δ : Type*} [PseudoEMetricSpace X] (z : ℝ → X) (D : Finset δ)
    (A B : δ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      (∀ d ∈ D, ¬ (A d + s * B d < 0 ∧ 0 < A d + t * B d) ∧
        ¬ (0 < A d + s * B d ∧ A d + t * B d < 0)) →
      edist (z s) (z t) ≤ ENNReal.ofReal ((t - s) * c)) :
    edist (z 0) (z 1) ≤ ENNReal.ofReal c := by
  classical
  let R := D.image fun d => -A d / B d
  suffices key : ∀ (n : ℕ) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ 1 →
      (R.filter fun r => s < r ∧ r < t).card ≤ n →
        edist (z s) (z t) ≤ ENNReal.ofReal ((t - s) * c) by
    simpa using key _ 0 1 le_rfl zero_le_one le_rfl le_rfl
  intro n
  induction n with
  | zero =>
    intro s t h0 hst h1 hn
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hn
    refine h s t h0 hst h1 fun d hd => ?_
    have hroot := hn (Finset.mem_image_of_mem _ hd)
    constructor <;> rintro ⟨ha, hb⟩ <;> refine hroot ?_ <;>
      rcases lt_trichotomy (B d) 0 with hB | hB | hB
    all_goals first
      | exact ⟨by rw [lt_div_iff₀ hB]; nlinarith, by rw [div_lt_iff₀ hB]; nlinarith⟩
      | exact ⟨by rw [lt_div_iff_of_neg hB]; nlinarith, by rw [div_lt_iff_of_neg hB]; nlinarith⟩
      | exact absurd hb (by nlinarith)
  | succ n ih =>
    intro s t h0 hst h1 hn
    rcases (R.filter fun r => s < r ∧ r < t).eq_empty_or_nonempty with he | ⟨r, hr⟩
    · exact ih s t h0 hst h1 (by simp [he])
    obtain ⟨hrR, hsr, hrt⟩ := Finset.mem_filter.1 hr
    have hless : ∀ a b, s ≤ a → b ≤ t → (b ≤ r ∨ r ≤ a) →
        (R.filter fun x => a < x ∧ x < b).card ≤ n := fun a b ha hb hab => by
      refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) hn)
      refine (Finset.ssubset_iff_of_subset fun x hx => ?_).2 ⟨r, hr, fun hx => ?_⟩
      · obtain ⟨hxR, hax, hxb⟩ := Finset.mem_filter.1 hx
        exact Finset.mem_filter.2 ⟨hxR, ha.trans_lt hax, hxb.trans_le hb⟩
      · obtain ⟨-, har, hrb⟩ := Finset.mem_filter.1 hx
        rcases hab with hab | hab <;> linarith
    refine (edist_triangle _ (z r) _).trans ((add_le_add
      (ih s r h0 hsr.le (by linarith) (hless s r le_rfl hrt.le (Or.inl le_rfl)))
      (ih r t (by linarith) hrt.le h1 (hless r t hsr.le le_rfl (Or.inr le_rfl)))).trans ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg (by linarith) hc) (mul_nonneg (by linarith) hc)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

variable {V : Type*} {K : AbstractSimplicialComplex V} {rank : V → ℤ}

/-- In a simplex the squared distance in coordinates is the quadratic form of the minima of the
ranks, in the differences of the barycentric coordinates. -/
theorem sq_coordDist_eq_sum_min {p q : OrthoschemeComplex K rank} {t : Finset V}
    (hp : p.weight.support ⊆ t) (hq : q.weight.support ⊆ t) :
    coordDist p q ^ 2 = ∑ v ∈ t, ∑ w ∈ t,
      (p.weight v - q.weight v) * (p.weight w - q.weight w) * (min (rank v) (rank w) : ℤ) := by
  classical
  have hne : t.Nonempty := (K.isRelLowerSet_faces p.support_mem).1.mono hp
  obtain ⟨a, -, ha⟩ := t.exists_min_image rank hne
  obtain ⟨b, -, hb⟩ := t.exists_max_image rank hne
  have hdiff : ∀ (f : V → ℝ), (p.weight.sum fun v x => x * f v) - (q.weight.sum fun v x => x * f v)
      = ∑ v ∈ t, (p.weight v - q.weight v) * f v := fun f => by
    rw [Finsupp.sum_of_support_subset _ hp (fun v x => x * f v) fun _ _ => zero_mul _,
      Finsupp.sum_of_support_subset _ hq (fun v x => x * f v) fun _ _ => zero_mul _,
      ← Finset.sum_sub_distrib]
    simp only [sub_mul]
  have hzero : ∑ v ∈ t, (p.weight v - q.weight v) = 0 := by
    have h := hdiff fun _ => 1
    simp only [mul_one] at h
    rw [← h, p.sum_weight, q.sum_weight, sub_self]
  have hcoord : ∀ i, (coord p i - coord q i) ^ 2 = ∑ v ∈ t, ∑ w ∈ t,
      (p.weight v - q.weight v) * (p.weight w - q.weight w) *
        (if i < min (rank v) (rank w) then 1 else 0) := by
    intro i
    have e : ∀ r : OrthoschemeComplex K rank,
        coord r i = r.weight.sum fun v x => x * (if i < rank v then 1 else 0) := fun r => by
      simp [coord]
    rw [e, e, hdiff, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    simp only [lt_min_iff]
    split_ifs <;> first | ring1 | (exfalso; tauto)
  rw [sq_coordDist (lo := rank a) (hi := rank b) (fun v hv => ⟨ha v (hp hv), hb v (hp hv)⟩)
    (fun v hv => ⟨ha v (hq hv), hb v (hq hv)⟩), Finset.sum_congr rfl fun i _ => hcoord i,
    Finset.sum_comm]
  have hmin : ∀ v ∈ t, ∀ w ∈ t, ∑ i ∈ Finset.Ico (rank a) (rank b),
      (if i < min (rank v) (rank w) then (1 : ℝ) else 0) =
        (min (rank v) (rank w) : ℤ) - (rank a : ℝ) := fun v hv w hw => by
    rw [Finset.sum_boole, show (Finset.Ico (rank a) (rank b)).filter
      (fun i => i < min (rank v) (rank w)) = Finset.Ico (rank a) (min (rank v) (rank w)) by
        ext i
        have := hb v hv
        simp only [Finset.mem_filter, Finset.mem_Ico, lt_min_iff]
        omega]
    rw [Int.card_Ico, ← Int.cast_natCast, Int.toNat_of_nonneg (by
      have := ha v hv; have := ha w hw; omega), Int.cast_sub]
  calc _ = ∑ v ∈ t, ∑ w ∈ t, (p.weight v - q.weight v) * (p.weight w - q.weight w) *
        ((min (rank v) (rank w) : ℤ) - (rank a : ℝ)) := Finset.sum_congr rfl fun v hv => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun w hw => by rw [← Finset.mul_sum, hmin v hv w hw]
    _ = _ := by
      have h0 : ∑ v ∈ t, ∑ w ∈ t,
          (p.weight v - q.weight v) * (p.weight w - q.weight w) * (rank a : ℝ) = 0 := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, hzero]
        simp
      refine Eq.trans ?_ (sub_zero _)
      rw [← h0, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun w _ => mul_sub _ _ _

/-- A vertex map that keeps the ranks and sends simplices into simplices moves points. -/
noncomputable def map {W : Type*} {L : AbstractSimplicialComplex W} {rank' : W → ℤ} (f : V → W)
    (hf : ∀ t ∈ K.faces, ∃ u ∈ L.faces, ∀ v ∈ t, f v ∈ u) (p : OrthoschemeComplex K rank) :
    OrthoschemeComplex L rank' where
  weight := p.weight.mapDomain f
  weight_nonneg w := by
    classical
    rw [Finsupp.mapDomain, Finsupp.sum_apply]
    exact Finset.sum_nonneg fun v _ => by
      simp only [Finsupp.single_apply]
      split_ifs
      exacts [p.weight_nonneg v, le_rfl]
  sum_weight := by
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl]
    exact p.sum_weight
  support_mem := by
    classical
    obtain ⟨u, hu, hmem⟩ := hf _ p.support_mem
    refine (L.isRelLowerSet_faces hu).2 (fun w hw => ?_) ?_
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hw)
      exact hmem v hv
    · refine Finsupp.support_nonempty_iff.2 fun h => ?_
      have hs := p.sum_weight
      rw [← Finsupp.sum_mapDomain_index (h := fun _ r => r) (f := f) (fun _ => rfl)
        (fun _ _ _ => rfl), h, Finsupp.sum_zero_index] at hs
      exact zero_ne_one hs

variable {W : Type*} {L : AbstractSimplicialComplex W} {rank' : W → ℤ} {f : V → W}
  (hf : ∀ t ∈ K.faces, ∃ u ∈ L.faces, ∀ v ∈ t, f v ∈ u) (hrank : ∀ v, rank' (f v) = rank v)

include hrank in
/-- A rank-preserving vertex map keeps the coordinates. -/
theorem coord_map (p : OrthoschemeComplex K rank) (i : ℤ) :
    coord (map (rank' := rank') f hf p) i = coord p i := by
  rw [coord, map, Finsupp.sum_mapDomain_index (fun w => by simp) fun w a b => by
    split_ifs <;> simp]
  simp [coord, hrank]

include hrank in
/-- A rank-preserving simplicial map does not increase distances. -/
theorem edist_map_le (p q : OrthoschemeComplex K rank) :
    edist (map (rank' := rank') f hf p) (map (rank' := rank') f hf q) ≤ edist p q := by
  classical
  refine le_iInf fun l => ?_
  induction l generalizing p with
  | nil =>
    simp only [brokenLength, stepLength]
    split_ifs with h
    · obtain ⟨t, ht, hp, hq⟩ := h
      obtain ⟨u, hu, hmem⟩ := hf t ht
      have hsub : ∀ r : OrthoschemeComplex K rank, r.weight.support ⊆ t →
          (map (rank' := rank') f hf r).weight.support ⊆ u := fun r hr w hw => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hw)
        exact hmem v (hr hv)
      refine (edist_le_coordDist hu (hsub p hp) (hsub q hq)).trans (le_of_eq ?_)
      simp only [coordDist, coord_map hf hrank]
    · exact le_top
  | cons r l ih =>
    refine (edist_triangle _ (map (rank' := rank') f hf r) _).trans (add_le_add ?_ (ih r))
    simp only [stepLength]
    split_ifs with h
    · obtain ⟨t, ht, hp, hr'⟩ := h
      obtain ⟨u, hu, hmem⟩ := hf t ht
      have hsub : ∀ x : OrthoschemeComplex K rank, x.weight.support ⊆ t →
          (map (rank' := rank') f hf x).weight.support ⊆ u := fun x hx w hw => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hw)
        exact hmem v (hx hv)
      refine (edist_le_coordDist hu (hsub p hp) (hsub r hr')).trans (le_of_eq ?_)
      simp only [coordDist, coord_map hf hrank]
    · exact le_top

/-- The point that divides in the ratio `s : 1 - s` the segment between two points of a
simplex. -/
noncomputable def mix (p q : OrthoschemeComplex K rank)
    (h : ∃ t ∈ K.faces, p.weight.support ⊆ t ∧ q.weight.support ⊆ t) (s : Set.Icc (0 : ℝ) 1) :
    OrthoschemeComplex K rank where
  weight := (1 - (s : ℝ)) • p.weight + (s : ℝ) • q.weight
  weight_nonneg v := by
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (by linarith [s.2.2]) (p.weight_nonneg v))
      (mul_nonneg s.2.1 (q.weight_nonneg v))
  sum_weight := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_smul_index (fun _ => rfl), Finsupp.sum_smul_index (fun _ => rfl),
      ← Finsupp.mul_sum, ← Finsupp.mul_sum, p.sum_weight, q.sum_weight]
    ring
  support_mem := by
    classical
    obtain ⟨t, ht, hp, hq⟩ := h
    refine (K.isRelLowerSet_faces ht).2 (Finsupp.support_add.trans (Finset.union_subset
      (Finsupp.support_smul.trans hp) (Finsupp.support_smul.trans hq))) ?_
    refine Finsupp.support_nonempty_iff.2 fun h0 => ?_
    have h1 : ((1 - (s : ℝ)) • p.weight + (s : ℝ) • q.weight).sum (fun _ r => r) = 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_smul_index (fun _ => rfl), Finsupp.sum_smul_index (fun _ => rfl),
        ← Finsupp.mul_sum, ← Finsupp.mul_sum, p.sum_weight, q.sum_weight]
      ring
    rw [h0, Finsupp.sum_zero_index] at h1
    exact zero_ne_one h1

/-- The dividing point lies in each simplex that holds both ends. -/
theorem support_mix {p q : OrthoschemeComplex K rank}
    (h : ∃ t ∈ K.faces, p.weight.support ⊆ t ∧ q.weight.support ⊆ t) (s : Set.Icc (0 : ℝ) 1)
    {t : Finset V} (hp : p.weight.support ⊆ t) (hq : q.weight.support ⊆ t) :
    (mix p q h s).weight.support ⊆ t := by
  classical
  exact Finsupp.support_add.trans (Finset.union_subset
    (Finsupp.support_smul.trans hp) (Finsupp.support_smul.trans hq))

/-- The ends of a segment are its dividing points at `0` and at `1`. -/
theorem mix_ends {p q : OrthoschemeComplex K rank}
    (h : ∃ t ∈ K.faces, p.weight.support ⊆ t ∧ q.weight.support ⊆ t) :
    mix p q h ⟨0, le_rfl, zero_le_one⟩ = p ∧ mix p q h ⟨1, zero_le_one, le_rfl⟩ = q :=
  ⟨OrthoschemeComplex.Point.ext (by simp [mix]), OrthoschemeComplex.Point.ext (by simp [mix])⟩

/-- A weighted sum over the dividing point is the same combination of those over the ends. -/
theorem sum_mix (p q : OrthoschemeComplex K rank)
    (h : ∃ t ∈ K.faces, p.weight.support ⊆ t ∧ q.weight.support ⊆ t) (s : Set.Icc (0 : ℝ) 1)
    (f : V → ℝ) :
    (mix p q h s).weight.sum (fun v x => x * f v) =
      (1 - (s : ℝ)) * p.weight.sum (fun v x => x * f v) +
        (s : ℝ) * q.weight.sum (fun v x => x * f v) := by
  rw [mix, Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_smul_index (fun _ => zero_mul _), Finsupp.sum_smul_index (fun _ => zero_mul _),
    Finsupp.mul_sum, Finsupp.mul_sum]
  simp only [mul_assoc]

/-- Along a segment the distance in coordinates is proportional to the parameter. -/
theorem coordDist_mix (p q : OrthoschemeComplex K rank)
    (h : ∃ t ∈ K.faces, p.weight.support ⊆ t ∧ q.weight.support ⊆ t) (s u : Set.Icc (0 : ℝ) 1) :
    coordDist (mix p q h s) (mix p q h u) = |(s : ℝ) - u| * coordDist p q := by
  have hc : ∀ (r : Set.Icc (0 : ℝ) 1) i,
      coord (mix p q h r) i = (1 - (r : ℝ)) * coord p i + (r : ℝ) * coord q i := fun r i => by
    have e : ∀ x : OrthoschemeComplex K rank,
        coord x i = x.weight.sum fun v a => a * (if i < rank v then 1 else 0) := fun x => by
      simp [coord]
    rw [e, e, e, sum_mix]
  simp only [coordDist, hc]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _), mul_finsum]
  congr 1
  exact finsum_congr fun i => by ring

end FurtherTheory.Orthoscheme
