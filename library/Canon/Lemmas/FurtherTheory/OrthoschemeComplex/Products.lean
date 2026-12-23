/-
Orthoscheme complexes of products of graded posets.
-/
import Canon.Lemmas.FurtherTheory.OrthoschemeComplex.Segments
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# The orthoscheme complex of a product

For posets `P` and `Q` with monotone ranks, pushing the weights of a point of the complex of
`P × Q` to the two factors is an isometry onto the product of the two complexes with the
Euclidean combination of their metrics.
-/

open scoped ENNReal

namespace FurtherTheory.Orthoscheme

open Geometry Geometry.OrthoschemeComplex

/-- The total weight of the elements below `a`. -/
noncomputable def below {P : Type*} [PartialOrder P] (w : P →₀ ℝ) (a : P) : ℝ :=
  open Classical in w.sum fun v r => if v ≤ a then r else 0

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- A nonnegative weight on a chain of a product has the least of the weights below `a` and below
`b` below the pair. -/
theorem below_prod {w : P × Q →₀ ℝ} (hw : ∀ S, 0 ≤ w S)
    (hc : ∀ S ∈ w.support, ∀ T ∈ w.support, S ≤ T ∨ T ≤ S) (a : P) (b : Q) :
    below w (a, b) = min (below (w.mapDomain Prod.fst) a) (below (w.mapDomain Prod.snd) b) := by
  classical
  have e1 : below (w.mapDomain Prod.fst) a = ∑ S ∈ w.support, if S.1 ≤ a then w S else 0 := by
    rw [below, Finsupp.sum_mapDomain_index (fun _ => by simp) fun _ _ _ => by split_ifs <;> simp]
    rfl
  have e2 : below (w.mapDomain Prod.snd) b = ∑ S ∈ w.support, if S.2 ≤ b then w S else 0 := by
    rw [below, Finsupp.sum_mapDomain_index (fun _ => by simp) fun _ _ _ => by split_ifs <;> simp]
    rfl
  have e : below w (a, b) = ∑ S ∈ w.support, if S.1 ≤ a ∧ S.2 ≤ b then w S else 0 :=
    Finset.sum_congr rfl fun S _ => by split_ifs <;> first | rfl | (simp_all [Prod.le_def])
  rw [e, e1, e2]
  rcases em (∀ S ∈ w.support, S.1 ≤ a → S.2 ≤ b) with h | h
  · rw [min_eq_left (Finset.sum_le_sum fun S hS => by
      split_ifs with h1 h2 h2
      exacts [le_rfl, absurd (h S hS h1) h2, hw S, le_rfl])]
    exact Finset.sum_congr rfl fun S hS => if_congr ⟨And.left, fun h1 => ⟨h1, h S hS h1⟩⟩ rfl rfl
  · push Not at h
    obtain ⟨T, hT, hTa, hTb⟩ := h
    have h' : ∀ S ∈ w.support, S.2 ≤ b → S.1 ≤ a := fun S hS hSb => by
      rcases hc S hS T hT with h1 | h1
      exacts [h1.1.trans hTa, absurd (h1.2.trans hSb) hTb]
    rw [min_eq_right (Finset.sum_le_sum fun S hS => by
      split_ifs with h1 h2 h2
      exacts [le_rfl, absurd (h' S hS h1) h2, hw S, le_rfl])]
    exact Finset.sum_congr rfl fun S hS => if_congr ⟨And.right, fun h1 => ⟨h' S hS h1, h1⟩⟩ rfl rfl

omit [PartialOrder Q] in
/-- A weight is determined by its totals below each element. -/
theorem eq_of_below_eq {w w' : P →₀ ℝ} (h : ∀ a, below w a = below w' a) : w = w' := by
  classical
  by_contra hne
  have hne' : (w - w').support.Nonempty := Finsupp.support_nonempty_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨a, ha⟩ := (w - w').support.exists_minimal hne'
  refine Finsupp.mem_support_iff.1 ha.1 ?_
  have hd : below (w - w') a = 0 := by
    simp only [below]
    rw [Finsupp.sum_sub_index fun _ _ _ => by split_ifs <;> simp]
    exact sub_eq_zero.2 (h a)
  rw [below, Finsupp.sum, Finset.sum_eq_single_of_mem a ha.1 fun v hv hva => ?_,
    if_pos le_rfl] at hd
  · exact hd
  · exact if_neg fun hle => hva (le_antisymm hle (ha.2 hv hle))

/-- Two nonnegative weights of one total on chains are the two shadows of a weight on a chain of
pairs of their elements. -/
theorem exists_chain_coupling (n : ℕ) : ∀ (p : P →₀ ℝ) (q : Q →₀ ℝ),
    p.support.card + q.support.card ≤ n → (∀ a, 0 ≤ p a) → (∀ b, 0 ≤ q b) →
    (∀ a ∈ p.support, ∀ a' ∈ p.support, a ≤ a' ∨ a' ≤ a) →
    (∀ b ∈ q.support, ∀ b' ∈ q.support, b ≤ b' ∨ b' ≤ b) →
    (p.sum fun _ r => r) = (q.sum fun _ r => r) →
    ∃ w : P × Q →₀ ℝ, (∀ S, 0 ≤ w S) ∧ (∀ S ∈ w.support, ∀ T ∈ w.support, S ≤ T ∨ T ≤ S) ∧
      (∀ S ∈ w.support, S.1 ∈ p.support ∧ S.2 ∈ q.support) ∧
      w.mapDomain Prod.fst = p ∧ w.mapDomain Prod.snd = q := by
  classical
  induction n with
  | zero =>
    intro p q hn _ _ _ _ _
    obtain ⟨hp, hq⟩ : p = 0 ∧ q = 0 :=
      ⟨Finsupp.card_support_eq_zero.1 (by omega), Finsupp.card_support_eq_zero.1 (by omega)⟩
    exact ⟨0, by simp, by simp, by simp, by simp [hp], by simp [hq]⟩
  | succ n ih =>
    intro p q hn hp hq hpc hqc hsum
    rcases eq_or_ne p 0 with rfl | hp0
    · have hq0 : q = 0 := by
        ext b
        rw [Finsupp.sum_zero_index] at hsum
        by_contra hb
        exact hb ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => hq b).1 hsum.symm b
          (Finsupp.mem_support_iff.2 hb))
      exact ⟨0, by simp, by simp, by simp, by simp, by simp [hq0]⟩
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [Finsupp.sum_zero_index] at hsum
      exact hp0 (Finsupp.ext fun a => by
        by_contra ha
        exact ha ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => hp a).1 hsum a
          (Finsupp.mem_support_iff.2 ha)))
    obtain ⟨a, ha⟩ := p.support.exists_minimal (Finsupp.support_nonempty_iff.2 hp0)
    obtain ⟨b, hb⟩ := q.support.exists_minimal (Finsupp.support_nonempty_iff.2 hq0)
    have hale : ∀ x ∈ p.support, a ≤ x := fun x hx =>
      (hpc a ha.1 x hx).elim id fun h => ha.2 hx h
    have hble : ∀ x ∈ q.support, b ≤ x := fun x hx =>
      (hqc b hb.1 x hx).elim id fun h => hb.2 hx h
    set m := min (p a) (q b) with hm
    set p' := p - Finsupp.single a m with hp'
    set q' := q - Finsupp.single b m with hq'
    have hsp : p'.support ⊆ p.support := fun x hx => by
      rw [Finsupp.mem_support_iff] at hx ⊢
      by_contra h0
      refine hx ?_
      rcases eq_or_ne x a with rfl | hxa
      · exact absurd h0 (Finsupp.mem_support_iff.1 ha.1)
      · simp [hp', h0, hxa]
    have hsq : q'.support ⊆ q.support := fun x hx => by
      rw [Finsupp.mem_support_iff] at hx ⊢
      by_contra h0
      refine hx ?_
      rcases eq_or_ne x b with rfl | hxb
      · exact absurd h0 (Finsupp.mem_support_iff.1 hb.1)
      · simp [hq', h0, hxb]
    have hcard : p'.support.card + q'.support.card ≤ n := by
      have h1 := Finset.card_le_card hsp
      have h2 := Finset.card_le_card hsq
      rcases min_choice (p a) (q b) with h | h
      · have : a ∉ p'.support := by simp [hp', hm, h]
        have := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsp).2 ⟨a, ha.1, this⟩)
        omega
      · have : b ∉ q'.support := by simp [hq', hm, h]
        have := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsq).2 ⟨b, hb.1, this⟩)
        omega
    have hp0' : ∀ x, 0 ≤ p' x := fun x => by
      rcases eq_or_ne x a with rfl | h
      · simp [hp', hm]
      · simp [hp', h, hp x]
    have hq0' : ∀ x, 0 ≤ q' x := fun x => by
      rcases eq_or_ne x b with rfl | h
      · simp [hq', hm]
      · simp [hq', h, hq x]
    obtain ⟨w, hw0, hwc, hwmem, hw1, hw2⟩ := ih p' q' hcard hp0' hq0'
      (fun x hx y hy => hpc x (hsp hx) y (hsp hy)) (fun x hx y hy => hqc x (hsq hx) y (hsq hy))
      (by
        rw [hp', hq', Finsupp.sum_sub_index fun _ _ _ => rfl,
          Finsupp.sum_sub_index fun _ _ _ => rfl,
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, hsum])
    have hsupp : ∀ S ∈ (w + Finsupp.single (a, b) m).support, S ∈ w.support ∨ S = (a, b) :=
      fun S hS => (Finset.mem_union.1 (Finsupp.support_add hS)).imp id
        fun h => Finset.mem_singleton.1 (Finsupp.support_single_subset h)
    have hmem : ∀ S ∈ (w + Finsupp.single (a, b) m).support,
        S.1 ∈ p.support ∧ S.2 ∈ q.support := fun S hS => by
      rcases hsupp S hS with h | rfl
      exacts [⟨hsp (hwmem S h).1, hsq (hwmem S h).2⟩, ⟨ha.1, hb.1⟩]
    refine ⟨w + Finsupp.single (a, b) m, fun S => ?_, fun S hS T hT => ?_, hmem, ?_, ?_⟩
    · rw [Finsupp.add_apply, Finsupp.single_apply]
      split_ifs
      exacts [add_nonneg (hw0 S) (le_min (hp a) (hq b)), by simpa using hw0 S]
    · rcases hsupp S hS with h | rfl <;> rcases hsupp T hT with h' | rfl
      · exact hwc S h T h'
      · exact Or.inr ⟨hale _ (hsp (hwmem S h).1), hble _ (hsq (hwmem S h).2)⟩
      · exact Or.inl ⟨hale _ (hsp (hwmem T h').1), hble _ (hsq (hwmem T h').2)⟩
      · exact Or.inl le_rfl
    · rw [Finsupp.mapDomain_add, hw1, Finsupp.mapDomain_single, hp', sub_add_cancel]
    · rw [Finsupp.mapDomain_add, hw2, Finsupp.mapDomain_single, hq', sub_add_cancel]

/-- `below` is linear in the weight. -/
theorem below_smul_add (u v : P →₀ ℝ) (c d : ℝ) (a : P) :
    below (c • u + d • v) a = c * below u a + d * below v a := by
  classical
  rw [below, below, below, Finsupp.sum_add_index' (fun _ => by simp)
    (fun _ _ _ => by split_ifs <;> simp), Finsupp.sum_smul_index (fun _ => by simp),
    Finsupp.sum_smul_index (fun _ => by simp), Finsupp.mul_sum, Finsupp.mul_sum]
  simp only [mul_ite, mul_zero]

variable {KP : AbstractSimplicialComplex P} {KQ : AbstractSimplicialComplex Q}
  {K : AbstractSimplicialComplex (P × Q)} {g : P → ℤ} {h : Q → ℤ} {r : P × Q → ℤ}

/-- The hypotheses: the three complexes are those of all chains and the ranks are monotone and
add up in the product. -/
structure IsProduct (KP : AbstractSimplicialComplex P) (KQ : AbstractSimplicialComplex Q)
    (K : AbstractSimplicialComplex (P × Q)) (g : P → ℤ) (h : Q → ℤ) (r : P × Q → ℤ) : Prop where
  left : ∀ t, t ∈ KP.faces ↔ t.Nonempty ∧ ∀ a ∈ t, ∀ b ∈ t, a ≤ b ∨ b ≤ a
  right : ∀ t, t ∈ KQ.faces ↔ t.Nonempty ∧ ∀ a ∈ t, ∀ b ∈ t, a ≤ b ∨ b ≤ a
  prod : ∀ t, t ∈ K.faces ↔ t.Nonempty ∧ ∀ a ∈ t, ∀ b ∈ t, a ≤ b ∨ b ≤ a
  monotone_left : Monotone g
  monotone_right : Monotone h
  rank_eq : ∀ a b, r (a, b) = g a + h b

variable (H : IsProduct KP KQ K g h r)

open scoped Classical in
/-- The shadow of a point in the first factor. -/
noncomputable def fstPoint (x : OrthoschemeComplex K r) : OrthoschemeComplex KP g :=
  map Prod.fst (fun t ht => ⟨t.image Prod.fst, (H.left _).2
    ⟨((H.prod t).1 ht).1.image _, fun a ha b hb => by
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hb
      exact (((H.prod t).1 ht).2 S hS T hT).imp (fun h => h.1) fun h => h.1⟩,
    fun S hS => Finset.mem_image_of_mem _ hS⟩) x

open scoped Classical in
/-- The shadow of a point in the second factor. -/
noncomputable def sndPoint (x : OrthoschemeComplex K r) : OrthoschemeComplex KQ h :=
  map Prod.snd (fun t ht => ⟨t.image Prod.snd, (H.right _).2
    ⟨((H.prod t).1 ht).1.image _, fun a ha b hb => by
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hb
      exact (((H.prod t).1 ht).2 S hS T hT).imp (fun h => h.2) fun h => h.2⟩,
    fun S hS => Finset.mem_image_of_mem _ hS⟩) x

/-- The squared distance in coordinates of the images of two points under a map of vertices, as a
quadratic form in their weights. -/
theorem sq_coordDist_shadow {U W : Type*} {J : AbstractSimplicialComplex U}
    {L : AbstractSimplicialComplex W} {rk' : U → ℤ} {rk : W → ℤ} (f : U → W)
    {x y : OrthoschemeComplex J rk'} {t : Finset U} (hx : x.weight.support ⊆ t)
    (hy : y.weight.support ⊆ t) (u v : OrthoschemeComplex L rk)
    (hu : u.weight = x.weight.mapDomain f) (hv : v.weight = y.weight.mapDomain f) :
    coordDist u v ^ 2 = ∑ S ∈ t, ∑ T ∈ t,
      (x.weight S - y.weight S) * (x.weight T - y.weight T) *
        (min (rk (f S)) (rk (f T)) : ℤ) := by
  classical
  have hsub : ∀ (z : U →₀ ℝ), z.support ⊆ t → (z.mapDomain f).support ⊆ t.image f :=
    fun z hz => Finsupp.mapDomain_support.trans (Finset.image_subset_image hz)
  rw [sq_coordDist_eq_sum_min (hu ▸ hsub _ hx) (hv ▸ hsub _ hy)]
  have hd : ∀ φ : W → ℝ, ∑ a ∈ t.image f, (u.weight a - v.weight a) * φ a =
      ∑ S ∈ t, (x.weight S - y.weight S) * φ (f S) := fun φ => by
    simp only [sub_mul, Finset.sum_sub_distrib, hu, hv]
    rw [← Finsupp.sum_of_support_subset _ (hsub _ hx) (fun a z => z * φ a) fun a _ => zero_mul _,
      ← Finsupp.sum_of_support_subset _ (hsub _ hy) (fun a z => z * φ a) fun a _ => zero_mul _,
      Finsupp.sum_mapDomain_index (fun a => zero_mul _) (fun a _ _ => add_mul _ _ _),
      Finsupp.sum_mapDomain_index (fun a => zero_mul _) (fun a _ _ => add_mul _ _ _),
      Finsupp.sum_of_support_subset _ hx (fun S z => z * φ (f S)) fun S _ => zero_mul _,
      Finsupp.sum_of_support_subset _ hy (fun S z => z * φ (f S)) fun S _ => zero_mul _]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hd fun a => ∑ b ∈ t.image f, (u.weight b - v.weight b) * (min (rk a) (rk b) : ℤ)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hd fun b => ((min (rk (f S)) (rk b) : ℤ) : ℝ)]

/-- In a chain of pairs the squared distance in coordinates is the sum of those of the shadows. -/
theorem sq_coordDist_prod {x y : OrthoschemeComplex K r} {t : Finset (P × Q)} (ht : t ∈ K.faces)
    (hx : x.weight.support ⊆ t) (hy : y.weight.support ⊆ t) :
    coordDist x y ^ 2 = coordDist (fstPoint H x) (fstPoint H y) ^ 2 +
      coordDist (sndPoint H x) (sndPoint H y) ^ 2 := by
  classical
  rw [sq_coordDist_eq_sum_min hx hy,
    sq_coordDist_shadow Prod.fst hx hy (fstPoint H x) (fstPoint H y) rfl rfl,
    sq_coordDist_shadow Prod.snd hx hy (sndPoint H x) (sndPoint H y) rfl rfl,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [← mul_add, ← Int.cast_add]
  congr 2
  obtain ⟨a, b⟩ := S
  obtain ⟨c, d⟩ := T
  rw [H.rank_eq, H.rank_eq]
  dsimp only at *
  rcases ((H.prod t).1 ht).2 _ hS _ hT with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : g a ≤ g c := H.monotone_left h1
    have : h b ≤ h d := H.monotone_right h2
    omega
  · have : g c ≤ g a := H.monotone_left h1
    have : h d ≤ h b := H.monotone_right h2
    omega

/-- The shadows determine the point. -/
theorem prod_ext {x y : OrthoschemeComplex K r} (h1 : fstPoint H x = fstPoint H y)
    (h2 : sndPoint H x = sndPoint H y) : x = y := by
  refine OrthoschemeComplex.Point.ext (eq_of_below_eq fun ⟨a, b⟩ => ?_)
  rw [below_prod x.weight_nonneg ((H.prod _).1 x.support_mem).2,
    below_prod y.weight_nonneg ((H.prod _).1 y.support_mem).2,
    show x.weight.mapDomain Prod.fst = y.weight.mapDomain Prod.fst from congrArg Point.weight h1,
    show x.weight.mapDomain Prod.snd = y.weight.mapDomain Prod.snd from congrArg Point.weight h2]

/-- Every pair of points of the factors is the pair of shadows of a point. -/
theorem exists_prodPoint (p : OrthoschemeComplex KP g) (q : OrthoschemeComplex KQ h) :
    ∃ x : OrthoschemeComplex K r, fstPoint H x = p ∧ sndPoint H x = q := by
  obtain ⟨w, hw0, hwc, -, hw1, hw2⟩ := exists_chain_coupling _ p.weight q.weight le_rfl
    p.weight_nonneg q.weight_nonneg ((H.left _).1 p.support_mem).2
    ((H.right _).1 q.support_mem).2 (p.sum_weight.trans q.sum_weight.symm)
  have hs : (w.sum fun _ r => r) = 1 := by
    rw [← Finsupp.sum_mapDomain_index (h := fun _ r => r) (f := Prod.fst) (fun _ => rfl)
      (fun _ _ _ => rfl), hw1]
    exact p.sum_weight
  exact ⟨⟨w, hw0, hs, (H.prod _).2 ⟨Finsupp.support_nonempty_iff.2 fun h0 => by simp [h0] at hs,
    hwc⟩⟩, OrthoschemeComplex.Point.ext hw1, OrthoschemeComplex.Point.ext hw2⟩

omit [PartialOrder Q] in
/-- A pair of elements of two chains with totals below them in opposite orders is the only
obstruction to a common chain. -/
theorem below_lt_of_crossing {Q : Type*} [PartialOrder Q] {w : P × Q →₀ ℝ} (hw : ∀ S, 0 ≤ w S)
    (hc : ∀ S ∈ w.support, ∀ T ∈ w.support, S ≤ T ∨ T ≤ S) {S : P × Q} (hS : S ∈ w.support)
    {a : P} {d : Q} (ha : S.1 ≤ a) (hd : ¬ S.2 ≤ d) :
    below (w.mapDomain Prod.snd) d < below (w.mapDomain Prod.fst) a := by
  classical
  rw [below, below,
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp),
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp)]
  refine Finset.sum_lt_sum (fun T hT => ?_) ⟨S, hS, ?_⟩
  · dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · rcases hc S hS T hT with h | h
      exacts [absurd (h.2.trans h1) hd, absurd (h.1.trans ha) h2]
    · exact hw T
    · exact le_rfl
  · dsimp only
    rw [if_neg hd, if_pos ha]
    exact (hw S).lt_of_ne (Finsupp.mem_support_iff.1 hS).symm

include H in
/-- Points whose shadows lie in two chains lie in one chain unless two totals below elements of
these chains stand in opposite orders. -/
theorem exists_face_of_no_crossing {x y : OrthoschemeComplex K r} {t₁ : Finset P} {t₂ : Finset Q}
    (ht₁ : t₁ ∈ KP.faces) (ht₂ : t₂ ∈ KQ.faces)
    (hx1 : ∀ S ∈ x.weight.support, S.1 ∈ t₁ ∧ S.2 ∈ t₂)
    (hy1 : ∀ S ∈ y.weight.support, S.1 ∈ t₁ ∧ S.2 ∈ t₂)
    (hno : ∀ a ∈ t₁, ∀ b ∈ t₂,
      let dx := below (fstPoint H x).weight a - below (sndPoint H x).weight b
      let dy := below (fstPoint H y).weight a - below (sndPoint H y).weight b
      ¬ (dx < 0 ∧ 0 < dy) ∧ ¬ (0 < dx ∧ dy < 0)) :
    ∃ t ∈ K.faces, x.weight.support ⊆ t ∧ y.weight.support ⊆ t := by
  classical
  obtain ⟨hne, hxc⟩ := (H.prod _).1 x.support_mem
  obtain ⟨-, hyc⟩ := (H.prod _).1 y.support_mem
  have hxy : ∀ S ∈ x.weight.support, ∀ T ∈ y.weight.support, S ≤ T ∨ T ≤ S := by
    intro S hS T hT
    by_contra hne'
    obtain ⟨hST, hTS⟩ := not_or.1 hne'
    rcases ((H.left _).1 ht₁).2 _ (hx1 S hS).1 _ (hy1 T hT).1 with h1 | h1
    · have h2 : ¬ S.2 ≤ T.2 := fun h2 => hST ⟨h1, h2⟩
      have h3 : T.2 ≤ S.2 := ((((H.right _).1 ht₂).2 _ (hx1 S hS).2 _ (hy1 T hT).2)).resolve_left h2
      have h4 : ¬ T.1 ≤ S.1 := fun h4 => hTS ⟨h4, h3⟩
      have hA := below_lt_of_crossing x.weight_nonneg hxc hS le_rfl h2
      have hB : below (y.weight.mapDomain Prod.fst) S.1 < below (y.weight.mapDomain Prod.snd) T.2 :=
        by
        have := below_lt_of_crossing (w := (y.weight.mapDomain Prod.swap))
          (fun U => by
            rw [show U = Prod.swap (U.2, U.1) from rfl,
              Finsupp.mapDomain_apply Prod.swap_injective]
            exact y.weight_nonneg _)
          (fun U hU U' hU' => by
            obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hU)
            obtain ⟨V', hV', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hU')
            exact (hyc V hV V' hV').imp Prod.swap_le_swap.2 Prod.swap_le_swap.2)
          (S := T.swap) (by
            rw [Finsupp.mapDomain_support_of_injective Prod.swap_injective]
            exact Finset.mem_image_of_mem _ hT) (a := T.2) (d := S.1) le_rfl h4
        rwa [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp,
          show Prod.fst ∘ Prod.swap = (Prod.snd : P × Q → Q) from rfl,
          show Prod.snd ∘ Prod.swap = (Prod.fst : P × Q → P) from rfl] at this
      exact (hno S.1 (hx1 S hS).1 T.2 (hy1 T hT).2).2 ⟨sub_pos.2 hA, sub_neg.2 hB⟩
    · have h2 : ¬ T.2 ≤ S.2 := fun h2 => hTS ⟨h1, h2⟩
      have h3 : S.2 ≤ T.2 :=
        ((((H.right _).1 ht₂).2 _ (hx1 S hS).2 _ (hy1 T hT).2)).resolve_right h2
      have h4 : ¬ S.1 ≤ T.1 := fun h4 => hST ⟨h4, h3⟩
      have hA := below_lt_of_crossing y.weight_nonneg hyc hT le_rfl h2
      have hB : below (x.weight.mapDomain Prod.fst) T.1 < below (x.weight.mapDomain Prod.snd) S.2 :=
        by
        have := below_lt_of_crossing (w := (x.weight.mapDomain Prod.swap))
          (fun U => by
            rw [show U = Prod.swap (U.2, U.1) from rfl,
              Finsupp.mapDomain_apply Prod.swap_injective]
            exact x.weight_nonneg _)
          (fun U hU U' hU' => by
            obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hU)
            obtain ⟨V', hV', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hU')
            exact (hxc V hV V' hV').imp Prod.swap_le_swap.2 Prod.swap_le_swap.2)
          (S := S.swap) (by
            rw [Finsupp.mapDomain_support_of_injective Prod.swap_injective]
            exact Finset.mem_image_of_mem _ hS) (a := S.2) (d := T.1) le_rfl h4
        rwa [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp,
          show Prod.fst ∘ Prod.swap = (Prod.snd : P × Q → Q) from rfl,
          show Prod.snd ∘ Prod.swap = (Prod.fst : P × Q → P) from rfl] at this
      exact (hno T.1 (hy1 T hT).1 S.2 (hx1 S hS).2).1 ⟨sub_neg.2 hB, sub_pos.2 hA⟩
  refine ⟨x.weight.support ∪ y.weight.support, (H.prod _).2
    ⟨hne.mono Finset.subset_union_left, fun S hS T hT => ?_⟩,
    Finset.subset_union_left, Finset.subset_union_right⟩
  rcases Finset.mem_union.1 hS with h1 | h1 <;> rcases Finset.mem_union.1 hT with h2 | h2
  exacts [hxc S h1 T h2, hxy S h1 T h2, (hxy T h2 S h1).symm, hyc S h1 T h2]

/-- The weight below an element of a dividing point of a segment. -/
theorem below_mix {KP : AbstractSimplicialComplex P} {g : P → ℤ}
    (p q : OrthoschemeComplex KP g)
    (hpq : ∃ t ∈ KP.faces, p.weight.support ⊆ t ∧ q.weight.support ⊆ t)
    (s : Set.Icc (0 : ℝ) 1) (a : P) :
    below (mix p q hpq s).weight a =
      (1 - (s : ℝ)) * below p.weight a + (s : ℝ) * below q.weight a :=
  below_smul_add _ _ _ _ _

/-- A nonnegative weight keeps the image of each element of its support. -/
theorem apply_mem_support_mapDomain {U W : Type*} {w : U →₀ ℝ} (hw : ∀ v, 0 ≤ w v) {v : U}
    (hv : v ∈ w.support) (f : U → W) : f v ∈ (w.mapDomain f).support := by
  classical
  rw [Finsupp.mem_support_iff, Finsupp.mapDomain, Finsupp.sum_apply]
  refine ((hw v).lt_of_ne (Finsupp.mem_support_iff.1 hv).symm |>.trans_le (le_trans (by simp)
    (Finset.single_le_sum (f := fun u => Finsupp.single (f u) (w u) (f v)) (fun u _ => ?_) hv))).ne'
  rw [Finsupp.single_apply]
  split_ifs
  exacts [hw u, le_rfl]

include H in
/-- Two points whose shadows lie pairwise in simplices are at most as far apart as the two
segments taken together. -/
theorem edist_le_of_segments {x y : OrthoschemeComplex K r} {t₁ : Finset P} {t₂ : Finset Q}
    (ht₁ : t₁ ∈ KP.faces) (ht₂ : t₂ ∈ KQ.faces)
    (hx1 : (fstPoint H x).weight.support ⊆ t₁) (hy1 : (fstPoint H y).weight.support ⊆ t₁)
    (hx2 : (sndPoint H x).weight.support ⊆ t₂) (hy2 : (sndPoint H y).weight.support ⊆ t₂) :
    edist x y ≤ ENNReal.ofReal √(coordDist (fstPoint H x) (fstPoint H y) ^ 2 +
      coordDist (sndPoint H x) (sndPoint H y) ^ 2) := by
  classical
  have h₁ : ∃ t ∈ KP.faces,
      (fstPoint H x).weight.support ⊆ t ∧ (fstPoint H y).weight.support ⊆ t :=
    ⟨t₁, ht₁, hx1, hy1⟩
  have h₂ : ∃ t ∈ KQ.faces,
      (sndPoint H x).weight.support ⊆ t ∧ (sndPoint H y).weight.support ⊆ t :=
    ⟨t₂, ht₂, hx2, hy2⟩
  choose z hz1 hz2 using fun s : ℝ => exists_prodPoint H
    (mix _ _ h₁ (Set.projIcc 0 1 zero_le_one s)) (mix _ _ h₂ (Set.projIcc 0 1 zero_le_one s))
  have e0 : z 0 = x := prod_ext H
    (by rw [hz1, Set.projIcc_left]; exact (mix_ends h₁).1)
    (by rw [hz2, Set.projIcc_left]; exact (mix_ends h₂).1)
  have e1 : z 1 = y := prod_ext H
    (by rw [hz1, Set.projIcc_right]; exact (mix_ends h₁).2)
    (by rw [hz2, Set.projIcc_right]; exact (mix_ends h₂).2)
  have key := edist_le_of_path z (t₁ ×ˢ t₂)
    (fun ab => below (fstPoint H x).weight ab.1 - below (sndPoint H x).weight ab.2)
    (fun ab => below (fstPoint H y).weight ab.1 - below (fstPoint H x).weight ab.1 -
      (below (sndPoint H y).weight ab.2 - below (sndPoint H x).weight ab.2))
    (Real.sqrt_nonneg (coordDist (fstPoint H x) (fstPoint H y) ^ 2 +
      coordDist (sndPoint H x) (sndPoint H y) ^ 2))
    fun s u hs hsu hu hno => ?_
  · rwa [e0, e1] at key
  have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs, hsu.trans hu⟩
  have hu' : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.trans hsu, hu⟩
  have hmem : ∀ v, ∀ S ∈ (z v).weight.support, S.1 ∈ t₁ ∧ S.2 ∈ t₂ := fun v S hS => by
    have a1 : S.1 ∈ (fstPoint H (z v)).weight.support :=
      apply_mem_support_mapDomain (z v).weight_nonneg hS Prod.fst
    have a2 : S.2 ∈ (sndPoint H (z v)).weight.support :=
      apply_mem_support_mapDomain (z v).weight_nonneg hS Prod.snd
    rw [hz1] at a1
    rw [hz2] at a2
    exact ⟨support_mix h₁ _ hx1 hy1 a1, support_mix h₂ _ hx2 hy2 a2⟩
  obtain ⟨t, ht, hst, hut⟩ := exists_face_of_no_crossing H ht₁ ht₂ (hmem s) (hmem u)
    fun a ha b hb => by
      have hab := hno (a, b) (Finset.mem_product.2 ⟨ha, hb⟩)
      dsimp only at hab ⊢
      simp only [hz1, hz2, below_mix, Set.projIcc_of_mem _ hs', Set.projIcc_of_mem _ hu']
      constructor <;> rintro ⟨ha', hb'⟩
      · exact hab.1 ⟨by linarith, by linarith⟩
      · exact hab.2 ⟨by linarith, by linarith⟩
  refine (edist_le_coordDist ht hst hut).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  refine (sq_eq_sq₀ (show 0 ≤ coordDist _ _ from Real.sqrt_nonneg _)
    (mul_nonneg (by linarith) (Real.sqrt_nonneg _))).1 ?_
  rw [sq_coordDist_prod H ht hst hut, hz1, hz1, hz2, hz2, coordDist_mix, coordDist_mix,
    Set.projIcc_of_mem _ hs', Set.projIcc_of_mem _ hu', mul_pow (u - s), mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), sq_abs]
  ring

/-- The length of a broken line splits off a point on its first segment. -/
theorem exists_split {V : Type*} {J : AbstractSimplicialComplex V} {rk : V → ℤ}
    (x y : OrthoschemeComplex J rk) (l : List (OrthoschemeComplex J rk)) {L : ℝ} (hL : 0 ≤ L)
    (h : brokenLength x l y = ENNReal.ofReal L) :
    ∃ v, 0 ≤ v ∧ v ≤ L ∧ (l = [] → v = L) ∧
      (∀ w, 0 ≤ w → w ≤ v → ∃ p, (∃ t ∈ J.faces, x.weight.support ⊆ t ∧ p.weight.support ⊆ t ∧
        coordDist x p = w) ∧ brokenLength p l y = ENNReal.ofReal (L - w)) ∧
      (∀ n l', l = n :: l' → (∃ t ∈ J.faces, x.weight.support ⊆ t ∧ n.weight.support ⊆ t ∧
        coordDist x n = v) ∧ brokenLength n l' y = ENNReal.ofReal (L - v)) := by
  classical
  have part : ∀ (n : OrthoschemeComplex J rk) (t : Finset V), t ∈ J.faces →
      x.weight.support ⊆ t → n.weight.support ⊆ t → ∀ w, 0 ≤ w → w ≤ coordDist x n →
      ∃ p, (∃ t ∈ J.faces, x.weight.support ⊆ t ∧ p.weight.support ⊆ t ∧ coordDist x p = w) ∧
        stepLength p n = ENNReal.ofReal (coordDist x n - w) := by
    intro n t ht hx hn w hw hwv
    let h' : ∃ t ∈ J.faces, x.weight.support ⊆ t ∧ n.weight.support ⊆ t := ⟨t, ht, hx, hn⟩
    let a : Set.Icc (0 : ℝ) 1 := ⟨w / coordDist x n, div_nonneg hw (Real.sqrt_nonneg _),
      div_le_one_of_le₀ hwv (Real.sqrt_nonneg _)⟩
    have hp := support_mix h' a hx hn
    have hmul : w / coordDist x n * coordDist x n = w := by
      rcases eq_or_ne (coordDist x n) 0 with h0 | h0
      · rw [h0, mul_zero]
        linarith
      · exact div_mul_cancel₀ _ h0
    refine ⟨mix x n h' a, ⟨t, ht, hx, hp, ?_⟩, ?_⟩
    · have := coordDist_mix x n h' ⟨0, le_rfl, zero_le_one⟩ a
      rw [(mix_ends h').1] at this
      rw [this]
      simp only [a, zero_sub, abs_neg, abs_of_nonneg
        (div_nonneg hw (show 0 ≤ coordDist x n from Real.sqrt_nonneg _))]
      exact hmul
    · rw [stepLength_eq ht hp hn]
      have := coordDist_mix x n h' a ⟨1, zero_le_one, le_rfl⟩
      rw [(mix_ends h').2] at this
      rw [this, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 a.2.2), sub_mul, one_mul, hmul]
  cases l with
  | nil =>
    simp only [brokenLength, stepLength] at h
    split_ifs at h with hf
    · obtain ⟨t, ht, hx, hy⟩ := hf
      rw [ENNReal.ofReal_eq_ofReal_iff (show 0 ≤ coordDist x y from Real.sqrt_nonneg _) hL] at h
      subst h
      refine ⟨_, hL, le_rfl, fun _ => rfl, fun w hw hwv => ?_, fun n l' hc => nomatch hc⟩
      obtain ⟨p, hp, hpy⟩ := part y t ht hx hy w hw hwv
      exact ⟨p, hp, hpy⟩
    · exact absurd h.symm ENNReal.ofReal_ne_top
  | cons n l =>
    simp only [brokenLength] at h
    have hfin := ENNReal.add_ne_top.1 (h ▸ ENNReal.ofReal_ne_top)
    obtain ⟨t, ht, hx, hn⟩ : ∃ t ∈ J.faces, x.weight.support ⊆ t ∧ n.weight.support ⊆ t := by
      by_contra hf
      exact hfin.1 (if_neg hf)
    rw [stepLength_eq ht hx hn] at h
    have hd : 0 ≤ coordDist x n := Real.sqrt_nonneg _
    have hrest : brokenLength n l y = ENNReal.ofReal (L - coordDist x n) := by
      rw [ENNReal.ofReal_sub _ hd, ← h, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
    have hle : coordDist x n ≤ L := (ENNReal.ofReal_le_ofReal_iff hL).1 (h ▸ le_self_add)
    refine ⟨_, hd, hle, by simp, fun w hw hwv => ?_, fun n' l' hc => ?_⟩
    · obtain ⟨p, hp, hpn⟩ := part n t ht hx hn w hw hwv
      refine ⟨p, hp, ?_⟩
      rw [brokenLength, hpn, hrest, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1
      ring
    · obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 hc
      exact ⟨⟨t, ht, hx, hn, rfl⟩, hrest⟩

include H in
/-- A step along one factor costs no more than in that factor. -/
theorem edist_le_of_fst (l : List (OrthoschemeComplex KP g)) :
    ∀ {x y : OrthoschemeComplex K r}, sndPoint H x = sndPoint H y →
      edist x y ≤ brokenLength (fstPoint H x) l (fstPoint H y) := by
  induction l with
  | nil =>
    intro x y h2
    simp only [brokenLength, stepLength]
    split_ifs with hf
    · obtain ⟨t, ht, hx, hy⟩ := hf
      refine (edist_le_of_segments H ht (sndPoint H x).support_mem hx hy subset_rfl
        (by rw [h2])).trans (le_of_eq ?_)
      rw [h2, coordDist_self, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq (show 0 ≤ coordDist _ _ from Real.sqrt_nonneg _)]
    · exact le_top
  | cons n l ih =>
    intro x y h2
    obtain ⟨z, hz1, hz2⟩ := exists_prodPoint H n (sndPoint H x)
    refine (edist_triangle x z y).trans (add_le_add ?_ (hz1 ▸ ih (hz2.trans h2)))
    subst hz1
    simp only [stepLength]
    split_ifs with hf
    · obtain ⟨t, ht, hx, hy⟩ := hf
      refine (edist_le_of_segments H ht (sndPoint H x).support_mem hx hy subset_rfl
        (by rw [hz2])).trans (le_of_eq ?_)
      rw [hz2, coordDist_self, zero_pow two_ne_zero, add_zero,
        Real.sqrt_sq (show 0 ≤ coordDist _ _ from Real.sqrt_nonneg _)]
    · exact le_top

include H in
/-- A step along the other factor costs no more than in that factor. -/
theorem edist_le_of_snd (l : List (OrthoschemeComplex KQ h)) :
    ∀ {x y : OrthoschemeComplex K r}, fstPoint H x = fstPoint H y →
      edist x y ≤ brokenLength (sndPoint H x) l (sndPoint H y) := by
  induction l with
  | nil =>
    intro x y h1
    simp only [brokenLength, stepLength]
    split_ifs with hf
    · obtain ⟨t, ht, hx, hy⟩ := hf
      refine (edist_le_of_segments H (fstPoint H x).support_mem ht subset_rfl (by rw [h1]) hx
        hy).trans (le_of_eq ?_)
      rw [h1, coordDist_self, zero_pow two_ne_zero, zero_add,
        Real.sqrt_sq (show 0 ≤ coordDist _ _ from Real.sqrt_nonneg _)]
    · exact le_top
  | cons n l ih =>
    intro x y h1
    obtain ⟨z, hz1, hz2⟩ := exists_prodPoint H (fstPoint H x) n
    refine (edist_triangle x z y).trans (add_le_add ?_ (hz2 ▸ ih (hz1.trans h1)))
    subst hz2
    simp only [stepLength]
    split_ifs with hf
    · obtain ⟨t, ht, hx, hy⟩ := hf
      refine (edist_le_of_segments H (fstPoint H x).support_mem ht subset_rfl (by rw [hz1]) hx
        hy).trans (le_of_eq ?_)
      rw [hz1, coordDist_self, zero_pow two_ne_zero, zero_add,
        Real.sqrt_sq (show 0 ≤ coordDist _ _ from Real.sqrt_nonneg _)]
    · exact le_top

include H in
/-- Broken lines in the two factors are run through together, each at its own constant speed. -/
theorem edist_le_of_brokenLength (n : ℕ) : ∀ (l₁ : List (OrthoschemeComplex KP g))
    (l₂ : List (OrthoschemeComplex KQ h)) (x y : OrthoschemeComplex K r) (L₁ L₂ : ℝ),
    l₁.length + l₂.length ≤ n → 0 ≤ L₁ → 0 ≤ L₂ →
    brokenLength (fstPoint H x) l₁ (fstPoint H y) = ENNReal.ofReal L₁ →
    brokenLength (sndPoint H x) l₂ (sndPoint H y) = ENNReal.ofReal L₂ →
      edist x y ≤ ENNReal.ofReal √(L₁ ^ 2 + L₂ ^ 2) := by
  induction n with
  | zero =>
    intro l₁ l₂ x y L₁ L₂ hn hL₁ hL₂ h₁ h₂
    obtain ⟨rfl, rfl⟩ : l₁ = [] ∧ l₂ = [] :=
      ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩
    simp only [brokenLength, stepLength] at h₁ h₂
    split_ifs at h₁ h₂ with f₁ f₂
    rotate_left
    · exact absurd h₂.symm ENNReal.ofReal_ne_top
    · exact absurd h₁.symm ENNReal.ofReal_ne_top
    · exact absurd h₁.symm ENNReal.ofReal_ne_top
    obtain ⟨t, ht, hx1, hy1⟩ := f₁
    obtain ⟨u, hu, hx2, hy2⟩ := f₂
    rw [ENNReal.ofReal_eq_ofReal_iff (show 0 ≤ coordDist _ _ from Real.sqrt_nonneg _) hL₁] at h₁
    rw [ENNReal.ofReal_eq_ofReal_iff (show 0 ≤ coordDist _ _ from Real.sqrt_nonneg _) hL₂] at h₂
    exact h₁ ▸ h₂ ▸ edist_le_of_segments H ht hu hx1 hy1 hx2 hy2
  | succ n ih =>
    intro l₁ l₂ x y L₁ L₂ hn hL₁ hL₂ h₁ h₂
    obtain ⟨m, hm1, hm2⟩ := exists_prodPoint H (fstPoint H y) (sndPoint H x)
    have ax1 : edist x m ≤ ENNReal.ofReal L₁ :=
      h₁ ▸ hm1 ▸ edist_le_of_fst H l₁ hm2.symm
    have ax2 : edist m y ≤ ENNReal.ofReal L₂ :=
      h₂ ▸ hm2 ▸ edist_le_of_snd H l₂ hm1
    have ax : edist x y ≤ ENNReal.ofReal (L₁ + L₂) :=
      (edist_triangle x m y).trans ((add_le_add ax1 ax2).trans (ENNReal.ofReal_add hL₁ hL₂).ge)
    rcases hL₁.eq_or_lt with rfl | hp₁
    · simpa [Real.sqrt_sq hL₂] using ax
    rcases hL₂.eq_or_lt with rfl | hp₂
    · simpa [Real.sqrt_sq hL₁] using ax
    obtain ⟨v₁, hv₁, hv₁L, hnil₁, hcut₁, hcons₁⟩ := exists_split _ _ l₁ hL₁ h₁
    obtain ⟨v₂, hv₂, hv₂L, hnil₂, hcut₂, hcons₂⟩ := exists_split _ _ l₂ hL₂ h₂
    have step : ∀ (α : ℝ), 0 ≤ α → α ≤ 1 → ∀ (p : OrthoschemeComplex KP g)
        (q : OrthoschemeComplex KQ h) (m₁ : List (OrthoschemeComplex KP g))
        (m₂ : List (OrthoschemeComplex KQ h)), m₁.length + m₂.length ≤ n →
        (∃ t ∈ KP.faces, (fstPoint H x).weight.support ⊆ t ∧ p.weight.support ⊆ t ∧
          coordDist (fstPoint H x) p = α * L₁) →
        (∃ t ∈ KQ.faces, (sndPoint H x).weight.support ⊆ t ∧ q.weight.support ⊆ t ∧
          coordDist (sndPoint H x) q = α * L₂) →
        brokenLength p m₁ (fstPoint H y) = ENNReal.ofReal (L₁ - α * L₁) →
        brokenLength q m₂ (sndPoint H y) = ENNReal.ofReal (L₂ - α * L₂) →
          edist x y ≤ ENNReal.ofReal √(L₁ ^ 2 + L₂ ^ 2) := by
      intro α hα hα1 p q m₁ m₂ hlen ⟨t, ht, hxt, hpt, hdp⟩ ⟨u, hu, hxu, hqu, hdq⟩ hp hq
      obtain ⟨z, rfl, rfl⟩ := exists_prodPoint H p q
      have hs : ∀ β, 0 ≤ β → √((β * L₁) ^ 2 + (β * L₂) ^ 2) = β * √(L₁ ^ 2 + L₂ ^ 2) :=
        fun β hβ => by
          rw [mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hβ]
      have e1 := edist_le_of_segments H ht hu hxt hpt hxu hqu
      have e2 := ih m₁ m₂ z y ((1 - α) * L₁) ((1 - α) * L₂) hlen
        (mul_nonneg (by linarith) hL₁) (mul_nonneg (by linarith) hL₂)
        (by rw [hp]; ring_nf) (by rw [hq]; ring_nf)
      rw [hdp, hdq, hs α hα] at e1
      rw [hs (1 - α) (by linarith)] at e2
      refine (edist_triangle x z y).trans ((add_le_add e1 e2).trans (le_of_eq ?_))
      rw [← ENNReal.ofReal_add (mul_nonneg hα (Real.sqrt_nonneg _))
        (mul_nonneg (by linarith) (Real.sqrt_nonneg _))]
      congr 1
      ring
    by_cases hc : l₁ ≠ [] ∧ v₁ / L₁ ≤ v₂ / L₂
    · obtain ⟨hne, hle⟩ := hc
      obtain ⟨n₁, m₁, rfl⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨hn₁, hm₁⟩ := hcons₁ n₁ m₁ rfl
      rw [div_le_div_iff₀ hp₁ hp₂] at hle
      obtain ⟨q, hq, hq'⟩ := hcut₂ (v₁ / L₁ * L₂) (by positivity)
        (by rw [div_mul_eq_mul_div, div_le_iff₀ hp₁]; exact hle)
      refine step (v₁ / L₁) (by positivity) ((div_le_one₀ hp₁).2 hv₁L) n₁ q m₁ l₂
        (by simp only [List.length_cons] at hn; omega) ?_ hq ?_ hq'
      · rwa [div_mul_cancel₀ _ hp₁.ne']
      · rwa [div_mul_cancel₀ _ hp₁.ne']
    · have hle : v₂ / L₂ ≤ v₁ / L₁ := by
        by_cases hne : l₁ = []
        · rw [hnil₁ hne, div_self hp₁.ne']
          exact (div_le_one₀ hp₂).2 hv₂L
        · exact (lt_of_not_ge fun hh => hc ⟨hne, hh⟩).le
      rcases eq_or_ne l₂ [] with rfl | hne
      · by_cases hne₁ : l₁ = []
        · subst hne₁
          exact ih [] [] x y L₁ L₂ (by simp) hL₁ hL₂ h₁ h₂
        · rw [hnil₂ rfl, div_self hp₂.ne'] at hle
          exact absurd ⟨hne₁, ((div_le_one₀ hp₁).2 hv₁L).trans (by
            rw [hnil₂ rfl, div_self hp₂.ne'])⟩ hc
      obtain ⟨n₂, m₂, rfl⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨hn₂, hm₂⟩ := hcons₂ n₂ m₂ rfl
      rw [div_le_div_iff₀ hp₂ hp₁] at hle
      obtain ⟨q, hq, hq'⟩ := hcut₁ (v₂ / L₂ * L₁) (by positivity)
        (by rw [div_mul_eq_mul_div, div_le_iff₀ hp₂]; exact hle)
      refine step (v₂ / L₂) (by positivity) ((div_le_one₀ hp₂).2 hv₂L) q n₂ l₁ m₂
        (by simp only [List.length_cons] at hn; omega) hq ?_ hq' ?_
      · rwa [div_mul_cancel₀ _ hp₂.ne']
      · rwa [div_mul_cancel₀ _ hp₂.ne']

include H in
/-- The shadows of the ends of a segment are no farther apart than the segment is long. -/
theorem edist_shadow_le_stepLength (x y : OrthoschemeComplex K r) :
    edist (WithLp.toLp 2 (fstPoint H x, sndPoint H x))
      (WithLp.toLp 2 (fstPoint H y, sndPoint H y)) ≤ stepLength x y := by
  classical
  simp only [stepLength]
  split_ifs with hf
  · obtain ⟨t, ht, hx, hy⟩ := hf
    have a1 : edist (fstPoint H x) (fstPoint H y) ≤
        ENNReal.ofReal (coordDist (fstPoint H x) (fstPoint H y)) := by
      refine edist_le_coordDist ((H.left _).2 ⟨((H.prod t).1 ht).1.image Prod.fst, ?_⟩)
        (Finsupp.mapDomain_support.trans (Finset.image_subset_image hx))
        (Finsupp.mapDomain_support.trans (Finset.image_subset_image hy))
      simp only [Finset.forall_mem_image]
      exact fun S hS T hT => (((H.prod t).1 ht).2 S hS T hT).imp (fun h => h.1) fun h => h.1
    have a2 : edist (sndPoint H x) (sndPoint H y) ≤
        ENNReal.ofReal (coordDist (sndPoint H x) (sndPoint H y)) := by
      refine edist_le_coordDist ((H.right _).2 ⟨((H.prod t).1 ht).1.image Prod.snd, ?_⟩)
        (Finsupp.mapDomain_support.trans (Finset.image_subset_image hx))
        (Finsupp.mapDomain_support.trans (Finset.image_subset_image hy))
      simp only [Finset.forall_mem_image]
      exact fun S hS T hT => (((H.prod t).1 ht).2 S hS T hT).imp (fun h => h.2) fun h => h.2
    rw [WithLp.prod_edist_eq_add (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, WithLp.toLp_fst, WithLp.toLp_snd]
    refine le_trans (ENNReal.rpow_le_rpow (add_le_add (ENNReal.rpow_le_rpow a1 (by norm_num))
      (ENNReal.rpow_le_rpow a2 (by norm_num))) (by norm_num)) (le_of_eq ?_)
    rw [← Real.sqrt_sq (show 0 ≤ coordDist x y from Real.sqrt_nonneg _),
      sq_coordDist_prod H ht hx hy, Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_pow (show 0 ≤ coordDist _ _ from Real.sqrt_nonneg _),
      ENNReal.ofReal_pow (show 0 ≤ coordDist _ _ from Real.sqrt_nonneg _),
      ENNReal.rpow_two, ENNReal.rpow_two]
  · exact le_top

include H in
/-- The distance in a product is the Euclidean combination of the distances of the shadows. -/
theorem edist_prod (x y : OrthoschemeComplex K r) :
    edist x y = edist
      (WithLp.toLp 2 (fstPoint H x, sndPoint H x))
      (WithLp.toLp 2 (fstPoint H y, sndPoint H y)) := by
  classical
  have htwo : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  refine le_antisymm ?_ ?_
  · rw [WithLp.prod_edist_eq_add htwo]
    simp only [ENNReal.toReal_ofNat, WithLp.toLp_fst, WithLp.toLp_snd]
    set e₁ := edist (fstPoint H x) (fstPoint H y) with he₁
    set e₂ := edist (sndPoint H x) (sndPoint H y) with he₂
    rcases eq_or_ne e₁ ⊤ with h1 | h1
    · simp [h1]
    rcases eq_or_ne e₂ ⊤ with h2 | h2
    · simp [h2]
    have hgoal : (e₁ ^ (2 : ℝ) + e₂ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
        ENNReal.ofReal √(e₁.toReal ^ 2 + e₂.toReal ^ 2) := by
      rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal h1, ENNReal.ofReal_toReal h2, ENNReal.rpow_two, ENNReal.rpow_two]
    rw [hgoal]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : (0 : ℝ) < ε := hε
    obtain ⟨l₁, hl₁⟩ := iInf_lt_iff.1 (show lengthDist (fstPoint H x) (fstPoint H y) <
        e₁ + ENNReal.ofReal (ε / 2) from ENNReal.lt_add_right h1 (by simpa using hε'))
    obtain ⟨l₂, hl₂⟩ := iInf_lt_iff.1 (show lengthDist (sndPoint H x) (sndPoint H y) <
        e₂ + ENNReal.ofReal (ε / 2) from ENNReal.lt_add_right h2 (by simpa using hε'))
    obtain ⟨L₁, hL₁, hb₁⟩ : ∃ L, 0 ≤ L ∧
        brokenLength (fstPoint H x) l₁ (fstPoint H y) = ENNReal.ofReal L :=
      ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hl₁.ne_top).symm⟩
    obtain ⟨L₂, hL₂, hb₂⟩ : ∃ L, 0 ≤ L ∧
        brokenLength (sndPoint H x) l₂ (sndPoint H y) = ENNReal.ofReal L :=
      ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hl₂.ne_top).symm⟩
    refine (edist_le_of_brokenLength H _ l₁ l₂ x y L₁ L₂ le_rfl hL₁ hL₂ hb₁ hb₂).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (Real.sqrt_nonneg _) hε'.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have b₁ : L₁ ≤ e₁.toReal + ε / 2 := by
      rw [hb₁, ← ENNReal.ofReal_toReal h1, ← ENNReal.ofReal_add ENNReal.toReal_nonneg
        (by positivity)] at hl₁
      exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hl₁).le
    have b₂ : L₂ ≤ e₂.toReal + ε / 2 := by
      rw [hb₂, ← ENNReal.ofReal_toReal h2, ← ENNReal.ofReal_add ENNReal.toReal_nonneg
        (by positivity)] at hl₂
      exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hl₂).le
    have hS := Real.sq_sqrt (show (0 : ℝ) ≤ e₁.toReal ^ 2 + e₂.toReal ^ 2 by positivity)
    have hS0 := Real.sqrt_nonneg (e₁.toReal ^ 2 + e₂.toReal ^ 2)
    have g₁ : e₁.toReal ≤ √(e₁.toReal ^ 2 + e₂.toReal ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    have g₂ : e₂.toReal ≤ √(e₁.toReal ^ 2 + e₂.toReal ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [mul_nonneg hL₁ hL₁, ENNReal.toReal_nonneg (a := e₁),
      ENNReal.toReal_nonneg (a := e₂)]
  · refine le_iInf fun l => ?_
    induction l generalizing x with
    | nil => exact edist_shadow_le_stepLength H x y
    | cons z l ih =>
      exact (edist_triangle _ (WithLp.toLp 2 (fstPoint H z, sndPoint H z)) _).trans
        (add_le_add (edist_shadow_le_stepLength H x z) (ih z))

include H in
/-- The complex of a product is isometric to the Euclidean product of the complexes. -/
theorem exists_isometryEquiv_prod :
    ∃ e : OrthoschemeComplex K r ≃ WithLp 2 (OrthoschemeComplex KP g × OrthoschemeComplex KQ h),
      (∀ x, (e x).fst.weight = x.weight.mapDomain Prod.fst ∧
        (e x).snd.weight = x.weight.mapDomain Prod.snd) ∧
      ∀ x y, edist (e x) (e y) = edist x y := by
  refine ⟨Equiv.ofBijective (fun x => WithLp.toLp 2 (fstPoint H x, sndPoint H x))
    ⟨fun x y hxy => prod_ext H (congrArg WithLp.fst hxy) (congrArg WithLp.snd hxy), fun pq => ?_⟩,
    fun x => ⟨rfl, rfl⟩, fun x y => (edist_prod H x y).symm⟩
  obtain ⟨x, hx1, hx2⟩ := exists_prodPoint H pq.fst pq.snd
  exact ⟨x, by simp only [hx1, hx2]; rfl⟩

end FurtherTheory.Orthoscheme
