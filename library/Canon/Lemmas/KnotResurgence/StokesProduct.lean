/-
Stokes matrices as ordered products over the Stokes rays.
-/
import Canon.Lemmas.FurtherProofs.StokesIntegrality.HalfPlanes
import Mathlib.Data.Set.Finite.List
import Mathlib.RingTheory.LaurentSeries

/-!
# Stokes matrices as ordered products

The Stokes matrices of the library are written out over chains of singular points.  Garoufalidis,
Gu and Mariño define them as the products, ordered by the arguments, of the automorphisms
`1 + ∑ S_σσ'^(k) q̃^k E_σσ'` of the Stokes rays in a half-plane.  The two definitions agree.

## Main results

* `Resurgence.ExponentialFamily.upperStokesMatrix_eq_orderedProduct`: the matrix `S⁺`.
* `Resurgence.ExponentialFamily.lowerStokesMatrix_eq_orderedProduct`: the matrix `S⁻`.
-/

noncomputable section

open Complex Filter Set FurtherProofs.StokesIntegrality

open scoped Real

namespace Resurgence.ExponentialFamily

variable {J : Type*} (F : ExponentialFamily J)

/-- The points on the open rays of the directions in `s`. -/
def rays (s : Set ℝ) : Set ℂ :=
  {z | ∃ θ ∈ s, ∃ t : ℝ, 0 < t ∧ z = t * Circle.exp θ}

theorem rays_mono {s s' : Set ℝ} (h : s ⊆ s') : rays s ⊆ rays s' :=
  fun _ ⟨θ, hθ, ht⟩ => ⟨θ, h hθ, ht⟩

/-- Two points in a half-plane are ordered as their directions. -/
theorem im_mul_conj_pos_iff {α θ η t s : ℝ} (hθ : θ ∈ Ico α (α + π)) (hη : η ∈ Ico α (α + π))
    (ht : 0 < t) (hs : 0 < s) :
    0 < ((t * Circle.exp θ : ℂ) * (starRingEnd ℂ) (s * Circle.exp η)).im ↔ η < θ := by
  have h : ((t * Circle.exp θ : ℂ) * (starRingEnd ℂ) (s * Circle.exp η)).im =
      t * s * Real.sin (θ - η) := by
    rw [Real.sin_sub]
    simp only [Circle.coe_exp, map_mul, conj_ofReal, mul_im, mul_re, conj_re, conj_im,
      exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, ofReal_re, ofReal_im]
    ring
  rw [h, mul_pos_iff_of_pos_left (mul_pos ht hs)]
  refine ⟨fun h => ?_, fun h => Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 h) ?_⟩
  · by_contra! hle
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := η - θ) (by linarith)
      (by linarith [hη.2, hθ.1])
    rw [← neg_sub, Real.sin_neg] at h
    linarith
  · linarith [hη.1, hθ.2]

theorem upperHalf_eq_rays : upperHalf = rays (Ico 0 π) := by
  ext z
  constructor
  · intro hz
    have h0 : z ≠ 0 := by rintro rfl; simp [upperHalf] at hz
    refine ⟨z.arg, ⟨arg_nonneg_iff.2 ?_, arg_lt_pi_iff.2 ?_⟩, ‖z‖, norm_pos_iff.2 h0, ?_⟩
    · exact hz.elim le_of_lt fun h => h.1.ge
    · exact hz.elim (fun h => .inr h.ne') fun h => .inl h.2.le
    · rw [Circle.coe_exp, norm_mul_exp_arg_mul_I]
  · rintro ⟨θ, ⟨h0, hπ⟩, t, ht, rfl⟩
    simp only [upperHalf, mem_ofPred_eq, Circle.coe_exp, mul_im, mul_re, ofReal_re, ofReal_im,
      exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, zero_mul, add_zero, sub_zero]
    obtain rfl | h0 := h0.eq_or_lt
    · simp [ht]
    · exact .inl (mul_pos ht (Real.sin_pos_of_pos_of_lt_pi h0 hπ))

theorem lowerHalf_eq_rays : lowerHalf = rays (Ico π (2 * π)) := by
  ext z
  have h : z ∈ lowerHalf ↔ -z ∈ upperHalf := by simp [lowerHalf, upperHalf]
  have hc (θ : ℝ) : (Circle.exp (θ + π) : ℂ) = -Circle.exp θ := by
    simp [Circle.coe_exp]
  rw [h, upperHalf_eq_rays]
  constructor
  · rintro ⟨θ, hθ, t, ht, hz⟩
    exact ⟨θ + π, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, t, ht, by
      rw [hc, mul_neg, ← hz, neg_neg]⟩
  · rintro ⟨θ, hθ, t, ht, hz⟩
    refine ⟨θ - π, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, t, ht, ?_⟩
    rw [hz, ← sub_add_cancel θ π, hc, mul_neg, neg_neg, sub_add_cancel]

/-- The empty chain. -/
theorem isChain_nil_iff {H : Set ℂ} {a b : J} {n : ℤ} : F.IsChain H a b n [] ↔ a = b ∧ n = 0 := by
  simp [IsChain, eq_comm]

/-- The first point of a chain. -/
theorem isChain_cons_iff {H : Set ℂ} {a b : J} {n : ℤ} {p : J × ℤ} {c : List (J × ℤ)} :
    F.IsChain H a b n (p :: c) ↔ F.singularPoint a p.1 p.2 ∈ H ∧
      (∀ z ∈ List.zipWith (fun a p => F.singularPoint a p.1 p.2) (p.1 :: c.map Prod.fst) c,
        0 < (F.singularPoint a p.1 p.2 * (starRingEnd ℂ) z).im) ∧
      F.IsChain H p.1 b (n - p.2) c := by
  simp only [IsChain, List.map_cons, List.zipWith_cons_cons, List.sum_cons, List.mem_cons,
    forall_eq_or_imp, List.pairwise_cons, List.getLast_cons (List.cons_ne_nil _ _)]
  rw [eq_sub_iff_add_eq']
  tauto

/-- A chain stays one in every set that holds its points. -/
theorem IsChain.of_forall_mem {F : ExponentialFamily J} {H H' : Set ℂ} {a b : J} {n : ℤ}
    {c : List (J × ℤ)} (h : F.IsChain H a b n c)
    (h' : ∀ z ∈ List.zipWith (fun a p => F.singularPoint a p.1 p.2) (a :: c.map Prod.fst) c,
      z ∈ H') : F.IsChain H' a b n c :=
  ⟨h.1, h.2.1, h', h.2.2.2⟩

/-- The chains with directions in a decreasing list either avoid the first direction or begin on
it. -/
theorem setOf_isChain_cons {α θ : ℝ} {L : List ℝ} (hL : ∀ η ∈ L, η < θ)
    (hα : ∀ η ∈ θ :: L, η ∈ Ico α (α + π)) (a b : J) (n : ℤ) :
    {c | F.IsChain (rays {η | η ∈ θ :: L}) a b n c} = {c | F.IsChain (rays {η | η ∈ L}) a b n c} ∪
      ⋃ p ∈ {p : J × ℤ | F.singularPoint a p.1 p.2 ∈ rays {θ} ∧
        {c | F.IsChain (rays {η | η ∈ L}) p.1 b (n - p.2) c}.Nonempty},
        List.cons p '' {c | F.IsChain (rays {η | η ∈ L}) p.1 b (n - p.2) c} := by
  have hsub : rays {η | η ∈ L} ⊆ rays {η | η ∈ θ :: L} :=
    rays_mono fun η hη => List.mem_cons_of_mem _ hη
  ext c
  obtain - | ⟨p, c⟩ := c
  · simp [isChain_nil_iff]
  have hcons : p :: c ∈ (⋃ p ∈ {p : J × ℤ | F.singularPoint a p.1 p.2 ∈ rays {θ} ∧
        {c | F.IsChain (rays {η | η ∈ L}) p.1 b (n - p.2) c}.Nonempty},
        List.cons p '' {c | F.IsChain (rays {η | η ∈ L}) p.1 b (n - p.2) c}) ↔
      F.singularPoint a p.1 p.2 ∈ rays {θ} ∧ F.IsChain (rays {η | η ∈ L}) p.1 b (n - p.2) c := by
    simp only [mem_iUnion, mem_image, exists_prop]
    constructor
    · rintro ⟨q, hq, c', hc', h⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact ⟨hq.1, hc'⟩
    · exact fun h => ⟨p, ⟨h.1, c, h.2⟩, c, h.2, rfl⟩
  rw [mem_union, hcons]
  constructor
  · intro h
    obtain ⟨⟨η, hη, t, ht, hp⟩, hz, hc⟩ := (isChain_cons_iff F).1 h
    have hc' : F.IsChain (rays {η | η ∈ L}) p.1 b (n - p.2) c := hc.of_forall_mem fun z hz' => by
      obtain ⟨ζ, hζ, s, hs, rfl⟩ := hc.2.2.1 z hz'
      have hlt := hz _ hz'
      rw [hp, im_mul_conj_pos_iff (hα η hη) (hα ζ hζ) ht hs] at hlt
      refine ⟨ζ, (List.mem_cons.1 hζ).resolve_left ?_, s, hs, rfl⟩
      rintro rfl
      exact (List.mem_cons.1 hη).elim (fun h => hlt.ne' h) fun h => hlt.not_gt (hL η h)
    obtain rfl | hη := List.mem_cons.1 hη
    · exact .inr ⟨⟨η, rfl, t, ht, hp⟩, hc'⟩
    · exact .inl ((isChain_cons_iff F).2 ⟨⟨η, hη, t, ht, hp⟩, hz, hc'⟩)
  · rintro (h | ⟨⟨η, rfl, t, ht, hp⟩, hc⟩)
    · exact h.of_forall_mem fun z hz => hsub (h.2.2.1 z hz)
    · refine (isChain_cons_iff F).2 ⟨⟨η, List.mem_cons_self, t, ht, hp⟩, fun z hz => ?_,
        hc.of_forall_mem fun z hz => hsub (hc.2.2.1 z hz)⟩
      obtain ⟨ζ, hζ, s, hs, rfl⟩ := hc.2.2.1 z hz
      rw [hp, im_mul_conj_pos_iff (hα η List.mem_cons_self) (hα ζ (List.mem_cons_of_mem _ hζ)) ht
        hs]
      exact hL ζ hζ

/-- The coefficients of a product of Laurent series, for either sign of the exponents. -/
theorem coeff_mul_eq_finsum {e : ℤ} (he : e * e = 1) (x y : LaurentSeries ℂ) (n : ℤ) :
    (Function.support fun k => x.coeff (e * k) * y.coeff (e * (n - k))).Finite ∧
      (x * y).coeff (e * n) = ∑ᶠ k, x.coeff (e * k) * y.coeff (e * (n - k)) := by
  let s := Finset.antidiagonal x.isPWO_support y.isPWO_support (e * n)
  have hs : (Function.support fun k => x.coeff (e * k) * y.coeff (e * (n - k))) ⊆
      s.image fun ij => e * ij.1 := by
    intro k hk
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hk
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(e * k, e * (n - k)), ?_, ?_⟩)
    · simpa [s, h1, mul_sub] using h2
    · rw [← mul_assoc, he, one_mul]
  refine ⟨(Finset.finite_toSet _).subset hs, ?_⟩
  have hinj (i j : ℤ) (h : e * i = e * j) : i = j := by
    rw [← one_mul i, ← he, mul_assoc, h, ← mul_assoc, he, one_mul]
  rw [finsum_eq_sum_of_support_subset _ hs, HahnSeries.coeff_mul, Finset.sum_image]
  · refine Finset.sum_congr rfl fun ij hij => ?_
    have h := (Finset.mem_antidiagonal.1 hij).2.2
    rw [← mul_assoc, he, one_mul, mul_sub, ← mul_assoc, he, one_mul, ← h, add_sub_cancel_left]
  · intro i hi j hj h
    have h1 := hinj _ _ h
    refine Prod.ext h1 ?_
    have hi' := (Finset.mem_antidiagonal.1 hi).2.2
    have hj' := (Finset.mem_antidiagonal.1 hj).2.2
    omega

/-- A finite set has only finitely many lists without repetitions. -/
theorem finite_setOf_nodup {β : Type*} {K : Set β} (hK : K.Finite) :
    {l : List β | l.Nodup ∧ ∀ q ∈ l, q ∈ K}.Finite := by
  have := hK.to_subtype
  cases nonempty_fintype K
  refine ((List.finite_length_le K (Fintype.card K)).image (List.map Subtype.val)).subset ?_
  rintro l ⟨h, hl⟩
  lift l to List K using hl
  exact ⟨l, (h.of_map _).length_le_card, rfl⟩

/-- Only finitely many singular points have a bounded imaginary part. -/
theorem finite_setOf_abs_im_le [Finite J] (B : ℝ) :
    {q : J × J × ℤ | |(F.singularPoint q.1 q.2.1 q.2.2).im| ≤ B}.Finite := by
  refine (finite_iUnion fun x : J => finite_iUnion fun y : J =>
    Finite.image (fun k => (x, y, k)) (s := {k : ℤ | |(F.singularPoint x y k).im| ≤ B}) ?_).subset
      fun q hq => mem_iUnion.2 ⟨q.1, mem_iUnion.2 ⟨q.2.1, q.2.2, hq, rfl⟩⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (B + |(F.singularPoint x y 0).im|)
  refine (finite_Icc (-N : ℤ) N).subset fun k hk => ?_
  have hk' : |(F.singularPoint x y k).im| ≤ B := hk
  rw [im_singularPoint] at hk'
  have h1 : |2 * π * (k : ℝ)| ≤ N := by
    have h2 := abs_add_le ((F.singularPoint x y 0).im + 2 * π * k) (-(F.singularPoint x y 0).im)
    rw [abs_neg, add_neg_cancel_comm] at h2
    linarith
  have h3 : |(k : ℝ)| ≤ N := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at h1
    nlinarith [abs_nonneg (k : ℝ), Real.two_le_pi]
  have h4 := abs_le.1 h3
  exact ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩

/-- In a half-plane only finitely many chains have given ends and a given degree. -/
theorem finite_setOf_isChain [Finite J] {H : Set ℂ} {e : ℝ} (he : |e| = 1)
    (hH : ∀ z ∈ H, 0 ≤ e * z.im) (a b : J) (n : ℤ) : {c | F.IsChain H a b n c}.Finite := by
  refine ((finite_setOf_nodup (F.finite_setOf_abs_im_le |(F.singularPoint a b n).im|)).image
    (List.map Prod.snd)).subset ?_
  rintro c ⟨hb, hn, hc, hp⟩
  have hsum := sum_points F c a
  rw [hb, hn] at hsum
  have hT : List.zipWith (fun a p => F.singularPoint a p.1 p.2) (a :: c.map Prod.fst) c =
      (List.zip (a :: c.map Prod.fst) c).map fun q => F.singularPoint q.1 q.2.1 q.2.2 := by
    rw [List.zip, List.map_zipWith]
  rw [hT] at hsum hc hp
  refine ⟨List.zip (a :: c.map Prod.fst) c, ⟨List.Nodup.of_map _ (hp.imp fun {z w} h => ?_),
    fun q hq => ?_⟩, List.map_snd_zip (by simp)⟩
  · rintro rfl
    rw [mul_conj, ofReal_im] at h
    exact h.false
  · generalize List.zip (a :: c.map Prod.fst) c = T at *
    have hpos : ∀ y ∈ T.map fun q => e * (F.singularPoint q.1 q.2.1 q.2.2).im, 0 ≤ y := by
      intro y hy
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
      exact hH _ (hc _ (List.mem_map_of_mem hq))
    have hs := map_list_sum (e • imLm) (T.map fun q => F.singularPoint q.1 q.2.1 q.2.2)
    rw [hsum, List.map_map] at hs
    have h := abs_le_abs_of_nonneg (hpos _ (List.mem_map_of_mem hq))
      ((List.single_le_sum hpos _ (List.mem_map_of_mem hq)).trans_eq hs.symm)
    simpa [abs_mul, he] using h

/-- A finite sum over lists, sorted by their first entry. -/
theorem finsum_mem_biUnion_cons {ι : Type*} {C : ι → Set (List ι)} {R : Set ι}
    (hR : ∀ p ∈ R, (C p).Nonempty) (h : (⋃ p ∈ R, List.cons p '' C p).Finite) (f : List ι → ℂ) :
    ∑ᶠ c ∈ ⋃ p ∈ R, List.cons p '' C p, f c = ∑ᶠ p ∈ R, ∑ᶠ c ∈ C p, f (p :: c) := by
  have hfin : R.Finite := by
    refine ((h.image List.head?).preimage (f := some) (Option.some_injective _).injOn).subset ?_
    intro p hp
    obtain ⟨c, hc⟩ := hR p hp
    exact ⟨p :: c, mem_biUnion hp ⟨c, hc, rfl⟩, rfl⟩
  rw [finsum_mem_biUnion _ hfin fun p hp => h.subset (subset_biUnion_of_mem hp)]
  · exact finsum_mem_congr rfl fun p _ => finsum_mem_image fun c _ c' _ h => (List.cons.inj h).2
  · intro p _ q _ hpq
    refine disjoint_left.2 ?_
    rintro _ ⟨c, -, rfl⟩ ⟨c', -, h⟩
    exact hpq (List.cons.inj h).1.symm

open Classical in
/-- **A Stokes matrix of finitely many rays** is their ordered product. -/
theorem coeff_prod_eq_stokesMatrix [Fintype J] {α : ℝ} {e : ℤ} (he : e * e = 1)
    (S : J → J → ℤ → ℂ) {A : ℝ → Matrix J J (LaurentSeries ℂ)}
    (hA : ∀ θ ∈ Ico α (α + π), ∀ a b k, (A θ a b).coeff (e * k) =
      (if a = b ∧ k = 0 then 1 else 0) + if F.singularPoint a b k ∈ rays {θ} then S a b k else 0)
    (hfin : ∀ a b n, {c | F.IsChain (rays (Ico α (α + π))) a b n c}.Finite) (b : J) (L : List ℝ)
    (hL : L.Pairwise (· > ·)) (hα : ∀ θ ∈ L, θ ∈ Ico α (α + π)) (a : J) (n : ℤ) :
    ((L.map A).prod a b).coeff (e * n) = F.stokesMatrix S (rays {η | η ∈ L}) a b n := by
  have hL' (L : List ℝ) (hα : ∀ θ ∈ L, θ ∈ Ico α (α + π)) (a : J) (n : ℤ) :
      {c | F.IsChain (rays {η | η ∈ L}) a b n c}.Finite :=
    (hfin a b n).subset fun c hc => hc.of_forall_mem fun z hz => rays_mono hα (hc.2.2.1 z hz)
  induction L generalizing a n with
  | nil =>
    have h : {c | F.IsChain (rays {η | η ∈ ([] : List ℝ)}) a b n c} =
        if a = b ∧ n = 0 then {[]} else ∅ := by
      ext c
      obtain - | ⟨p, c⟩ := c
      · split_ifs with h <;> simp [isChain_nil_iff, h]
      · refine iff_of_false (fun h => ?_) (by split_ifs <;> simp)
        obtain ⟨⟨η, hη, -⟩, -⟩ := (isChain_cons_iff F).1 h
        exact List.not_mem_nil hη
    rw [stokesMatrix, h]
    have he0 : e * n = 0 ↔ n = 0 := by
      refine ⟨fun h => ?_, fun h => by rw [h, mul_zero]⟩
      rw [← one_mul n, ← he, mul_assoc, h, mul_zero]
    rw [List.map_nil, List.prod_nil, Matrix.one_apply]
    split_ifs with h1 h2 h2
    · rw [HahnSeries.coeff_one, if_pos (he0.2 h2.2), finsum_mem_singleton, chainProduct]
    · rw [HahnSeries.coeff_one, if_neg fun h => h2 ⟨h1, he0.1 h⟩, finsum_mem_empty]
    · exact absurd h2.1 h1
    · rw [HahnSeries.coeff_zero, finsum_mem_empty]
  | cons θ L ih =>
    obtain ⟨hθ, hL⟩ := List.pairwise_cons.1 hL
    have hαL : ∀ θ ∈ L, θ ∈ Ico α (α + π) := fun η hη => hα η (List.mem_cons_of_mem _ hη)
    replace ih := ih hL hαL
    set st := F.stokesMatrix S (rays {η | η ∈ L}) with hst
    have hC := F.setOf_isChain_cons hθ hα a b n
    have h1 : F.stokesMatrix S (rays {η | η ∈ θ :: L}) a b n = st a b n +
        ∑ᶠ p : J × ℤ, (if F.singularPoint a p.1 p.2 ∈ rays {θ} then S a p.1 p.2 else 0) *
          st p.1 b (n - p.2) := by
      have hfin' := hL' (θ :: L) hα a n
      rw [hC] at hfin'
      have hdisj : ∀ p : J × ℤ, F.singularPoint a p.1 p.2 ∈ rays {θ} →
          F.singularPoint a p.1 p.2 ∉ rays {η | η ∈ L} := by
        rintro p ⟨_, rfl, t, ht, hp⟩ ⟨ζ, hζ, s, hs, hp'⟩
        have h := (im_mul_conj_pos_iff (hα _ List.mem_cons_self) (hαL ζ hζ) ht hs).2 (hθ ζ hζ)
        rw [← hp, ← hp', mul_conj, ofReal_im] at h
        exact h.false
      rw [stokesMatrix, hC, finsum_mem_union _ (hL' L hαL a n) (hfin'.subset subset_union_right),
        finsum_mem_biUnion_cons (fun p hp => hp.2) (hfin'.subset subset_union_right)]
      · refine congrArg _ (finsum_congr fun p => ?_)
        rw [finsum_eq_if]
        split_ifs with h h1 h1
        · exact (mul_finsum_mem _ _).symm
        · exact absurd h.1 h1
        · have h0 : {c | F.IsChain (rays {η | η ∈ L}) p.1 b (n - p.2) c} = ∅ :=
            not_nonempty_iff_eq_empty.1 fun h' => h ⟨h1, h'⟩
          rw [hst, stokesMatrix, h0, finsum_mem_empty, mul_zero]
        · rw [zero_mul]
      · refine disjoint_left.2 fun c hc hc' => ?_
        obtain ⟨p, hp, c, -, rfl⟩ := mem_iUnion₂.1 hc'
        exact hdisj p hp.1 ((isChain_cons_iff F).1 hc).1
    rw [h1, List.map_cons, List.prod_cons, Matrix.mul_apply, HahnSeries.coeff_sum]
    have h2 (x : J) := coeff_mul_eq_finsum he (A θ a x) ((L.map A).prod x b) n
    simp only [hA θ (hα θ List.mem_cons_self), ih] at h2
    simp only [fun x => (h2 x).2]
    let N (p : J × ℤ) : ℂ := if F.singularPoint a p.1 p.2 ∈ rays {θ} then S a p.1 p.2 else 0
    let D (p : J × ℤ) : ℂ := if a = p.1 ∧ p.2 = 0 then 1 else 0
    have hg : (Function.support fun p : J × ℤ => (D p + N p) * st p.1 b (n - p.2)).Finite := by
      refine (finite_iUnion fun x => (h2 x).1.image (Prod.mk x)).subset fun p hp => ?_
      exact mem_iUnion.2 ⟨p.1, p.2, hp, rfl⟩
    have hD' (p : J × ℤ) (hp : D p * st p.1 b (n - p.2) ≠ 0) : p = (a, 0) := by
      have h := (mul_ne_zero_iff.1 hp).1
      simp only [D, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
      exact Prod.ext h.1.symm h.2
    have hD : (Function.support fun p : J × ℤ => D p * st p.1 b (n - p.2)).Finite :=
      (finite_singleton (a, 0)).subset hD'
    have hN : (Function.support fun p : J × ℤ => N p * st p.1 b (n - p.2)).Finite := by
      refine (hg.union hD).subset fun p hp => ?_
      by_contra! h
      simp only [mem_union, Function.mem_support, not_or, not_not] at h
      rw [add_mul, h.2, zero_add] at h
      exact hp h.1
    calc _ = ∑ᶠ p : J × ℤ, (D p + N p) * st p.1 b (n - p.2) := by
          rw [finsum_curry _ hg, finsum_eq_sum_of_fintype]
      _ = ∑ᶠ p : J × ℤ, D p * st p.1 b (n - p.2) + ∑ᶠ p : J × ℤ, N p * st p.1 b (n - p.2) := by
          rw [← finsum_add_distrib hD hN]
          exact finsum_congr fun p => add_mul _ _ _
      _ = _ := by
          congr 1
          rw [finsum_eq_single _ (a, 0)]
          · simp [D]
          · exact fun p hp => not_not.1 fun h => hp (hD' p h)

open Classical in /-- **A Stokes matrix is the ordered product over the rays of its half-plane**,
for a half-plane that bounds the exponents from one side. -/
theorem exists_orderedProduct [Fintype J] {α β : ℝ} (hβ : α + π = β) {e : ℤ} (he : e * e = 1)
    (hα : ∀ z ∈ rays (Ico α β), 0 ≤ (e : ℝ) * z.im) (S : J → J → ℤ → ℂ) :
    ∃ A : Ico α β → Matrix J J (LaurentSeries ℂ),
      (∀ θ a b k, (A θ a b).coeff (e * k) = (if a = b ∧ k = 0 then 1 else 0) +
        if ∃ t : ℝ, 0 < t ∧ F.singularPoint a b k = t * Circle.exp θ then S a b k else 0) ∧
      ∀ a b n, ∀ᶠ Θ : Finset (Ico α β) in atTop, F.stokesMatrix S (rays (Ico α β)) a b n =
        (((Θ.sort (· ≥ ·)).map A).prod a b).coeff (e * n) := by
  subst hβ
  have he' : |(e : ℝ)| = 1 := by
    have h : (e : ℝ) * e = 1 := by exact_mod_cast he
    nlinarith [abs_mul_abs_self (e : ℝ), abs_nonneg (e : ℝ)]
  have hbdd (θ : Ico α (α + π)) (a b : J) : BddBelow (Function.support fun m : ℤ =>
      (if a = b ∧ m = 0 then (1 : ℂ) else 0) +
        if F.singularPoint a b (e * m) ∈ rays {θ.1} then S a b (e * m) else 0) := by
    refine ⟨min 0 ⌊-(e * (F.singularPoint a b 0).im) / (2 * π)⌋, fun m hm => ?_⟩
    by_cases h0 : a = b ∧ m = 0
    · exact (min_le_left _ _).trans h0.2.ge
    · by_cases hp : F.singularPoint a b (e * m) ∈ rays {θ.1}
      · refine (min_le_right _ _).trans (Int.cast_le.1 ((Int.floor_le _).trans ?_) : _ ≤ m)
        have h := hα _ (rays_mono (singleton_subset_iff.2 θ.2) hp)
        rw [im_singularPoint] at h
        have h1 : (e : ℝ) * e = 1 := by exact_mod_cast he
        have h2 : (e : ℝ) * ((F.singularPoint a b 0).im + 2 * π * (e * m : ℤ)) =
            e * (F.singularPoint a b 0).im + 2 * π * m * (e * e) := by push_cast; ring
        rw [h2, h1, mul_one] at h
        rw [div_le_iff₀ Real.two_pi_pos]
        linarith
      · exact absurd (by simp [h0, hp]) hm
  let A (θ : Ico α (α + π)) : Matrix J J (LaurentSeries ℂ) := fun a b =>
    HahnSeries.ofSuppBddBelow _ (hbdd θ a b)
  have h0 (k : ℤ) : e * k = 0 ↔ k = 0 := by
    refine ⟨fun h => ?_, fun h => by rw [h, mul_zero]⟩
    rw [← one_mul k, ← he, mul_assoc, h, mul_zero]
  have hA (θ : Ico α (α + π)) (a b : J) (k : ℤ) : (A θ a b).coeff (e * k) =
      (if a = b ∧ k = 0 then 1 else 0) +
        if F.singularPoint a b k ∈ rays {θ.1} then S a b k else 0 := by
    simp only [A, HahnSeries.coeff_ofSuppBddBelow, h0]
    rw [← mul_assoc, he, one_mul]
  have hmem (z : ℂ) (θ : ℝ) : z ∈ rays {θ} ↔ ∃ t : ℝ, 0 < t ∧ z = t * Circle.exp θ := by
    simp [rays]
  refine ⟨A, fun θ a b k => by simp only [hA, hmem], fun a b n => ?_⟩
  have hfin := F.finite_setOf_isChain he' hα
  have : Nonempty (Ico α (α + π)) := ⟨α, left_mem_Ico.2 (lt_add_of_pos_right _ Real.pi_pos)⟩
  choose! d hd using fun (z : ℂ) (hz : z ∈ rays (Ico α (α + π))) =>
    (⟨⟨hz.choose, hz.choose_spec.1⟩, hz.choose, rfl, hz.choose_spec.2⟩ :
      ∃ θ : Ico α (α + π), z ∈ rays {θ.1})
  refine eventually_atTop.2 ⟨(hfin a b n).toFinset.biUnion fun c => (List.map d
    (List.zipWith (fun a p => F.singularPoint a p.1 p.2) (a :: c.map Prod.fst) c)).toFinset,
    fun Θ hΘ => ?_⟩
  let A' (θ : ℝ) : Matrix J J (LaurentSeries ℂ) := if h : θ ∈ Ico α (α + π) then A ⟨θ, h⟩ else 1
  have hA' (θ : Ico α (α + π)) : A' θ = A θ := dif_pos θ.2
  have hL : ((Θ.sort (· ≥ ·)).map Subtype.val).map A' = (Θ.sort (· ≥ ·)).map A := by
    rw [List.map_map]
    exact List.map_congr_left fun θ _ => hA' θ
  have hΘ' : ∀ θ ∈ (Θ.sort (· ≥ ·)).map Subtype.val, θ ∈ Ico α (α + π) := by
    intro θ hθ
    obtain ⟨θ, -, rfl⟩ := List.mem_map.1 hθ
    exact θ.2
  rw [← hL, F.coeff_prod_eq_stokesMatrix he S (α := α) _ hfin b _ _ hΘ' a n]
  · refine finsum_mem_congr (Subset.antisymm (fun c hc => ?_) fun c hc => ?_) fun _ _ => rfl
    · refine IsChain.of_forall_mem hc fun z hz => ?_
      obtain ⟨_, rfl, ht⟩ := hd z (hc.2.2.1 z hz)
      refine ⟨d z, List.mem_map_of_mem ((Finset.mem_sort _).2 (hΘ (Finset.mem_biUnion.2 ?_))), ht⟩
      exact ⟨c, (hfin a b n).mem_toFinset.2 hc, List.mem_toFinset.2 (List.mem_map_of_mem hz)⟩
    · exact IsChain.of_forall_mem hc fun z hz => rays_mono hΘ' (hc.2.2.1 z hz)
  · exact fun θ hθ a b k => by rw [hA' ⟨θ, hθ⟩]; exact hA ⟨θ, hθ⟩ a b k
  · exact List.pairwise_map.2 (Θ.sortedGT_sort.pairwise.imp fun h => h)

open Classical in
/-- **The Stokes matrix `S⁺` is the ordered product over the Stokes rays.**  With `A θ` the matrix
`1 + ∑ S_σσ'^(k) q̃^k E_σσ'` of the ray of direction `θ`, the sum over the singular points on this
ray, as a matrix of Laurent series in `q̃`, the coefficient of `q̃^n` in the product of the `A θ`
over a finite set of directions in `[0, π)`, those of larger argument to the left, is that of `S⁺`
as soon as the set is large enough. -/
theorem upperStokesMatrix_eq_orderedProduct [Fintype J] (S : J → J → ℤ → ℂ) :
    ∃ A : Ico 0 π → Matrix J J (LaurentSeries ℂ),
      (∀ θ σ σ' k, (A θ σ σ').coeff k = (if σ = σ' ∧ k = 0 then 1 else 0) +
        if ∃ t : ℝ, 0 < t ∧ F.singularPoint σ σ' k = t * Circle.exp θ then S σ σ' k else 0) ∧
      ∀ σ σ' n, ∀ᶠ Θ : Finset (Ico 0 π) in atTop,
        F.upperStokesMatrix S σ σ' n = (((Θ.sort (· ≥ ·)).map A).prod σ σ').coeff n := by
  have h := F.exists_orderedProduct (zero_add π) (e := 1) (one_mul 1) (fun z hz => ?_) S
  · simp only [one_mul, ← upperHalf_eq_rays] at h
    exact h
  · rw [← upperHalf_eq_rays] at hz
    rw [Int.cast_one, one_mul]
    exact hz.elim le_of_lt fun h => h.1.ge

open Classical in
/-- **The Stokes matrix `S⁻` is the ordered product over the Stokes rays** with directions in
`[π, 2π)`, as a matrix of Laurent series in `q̃⁻¹`. -/
theorem lowerStokesMatrix_eq_orderedProduct [Fintype J] (S : J → J → ℤ → ℂ) :
    ∃ A : Ico π (2 * π) → Matrix J J (LaurentSeries ℂ),
      (∀ θ σ σ' k, (A θ σ σ').coeff (-k) = (if σ = σ' ∧ k = 0 then 1 else 0) +
        if ∃ t : ℝ, 0 < t ∧ F.singularPoint σ σ' k = t * Circle.exp θ then S σ σ' k else 0) ∧
      ∀ σ σ' n, ∀ᶠ Θ : Finset (Ico π (2 * π)) in atTop,
        F.lowerStokesMatrix S σ σ' n = (((Θ.sort (· ≥ ·)).map A).prod σ σ').coeff (-n) := by
  have h := F.exists_orderedProduct (two_mul π).symm (e := -1) (by norm_num) (fun z hz => ?_) S
  · simp only [neg_one_mul, ← lowerHalf_eq_rays] at h
    exact h
  · rw [← lowerHalf_eq_rays] at hz
    rw [Int.cast_neg, Int.cast_one, neg_one_mul, neg_nonneg]
    exact hz.elim le_of_lt fun h => h.1.le

end Resurgence.ExponentialFamily
