/-
Every balanced tangle is isotopic to one whose ends at the top lie over those at the bottom.
-/
import Canon.Lemmas.FurtherTheory.TangleClosure.SlideUnique

/-!
# Matching the ends of a tangle

A diffeomorphism of `D × ℝ` that keeps the heights carries tangles to tangles.  The ends at the top
are slid, in the order of their real parts, over the ends at the bottom, while those at the bottom
rest.

## Main results

* `FurtherTheorems.BraidDetection.exists_levelled`: the image under a map that keeps heights.
* `FurtherTheorems.BraidDetection.exists_isotopic_matched`: the slide to matched ends.
-/

open Set Metric Function Knot FurtherTheory.TangleClosure FloerLinks.GrigsbyNi
open scoped ContDiff

noncomputable section

namespace FurtherTheorems.BraidDetection

variable {n c : ℕ}

/-- **The image of a tangle under a diffeomorphism that keeps heights.** -/
theorem exists_levelled (T : BalancedTangle n c) {Λ Λ' : ℂ × ℝ → ℂ × ℝ} (hΛ : ContDiff ℝ ∞ Λ)
    (hΛ' : ContDiff ℝ ∞ Λ') (hinv : ∀ x, Λ' (Λ x) = x) (hlev : ∀ x, (Λ x).2 = x.2)
    (hball : ∀ x, ‖x.1‖ < 1 → ‖(Λ x).1‖ < 1) :
    ∃ S : BalancedTangle n c, (∀ i, S.arc i = fun t => Λ (T.arc i t)) ∧
      ∀ j, S.circle j = fun t => Λ (T.circle j t) := by
  have hinj : Injective Λ := fun x y h => by rw [← hinv x, h, hinv]
  have hne : ∀ {γ : ℝ → ℂ × ℝ} {t : ℝ}, ContDiff ℝ ∞ γ → deriv γ t ≠ 0 →
      deriv (fun t => Λ (γ t)) t ≠ 0 := fun {γ t} hγ h h0 => h <| by
    have hd := (hΛ'.differentiable (by simp) (Λ (γ t))).hasFDerivAt.comp_hasDerivAt t
      ((hΛ.comp hγ).differentiable (by simp) t).hasDerivAt
    have he : Λ' ∘ (Λ ∘ γ) = γ := funext fun t => hinv (γ t)
    rw [he] at hd
    exact hd.deriv.trans ((congrArg _ h0).trans (map_zero _))
  have hsnd : ∀ {γ : ℝ → ℂ × ℝ} (t : ℝ), ContDiff ℝ ∞ γ →
      (deriv (fun t => Λ (γ t)) t).2 = (deriv γ t).2 := fun {γ} t hγ => by
    have h1 := (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiable (by simp) t).hasDerivAt
    have h2 := (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t
      ((hΛ.comp hγ).differentiable (by simp) t).hasDerivAt
    have he : (ContinuousLinearMap.snd ℝ ℂ ℝ : ℂ × ℝ → ℝ) ∘ (Λ ∘ γ) =
        (ContinuousLinearMap.snd ℝ ℂ ℝ : ℂ × ℝ → ℝ) ∘ γ := funext fun t => hlev (γ t)
    rw [he] at h2
    exact h2.unique h1
  have hopen : ∀ x ∈ openCylinder, Λ x ∈ openCylinder := fun x hx =>
    ⟨mem_ball_zero_iff.2 (hball x (mem_ball_zero_iff.1 hx.1)), by rw [hlev]; exact hx.2⟩
  have hend : ∀ x ∈ endDiscs, Λ x ∈ endDiscs := fun x hx =>
    ⟨mem_ball_zero_iff.2 (hball x (mem_ball_zero_iff.1 hx.1)), by rw [hlev]; exact hx.2⟩
  exact ⟨{
    arc := fun i t => Λ (T.arc i t)
    circle := fun j t => Λ (T.circle j t)
    arc_contDiff := fun i => hΛ.comp (T.arc_contDiff i)
    circle_contDiff := fun j => hΛ.comp (T.circle_contDiff j)
    circle_periodic := fun j t => congrArg Λ (T.circle_periodic j t)
    arc_deriv_ne_zero := fun i t ht => hne (T.arc_contDiff i) (T.arc_deriv_ne_zero i t ht)
    circle_deriv_ne_zero := fun j t => hne (T.circle_contDiff j) (T.circle_deriv_ne_zero j t)
    arc_injective := fun i i' t ht t' ht' h => T.arc_injective i i' t ht t' ht' (hinj h)
    circle_injective := fun j j' t ht t' ht' h => T.circle_injective j j' t ht t' ht' (hinj h)
    arc_ne_circle := fun i j t ht t' h => T.arc_ne_circle i j t ht t' (hinj h)
    arc_mem_openCylinder := fun i t ht => hopen _ (T.arc_mem_openCylinder i t ht)
    circle_mem_openCylinder := fun j t => hopen _ (T.circle_mem_openCylinder j t)
    arc_zero_mem := fun i => hend _ (T.arc_zero_mem i)
    arc_one_mem := fun i => hend _ (T.arc_one_mem i)
    arc_zero_transverse := fun i => by
      rw [hsnd 0 (T.arc_contDiff i)]
      exact T.arc_zero_transverse i
    arc_one_transverse := fun i => by
      rw [hsnd 1 (T.arc_contDiff i)]
      exact T.arc_one_transverse i
    balanced := by
      simp only [hlev]
      exact T.balanced }, fun _ => rfl, fun _ => rfl⟩

/-- The points of a finite set of the plane in order. -/
theorem exists_ordered {A : Finset ℂ} (hA : A.card = n) :
    ∃ a : Fin n → ℂ, range a = A ∧ ∀ k l, k < l → Precedes (a k) (a l) := by
  set f : ℂ → ℝ ×ₗ ℝ := fun z => toLex (z.re, z.im) with hf
  have hinj : Injective f := fun z z' h => by
    have h' := Prod.ext_iff.1 (toLex.injective h)
    exact Complex.ext h'.1 h'.2
  have hcard : (A.image f).card = n := (Finset.card_image_of_injective A hinj).trans hA
  have hmem : ∀ k, ∃ z ∈ A, f z = (A.image f).orderEmbOfFin hcard k := fun k =>
    Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ hcard k)
  choose a ha hfa using hmem
  refine ⟨a, Subset.antisymm (range_subset_iff.2 ha) fun z hz => ?_, fun k l hkl => ?_⟩
  · have h1 : f z ∈ range ((A.image f).orderEmbOfFin hcard) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem f hz)
    obtain ⟨k, hk⟩ := h1
    exact ⟨k, hinj ((hfa k).trans hk)⟩
  · have h1 : f (a k) < f (a l) := by
      rw [hfa, hfa]
      exact (OrderEmbedding.lt_iff_lt _).2 hkl
    exact Prod.Lex.lt_iff.1 h1

/-- Two sets of as many points of the open disc are joined by a motion of points that keep their
order. -/
theorem exists_disc_motion {A B : Finset ℂ} (hA : A.card = n) (hB : B.card = n)
    (hA1 : ∀ z ∈ A, ‖z‖ < 1) (hB1 : ∀ z ∈ B, ‖z‖ < 1) :
    ∃ e : Fin n → ℝ → ℂ, (∀ k, ContDiff ℝ ∞ (e k)) ∧ (∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ‖e k u‖ < 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ k l, k < l → Precedes (e k u) (e l u)) ∧
      range (fun k => e k 0) = A ∧ range (fun k => e k 1) = B := by
  obtain ⟨a, ha, hao⟩ := exists_ordered hA
  obtain ⟨b, hb, hbo⟩ := exists_ordered hB
  exact ⟨fun k u => a k + u • (b k - a k),
    fun k => contDiff_const.add (contDiff_id.smul contDiff_const), fun k u hu =>
      mem_ball_zero_iff.1 ((convex_ball (0 : ℂ) 1).add_smul_sub_mem
        (mem_ball_zero_iff.2 (hA1 _ (ha ▸ mem_range_self k : a k ∈ (A : Set ℂ))))
        (mem_ball_zero_iff.2 (hB1 _ (hb ▸ mem_range_self k : b k ∈ (B : Set ℂ)))) hu),
    fun u hu k l hkl => (hao k l hkl).add_smul (hbo k l hkl) hu, by simpa using ha,
    by simpa using hb⟩

/-- A tangle on `n` strands has `n` end points at the bottom and at the top. -/
theorem exists_ends (T : BalancedTangle n c) {h : ℝ} (hh : h = 0 ∨ h = 1) :
    ∃ A : Finset ℂ, A.card = n ∧ ∀ z, z ∈ A ↔ (z, h) ∈ T.carrier := by
  classical
  have h0 : (Finset.univ.filter fun p => (endPoint T p).2 = 0).card = n := by
    rw [← ncard_coe_finset, Finset.coe_filter]
    simp only [Finset.mem_univ, true_and]
    exact T.balanced
  have h1 : (Finset.univ.filter fun p => (endPoint T p).2 = h).card = n := by
    rcases hh with rfl | rfl
    · exact h0
    have h2 : (Finset.univ.filter fun p => (endPoint T p).2 = 1) =
        (Finset.univ.filter fun p => (endPoint T p).2 = 0)ᶜ := by
      ext p
      rcases (endPoint_mem T p).2 with h | h
      · simp [show (endPoint T p).2 = 0 from h]
      · simp [show (endPoint T p).2 = 1 from h]
    rw [h2, Finset.card_compl, h0, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  refine ⟨(Finset.univ.filter fun p => (endPoint T p).2 = h).image fun p => (endPoint T p).1,
    (Finset.card_image_of_injOn fun p hp q hq he => endPoint_injective T (Prod.ext he
      ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hq).2.symm))).trans h1, fun z => ?_⟩
  rw [mem_carrier_iff_endPoint T hh, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, Prod.ext rfl (Finset.mem_filter.1 hp).2⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, congrArg Prod.snd hp⟩, congrArg Prod.fst hp⟩

/-- **Every balanced tangle is isotopic to one with matched ends.** -/
theorem exists_isotopic_matched (T : BalancedTangle n c) :
    ∃ S : BalancedTangle n c, T.Isotopic S ∧ S.HasMatchedEnds := by
  obtain ⟨A, hA, hAT⟩ := exists_ends T (Or.inr rfl)
  obtain ⟨B, hB, hBT⟩ := exists_ends T (Or.inl rfl)
  have hlt : ∀ {z : ℂ} {h : ℝ}, h = 0 ∨ h = 1 → (z, h) ∈ T.carrier → ‖z‖ < 1 := fun hh hz => by
    obtain ⟨p, hp⟩ := (mem_carrier_iff_endPoint T hh).1 hz
    exact mem_ball_zero_iff.1 (by simpa [hp] using (endPoint_mem T p).1)
  obtain ⟨e, he, hball, hord, he0, he1⟩ := exists_disc_motion hA hB
    (fun z hz => hlt (Or.inr rfl) ((hAT z).1 hz)) fun z hz => hlt (Or.inl rfl) ((hBT z).1 hz)
  have hlt' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k l, Precedes (e k u) (e l u) → k < l := fun u hu k l h => by
    rcases lt_trichotomy k l with hkl | rfl | hkl
    exacts [hkl, absurd h (not_precedes_self _),
      absurd (h.trans (hord u hu l k hkl)) (not_precedes_self _)]
  obtain ⟨g, χ, hg, hχ, hχg, -, hg0, -, hdisc, htrack⟩ := exists_plane_isotopy e he hball
    fun k l u hu h => by
      by_contra hkl
      rcases lt_or_gt_of_ne hkl with hkl | hkl
      exacts [not_precedes_self _ (h ▸ hord u hu k l hkl),
        not_precedes_self _ (h ▸ hord u hu l k hkl)]
  have hΛ : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => (g (q.1 * q.2.2) q.2.1, q.2.2) :=
    (hg.comp ((contDiff_fst.mul (contDiff_snd.comp contDiff_snd)).prodMk
      (contDiff_fst.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd)
  have hΛ' : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => (χ (q.1 * q.2.2) q.2.1, q.2.2) :=
    (hχ.comp ((contDiff_fst.mul (contDiff_snd.comp contDiff_snd)).prodMk
      (contDiff_fst.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd)
  choose F hFa hFc using fun u => exists_levelled T (Λ := fun x => (g (u * x.2) x.1, x.2))
    (Λ' := fun x => (χ (u * x.2) x.1, x.2)) (hΛ.comp (contDiff_const.prodMk contDiff_id))
    (hΛ'.comp (contDiff_const.prodMk contDiff_id)) (fun x => Prod.ext (hχg _ _) rfl)
    (fun _ => rfl) fun x hx => (hdisc _ _ hx).1
  have hcar : ∀ u, (F u).carrier = (fun x => (g (u * x.2) x.1, x.2)) '' T.carrier := fun u => by
    simp only [BalancedTangle.carrier, image_union, image_iUnion, image_image, hFa, hFc,
      ← range_comp]
    rfl
  refine ⟨F 1, Relation.EqvGen.rel _ _ ⟨F, fun i => ?_, fun j => ?_, ?_, rfl,
    fun u v i j s hs t ht hh h => ?_⟩, fun z => ?_⟩
  · simp only [hFa]
    exact hΛ.comp (contDiff_fst.prodMk ((T.arc_contDiff i).comp contDiff_snd))
  · simp only [hFc]
    exact hΛ.comp (contDiff_fst.prodMk ((T.circle_contDiff j).comp contDiff_snd))
  · simp [hcar, hg0]
  · simp only [hFa] at hh h ⊢
    have hlev : (T.arc i s).2 = 0 ∨ (T.arc i s).2 = 1 := by
      rcases hs with rfl | rfl
      exacts [(T.arc_zero_mem i).2, (T.arc_one_mem i).2]
    rcases hlev with h0 | h0
    · rw [← hh, h0] at h ⊢
      simpa [hg0] using h
    · have hσ : ∀ w, Real.smoothTransition w ∈ Icc (0 : ℝ) 1 := fun w =>
        ⟨Real.smoothTransition.nonneg w, Real.smoothTransition.le_one w⟩
      have he : ∀ i, ∀ s ∈ ({0, 1} : Set ℝ), (T.arc i s).2 = 1 → ∃ k, e k 0 = (T.arc i s).1 :=
        fun i s hs h1 => by
          have : (T.arc i s).1 ∈ range fun k => e k 0 := he0 ▸ (hAT _).2 (by
            rw [← h1]
            exact Or.inl (mem_iUnion.2 ⟨i, s, by rcases hs with rfl | rfl <;> simp, rfl⟩))
          exact this
      obtain ⟨k, hk⟩ := he i s hs h0
      obtain ⟨l, hl⟩ := he j t ht (hh ▸ h0)
      rw [← hh, h0, mul_one, ← hk, ← hl, htrack, htrack] at h
      rw [← hh, h0, mul_one, ← hk, ← hl, htrack, htrack]
      exact hord _ (hσ v) k l (hlt' _ (hσ u) k l h)
  · rw [hcar]
    have h0 : (z, (0 : ℝ)) ∈ (fun x : ℂ × ℝ => (g (1 * x.2) x.1, x.2)) '' T.carrier ↔ z ∈ B := by
      rw [hBT]
      constructor
      · rintro ⟨⟨w, t⟩, hw, hwe⟩
        obtain rfl : t = 0 := congrArg Prod.snd hwe
        have h1 : g (1 * 0) w = z := congrArg Prod.fst hwe
        rw [mul_zero, hg0] at h1
        exact h1 ▸ hw
      · exact fun hz => ⟨_, hz, by simp [hg0]⟩
    have h1 : (z, (1 : ℝ)) ∈ (fun x : ℂ × ℝ => (g (1 * x.2) x.1, x.2)) '' T.carrier ↔ z ∈ B := by
      rw [← Finset.mem_coe, ← he1]
      have h2 : ∀ k, g 1 (e k 0) = e k 1 := fun k => by
        rw [htrack, Real.smoothTransition.one]
      constructor
      · rintro ⟨⟨w, t⟩, hw, hwe⟩
        obtain rfl : t = 1 := congrArg Prod.snd hwe
        obtain ⟨k, hk⟩ : w ∈ range fun k => e k 0 := by
          rw [he0]
          exact (hAT w).2 hw
        refine ⟨k, ?_⟩
        have h3 : g (1 * 1) w = z := congrArg Prod.fst hwe
        rw [← h3, mul_one, ← hk]
        exact (h2 k).symm
      · rintro ⟨k, rfl⟩
        refine ⟨(e k 0, 1), (hAT _).1 (Finset.mem_coe.1 (he0 ▸ mem_range_self k)), ?_⟩
        simp [h2]
    rw [h0, h1]

end FurtherTheorems.BraidDetection

end
