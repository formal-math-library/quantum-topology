import Canon.Lemmas.Links2.Proofs.RibbonLevel.Pieces

/-!
# Slices of charts and of ribbon graphs

A chart lists the strands of a drawn ribbon graph, and the proofs say on the chart that a slab holds
one elementary tangle between parallel strands.  The official version says this of the ribbon graph
itself.  In slabs without coupons the two versions agree up to general position: the official one
asks in addition that no strand ends in the planes that bound the slab and that strands pass one
another only once and in different directions.

## Main statements

* `Published2.Links.RibbonLevel.isSlice_graph_iff`: the graph drawn in a chart is a slice if and
  only if the chart shows this slice and is in general position.
-/

open CategoryTheory RibbonGraphB Set Topology Canon Canon.Skein.RibbonLevel
open Published2.RibbonSlices hiding Slice

universe v u

namespace Published2.Links.RibbonLevel

/-- Strands that run from left to right have different places. -/
theorem ne_of_isOrdered {κ : Type*} {C : Chart κ} {t : ℝ} {l : List (Fin C.size)}
    (h : C.IsOrdered t l) {i j : Fin C.size} (hi : i ∈ l) (hj : j ∈ l) (hij : i ≠ j) :
    C.place i t 0 ≠ C.place j t 0 := by
  have : Std.Symm fun i j => C.place i t 0 ≠ C.place j t 0 := ⟨fun _ _ h => h.symm⟩
  exact (h.imp fun h => h.ne).forall hi hj hij

/-- A list with two images has two members. -/
theorem exists_pair {α β : Type*} {f : α → β} {L : List α} {x y : β} (h : L.map f = [x, y]) :
    ∃ i j, L = [i, j] ∧ f i = x ∧ f j = y := by
  obtain ⟨i, j, rfl⟩ := List.length_eq_two.1 (by simpa using congrArg List.length h)
  exact ⟨i, j, rfl, by simpa using h⟩

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

variable (V) in
/-- The coupons of the official version, which are coloured by morphisms. -/
abbrev Coupon (l m : List (TangleEnd V)) : Type v :=
  tensorList (l.map RibbonDiagramB.signedObj) ⟶ tensorList (m.map RibbonDiagramB.signedObj)

/-- An elementary tangle as an elementary ribbon graph. -/
def piece : (g : SlicedTangle.Generator V (Coupon V)) → Piece V g.src g.tgt
  | .crossing x y o => .crossing x y o
  | .cup x => .cup x.1 x.2
  | .cap x => .cap x.1 x.2
  | .coupon f => .coupon f

/-- A slice of a tangle as a slice of a ribbon graph. -/
def slice (x : SlicedTangle.Slice V (Coupon V)) : RibbonSlices.Slice V :=
  ⟨x.left, x.gen.src, x.gen.tgt, piece x.gen, x.right⟩

variable {C : Chart V} {n : ℕ} {point : Fin n → Point} {label : Fin n → CouponLabel V (Coupon V)}
  {a b : ℝ} {x : SlicedTangle.Slice V (Coupon V)}

/-- When the graph drawn in a chart is a slice, the chart shows this slice and is in general
position. -/
theorem IsSmooth.isSlice_of_isSlice (hC : IsSmooth C) (hp : Chart.NoCoupon point a b)
    (H : IsSlice (graph C) a b (slice x)) : C.IsSlice point label x a b ∧ IsGeneral C a b := by
  have hab := H.lt
  have ha := hC.ne_of_isTransverseLevel H.isRowAt_bottom.isTransverseLevel
  have hb := hC.ne_of_isTransverseLevel H.isRowAt_top.isTransverseLevel
  obtain ⟨f, g, hf, hg, hfg, hw, ⟨-, hA, -⟩, ⟨-, c, d, hac, hcd, hdb, hl, hm, hpiece⟩,
    -, hB, -⟩ := H
  have hne : ∀ i, ∀ t ∈ Icc a b, t ∈ Icc (C.lo i) (C.hi i) →
      C.place i t 0 ≠ f t ∧ C.place i t 0 ≠ g t := by
    intro i t ht hi
    have hh : (turn (C.place i t)).2.2 = t := hC.height i t hi
    have hw' := hw (turn (C.place i t)) (by rwa [hh])
    rw [hh] at hw'
    exact ⟨fun he => (hw' (Or.inl he)).1 _ ⟨i, t, hi, rfl⟩ rfl,
      fun he => (hw' (Or.inr he)).1 _ ⟨i, t, hi, rfl⟩ rfl⟩
  have hside : ∀ i, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ∈ Icc (C.lo i) (C.hi i) →
      t ∈ Icc (C.lo i) (C.hi i) → (C.place i s 0 < f s → C.place i t 0 < f t) ∧
        (f s < C.place i s 0 → f t < C.place i t 0) ∧ (C.place i s 0 < g s → C.place i t 0 < g t) ∧
        (g s < C.place i s 0 → g t < C.place i t 0) := by
    intro i s hs t ht hsi hti
    have hJ : IsPreconnected (Icc a b ∩ Icc (C.lo i) (C.hi i)) :=
      (ordConnected_Icc.inter ordConnected_Icc).isPreconnected
    have hi := (hC.continuousOn_place i).mono (inter_subset_right (s := Icc a b))
    have hf' := hf.mono (inter_subset_left (t := Icc (C.lo i) (C.hi i)))
    have hg' := hg.mono (inter_subset_left (t := Icc (C.lo i) (C.hi i)))
    exact ⟨lt_of_forall_ne hJ hi hf' (fun r hr => (hne i r hr.1 hr.2).1) ⟨hs, hsi⟩ ⟨ht, hti⟩,
      lt_of_forall_ne hJ hf' hi (fun r hr => (hne i r hr.1 hr.2).1.symm) ⟨hs, hsi⟩ ⟨ht, hti⟩,
      lt_of_forall_ne hJ hi hg' (fun r hr => (hne i r hr.1 hr.2).2) ⟨hs, hsi⟩ ⟨ht, hti⟩,
      lt_of_forall_ne hJ hg' hi (fun r hr => (hne i r hr.1 hr.2).2.symm) ⟨hs, hsi⟩ ⟨ht, hti⟩⟩
  obtain ⟨A, hA1, hA2, hA3, hA4⟩ := hC.exists_list_region (P := fun t y => y < f t)
    (nonempty_Icc.2 hab.le) isPreconnected_Icc subset_rfl
    (fun i s hs t ht hsi hti => (hside i s hs t ht hsi hti).1) hA
  obtain ⟨B, hB1, hB2, hB3, hB4⟩ := hC.exists_list_region (P := fun t y => g t < y)
    (nonempty_Icc.2 hab.le) isPreconnected_Icc subset_rfl
    (fun i s hs t ht hsi hti => (hside i s hs t ht hsi hti).2.2.2) hB
  have hM : ∀ J ⊆ Icc a b, ∀ i, ∀ s ∈ J, ∀ t ∈ J, s ∈ Icc (C.lo i) (C.hi i) →
      t ∈ Icc (C.lo i) (C.hi i) → f s < C.place i s 0 ∧ C.place i s 0 < g s →
        f t < C.place i t 0 ∧ C.place i t 0 < g t := fun J hJ i s hs t ht hsi hti h =>
    ⟨(hside i s (hJ hs) t (hJ ht) hsi hti).2.1 h.1, (hside i s (hJ hs) t (hJ ht) hsi hti).2.2.1 h.2⟩
  have hJ1 : Ico a c ⊆ Icc a b := fun t ht => ⟨ht.1, ht.2.le.trans (hcd.trans hdb.le)⟩
  have hJ2 : Ioc d b ⊆ Icc a b := fun t ht => ⟨hac.le.trans (hcd.trans ht.1.le), ht.2⟩
  obtain ⟨L, hL1, hL2, hL3, hL4⟩ := hC.exists_list_region
    (P := fun t y => f t < y ∧ y < g t) (nonempty_Ico.2 hac) isPreconnected_Ico hJ1 (hM _ hJ1) hl
  obtain ⟨M, hM1, hM2, hM3, hM4⟩ := hC.exists_list_region
    (P := fun t y => f t < y ∧ y < g t) (nonempty_Ioc.2 hdb) isPreconnected_Ioc hJ2 (hM _ hJ2) hm
  -- every strand in the slab is on the left, on the right or in the elementary piece
  have hreach : ∀ i, C.lo i ≤ b → a ≤ C.hi i →
      ∃ t ∈ Icc a b, t ≠ c ∧ t ∈ Icc (C.lo i) (C.hi i) := by
    intro i h1 h2
    have h1' := h1.lt_of_ne (hb i).1
    have h2' := h2.lt_of_ne (ha i).2.symm
    obtain ⟨s, hs1, hs2⟩ := exists_between (max_lt (lt_min hab h2') (lt_min h1' (hC.lt i)))
    obtain ⟨t, ht1, ht2⟩ := exists_between hs1
    simp only [max_lt_iff, lt_min_iff] at hs1 hs2 ht1
    rcases eq_or_ne s c with rfl | hne
    · exact ⟨t, ⟨ht1.1.le, (ht2.trans hs2.1).le⟩, ht2.ne, ht1.2.le, (ht2.trans hs2.2).le⟩
    · exact ⟨s, ⟨hs1.1.le, hs2.1.le⟩, hne, hs1.2.le, hs2.2.le⟩
  have hcover : c = d → ∀ i, C.lo i ≤ b → a ≤ C.hi i → i ∈ A ∨ i ∈ B ∨ i ∈ L ∨ i ∈ M := by
    rintro rfl i h1 h2
    obtain ⟨t, ht, htc, hti⟩ := hreach i h1 h2
    rcases lt_or_gt_of_ne (hne i t ht hti).1 with h | h
    · exact Or.inl ((hA2 i).2 ⟨t, ht, hti, h⟩)
    rcases lt_or_gt_of_ne (hne i t ht hti).2 with h' | h'
    · rcases lt_or_gt_of_ne htc with hlt | hgt
      · exact Or.inr (Or.inr (Or.inl ((hL2 i).2 ⟨t, ⟨ht.1, hlt⟩, hti, h, h'⟩)))
      · exact Or.inr (Or.inr (Or.inr ((hM2 i).2 ⟨t, ⟨hgt, ht.2⟩, hti, h, h'⟩)))
    · exact Or.inr (Or.inl ((hB2 i).2 ⟨t, ht, hti, h'⟩))
  have hord : ∀ t ∈ Icc a b, ∀ N : List (Fin C.size), C.IsOrdered t N →
      (∀ i ∈ N, f t < C.place i t 0 ∧ C.place i t 0 < g t) → C.IsOrdered t (A ++ N ++ B) := by
    intro t ht N hN hN'
    refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨hA4 t ht, hN, fun i hi j hj =>
      (hA3 i hi t ht).2.trans (hN' j hj).1⟩, hB4 t ht, fun i hi j hj => ?_⟩
    rcases List.mem_append.1 hi with hi | hi
    exacts [((hA3 i hi t ht).2.trans (hfg t ht)).trans (hB3 j hj t ht).2,
      (hN' i hi).2.trans (hB3 j hj t ht).2]
  have hone : ∀ t ∈ Icc a b, ∀ i, f t < C.place i t 0 ∧ C.place i t 0 < g t →
      C.IsOrdered t (A ++ i :: B) := fun t ht i hi => by
    simpa using hord t ht [i] (List.pairwise_singleton _ _) (by simpa using hi)
  have hspan : C.IsSpanning a b (A ++ B) := by
    intro i hi
    have : ∀ t ∈ Icc a b, t ∈ Ioo (C.lo i) (C.hi i) := fun t ht =>
      (List.mem_append.1 hi).elim (fun h => (hA3 i h t ht).1) fun h => (hB3 i h t ht).1
    exact ⟨(this a ⟨le_rfl, hab.le⟩).1.le, (this b ⟨hab.le, le_rfl⟩).2.le⟩
  have hAB : ∀ t ∈ Icc a b, C.IsOrdered t (A ++ B) := fun t ht => by
    simpa using hord t ht [] .nil (by simp)
  -- the strands on the left and on the right do not pass one another
  have hpass : ∀ i j, i ≠ j → ∀ t ∈ Icc a b, t ∈ Icc (C.lo i) (C.hi i) → t ∈ Icc (C.lo j) (C.hi j) →
      C.place i t 0 = C.place j t 0 → i ∉ A ∧ i ∉ B := by
    refine fun i j hij t ht hti htj he => ⟨fun hi => ?_, fun hi => ?_⟩
    · exact ne_of_isOrdered (hA4 t ht) hi ((hA2 j).2 ⟨t, ht, htj, he ▸ (hA3 i hi t ht).2⟩) hij he
    · exact ne_of_isOrdered (hB4 t ht) hi ((hB2 j).2 ⟨t, ht, htj, he ▸ (hB3 i hi t ht).2⟩) hij he
  suffices h : c = d ∧ C.IsGenerator point label a b A B x.gen ∧
      ∀ i j, i ≠ j → i ∈ L ∨ i ∈ M → j ∈ L ∨ j ∈ M → ∀ t ∈ Icc a b, t ∈ Ioo (C.lo i) (C.hi i) →
      t ∈ Ioo (C.lo j) (C.hi j) → C.place i t 0 = C.place j t 0 →
      deriv (C.place i) t 0 ≠ deriv (C.place j) t 0 ∧ t = c by
    refine ⟨⟨A, B, hA1, hB1, hspan, hAB, h.2.1⟩, ha, hb, fun i j hij t ht hti htj he => ?_⟩
    have hti' := Ioo_subset_Icc_self hti
    have htj' := Ioo_subset_Icc_self htj
    obtain ⟨hiA, hiB⟩ := hpass i j hij t ht hti' htj' he
    obtain ⟨hjA, hjB⟩ := hpass j i hij.symm t ht htj' hti' he.symm
    have hi : i ∈ L ∨ i ∈ M := by
      simpa [hiA, hiB] using hcover h.1 i (hti.1.le.trans ht.2) (ht.1.trans hti.2.le)
    have hj : j ∈ L ∨ j ∈ M := by
      simpa [hjA, hjB] using hcover h.1 j (htj.1.le.trans ht.2) (ht.1.trans htj.2.le)
    obtain ⟨h1, h2⟩ := h.2.2 i j hij hi hj t ht hti htj he
    exact ⟨h1, fun s hs hsi hsj he' => (h.2.2 i j hij hi hj s hs hsi hsj he').2.trans h2.symm⟩
  have hlist : c = d → ∀ i j, (∀ k, k ∈ L ∨ k ∈ M → k = i ∨ k = j) →
      (∃ t ∈ Icc a b, C.IsOrdered t (A ++ [i, j] ++ B)) → C.IsListed a b (A ++ i :: j :: B) := by
    intro hcd i j hij ⟨t, ht, ho⟩
    have he : A ++ [i, j] ++ B = A ++ i :: j :: B := by simp
    rw [he] at ho
    refine ⟨ho.imp fun h he => (he ▸ h).ne rfl, fun k h1 h2 => ?_⟩
    rcases hcover hcd k h1 h2 with h | h | h
    · simp [h]
    · simp [h]
    · rcases hij k h with rfl | rfl <;> simp
  have hpair : ∀ {t : ℝ} {i j : Fin C.size}, C.IsOrdered t [i, j] ↔ C.place i t 0 < C.place j t 0 :=
    fun {t i j} => by simp [Chart.IsOrdered]
  obtain ⟨l, p, r⟩ := x
  rcases p with ⟨x, y, o⟩ | x | x | ⟨q⟩
  · obtain ⟨rfl, -, z, hz, z', hz', hc, hy, hfront, hslope, ⟨-, ho⟩, -, ho'⟩ := hpiece
    have hcI : c ∈ Icc a b := ⟨hac.le, hdb.le⟩
    have hzc : z.1.2.2 = c := (hc z hz).2 (Or.inl rfl)
    have hzc' : z'.1.2.2 = c := (hc z' hz').2 (Or.inr rfl)
    obtain ⟨i, hi, hei⟩ := hC.exists_strand hz.1
    obtain ⟨j, hj, hej⟩ := hC.exists_strand hz'.1
    rw [hzc] at hi hei
    rw [hzc'] at hj hej
    have hi' : c ∈ Ioo (C.lo i) (C.hi i) := by
      by_contra hn
      simp [hei, tangent, hn] at ho
    have hj' : c ∈ Ioo (C.lo j) (C.hi j) := by
      by_contra hn
      simp [hej, tangent, hn] at ho'
    have hiR := ((hC.turn_mem_iff (P := fun t y => f t < y ∧ y < g t) hi).1 (by
      simpa only [hei] using hz.2)).2
    have hjR := ((hC.turn_mem_iff (P := fun t y => f t < y ∧ y < g t) hj).1 (by
      simpa only [hej] using hz'.2)).2
    simp only [hei, hej] at hy hfront hslope
    rw [hC.slope_tangent hi', hC.slope_tangent hj'] at hslope
    obtain ⟨h1, h2⟩ := eventually_lt_of_deriv_lt (hC.hasDerivAt hi' 0) (hC.hasDerivAt hj' 0) hy
      hslope
    obtain ⟨s, hs, hs1, hs2, hs3⟩ : ∃ s, C.place i s 0 < C.place j s 0 ∧ s ∈ Ioo a c ∧
        s ∈ Ioo (C.lo i) c ∧ s ∈ Ioo (C.lo j) c := by
      refine Filter.Eventually.exists (f := 𝓝[<] c) ?_
      filter_upwards [h1, Ioo_mem_nhdsLT hac, Ioo_mem_nhdsLT hi'.1, Ioo_mem_nhdsLT hj'.1]
        with s h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
    obtain ⟨t, ht, ht1, ht2, ht3⟩ : ∃ t, C.place j t 0 < C.place i t 0 ∧ t ∈ Ioo c b ∧
        t ∈ Ioo c (C.hi i) ∧ t ∈ Ioo c (C.hi j) := by
      refine Filter.Eventually.exists (f := 𝓝[>] c) ?_
      filter_upwards [h2, Ioo_mem_nhdsGT hdb, Ioo_mem_nhdsGT hi'.2, Ioo_mem_nhdsGT hj'.2]
        with s h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
    have hsI := hJ1 (Ioo_subset_Ico_self hs1)
    have htI := hJ2 (Ioo_subset_Ioc_self ht1)
    have hsi : s ∈ Icc (C.lo i) (C.hi i) := ⟨hs2.1.le, (hs2.2.trans hi'.2).le⟩
    have hsj : s ∈ Icc (C.lo j) (C.hi j) := ⟨hs3.1.le, (hs3.2.trans hj'.2).le⟩
    have hti : t ∈ Icc (C.lo i) (C.hi i) := ⟨(hi'.1.trans ht2.1).le, ht2.2.le⟩
    have htj : t ∈ Icc (C.lo j) (C.hi j) := ⟨(hj'.1.trans ht3.1).le, ht3.2.le⟩
    have hiL : i ∈ L := (hL2 i).2 ⟨s, Ioo_subset_Ico_self hs1, hsi,
      hM _ subset_rfl i c hcI s hsI hi hsi hiR⟩
    have hjL : j ∈ L := (hL2 j).2 ⟨s, Ioo_subset_Ico_self hs1, hsj,
      hM _ subset_rfl j c hcI s hsI hj hsj hjR⟩
    have hiM : i ∈ M := (hM2 i).2 ⟨t, Ioo_subset_Ioc_self ht1, hti,
      hM _ subset_rfl i c hcI t htI hi hti hiR⟩
    have hjM : j ∈ M := (hM2 j).2 ⟨t, Ioo_subset_Ioc_self ht1, htj,
      hM _ subset_rfl j c hcI t htI hj htj hjR⟩
    obtain ⟨i₁, j₁, rfl, hi₁, hj₁⟩ := exists_pair (x := x) (y := y) hL1
    obtain ⟨j₂, i₂, rfl, -, -⟩ := exists_pair (x := y) (y := x) hM1
    have hs' := hpair.1 (hL4 s (Ioo_subset_Ico_self hs1))
    have ht' := hpair.1 (hM4 t (Ioo_subset_Ioc_self ht1))
    obtain ⟨rfl, rfl⟩ : i = i₁ ∧ j = j₁ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hiL hjL
      rcases hiL with rfl | rfl <;> rcases hjL with rfl | rfl
      exacts [absurd hs (lt_irrefl _), ⟨rfl, rfl⟩, absurd hs hs'.not_gt, absurd hs (lt_irrefl _)]
    obtain ⟨rfl, rfl⟩ : i = i₂ ∧ j = j₂ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hiM hjM
      rcases hiM with rfl | rfl <;> rcases hjM with rfl | rfl
      exacts [absurd ht (lt_irrefl _), absurd ht ht'.not_gt, ⟨rfl, rfl⟩, absurd ht (lt_irrefl _)]
    have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have hbI : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    have haJ : a ∈ Ico a c := ⟨le_rfl, hac⟩
    have hbJ : b ∈ Ioc c b := ⟨hdb, le_rfl⟩
    have hin : ∀ k ∈ [i, j], ∀ t ∈ Icc a b, f t < C.place k t 0 ∧ C.place k t 0 < g t := by
      intro k hk t ht
      rcases lt_trichotomy t c with h | rfl | h
      · exact (hL3 k hk t ⟨ht.1, h⟩).2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl
        exacts [hiR, hjR]
      · exact (hM3 k (by simpa [or_comm] using hk) t ⟨h, ht.2⟩).2
    have hmeet : ∀ t ∈ Icc a b, C.place i t 0 = C.place j t 0 → t = c := by
      intro t ht he
      by_contra hn
      rcases lt_or_gt_of_ne hn with h | h
      · exact (hpair.1 (hL4 t ⟨ht.1, h⟩)).ne he
      · exact (hpair.1 (hM4 t ⟨h, ht.2⟩)).ne' he
    refine ⟨rfl, ⟨i, j, hi₁, hj₁, ?_, ?_, hp, ?_, hpair.1 (hL4 a haJ), hpair.1 (hM4 b hbJ), ?_⟩, ?_⟩
    · exact fun k hk => ⟨(hL3 k hk a haJ).1.1.le,
        (hM3 k (by simpa [or_comm] using hk) b hbJ).1.2.le⟩
    · exact hlist rfl i j (fun k hk => by simpa [or_comm] using hk)
        ⟨a, haI, hord a haI _ (hL4 a haJ) fun k hk => hin k hk a haI⟩
    · exact fun t ht => ⟨hone t ht i (hin i (by simp) t ht), hone t ht j (hin j (by simp) t ht)⟩
    · intro t ht he
      rw [hmeet t ht he]
      cases o <;> simpa [turn] using hfront
    · intro i' j' hne' hi'' hj'' r hr hri hrj he
      have hi3 : i' = i ∨ i' = j := by simpa [or_comm] using hi''
      have hj3 : j' = i ∨ j' = j := by simpa [or_comm] using hj''
      rcases hi3 with rfl | rfl <;> rcases hj3 with rfl | rfl
      · exact absurd rfl hne'
      · obtain rfl := hmeet r hr he
        exact ⟨hslope.ne', rfl⟩
      · obtain rfl := hmeet r hr he.symm
        exact ⟨hslope.ne, rfl⟩
      · exact absurd rfl hne'
  · obtain ⟨rfl, -, z, hz, hc⟩ := hpiece
    obtain rfl : L = [] := List.map_eq_nil_iff.1 hL1
    obtain ⟨i, j, rfl, hi, hj⟩ := exists_pair (x := x) (y := x.flip) hM1
    have hbI : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    have hbJ : b ∈ Ioc c b := ⟨hdb, le_rfl⟩
    have hlo : ∀ k ∈ [i, j], C.lo k = c := by
      intro k hk
      have hkb := hM3 k hk b hbJ
      refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
      · exact lt_irrefl _ (hM3 k hk (C.lo k) ⟨h, hkb.1.1.le⟩).1.1
      · have hs : max a (C.lo k) ∈ Ico a c := ⟨le_max_left _ _, max_lt hac h⟩
        have hsk : max a (C.lo k) ∈ Icc (C.lo k) (C.hi k) :=
          ⟨le_max_right _ _, (hs.2.trans hdb).le.trans hkb.1.2.le⟩
        exact List.not_mem_nil ((hL2 k).2 ⟨_, hs, hsk, hM _ subset_rfl k b hbI _ (hJ1 hs)
          (Ioo_subset_Icc_self hkb.1) hsk hkb.2⟩)
    have hin : ∀ k ∈ [i, j], ∀ t ∈ Icc c b, t ∈ Icc (C.lo k) (C.hi k) ∧
        f t < C.place k t 0 ∧ C.place k t 0 < g t := by
      intro k hk t ht
      have hkb := hM3 k hk b hbJ
      have htk : t ∈ Icc (C.lo k) (C.hi k) := ⟨(hlo k hk).trans_le ht.1, ht.2.trans hkb.1.2.le⟩
      exact ⟨htk, hM _ subset_rfl k b hbI t ⟨hac.le.trans ht.1, ht.2⟩ (Ioo_subset_Icc_self hkb.1)
        htk hkb.2⟩
    have hpt : ∀ k ∈ [i, j], turn (C.place k c) = z.1 := by
      intro k hk
      obtain ⟨h1, h2⟩ := hin k hk c ⟨le_rfl, hdb.le⟩
      exact (hc (turn (C.place k c), tangent C k c, (1, 0, 0), (C.strandEnd k).1)
        ⟨⟨k, c, h1, rfl⟩, (hC.turn_mem_iff (P := fun t y => f t < y ∧ y < g t) h1).2
          ⟨⟨hac.le, hdb.le⟩, h2⟩⟩).1 (hC.height k c h1)
    refine ⟨rfl, ⟨i, j, c, ⟨hac, hdb⟩, hi, hj, hlo i (by simp), hlo j (by simp),
      (hM3 i (by simp) b hbJ).1.2.le, (hM3 j (by simp) b hbJ).1.2.le,
      hlist rfl i j (fun k hk => by simpa using hk) ⟨b, hbI, hord b hbI _ (hM4 b hbJ)
        fun k hk => (hM3 k hk b hbJ).2⟩, hp,
      turn_injective ((hpt i (by simp)).trans (hpt j (by simp)).symm), fun t ht => ?_,
      fun t ht => hpair.1 (hM4 t ht)⟩, ?_⟩
    · have htI : t ∈ Icc a b := ⟨hac.le.trans ht.1, ht.2⟩
      exact ⟨hone t htI i (hin i (by simp) t ht).2, hone t htI j (hin j (by simp) t ht).2⟩
    · intro i' j' hne' hi' hj' t ht hti htj he
      have hi' : i' ∈ [i, j] := by simpa using hi'
      have hj' : j' ∈ [i, j] := by simpa using hj'
      exact absurd he
        (ne_of_isOrdered (hM4 t ⟨(hlo i' hi').symm.trans_lt hti.1, ht.2⟩) hi' hj' hne')
  · obtain ⟨rfl, -, z, hz, hc⟩ := hpiece
    obtain rfl : M = [] := List.map_eq_nil_iff.1 hM1
    obtain ⟨i, j, rfl, hi, hj⟩ := exists_pair (x := x) (y := x.flip) hL1
    have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have haJ : a ∈ Ico a c := ⟨le_rfl, hac⟩
    have hhi : ∀ k ∈ [i, j], C.hi k = c := by
      intro k hk
      have hka := hL3 k hk a haJ
      refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
      · have hs : min b (C.hi k) ∈ Ioc c b := ⟨lt_min hdb h, min_le_left _ _⟩
        have hsk : min b (C.hi k) ∈ Icc (C.lo k) (C.hi k) :=
          ⟨hka.1.1.le.trans (hac.trans hs.1).le, min_le_right _ _⟩
        exact List.not_mem_nil ((hM2 k).2 ⟨_, hs, hsk, hM _ subset_rfl k a haI _ (hJ2 hs)
          (Ioo_subset_Icc_self hka.1) hsk hka.2⟩)
      · exact lt_irrefl _ (hL3 k hk (C.hi k) ⟨hka.1.2.le, h⟩).1.2
    have hin : ∀ k ∈ [i, j], ∀ t ∈ Icc a c, t ∈ Icc (C.lo k) (C.hi k) ∧
        f t < C.place k t 0 ∧ C.place k t 0 < g t := by
      intro k hk t ht
      have hka := hL3 k hk a haJ
      have htk : t ∈ Icc (C.lo k) (C.hi k) := ⟨hka.1.1.le.trans ht.1, ht.2.trans_eq (hhi k hk).symm⟩
      exact ⟨htk, hM _ subset_rfl k a haI t ⟨ht.1, ht.2.trans hdb.le⟩ (Ioo_subset_Icc_self hka.1)
        htk hka.2⟩
    have hpt : ∀ k ∈ [i, j], turn (C.place k c) = z.1 := by
      intro k hk
      obtain ⟨h1, h2⟩ := hin k hk c ⟨hac.le, le_rfl⟩
      exact (hc (turn (C.place k c), tangent C k c, (1, 0, 0), (C.strandEnd k).1)
        ⟨⟨k, c, h1, rfl⟩, (hC.turn_mem_iff (P := fun t y => f t < y ∧ y < g t) h1).2
          ⟨⟨hac.le, hdb.le⟩, h2⟩⟩).1 (hC.height k c h1)
    refine ⟨rfl, ⟨i, j, c, ⟨hac, hdb⟩, hi, hj, hhi i (by simp), hhi j (by simp),
      (hL3 i (by simp) a haJ).1.1.le, (hL3 j (by simp) a haJ).1.1.le,
      hlist rfl i j (fun k hk => by simpa using hk) ⟨a, haI, hord a haI _ (hL4 a haJ)
        fun k hk => (hL3 k hk a haJ).2⟩, hp,
      turn_injective ((hpt i (by simp)).trans (hpt j (by simp)).symm), fun t ht => ?_,
      fun t ht => hpair.1 (hL4 t ht)⟩, ?_⟩
    · have htI : t ∈ Icc a b := ⟨ht.1, ht.2.trans hdb.le⟩
      exact ⟨hone t htI i (hin i (by simp) t ht).2, hone t htI j (hin j (by simp) t ht).2⟩
    · intro i' j' hne' hi' hj' t ht hti htj he
      have hi' : i' ∈ [i, j] := by simpa using hi'
      have hj' : j' ∈ [i, j] := by simpa using hj'
      exact absurd he (ne_of_isOrdered (hL4 t ⟨ht.1, hti.2.trans_eq (hhi i' hi')⟩) hi' hj' hne')
  · obtain ⟨-, κ, hκ, -⟩ := hpiece
    exact hκ.1.elim

/-- **A chart shows a slice, up to general position, when the graph drawn in it is this slice in the
official version.**  The strands of the chart are smooth and the slab has no coupon. -/
theorem isSlice_graph_iff (hC : IsSmooth C) (hab : a < b) (hp : Chart.NoCoupon point a b) :
    IsSlice (graph C) a b (slice x) ↔ C.IsSlice point label x a b ∧ IsGeneral C a b := by
  refine ⟨hC.isSlice_of_isSlice hp, fun ⟨⟨A, B, hA, hB, hspan, hAB, hgen⟩, hg⟩ => ?_⟩
  obtain ⟨l, p, r⟩ := x
  obtain rfl : A.map C.strandEnd = l := hA
  obtain rfl : B.map C.strandEnd = r := hB
  rcases p with ⟨x, y, o⟩ | x | x | ⟨q⟩
  · obtain ⟨i, j, rfl, rfl, hs, hlist, -, hord, h1, h2, h3⟩ := hgen
    have hin : ∀ k ∈ [i, j], Icc a b ⊆ Ioo (C.lo k) (C.hi k) := fun k hk t ht =>
      ⟨((hs k hk).1.lt_of_ne (hg.ne_left k).1).trans_le ht.1,
        ht.2.trans_lt ((hs k hk).2.lt_of_ne (hg.ne_right k).2.symm)⟩
    refine hC.isSlice_of_isPiece (M := [i, j]) hab hg hspan hAB (by simpa using hlist)
      (fun k hk t ht _ => ?_) fun P hP => hC.isPiece_crossing hab hg hP (hin i (by simp))
        (hin j (by simp)) h1 h2 h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    exacts [(hord t ht).1, (hord t ht).2]
  · obtain ⟨i, j, c, hc, hi, hj, hlo, hlo', hhi, hhi', hlist, -, h1, hord, h2⟩ := hgen
    refine hC.isSlice_of_isPiece (M := [i, j]) hab hg hspan hAB (by simpa using hlist)
      (fun k hk t ht htk => ?_) fun P hP => hC.isPiece_cup hc hP hi hj (by simp [hlo, hlo'])
        (by simpa using ⟨hhi.lt_of_ne (hg.ne_right i).2.symm, hhi'.lt_of_ne (hg.ne_right j).2.symm⟩)
        h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    exacts [(hord t ⟨hlo.symm.trans_le htk.1, ht.2⟩).1, (hord t ⟨hlo'.symm.trans_le htk.1, ht.2⟩).2]
  · obtain ⟨i, j, c, hc, hi, hj, hhi, hhi', hlo, hlo', hlist, -, h1, hord, h2⟩ := hgen
    refine hC.isSlice_of_isPiece (M := [i, j]) hab hg hspan hAB (by simpa using hlist)
      (fun k hk t ht htk => ?_) fun P hP => hC.isPiece_cap hc hP hi hj (by simp [hhi, hhi'])
        (by simpa using ⟨hlo.lt_of_ne (hg.ne_left i).1, hlo'.lt_of_ne (hg.ne_left j).1⟩) h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    exacts [(hord t ⟨ht.1, htk.2.trans_eq hhi⟩).1, (hord t ⟨ht.1, htk.2.trans_eq hhi'⟩).2]
  · obtain ⟨c, -, -, -, hc, -⟩ := hgen
    exact absurd (Ioo_subset_Icc_self hc) (hp c)

end Published2.Links.RibbonLevel
