/-
Invariants of band germs that are computed at a page.
-/
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.Fragmentation
import Canon.Lemmas.Skein.Fibred.GermDiffeo
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Invariants computed at a page

Let a three-manifold `M` contain disjoint sets `P c`, the pages, for `c` in an interval, and let
there be a condition on the position of a family of band germs of `M` at the page `P c`, to be
*straight at `c`*, which every family satisfies after an isotopy near some page in any part of the
interval.  A function of a family of band germs and of a page at which it is straight is an
invariant of isotopy, independent of the page, as soon as

* it does not change when the bands are moved by an isotopy off the page, and
* it takes the same value at two pages at which one family is straight.

Two ways of making one family straight at one page need not be compared: one goes through a second
page, and isotopies near different pages commute.

## Main definitions

* `FurtherNotions.KirbyIsotopy.IsPageFamily I P S l r`: the conditions on pages and positions.

## Main results

* `FurtherNotions.KirbyIsotopy.IsPageFamily.eq_of_isGermFamily`: the invariance.
-/

open scoped Manifold ContDiff Topology

open Set Skein Fibred

noncomputable section

namespace FurtherNotions.KirbyIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The end of an isotopy is a diffeomorphism. -/
theorem IsIsotopyEnd.exists_diffeomorph {U : Set M} {f : M → M} (h : IsIsotopyEnd I U f) :
    ∃ Θ : M ≃ₘ⟮I, I⟯ M, ⇑Θ = f := by
  obtain ⟨g, hg, hgf, hfg⟩ := h.exists_inverse
  have key : ∀ {f : M → M}, IsIsotopyEnd I U f → ContMDiff I I ∞ f := by
    rintro f ⟨Φ, -, -, -, hf⟩
    have h1 : ContMDiff I I ∞ fun x => (Φ (1, x)).2 :=
      (Φ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).snd
    exact h1.congr fun x => (congrArg Prod.snd (hf x)).symm
  exact ⟨⟨⟨f, g, hgf, hfg⟩, key h, key hg⟩, rfl⟩

/-- The end of an isotopy carries band germs to band germs. -/
theorem IsIsotopyEnd.isBandGerm {U : Set M} {f : M → M} (h : IsIsotopyEnd I U f) {n : ℕ}
    {g : Fin n → ℝ × ℝ → M} (hg : IsBandGerm I g) : IsBandGerm I fun i => f ∘ g i := by
  obtain ⟨Θ, rfl⟩ := h.exists_diffeomorph
  exact hg.comp_diffeomorph Θ

/-! ### Families of pages -/

variable (I) in
/-- The sets `P c`, for `l < c < r`, are **pages** for the positions `S`, where `S g c` says that
the family of band germs `g` is straight at `c`: pages are disjoint, every point has a neighbourhood
that misses the pages of some subinterval, being straight at `c` depends only on the bands near
their cores and is not affected by isotopies off the page `P c`, and every family of band germs
becomes straight at some `c` of a given subinterval by an isotopy which is supported in the pages of
this subinterval. -/
structure IsPageFamily {n : ℕ} (P : ℝ → Set M) (S : (Fin n → ℝ × ℝ → M) → ℝ → Prop) (l r : ℝ) :
    Prop where
  disjoint : ∀ c ∈ Ioo l r, ∀ c' ∈ Ioo l r, c ≠ c' → Disjoint (P c) (P c')
  exists_nhds : ∀ x, ∃ U ∈ 𝓝 x, ∃ a b, l ≤ a ∧ a < b ∧ b ≤ r ∧ ∀ c ∈ Ioo a b, Disjoint U (P c)
  congr : ∀ c ∈ Ioo l r, ∀ g g' : Fin n → ℝ × ℝ → M, IsBandGerm I g → IsBandGerm I g' →
    (∀ i s, g i =ᶠ[𝓝 (s, 0)] g' i) → S g' c → S g c
  comp : ∀ c ∈ Ioo l r, ∀ g f, IsIsotopyEnd I (P c)ᶜ f → S g c → S (fun i => f ∘ g i) c
  exists_straight : ∀ g : Fin n → ℝ × ℝ → M, IsBandGerm I g → ∀ a b, l ≤ a → a < b → b ≤ r →
    ∃ c ∈ Ioo a b, ∃ f, IsIsotopyEnd I (⋃ c' ∈ Ioo a b, P c') f ∧ S (fun i => f ∘ g i) c

namespace IsPageFamily

variable {n : ℕ} {P : ℝ → Set M} {S : (Fin n → ℝ × ℝ → M) → ℝ → Prop} {l r : ℝ}
  (h : IsPageFamily I P S l r)
include h

/-- A page is disjoint from the pages of an interval to which it does not belong. -/
theorem disjoint_iUnion {c a b : ℝ} (hc : c ∈ Ioo l r) (ha : l ≤ a) (hb : b ≤ r)
    (hcab : c ∉ Ioo a b) : Disjoint (P c) (⋃ c' ∈ Ioo a b, P c') := by
  simp only [disjoint_iUnion_right]
  exact fun c' hc' => h.disjoint c hc c' (Ioo_subset_Ioo ha hb hc') fun e => hcab (e ▸ hc')

/-- The pages of disjoint intervals are disjoint. -/
theorem disjoint_iUnion_iUnion {a b a' b' : ℝ} (ha : l ≤ a) (hb : b ≤ r) (ha' : l ≤ a')
    (hb' : b' ≤ r) (hd : Disjoint (Ioo a b) (Ioo a' b')) :
    Disjoint (⋃ c' ∈ Ioo a b, P c') (⋃ c' ∈ Ioo a' b', P c') := by
  simp only [disjoint_iUnion_left]
  exact fun c hc => h.disjoint_iUnion (Ioo_subset_Ioo ha hb hc) ha' hb' (disjoint_left.1 hd hc)

variable {X : Type*} {v : (Fin n → ℝ × ℝ → M) → ℝ → X}
  (hoff : ∀ c ∈ Ioo l r, ∀ g f, IsBandGerm I g → S g c → IsIsotopyEnd I (P c)ᶜ f →
    v (fun i => f ∘ g i) c = v g c)
  (hpage : ∀ c ∈ Ioo l r, ∀ c' ∈ Ioo l r, c ≠ c' → ∀ g, IsBandGerm I g → S g c → S g c' →
    v g c = v g c')
include hoff hpage

/-- Two straight positions of one family, reached by isotopies in disjoint families of pages. -/
theorem eq_of_disjoint {g : Fin n → ℝ × ℝ → M} (hg : IsBandGerm I g) {f f' : M → M}
    {a b a' b' c c' : ℝ} (ha : l ≤ a) (hb : b ≤ r) (ha' : l ≤ a') (hb' : b' ≤ r)
    (hd : Disjoint (Ioo a b) (Ioo a' b')) (hc : c ∈ Ioo a b) (hc' : c' ∈ Ioo a' b')
    (hf : IsIsotopyEnd I (⋃ c ∈ Ioo a b, P c) f) (hf' : IsIsotopyEnd I (⋃ c ∈ Ioo a' b', P c) f')
    (hs : S (fun i => f ∘ g i) c) (hs' : S (fun i => f' ∘ g i) c') :
    v (fun i => f ∘ g i) c = v (fun i => f' ∘ g i) c' := by
  have hcl := Ioo_subset_Ioo ha hb hc
  have hcl' := Ioo_subset_Ioo ha' hb' hc'
  have hcomm := hf.comp_comm hf' (h.disjoint_iUnion_iUnion ha hb ha' hb' hd)
  have m := hf'.mono (h.disjoint_iUnion hcl ha' hb' (disjoint_left.1 hd hc)).subset_compl_left
  have m' := hf.mono (h.disjoint_iUnion hcl' ha hb (disjoint_right.1 hd hc')).subset_compl_left
  have e : (fun i => f' ∘ f ∘ g i) = fun i => f ∘ f' ∘ g i := by
    simp only [← Function.comp_assoc, hcomm]
  have s := h.comp c hcl _ _ m hs
  have s' := h.comp c' hcl' _ _ m' hs'
  have hne : c ≠ c' := fun e => disjoint_left.1 hd hc (e ▸ hc')
  rw [← hoff c hcl _ _ (hf.isBandGerm hg) hs m, ← hoff c' hcl' _ _ (hf'.isBandGerm hg) hs' m']
  rw [e] at s ⊢
  exact hpage c hcl c' hcl' hne _ (hf.isBandGerm (hf'.isBandGerm hg)) s s'

/-- Two straight positions of one family, reached by isotopies in small families of pages. -/
theorem eq_of_lt {g : Fin n → ℝ × ℝ → M} (hg : IsBandGerm I g) {f f' : M → M}
    {a b a' b' c c' : ℝ} (ha : l ≤ a) (hb : b ≤ r) (ha' : l ≤ a') (hb' : b' ≤ r)
    (hlt : b - a < (r - l) / 2) (hlt' : b' - a' < (r - l) / 2) (hc : c ∈ Ioo a b)
    (hc' : c' ∈ Ioo a' b') (hf : IsIsotopyEnd I (⋃ c ∈ Ioo a b, P c) f)
    (hf' : IsIsotopyEnd I (⋃ c ∈ Ioo a' b', P c) f') (hs : S (fun i => f ∘ g i) c)
    (hs' : S (fun i => f' ∘ g i) c') : v (fun i => f ∘ g i) c = v (fun i => f' ∘ g i) c' := by
  obtain ⟨x, hx, hx'⟩ : ∃ x ∈ Ioo l r, x ∉ Icc a b ∪ Icc a' b' := by
    by_contra hn
    push Not at hn
    have hm := (MeasureTheory.measure_mono (μ := MeasureTheory.volume) hn).trans
      (MeasureTheory.measure_union_le _ _)
    rw [Real.volume_Ioo, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_add (by linarith [hc.1, hc.2]) (by linarith [hc'.1, hc'.2]),
      ENNReal.ofReal_le_ofReal_iff (by linarith [hc.1, hc.2, hc'.1, hc'.2])] at hm
    linarith
  have hO : Ioo l r ∩ (Icc a b ∪ Icc a' b')ᶜ ∈ 𝓝 x :=
    (isOpen_Ioo.inter (isClosed_Icc.union isClosed_Icc).isOpen_compl).mem_nhds ⟨hx, hx'⟩
  obtain ⟨p, q, hpq, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hO
  have hlt : p < q := hpq.1.trans hpq.2
  have hcl : Icc p q ⊆ Icc l r := by
    rw [← closure_Ioo hlt.ne]
    exact closure_minimal ((hsub.trans inter_subset_left).trans Ioo_subset_Icc_self) isClosed_Icc
  have hp := (hcl (left_mem_Icc.2 hlt.le)).1
  have hq := (hcl (right_mem_Icc.2 hlt.le)).2
  have hd : ∀ y ∈ Ioo p q, y ∉ Icc a b ∪ Icc a' b' := fun y hy => (hsub hy).2
  obtain ⟨d, hdpq, k, hk, hks⟩ := h.exists_straight g hg p q hp hlt hq
  exact (h.eq_of_disjoint hoff hpage hg ha hb hp hq
    (disjoint_left.2 fun y hy hy' => hd y hy' (Or.inl (Ioo_subset_Icc_self hy))) hc hdpq hf hk hs
    hks).trans (h.eq_of_disjoint hoff hpage hg hp hq ha' hb'
      (disjoint_left.2 fun y hy hy' => hd y hy (Or.inr (Ioo_subset_Icc_self hy'))) hdpq hc' hk hf'
      hks hs')

/-- **Invariants computed at a page.**  A function of families of band germs and of pages at which
they are straight, which depends only on the bands near their cores, does not change under isotopies
off the page and takes the same value at different pages at which one family is straight, is an
invariant of isotopy and does not depend on the page. -/
theorem eq_of_isGermFamily [T2Space M] [IsManifold I ∞ M] (hE : Module.finrank ℝ E = 3)
    (hgerm : ∀ c ∈ Ioo l r, ∀ g g' : Fin n → ℝ × ℝ → M, IsBandGerm I g → IsBandGerm I g' →
      (∀ i s, g i =ᶠ[𝓝 (s, 0)] g' i) → S g c → S g' c → v g c = v g' c)
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) {c c' : ℝ} (hc : c ∈ Ioo l r)
    (hc' : c' ∈ Ioo l r) (h0 : S (G 0) c) (h1 : S (G 1) c') : v (G 0) c = v (G 1) c' := by
  have hlr : l < r := hc.1.trans hc.2
  have hg : IsBandGerm I (G 0) := hG.2 0 ⟨le_rfl, zero_le_one⟩
  -- small intervals about a page
  have hint : ∀ x ∈ Ioo l r, ∃ a b, l ≤ a ∧ a < b ∧ b ≤ r ∧ b - a < (r - l) / 2 ∧ x ∈ Ioo a b :=
    fun x hx => ⟨max l (x - (r - l) / 6), min r (x + (r - l) / 6), le_max_left _ _,
      (max_lt hx.1 (by linarith)).trans (lt_min hx.2 (by linarith)), min_le_left _ _, by
        linarith [le_max_right l (x - (r - l) / 6), min_le_right r (x + (r - l) / 6)],
      max_lt hx.1 (by linarith), lt_min hx.2 (by linarith)⟩
  set 𝒰 : Set (Set M) := {U | ∃ a b, l ≤ a ∧ a < b ∧ b ≤ r ∧ b - a < (r - l) / 2 ∧
    ∀ c ∈ Ioo a b, Disjoint U (P c)}
  have h𝒰 : ∀ x, ∃ U ∈ 𝒰, U ∈ 𝓝 x := fun x => by
    obtain ⟨U, hU, a, b, ha, hab, hb, hd⟩ := h.exists_nhds x
    refine ⟨U, ⟨a, min b (a + (r - l) / 3), ha, lt_min hab (by linarith),
      (min_le_left _ _).trans hb, by linarith [min_le_right b (a + (r - l) / 3)],
      fun c hc => hd c ⟨hc.1, ?_⟩⟩, hU⟩
    exact hc.2.trans_le (min_le_left _ _)
  obtain ⟨F, hF, hFG⟩ := exists_mem_closure_of_isGermFamily hE h𝒰 hG
  have key : IsBandGerm I (fun i => F ∘ G 0 i) ∧ ∀ a b, l ≤ a → b ≤ r → b - a < (r - l) / 2 →
      ∀ d ∈ Ioo a b, ∀ f, IsIsotopyEnd I (⋃ c ∈ Ioo a b, P c) f →
        S (fun i => f ∘ F ∘ G 0 i) d → v (G 0) c = v (fun i => f ∘ F ∘ G 0 i) d := by
    clear hFG
    induction hF using Submonoid.closure_induction_left with
    | one =>
      refine ⟨hg, fun a b ha hb hlt d hd f hf hs => ?_⟩
      obtain ⟨a', b', ha', -, hb', hlt', hc''⟩ := hint c hc
      exact h.eq_of_lt hoff hpage hg ha' hb' ha hb hlt' hlt hc'' hd (.id _) hf h0 hs
    | mul_left k hk F hF ih =>
      obtain ⟨U, ⟨p, q, hp, hpq, hq, hpqlt, hU⟩, hk⟩ := hk
      obtain ⟨hgF, ih⟩ := ih
      have hgk : IsBandGerm I (fun i => (k * F) ∘ G 0 i) := hk.isBandGerm hgF
      refine ⟨hgk, fun a b ha hb hlt d hd f hf hs => ?_⟩
      obtain ⟨x, hx, j, hj, hjs⟩ := h.exists_straight _ hgF p q hp hpq hq
      have hxl := Ioo_subset_Ioo hp hq hx
      have hdis : Disjoint (⋃ c ∈ Ioo p q, P c) U := by
        simp only [disjoint_iUnion_left]
        exact fun c hc => (hU c hc).symm
      have m := hk.mono (hU x hx).subset_compl_right
      have e : (fun i => k ∘ j ∘ F ∘ G 0 i) = fun i => j ∘ (k * F) ∘ G 0 i := by
        have := hj.comp_comm hk hdis
        funext i y
        exact (congrFun this (F (G 0 i y))).symm
      have hks := h.comp x hxl _ _ m hjs
      refine (ih p q hp hq hpqlt x hx j hj hjs).trans
        ((hoff x hxl _ _ (hj.isBandGerm hgF) hjs m).symm.trans ?_)
      rw [e] at hks ⊢
      exact h.eq_of_lt hoff hpage hgk hp hq ha hb hpqlt hlt hx hd hj hf hks hs
  obtain ⟨a', b', ha', -, hb', hlt', hc''⟩ := hint c' hc'
  have hg1 : IsBandGerm I (G 1) := hG.2 1 ⟨zero_le_one, le_rfl⟩
  have hs : S (fun i => F ∘ G 0 i) c' := h.congr c' hc' _ _ key.1 hg1 hFG h1
  exact (key.2 a' b' ha' hb' hlt' c' hc'' id (.id _) hs).trans
    (hgerm c' hc' _ _ key.1 hg1 hFG hs h1)

end IsPageFamily

end FurtherNotions.KirbyIsotopy

end
