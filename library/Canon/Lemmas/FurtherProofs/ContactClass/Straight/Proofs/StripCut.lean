/-
A page that is cut along the middles of strips.
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Side
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.GraphCut
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.Proofs.SurfaceDisc

/-!
# Cutting a page along the middles of strips

A closed page with strips is cut open along their middle lines: over each middle line the two halves
of the strip are lifted to different heights.  If the middle lines cut the page into an open disc,
then the cut page is a compact surface with this interior, so it is a closed disc.

## Main definitions

* `FurtherProofs.ContactClass.halfStrip`: one half of a strip.
* `FurtherProofs.ContactClass.cutPage`: the cut page.

## Main results

* `FurtherProofs.ContactClass.exists_isPageCut_of_squares`: the page cut.
-/

open Set Function Metric Topology FarFloer.Contact HeegaardFloer
open FarFloer.Contact.BandedDisc (sideSign abs_sideSign)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherProofs.ContactClass

/-- Over a set over which it is injective a closed map is a homeomorphism. -/
theorem exists_homeomorph_preimage {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    {f : X → M} (hf : Continuous f) (hc : IsClosedMap f) {S : Set M} (hi : InjOn f (f ⁻¹' S))
    (hS : S ⊆ range f) : ∃ e : S ≃ₜ f ⁻¹' S, ∀ s, f (e s) = s := by
  let e := (Equiv.ofBijective (S.restrictPreimage f) ⟨fun x y hxy => Subtype.ext
    (hi x.2 y.2 (congrArg Subtype.val hxy)), fun s => by
      obtain ⟨x, hx⟩ := hS s.2
      exact ⟨⟨x, mem_preimage.2 (hx ▸ s.2)⟩, Subtype.ext hx⟩⟩).toHomeomorphOfContinuousClosed
    hf.restrictPreimage (hc.restrictPreimage S)
  exact ⟨e.symm, fun s => congrArg Subtype.val (e.apply_symm_apply s)⟩

variable {M : Type*} {κ : Type*}

/-- One half of a strip `f`, lifted so that its two halves are apart over the middle line. -/
def halfStrip (f : ℝ × ℝ → M) (b : Bool) (p : I × I) : M × ℝ :=
  (f (p.1, sideSign b * p.2), sideSign b * (1 - p.2))

/-- A set `K` together with the lifted halves of strips. -/
def cutPage (K : Set M) (F : κ → ℝ × ℝ → M) : Set (M × ℝ) :=
  K ×ˢ {0} ∪ ⋃ p : κ × Bool, range (halfStrip (F p.1) p.2)

/-- The height of a point of a half of a strip. -/
theorem abs_height (b : Bool) (u : I) : |sideSign b * u| = u := by
  rw [abs_mul, abs_sideSign, one_mul, abs_of_nonneg u.2.1]

/-- A half of a strip is in the strip. -/
theorem halfStrip_mem_box (b : Bool) (p : I × I) :
    ((p.1 : ℝ), sideSign b * p.2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
  ⟨p.1.2, abs_le.1 ((abs_height b p.2).trans_le p.2.2.2)⟩

/-- A half of a strip is in the cut page. -/
theorem halfStrip_mem (K : Set M) (F : κ → ℝ × ℝ → M) (i : κ) (b : Bool) (p : I × I) :
    halfStrip (F i) b p ∈ cutPage K F :=
  Or.inr (mem_iUnion.2 ⟨(i, b), mem_range_self p⟩)

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {δ : ℝ} {F : κ → ℝ × ℝ → M}
  (h : IsStripSystem π T δ F)

include h

/-- The halves of the strips are embedded, and they are disjoint off the middle lines. -/
theorem halfStrip_eq {i j : κ} {b c : Bool} {p q : I × I}
    (he : (halfStrip (F i) b p).1 = (halfStrip (F j) c q).1) :
    i = j ∧ p = q ∧ (b = c ∨ c = (!b) ∧ (p.2 : ℝ) = 0) := by
  obtain ⟨rfl, h1⟩ := h.eq_of_apply_eq (halfStrip_mem_box b p) (halfStrip_mem_box c q) he
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
  have h4 : (p.2 : ℝ) = q.2 :=
    (abs_height b p.2).symm.trans ((congrArg abs h3).trans (abs_height c q.2))
  refine ⟨rfl, Prod.ext (Subtype.ext h2) (Subtype.ext h4), ?_⟩
  refine (Bool.eq_or_eq_not c b).imp Eq.symm fun hc => ⟨hc, ?_⟩
  subst hc
  cases b <;> simp only [sideSign, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false,
    if_true] at h3 <;> linarith

/-- The halves of the strips are continuous. -/
theorem continuous_halfStrip (i : κ) (b : Bool) : Continuous (halfStrip (F i) b) :=
  ((h.continuousOn i).comp_continuous (by fun_prop) (halfStrip_mem_box b)).prodMk (by fun_prop)

/-- The middle lines of the strips are closed. -/
theorem isClosed_iUnion_arc [T2Space M] [Finite κ] :
    IsClosed (⋃ i, IsContactDiagram.arc (F i)) :=
  isClosed_iUnion_of_finite fun i => (isCompact_Icc.image_of_continuousOn ((h.continuousOn i).comp
    (by fun_prop) fun s hs => ⟨hs, by norm_num⟩)).isClosed

variable {K : Set M} (hK : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, F i p ∉ K)

omit h [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
include hK in
/-- In `K` are at most the outer edges of the strips. -/
theorem halfStrip_snd {i : κ} {b : Bool} {p : I × I} (hp : (halfStrip (F i) b p).1 ∈ K) :
    (halfStrip (F i) b p).2 = 0 := by
  have h1 : ¬ |sideSign b * p.2| < 1 := fun h1 => hK i _ ⟨p.1.2, abs_lt.1 h1⟩ hp
  rw [abs_height, not_lt] at h1
  simp [halfStrip, le_antisymm p.2.2.2 h1]

include hK in
/-- **The fibres.**  Only the two sides of an arc lie over the same points. -/
theorem eq_or_of_fst_eq {x y : M × ℝ} (hx : x ∈ cutPage K F) (hy : y ∈ cutPage K F)
    (he : x.1 = y.1) : x = y ∨ ∃ i b s,
      x = halfStrip (F i) b (s, 0) ∧ y = halfStrip (F i) (!b) (s, 0) := by
  rcases hx with ⟨hx, hx'⟩ | hx <;> rcases hy with ⟨hy, hy'⟩ | hy
  · exact Or.inl (Prod.ext he (hx'.trans hy'.symm))
  · obtain ⟨⟨i, b⟩, p, rfl⟩ := mem_iUnion.1 hy
    exact Or.inl (Prod.ext he (hx'.trans (halfStrip_snd hK (he ▸ hx)).symm))
  · obtain ⟨⟨i, b⟩, p, rfl⟩ := mem_iUnion.1 hx
    exact Or.inl (Prod.ext he ((halfStrip_snd hK (he ▸ hy)).trans hy'.symm))
  · obtain ⟨⟨i, b⟩, p, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨⟨j, c⟩, q, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨rfl, rfl, rfl | ⟨rfl, h0⟩⟩ := halfStrip_eq h he
    · exact Or.inl rfl
    · exact Or.inr ⟨i, b, p.1, by rw [← Subtype.ext (a1 := p.2) (a2 := 0) h0],
        by rw [← Subtype.ext (a1 := p.2) (a2 := 0) h0]⟩

omit hK in
/-- **The page cut.**  If the strips are open in the closed page, their middle lines cut it into an
open disc and the other points of the binding have neighbourhoods that are squares with one side in
the binding, then the page has a page cut. -/
theorem exists_isPageCut_of_squares [T2Space M] [Finite κ]
    (hP : IsCompact ((⋃ i, range (L i)) ∪ {q | π q = -1}))
    (hO : ∀ i, ∃ O, IsOpen O ∧ O ∩ ((⋃ i, range (L i)) ∪ {q | π q = -1}) =
      F i '' (Icc 0 1 ×ˢ Ioo (-1) 1))
    (hdisc : Nonempty (↥(({q | π q = -1} \ ⋃ i, range (L i)) \
      ⋃ i, IsContactDiagram.arc (F i)) ≃ₜ Metric.ball (0 : ℂ) 1))
    (hsq : ∀ q ∈ ⋃ i, range (L i), q ∉ ⋃ i, IsContactDiagram.arc (F i) → ∃ f : I × I → M,
      Continuous f ∧ Injective f ∧ range f ⊆ ((⋃ i, range (L i)) ∪ {q | π q = -1}) \
        ⋃ i, IsContactDiagram.arc (F i) ∧
      range f ∈ 𝓝[(⋃ i, range (L i)) ∪ {q | π q = -1}] q ∧ ∃ s, f (s, 0) = q) :
    ∃ (Q : ℂ → M) (a : κ × Bool → ℝ → ℂ),
      IsPageCut (⋃ i, range (L i)) π Q a fun i s => F i ((s + 1) / 2, 0) := by
  set B := ⋃ i, range (L i)
  set P := B ∪ {q | π q = -1} with hPdef
  set A := ⋃ i, IsContactDiagram.arc (F i) with hA
  choose O hO hOP using hO
  have hst : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F i p ∈ P := fun i p hp => by
    by_cases hB : F i p ∈ B
    · exact Or.inl hB
    · have := mt (strip_mem_binding_iff h i hp).2 hB
      push Not at this
      exact Or.inr (h.mem_page i p ⟨⟨lt_of_le_of_ne hp.1.1 this.1.symm,
        lt_of_le_of_ne hp.1.2 this.2⟩, hp.2⟩).1
  -- the cut page
  let K : Set M := P \ ⋃ i, O i
  have hK : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1, F i p ∉ K := fun i p hp hpK =>
    hpK.2 (mem_iUnion.2 ⟨i, ((hOP i).ge (mem_image_of_mem _ hp)).1⟩)
  have hKc : IsCompact (K ×ˢ {(0 : ℝ)}) := (hP.diff (isOpen_iUnion hO)).prod isCompact_singleton
  have : CompactSpace (cutPage K F) := isCompact_iff_compactSpace.1 (hKc.union (isCompact_iUnion
    fun p : κ × Bool => isCompact_range (continuous_halfStrip h p.1 p.2)))
  let f : cutPage K F → M := fun x => x.1.1
  have hf : Continuous f := continuous_fst.comp continuous_subtype_val
  let S : κ → Bool → I × I → cutPage K F := fun i b p => ⟨_, halfStrip_mem K F i b p⟩
  have hS : ∀ i b, Continuous (S i b) := fun i b => (continuous_halfStrip h i b).subtype_mk _
  have hfS : ∀ i b s, f (S i b (s, 0)) = F i (s, 0) := fun i b s => by simp [f, S, halfStrip]
  have hfr : range f = P := by
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨⟨x, hx | hx⟩, rfl⟩
      · exact hx.1.1
      · obtain ⟨⟨i, b⟩, p, rfl⟩ := mem_iUnion.1 hx
        exact hst i _ (halfStrip_mem_box b p)
    · by_cases hqO : q ∈ ⋃ i, O i
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hqO
        obtain ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩ := (hOP i).le ⟨hi, hq⟩
        rcases le_total 0 u with h0 | h0
        · exact ⟨S i true (⟨s, hs⟩, ⟨u, h0, hu.2.le⟩), by simp [f, S, halfStrip, sideSign]⟩
        · exact ⟨S i false (⟨s, hs⟩, ⟨-u, by linarith, by linarith [hu.1]⟩), by
            simp [f, S, halfStrip, sideSign]⟩
      · exact ⟨⟨(q, 0), Or.inl ⟨⟨hq, hqO⟩, rfl⟩⟩, rfl⟩
  have hfib : ∀ x y, f x = f y → x = y ∨ ∃ i b s, x = S i b (s, 0) ∧ y = S i (!b) (s, 0) :=
    fun x y hxy => (eq_or_of_fst_eq h hK x.2 y.2 hxy).imp Subtype.ext
      fun ⟨i, b, s, h1, h2⟩ => ⟨i, b, s, Subtype.ext h1, Subtype.ext h2⟩
  have hfA : ∀ i b s, f (S i b (s, 0)) ∈ A := fun i b s =>
    mem_iUnion.2 ⟨i, s, s.2, (hfS i b s).symm⟩
  have hside : ∀ x, f x ∈ A → ∃ i b s, x = S i b (s, 0) := fun x hx => by
    obtain ⟨i, s, hs, he⟩ := mem_iUnion.1 hx
    rcases hfib x (S i true (⟨s, hs⟩, 0)) (he.symm.trans (hfS i true ⟨s, hs⟩).symm) with
      h1 | ⟨j, b, r, h1, -⟩
    exacts [⟨i, true, _, h1⟩, ⟨j, b, r, h1⟩]
  have hinj : InjOn f (f ⁻¹' Aᶜ) := fun x hx y _ hxy => by
    refine (hfib x y hxy).resolve_right ?_
    rintro ⟨i, b, s, rfl, -⟩
    exact hx (hfA i b s)
  -- its interior
  let D := ({q | π q = -1} \ B) \ A
  have hDf : ∀ x, f x ∈ D ↔ f x ∉ B ∧ f x ∉ A := fun x =>
    ⟨fun hx => ⟨hx.1.2, hx.2⟩, fun hx => ⟨⟨(hfr.le (mem_range_self x)).resolve_left hx.1, hx.1⟩,
      hx.2⟩⟩
  have hA' : IsClosed A := isClosed_iUnion_arc h
  have hU : IsOpen (f ⁻¹' D) := by
    rw [show f ⁻¹' D = f ⁻¹' (Bᶜ ∩ Aᶜ) from Set.ext hDf]
    exact (L.isClosed_carrier.isOpen_compl.inter hA'.isOpen_compl).preimage hf
  obtain ⟨ψ⟩ := hdisc
  obtain ⟨e₀, -⟩ := exists_homeomorph_preimage hf hf.isClosedMap (S := D)
    (hinj.mono fun x hx => hx.2) fun q hq => hfr ▸ Or.inr hq.1.1
  -- its boundary
  have hnhds : ∀ i b s, range (S i b) ∈ 𝓝 (S i b (s, 0)) := fun i b s => by
    let N : Set (M × ℝ) := K ×ˢ {0} ∪
      ⋃ q ∈ {q : κ × Bool | q ≠ (i, b)}, range (halfStrip (F q.1) q.2)
    have hN : IsClosed N := hKc.isClosed.union ((Set.toFinite _).isClosed_biUnion fun q _ =>
      (isCompact_range (continuous_halfStrip h q.1 q.2)).isClosed)
    have hz : (S i b (s, 0)).1 ∉ N := by
      rintro (⟨-, h0⟩ | h0)
      · cases b <;> simp [S, halfStrip, sideSign] at h0
      · obtain ⟨⟨j, c⟩, hq, p, hp⟩ := mem_iUnion₂.1 h0
        obtain ⟨rfl, rfl, rfl | ⟨rfl, -⟩⟩ := halfStrip_eq h (congrArg Prod.fst hp)
        · exact hq rfl
        · have := congrArg Prod.snd hp
          cases c <;> simp [S, halfStrip, sideSign] at this <;> norm_num at this
    filter_upwards [(hN.isOpen_compl.preimage continuous_subtype_val).mem_nhds hz] with x hx
    rcases x.2 with h1 | h1
    · exact absurd (Or.inl h1) hx
    · obtain ⟨q, p, hp⟩ := mem_iUnion.1 h1
      obtain rfl : q = (i, b) := by_contra fun hq => hx (Or.inr (mem_iUnion₂.2 ⟨q, hq, p, hp⟩))
      exact ⟨p, Subtype.ext hp⟩
  have hsi : ∀ i b, Injective (S i b) := fun i b p q hpq =>
    (halfStrip_eq h (congrArg (fun x => x.1.1) hpq)).2.1
  obtain ⟨e, he⟩ := exists_homeomorph_closedBall hU (ψ.symm.trans e₀) fun x hx => by
    by_cases hxA : f x ∈ A
    · obtain ⟨i, b, s, rfl⟩ := hside x hxA
      exact ⟨S i b, hS i b, hsi i b, hnhds i b s, s, rfl⟩
    · have hxB : f x ∈ B := by_contra fun hxB => hx ((hDf x).2 ⟨hxB, hxA⟩)
      obtain ⟨g, hg, hgi, hgr, hgn, s, hgs⟩ := hsq _ hxB hxA
      obtain ⟨k, hk⟩ := exists_homeomorph_preimage hf hf.isClosedMap (S := range g)
        (hinj.mono fun y hy => (hgr hy).2) fun q hq => hfr ▸ (hgr hq).1
      have hφ : ∀ p, f (k ⟨g p, mem_range_self p⟩) = g p := fun p => hk _
      refine ⟨fun p => k ⟨g p, mem_range_self p⟩, by fun_prop, fun p q hpq => hgi ?_, ?_, s, ?_⟩
      · rw [← hφ p, ← hφ q]
        exact congrArg f hpq
      · have h1 : f ⁻¹' range g ∈ 𝓝 x := tendsto_nhdsWithin_iff.2 ⟨hf.continuousAt,
          Filter.Eventually.of_forall fun y => hfr ▸ mem_range_self y⟩ hgn
        filter_upwards [h1] with y hy
        obtain ⟨p, hp⟩ := hy
        exact ⟨p, hinj (by rw [mem_preimage, hφ]; exact (hgr (mem_range_self p)).2)
          (by rw [mem_preimage, ← hp]; exact (hgr (mem_range_self p)).2) ((hφ p).trans hp)⟩
      · exact hinj (by rw [mem_preimage, hφ]; exact (hgr (mem_range_self _)).2) hxA
          ((hφ _).trans hgs)
  -- the cut
  have hnorm : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 ↔ f (e z) ∈ B ∨ f (e z) ∈ A := fun z => by
    rw [← not_iff_not, not_or, ← hDf, ← mem_preimage, he, lt_iff_le_and_ne,
      and_iff_right (mem_closedBall_zero_iff.1 z.2)]
  let Q : ℂ → M := extend Subtype.val (f ∘ e) fun _ => f (e ⟨0, mem_closedBall_self zero_le_one⟩)
  have hQ : ∀ z : closedBall (0 : ℂ) 1, Q z = f (e z) := Subtype.val_injective.extend_apply _ _
  let c : ℝ → I := fun s => projIcc 0 1 zero_le_one ((s + 1) / 2)
  have hc : ∀ s ∈ Icc (-1 : ℝ) 1, (c s : ℝ) = (s + 1) / 2 := fun s hs => by
    simp only [c, projIcc_of_mem zero_le_one (x := (s + 1) / 2)
      ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  let a : κ × Bool → ℝ → ℂ := fun p s => e.symm (S p.1 p.2 (c s, 0))
  have hQa : ∀ i b s, Q (a (i, b) s) = F i (c s, 0) := fun i b s => by
    rw [hQ, e.apply_symm_apply, hfS]
  have hcs : ∀ s : I, c (2 * s - 1) = s := fun s => Subtype.ext (by
    rw [hc _ ⟨by linarith [s.2.1], by linarith [s.2.2]⟩]
    ring)
  have hinja : ∀ {p q s t}, a p s = a q t → p = q ∧ c s = c t := fun {p q s t} hst => by
    have h1 := congrArg Subtype.val (e.symm.injective (Subtype.ext hst))
    obtain ⟨h2, h3, h4⟩ := halfStrip_eq h (congrArg Prod.fst h1)
    refine ⟨Prod.ext h2 (h4.resolve_right fun h5 => ?_), congrArg Prod.fst h3⟩
    have h6 := congrArg Prod.snd h1
    obtain ⟨i, b⟩ := p
    obtain ⟨j, b'⟩ := q
    obtain rfl : b' = !b := h5.1
    cases b <;> simp [S, halfStrip, sideSign] at h6 <;> norm_num at h6
  exact ⟨Q, a,
    { continuousOn := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact (hf.comp e.continuous).congr fun z => (hQ z).symm
      image_eq := by
        rw [image_eq_range, show (fun z : closedBall (0 : ℂ) 1 => Q z) = f ∘ e from funext hQ,
          e.surjective.range_comp, hfr]
      continuousOn_side := fun p => (continuous_subtype_val.comp (e.symm.continuous.comp
        ((hS _ _).comp ((continuous_projIcc.comp (by fun_prop)).prodMk
          continuous_const)))).continuousOn
      injOn_side := fun p s hs t ht hst => by
        have := congrArg Subtype.val (hinja hst).2
        rw [hc s hs, hc t ht] at this
        linarith
      norm_side := fun p s _ => (hnorm _).2 (Or.inr (by
        rw [e.apply_symm_apply]
        exact hfA _ _ _))
      disjoint_side := fun p q hpq => Set.disjoint_left.2 (by
        rintro _ ⟨s, -, rfl⟩ ⟨t, -, hst⟩
        exact hpq (hinja hst).1.symm)
      apply_side := fun i b s hs => by rw [hQa, hc s hs]
      eq_or_of_apply_eq := fun {x y} hx hy hxy => by
        rw [hQ ⟨x, hx⟩, hQ ⟨y, hy⟩] at hxy
        refine (hfib _ _ hxy).imp (fun h1 => congrArg Subtype.val (e.injective h1)) ?_
        rintro ⟨i, b, s, h1, h2⟩
        refine ⟨i, b, 2 * s - 1, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩, ?_, ?_⟩
        · rw [← hcs s] at h1
          exact congrArg Subtype.val (e.symm_apply_eq.2 h1.symm).symm
        · rw [← hcs s] at h2
          exact congrArg Subtype.val (e.symm_apply_eq.2 h2.symm).symm
      mem_iff := fun {x} hx => by
        rw [hQ ⟨x, hx⟩, hnorm ⟨x, hx⟩]
        constructor
        · intro hB
          refine ⟨Or.inl hB, ?_⟩
          rintro ⟨i, b⟩ ⟨s, hs, rfl⟩
          rw [← hQ, hQa, hc s (Ioo_subset_Icc_self hs), strip_mem_binding_iff h i
            ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by norm_num⟩] at hB
          rcases hB with h1 | h1 <;> linarith [hs.1, hs.2]
        · rintro ⟨hB | hA, hn⟩
          · exact hB
          · obtain ⟨i, b, s, h1⟩ := hside _ hA
            rw [h1, hfS, strip_mem_binding_iff h i ⟨s.2, by norm_num⟩]
            by_contra! hne
            refine hn (i, b) ⟨2 * s - 1, ⟨?_, ?_⟩, ?_⟩
            · linarith [lt_of_le_of_ne s.2.1 (Ne.symm hne.1)]
            · linarith [lt_of_le_of_ne s.2.2 hne.2]
            · simp only [a, hcs]
              exact congrArg Subtype.val (e.symm_apply_eq.2 h1.symm) }⟩

end FurtherProofs.ContactClass
