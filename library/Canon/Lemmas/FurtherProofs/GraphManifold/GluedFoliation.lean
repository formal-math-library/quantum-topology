/-
Taut foliations of two pieces make up a taut foliation of the glued space.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LocalHeights
import Canon.Lemmas.FurtherProofs.GraphManifold.OpenCollar

/-!
# Gluing taut foliations

Heights of a taut foliation go along open embeddings.  If two pieces of a space carry taut
foliations that are products near the seam, with the same heights on the seam, then they make up a
taut foliation of the space.

## Main results

* `GraphManifold.isFoliatedAt_iff_of_isOpenEmbedding`, `GraphManifold.IsTautAt.map`: foliations go
  along embeddings.
* `GraphManifold.IsGluedAlong.exists_isOpenEmbedding_seam`: the collars of the seam in the two
  pieces make up a neighbourhood of the seam.
* `GraphManifold.IsGluedAlong.exists_isTautFoliation`: the glued foliation.
-/

open Topology Set Function

noncomputable section

namespace FurtherProofs.GraphManifold

section Map

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {i : X → Y} {H : X → X → ℝ}
  {H' : Y → Y → ℝ} {x : X}

/-- **Charts of a foliation go along open embeddings.** -/
theorem isFoliatedAt_iff_of_isOpenEmbedding (hi : IsOpenEmbedding i)
    (hH : ∀ x, SameOrder x (H' (i x) ∘ i) (H x)) : IsFoliatedAt H' (i x) ↔ IsFoliatedAt H x := by
  have : Nonempty X := ⟨x⟩
  let j := hi.toOpenPartialHomeomorph i
  have hj : ∀ x, j.symm (i x) = x := fun x => j.left_inv (mem_univ x)
  constructor
  · rintro ⟨e, hx, he⟩
    refine ⟨j.trans e, ⟨mem_univ _, hx⟩, fun y hy => ?_⟩
    exact ((he (i y) hy.2).comp hi.continuous.continuousAt).trans (hH y)
  · rintro ⟨e, hx, he⟩
    have hr : j.symm.source = range i := hi.toOpenPartialHomeomorph_target i
    have hs : (j.symm.trans e).source = i '' e.source := by
      rw [OpenPartialHomeomorph.trans_source, hr]
      ext z
      constructor
      · rintro ⟨⟨y, rfl⟩, hy⟩
        exact ⟨y, hj y ▸ hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, rfl⟩, by rwa [mem_preimage, hj]⟩
    refine ⟨j.symm.trans e, hs ▸ ⟨x, hx, rfl⟩, fun z hz => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hs.le hz
    have h1 : SameOrder (j.symm (i y)) (fun z => (e z).2) (H' (i y) ∘ i) := by
      rw [hj]
      exact (he y hy).trans (hH y).symm
    refine (h1.comp (j.symm.continuousAt (hr ▸ ⟨y, rfl⟩))).trans (.of_eventuallyEq ?_)
    filter_upwards [hi.isOpen_range.mem_nhds ⟨y, rfl⟩] with w hw
    obtain ⟨w, rfl⟩ := hw
    exact congrArg (fun z => H' (i y) (i z)) (hj w)

/-- Charts of a foliation go along open embeddings of an open set. -/
theorem isFoliatedAt_iff_of_isOpen {U : Set X} (hU : IsOpen U)
    (hi : IsOpenEmbedding fun x : U => i x) (hH : ∀ x ∈ U, SameOrder x (H' (i x) ∘ i) (H x))
    (hx : x ∈ U) : IsFoliatedAt H' (i x) ↔ IsFoliatedAt H x := by
  refine (isFoliatedAt_iff_of_isOpenEmbedding (x := (⟨x, hx⟩ : U)) (H := fun x y : U => H x y) hi
    fun x => ?_).trans (isFoliatedAt_iff_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal
      fun x => .refl _ _).symm
  exact (hH x x.2).comp continuous_subtype_val.continuousAt

/-- **Tautness goes along embeddings.** -/
theorem IsTautAt.map (hi : IsEmbedding i) {E : Set X} {E' : Set Y} (hE : ∀ x ∉ E, i x ∉ E')
    (hH : ∀ x ∉ E, SameOrder x (H' (i x) ∘ i) (H x)) (h : IsTautAt H E x) :
    IsTautAt H' E' (i x) := by
  obtain ⟨S, γ, hS, hγ, hx, ⟨t, ht⟩, hSE, hγE⟩ := h
  have hSE' : ∀ y ∈ S, y ∉ E := fun y hy => disjoint_left.1 hSE hy
  have hγE' : ∀ t, γ t ∉ E := fun t => disjoint_left.1 hγE ⟨t, rfl⟩
  refine ⟨i '' S, i ∘ γ, ⟨hS.isPreconnected.image i hi.continuous.continuousOn, ?_⟩,
    ⟨hi.continuous.comp hγ.continuous, hγ.periodic.comp i, fun t => ?_⟩, ⟨x, hx, rfl⟩,
    ⟨t, γ t, ht, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [← hi.map_nhdsWithin_eq, Filter.eventually_map]
    have h1 := (continuousAt_id.prodMk continuousAt_const : ContinuousAt (fun z => (z, y)) y)
      |>.eventually (hH y (hSE' y hy))
    have h2 := (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun z => (y, z)) y)
      |>.eventually (hH y (hSE' y hy))
    filter_upwards [hS.eventually_eq y hy, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2]
      with z hz h3 h4
    exact le_antisymm (not_lt.1 fun h => (h4.1 h).ne hz.symm) (not_lt.1 fun h => (h3.1 h).ne hz)
  · exact ((hH _ (hγE' t)).comp hγ.continuous.continuousAt).trans (hγ.sameOrder t)
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hE y (hSE' y hy)
  · refine disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩
    exact hE _ (hγE' t)

end Map

section Glue

variable {A B N Y : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace N]
  [TopologicalSpace Y] {f : A → Y} {g : B → Y} {a : N → A} {b : N → B}

omit [TopologicalSpace N] in
/-- The two pieces can be exchanged. -/
theorem IsGluedAlong.symm (hY : IsGluedAlong f g a b) : IsGluedAlong g f b a where
  left := hY.right
  right := hY.left
  cover := (union_comm _ _).trans hY.cover
  eq_iff z x := eq_comm.trans ((hY.eq_iff x z).trans (exists_congr fun _ => and_comm))

omit [TopologicalSpace N] in
/-- The seam is closed. -/
theorem IsGluedAlong.isClosed_range_seam (hY : IsGluedAlong f g a b) : IsClosed (range a) := by
  rw [show range a = f ⁻¹' range g from ext fun x => ⟨?_, ?_⟩]
  · exact hY.right.isClosed_range.preimage hY.left.continuous
  · rintro ⟨y, rfl⟩
    exact ⟨b y, ((hY.eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm⟩
  · rintro ⟨z, hz⟩
    obtain ⟨y, rfl, -⟩ := (hY.eq_iff _ _).1 hz.symm
    exact ⟨y, rfl⟩

omit [TopologicalSpace N] in
/-- A set of a glued space is open if its parts in the pieces are. -/
theorem IsGluedAlong.isOpen_of_preimage (hY : IsGluedAlong f g a b) {U : Set Y}
    (hf : IsOpen (f ⁻¹' U)) (hg : IsOpen (g ⁻¹' U)) : IsOpen U := by
  have h1 : Uᶜ = f '' (f ⁻¹' U)ᶜ ∪ g '' (g ⁻¹' U)ᶜ := by
    rw [← preimage_compl, ← preimage_compl, image_preimage_eq_inter_range,
      image_preimage_eq_inter_range, ← inter_union_distrib_left, hY.cover, inter_univ]
  rw [← isClosed_compl_iff, h1]
  exact (hY.left.isClosedMap _ hf.isClosed_compl).union (hY.right.isClosedMap _ hg.isClosed_compl)

/-- **A neighbourhood of the seam.**  Open collars of the seam in the two pieces make up a
neighbourhood that is a product with the line. -/
theorem IsGluedAlong.exists_isOpenEmbedding_seam (hY : IsGluedAlong f g a b)
    {c : N × CollarHeight → A} {d : N × CollarHeight → B} (hc : IsOpenEmbedding c)
    (hd : IsOpenEmbedding d) (hca : ∀ y, c (y, .zero) = a y) (hdb : ∀ y, d (y, .zero) = b y) :
    ∃ (q : N × ℝ → Y) (φ : ℝ → CollarHeight), IsOpenEmbedding q ∧ Continuous φ ∧
      (∀ r, φ r = .zero ↔ r = 0) ∧ (∀ y r, 0 ≤ r → q (y, r) = f (c (y, φ r))) ∧
        ∀ y r, r ≤ 0 → q (y, r) = g (d (y, φ r)) := by
  let φ : ℝ → CollarHeight := fun r => ⟨|r| / (1 + |r|), by positivity, by
    rw [div_lt_one (by positivity)]
    linarith⟩
  let ψ : CollarHeight → ℝ := fun s => s / (1 - s)
  have hφ : Continuous φ := by
    refine Continuous.subtype_mk (continuous_abs.div (by fun_prop) fun r => ?_) _
    positivity
  have hψ : Continuous ψ := by
    refine continuous_subtype_val.div (by fun_prop) fun s => ?_
    linarith [s.2.2]
  have hψφ : ∀ r, ψ (φ r) = |r| := fun r => by
    have h : 0 < 1 + |r| := by positivity
    show |r| / (1 + |r|) / (1 - |r| / (1 + |r|)) = |r|
    field_simp
    ring
  have hψ0 : ∀ s, 0 ≤ ψ s := fun s => div_nonneg s.2.1 (by linarith [s.2.2])
  have hφψ : ∀ s, φ (ψ s) = s := fun s => Subtype.ext (by
    have h : 0 < 1 - (s : ℝ) := by linarith [s.2.2]
    show |ψ s| / (1 + |ψ s|) = s
    rw [abs_of_nonneg (hψ0 s)]
    show (s : ℝ) / (1 - s) / (1 + s / (1 - s)) = s
    field_simp
    ring)
  have hφn : ∀ r, φ (-r) = φ r := fun r => Subtype.ext (by simp only [φ, abs_neg])
  have hφi : ∀ r r', φ r = φ r' → |r| = |r'| := fun r r' h => by rw [← hψφ, ← hψφ, h]
  have hφ0 : ∀ r, φ r = .zero ↔ r = 0 := fun r => by
    have h0 : φ 0 = .zero := Subtype.ext (by simp [φ, CollarHeight.zero])
    exact ⟨fun h => by simpa using hφi r 0 (h.trans h0.symm), fun h => h ▸ h0⟩
  have hfg : ∀ y, f (a y) = g (b y) := fun y => (hY.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  let q : N × ℝ → Y := fun p => if 0 ≤ p.2 then f (c (p.1, φ p.2)) else g (d (p.1, φ p.2))
  have hq1 : ∀ y r, 0 ≤ r → q (y, r) = f (c (y, φ r)) := fun y r h => if_pos h
  have hq2 : ∀ y r, r ≤ 0 → q (y, r) = g (d (y, φ r)) := fun y r h => by
    rcases h.lt_or_eq with h | rfl
    · exact if_neg (not_le.2 h)
    · rw [hq1 y 0 le_rfl, (hφ0 0).2 rfl, hca, hdb, hfg]
  have hq3 : ∀ y r x, r < 0 → q (y, r) ≠ f x := fun y r x hr h => by
    rw [hq2 y r hr.le] at h
    obtain ⟨m, -, hm⟩ := (hY.eq_iff _ _).1 h.symm
    rw [← hdb] at hm
    exact hr.ne ((hφ0 r).1 (Prod.ext_iff.1 (hd.injective hm)).2)
  have hq4 : ∀ y r x, 0 < r → q (y, r) ≠ g x := fun y r x hr h => by
    rw [hq1 y r hr.le] at h
    obtain ⟨m, hm, -⟩ := (hY.eq_iff _ _).1 h
    rw [← hca] at hm
    exact hr.ne' ((hφ0 r).1 (Prod.ext_iff.1 (hc.injective hm)).2)
  refine ⟨q, φ, .of_continuous_injective_isOpenMap ?_ ?_ fun O hO => ?_, hφ, hφ0, hq1, hq2⟩
  · refine Continuous.if_le (hY.left.continuous.comp (hc.continuous.comp (by fun_prop)))
      (hY.right.continuous.comp (hd.continuous.comp (by fun_prop))) continuous_const continuous_snd
      fun p hp => (hq1 p.1 p.2 hp.le).symm.trans (hq2 p.1 p.2 hp.ge)
  · rintro ⟨y, r⟩ ⟨y', r'⟩ h
    rcases le_or_gt 0 r with hr | hr <;> rcases le_or_gt 0 r' with hr' | hr'
    · rw [hq1 y r hr, hq1 y' r' hr'] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective (hY.left.injective h))
      exact Prod.ext h1 (by simpa only [abs_of_nonneg hr, abs_of_nonneg hr'] using hφi r r' h2)
    · exact absurd (h.symm.trans (hq1 y r hr)) (hq3 _ _ _ hr')
    · exact absurd (h.trans (hq1 y' r' hr')) (hq3 _ _ _ hr)
    · rw [hq2 y r hr.le, hq2 y' r' hr'.le] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hd.injective (hY.right.injective h))
      exact Prod.ext h1 (by simpa only [abs_of_neg hr, abs_of_neg hr', neg_inj] using hφi r r' h2)
  · refine hY.isOpen_of_preimage ?_ ?_
    · rw [show f ⁻¹' (q '' O) = c '' ((fun p => (p.1, ψ p.2)) ⁻¹' O) from ?_]
      · exact hc.isOpenMap _ (hO.preimage (by fun_prop))
      ext x
      constructor
      · rintro ⟨⟨y, r⟩, hp, h⟩
        have hr : 0 ≤ r := not_lt.1 fun hr => hq3 y r x hr h
        refine ⟨(y, φ r), ?_, hY.left.injective ((hq1 y r hr).symm.trans h)⟩
        show (y, ψ (φ r)) ∈ O
        rwa [hψφ, abs_of_nonneg hr]
      · rintro ⟨⟨y, s⟩, hp, rfl⟩
        exact ⟨_, hp, (hq1 _ _ (hψ0 s)).trans (by rw [hφψ])⟩
    · rw [show g ⁻¹' (q '' O) = d '' ((fun p => (p.1, -ψ p.2)) ⁻¹' O) from ?_]
      · exact hd.isOpenMap _ (hO.preimage (by fun_prop))
      ext x
      constructor
      · rintro ⟨⟨y, r⟩, hp, h⟩
        have hr : r ≤ 0 := not_lt.1 fun hr => hq4 y r x hr h
        refine ⟨(y, φ r), ?_, hY.right.injective ((hq2 y r hr).symm.trans h)⟩
        show (y, -ψ (φ r)) ∈ O
        rwa [hψφ, abs_of_nonpos hr, neg_neg]
      · rintro ⟨⟨y, s⟩, hp, rfl⟩
        exact ⟨_, hp, (hq2 _ _ (neg_nonpos.2 (hψ0 s))).trans (by rw [hφn, hφψ])⟩

/-- **Taut foliations are glued along a seam near which they are products.** -/
theorem IsGluedAlong.exists_isTautFoliation (hY : IsGluedAlong f g a b) {h : N → N → ℝ}
    (hN : ∀ p : N × ℝ, IsFoliatedAt (fun p q => h p.1 q.1) p) (hN' : ∀ y, IsTautAt h ∅ y)
    {E : Set A} {H₁ : A → A → ℝ} {H₂ : B → B → ℝ} (h₁ : IsTautFoliation H₁ (range a ∪ E))
    (h₂ : IsTautFoliation H₂ (range b)) (ha : IsProductNear H₁ a h E)
    (hb : IsProductNear H₂ b h ∅) :
    ∃ H : Y → Y → ℝ, IsTautFoliation H (f '' E) ∧
      ∀ x ∉ range a, SameOrder x (H (f x) ∘ f) (H₁ x) := by
  classical
  obtain ⟨c, hc, hca, hcE, hcH⟩ := ha
  obtain ⟨d, hd, hdb, -, hdH⟩ := hb
  obtain ⟨q, φ, hq, hφ, hφ0, hq1, hq2⟩ := hY.exists_isOpenEmbedding_seam hc hd hca hdb
  have hfg : ∀ y, f (a y) = g (b y) := fun y => (hY.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  have hai : Injective a := fun y z hyz => by
    rw [← hca, ← hca] at hyz
    exact (Prod.ext_iff.1 (hc.injective hyz)).1
  -- the heights
  let H : Y → Y → ℝ := fun y =>
    if hy : ∃ n, f (a n) = y then extend q (fun p => h hy.choose p.1) 0 else
      if hx : ∃ x, f x = y then extend f (H₁ hx.choose) 0 else
        if hz : ∃ z, g z = y then extend g (H₂ hz.choose) 0 else 0
  have hHN : ∀ n, H (f (a n)) ∘ q = fun p => h n p.1 := fun n => by
    have hy : ∃ m, f (a m) = f (a n) := ⟨n, rfl⟩
    have h1 : hy.choose = n := hai (hY.left.injective hy.choose_spec)
    rw [show H (f (a n)) = _ from dif_pos hy, extend_comp hq.injective, h1]
  have hHA : ∀ x ∉ range a, H (f x) ∘ f = H₁ x := fun x hx => by
    have hy : ¬ ∃ n, f (a n) = f x := fun ⟨n, hn⟩ => hx ⟨n, hY.left.injective hn⟩
    have hy' : ∃ z, f z = f x := ⟨x, rfl⟩
    have h1 : hy'.choose = x := hY.left.injective hy'.choose_spec
    rw [show H (f x) = _ from (dif_neg hy).trans (dif_pos hy'), extend_comp hY.left.injective, h1]
  have hHB : ∀ z ∉ range b, H (g z) ∘ g = H₂ z := fun z hz => by
    have hy' : ¬ ∃ x, f x = g z := fun ⟨x, hx⟩ => by
      obtain ⟨n, -, hn⟩ := (hY.eq_iff _ _).1 hx
      exact hz ⟨n, hn.symm⟩
    have hy : ¬ ∃ n, f (a n) = g z := fun ⟨n, hn⟩ => hy' ⟨_, hn⟩
    have hy'' : ∃ w, g w = g z := ⟨z, rfl⟩
    have h1 : hy''.choose = z := hY.right.injective hy''.choose_spec
    rw [show H (g z) = _ from (dif_neg hy).trans ((dif_neg hy').trans (dif_pos hy'')),
      extend_comp hY.right.injective, h1]
  -- the heights at the seam
  have hφq : Continuous fun p : N × ℝ => (p.1, φ p.2) := by fun_prop
  have hqH : ∀ p, SameOrder p (H (q p) ∘ q) fun p' => h p.1 p'.1 := by
    rintro ⟨n, r⟩
    have hr0 : r ≠ 0 → φ r ≠ .zero := fun hr h => hr ((hφ0 r).1 h)
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · have h1 : d (n, φ r) ∉ range b := by
        rintro ⟨m, hm⟩
        rw [← hdb] at hm
        exact hr0 hr.ne (Prod.ext_iff.1 (hd.injective hm)).2.symm
      refine (SameOrder.of_eventuallyEq ?_).trans
        ((hdH n (φ r) (hr0 hr.ne)).comp (x := (n, r)) hφq.continuousAt)
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hr] with p hp
      show H (q (n, r)) (q (p.1, p.2)) = H₂ (d (n, φ r)) (d (p.1, φ p.2))
      rw [hq2 n r hr.le, hq2 p.1 p.2 (le_of_lt hp), ← hHB _ h1]
      rfl
    · rw [hq1 n 0 le_rfl, (hφ0 0).2 rfl, hca, hHN]
      exact .refl _ _
    · have h1 : c (n, φ r) ∉ range a := by
        rintro ⟨m, hm⟩
        rw [← hca] at hm
        exact hr0 hr.ne' (Prod.ext_iff.1 (hc.injective hm)).2.symm
      refine (SameOrder.of_eventuallyEq ?_).trans
        ((hcH n (φ r) (hr0 hr.ne')).comp (x := (n, r)) hφq.continuousAt)
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hr] with p hp
      show H (q (n, r)) (q (p.1, p.2)) = H₁ (c (n, φ r)) (c (p.1, φ p.2))
      rw [hq1 n r hr.le, hq1 p.1 p.2 (le_of_lt hp), ← hHA _ h1]
      rfl
  have hq0 : ∀ n, q (n, 0) = f (a n) := fun n => by rw [hq1 n 0 le_rfl, (hφ0 0).2 rfl, hca]
  refine ⟨H, fun y hy => ?_, fun x hx => (hHA x hx) ▸ .refl x _⟩
  by_cases hyN : ∃ n, f (a n) = y
  · obtain ⟨n, rfl⟩ := hyN
    refine ⟨?_, (hN' n).map (i := fun n => f (a n)) ?_ (fun m _ => ?_) fun m _ => ?_⟩
    · rw [← hq0]
      exact (isFoliatedAt_iff_of_isOpenEmbedding (H := fun p p' : N × ℝ => h p.1 p'.1) hq hqH).2
        (hN (n, 0))
    · rw [show (fun n => f (a n)) = q ∘ fun n => (n, 0) from funext fun n => (hq0 n).symm]
      exact hq.isEmbedding.comp (LeftInverse.isEmbedding (f := Prod.fst) (fun _ => rfl)
        continuous_fst (by fun_prop))
    · rintro ⟨x, hx, h2⟩
      exact disjoint_left.1 hcE ⟨(m, .zero), (hca m).trans (hY.left.injective h2).symm⟩ hx
    · refine .of_eventuallyEq (.of_forall fun n => ?_)
      show H (f (a m)) (f (a n)) = h m n
      rw [← hq0 n]
      exact congrFun (hHN m) (n, 0)
  rcases hY.cover.ge (mem_univ y) with ⟨x, rfl⟩ | ⟨z, rfl⟩
  · have hx : x ∉ range a := fun ⟨n, hn⟩ => hyN ⟨n, hn ▸ rfl⟩
    have hxE : x ∉ range a ∪ E := fun h => h.elim hx fun h => hy ⟨x, h, rfl⟩
    have hU : IsOpen (range a)ᶜ := hY.isClosed_range_seam.isOpen_compl
    exact ⟨(isFoliatedAt_iff_of_isOpen hU (hY.isOpenEmbedding_comp hU.isOpenEmbedding_subtypeVal
      fun n ⟨y, hy⟩ => y.2 ⟨n, hy.symm⟩) (fun x hx => (hHA x hx) ▸ .refl x _) hx).2 (h₁ x hxE).1,
      (h₁ x hxE).2.map hY.left.isEmbedding
        (fun x hx ⟨w, hw, h2⟩ => hx (Or.inr (hY.left.injective h2 ▸ hw)))
        fun x hx => (hHA x fun h => hx (Or.inl h)) ▸ .refl x _⟩
  · have hz : z ∉ range b := fun ⟨n, hn⟩ => hyN ⟨n, hn ▸ hfg n⟩
    have hU : IsOpen (range b)ᶜ := hY.symm.isClosed_range_seam.isOpen_compl
    exact ⟨(isFoliatedAt_iff_of_isOpen hU (hY.symm.isOpenEmbedding_comp
      hU.isOpenEmbedding_subtypeVal fun n ⟨y, hy⟩ => y.2 ⟨n, hy.symm⟩)
        (fun z hz => (hHB z hz) ▸ .refl z _) hz).2 (h₂ z hz).1,
      (h₂ z hz).2.map hY.right.isEmbedding (fun z hz ⟨w, hw, h2⟩ => by
        obtain ⟨n, -, hn⟩ := (hY.eq_iff _ _).1 h2
        exact hz ⟨n, hn.symm⟩) fun z hz => (hHB z hz) ▸ .refl z _⟩

end Glue

end FurtherProofs.GraphManifold
