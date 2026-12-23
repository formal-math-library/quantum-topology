/-
A diagonal flip of a triangulated polygon is a triangulated polygon.
-/
import Canon.Lemmas.FurtherTheory.ThreeDIndex.FlipCrossing
import Canon.ThreeDIndex.Invariance.Proofs.Layering.Triangles
import Canon.ThreeDIndex.Invariance.Proofs.Subordination

/-!
# Diagonal flips of triangulated ideal polygons

A tetrahedron laid by two of its sides on two triangles of a triangulated ideal polygon exchanges
them for its two other sides, and these with the rest of the triangles triangulate the polygon
again.

## Main results

* `Published2.Links.LayeredPillow.isPolygonTriangulation_flip`
-/

noncomputable section

open Set Hyperbolic TuraevViro TuraevViro.GluedTetrahedra SpineCalculus
open scoped Manifold

namespace Published2.Links.LayeredPillow

/-- A point at infinity is not in the hull of others. -/
theorem notMem_convexHull {p : OnePoint ℂ} {A : Set (OnePoint ℂ)} (hp : p ∉ A) :
    kleinPoint p ∉ convexHull ℝ (kleinPoint '' A) := by
  intro h
  have hlin : IsLinearMap ℝ fun y : Fin 3 → ℝ => ∑ i, kleinPoint p i * y i :=
    ⟨fun u w => by simp [mul_add, Finset.sum_add_distrib],
      fun c u => by simp [Finset.mul_sum, mul_left_comm]⟩
  have hlt := convexHull_min (t := {y | ∑ i, kleinPoint p i * y i < 1}) ?_
    (convex_halfSpace_lt hlin 1) h
  · have hp := sum_sq_kleinPoint p
    simp only [mem_ofPred_eq, Fin.sum_univ_three] at hlt
    nlinarith
  · rintro _ ⟨q, hq, rfl⟩
    exact sum_mul_kleinPoint_lt_one fun e => hp (kleinPoint_injective e ▸ hq)

variable {p q r s : OnePoint ℂ} {u x : Fin 3 → ℝ}

/-- The hull of two points at infinity is the chord between them. -/
theorem convexHull_chord (p q : OnePoint ℂ) :
    convexHull ℝ (kleinPoint '' {p, q}) = segment ℝ (kleinPoint p) (kleinPoint q) := by
  rw [image_pair, convexHull_pair]

/-- A point of the hull of three points at infinity lies between one of them and the opposite
chord. -/
theorem exists_of_mem_convexHull (h : u ∈ convexHull ℝ (kleinPoint '' {r, p, q})) :
    ∃ y ∈ segment ℝ (kleinPoint p) (kleinPoint q), u ∈ segment ℝ (kleinPoint r) y := by
  rw [image_insert_eq, convexHull_insert ((insert_nonempty _ _).image _), convexHull_chord,
    convexJoin_singleton_left] at h
  simpa using h

/-- On the other side of a crossed chord the coordinate is negative. -/
theorem coord_neg {f : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ} (hr : f (kleinPoint r) = 1)
    (hp : f (kleinPoint p) = 0) (hq : f (kleinPoint q) = 0) (hs : s ∉ ({p, q} : Set (OnePoint ℂ)))
    (h : (segment ℝ (kleinPoint r) (kleinPoint s) ∩
      segment ℝ (kleinPoint p) (kleinPoint q)).Nonempty) : f (kleinPoint s) < 0 := by
  obtain ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, h2⟩ := h
  obtain ⟨c, d, -, -, hcd, e⟩ := id h2
  have e' := congrArg f e
  rw [Convex.combo_affine_apply hcd, Convex.combo_affine_apply hab, hr, hp, hq] at e'
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at e'
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    rw [zero_smul, zero_add, one_smul, ← convexHull_chord] at h2
    exact absurd h2 (notMem_convexHull hs)
  · nlinarith

/-- A point of a segment cut in two lies in one of the parts. -/
theorem mem_segment_or {a b y : Fin 3 → ℝ} (hx : x ∈ segment ℝ a b) (hy : y ∈ segment ℝ a b) :
    y ∈ segment ℝ a x ∨ y ∈ segment ℝ x b := by
  have key : ∀ (a b : Fin 3 → ℝ) (t t' : ℝ), 0 ≤ t' → t' ≤ t →
      AffineMap.lineMap a b t' ∈ segment ℝ a (AffineMap.lineMap a b t) := by
    intro a b t t' h0 h
    rw [mem_segment_iff_wbtw]
    rcases (h0.trans h).eq_or_lt with rfl | ht
    · obtain rfl : t' = 0 := le_antisymm h h0
      simp
    · refine ⟨t' / t, ⟨div_nonneg h0 ht.le, div_le_one_of_le₀ h ht.le⟩, ?_⟩
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right, smul_smul,
        div_mul_cancel₀ _ ht.ne']
  rw [segment_eq_image_lineMap] at hx hy
  obtain ⟨t, ht, rfl⟩ := hx
  obtain ⟨t', ht', rfl⟩ := hy
  rcases le_total t' t with h | h
  · exact .inl (key a b t t' ht'.1 h)
  · right
    have := key b a (1 - t) (1 - t') (sub_nonneg.2 ht'.2) (by linarith)
    rwa [AffineMap.lineMap_apply_one_sub, AffineMap.lineMap_apply_one_sub, segment_symm] at this

/-- Three of four points with crossing chords `r s` and `p q`: a triangle on `r s` is covered by the
triangles on `p q`. -/
theorem convexHull_subset_union (hx : x ∈ segment ℝ (kleinPoint r) (kleinPoint s))
    (hx' : x ∈ segment ℝ (kleinPoint p) (kleinPoint q)) :
    convexHull ℝ (kleinPoint '' {p, r, s}) ⊆
      convexHull ℝ (kleinPoint '' {p, q, r}) ∪ convexHull ℝ (kleinPoint '' {p, q, s}) := by
  intro u hu
  obtain ⟨y, hy, hu⟩ := exists_of_mem_convexHull hu
  have hsub : ∀ t, segment ℝ (kleinPoint p) (kleinPoint q) ⊆
      convexHull ℝ (kleinPoint '' {p, q, t}) := fun t => by
    rw [← convexHull_chord]
    exact convexHull_mono (image_mono (by grind))
  have hmem : ∀ t, ∀ z ∈ ({p, q, t} : Set (OnePoint ℂ)), kleinPoint z ∈
      convexHull ℝ (kleinPoint '' {p, q, t}) := fun t z hz =>
    subset_convexHull ℝ _ (mem_image_of_mem _ hz)
  have hin : ∀ t, y ∈ convexHull ℝ (kleinPoint '' {p, q, t}) →
      u ∈ convexHull ℝ (kleinPoint '' {p, q, t}) := fun t hyt =>
    (convex_convexHull ℝ _).segment_subset (hmem t p (by simp)) hyt hu
  rcases mem_segment_or hx hy with h | h
  · exact .inl (hin r ((convex_convexHull ℝ _).segment_subset (hmem r r (by simp)) (hsub r hx') h))
  · exact .inr (hin s ((convex_convexHull ℝ _).segment_subset (hsub s hx') (hmem s s (by simp)) h))

/-- The coordinate of a vertex of a triangle is not negative on the triangle. -/
theorem coord_nonneg {f : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ} (hr : f (kleinPoint r) = 1)
    (hp : f (kleinPoint p) = 0) (hq : f (kleinPoint q) = 0)
    (hu : u ∈ convexHull ℝ (kleinPoint '' {p, q, r})) : 0 ≤ f u := by
  refine convexHull_min (t := f ⁻¹' Ici 0) ?_ ((convex_Ici (0 : ℝ)).affine_preimage f) hu
  rintro _ ⟨z, rfl | rfl | rfl, rfl⟩
  exacts [hp.ge, hq.ge, hr.ge.trans' zero_le_one]

/-- The coordinate of the vertex `r` of a triangle with vertices `p`, `q` and `r`. -/
theorem exists_coord (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ f : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ, f (kleinPoint r) = 1 ∧ f (kleinPoint p) = 0 ∧
      f (kleinPoint q) = 0 := by
  classical
  obtain ⟨f, hr, hf⟩ :=
    exists_triangle_coord (G := {p, q, r}) Finset.card_le_three (r := r) (by simp)
  exact ⟨f, hr, hf p (by simp) hpr, hf q (by simp) hqr⟩

variable (hpr : p ≠ r) (hqr : q ≠ r) (hs : s ∉ ({p, q} : Set (OnePoint ℂ)))
  (h : (segment ℝ (kleinPoint r) (kleinPoint s) ∩
    segment ℝ (kleinPoint p) (kleinPoint q)).Nonempty)
include hpr hqr hs h

/-- Triangles on the two sides of a crossed chord meet in the chord. -/
theorem convexHull_inter_subset_chord :
    convexHull ℝ (kleinPoint '' {p, q, r}) ∩ convexHull ℝ (kleinPoint '' {p, q, s}) ⊆
      convexHull ℝ (kleinPoint '' {p, q}) := by
  rintro u ⟨hu, hu'⟩
  obtain ⟨f, hr, hp, hq⟩ := exists_coord hpr hqr
  have hneg := coord_neg hr hp hq hs h
  have h0 : f u ≤ 0 := by
    refine convexHull_min (t := f ⁻¹' Iic 0) ?_ ((convex_Iic (0 : ℝ)).affine_preimage f) hu'
    rintro _ ⟨z, rfl | rfl | rfl, rfl⟩
    exacts [hp.le, hq.le, hneg.le]
  have h1 := coord_nonneg hr hp hq hu
  rw [show ({p, q, r} : Set (OnePoint ℂ)) = {r, p, q} by grind] at hu
  obtain ⟨_, hy, a, b, ha, hb, hab, rfl⟩ := exists_of_mem_convexHull hu
  obtain ⟨c, d, hc, hd, hcd, rfl⟩ := id hy
  rw [Convex.combo_affine_apply hab, Convex.combo_affine_apply hcd, hr, hp, hq] at h0 h1
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at h0 h1
  obtain rfl : a = 0 := le_antisymm h0 h1
  obtain rfl : b = 1 := by linarith
  rwa [zero_smul, zero_add, one_smul, convexHull_chord]

/-- A side of a quadrangle meets the triangle on the other side of it in a vertex. -/
theorem eq_of_mem_of_mem (hu : u ∈ convexHull ℝ (kleinPoint '' {s, p}))
    (hu' : u ∈ convexHull ℝ (kleinPoint '' {p, q, r})) : u = kleinPoint p := by
  obtain ⟨f, hr, hp, hq⟩ := exists_coord hpr hqr
  have hneg := coord_neg hr hp hq hs h
  have h1 := coord_nonneg hr hp hq hu'
  rw [convexHull_chord] at hu
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hu
  rw [Convex.combo_affine_apply hab, hp] at h1
  simp only [smul_eq_mul, mul_zero, add_zero] at h1
  obtain rfl : a = 0 := by nlinarith
  obtain rfl : b = 1 := by linarith
  simp

omit hpr hqr hs h

/-- A polygon with the triangle `Z` and the triangles on a crossed chord `r w`: after the flip to
the chord `p q` the triangle `Z` meets the new triangles in faces. -/
theorem convexHull_inter_subset_flip {w : OnePoint ℂ} {Z : Set (OnePoint ℂ)}
    (hnd : [p, q, r, w].Nodup)
    (h : (segment ℝ (kleinPoint r) (kleinPoint w) ∩
      segment ℝ (kleinPoint p) (kleinPoint q)).Nonempty)
    (hp : convexHull ℝ (kleinPoint '' Z) ∩ convexHull ℝ (kleinPoint '' {p, r, w}) ⊆
      convexHull ℝ (kleinPoint '' (Z ∩ {p, r, w})))
    (hq : convexHull ℝ (kleinPoint '' Z) ∩ convexHull ℝ (kleinPoint '' {q, r, w}) ⊆
      convexHull ℝ (kleinPoint '' (Z ∩ {q, r, w})))
    (hZ : ¬(r ∈ Z ∧ w ∈ Z)) :
    convexHull ℝ (kleinPoint '' Z) ∩ convexHull ℝ (kleinPoint '' {p, q, r}) ⊆
      convexHull ℝ (kleinPoint '' (Z ∩ {p, q, r})) := by
  have half : ∀ p q : OnePoint ℂ, [p, q, r, w].Nodup →
      (segment ℝ (kleinPoint r) (kleinPoint w) ∩
        segment ℝ (kleinPoint p) (kleinPoint q)).Nonempty →
      convexHull ℝ (kleinPoint '' Z) ∩ convexHull ℝ (kleinPoint '' {p, r, w}) ⊆
        convexHull ℝ (kleinPoint '' (Z ∩ {p, r, w})) →
      ∀ u ∈ convexHull ℝ (kleinPoint '' Z), u ∈ convexHull ℝ (kleinPoint '' {p, q, r}) →
        u ∈ convexHull ℝ (kleinPoint '' {p, r, w}) →
          u ∈ convexHull ℝ (kleinPoint '' (Z ∩ {p, q, r})) := by
    intro p q hnd h hp u hu ht hs
    have hs' := hp ⟨hu, hs⟩
    by_cases hw : w ∈ Z
    · have hr : r ∉ Z := fun hr => hZ ⟨hr, hw⟩
      have hsub : Z ∩ {p, r, w} ⊆ {w, p} := by
        rintro x ⟨hx, rfl | rfl | rfl⟩
        exacts [.inr rfl, absurd hx hr, .inl rfl]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      obtain rfl := eq_of_mem_of_mem hnd.1.2.1 hnd.2.1.1
        (by simp [Ne.symm hnd.1.2.2, Ne.symm hnd.2.1.2]) h
        (convexHull_mono (image_mono hsub) hs') ht
      refine subset_convexHull ℝ _ (mem_image_of_mem _ ⟨?_, by simp⟩)
      by_contra hpZ
      exact notMem_convexHull hpZ hu
    · refine convexHull_mono (image_mono ?_) hs'
      rintro x ⟨hx, rfl | rfl | rfl⟩
      exacts [⟨hx, by simp⟩, ⟨hx, by simp⟩, absurd hx hw]
  rintro u ⟨hu, ht⟩
  obtain ⟨x, hx, hx'⟩ := id h
  have hcov := convexHull_subset_union (p := r) (q := w) (r := p) (s := q) hx' hx
  rw [show ({r, p, q} : Set (OnePoint ℂ)) = {p, q, r} by grind,
    show ({r, w, p} : Set (OnePoint ℂ)) = {p, r, w} by grind,
    show ({r, w, q} : Set (OnePoint ℂ)) = {q, r, w} by grind] at hcov
  rcases hcov ht with hs | hs
  · exact half p q hnd h hp u hu ht hs
  · rw [show ({p, q, r} : Set (OnePoint ℂ)) = {q, p, r} by grind] at ht ⊢
    refine half q p ?_ (by rwa [segment_symm ℝ (kleinPoint q)]) hq u hu ht hs
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢
    tauto

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}
  {v : T.Lift S → Fin 4 → OnePoint ℂ} {F : Set (OnePoint ℂ)} {X : Set (T.Lift S × Fin 4)}

/-- The common edge of two triangles of a triangulated polygon crosses the chord between their two
other vertices. -/
theorem chords_cross (hX : IsPolygonTriangulation v F X) {z z' : T.Lift S × Fin 4} (hz : z ∈ X)
    (hz' : z' ∈ X) (hnd : [p, q, r, s].Nodup) (h : sideVertices v z = {p, r, s})
    (h' : sideVertices v z' = {q, r, s}) :
    (segment ℝ (kleinPoint r) (kleinPoint s) ∩
      segment ℝ (kleinPoint p) (kleinPoint q)).Nonempty := by
  have hinj : Function.Injective ![p, q, r, s] := List.nodup_ofFn.1 (by simpa using hnd)
  have hF : ∀ i, ![p, q, r, s] i ∈ F := by
    have h1 := (hX.2.2.1 z hz).1
    have h2 := (hX.2.2.1 z' hz').1
    rw [h] at h1
    rw [h'] at h2
    simp only [insert_subset_iff, singleton_subset_iff] at h1 h2
    intro i
    fin_cases i
    exacts [h1.1, h2.1, h1.2.1, h1.2.2]
  refine FurtherTheory.chords_cross (k := fun i => kleinPoint (![p, q, r, s] i))
    (a := 0) (a' := 1) (b := 2) (c := 3) (fun i => FurtherTheory.sum_sq_kleinPoint _)
    (FurtherTheory.kleinPoint_injective.comp hinj) (fun hind => ?_) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ?_
  · refine FurtherTheory.affineSpan_ne_top hX (top_unique ?_)
    rw [← hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)]
    refine affineSpan_mono ℝ ?_
    rintro _ ⟨i, rfl⟩
    exact mem_image_of_mem _ (hF i)
  · have e0 : (fun i => kleinPoint (![p, q, r, s] i)) '' {i | i ≠ 0} = kleinPoint '' {q, r, s} := by
      rw [show {i : Fin 4 | i ≠ 0} = {1, 2, 3} by ext i; fin_cases i <;> simp]
      simp [image_insert_eq]
    have e1 : (fun i => kleinPoint (![p, q, r, s] i)) '' {i | i ≠ 1} = kleinPoint '' {p, r, s} := by
      rw [show {i : Fin 4 | i ≠ 1} = {0, 2, 3} by ext i; fin_cases i <;> simp]
      simp [image_insert_eq]
    rw [e0, e1, inter_comm, ← h, ← h']
    refine (hX.2.2.2.2 z hz z' hz').trans ?_
    rw [h, h']
    show _ ⊆ segment ℝ (kleinPoint r) (kleinPoint s)
    rw [← convexHull_chord]
    refine convexHull_mono (image_mono ?_)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rintro x ⟨rfl | rfl | rfl, hx⟩
    · simp [hnd.1] at hx
    · exact .inl rfl
    · exact .inr rfl

/-- No third triangle of a triangulated polygon has the common edge of two of them. -/
theorem notMem_of_ne (hX : IsPolygonTriangulation v F X) {s₁ s₂ z : T.Lift S × Fin 4} (h₁ : s₁ ∈ X)
    (h₂ : s₂ ∈ X) (hz : z ∈ X) (hnd : [p, q, r, s].Nodup) (e₁ : sideVertices v s₁ = {p, r, s})
    (e₂ : sideVertices v s₂ = {q, r, s}) (hz₁ : z ≠ s₁) (hz₂ : z ≠ s₂) :
    ¬(r ∈ sideVertices v z ∧ s ∈ sideVertices v z) := by
  rintro ⟨hr, hs⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hpq, hpr, hps⟩, ⟨hqr, hqs⟩, hrs, -⟩ := hnd
  obtain ⟨c, hc, hcr, hcs⟩ : ∃ c, sideVertices v z = {c, r, s} ∧ c ≠ r ∧ c ≠ s := by
    obtain ⟨a, b, d, hab, had, hbd, e⟩ := ncard_eq_three.1 (hX.2.2.1 z hz).2
    rw [e] at hr hs ⊢
    rcases hr with rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl
    exacts [absurd rfl hrs, ⟨d, by grind, had.symm, hbd.symm⟩, ⟨b, by grind, hab.symm, hbd⟩,
      ⟨d, by grind, hbd.symm, had.symm⟩, absurd rfl hrs, ⟨a, by grind, hab, had⟩,
      ⟨b, by grind, hbd, hab.symm⟩, ⟨a, by grind, had, hab⟩, absurd rfl hrs]
  have hcp : c ≠ p := fun e => hz₁ (hX.2.1 hz h₁ (by rw [hc, e₁, e]))
  have hcq : c ≠ q := fun e => hz₂ (hX.2.1 hz h₂ (by rw [hc, e₂, e]))
  obtain ⟨f, hf, hfr, hfs⟩ := exists_coord hcr.symm hcs.symm
  have neg : ∀ {z' : T.Lift S × Fin 4} {d : OnePoint ℂ}, z' ∈ X → c ≠ d → d ≠ r → d ≠ s →
      sideVertices v z' = {d, r, s} → f (kleinPoint d) < 0 := by
    intro z' d hz' hcd hdr hds e
    refine coord_neg hf hfr hfs (by simp [hdr, hds]) ?_
    rw [inter_comm]
    exact chords_cross hX hz hz' (by simp [hcd, hcr, hcs, hdr, hds, hrs]) hc e
  have hp := neg h₁ hcp hpr hps e₁
  have hq := neg h₂ hcq hqr hqs e₂
  obtain ⟨x, ⟨a, b, -, -, hab, rfl⟩, a', b', ha', hb', hab', e⟩ :=
    chords_cross hX h₁ h₂ (by simp [hpq, hpr, hps, hqr, hqs, hrs]) e₁ e₂
  have e' := congrArg f e
  rw [Convex.combo_affine_apply hab, Convex.combo_affine_apply hab', hfr, hfs] at e'
  simp only [smul_eq_mul, mul_zero, add_zero] at e'
  rcases ha'.eq_or_lt with rfl | ha'
  · obtain rfl : b' = 1 := by linarith
    linarith
  · nlinarith

/-- **A diagonal flip of a triangulated polygon is a triangulated polygon:** the triangles on the
common edge `r s` are exchanged for those on the chord `p q`. -/
theorem isPolygonTriangulation_flip (hX : IsPolygonTriangulation v F X)
    {s₁ s₂ t₁ t₂ : T.Lift S × Fin 4} (h₁ : s₁ ∈ X) (h₂ : s₂ ∈ X) (hnd : [p, q, r, s].Nodup)
    (e₁ : sideVertices v s₁ = {p, r, s}) (e₂ : sideVertices v s₂ = {q, r, s})
    (f₁ : sideVertices v t₁ = {p, q, r}) (f₂ : sideVertices v t₂ = {p, q, s}) :
    IsPolygonTriangulation v F ((X \ {s₁, s₂}) ∪ {t₁, t₂}) := by
  obtain ⟨h3, hinj, hcard, hcover, hmeet⟩ := id hX
  -- the triangles that stay meet a new triangle in a face, and differ from it
  have key : ∀ {r s : OnePoint ℂ}, [p, q, r, s].Nodup → sideVertices v s₁ = {p, r, s} →
      sideVertices v s₂ = {q, r, s} → ∀ z ∈ X, z ≠ s₁ → z ≠ s₂ →
        convexHull ℝ (kleinPoint '' sideVertices v z) ∩ convexHull ℝ (kleinPoint '' {p, q, r}) ⊆
          convexHull ℝ (kleinPoint '' (sideVertices v z ∩ {p, q, r})) ∧
        sideVertices v z ≠ {p, q, r} := by
    intro r s hnd e₁ e₂ z hz hz₁ hz₂
    have hcross := chords_cross hX h₁ h₂ hnd e₁ e₂
    refine ⟨convexHull_inter_subset_flip hnd hcross (e₁ ▸ hmeet z hz s₁ h₁)
      (e₂ ▸ hmeet z hz s₂ h₂) (notMem_of_ne hX h₁ h₂ hz hnd e₁ e₂ hz₁ hz₂), fun e => ?_⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    obtain ⟨x, hx, hx'⟩ := hcross
    rw [← convexHull_chord] at hx hx'
    have h1 := hmeet z hz s₁ h₁ ⟨convexHull_mono (image_mono (by rw [e]; grind)) hx',
      convexHull_mono (image_mono (by rw [e₁]; grind)) hx⟩
    rw [e, e₁] at h1
    have h2 := convexHull_kleinPoint_inter_subset (C := {p, r, s}) (toFinite _)
      (e₁ ▸ (hcard s₁ h₁).2.le)
      (A := {p, q, r} ∩ {p, r, s}) (B := {r, s}) inter_subset_right (by grind) ⟨h1, hx⟩
    have h3 : x ∈ convexHull ℝ (kleinPoint '' {r}) := by
      refine convexHull_mono (image_mono ?_) h2
      rintro y ⟨⟨hy, -⟩, rfl | rfl⟩
      · rfl
      · simp [Ne.symm hnd.1.2.2, Ne.symm hnd.2.1.2, Ne.symm hnd.2.2.1] at hy
    rw [image_singleton, convexHull_singleton, mem_singleton_iff] at h3
    exact notMem_convexHull (A := {p, q}) (by simp [Ne.symm hnd.1.2.1, Ne.symm hnd.2.1.1])
      (h3 ▸ hx')
  have hswap : ∀ x : OnePoint ℂ, ({x, s, r} : Set (OnePoint ℂ)) = {x, r, s} := fun x => by
    rw [pair_comm]
  have hnd' : [p, q, s, r].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd ⊢
    tauto
  have key₁ := key hnd e₁ e₂
  have key₂ := key hnd' (e₁.trans (hswap p).symm) (e₂.trans (hswap q).symm)
  rw [← f₁] at key₁
  rw [← f₂] at key₂
  have hcross := chords_cross hX h₁ h₂ hnd e₁ e₂
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd
  obtain ⟨⟨hpq, hpr, hps⟩, ⟨hqr, hqs⟩, hrs⟩ := hnd
  have hF₁ := (hcard s₁ h₁).1
  have hF₂ := (hcard s₂ h₂).1
  rw [e₁, insert_subset_iff, insert_subset_iff, singleton_subset_iff] at hF₁
  rw [e₂, insert_subset_iff, insert_subset_iff, singleton_subset_iff] at hF₂
  have hnew : ∀ t ∈ ({t₁, t₂} : Set (T.Lift S × Fin 4)),
      sideVertices v t ⊆ F ∧ (sideVertices v t).ncard = 3 := by
    rintro t (rfl | rfl)
    · rw [f₁]
      exact ⟨by simp [insert_subset_iff, hF₁, hF₂], ncard_eq_three.2 ⟨_, _, _, hpq, hpr, hqr, rfl⟩⟩
    · rw [f₂]
      exact ⟨by simp [insert_subset_iff, hF₁, hF₂], ncard_eq_three.2 ⟨_, _, _, hpq, hps, hqs, rfl⟩⟩
  have hmeet' : ∀ z ∈ X \ {s₁, s₂}, ∀ t ∈ ({t₁, t₂} : Set (T.Lift S × Fin 4)),
      convexHull ℝ (kleinPoint '' sideVertices v z) ∩
          convexHull ℝ (kleinPoint '' sideVertices v t) ⊆
          convexHull ℝ (kleinPoint '' (sideVertices v z ∩ sideVertices v t)) ∧
        sideVertices v z ≠ sideVertices v t := by
    rintro z ⟨hz, hz'⟩ t (rfl | rfl)
    exacts [key₁ z hz (fun e => hz' (.inl e)) fun e => hz' (.inr e),
      key₂ z hz (fun e => hz' (.inl e)) fun e => hz' (.inr e)]
  have hne : sideVertices v t₁ ≠ sideVertices v t₂ := fun e => by
    have : r ∈ sideVertices v t₂ := e ▸ f₁ ▸ by simp
    simp [f₂, Ne.symm hpr, Ne.symm hqr, hrs] at this
  have hmid : convexHull ℝ (kleinPoint '' sideVertices v t₁) ∩
      convexHull ℝ (kleinPoint '' sideVertices v t₂) ⊆
        convexHull ℝ (kleinPoint '' (sideVertices v t₁ ∩ sideVertices v t₂)) := by
    rw [f₁, f₂]
    refine (convexHull_inter_subset_chord hpr hqr (by simp [Ne.symm hps, Ne.symm hqs]) hcross).trans
      (convexHull_mono (image_mono ?_))
    rintro y (rfl | rfl) <;> simp
  refine ⟨h3, ?_, ?_, ?_, ?_⟩
  · rintro z (hz | hz) t (ht | ht) e
    · exact hinj hz.1 ht.1 e
    · exact absurd e (hmeet' z hz t ht).2
    · exact absurd e.symm (hmeet' t ht z hz).2
    · rcases hz with rfl | rfl <;> rcases ht with rfl | rfl
      exacts [rfl, absurd e hne, absurd e.symm hne, rfl]
  · rintro z (hz | hz)
    exacts [hcard z hz.1, hnew z hz]
  · refine subset_antisymm (iUnion₂_subset ?_) fun u hu => ?_
    · rintro z (hz | hz)
      exacts [convexHull_mono (image_mono (hcard z hz.1).1),
        convexHull_mono (image_mono (hnew z hz).1)]
    · rw [← hcover] at hu
      obtain ⟨z, hz, hu⟩ := mem_iUnion₂.1 hu
      obtain ⟨x, hx, hx'⟩ := hcross
      have hto : u ∈ convexHull ℝ (kleinPoint '' {p, q, r}) ∪
          convexHull ℝ (kleinPoint '' {p, q, s}) →
          u ∈ ⋃ z ∈ X \ {s₁, s₂} ∪ {t₁, t₂}, convexHull ℝ (kleinPoint '' sideVertices v z) := by
        rw [← f₁, ← f₂]
        rintro (h | h)
        exacts [mem_biUnion (.inr (.inl rfl)) h, mem_biUnion (.inr (.inr rfl)) h]
      by_cases hz₁ : z = s₁
      · exact hto (convexHull_subset_union hx hx' (e₁ ▸ hz₁ ▸ hu))
      by_cases hz₂ : z = s₂
      · have := convexHull_subset_union (p := q) (q := p) hx (segment_symm ℝ (kleinPoint q) _ ▸ hx')
          (e₂ ▸ hz₂ ▸ hu)
        rw [insert_comm q p {r}, insert_comm q p {s}] at this
        exact hto this
      · exact mem_biUnion (.inl ⟨hz, by simp [hz₁, hz₂]⟩) hu
  · rintro z (hz | hz) t (ht | ht)
    · exact hmeet z hz.1 t ht.1
    · exact (hmeet' z hz t ht).1
    · rw [inter_comm, inter_comm (sideVertices v z)]
      exact (hmeet' t ht z hz).1
    · rcases hz with rfl | rfl <;> rcases ht with rfl | rfl
      · simp
      · exact hmid
      · rw [inter_comm, inter_comm (sideVertices v z)]
        exact hmid
      · simp

end Published2.Links.LayeredPillow

end
