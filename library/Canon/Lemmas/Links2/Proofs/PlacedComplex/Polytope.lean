/-
Faces of polytopes in a normed space.
-/
import Canon.Lemmas.Analysis.Convex.PolytopeFace
import Canon.Lemmas.NewtonPolygon.ExposedFace
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Faces of polytopes

A face of a convex set is the set of its points at which a continuous linear form is greatest.  The
lemmas of this file are about the faces of a convex hull of finitely many points in a normed space
of any dimension.

## Main results

* `Published2.Links.PolytopeFace.exists_isExposed`: the points of a convex set that are not inner
  points lie in proper faces.
* `Published2.Links.PolytopeFace.isExposed_trans`: a face of a face is a face.
* `Published2.Links.PolytopeFace.exists_two_faces`: a face that is smaller than a facet is the
  intersection of two larger faces.
-/

open Module Set

namespace Published2.Links.PolytopeFace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C D F G : Set E}

/-- The non-empty faces of a set, by a linear form and its greatest value. -/
theorem isExposed_iff (hF : F.Nonempty) : IsExposed ℝ C F ↔
    ∃ (l : StrongDual ℝ E) (a : ℝ), (∀ x ∈ C, l x ≤ a) ∧ F = {x ∈ C | l x = a} := by
  constructor
  · intro h
    obtain ⟨l, rfl⟩ := h hF
    obtain ⟨p, hp, hmax⟩ := hF
    exact ⟨l, l p, hmax, Set.ext fun x => and_congr_right fun hx =>
      ⟨fun h => le_antisymm (hmax x hx) (h p hp), fun h y hy => (hmax y hy).trans_eq h.symm⟩⟩
  · rintro ⟨l, a, hle, rfl⟩ -
    obtain ⟨p, hp, rfl⟩ := hF
    exact ⟨l, Set.ext fun x => and_congr_right fun hx =>
      ⟨fun h y hy => (hle y hy).trans_eq h.symm, fun h => le_antisymm (hle x hx) (h p hp)⟩⟩

/-- The non-empty faces of a set, by an affine function that is zero on the face and negative
elsewhere. -/
theorem isExposed_iff_affine (hF : F.Nonempty) (hFC : F ⊆ C) : IsExposed ℝ C F ↔
    ∃ f : E →ᴬ[ℝ] ℝ, (∀ x ∈ C, f x ≤ 0) ∧ ∀ x ∈ C, f x = 0 ↔ x ∈ F := by
  rw [isExposed_iff hF]
  constructor
  · rintro ⟨l, a, hl, rfl⟩
    exact ⟨l.toContinuousAffineMap - ContinuousAffineMap.const ℝ E a, fun x hx => by
      simpa using hl x hx, fun x hx => by simp [hx, sub_eq_zero]⟩
  · rintro ⟨f, hf, hf0⟩
    have hlin : ∀ y, f y = f.contLinear y + f 0 := fun y => by simpa using f.map_vadd 0 y
    refine ⟨f.contLinear, -f 0, fun y hy => by linarith [hf y hy, hlin y],
      Set.ext fun y => ⟨fun hy => ⟨hFC hy, ?_⟩, fun hy => (hf0 y hy.1).1 ?_⟩⟩
    · linarith [(hf0 y (hFC hy)).2 hy, hlin y]
    · rw [hlin, hy.2, neg_add_cancel]

/-- A linear form that is greatest on `D` at an inner point of `D` is constant on `D`. -/
theorem eq_of_mem_intrinsicInterior {l : StrongDual ℝ E} {a : ℝ} (hle : ∀ x ∈ D, l x ≤ a) {x y : E}
    (hx : x ∈ intrinsicInterior ℝ D) (hxa : l x = a) (hy : y ∈ D) : l y = a := by
  refine le_antisymm (hle y hy) ?_
  obtain ⟨z, hz, rfl⟩ := mem_intrinsicInterior.1 hx
  have hy' := subset_affineSpan ℝ D hy
  let γ : ℝ → affineSpan ℝ D := fun t => ⟨AffineMap.lineMap y z t,
    AffineMap.lineMap_mem t hy' z.2⟩
  have hγ : Continuous γ := AffineMap.lineMap_continuous.subtype_mk _
  have h1 : γ 1 = z := Subtype.ext (by simp [γ])
  have hnear : ∀ᶠ t in nhds (1 : ℝ), (γ t : E) ∈ D :=
    (hγ.continuousAt.eventually (h1 ▸ isOpen_interior.mem_nhds hz)).mono
      fun t ht => interior_subset (s := ((↑) ⁻¹' D : Set (affineSpan ℝ D))) ht
  obtain ⟨t, ht, ht1⟩ := ((hnear.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (1 : ℝ)) (s := Ioi 1))).exists
  have h2 := hle _ ht
  simp only [γ, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub,
    smul_eq_mul, hxa] at h2
  have ht2 : 1 < t := ht1
  nlinarith

/-- A face that meets the inner points of a part of a set contains the part. -/
theorem subset_of_inter_nonempty (hF : IsExposed ℝ C F) (hD : D ⊆ C)
    (h : (intrinsicInterior ℝ D ∩ F).Nonempty) : D ⊆ F := by
  obtain ⟨x, hx, hxF⟩ := h
  obtain ⟨l, a, hle, rfl⟩ := (isExposed_iff ⟨x, hxF⟩).1 hF
  exact fun y hy => ⟨hD hy,
    eq_of_mem_intrinsicInterior (fun z hz => hle z (hD hz)) hx hxF.2 hy⟩

/-- A point of a convex set that is not an inner point lies in a proper face. -/
theorem exists_isExposed (hC : Convex ℝ C) [FiniteDimensional ℝ (vectorSpan ℝ C)] {x : E}
    (hx : x ∈ C) (hx' : x ∉ intrinsicInterior ℝ C) : ∃ F, IsExposed ℝ C F ∧ x ∈ F ∧ F ≠ C := by
  set V := vectorSpan ℝ C
  let A : Set V := {v | x + v ∈ C}
  have hA : Convex ℝ A := by
    intro v hv w hw a b ha hb hab
    have := hC hv hw ha hb hab
    show x + ((a • v + b • w : V) : E) ∈ C
    convert this using 1
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    rfl
  have hmem : ∀ {y}, y ∈ C → y - x ∈ V := fun hy => vsub_mem_vectorSpan ℝ hy hx
  have h0 : (0 : V) ∈ A := by simpa [A] using hx
  have hspan : affineSpan ℝ A = ⊤ := by
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ V V ⟨0, h0⟩,
      eq_top_iff]
    rintro ⟨v, hv⟩ -
    have hle : V ≤ (vectorSpan ℝ A).map V.subtype := by
      show vectorSpan ℝ C ≤ _
      rw [vectorSpan_eq_span_vsub_set_right ℝ hx, Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨⟨y - x, hmem hy⟩, ?_, rfl⟩
      have : (⟨y - x, hmem hy⟩ : V) ∈ A := by simpa [A] using hy
      simpa using vsub_mem_vectorSpan ℝ this h0
    obtain ⟨w, hw, hwv⟩ := hle hv
    rwa [← show w = ⟨v, hv⟩ from Subtype.ext hwv]
  have hint := hA.interior_nonempty_iff_affineSpan_eq_top.2 hspan
  have h0' : (0 : V) ∉ interior A := by
    intro h
    refine hx' (mem_intrinsicInterior.2 ⟨⟨x, subset_affineSpan ℝ C hx⟩, ?_, rfl⟩)
    let ψ : affineSpan ℝ C → V := fun q => ⟨q - x, by
      have := AffineSubspace.vsub_mem_direction q.2 (subset_affineSpan ℝ C hx)
      rwa [direction_affineSpan] at this⟩
    have hψ : Continuous ψ := by
      refine Continuous.subtype_mk ?_ _
      fun_prop
    have hpre : ψ ⁻¹' A = ((↑) ⁻¹' C : Set (affineSpan ℝ C)) := by
      ext q
      simp [ψ, A]
    rw [← hpre]
    refine preimage_interior_subset_interior_preimage hψ ?_
    have : ψ ⟨x, subset_affineSpan ℝ C hx⟩ = 0 := Subtype.ext (by simp [ψ])
    rwa [mem_preimage, this]
  obtain ⟨f, hf, hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point hA h0' hint
  obtain ⟨l, hl, -⟩ := exists_extension_norm_eq V f
  have hly : ∀ y (hy : y ∈ C), l y = l x + f ⟨y - x, hmem hy⟩ := fun y hy => by
    rw [← hl, map_sub, add_sub_cancel]
  have hle : ∀ y ∈ C, l y ≤ l x := fun y hy => by
    have := hmax ⟨y - x, hmem hy⟩ (by simpa [A] using hy)
    rw [map_zero] at this
    linarith [hly y hy]
  have hne : {y ∈ C | l y = l x}.Nonempty := ⟨x, hx, rfl⟩
  refine ⟨_, (isExposed_iff hne).2 ⟨l, l x, hle, rfl⟩, ⟨hx, rfl⟩, fun he => hf ?_⟩
  have hzero : ∀ v ∈ A, f v = 0 := fun v hv => by
    have h2 := (he.ge hv).2
    rw [map_add, hl] at h2
    linarith
  ext v
  have hker : vectorSpan ℝ A ≤ LinearMap.ker (f : V →ₗ[ℝ] ℝ) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ h0, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    simpa using hzero w hw
  have htop := (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ V V
    ⟨0, h0⟩).1 hspan
  exact hker (htop ▸ Submodule.mem_top)

/-- The directions of a convex hull. -/
theorem vectorSpan_convexHull (S : Set E) : vectorSpan ℝ (convexHull ℝ S) = vectorSpan ℝ S := by
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]

/-- A proper face has smaller dimension. -/
theorem finrank_lt [FiniteDimensional ℝ (vectorSpan ℝ C)] (hF : IsExposed ℝ C F)
    (hne : F.Nonempty) (hFC : F ≠ C) :
    finrank ℝ (vectorSpan ℝ F) < finrank ℝ (vectorSpan ℝ C) := by
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (vectorSpan_mono ℝ hF.subset) ?_)
  intro he
  obtain ⟨l, a, -, rfl⟩ := (isExposed_iff hne).1 hF
  obtain ⟨p, hp⟩ := hne
  have hpa := hp.2
  have hker : vectorSpan ℝ {x ∈ C | l x = a} ≤ LinearMap.ker (l : E →ₗ[ℝ] ℝ) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hp, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    simp [hy.2, hpa]
  refine hFC (Subset.antisymm (sep_subset _ _) fun y hy => ⟨hy, ?_⟩)
  have h := vsub_mem_vectorSpan ℝ hy hp.1
  rw [← he] at h
  simpa [hpa, sub_eq_zero] using hker h

section finite

variable {S : Set E} (hS : S.Finite)
include hS

/-- A polytope spans a space of finite dimension. -/
theorem finiteDimensional : FiniteDimensional ℝ (vectorSpan ℝ (convexHull ℝ S)) := by
  rw [vectorSpan_convexHull]
  exact finiteDimensional_vectorSpan_of_finite ℝ hS

/-- A polytope has inner points. -/
theorem intrinsicInterior_nonempty (hne : S.Nonempty) :
    (intrinsicInterior ℝ (convexHull ℝ S)).Nonempty := by
  have := finiteDimensional hS
  obtain ⟨T, rfl⟩ := hS.exists_finset_coe
  have hT : T.Nonempty := hne
  refine ⟨T.centerMass (fun _ => (1 : ℝ)) id, ?_⟩
  have hx : T.centerMass (fun _ => (1 : ℝ)) id ∈ convexHull ℝ (T : Set E) :=
    T.centerMass_id_mem_convexHull (fun _ _ => zero_le_one) (by simpa using hT)
  by_contra hx'
  obtain ⟨F, hF, hxF, hFC⟩ := exists_isExposed (convex_convexHull ℝ _) hx hx'
  obtain ⟨l, a, hle, rfl⟩ := (isExposed_iff ⟨_, hxF⟩).1 hF
  refine hFC (Subset.antisymm (sep_subset _ _)
    (convexHull_min (fun s hs => ?_) (hF.convex (convex_convexHull ℝ _))))
  have hsum : ∑ t ∈ T, (a - l t) = 0 := by
    have h1 := hxF.2
    rw [Finset.centerMass, map_smul, map_sum, smul_eq_mul] at h1
    have h2 : (T.card : ℝ) ≠ 0 := by simpa using hT.ne_empty
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, one_smul, id] at h1
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← h1]
    field_simp
    ring
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun t ht =>
    sub_nonneg.2 (hle t (subset_convexHull ℝ _ ht))).1 hsum s hs
  exact ⟨subset_convexHull ℝ _ hs, (sub_eq_zero.1 h3).symm⟩

omit hS in
/-- A non-empty face of a polytope is a polytope. -/
theorem exists_eq_convexHull (hF : IsExposed ℝ (convexHull ℝ S) F) (hne : F.Nonempty) :
    ∃ T ⊆ S, T.Nonempty ∧ F = convexHull ℝ T := by
  obtain ⟨l, a, hle, rfl⟩ := (isExposed_iff hne).1 hF
  have heq : {x ∈ convexHull ℝ S | l x = a} = convexHull ℝ {s ∈ S | (l : E →ₗ[ℝ] ℝ) s = a} :=
    Subset.antisymm
      (fun x hx => PlaneConvex.mem_convexHull_maximizers _
        (fun s hs => hle s (subset_convexHull ℝ _ hs)) hx.1 hx.2)
      (convexHull_min (fun s hs => ⟨subset_convexHull ℝ _ hs.1, hs.2⟩)
        (hF.convex (convex_convexHull ℝ _)))
  rw [heq] at hne ⊢
  exact ⟨_, sep_subset _ _, convexHull_nonempty_iff.1 hne, rfl⟩

/-- A face of a face of a polytope is a face of the polytope. -/
theorem isExposed_trans (hF : IsExposed ℝ (convexHull ℝ S) F) (hG : IsExposed ℝ F G) :
    IsExposed ℝ (convexHull ℝ S) G := by
  rcases G.eq_empty_or_nonempty with rfl | hne
  · exact isExposed_empty
  obtain ⟨l, a, hl, rfl⟩ := (isExposed_iff (hne.mono hG.subset)).1 hF
  obtain ⟨m, b, hm, rfl⟩ := (isExposed_iff hne).1 hG
  have hS' : ∀ s ∈ S, s ∈ convexHull ℝ S := fun s hs => subset_convexHull ℝ _ hs
  -- the form `M l + m` for a large number `M`
  have hev : ∀ᶠ M : ℝ in Filter.atTop, ∀ s ∈ S,
      (l s = a ∧ m s = b) ∨ M * l s + m s < M * a + b := by
    rw [Filter.eventually_all_finite hS]
    intro s hs
    rcases (hl s (hS' s hs)).eq_or_lt with h | h
    · rcases (hm s ⟨hS' s hs, h⟩).eq_or_lt with h' | h'
      · exact .of_forall fun M => .inl ⟨h, h'⟩
      · exact .of_forall fun M => .inr (by rw [h]; linarith)
    · filter_upwards [Filter.eventually_gt_atTop ((m s - b) / (a - l s))] with M hM
      rw [div_lt_iff₀ (sub_pos.2 h)] at hM
      exact .inr (by linarith)
  obtain ⟨M, hM⟩ := hev.exists
  have hle : ∀ s ∈ S, (M • l + m) s ≤ M * a + b := fun s hs => by
    rcases hM s hs with ⟨h1, h2⟩ | h
    · simp [h1, h2]
    · simpa using h.le
  refine (isExposed_iff hne).2 ⟨M • l + m, M * a + b, fun x hx =>
    PlaneConvex.le_of_mem_convexHull ((M • l + m : StrongDual ℝ E) : E →ₗ[ℝ] ℝ) hle hx,
    Subset.antisymm ?_ ?_⟩
  · rintro x ⟨⟨hx, h1⟩, h2⟩
    exact ⟨hx, by simp [h1, h2]⟩
  · rintro x ⟨hx, h⟩
    have h1 := PlaneConvex.mem_convexHull_maximizers
      ((M • l + m : StrongDual ℝ E) : E →ₗ[ℝ] ℝ) hle hx h
    refine convexHull_min ?_ (hG.convex (hF.convex (convex_convexHull ℝ _))) h1
    rintro s ⟨hs, hsM⟩
    rcases hM s hs with ⟨h2, h3⟩ | h2
    · exact ⟨⟨hS' s hs, h2⟩, h3⟩
    · exact absurd hsM (by simpa using h2.ne)

omit hS in
/-- A linear form that vanishes on a subspace and not at a given vector. -/
theorem exists_dual_of_notMem {W : Submodule ℝ E} [FiniteDimensional ℝ W] {v : E} (hv : v ∉ W) :
    ∃ m : StrongDual ℝ E, (∀ w ∈ W, m w = 0) ∧ m v ≠ 0 := by
  obtain ⟨m, u, hu, hv⟩ := geometric_hahn_banach_closed_point W.convex
    W.closed_of_finiteDimensional hv
  have h0 := hu 0 W.zero_mem
  rw [map_zero] at h0
  refine ⟨m, fun w hw => by_contra fun h => ?_, (h0.trans hv).ne'⟩
  have := hu ((u / m w) • w) (W.smul_mem _ hw)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h] at this
  exact lt_irrefl _ this

omit [NormedAddCommGroup E] [NormedSpace ℝ E] hS in
/-- A hyperplane through a face is turned about the face until it meets the polytope again. -/
private theorem exists_slope {T : Set E} (hT : T.Finite) (hne : T.Nonempty) {l m : E → ℝ} {a b : ℝ}
    (hl : ∀ s ∈ T, l s < a) :
    ∃ r : ℝ, (∃ s ∈ T, m s - b = r * (a - l s)) ∧ ∀ s ∈ T, m s - b ≤ r * (a - l s) := by
  obtain ⟨s, hs, hmax⟩ := Set.exists_max_image T (fun s => (m s - b) / (a - l s)) hT hne
  refine ⟨(m s - b) / (a - l s), ⟨s, hs, (div_mul_cancel₀ _ (sub_pos.2 (hl s hs)).ne').symm⟩,
    fun t ht => ?_⟩
  exact (div_le_iff₀ (sub_pos.2 (hl t ht))).1 (hmax t ht)

/-- A face whose dimension is at least two less than that of the polytope is the intersection of two
larger faces. -/
theorem exists_two_faces (hF : IsExposed ℝ (convexHull ℝ S) F) (hne : F.Nonempty)
    (hdim : finrank ℝ (vectorSpan ℝ F) + 1 < finrank ℝ (vectorSpan ℝ (convexHull ℝ S))) :
    ∃ F₁ F₂, IsExposed ℝ (convexHull ℝ S) F₁ ∧ IsExposed ℝ (convexHull ℝ S) F₂ ∧
      F₁ ∩ F₂ = F ∧ F₁ ≠ F ∧ F₂ ≠ F := by
  have := finiteDimensional hS
  obtain ⟨T, hTS, ⟨p, hpT⟩, hFT⟩ := exists_eq_convexHull hF hne
  have hpS := hTS hpT
  have hpF : p ∈ F := hFT ▸ subset_convexHull ℝ _ hpT
  obtain ⟨l, a, hl, rfl⟩ := (isExposed_iff hne).1 hF
  set C := convexHull ℝ S
  set F := {x ∈ C | l x = a}
  have hSC : ∀ s ∈ S, s ∈ C := fun s hs => subset_convexHull ℝ _ hs
  have hVF : FiniteDimensional ℝ (vectorSpan ℝ F) :=
    Submodule.finiteDimensional_of_le (vectorSpan_mono ℝ hF.subset)
  -- a point of the polytope that is not in the face
  obtain ⟨s₀, hs₀, hs₀a⟩ : ∃ s ∈ S, l s ≠ a := by
    by_contra! h
    have : C = F := Subset.antisymm (convexHull_min (fun s hs => ⟨hSC s hs, h s hs⟩)
      (hF.convex (convex_convexHull ℝ _))) hF.subset
    rw [← this] at hdim
    omega
  -- a further point that the face and the first point do not span
  set W := vectorSpan ℝ F ⊔ Submodule.span ℝ {s₀ - p}
  obtain ⟨s₁, hs₁, hs₁W⟩ : ∃ s ∈ S, s - p ∉ W := by
    by_contra! h
    have h1 : vectorSpan ℝ C ≤ W := by
      rw [vectorSpan_convexHull, vectorSpan_eq_span_vsub_set_right ℝ hpS, Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      exact h s hs
    have h2 := Submodule.finrank_mono h1
    have h3 : finrank ℝ W ≤ _ := Submodule.finrank_add_le_finrank_add_finrank (vectorSpan ℝ F)
      (Submodule.span ℝ {s₀ - p})
    have h4 : finrank ℝ (Submodule.span ℝ {s₀ - p}) ≤ 1 := by
      simpa using finrank_span_le_card (R := ℝ) ({s₀ - p} : Set E)
    omega
  obtain ⟨m, hm, hm₁⟩ := exists_dual_of_notMem hs₁W
  have hmF : ∀ x ∈ F, m x = m p := fun x hx => by
    have := hm (x - p) (Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ hx hpF))
    rwa [map_sub, sub_eq_zero] at this
  have hm₀ : m s₀ = m p := by
    have := hm (s₀ - p) (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    rwa [map_sub, sub_eq_zero] at this
  have hm₁' : m s₁ ≠ m p := fun h => hm₁ (by rw [map_sub, h, sub_self])
  have hs₁a : l s₁ ≠ a := fun h => hm₁' (hmF s₁ ⟨hSC _ hs₁, h⟩)
  -- turn the hyperplane to both sides
  set T' := {s ∈ S | l s < a}
  have hlt : ∀ s ∈ S, l s ≠ a → s ∈ T' := fun s hs h => ⟨hs, (hl s (hSC s hs)).lt_of_ne h⟩
  have hne' : T'.Nonempty := ⟨s₀, hlt s₀ hs₀ hs₀a⟩
  obtain ⟨r₁, ⟨t₁, ht₁, he₁⟩, hr₁⟩ := exists_slope (hS.subset (sep_subset _ _)) hne' (l := l)
    (m := m) (a := a) (b := m p) fun s hs => hs.2
  obtain ⟨r₂, ⟨t₂, ht₂, he₂⟩, hr₂⟩ := exists_slope (hS.subset (sep_subset _ _)) hne' (l := l)
    (m := fun s => -m s) (a := a) (b := -m p) fun s hs => hs.2
  have key : ∀ (m' : StrongDual ℝ E) (r : ℝ), (∀ x ∈ F, m' x = m' p) →
      (∀ s ∈ T', m' s - m' p ≤ r * (a - l s)) →
      IsExposed ℝ C {x ∈ C | m' x + r * l x = m' p + r * a} := by
    intro m' r hF' hr
    have hne₁ : {x ∈ C | m' x + r * l x = m' p + r * a}.Nonempty :=
      ⟨p, hSC p hpS, by rw [hpF.2]⟩
    refine (isExposed_iff hne₁).2 ⟨m' + r • l, m' p + r * a, fun x hx => ?_, rfl⟩
    refine PlaneConvex.le_of_mem_convexHull ((m' + r • l : StrongDual ℝ E) : E →ₗ[ℝ] ℝ)
      (fun s hs => ?_) hx
    show m' s + r * l s ≤ _
    by_cases h : l s = a
    · rw [hF' s ⟨hSC s hs, h⟩, h]
    · linarith [hr s (hlt s hs h)]
  have hpos : r₁ + r₂ ≠ 0 := by
    intro h
    have h0 := hlt s₀ hs₀ hs₀a
    have h1 := hr₁ s₀ h0
    have h2 := hr₂ s₀ h0
    have h3 : 0 < a - l s₀ := sub_pos.2 h0.2
    rw [hm₀, sub_self] at h1 h2
    have h4 : 0 ≤ r₁ := nonneg_of_mul_nonneg_left h1 h3
    have h5 : 0 ≤ r₂ := nonneg_of_mul_nonneg_left h2 h3
    obtain rfl : r₁ = 0 := by linarith
    obtain rfl : r₂ = 0 := by linarith
    have h6 := hr₁ s₁ (hlt s₁ hs₁ hs₁a)
    have h7 := hr₂ s₁ (hlt s₁ hs₁ hs₁a)
    exact hm₁' (by linarith)
  refine ⟨_, _, key m r₁ hmF hr₁, key (-m) r₂ (fun x hx => by simp [hmF x hx]) hr₂, ?_, ?_, ?_⟩
  · refine Subset.antisymm ?_ fun x hx => ⟨⟨hx.1, by rw [hmF x hx, hx.2]⟩, hx.1, by
      rw [hx.2]; simp [hmF x hx]⟩
    rintro x ⟨⟨hx, h1⟩, -, h2⟩
    refine ⟨hx, ?_⟩
    simp only [neg_apply] at h2
    have h3 : (r₁ + r₂) * (l x - a) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hpos)
  · exact fun h => ht₁.2.ne (h.le ⟨hSC _ ht₁.1, by linarith⟩).2
  · exact fun h => ht₂.2.ne (h.le ⟨hSC _ ht₂.1, by
      simp only [neg_apply]; linarith⟩).2

end finite

end Published2.Links.PolytopeFace
