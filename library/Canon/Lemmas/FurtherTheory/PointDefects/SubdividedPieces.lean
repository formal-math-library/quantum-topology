import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Sites
import Canon.Lemmas.FurtherTheory.PointDefects.Decorated
import Canon.Lemmas.FurtherTheory.PointDefects.Subdivisions

/-!
# Pieces of a subdivided complex

A subdivision of a complex that is linear on simplices subdivides each subcomplex and each object
marked in the complex, and a subdivided bordism is a bordism.

* `FurtherTheory.exists_subdivided_subcomplex`: the part of the subdivision over a subcomplex.
* `FurtherTheory.exists_subdivided_object`: the part over a marked object.
* `FurtherTheory.exists_isSubdivision`: each linear subdivision of the complex of a bordism is that
  of a subdivided bordism.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex FurtherTheory.RTDefect
  FurtherTheory.PointDefects

noncomputable section

universe u

namespace FurtherTheory

section Pieces

variable {n c c' : ℕ} {L : Fin (n + 1) → Type u} {P A : StratifiedComplex L c}
  {R R' : StratifiedComplex L c'} {m : ℕ → ℕ} {g : ℕ → ℕ → ℝ} {C : A.Space ≃ₜ P.Space}

/-- The identity marks each point by itself. -/
theorem markPoint_id_point (x : P.Space) : markPoint id P.vertexFinset x.1 = x.1 :=
  (markPoint_id _ _).trans (funext fun v => ite_eq_left_iff.2 fun hv => (x.2.2.1 v hv).symm)

/-- The simplex of a marked point. -/
theorem support_of_marks (hm : Marks R P m) {x : R.Space} {y : P.Space}
    (hy : y.1 = markPoint m R.vertexFinset x.1) : P.support y.1 = (R.support x.1).image m := by
  ext v
  rw [← ne_zero_iff_mem_support, hy, mem_image]
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨u, hu, hu0⟩ := exists_ne_zero_of_sum_ne_zero h
    exact ⟨u, (ne_zero_iff_mem_support x u).1 hu0, (mem_filter.1 hu).2⟩
  · rintro ⟨u, hu, rfl⟩
    rw [markPoint_apply hm.injOn (mem_filter.1 hu).1]
    exact (ne_zero_iff_mem_support x u).2 hu

/-- The simplices of a subdivision that go into marked simplices subdivide the marked complex. -/
theorem exists_homeomorph_of_marks (hC : IsLinearChart A P g C) (hm : Marks R P m)
    (hR : ∀ s, s ∈ R'.faces ↔ s ∈ A.faces ∧ ∃ t ∈ R.faces, t.image m = imageSimplex P g s) :
    ∃ H : R'.Space ≃ₜ R.Space, ∀ (x : R'.Space) (y : A.Space), y.1 = x.1 →
      (C y).1 = markPoint m R.vertexFinset (H x).1 := by
  have hA : ∀ x : R'.Space, x.1 ∈ A.points := fun x => mem_points_of_mem_faces
    ((hR _).1 x.2.2.2.1).1 x.2.1 (fun _ hv => eq_zero_of_support_subset x subset_rfl hv)
    (sum_eq_one R' x (filter_subset _ _) subset_rfl)
  let p : R'.Space → A.Space := fun x => ⟨x.1, hA x⟩
  have hp : ∀ x, A.support (p x).1 = R'.support x.1 := fun x => by
    ext v
    rw [← ne_zero_iff_mem_support, ← ne_zero_iff_mem_support]
  have hex : ∀ x, ∃ y : R.Space, (C (p x)).1 = markPoint m R.vertexFinset y.1 := fun x => by
    obtain ⟨t, ht, hts⟩ := ((hR _).1 x.2.2.2.1).2
    have hs := hC.support_apply (p x)
    rw [hp, ← hts] at hs
    obtain ⟨hy, hsum⟩ := eq_markPoint_of_support (C (p x)) (hm.image_mem t ht) hs.le
      (hm.injOn.mono fun v hv => mem_vertices_of_mem ht hv)
    obtain ⟨y, -, hy'⟩ := exists_point_markPoint ht (fun v => (C (p x)).2.1 (m v)) hsum
    exact ⟨y, hy.trans (hy' m).symm⟩
  choose F hF using hex
  have hF' : ∀ x v, (F x).1 v = if v ∈ R.vertexFinset then (C (p x)).1 (m v) else 0 := fun x v => by
    split_ifs with hv
    · rw [hF, markPoint_apply hm.injOn hv]
    · exact (F x).2.2.1 v hv
  have hinj : Function.Injective F := fun x x' h => Subtype.ext (congrArg Subtype.val
    (C.injective (Subtype.ext ((hF x).trans ((congrArg _ (congrArg Subtype.val h)).trans
      (hF x').symm)))) :)
  have hsurj : Function.Surjective F := fun y => by
    obtain ⟨z, hz⟩ := hm.exists_point y
    obtain ⟨w, rfl⟩ := C.surjective z
    have hw : A.support w.1 ∈ R'.faces := (hR _).2 ⟨w.2.2.2.1, R.support y.1, y.2.2.2.1, by
      rw [← support_of_marks hm hz, hC.support_apply]⟩
    refine ⟨⟨w.1, mem_points_of_mem_faces hw w.2.1 (fun _ hv => eq_zero_of_support_subset w
      subset_rfl hv) (sum_eq_one A w (filter_subset _ _) subset_rfl)⟩, Subtype.ext (funext fun v =>
        ?_)⟩
    rw [hF']
    split_ifs with hv
    · exact (congrFun hz (m v)).trans (markPoint_apply hm.injOn hv _)
    · exact (y.2.2.1 v hv).symm
  have hcont : Continuous F := continuous_induced_rng.2 (continuous_pi fun v => by
    simp only [Function.comp_apply, hF']
    split_ifs
    · exact (continuous_apply (m v)).comp (continuous_subtype_val.comp (C.continuous.comp
        (continuous_subtype_val.subtype_mk hA)))
    · exact continuous_const)
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩) hcont,
    fun x y hy => (congrArg (fun z => (C z).1) (Subtype.ext hy : y = p x)).trans (hF x)⟩

end Pieces

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P A R : StratifiedComplex L c}

/-- The part of a linear subdivision over a subcomplex. -/
theorem exists_subdivided_subcomplex {C : Iso A P} {g : ℕ → ℕ → ℝ}
    (hC : IsLinearChart A P g C.toHomeomorph) (hR : Sub R P) :
    ∃ (R' : StratifiedComplex L c) (h : Sub R' A) (C' : Iso R' R),
      IsLinearChart R' R g C'.toHomeomorph ∧
      (∀ x, (C'.toHomeomorph x).1 = (C.toHomeomorph (h.point x)).1) ∧
      ∀ s, s ∈ R'.faces ↔ s ∈ A.faces ∧ imageSimplex P g s ∈ R.faces := by
  let R' := A.restrict (fun s => imageSimplex P g s ∈ R.faces) fun s t hs h hts ht =>
    R.isSome_of_subset h (biUnion_subset_biUnion_of_subset_left _ hts) (by
      obtain ⟨x, hx⟩ := exists_support_eq (A.isSome_of_subset hs hts ht)
      exact hx ▸ hC.support_apply x ▸ nonempty_of_mem_faces (C.toHomeomorph x).2.2.2.1)
  have h : Sub R' A := sub_restrict _ _ _
  have hmem : ∀ s, s ∈ R'.faces ↔ s ∈ A.faces ∧ imageSimplex P g s ∈ R.faces :=
    fun s => mem_faces_restrict
  obtain ⟨H, hH⟩ := exists_homeomorph_of_marks (R := R) (R' := R') (m := id) hC
    ⟨Set.injOn_id _, fun s hs => by rw [image_id]; exact hR.mem_faces hs⟩ fun s => by
      simp only [hmem, image_id, exists_eq_right]
  have hH' : ∀ x, (H x).1 = (C.toHomeomorph (h.point x)).1 := fun x =>
    ((hH x (h.point x) rfl).trans (markPoint_id_point _)).symm
  have hlin : IsLinearChart R' R g H := by
    refine ⟨fun x => ?_, fun x => ?_, fun s t k hs ht hsT htT hsupp hne => ?_⟩
    · rw [hH', hC.eval, evalAt_eq_sum A g (h.point x) (subset_vertexFinset
        (h.mem_faces x.2.2.2.1)) (h.support_point x).le,
        evalAt_eq_sum R' g x (filter_subset _ _) subset_rfl]
      rfl
    · rw [← hR.labelAt_point, ← h.labelAt_point, ← hC.labelAt_eq]
      exact congrArg P.labelAt (Subtype.ext (hH' x))
    · rw [← h.orient_eq s hsT, ← hR.orient_eq t htT]
      exact hC.orient_pos s t k hs ht (h.isTop hsT) (hR.isTop htT) hsupp hne
  obtain ⟨E, hE⟩ := exists_iso_of_isLinearChart hlin
  have hEH : E.toHomeomorph = H := Homeomorph.ext hE
  exact ⟨R', h, E, hEH ▸ hlin, fun x => hEH ▸ hH' x, hmem⟩

/-- Places of the vertices of a simplex in one of `R` orient it. -/
theorem exists_orient_of_places (R : StratifiedComplex L c) (g : ℕ → ℕ → ℝ) (s : Finset ℕ) :
    ∃ ε : ℤˣ, ∀ (t : Finset ℕ) (k : ℕ) (hs : s.card = k) (ht : t.card = k),
      (∀ j, ∀ l ∉ t, g (s.orderEmbOfFin hs j) l = 0) →
      frameDet t ht (fun j => g (s.orderEmbOfFin hs j)) ≠ 0 →
      0 < ((ε : ℤ) : ℝ) * ((R.orient t : ℤ) : ℝ) *
        frameDet t ht fun j => g (s.orderEmbOfFin hs j) := by
  by_cases h : ∃ (t : Finset ℕ) (ht : t.card = s.card),
    (∀ j, ∀ l ∉ t, g (s.orderEmbOfFin rfl j) l = 0) ∧
      frameDet t ht (fun j => g (s.orderEmbOfFin rfl j)) ≠ 0
  · obtain ⟨t, ht, h0, hne⟩ := h
    have key : ∀ (t' : Finset ℕ) (ht' : t'.card = s.card),
        frameDet t' ht' (fun j => g (s.orderEmbOfFin rfl j)) ≠ 0 → t' = t := fun t' ht' h' =>
      eq_of_subset_of_card_le (fun l hl => by_contra fun hl' => by
        obtain ⟨j, hj⟩ := exists_ne_zero_of_frameDet_ne_zero h' hl
        exact hj (h0 j l hl')) (by omega)
    have hd : ((R.orient t : ℤ) : ℝ) * frameDet t ht (fun j => g (s.orderEmbOfFin rfl j)) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) hne
    rcases hd.lt_or_gt with hd | hd
    · refine ⟨-1, fun t' k hs ht' _ h' => ?_⟩
      subst hs
      obtain rfl := key t' ht' h'
      simpa [mul_assoc] using hd
    · refine ⟨1, fun t' k hs ht' _ h' => ?_⟩
      subst hs
      obtain rfl := key t' ht' h'
      simpa [mul_assoc] using hd
  · refine ⟨1, fun t k hs ht h0 hne => ?_⟩
    subst hs
    exact absurd ⟨t, ht, h0, hne⟩ h

variable {D : DefectTQFT.DefectData.{u} n} {M N : DefectObj D}

/-- The part of a linear subdivision over an object marked in the complex. -/
theorem exists_subdivided_object {P A : StratifiedComplex D.Label c} {C : Iso A P}
    {g : ℕ → ℕ → ℝ} (hC : IsLinearChart A P g C.toHomeomorph) (M : DefectObj D) {m : ℕ → ℕ}
    (hm : Marks M.complex P m)
    (hlab : ∀ t ∈ M.complex.faces, P.label (t.image m) = M.complex.label t) :
    ∃ (M' : DefectObj D) (e : Iso M'.complex M.complex), IsAlong C id m e.toHomeomorph ∧
      (∀ s ∈ M'.complex.faces, A.label s = M'.complex.label s) ∧
      ∀ s, s ∈ M'.complex.faces ↔
        s ∈ A.faces ∧ ∃ t ∈ M.complex.faces, t.image m = imageSimplex P g s := by
  let B := A.restrict (fun s => ∃ t ∈ M.complex.faces, t.image m = imageSimplex P g s)
    fun s s' hs ⟨t, ht, hts⟩ hss hs' => by
      obtain ⟨x, hx⟩ := exists_support_eq (A.isSome_of_subset hs hss hs')
      have hne : (imageSimplex P g s').Nonempty :=
        hx ▸ hC.support_apply x ▸ nonempty_of_mem_faces (C.toHomeomorph x).2.2.2.1
      obtain ⟨t', ht', ht's⟩ := subset_image_iff.1
        (hts ▸ biUnion_subset_biUnion_of_subset_left _ hss : imageSimplex P g s' ⊆ t.image m)
      exact ⟨t', M.complex.isSome_of_subset ht ht' (image_nonempty.1 (ht's ▸ hne)), ht's⟩
  have hB : Sub B A := sub_restrict _ _ _
  have hmem : ∀ s, s ∈ B.faces ↔
      s ∈ A.faces ∧ ∃ t ∈ M.complex.faces, t.image m = imageSimplex P g s :=
    fun s => mem_faces_restrict
  let g' : ℕ → ℕ → ℝ := fun v u => if u ∈ M.complex.vertexFinset then g v (m u) else 0
  choose o ho using exists_orient_of_places M.complex g'
  let K : StratifiedComplex D.Label 1 :=
    { label := B.label
      label_empty := B.label_empty
      finite_faces := B.finite_faces
      isSome_of_subset := B.isSome_of_subset
      card_le := fun s x hx => by
        have hs : s ∈ B.faces := mem_faces.2 (by rw [hx]; rfl)
        obtain ⟨hsA, t, ht, hts⟩ := (hmem s).1 hs
        have h1 := hC.card_le_imageSimplex hsA
        rw [← hts] at h1
        refine (Nat.add_le_add_right (h1.trans card_image_le) 1).trans (M.complex.card_le ?_)
        rw [← hlab t ht, hts]
        exact hC.label_imageSimplex ((hB.label_eq s hs).trans hx)
      orient := topOrient B.label 1 o
      orient_eq_one := topOrient_eq_one _ _ _ }
  obtain ⟨H, hH⟩ := exists_homeomorph_of_marks (R' := K) hC hm hmem
  have hlin : IsLinearChart K M.complex g' H := by
    refine ⟨fun x => funext fun v => ?_, fun x => ?_, fun s t k hs ht hsT _ hsupp hne => ?_⟩
    · have hx := congrFun (hH x (hB.point x) rfl) (m v)
      rw [hC.eval, evalAt_eq_sum A g (hB.point x) (subset_vertexFinset
        (hB.mem_faces x.2.2.2.1)) (hB.support_point x).le, Finset.sum_apply] at hx
      rw [evalAt_eq_sum K g' x (filter_subset _ _) subset_rfl, Finset.sum_apply]
      by_cases hv : v ∈ M.complex.vertexFinset
      · rw [← markPoint_apply hm.injOn hv (H x).1, ← hx]
        exact sum_congr rfl fun u _ => by simp [g', hv, Sub.point]
      · simpa [g', hv] using (H x).2.2.1 v hv
    · rw [labelAt, ← hlab _ (H x).2.2.2.1, ← support_of_marks hm (hH x (hB.point x) rfl)]
      exact (hC.labelAt_eq _).trans (hB.labelAt_point x)
    · rw [show K.orient s = o s from if_pos hsT]
      exact ho s t k hs ht hsupp hne
  obtain ⟨e, he⟩ := exists_iso_of_isLinearChart hlin
  exact ⟨⟨K, isModelled_of_iso e⟩, e, fun x y hy => (hH x y (hy.trans (markPoint_id_point x))).trans
    (by rw [he]), hB.label_eq, hmem⟩

/-- A linear subdivision of the complex of a bordism is the complex of a subdivided bordism. -/
theorem exists_isSubdivision (P : DefectBordism M N) {A : StratifiedComplex D.Label 0}
    {C : Iso A P.complex} {g : ℕ → ℕ → ℝ} (hC : IsLinearChart A P.complex g C.toHomeomorph) :
    ∃ (M' N' : DefectObj D) (P' : DefectBordism M' N') (a : Iso M'.complex M.complex)
      (b : Iso N'.complex N.complex), IsSubdivision P' P C g a b := by
  obtain ⟨M', a, ha, hlM, hM⟩ := exists_subdivided_object hC M (marks_in P.hasEnds) P.label_in
  obtain ⟨N', b, hb, hlN, hN⟩ := exists_subdivided_object hC N (marks_out P.hasEnds) P.label_out
  have hK : (Prebordism.mk A id id : Prebordism M' N').HasEnds :=
    { injOn_in := Set.injOn_id _
      injOn_out := Set.injOn_id _
      label_in := fun s hs => by rw [Prebordism.inMap_mk, image_id]; exact hlM s hs
      label_out := fun s hs => by rw [Prebordism.outMap_mk, image_id]; exact hlN s hs
      disjoint_ends := by
        simp only [Prebordism.inMap_mk, Prebordism.outMap_mk, Set.image_id]
        refine Set.disjoint_left.2 fun v hv hv' => ?_
        obtain ⟨-, t, ht, hts⟩ := (hM {v}).1 hv
        obtain ⟨-, t', ht', hts'⟩ := (hN {v}).1 hv'
        obtain ⟨u, hu⟩ := nonempty_of_mem_faces ht
        obtain ⟨u', hu', huu⟩ := mem_image.1
          (hts'.symm ▸ hts ▸ mem_image_of_mem P.inMap hu : P.inMap u ∈ t'.image P.outMap)
        exact Set.disjoint_left.1 P.disjoint_ends ⟨u, mem_vertices_of_mem ht hu, rfl⟩
          ⟨u', mem_vertices_of_mem ht' hu', huu⟩ }
  exact ⟨M', N', (isDecorated_of_isoAlong (Prebordism.isDecorated_toPrebordism P) hK a b
    ⟨C, ha, hb⟩).bordism, a, b, rfl, hC, ha, hb⟩

end FurtherTheory
