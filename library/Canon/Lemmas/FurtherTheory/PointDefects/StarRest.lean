import Canon.Lemmas.FurtherTheory.PointDefects.EndIso
import Canon.Lemmas.FurtherTheory.PointDefects.StarComplement
import Canon.Lemmas.FurtherTheory.PointDefects.Stars
import Canon.Lemmas.FurtherTheory.PointDefects.SubdividedInsertions

/-!
# What is left of a ball around the star of its apex

In a subdivided ball around a point the star of that point is a smaller ball.  What is left between
them is a mapping cylinder.

* `FurtherTheory.exists_homeomorph_isAlong`: the map of marked parts along an isomorphism.
* `FurtherTheory.exists_rest_eq_isoHom`: the rest around the star is a mapping cylinder.
-/

open Finset CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex
  DefectTQFT.Prebordism FurtherTheory.RTDefect FurtherTheory.PointDefects
open DefectTQFT.DefectBordism (IsInsertion remainder remainder_inMap_two_mul_add_one)

noncomputable section

universe u

namespace FurtherTheory

section General

variable {n c c' : ℕ} {L : Fin (n + 1) → Type u} {P Q A B W : StratifiedComplex L c}
  {R R' : StratifiedComplex L c'} {m m' : ℕ → ℕ}

/-- An isomorphism that fixes marked simplices fixes their points. -/
theorem isAlong_of_fixes {e : Iso P Q} (h : e.Fixes R.faces m m') :
    IsAlong (R := R) (R' := R) e m m' id := fun x y hy => by
  have hm : ∀ m : ℕ → ℕ, markPoint m R.vertexFinset x.1 = markPoint m (R.support x.1) x.1 :=
    fun m => funext fun p => (sum_subset (filter_subset_filter _ (filter_subset _ _))
      fun v hv hv' => eq_zero_of_support_subset x subset_rfl fun hvs =>
        hv' (mem_filter.2 ⟨hvs, (mem_filter.1 hv).2⟩)).symm
  obtain ⟨z, hz, hz'⟩ := h _ x.2.2.2.1 x.1 x.2.1
    (sum_eq_one R x (filter_subset _ _) subset_rfl)
  rw [show y = z from Subtype.ext (hy.trans ((hm m).trans hz.symm)), hz', id, hm]

/-- Subcomplexes with the same simplices are equal. -/
theorem eq_of_subs (hA : Sub A W) (hB : Sub B W) (h : A.faces = B.faces) : A = B :=
  eq_of_sub ⟨fun s hs => (hA.label_eq s (h ▸ hs)).symm.trans (hB.label_eq s hs), fun s hs => by
    have hA' := (hA.isTop_iff (h ▸ hs.mem_faces)).1 (hB.isTop hs)
    exact (hA.orient_eq s hA').symm.trans (hB.orient_eq s hs)⟩ h.le

/-- An isomorphism that carries the marked points of `R` onto those of `R'` gives a homeomorphism
of these. -/
theorem exists_homeomorph_isAlong (e : Iso P Q) (hm : Marks R P m) (hm' : Marks R' Q m')
    (h : ∀ y : P.Space, (∃ t ∈ R.faces, t.image m = P.support y.1) ↔
      ∃ t ∈ R'.faces, t.image m' = Q.support (e.toHomeomorph y).1) :
    ∃ f : R.Space ≃ₜ R'.Space, IsAlong e m m' f := by
  have hex : ∀ {P : StratifiedComplex L c} {R : StratifiedComplex L c'} {m : ℕ → ℕ} (y : P.Space),
      Marks R P m → (∃ t ∈ R.faces, t.image m = P.support y.1) →
        ∃ x : R.Space, y.1 = markPoint m R.vertexFinset x.1 := fun y hm ⟨t, ht, hts⟩ => by
    obtain ⟨hy, hsum⟩ := eq_markPoint_of_support y (hts ▸ y.2.2.2.1) hts.ge
      (hm.injOn.mono fun v hv => mem_vertices_of_mem ht hv)
    obtain ⟨x, -, hx⟩ := exists_point_markPoint ht (fun v => y.2.1 (_)) hsum
    exact ⟨x, hy.trans (hx _).symm⟩
  have hinj : ∀ {P : StratifiedComplex L c} {R : StratifiedComplex L c'} {m : ℕ → ℕ}
      (x x' : R.Space), Marks R P m → markPoint m R.vertexFinset x.1 =
        markPoint m R.vertexFinset x'.1 → x = x' := fun {P R m} x x' hm h => by
    refine Subtype.ext (funext fun v => ?_)
    by_cases hv : v ∈ R.vertexFinset
    · rw [← markPoint_apply hm.injOn hv x.1, h, markPoint_apply hm.injOn hv]
    · rw [x.2.2.1 v hv, x'.2.2.1 v hv]
  choose y hy using hm.exists_point
  have hyc : Continuous y := continuous_induced_rng.2 (by
    have : (Subtype.val ∘ y) = fun x : R.Space => markPoint m R.vertexFinset x.1 := funext hy
    rw [this]
    exact continuous_pi fun v => continuous_finsetSum _ fun u _ =>
      (continuous_apply u).comp continuous_subtype_val)
  have hsupp := fun x => (h (y x)).1 ⟨_, x.2.2.2.1, (support_of_marks hm (hy x)).symm⟩
  choose f hf using fun x => hex (e.toHomeomorph (y x)) hm' (hsupp x)
  have hfc : Continuous f := continuous_induced_rng.2 (continuous_pi fun v => by
    by_cases hv : v ∈ R'.vertexFinset
    · have : (fun x => (Subtype.val ∘ f) x v) = fun x => (e.toHomeomorph (y x)).1 (m' v) :=
        funext fun x => by rw [hf, markPoint_apply hm'.injOn hv]; rfl
      rw [this]
      exact (continuous_apply (m' v)).comp
        (continuous_subtype_val.comp (e.toHomeomorph.continuous.comp hyc))
    · have : (fun x => (Subtype.val ∘ f) x v) = fun _ => 0 := funext fun x => (f x).2.2.1 v hv
      rw [this]
      exact continuous_const)
  have hbij : Function.Bijective f := by
    refine ⟨fun x x' hxx => hinj x x' hm ?_, fun z => ?_⟩
    · rw [← hy, ← hy]
      refine congrArg Subtype.val (e.toHomeomorph.injective (Subtype.ext ?_))
      rw [hf, hf, hxx]
    · obtain ⟨w, hw⟩ := hm'.exists_point z
      obtain ⟨w, rfl⟩ := e.toHomeomorph.surjective w
      obtain ⟨x, hx⟩ := hex w hm ((h w).2 ⟨_, z.2.2.2.1, (support_of_marks hm' hw).symm⟩)
      refine ⟨x, hinj _ _ hm' ?_⟩
      rw [← hf, ← hw]
      exact congrArg (fun w => (e.toHomeomorph w).1) (Subtype.ext ((hy x).trans hx.symm))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hfc,
    fun x y' hy' => by
      rw [show y' = y x from Subtype.ext (hy'.trans (hy x).symm)]
      exact hf x⟩

/-- A renamed cone is a cone. -/
theorem isConeAt_map {f : ℕ → ℕ} {a : ℕ} (hP : IsConeAt P a) (hf : Set.InjOn f P.vertices) :
    IsConeAt (P.map f) (f a) where
  apex := (mem_faces_map hf).2 ⟨{a}, hP.apex, image_singleton f a⟩
  insert_mem s hs := by
    obtain ⟨t, ht, rfl⟩ := exists_of_mem_faces_map hs
    exact (mem_faces_map hf).2 ⟨_, hP.insert_mem t ht, image_insert f a t⟩
  label_insert s hs hne := by
    obtain ⟨t, ht, rfl⟩ := exists_of_mem_faces_map hs
    rw [← image_insert, label_map_image hf (subset_vertexFinset (hP.insert_mem t ht)),
      label_map_image hf (subset_vertexFinset ht),
      hP.label_insert t ht fun h => hne (by rw [h, image_singleton])]

end General

variable {n : ℕ} {E : DefectTQFT.DefectData.{u} (n + 1)} {S L : DefectObj E}
  {B : DefectBordism (DefectObj.empty E) S} {T : DefectBordism (DefectObj.empty E) L}
  {R : StratifiedComplex E.Label 0}

/-- **What is left of a subdivided ball around the star of its apex** is a mapping cylinder. -/
theorem exists_rest_eq_isoHom (hT : IsInsertion B T id R) {K : StratifiedComplex E.Label 0}
    {g : ℕ → ℕ → ℝ} {C : B.complex.Space ≃ₜ K.Space} (H : IsLinearChart B.complex K g C) {u p : ℕ}
    (hu : IsConeAt K u) (hpu : g p = Pi.single u 1) (hstar : IsStar T B.complex p)
    (hp : p ∈ B.complex.vertices) (hpos : ∀ v ∈ T.complex.vertices, 0 < g v u)
    (hout : Set.EqOn B.outMap id S.complex.vertices)
    (hS : ∀ s ∈ B.complex.faces, s ∈ S.complex.faces ↔ ∀ v ∈ s, g v u = 0) :
    ∃ e : Iso L.complex S.complex, (λ_ L).inv ≫ (rest hT).toHom = isoHom e := by
  have sR := hT.sub_remainder
  have sT : Sub T.complex B.complex := by
    have := Sub.union_right hT.meet.label_eq hT.meet.orient_eq
    rwa [← hT.complex_eq, map_id] at this
  have hpR : p ∉ R.vertices := fun h => by
    obtain ⟨t, ht, hts, -⟩ := hT.meet.exists_image {p} h (by
      rw [map_id]
      exact (hstar.mem_faces_iff _).2 ⟨hp, by rwa [insert_eq_of_mem (mem_singleton_self p)]⟩)
    rw [image_id] at hts
    exact hstar.notMem (show {p} ∈ L.complex.faces from hts ▸ ht)
  have hR : B.complex.avoid p = R := eq_of_subs (sub_restrict _ _ _) sR (Set.ext fun s => by
    refine mem_faces_restrict.trans ⟨fun ⟨hs, hps⟩ => ?_, fun hs => ⟨sR.mem_faces hs, fun h =>
      hpR (mem_vertices_of_mem hs h)⟩⟩
    have : s ∈ R.faces ∪ T.complex.faces := by
      rwa [← map_id (P := T.complex), ← faces_union, ← hT.complex_eq]
    refine this.elim id fun hs' => ?_
    have := hT.image_mem s ?_
    · rwa [image_id] at this
    · show s ∈ L.complex.reverse.faces
      rw [← hstar.link_eq]
      exact mem_faces_link.2 ⟨hps, nonempty_of_mem_faces hs, ((hstar.mem_faces_iff _).2
        ⟨((hstar.mem_faces_iff _).1 hs').2,
          by rw [insert_idem]; exact ((hstar.mem_faces_iff _).1 hs').2⟩)⟩)
  have hL : (B.complex.link p).reverse = L.complex := by
    rw [hT.complex_eq, link_union_right_of_notMem hpR, map_id, hstar.link_eq, reverse_reverse_eq]
  have key : ∃ E₀ : Iso (prism (B.complex.link p).reverse) (B.complex.avoid p),
      E₀.Fixes (B.complex.link p).reverse.faces (3 * ·) id ∧
        ∀ x, (∀ v ∈ (prism (B.complex.link p).reverse).support x.1, v % 3 = 2) ↔
          ∀ v ∈ (B.complex.avoid p).support (E₀.toHomeomorph x).1, g v u = 0 :=
    exists_iso_prism_of_isConeAt H hu hp hpu fun v hv => hpos v ?_
  · rw [hL, hR] at key
    obtain ⟨E₀, hE₀, hE₂⟩ := key
    have hV := hT.hasEnds_remainder
    have hN := hasEnds_cylinder L
    have himg : ∀ t ∈ S.complex.faces, t.image B.outMap = t := fun t ht =>
      (image_congr fun v hv => hout (mem_vertices_of_mem ht hv)).trans image_id
    obtain ⟨f₀, hf₀⟩ := exists_homeomorph_isAlong E₀ (marks_out hN) (marks_out hV) fun y => by
      refine Iff.trans ?_ ((hE₂ y).trans ?_)
      · refine ⟨fun ⟨t, ht, h⟩ v hv => ?_, fun h => ⟨((prism L.complex).support y.1).image (· / 3),
          ?_, ?_⟩⟩
        · obtain ⟨w, -, rfl⟩ := mem_image.1 (h ▸ hv)
          show (3 * w + 2) % 3 = 2
          omega
        · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 y.2.2.2.1
          exact Option.isSome_iff_exists.2 ⟨x, (label_prism hx).2⟩
        · rw [image_image]
          refine (image_congr fun v hv => ?_).trans image_id
          have := h v hv
          show 3 * (v / 3) + 2 = v
          omega
      · refine ⟨fun h => ⟨_, (hS _ (sR.mem_faces (E₀.toHomeomorph y).2.2.2.1)).2 h, himg _ ?_⟩,
          fun ⟨t, ht, h⟩ => ?_⟩
        · exact (hS _ (sR.mem_faces (E₀.toHomeomorph y).2.2.2.1)).2 h
        · have h' : t = R.support (E₀.toHomeomorph y).1 := (himg t ht).symm.trans h
          rw [← h']
          exact (hS t (h' ▸ sR.mem_faces (E₀.toHomeomorph y).2.2.2.1)).1 ht
    obtain ⟨j, hj⟩ : ∃ j : Iso L.complex ((DefectObj.empty E).tensor L).complex, ∀ x,
        (j.toHomeomorph x).1 = markPoint (2 * · + 1) L.complex.vertexFinset x.1 := by
      rw [DefectObj.complex_empty_tensor]
      exact exists_iso_map _ (injOn_two_mul_add_one _)
    have hmain : IsoAlong (cylinder L) (remainder (DefectObj.empty E) S L R B.inMap id B.outMap)
        j.toHomeomorph f₀ := by
      refine ⟨E₀, fun x y hy => (isAlong_of_fixes hE₀ x y hy).trans ?_, hf₀⟩
      rw [hj]
      refine Eq.trans ?_ (markPoint_markPoint fun v _ hv => ?_).symm
      · exact markPoint_congr (fun v _ => (remainder_inMap_two_mul_add_one R _ _ _ v).symm) _
      · rw [mem_vertexFinset, DefectObj.complex_empty_tensor,
          vertices_map (injOn_two_mul_add_one _)]
        exact ⟨v, mem_vertexFinset.1 (by_contra fun h => hv (x.2.2.1 v h)), rfl⟩
    have hcyl : IsoAlong (cylinder L) (rest hT).toPrebordism j.toHomeomorph f₀ :=
      ((IsoAlong.of_isoRelEnds (isoRelEnds_cylinder_comp_cylinder L).symm).trans
        (IsoAlong.comp hN hN (hasEnds_cylinder _) hV (.cylinder j) hmain)).trans
          (.of_isoRelEnds (isoRelEnds_attach hV).symm)
    obtain ⟨e, he⟩ := exists_iso_of_isAlong_out (.cylinder L) (rest hT) hcyl.choose f₀
      hcyl.choose_spec.2
    refine ⟨e, ?_⟩
    have h := isoHom_comp_toHom (W := rest hT) (W' := .cylinder L) (e := j) (f := e) (he ▸ hcyl)
    rw [← renameHom_eq_isoHom (injOn_two_mul_add_one _) (DefectObj.complex_empty_tensor L) hj] at h
    exact h.trans (Category.id_comp _)
  · obtain ⟨hpv, -, h⟩ := mem_faces_link.1 hv
    exact (hstar.mem_faces_iff _).2
      ⟨B.complex.isSome_of_subset h (subset_insert _ _) (singleton_nonempty v), h⟩

end FurtherTheory
