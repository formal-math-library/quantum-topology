import Canon.Lemmas.FurtherTheory.PointDefects.CappedSpheres
import Canon.Lemmas.FurtherTheory.PointDefects.DisjointPieces
import Canon.Lemmas.FurtherTheory.PointDefects.FineSubdivision
import Canon.Lemmas.FurtherTheory.PointDefects.PointCount
import Canon.Lemmas.FurtherTheory.PointDefects.StarRest
import Canon.Lemmas.FurtherTheory.PointDefects.SubdividedStars

/-!
# Bordisms filled with balls around points

* `FurtherTheory.exists_eq_fill`: a bordism with a point is filled with the ball around a point.
* `FurtherTheory.exists_of_fill_eq_fill`: how two such fillings of one bordism are related.
-/

open Finset CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex
  FurtherTheory.RTDefect FurtherTheory.PointDefects
open DefectTQFT.DefectBordism (IsInsertion)

noncomputable section

universe u

namespace FurtherTheory

variable {n : ℕ} {E : DefectTQFT.DefectData.{u} (n + 1)} {M M' N N' S S' L : DefectObj E}

/-- A bordism with a point is filled with the ball around a point. -/
theorem exists_eq_fill (W : DefectBordism M N) (hW : pointCount W ≠ 0) :
    ∃ (L : DefectObj E) (T : DefectBordism (DefectObj.empty E) L) (x : E.Label 0) (ε : ℤˣ)
      (v : M ⊗ L ⟶ N), IsPointBall T x ε ∧ W.toHom = fill T.toHom v := by
  obtain ⟨u, x, hu⟩ := Set.nonempty_of_ncard_ne_zero hW
  obtain ⟨A, C, g, -, hC, -, hg, -⟩ := exists_fine_subdivision (Iso.refl W.complex)
  obtain ⟨M', N', P', a, b, hP⟩ := exists_isSubdivision W hC
  obtain ⟨p, hp, -⟩ := exists_vertex_over hC rfl hu
  obtain ⟨L, T, R, hT, hR, -⟩ := hP.exists_star hg hp
  refine ⟨L, T, x, _, (isoOfIso a).inv ▷ L ≫ (rest hR).toHom ≫ isoHom b, hT, ?_⟩
  rw [← comp_fill_comp, ← toHom_eq_fill_rest, ← hP.isoHom_comp_toHom]
  exact ((isoOfIso a).inv_hom_id_assoc _).symm

/-- A point of an inserted piece is not in the rest. -/
theorem notMem_rest {P : DefectBordism M N} {B : DefectBordism (DefectObj.empty E) S} {f : ℕ → ℕ}
    {R : StratifiedComplex E.Label 0} (h : IsInsertion P B f R) {u : ℕ} {x : E.Label 0}
    (hu : P.complex.label {u} = some ⟨0, x⟩) (hB : {u} ∈ (B.complex.map f).faces) :
    {u} ∉ R.faces := fun hR => by
  obtain ⟨t, ht, htu, -⟩ := h.meet.exists_image _ hR hB
  rw [← htu, h.sub_remainder.label_eq _ (h.image_mem t ht), h.label_image ht] at hu
  exact label_ne_point S t x hu

/-- A point of an inserted piece is a point of the bordism. -/
theorem label_orient_of_isInsertion {P : DefectBordism M N}
    {B : DefectBordism (DefectObj.empty E) S} {f : ℕ → ℕ} {R : StratifiedComplex E.Label 0}
    (h : IsInsertion P B f R) {c : ℕ} {x : E.Label 0} (hc : B.complex.label {c} = some ⟨0, x⟩) :
    {f c} ∈ (B.complex.map f).faces ∧ P.complex.label {f c} = some ⟨0, x⟩ ∧
      P.complex.orient {f c} = B.complex.orient {c} := by
  have hcB : {c} ∈ B.complex.faces := mem_faces.2 (by rw [hc]; rfl)
  have hsub := Sub.union_right h.meet.label_eq h.meet.orient_eq
  rw [← h.complex_eq] at hsub
  have hl := label_map_image h.injOn (subset_vertexFinset hcB)
  rw [image_singleton, hc] at hl
  have hf : {f c} ∈ (B.complex.map f).faces := mem_faces.2 (by rw [hl]; rfl)
  refine ⟨hf, (hsub.label_eq _ hf).trans hl, ?_⟩
  have hT : B.complex.IsTop {c} := ⟨⟨0, x⟩, hc, by simp⟩
  obtain ⟨hT', ho⟩ := orient_map_image h.injOn hT
  rw [image_singleton] at hT' ho
  rw [hsub.orient_eq _ hT', ho]
  simp [relabelSign, filter_singleton]

/-- The star of the point in an inserted ball is inserted into the ball: a mapping cylinder joins
the star to the rest. -/
theorem IsSubdivision.exists_comp_rest {P' : DefectBordism M' N'} {P : DefectBordism M N}
    {A : StratifiedComplex E.Label 0} {C : Iso A P.complex} {g : ℕ → ℕ → ℝ}
    {a : Iso M'.complex M.complex} {b : Iso N'.complex N.complex}
    (hP : IsSubdivision P' P C g a b)
    (hg : ∀ s ∈ A.faces, ∀ a ∈ s, ∀ u, g a = Pi.single u 1 → ∀ v ∈ s, 0 < g v u)
    {B : DefectBordism (DefectObj.empty E) S} {f : ℕ → ℕ} {R R' : StratifiedComplex E.Label 0}
    (h : IsInsertion P B f R) {p c : ℕ} {x : E.Label 0} (hc : IsConeAt B.complex c)
    (hcx : B.complex.label {c} = some ⟨0, x⟩)
    (hcS : ∀ s ∈ B.complex.faces, c ∉ s → ∃ t ∈ S.complex.faces, t.image B.outMap = s)
    (hp : {p} ∈ A.faces) (hpc : g p = Pi.single (f c) 1)
    {T : DefectBordism (DefectObj.empty E) L} (hT : IsInsertion P' T id R') (hstar : IsStar T A p)
    (hins : ∀ (S : DefectObj E) (B : DefectBordism (DefectObj.empty E) S), Sub B.complex A →
        T.complex.faces ⊆ B.complex.faces →
        Disjoint T.complex.vertices (B.outMap '' S.complex.vertices) →
        ∃ R, IsInsertion B T id R) :
    ∃ e : Iso L.complex S.complex, T.toHom ≫ isoHom e = B.toHom ∧
      isoHom a ▷ L ≫ M ◁ isoHom e ≫ (rest h).toHom = (rest hT).toHom ≫ isoHom b := by
  obtain ⟨S₁, B₁, R₁, h₁, s, hs, hrest, hBf, hRf⟩ := hP.exists_isInsertion h
  obtain rfl := hP.complex_eq
  obtain ⟨huB, hu, -⟩ := label_orient_of_isInsertion h hcx
  have huR := notMem_rest h hu huB
  have hpos : ∀ s ∈ T.complex.faces, ∀ v ∈ s, 0 < g v (f c) := fun s hs v hv =>
    hg _ ((hstar.mem_faces_iff s).1 hs).2 p (mem_insert_self _ _) _ hpc v (mem_insert_of_mem hv)
  have hTB : T.complex.faces ⊆ B₁.complex.faces := fun s hs => by
    have hs' := ((hstar.mem_faces_iff s).1 hs).1
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces hs
    refine (hBf s).2 ⟨hs', ?_⟩
    have hm := mem_imageSimplex hP.isLinearChart hs' hv (hpos s hs v hv).ne'
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs'
    have hPf : imageSimplex P.complex g s ∈ P.complex.faces :=
      mem_faces.2 (by rw [hP.isLinearChart.label_imageSimplex hy]; rfl)
    have hc : imageSimplex P.complex g s ∈ R.faces ∪ (B.complex.map f).faces := by
      rwa [← faces_union, ← h.complex_eq]
    exact hc.resolve_left fun hR => huR (mem_vertices_of_mem hR hm)
  have hsub : Sub B₁.complex P'.complex := by
    have := Sub.union_right h₁.meet.label_eq h₁.meet.orient_eq
    rwa [← h₁.complex_eq, map_id] at this
  have hins' : ∀ s ∈ T.complex.faces, insert p s ∈ T.complex.faces := fun s hs =>
    have h := ((hstar.mem_faces_iff s).1 hs).2
    (hstar.mem_faces_iff _).2 ⟨h, by rwa [insert_idem]⟩
  obtain ⟨R₂, hT₁⟩ := hins S₁ B₁ hsub hTB (Set.disjoint_left.2 fun v hv ⟨w, hw, hwv⟩ => by
    obtain rfl : w = v := (h₁.outMap_eq hw).symm.trans hwv
    have h2 := ((hRf _).1 (h₁.image_mem {w} hw)).2
    rw [image_id] at h2
    exact huR (mem_vertices_of_mem h2 (mem_imageSimplex hP.isLinearChart
      ((hstar.mem_faces_iff _).1 hv).1 (mem_singleton_self w)
      (hpos _ hv w (mem_singleton_self w)).ne')))
  obtain ⟨Q, hQ, C', hC', -, hQf⟩ := exists_subdivided_subcomplex hP.isLinearChart
    (show Sub (B.complex.map f) P.complex from
      h.complex_eq ▸ Sub.union_right h.meet.label_eq h.meet.orient_eq)
  obtain rfl : Q = B₁.complex := eq_of_subs hQ hsub (Set.ext fun s => (hQf s).trans (hBf s).symm)
  have hS₁ : ∀ s ∈ B₁.complex.faces, s ∈ S₁.complex.faces ↔ ∀ v ∈ s, g v (f c) = 0 := by
    refine fun s hs => ⟨fun hsS v hv => by_contra fun h0 => huR (mem_vertices_of_mem
      ((hRf s).1 (image_id (s := s) ▸ h₁.image_mem s hsS)).2
        (mem_imageSimplex hP.isLinearChart (hsub.mem_faces hs) hv h0)), fun h0 => ?_⟩
    obtain ⟨t, ht, hts⟩ := exists_of_mem_faces_map ((hBf s).1 hs).2
    obtain ⟨t', ht', rfl⟩ := hcS t ht fun hct => by
      obtain ⟨v, hv, hvc⟩ := mem_biUnion.1 (hts ▸ mem_image_of_mem f hct)
      exact (mem_support.1 hvc).2 (h0 v hv)
    rw [show t'.image B.outMap = t' from
      (image_congr fun v hv => h.outMap_eq (mem_vertices_of_mem ht' hv)).trans image_id] at hts
    obtain ⟨r, hr, hrs, -⟩ := h₁.meet.exists_image s
      ((hRf s).2 ⟨hsub.mem_faces hs, hts ▸ h.image_mem t' ht'⟩) (by rwa [map_id])
    rwa [← hrs, image_id]
  obtain ⟨e, he⟩ := exists_rest_eq_isoHom hT₁ hC' (isConeAt_map hc h.injOn) hpc
    ⟨hstar.link_eq, hstar.notMem, fun s => ⟨fun hs => ⟨hTB hs, hTB (hins' s hs)⟩, fun hs =>
      (hstar.mem_faces_iff s).2 ⟨hsub.mem_faces hs.1, hsub.mem_faces hs.2⟩⟩⟩
    (hTB ((hstar.mem_faces_iff _).2 ⟨hp, by rwa [insert_eq_of_mem (mem_singleton_self p)]⟩))
    (fun v hv => hpos _ hv v (mem_singleton_self v)) h₁.outMap_eq hS₁
  refine ⟨e.trans s, ?_, ?_⟩
  · rw [← hs, toHom_eq_fill_rest hT₁, isoHom_trans, ← he, ← comp_leftUnitor_inv_comp]
    simp only [Category.assoc]
  · rw [rest_nested h₁ hT₁ hT, isoHom_trans, ← he]
    simp only [Category.assoc, ← hrest, MonoidalCategory.whiskerLeft_comp, tensorHom_def]
    simp only [whisker_exchange_assoc]

/-- The apex is the only point of the ball around a point. -/
theorem eq_apex {B : DefectBordism (DefectObj.empty E) S} {a w : ℕ} {y : E.Label 0}
    (hS : ∀ s ∈ B.complex.faces, a ∉ s → ∃ t ∈ S.complex.faces, t.image B.outMap = s)
    (hw : B.complex.label {w} = some ⟨0, y⟩) : w = a := by
  by_contra haw
  obtain ⟨t, ht, htw⟩ := hS {w} (mem_faces.2 (by rw [hw]; rfl)) (by simpa using Ne.symm haw)
  rw [← htw, B.label_out t ht] at hw
  exact label_ne_point S t y hw

/-- The ball around a point has one point. -/
theorem pointCount_of_isPointBall {B : DefectBordism (DefectObj.empty E) S} {x : E.Label 0}
    {ε : ℤˣ} (hB : IsPointBall B x ε) : pointCount B = 1 := by
  obtain ⟨a, -, ha, -, hS⟩ := hB
  exact Set.ncard_eq_one.2 ⟨a, Set.eq_singleton_iff_unique_mem.2
    ⟨⟨x, ha⟩, fun w ⟨y, hw⟩ => eq_apex hS hw⟩⟩

theorem pointNumber_fill (β : 𝟙_ (DefectObj E) ⟶ S) (v : M ⊗ S ⟶ N) :
    pointNumber (fill β v) = pointNumber β + pointNumber v := by
  rw [fill, pointNumber_comp, pointNumber_comp, ← id_tensorHom, pointNumber_tensorHom,
    pointNumber_id, pointNumber_of_isIso, zero_add, zero_add]

/-- **Two fillings with balls around points that give one bordism are related**: either both balls
are obtained from a smaller ball, or the second ball, made smaller, lies in what the first one
fills. -/
theorem exists_of_fill_eq_fill {B : DefectBordism (DefectObj.empty E) S}
    {B' : DefectBordism (DefectObj.empty E) S'} {x x' : E.Label 0} {ε ε' : ℤˣ}
    (hB : IsPointBall B x ε) (hB' : IsPointBall B' x' ε') {v : M ⊗ S ⟶ N} {v' : M ⊗ S' ⟶ N}
    (hv : fill B.toHom v = fill B'.toHom v') :
    ∃ (L : DefectObj E) (T : DefectBordism (DefectObj.empty E) L) (e' : Iso L.complex S'.complex),
      IsPointBall T x' ε' ∧ T.toHom ≫ isoHom e' = B'.toHom ∧
      ((x = x' ∧ ε = ε' ∧ ∃ e : Iso L.complex S.complex, T.toHom ≫ isoHom e = B.toHom ∧
          M ◁ isoHom e ≫ v = M ◁ isoHom e' ≫ v') ∨
        ∃ u : (M ⊗ S) ⊗ L ⟶ N, v = fill T.toHom u ∧
          M ◁ isoHom e' ≫ v' = fill B.toHom (exchange u)) := by
  obtain ⟨P, B₁, f, R, h, hB₁, rfl⟩ := exists_isInsertion_of_fill v hB
  obtain ⟨Q, B₂, f', R', h', hB₂, rfl⟩ := exists_isInsertion_of_fill v' hB'
  rw [toHom_eq_of_isPointBall hB hB₁, toHom_eq_of_isPointBall hB' hB₂] at hv ⊢
  rw [← toHom_eq_fill_rest, ← toHom_eq_fill_rest] at hv
  obtain ⟨e, hi, ho⟩ := IsoAlong.of_isoRelEnds (DefectBordism.equivalent_iff_isoRelEnds.1
    (DefectBordism.toHom_eq_toHom_iff.1 hv))
  obtain ⟨A, C, g, g', hC, hC', hg, hg'⟩ := exists_fine_subdivision e
  obtain ⟨M', N', P', a, b, hP⟩ := exists_isSubdivision P hC
  have hQ := hP.trans hi ho hC'
  obtain ⟨c, hcone, hc, rfl, hcS⟩ := hB₂
  obtain ⟨-, hu', hou'⟩ := label_orient_of_isInsertion h' hc
  obtain ⟨p, hp, hpu'⟩ := exists_vertex_over hC' rfl hu'
  obtain ⟨u, hu, hou, hpu⟩ := exists_point_eq_single hC rfl hp
  have hpA : {p} ∈ A.faces := mem_faces.2 (by rw [hp]; rfl)
  obtain ⟨L, T, RT, hT, hR, hstar, hins⟩ := hP.exists_star hg hp
  obtain ⟨k', hk', hrest'⟩ :=
    hQ.exists_comp_rest hg' h' hcone hc hcS hpA hpu' hR hstar hins
  have ha : IsIso (isoHom a ▷ L) := inferInstanceAs (IsIso ((isoOfIso a).hom ▷ L))
  have hs : A.orient {p} = B₂.complex.orient {c} := by
    obtain ⟨u', -, hu₁, hu₂⟩ := exists_point_eq_single hC' rfl hp
    obtain rfl : u' = f' c := by
      by_contra h0
      have := congrFun (hu₂.symm.trans hpu') u'
      rw [Pi.single_eq_same, Pi.single_eq_of_ne h0] at this
      exact one_ne_zero this
    exact hu₁.symm.trans hou'
  refine ⟨L, T, k', hs ▸ hT, hk', ?_⟩
  by_cases huB : {u} ∈ (B₁.complex.map f).faces
  · have hsub := Sub.union_right h.meet.label_eq h.meet.orient_eq
    rw [← h.complex_eq] at hsub
    obtain ⟨w, ⟨y, hw⟩, rfl⟩ := (pointSet_map h.injOn).subset
      (show u ∈ pointSet (B₁.complex.map f) from ⟨x', (hsub.label_eq _ huB).symm.trans hu⟩)
    obtain ⟨c₁, hcone₁, hc₁, rfl, hcS₁⟩ := hB₁
    obtain rfl := eq_apex hcS₁ hw
    obtain ⟨-, hy, ho⟩ := label_orient_of_isInsertion h hc₁
    obtain ⟨k, hk, hrest⟩ := hP.exists_comp_rest hg h hcone₁ hc₁ hcS₁ hpA hpu hR hstar hins
    exact .inl ⟨by simpa using hy.symm.trans hu, ho.symm.trans (hou.trans hs), k, hk,
      by rw [← cancel_epi (isoHom a ▷ L), hrest, hrest']⟩
  · obtain ⟨S₁, B₃, R₃, h₃, s, hs, hrest, hBf, -⟩ := hP.exists_isInsertion h
    obtain ⟨w, hw, hw'⟩ := exists_rest_exchange h₃ hR (by
      rw [Set.image_id, Set.image_id]
      refine Set.disjoint_left.2 fun v hv hvT => huB (mem_vertices_of_mem ((hBf _).1 hv).2 ?_)
      exact mem_imageSimplex hC ((hBf _).1 hv).1 (mem_singleton_self v)
        (hg _ ((hstar.mem_faces_iff _).1 hvT).2 p (mem_insert_self _ _) u hpu v
          (mem_insert_of_mem (mem_singleton_self v))).ne')
    have hai : IsIso (isoHom a) := inferInstanceAs (IsIso (isoOfIso a).hom)
    have hsi : IsIso (isoHom s) := inferInstanceAs (IsIso (isoOfIso s).hom)
    refine .inr ⟨(inv (isoHom a) ⊗ₘ inv (isoHom s)) ▷ L ≫ w ≫ isoHom b, ?_, ?_⟩
    · rw [← comp_fill_comp, ← hw, ← hrest, tensorHom_comp_tensorHom_assoc]
      simp
    · rw [← cancel_epi (isoHom a ▷ L), hrest', hw', ← hs, fill_comp, exchange_comp]
      have h₁ : isoHom a ▷ L ▷ S₁ ≫ (M ⊗ L) ◁ isoHom s ≫ inv (isoHom a) ▷ L ▷ S ≫
          (M' ⊗ L) ◁ inv (isoHom s) = 𝟙 _ := by
        rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, IsIso.hom_inv_id,
          ← comp_whiskerRight_assoc, ← comp_whiskerRight, IsIso.hom_inv_id]
        simp
      have h₂ := comp_fill_comp (isoHom a ▷ L) B₃.toHom ((M ⊗ L) ◁ isoHom s ≫
        inv (isoHom a) ▷ L ▷ S ≫ (M' ⊗ L) ◁ inv (isoHom s) ≫ exchange w ≫ isoHom b) (𝟙 _)
      rw [Category.comp_id, Category.comp_id, reassoc_of% h₁] at h₂
      have h₃ := comp_fill_comp (𝟙 (M' ⊗ L)) B₃.toHom (exchange w) (isoHom b)
      rw [id_whiskerRight, Category.id_comp, Category.id_comp] at h₃
      exact h₃.trans h₂.symm

end FurtherTheory
