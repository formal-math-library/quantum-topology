/-
Tame discs in the ball over the product curves of a map drawn on the sphere.
-/
import Canon.Lemmas.FurtherTheory.TameDisc.Caps
import Canon.Lemmas.FurtherTheory.TameDisc.Cone
import Canon.Lemmas.FurtherTheory.TameDisc.Isotopy
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.DisjointCurves
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.ThetaCurve
import Canon.Lemmas.Skein.MullerBasisProof.HalfDisc.Cap

/-!
# Discs over product curves

The surface of a map is drawn on the unit sphere by a homeomorphism `e`.  Then `e ⁻¹' rim D` is the
boundary curve of a disc `D` in the ball.  What is known of product curves on the surface is carried
over to the discs that they bound.

## Main results

* `FurtherTheory.MapSurface.isProductCurve_iff`: the discs that are bounded by product curves.
* `FurtherTheory.MapSurface.isIsotopicInto_of_joins`,
  `FurtherTheory.MapSurface.joins_of_isIsotopicInto`: discs are isotopic when they join the same
  vertices.
* `FurtherTheory.MapSurface.exists_halfDisc_of_adj`,
  `FurtherTheory.MapSurface.exists_joins_of_union`: a disc is compressed at a vertex.
* `FurtherTheory.MapSurface.exists_disjoint_discs`: disjoint discs.
-/

open Set Topology Jordan FurtherTheory.TameDisc

namespace FurtherTheory.MapSurface

section Map

variable {Dart Vertex Edge White Shaded : Type*} [Finite Dart]
  {P : CombinatorialMapB Dart Vertex Edge (White ⊕ Shaded)} {e : Surface P ≃ₜ Sphere} {D : Set Ball}

/-- The vertices on a disc. -/
theorem ncard_inter_corners (e : Surface P ≃ₜ Sphere) (D : Set Ball) :
    (D ∩ range fun d => ofSphere (e (corner P d))).ncard =
      {v | vertex P v ∈ e ⁻¹' rim D}.ncard := by
  rw [← ncard_image_of_injective _
    ((ofSphere_injective.comp e.injective).comp (vertex_injective P))]
  congr 1
  ext x
  constructor
  · rintro ⟨hx, d, rfl⟩
    simp only [← vertex_vert] at hx ⊢
    exact ⟨P.vert d, hx, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨hv, _, rfl⟩

section Sides

variable (hD : IsTame D)
include hD

/-- A side of a disc meets the surface in a side of the boundary curve. -/
theorem preimage_side {b : Surface P} (hb : b ∉ e ⁻¹' rim D) :
    e ⁻¹' rim (connectedComponentIn Dᶜ (ofSphere (e b))) =
      connectedComponentIn (e ⁻¹' rim D)ᶜ b := by
  rw [rim, hD.preimage_connectedComponentIn hb]
  have h := e.symm.image_connectedComponentIn (s := (rim D)ᶜ) (x := e b) hb
  rwa [e.symm_apply_apply, e.image_symm] at h

/-- The sides of a disc are those of its boundary curve. -/
theorem exists_side_iff {p : Set (Surface P) → Prop} :
    (∃ x ∉ D, p (e ⁻¹' rim (connectedComponentIn Dᶜ x))) ↔
      ∃ b ∉ e ⁻¹' rim D, p (connectedComponentIn (e ⁻¹' rim D)ᶜ b) := by
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨y, hy, hxy⟩ := hD.exists_connectedComponentIn_eq hx
    obtain ⟨b, rfl⟩ := e.surjective y
    exact ⟨b, hy, by rwa [← preimage_side hD hy, ← hxy]⟩
  · rintro ⟨b, hb, h⟩
    exact ⟨_, hb, by rwa [preimage_side hD hb]⟩

/-- **Discs that are bounded by product curves** have white faces on both sides and pass through two
vertices. -/
theorem isProductCurve_iff : IsProductCurve (e ⁻¹' rim D) ↔
    e ⁻¹' rim D ⊆ shadedPart P ∧ (D ∩ range fun d => ofSphere (e (corner P d))).ncard = 2 ∧
      ∀ x ∉ D, (e ⁻¹' rim (connectedComponentIn Dᶜ x) ∩ whitePart P).Nonempty := by
  have h := not_congr (exists_side_iff (e := e) hD (p := fun s => ¬(s ∩ whitePart P).Nonempty))
  push Not at h
  rw [ncard_inter_corners, h]
  refine ⟨fun h => ⟨h.2, h.3, h.4⟩, fun h => ⟨?_, h.1, h.2.1, h.2.2⟩⟩
  rw [← e.image_symm]
  exact hD.isJordanCurve_rim.image_of_injOn e.symm.continuous.continuousOn e.symm.injective.injOn

end Sides

/-- **Product curves bound discs.** -/
theorem isTame_cone_image (e : Surface P ≃ₜ Sphere) {c : Set (Surface P)} (hc : IsProductCurve c) :
    IsTame (cone (e '' c)) :=
  isTame_cone (hc.isJordanCurve.image_of_injOn e.continuous.continuousOn e.injective.injOn)

theorem preimage_cone_image (e : Surface P ≃ₜ Sphere) (c : Set (Surface P)) :
    e ⁻¹' rim (cone (e '' c)) = c := by
  rw [rim_cone, preimage_image_eq _ e.injective]

end Map

section Joins

variable {Dart Vertex Edge White Shaded : Type*} [Finite Dart]
  {P : CombinatorialMapB Dart Vertex Edge (White ⊕ Shaded)} {c c' : Set (Surface P)}
  {s s' : Sym2 Vertex}

/-- A curve joins one pair only. -/
theorem Joins.unique (h : Joins c s) (h' : Joins c s') : s = s' :=
  Sym2.ext fun v => (h v).symm.trans (h' v)

/-- A product curve joins two vertices. -/
theorem IsProductCurve.exists_ne_joins (hc : IsProductCurve c) :
    ∃ u v, u ≠ v ∧ Joins c s(u, v) := by
  obtain ⟨u, v, huv, h⟩ := ncard_eq_two.1 hc.ncard_eq
  exact ⟨u, v, huv, fun x => (Set.ext_iff.1 h x).trans Sym2.mem_iff.symm⟩

/-- A curve with two vertices of another one on it joins the same pair. -/
theorem IsProductCurve.joins_of_subset (hc : IsProductCurve c) (hc' : IsProductCurve c')
    (h' : Joins c' s) (h : ∀ v, vertex P v ∈ c → vertex P v ∈ c') : Joins c s := by
  have := eq_of_subset_of_ncard_le (s := {v | vertex P v ∈ c}) (t := {v | vertex P v ∈ c'}) h
    (hc'.ncard_eq.trans hc.ncard_eq.symm).le
    (finite_of_ncard_ne_zero (by rw [hc'.ncard_eq]; exact two_ne_zero))
  exact fun v => (Set.ext_iff.1 this v).trans (h' v)

/-- When two product curves have an arc `k` through a vertex `w` in common and a third one is made
of the rest of them, the three join `u` and `w`, `w` and `v`, `u` and `v`. -/
theorem exists_joins_of_union {c₁ c₂ k : Set (Surface P)} (hc : IsProductCurve c)
    (hc₁ : IsProductCurve c₁) (hc₂ : IsProductCurve c₂) (hk : {v | vertex P v ∈ k}.ncard = 1)
    (hun : c₁ ∪ c₂ = c ∪ k) (hin : c₁ ∩ c₂ = k) :
    ∃ u v w, Joins c s(u, v) ∧ Joins c₁ s(u, w) ∧ Joins c₂ s(w, v) := by
  obtain ⟨w, hw⟩ := ncard_eq_one.1 hk
  have hw : ∀ x, vertex P x ∈ k ↔ x = w := fun x => Set.ext_iff.1 hw x
  have hwc : vertex P w ∈ c₁ ∩ c₂ := hin ▸ (hw w).2 rfl
  -- each of the two curves has one more vertex
  have key : ∀ c : Set (Surface P), IsProductCurve c → vertex P w ∈ c → ∃ a ≠ w, Joins c s(a, w) :=
    fun c hc hwc => by
      obtain ⟨a, b, hab, h⟩ := hc.exists_ne_joins
      rcases Sym2.mem_iff.1 ((h w).1 hwc) with rfl | rfl
      · exact ⟨b, hab.symm, Sym2.eq_swap ▸ h⟩
      · exact ⟨a, hab, h⟩
  obtain ⟨a, haw, ha⟩ := key c₁ hc₁ hwc.1
  obtain ⟨b, hbw, hb⟩ := key c₂ hc₂ hwc.2
  have hsub : ∀ x ≠ w, vertex P x ∈ c₁ ∪ c₂ → vertex P x ∈ c :=
    fun x hx h => (hun ▸ h :).resolve_right fun h' => hx ((hw x).1 h')
  have hac := (ha a).2 (Sym2.mem_mk_left _ _)
  have hbc := (hb b).2 (Sym2.mem_mk_left _ _)
  have hab : a ≠ b := by
    rintro rfl
    exact haw ((hw a).1 (hin ▸ ⟨hac, hbc⟩))
  have hV := eq_of_subset_of_ncard_le (s := {a, b}) (t := {v | vertex P v ∈ c})
    (insert_subset (hsub a haw (Or.inl hac)) (singleton_subset_iff.2 (hsub b hbw (Or.inr hbc))))
    (by rw [hc.ncard_eq, ncard_pair hab])
    (finite_of_ncard_ne_zero (by rw [hc.ncard_eq]; exact two_ne_zero))
  exact ⟨a, b, w, fun x => (Set.ext_iff.1 hV.symm x).trans Sym2.mem_iff.symm, ha,
    Sym2.eq_swap ▸ hb⟩

end Joins

section Medial

variable {IdealEdge ShadedFace IdealVertex WhiteFace : Type*} [Finite IdealEdge]
  {Q : CombinatorialMapB IdealEdge ShadedFace IdealVertex WhiteFace}
  {e : Surface (medialMap Q) ≃ₜ Sphere} {D D' : Set Ball} {s : Sym2 IdealVertex}

/-- **Isotopic discs** join the same vertices. -/
theorem joins_of_isIsotopicInto (hD : IsProductCurve (e ⁻¹' rim D))
    (hD' : IsProductCurve (e ⁻¹' rim D'))
    (h : Manifold3.IsIsotopicInto ((fun b => ofSphere (e b)) '' shadedPart (medialMap Q)) D D')
    (h' : Joins (e ⁻¹' rim D') s) : Joins (e ⁻¹' rim D) s := by
  obtain ⟨F, hF, hF0, hFP, hFD⟩ := h
  -- the isotopy on the surface
  choose k hk using fun t => exists_homeomorph_sphere (F t)
  have he : IsEmbedding fun b => ofSphere (e b) := isEmbedding_ofSphere.comp e.isEmbedding
  have hg : ∀ t b, ofSphere (e ((e.trans (k t)).trans e.symm b)) = F t (ofSphere (e b)) :=
    fun t b => by
      rw [← hk]
      exact congrArg ofSphere (e.apply_symm_apply _)
  have hv : ∀ v, (e.trans (k 1)).trans e.symm (vertex (medialMap Q) v) =
      vertex (medialMap Q) v := by
    refine apply_vertex_eq (fun t => (e.trans (k t)).trans e.symm) ?_ ?_ fun t => ?_
    · rw [he.continuous_iff]
      exact (hF.comp (continuous_fst.prodMk (he.continuous.comp continuous_snd))).congr
        fun p => (hg p.1 p.2).symm
    · exact Homeomorph.ext fun b => he.injective ((hg 0 b).trans (by rw [hF0]; rfl))
    · refine he.injective.image_injective ?_
      have := hFP t
      rw [image_image] at this
      exact (image_image _ _ _).trans ((image_congr fun b _ => hg t b).trans this)
  refine hD.joins_of_subset hD' h' fun v hv' => ?_
  have := hg 1 (vertex (medialMap Q) v)
  rw [hv] at this
  exact (congrArg (· ∈ D') this).mpr (hFD (mem_image_of_mem _ hv'))

variable (hne : ∀ d, Q.vert d ≠ Q.vert (Q.flip d))
include hne

/-- **Discs that join the same vertices** are isotopic. -/
theorem isIsotopicInto_of_joins (hD : IsTame D) (hD' : IsTame D')
    (hc : IsProductCurve (e ⁻¹' rim D)) (hc' : IsProductCurve (e ⁻¹' rim D'))
    (h : Joins (e ⁻¹' rim D) s) (h' : Joins (e ⁻¹' rim D') s) :
    Manifold3.IsIsotopicInto ((fun b => ofSphere (e b)) '' shadedPart (medialMap Q)) D D' := by
  obtain ⟨g, hg, hg0, hgP, hgc⟩ := hc.exists_isotopy hne hc' h h'
  have hi : ∀ t s, (e.symm.trans (g t)).trans e '' (e '' s) = e '' (g t '' s) := fun t s => by
    simp only [image_image, Homeomorph.trans_apply, e.symm_apply_apply]
  rw [← image_image]
  refine hD.isIsotopicInto hD' (fun t => (e.symm.trans (g t)).trans e) ?_ ?_ (fun t => ?_) ?_
  · exact e.continuous.comp
      (hg.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  · rw [hg0]
    exact Homeomorph.ext e.apply_symm_apply
  · rw [hi, hgP]
  · rw [← image_preimage_eq (rim D) e.surjective, hi, hgc, image_preimage_eq _ e.surjective]

/-- **Compressions exist**: when the same two shaded faces meet at three vertices, a disc through
two of them compresses at the third one. -/
theorem exists_halfDisc_of_adj (e : Surface (medialMap Q) ≃ₜ Sphere) {u v w : IdealVertex}
    (huv : (discGraph Q).Adj u v) (huw : (discGraph Q).Adj u w) (hwv : (discGraph Q).Adj w v) :
    ∃ (c c₁ c₂ : Set (Surface (medialMap Q))) (K : {z : ℂ // ‖z‖ ≤ 1 ∧ 0 ≤ z.im} → Ball),
      (IsProductCurve c ∧ Joins c s(u, v)) ∧ (IsProductCurve c₁ ∧ Joins c₁ s(u, w)) ∧
      (IsProductCurve c₂ ∧ Joins c₂ s(w, v)) ∧ IsEmbedding K ∧
      (∀ z, K z ∈ cone (e '' c) ↔ z.1.im = 0) ∧ (∀ z, ‖(K z).1‖ = 1 ↔ ‖z.1‖ = 1) ∧
      (range K ∩ range fun d => ofSphere (e (corner (medialMap Q) d))).ncard = 1 ∧
      cone (e '' c₁) ∪ cone (e '' c₂) = cone (e '' c) ∪ range K ∧
      cone (e '' c₁) ∩ cone (e '' c₂) = range K := by
  obtain ⟨c, c₁, c₂, k, a, b, hc, hc₁, hc₂, h, h₁, h₂, hk, hck, hun, hin, hw⟩ :=
    exists_theta hne e huv huw hwv
  obtain ⟨K, hK, hKr, hKD, hKn⟩ := exists_halfDisc (hk.image e.continuous.continuousOn
    e.injective.injOn)
  have hkne : k.Nonempty := ⟨a, hk.left_mem⟩
  refine ⟨c, c₁, c₂, K, ⟨hc, h⟩, ⟨hc₁, h₁⟩, ⟨hc₂, h₂⟩, hK, fun z => ?_, hKn, ?_, ?_, ?_⟩
  · have : cone {e a, e b} = cone (e '' c) ∩ cone (e '' k) := by
      rw [← cone_inter, ← image_inter e.injective, hck, image_pair]
      rw [← image_inter e.injective, hck]
      exact (insert_nonempty _ _).image _
    rw [← hKD, this]
    exact (and_iff_left (hKr ▸ mem_range_self z)).symm
  · rw [hKr, ncard_inter_corners, preimage_cone_image, ncard_eq_one]
    exact ⟨w, Set.ext hw⟩
  · rw [hKr, ← cone_union, ← cone_union, ← image_union, ← image_union, hun]
  · rw [hKr, ← cone_inter, ← image_inter e.injective, hin]
    rw [← image_inter e.injective, hin]
    exact hkne.image _

/-- **Disjoint discs**: the edges of a graph without crossings are joined by discs that meet only in
common vertices. -/
theorem exists_disjoint_discs (e : Surface (medialMap Q) ≃ₜ Sphere) {S : SimpleGraph IdealVertex}
    (hS : S ≤ discGraph Q)
    (hcross : ∀ e i j k, 0 < i → i < j → j < k → k < Function.minimalPeriod Q.rot e →
      S.Adj (Q.edge e) (Q.edge ((Q.rot ^ j) e)) →
        ¬S.Adj (Q.edge ((Q.rot ^ i) e)) (Q.edge ((Q.rot ^ k) e))) :
    ∃ D : S.edgeSet → Set Ball, (∀ s, IsTame (D s) ∧ IsProductCurve (e ⁻¹' rim (D s)) ∧
      Joins (e ⁻¹' rim (D s)) s.1) ∧
        ∀ s t, s ≠ t → D s ∩ D t ⊆ range fun d => ofSphere (e (corner (medialMap Q) d)) := by
  have : Finite IdealVertex := .of_surjective _ Q.edge_surjective
  obtain ⟨c, hc, hcc⟩ := exists_disjoint_curves hne e hS hcross
  obtain ⟨D, hD, hDc, hDD⟩ := exists_isTame_family (fun s => e '' c s)
    (fun s => (hc s).1.isJordanCurve.image_of_injOn e.continuous.continuousOn e.injective.injOn)
    fun s t hst => by
      rw [← image_inter e.injective]
      exact (hcc s t hst).1.image e
  refine ⟨D, fun s => ⟨hD s, ?_⟩, fun s t hst => (hDD s t hst).trans ?_⟩
  · rw [hDc, preimage_image_eq _ e.injective]
    exact hc s
  · rw [← image_inter e.injective]
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    obtain ⟨v, rfl⟩ := (hcc s t hst).2 hb
    exact ⟨_, rfl⟩

end Medial

end FurtherTheory.MapSurface
