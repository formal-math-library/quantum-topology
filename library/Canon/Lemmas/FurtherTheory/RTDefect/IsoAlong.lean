/-
Isomorphisms of decorated bordisms along maps of their ends.
-/
import Canon.Lemmas.DefectTQFT.Bord.Absorb
import Canon.Lemmas.DefectTQFT.Bord.Renaming
import Canon.Lemmas.FurtherTheory.RTDefect.SelfDrawing

/-!
# Isomorphisms along maps of the ends

Two decorated bordisms between different ends are isomorphic along maps of their ends when an
isomorphism of their complexes is these maps on the ends.  Such isomorphisms glue, so a bordism
with ends triangulated otherwise is the old one between the cylinders that change the ends.

## Main definitions and results

* `FurtherTheory.RTDefect.IsoAlong`: isomorphism along maps of the ends.
* `FurtherTheory.RTDefect.IsoAlong.comp`: gluing.
* `FurtherTheory.RTDefect.toHom_change_comp`: changes of the triangulation of an object are
  isomorphisms.
* `FurtherTheory.RTDefect.toHom_comp_change`: they are natural.
-/

open Finset CategoryTheory DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Prebordism

noncomputable section

universe u

namespace FurtherTheory.RTDefect

section General

variable {n c c' c'' : ℕ} {L : Fin (n + 1) → Type u} {R R' : StratifiedComplex L c'}
  {P P₁ P₂ Q Q₁ Q₂ : StratifiedComplex L c} {f g m m' : ℕ → ℕ}

/-- The map `m` names the vertices of `R` in `P`, simplices being simplices. -/
structure Marks (R : StratifiedComplex L c') (P : StratifiedComplex L c) (m : ℕ → ℕ) : Prop where
  injOn : Set.InjOn m R.vertices
  image_mem : ∀ s ∈ R.faces, s.image m ∈ P.faces

/-- A marked point is a point. -/
theorem Marks.exists_point (h : Marks R P m) (x : R.Space) :
    ∃ y : P.Space, y.1 = markPoint m R.vertexFinset x.1 := by
  have hs := x.2.2.2.1
  have hV : R.support x.1 ⊆ R.vertexFinset := filter_subset _ _
  exact ⟨⟨_, markPoint_mem_points (h.image_mem _ hs) (h.injOn.mono fun v hv =>
    mem_vertices_of_mem hs hv) x.2.1 (sum_eq_one R x hV subset_rfl)⟩, funext fun p =>
      sum_subset (filter_subset_filter _ hV) fun v hv hv' => eq_zero_of_support_subset x subset_rfl
        fun hvs => hv' (mem_filter.2 ⟨hvs, (mem_filter.1 hv).2⟩)⟩

/-- The vertices at which a point has a coordinate are marked by vertices. -/
theorem Marks.mem_vertexFinset (h : Marks R P m) (x : R.Space) :
    ∀ v ∈ R.vertexFinset, x.1 v ≠ 0 → m v ∈ P.vertexFinset := fun v _ hv =>
  subset_vertexFinset (h.image_mem _ x.2.2.2.1)
    (mem_image_of_mem m ((ne_zero_iff_mem_support x v).1 hv))

/-- Marking after renaming. -/
theorem Marks.map (h : Marks R P m) (hf : Set.InjOn f P.vertices) :
    Marks R (P.map f) (f ∘ m) where
  injOn := hf.comp h.injOn fun v hv => by
    have := h.image_mem {v} hv
    rwa [image_singleton] at this
  image_mem s hs := (mem_faces_map hf).2 ⟨_, h.image_mem s hs, by rw [image_image]⟩

/-- Marking in a larger complex. -/
theorem Marks.mono (h : Marks R P₁ m) (hs : P₁.faces ⊆ P.faces) : Marks R P m :=
  ⟨h.injOn, fun s hs' => hs (h.image_mem s hs')⟩

/-- The isomorphism `e` carries the points of `R`, marked by `m`, to those of `R'`, marked by
`m'`, as `h` does. -/
def IsAlong (e : Iso P Q) (m m' : ℕ → ℕ) (h : R.Space → R'.Space) : Prop :=
  ∀ (x : R.Space) (y : P.Space), y.1 = markPoint m R.vertexFinset x.1 →
    (e.toHomeomorph y).1 = markPoint m' R'.vertexFinset (h x).1

theorem IsAlong.symm {e : Iso P Q} {h : R.Space ≃ R'.Space} (k : IsAlong e m m' h)
    (hm : Marks R P m) : IsAlong e.symm m' m h.symm := fun x y hy => by
  obtain ⟨z, hz⟩ := hm.exists_point (h.symm x)
  have := k _ z hz
  rw [h.apply_symm_apply, ← hy] at this
  rw [← hz]
  exact congrArg Subtype.val (e.toHomeomorph.symm_apply_eq.2 (Subtype.ext this.symm))

/-- Renamed, an isomorphism is along the same maps. -/
theorem exists_isAlong_map (e : Iso P Q) (hf : Set.InjOn f P.vertices)
    (hg : Set.InjOn g Q.vertices) : ∃ a : Iso (P.map f) (Q.map g),
      ∀ {c' : ℕ} {R R' : StratifiedComplex L c'} {m m' : ℕ → ℕ} {h : R.Space → R'.Space},
        Marks R P m → Marks R' Q m' → IsAlong e m m' h → IsAlong a (f ∘ m) (g ∘ m') h := by
  obtain ⟨i, hi⟩ := exists_iso_map P hf
  obtain ⟨j, hj⟩ := exists_iso_map Q hg
  refine ⟨i.symm.trans (e.trans j), fun {c' R R' m m' h} hm hm' k x y hy => ?_⟩
  obtain ⟨z, hz⟩ := hm.exists_point x
  obtain rfl : i.toHomeomorph z = y := Subtype.ext <| by
    rw [hi, hz, hy]
    exact markPoint_markPoint (hm.mem_vertexFinset x)
  show (j.toHomeomorph (e.toHomeomorph (i.toHomeomorph.symm (i.toHomeomorph z)))).1 = _
  rw [Homeomorph.symm_apply_apply, hj, k x z hz]
  exact markPoint_markPoint (hm'.mem_vertexFinset (h x))

/-- The common points of two complexes that meet along a marked one are marked. -/
theorem exists_markPoint_of_meetAlong (hP : MeetAlong P₁ P₂ R.faces f) (y : P₁.Space)
    (z : P₂.Space) (h : y.1 = z.1) : ∃ x : R.Space, y.1 = markPoint f R.vertexFinset x.1 := by
  have hs : P₁.support y.1 = P₂.support z.1 := Finset.ext fun v => by
    rw [← ne_zero_iff_mem_support y, ← ne_zero_iff_mem_support z, h]
  obtain ⟨t, ht, hts, hinj⟩ := hP.exists_image _ y.2.2.2.1 (hs ▸ z.2.2.2.1)
  obtain ⟨hy, hsum⟩ := eq_markPoint_of_support y (hts ▸ y.2.2.2.1) hts.ge hinj
  obtain ⟨x, -, hx⟩ := exists_point_markPoint ht (fun v => y.2.1 (f v)) hsum
  exact ⟨x, hy.trans (hx f).symm⟩

/-- **Isomorphisms of two parts glue** when they are along one map of the common part. -/
theorem exists_isAlong_union (hP : MeetAlong P₁ P₂ R.faces f) (hQ : MeetAlong Q₁ Q₂ R'.faces g)
    (hf₁ : Marks R P₁ f) (hf₂ : Marks R P₂ f) (e₁ : Iso P₁ Q₁) (e₂ : Iso P₂ Q₂)
    {h : R.Space ≃ R'.Space} (k₁ : IsAlong e₁ f g h) (k₂ : IsAlong e₂ f g h) :
    ∃ e : Iso (P₁.union P₂) (Q₁.union Q₂),
      ∀ {c' : ℕ} {S S' : StratifiedComplex L c'} {m m' : ℕ → ℕ} {k : S.Space → S'.Space},
        Marks S P₁ m ∧ IsAlong e₁ m m' k ∨ Marks S P₂ m ∧ IsAlong e₂ m m' k →
          IsAlong e m m' k := by
  have agree : ∀ {R R' : StratifiedComplex L c'} {P₁ P₂ Q₁ Q₂ : StratifiedComplex L c}
      {f g : ℕ → ℕ} {h : R.Space ≃ R'.Space} {e₁ : Iso P₁ Q₁} {e₂ : Iso P₂ Q₂},
      MeetAlong P₁ P₂ R.faces f → IsAlong e₁ f g h → IsAlong e₂ f g h → ∀ y z, y.1 = z.1 →
        (e₁.toHomeomorph y).1 = (e₂.toHomeomorph z).1 := fun hP k₁ k₂ y z hyz => by
    obtain ⟨x, hx⟩ := exists_markPoint_of_meetAlong hP y z hyz
    rw [k₁ x y hx, k₂ x z (hyz.symm.trans hx)]
  have hp₁ := Sub.union_left P₁ P₂
  have hp₂ := Sub.union_right hP.label_eq hP.orient_eq
  obtain ⟨e, he₁, he₂⟩ := exists_iso_of_cover hp₁ hp₂ (Sub.union_left Q₁ Q₂)
    (Sub.union_right hQ.label_eq hQ.orient_eq) e₁ e₂ (faces_union _ _).subset
    (faces_union _ _).subset (agree hP k₁ k₂) (agree hQ (k₁.symm hf₁) (k₂.symm hf₂))
  refine ⟨e, fun {c' S S' m m' k} hk x y hy => ?_⟩
  rcases hk with ⟨hm, hk⟩ | ⟨hm, hk⟩ <;> obtain ⟨z, hz⟩ := hm.exists_point x
  · obtain rfl : hp₁.point z = y := Subtype.ext (hz.trans hy.symm)
    exact (congrArg Subtype.val (he₁ z)).trans (hk x z hz)
  · obtain rfl : hp₂.point z = y := Subtype.ext (hz.trans hy.symm)
    exact (congrArg Subtype.val (he₂ z)).trans (hk x z hz)

end General

variable {n : ℕ} {D : DefectTQFT.DefectData.{u} n} {M N K M' N' K' M'' N'' : DefectObj D}

theorem marks_in {W : Prebordism M N} (hW : W.HasEnds) : Marks M.complex W.complex W.inMap :=
  ⟨hW.injOn_in, fun _ hs => image_in_mem_faces hW hs⟩

theorem marks_out {W : Prebordism M N} (hW : W.HasEnds) : Marks N.complex W.complex W.outMap :=
  ⟨hW.injOn_out, fun _ hs => image_out_mem_faces hW hs⟩

/-- The bordisms `W` and `W'` are isomorphic by a map that is `f` on the incoming and `g` on the
outgoing end. -/
def IsoAlong (W : Prebordism M K) (W' : Prebordism M' K') (f : M.complex.Space → M'.complex.Space)
    (g : K.complex.Space → K'.complex.Space) : Prop :=
  ∃ e : Iso W.complex W'.complex, IsAlong e W.inMap W'.inMap f ∧ IsAlong e W.outMap W'.outMap g

namespace IsoAlong

variable {W : Prebordism M N} {W' : Prebordism M' N'} {V : Prebordism N K} {V' : Prebordism N' K'}
  {f : M.complex.Space → M'.complex.Space} {g : N.complex.Space → N'.complex.Space}
  {k : K.complex.Space → K'.complex.Space}

theorem trans {W'' : Prebordism M'' N''} {f' : M'.complex.Space → M''.complex.Space}
    {g' : N'.complex.Space → N''.complex.Space} (h : IsoAlong W W' f g)
    (h' : IsoAlong W' W'' f' g') : IsoAlong W W'' (f' ∘ f) (g' ∘ g) := by
  obtain ⟨e, hi, ho⟩ := h
  obtain ⟨e', hi', ho'⟩ := h'
  exact ⟨e.trans e', fun x y hy => hi' _ _ (hi x y hy), fun x y hy => ho' _ _ (ho x y hy)⟩

theorem symm (hW : W.HasEnds) {f : M.complex.Space ≃ M'.complex.Space}
    {g : N.complex.Space ≃ N'.complex.Space} (h : IsoAlong W W' f g) :
    IsoAlong W' W f.symm g.symm := by
  obtain ⟨e, hi, ho⟩ := h
  exact ⟨e.symm, hi.symm (marks_in hW), ho.symm (marks_out hW)⟩

/-- Bordisms isomorphic relative to their ends are isomorphic along the identities. -/
theorem of_isoRelEnds {W W' : Prebordism M N} (h : W.IsoRelEnds W') : IsoAlong W W' id id := by
  have key : ∀ {R : StratifiedComplex D.Label 1} {e : Iso W.complex W'.complex} {m m' : ℕ → ℕ},
      e.Fixes R.faces m m' → IsAlong (R := R) (R' := R) e m m' id := fun {R e m m'} he x y hy => by
    have hV : R.support x.1 ⊆ R.vertexFinset := filter_subset _ _
    have hm : ∀ m : ℕ → ℕ, markPoint m R.vertexFinset x.1 = markPoint m (R.support x.1) x.1 :=
      fun m => funext fun p => (sum_subset (filter_subset_filter _ hV) fun v hv hv' =>
        eq_zero_of_support_subset x subset_rfl fun hvs =>
          hv' (mem_filter.2 ⟨hvs, (mem_filter.1 hv).2⟩)).symm
    obtain ⟨z, hz, hz'⟩ := he _ x.2.2.2.1 x.1 x.2.1 (sum_eq_one R x hV subset_rfl)
    rw [show y = z from Subtype.ext (hy.trans ((hm m).trans hz.symm)), hz', id, hm]
  obtain ⟨e, hi, ho⟩ := h
  exact ⟨e, key hi, key ho⟩

/-- Bordisms isomorphic along the identities are isomorphic relative to their ends. -/
theorem isoRelEnds {W W' : Prebordism M N} (hW : W.HasEnds) (h : IsoAlong W W' id id) :
    W.IsoRelEnds W' := by
  have key : ∀ {R : StratifiedComplex D.Label 1} {e : Iso W.complex W'.complex} {m m' : ℕ → ℕ},
      Marks R W.complex m → IsAlong (R := R) (R' := R) e m m' id → e.Fixes R.faces m m' :=
    fun {R e m m'} hm he s hs w h0 h1 => by
      obtain ⟨x, -, hx⟩ := exists_point_markPoint hs h0 h1
      obtain ⟨y, hy⟩ := hm.exists_point x
      exact ⟨y, hy.trans (hx m), (he x y hy).trans (hx m')⟩
  obtain ⟨e, hi, ho⟩ := h
  exact ⟨e, key (marks_in hW) hi, key (marks_out hW) ho⟩

/-- Isomorphic objects have isomorphic cylinders. -/
theorem cylinder (g : Iso N.complex N'.complex) :
    IsoAlong (cylinder N) (cylinder N') g.toHomeomorph g.toHomeomorph := by
  obtain ⟨Φ, hΦ⟩ := exists_iso_prism g
  have key : ∀ j ≤ 2, Marks N'.complex (prism N'.complex) (3 * · + j) →
      IsAlong (R := N.complex) (R' := N'.complex) Φ (3 * · + j) (3 * · + j) g.toHomeomorph :=
    fun j hj hm x y hy => by
      obtain ⟨z, hz⟩ := hm.exists_point (g.toHomeomorph x)
      rw [hΦ j hj x y z hy hz, hz]
  exact ⟨Φ, key 0 (by omega) (marks_in (hasEnds_cylinder N')),
    key 2 le_rfl (marks_out (hasEnds_cylinder N'))⟩

/-- **Isomorphisms glue** when they are one isomorphism on the common end. -/
theorem comp (hW : W.HasEnds) (hV : V.HasEnds) (hW' : W'.HasEnds) (hV' : V'.HasEnds)
    {g : Iso N.complex N'.complex} (h : IsoAlong W W' f g.toHomeomorph)
    (h' : IsoAlong V V' g.toHomeomorph k) : IsoAlong (W.comp V) (W'.comp V') f k := by
  obtain ⟨e, hi, ho⟩ := h
  obtain ⟨e', hi', ho'⟩ := h'
  obtain ⟨Φ, hΦi, hΦo⟩ := cylinder g
  have hN := hasEnds_cylinder N
  have hN' := hasEnds_cylinder N'
  have hlow : ∀ {M N K : DefectObj D} (W : Prebordism M N) (V : Prebordism N K),
      collarMap W V ∘ (3 * ·) = (3 * ·) ∘ W.outMap := fun W V => funext fun v => by
    show collarMap W V (3 * v) = _
    rw [collarMap_low _ _ (by omega), show 3 * v / 3 = v by omega]
    rfl
  have hhigh : ∀ {M N K : DefectObj D} (W : Prebordism M N) (V : Prebordism N K),
      collarMap W V ∘ (3 * · + 2) = (3 * · + 2) ∘ V.inMap := fun W V => funext fun v => by
    show collarMap W V (3 * v + 2) = _
    rw [collarMap_high _ _ (by omega), show (3 * v + 2) / 3 = v by omega]
    rfl
  obtain ⟨a, ha⟩ := exists_isAlong_map e (injOn_three _) (injOn_three _)
  obtain ⟨b, hb⟩ := exists_isAlong_map e' (injOn_three_add_two _) (injOn_three_add_two _)
  obtain ⟨m, hm⟩ := exists_isAlong_map Φ (injOn_collarMap hW hV) (injOn_collarMap hW' hV')
  have hml := hm (marks_in hN) (marks_in hN') hΦi
  have hmh := hm (marks_out hN) (marks_out hN') hΦo
  have hcl := (marks_in hN).map (injOn_collarMap hW hV)
  have hch := (marks_out hN).map (injOn_collarMap hW hV)
  simp only [Prebordism.cylinder, inMap_mk, outMap_mk, hlow, hhigh] at hml hmh hcl hch
  obtain ⟨u, hu⟩ := exists_isAlong_union (h := g.toHomeomorph.toEquiv) (meet_left hW hV)
    (meet_left hW' hV') ((marks_out hW).map (injOn_three _)) hcl a m
    (ha (marks_out hW) (marks_out hW') ho) hml
  obtain ⟨w, hw⟩ := exists_isAlong_union (h := g.toHomeomorph.toEquiv) (meet_right hW hV)
    (meet_right hW' hV') (hch.mono (by rw [faces_union]; exact Set.subset_union_right))
    ((marks_in hV).map (injOn_three_add_two _)) u b (hu (.inr ⟨hch, hmh⟩))
    (hb (marks_in hV) (marks_in hV') hi')
  have hin := (marks_in hW).map (injOn_three _)
  exact ⟨w, hw (.inl ⟨hin.mono (by rw [faces_union]; exact Set.subset_union_left),
      hu (.inl ⟨hin, ha (marks_in hW) (marks_in hW') hi⟩)⟩),
    hw (.inr ⟨(marks_out hV).map (injOn_three_add_two _), hb (marks_out hV) (marks_out hV') ho'⟩)⟩

end IsoAlong

/-- Bordisms isomorphic along the identities represent one morphism. -/
theorem IsoAlong.toHom_eq {W W' : DefectBordism N K}
    (h : IsoAlong W.toPrebordism W'.toPrebordism id id) : W.toHom = W'.toHom :=
  DefectBordism.toHom_eq_of_isoRelEnds (h.isoRelEnds W.hasEnds)

/-- **Changes of triangulation are invertible**: cylinders with one end triangulated otherwise,
once at the bottom and once at the top, are inverse to each other. -/
theorem toHom_change_comp {U : DefectBordism N' N} {V : DefectBordism N N'}
    (e : Iso N'.complex N.complex)
    (h : IsoAlong U.toPrebordism (cylinder N) e.toHomeomorph id)
    (h' : IsoAlong V.toPrebordism (cylinder N) id e.toHomeomorph) :
    U.toHom ≫ V.toHom = 𝟙 N' ∧ V.toHom ≫ U.toHom = 𝟙 N := by
  have hU := U.hasEnds
  have hV := V.hasEnds
  have hN := hasEnds_cylinder N
  have hc := IsoAlong.of_isoRelEnds (isoRelEnds_cylinder_comp_cylinder N)
  let E := e.toHomeomorph.toEquiv
  have : IsoAlong (U.comp V).toPrebordism (DefectBordism.cylinder N').toPrebordism
      (E.symm ∘ E) (E.symm ∘ E) :=
    ((IsoAlong.comp hU hV hN hN (g := .refl _) h h').trans hc).trans
      (IsoAlong.symm (hasEnds_cylinder N') (f := E) (g := E) (IsoAlong.cylinder e))
  rw [Equiv.symm_comp_self] at this
  exact ⟨this.toHom_eq, IsoAlong.toHom_eq (W := V.comp U) (W' := DefectBordism.cylinder N)
    ((IsoAlong.comp hV hU hN hN (g := e) h' h).trans hc)⟩

/-- **Changing the triangulation of the ends is natural**: a bordism with ends triangulated
otherwise is the old one up to the cylinders that change the ends. -/
theorem toHom_comp_change {W : DefectBordism N K} {W' : DefectBordism N' K'}
    {U : DefectBordism N' N} {V : DefectBordism K' K} (e : N'.complex.Space ≃ N.complex.Space)
    (f : Iso K'.complex K.complex)
    (h : IsoAlong W'.toPrebordism W.toPrebordism e f.toHomeomorph)
    (hUN : IsoAlong U.toPrebordism (cylinder N) e id)
    (hVK : IsoAlong V.toPrebordism (cylinder K) f.toHomeomorph id) :
    U.toHom ≫ W.toHom = W'.toHom ≫ V.toHom := by
  have hU := U.hasEnds
  have hV := V.hasEnds
  have hW := W.hasEnds
  have hW' := W'.hasEnds
  have h₁ : IsoAlong (U.toPrebordism.comp W.toPrebordism) W.toPrebordism e (Equiv.refl _) :=
    (IsoAlong.comp hU hW (hasEnds_cylinder N) hW (g := .refl _) hUN
      (.of_isoRelEnds (.refl hW))).trans (.of_isoRelEnds (isoRelEnds_cylinder_comp hW W.cone_in))
  have h₂ : IsoAlong (W'.toPrebordism.comp V.toPrebordism) W.toPrebordism e (Equiv.refl _) :=
    (IsoAlong.comp hW' hV hW (hasEnds_cylinder K) h hVK).trans
      (.of_isoRelEnds (isoRelEnds_comp_cylinder hW W.cone_out))
  have := h₁.trans (h₂.symm (hW'.comp hV))
  rw [Equiv.symm_comp_self, Equiv.symm_comp_self] at this
  exact IsoAlong.toHom_eq (W := U.comp W) (W' := W'.comp V) this

end FurtherTheory.RTDefect

end
