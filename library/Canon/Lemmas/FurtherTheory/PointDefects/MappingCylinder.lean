import Canon.Lemmas.DefectTQFT.Bord.IsoCofaces
import Canon.Lemmas.FurtherTheory.PointDefects.Invariance
import Canon.Lemmas.FurtherTheory.RTDefect.ChangeOfEnd

/-!
# Mapping cylinders

An isomorphism of the complexes of two objects, which need not map simplices to simplices, gives a
bordism: the cylinder whose one end is read through it.  Its class is an isomorphism in the category
of bordisms, functorial, natural and compatible with disjoint unions.

## Main definitions and results

* `FurtherTheory.PointDefects.exists_mapCylinder`: the bordism.
* `FurtherTheory.PointDefects.isoHom e`: its class, which for renamings of the vertices is
  `DefectObj.renameHom`.
* `FurtherTheory.PointDefects.isoHom_comp_toHom`: naturality.
* `FurtherTheory.PointDefects.isoHom_tensor`: the class of a disjoint union of isomorphisms.
-/

open CategoryTheory DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Prebordism
  FurtherTheory.RTDefect

noncomputable section

universe u

namespace FurtherTheory.PointDefects

section Charts

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {R P : StratifiedComplex L c} {g : ℕ → ℕ → ℝ}
  {C : R.Space ≃ₜ P.Space}

/-- A chart that is linear on simplices is an isomorphism. -/
theorem exists_iso_of_isLinearChart (H : IsLinearChart R P g C) :
    ∃ E : Iso R P, ∀ x, E.toHomeomorph x = C x := by
  let std : ℕ → ℕ → ℝ := fun k => Pi.single k 1
  have hinj : Function.Injective (evalAt R g) := fun x y hxy =>
    C.injective (Subtype.ext (by rw [H.eval, H.eval, hxy]))
  have hstd : Function.Injective (evalAt P std) := fun x y hxy =>
    Subtype.ext ((evalAt_single x).symm.trans (hxy.trans (evalAt_single y)))
  refine ⟨isoOfEmbeddings R P g std hinj hstd (Set.Subset.antisymm
      (Set.range_subset_iff.2 fun x => ⟨C x, by rw [evalAt_single, H.eval]⟩)
      (Set.range_subset_iff.2 fun z => ⟨C.symm z, by
        rw [evalAt_single, ← H.eval, C.apply_symm_apply]⟩))
    (fun x z hxz => by
      rw [evalAt_single] at hxz
      rw [show z = C x from Subtype.ext (hxz.symm.trans (H.eval x).symm), H.labelAt_eq])
    (fun s t k hs ht M hsT htT hM _ hMs => by
      obtain ⟨hsupp, hdet⟩ := of_single_eq_sum ht hM hMs
      have hne : frameDet t ht (fun j => g (s.orderEmbOfFin hs j)) ≠ 0 := fun h0 => by
        simp [h0] at hdet
      calc (0 : ℝ) < _ := mul_pos (H.orient_pos s t k hs ht hsT htT hsupp hne) (mul_self_pos.2 hM)
        _ = ((R.orient s : ℤ) : ℝ) * ((P.orient t : ℤ) : ℝ) * M.det *
            (M.det * frameDet t ht fun j => g (s.orderEmbOfFin hs j)) := by ring
        _ = _ := by rw [hdet, mul_one]), fun x => Subtype.ext ?_⟩
  rw [H.eval]
  exact (evalAt_single _).symm.trans (evalAt_isoOfEmbeddings R P g std hinj hstd _ _ _ x)

end Charts

variable {n : ℕ} {D : DefectTQFT.DefectData.{u} n} {M N K M' N' K' : DefectObj D}

/-- A complex isomorphic to an object is an object. -/
theorem isModelled_of_iso {R : StratifiedComplex D.Label 1} (e : Iso R M.complex) :
    ∀ v ∈ R.vertices, IsModelledAt D.adjacency R v := fun v hv => by
  let x : R.Space := ⟨_, single_mem_points hv⟩
  obtain ⟨a, ha⟩ := nonempty_of_mem_faces (e.toHomeomorph x).2.2.2.1
  exact isModelledAt_of_iso e (M.isModelled a (mem_vertices_of_mem (e.toHomeomorph x).2.2.2.1 ha)) x
    rfl (((e.toHomeomorph x).2.1 a).lt_of_ne' ((ne_zero_iff_mem_support _ a).2 ha))

/-- **The mapping cylinder.**  The cylinder on `N` is a bordism from `M` when its incoming end is
read through an isomorphism from `M`. -/
theorem exists_mapCylinder (e : Iso M.complex N.complex) :
    ∃ U : DefectBordism M N, IsoAlong U.toPrebordism (cylinder N) e.toHomeomorph id := by
  obtain ⟨R, g, g', C, hC, hC'⟩ := e.exists_linearCharts
  obtain ⟨E, hE⟩ := exists_iso_of_isLinearChart hC
  obtain ⟨E', hE'⟩ := exists_iso_of_isLinearChart hC'
  let X : DefectObj D := ⟨R, isModelled_of_iso E⟩
  obtain ⟨U, -, a, -, hai, hao⟩ := exists_changeOut (N := M) (N' := X) E fun x => by
    rw [hE, hC.eval]
  obtain ⟨V, -, b, -, hbi, hbo⟩ := exists_changeIn (N := N) (N' := X) E' fun x => by
    rw [hE', hC'.eval]
  have hU : IsoAlong U.toPrebordism (cylinder N) (e.toHomeomorph ∘ id)
      (e.toHomeomorph ∘ E.toHomeomorph) := IsoAlong.trans ⟨a, hai, hao⟩ (IsoAlong.cylinder e)
  have hV : IsoAlong V.toPrebordism (cylinder N) E'.toHomeomorph id := ⟨b, hbi, hbo⟩
  have h : (e.toHomeomorph ∘ E.toHomeomorph : R.Space → N.complex.Space) = E'.toHomeomorph :=
    funext fun x => by rw [hE', Function.comp_apply, hE]; rfl
  rw [h] at hU
  exact ⟨U.comp V, (IsoAlong.comp U.hasEnds V.hasEnds (hasEnds_cylinder N) (hasEnds_cylinder N) hU
    hV).trans (IsoAlong.of_isoRelEnds (isoRelEnds_cylinder_comp_cylinder N))⟩

/-- The morphism of an isomorphism of objects: the class of its mapping cylinder. -/
def isoHom (e : Iso M.complex N.complex) : M ⟶ N :=
  (exists_mapCylinder e).choose.toHom

/-- Every bordism that is the cylinder on `N` read through `e` represents the morphism of `e`. -/
theorem toHom_eq_isoHom {U : DefectBordism M N} {e : Iso M.complex N.complex}
    (h : IsoAlong U.toPrebordism (cylinder N) e.toHomeomorph id) : U.toHom = isoHom e := by
  have h' := IsoAlong.symm (exists_mapCylinder e).choose.hasEnds (f := e.toHomeomorph.toEquiv)
    (g := Equiv.refl _) (exists_mapCylinder e).choose_spec
  have := h.trans h'
  rw [show (e.toHomeomorph.toEquiv.symm : N.complex.Space → M.complex.Space) ∘ e.toHomeomorph = id
    from Equiv.symm_comp_self _] at this
  exact this.toHom_eq

/-- Isomorphisms with the same map have the same morphism. -/
theorem isoHom_congr {e e' : Iso M.complex N.complex}
    (h : (e.toHomeomorph : M.complex.Space → N.complex.Space) = e'.toHomeomorph) :
    isoHom e = isoHom e' :=
  toHom_eq_isoHom (h ▸ (exists_mapCylinder e).choose_spec)

/-- The identity has the identity. -/
theorem isoHom_refl : isoHom (.refl M.complex) = 𝟙 M :=
  (toHom_eq_isoHom (U := .cylinder M) (e := .refl _)
    (.of_isoRelEnds (.refl (hasEnds_cylinder M)))).symm

/-- The morphism of a composite. -/
theorem isoHom_trans (e : Iso M.complex N.complex) (f : Iso N.complex K.complex) :
    isoHom (e.trans f) = isoHom e ≫ isoHom f := by
  have hU := (exists_mapCylinder e).choose_spec.trans (IsoAlong.cylinder f)
  have hV := (exists_mapCylinder f).choose_spec
  exact (toHom_eq_isoHom (U := .comp _ _) (e := e.trans f) ((IsoAlong.comp
    (exists_mapCylinder e).choose.hasEnds
    (exists_mapCylinder f).choose.hasEnds (hasEnds_cylinder K) (hasEnds_cylinder K) hU hV).trans
    (.of_isoRelEnds (isoRelEnds_cylinder_comp_cylinder K)))).symm

/-- An isomorphism of complexes gives one of objects. -/
@[simps]
def isoOfIso (e : Iso M.complex N.complex) : M ≅ N where
  hom := isoHom e
  inv := isoHom e.symm
  hom_inv_id := by
    rw [← isoHom_trans, ← isoHom_refl]
    exact isoHom_congr (funext e.toHomeomorph.symm_apply_apply)
  inv_hom_id := by
    rw [← isoHom_trans, ← isoHom_refl]
    exact isoHom_congr (funext e.toHomeomorph.apply_symm_apply)

/-- **Naturality.**  If two bordisms are isomorphic by a map that is `e` on the incoming and `f` on
the outgoing end, they differ by the morphisms of `e` and `f`. -/
theorem isoHom_comp_toHom {W : DefectBordism N K} {W' : DefectBordism N' K'}
    {e : Iso N'.complex N.complex} {f : Iso K'.complex K.complex}
    (h : IsoAlong W'.toPrebordism W.toPrebordism e.toHomeomorph f.toHomeomorph) :
    isoHom e ≫ W.toHom = W'.toHom ≫ isoHom f :=
  toHom_comp_change e.toHomeomorph.toEquiv f h (exists_mapCylinder e).choose_spec
    (exists_mapCylinder f).choose_spec

/-- Renaming the vertices is the morphism of the isomorphism that renames them. -/
theorem renameHom_eq_isoHom {f : ℕ → ℕ} (hf : Set.InjOn f M.complex.vertices)
    (hN : N.complex = M.complex.map f) {e : Iso M.complex N.complex}
    (he : ∀ x, (e.toHomeomorph x).1 = markPoint f M.complex.vertexFinset x.1) :
    DefectObj.renameHom f hf hN = isoHom e := by
  obtain ⟨Φ, hi, ho⟩ := IsoAlong.cylinder e
  refine toHom_eq_isoHom (U := .renumber f hf hN) ⟨Φ, hi, fun x y hy => ?_⟩
  obtain ⟨z, rfl⟩ := e.toHomeomorph.surjective x
  refine ho z y (hy.trans ?_)
  rw [he]
  refine (markPoint_markPoint fun v _ hv => ?_).trans
    (markPoint_congr (fun v hv => ?_) _)
  · have := subset_vertexFinset ((mem_faces_map hf).2 ⟨_, z.2.2.2.1, rfl⟩)
      (Finset.mem_image_of_mem f ((ne_zero_iff_mem_support z v).1 hv))
    rwa [← hN] at this
  · show 3 * Function.invFunOn f M.complex.vertices (f v) + 2 = 3 * v + 2
    rw [hf.leftInvOn_invFunOn (mem_vertexFinset.1 hv)]

/-- The map `p` of disjoint unions is `f` on the first summands and `f'` on the second ones. -/
structure IsSum (f : M.complex.Space → N.complex.Space) (f' : M'.complex.Space → N'.complex.Space)
    (p : (M.tensor M').complex.Space → (N.tensor N').complex.Space) : Prop where
  left : ∀ x y, y.1 = markPoint (2 * ·) M.complex.vertexFinset x.1 →
    (p y).1 = markPoint (2 * ·) N.complex.vertexFinset (f x).1
  right : ∀ x y, y.1 = markPoint (2 * · + 1) M'.complex.vertexFinset x.1 →
    (p y).1 = markPoint (2 * · + 1) N'.complex.vertexFinset (f' x).1

/-- A point of a disjoint union lies in one of the summands. -/
theorem exists_point_tensor (y : (M.tensor M').complex.Space) :
    (∃ x : M.complex.Space, y.1 = markPoint (2 * ·) M.complex.vertexFinset x.1) ∨
      ∃ x : M'.complex.Space, y.1 = markPoint (2 * · + 1) M'.complex.vertexFinset x.1 := by
  have key : ∀ {R : StratifiedComplex D.Label 1} {f : ℕ → ℕ}, Set.InjOn f R.vertices →
      (M.tensor M').complex.support y.1 ∈ (R.map f).faces →
      ∃ x : R.Space, y.1 = markPoint f R.vertexFinset x.1 := fun {R f} hf hs => by
    obtain ⟨t, ht, hts⟩ := (mem_faces_map hf).1 hs
    obtain ⟨hy, hsum⟩ := eq_markPoint_of_support y (hts ▸ y.2.2.2.1) hts.ge
      (hf.mono fun v hv => mem_vertices_of_mem ht hv)
    obtain ⟨x, -, hx⟩ := exists_point_markPoint ht (fun v => y.2.1 (f v)) hsum
    exact ⟨x, hy.trans (hx f).symm⟩
  exact ((faces_union _ _).subset y.2.2.2.1).imp (key (injOn_two_mul _))
    (key (injOn_two_mul_add_one _))

theorem marks_left : Marks M.complex (M.tensor M').complex (2 * ·) where
  injOn := injOn_two_mul _
  image_mem s hs := (faces_union _ _).superset (.inl ((mem_faces_map (injOn_two_mul _)).2
    ⟨s, hs, rfl⟩))

theorem marks_right : Marks M'.complex (M.tensor M').complex (2 * · + 1) where
  injOn := injOn_two_mul_add_one _
  image_mem s hs := (faces_union _ _).superset (.inr ((mem_faces_map (injOn_two_mul_add_one _)).2
    ⟨s, hs, rfl⟩))

/-- Isomorphisms of two complexes give one of their disjoint unions. -/
theorem exists_isAlong_disjointUnion {c : ℕ} {P Q P₁ Q₁ : StratifiedComplex D.Label c}
    (a : Iso P P₁) (b : Iso Q Q₁) :
    ∃ u : Iso ((P.map (2 * ·)).union (Q.map (2 * · + 1)))
        ((P₁.map (2 * ·)).union (Q₁.map (2 * · + 1))),
      ∀ {c' : ℕ} {R R' : StratifiedComplex D.Label c'} {m m' : ℕ → ℕ} {h : R.Space → R'.Space},
        (Marks R P m → Marks R' P₁ m' → IsAlong a m m' h →
          IsAlong u ((2 * ·) ∘ m) ((2 * ·) ∘ m') h) ∧
        (Marks R Q m → Marks R' Q₁ m' → IsAlong b m m' h →
          IsAlong u ((2 * · + 1) ∘ m) ((2 * · + 1) ∘ m') h) := by
  obtain ⟨a', ha⟩ := exists_isAlong_map a (injOn_two_mul _) (injOn_two_mul _)
  obtain ⟨b', hb⟩ := exists_isAlong_map b (injOn_two_mul_add_one _) (injOn_two_mul_add_one _)
  have h0 : ∀ s, s ∉ (StratifiedComplex.empty D.Label c).faces := fun s => Bool.false_ne_true
  have hm : ∀ P : StratifiedComplex D.Label c, Marks (StratifiedComplex.empty D.Label c) P id :=
    fun P => ⟨Set.injOn_id _, fun s hs => absurd hs (h0 s)⟩
  obtain ⟨u, hu⟩ := exists_isAlong_union (R := StratifiedComplex.empty D.Label c)
    (R' := StratifiedComplex.empty D.Label c) (f := id) (g := id) (h := Equiv.refl _)
    (MeetAlong.of_disjoint (disjoint_map_two _ _)) (MeetAlong.of_disjoint (disjoint_map_two _ _))
    (hm _) (hm _) a' b' (fun x => absurd x.2.2.2.1 (h0 _)) fun x => absurd x.2.2.2.1 (h0 _)
  exact ⟨u, ⟨fun hR hR' h => hu (.inl ⟨hR.map (injOn_two_mul _), ha hR hR' h⟩),
    fun hR hR' h => hu (.inr ⟨hR.map (injOn_two_mul_add_one _), hb hR hR' h⟩)⟩⟩

/-- **Disjoint unions** of isomorphic bordisms are isomorphic. -/
theorem isoAlong_tensor {M₁ M₁' N₁ N₁' : DefectObj D} {W : Prebordism M N} {V : Prebordism M' N'}
    {W₁ : Prebordism M₁ N₁} {V₁ : Prebordism M₁' N₁'} (hW : W.HasEnds) (hV : V.HasEnds)
    (hW₁ : W₁.HasEnds) (hV₁ : V₁.HasEnds) {f : M.complex.Space → M₁.complex.Space}
    {g : N.complex.Space → N₁.complex.Space} {f' : M'.complex.Space → M₁'.complex.Space}
    {g' : N'.complex.Space → N₁'.complex.Space}
    {p : (M.tensor M').complex.Space → (M₁.tensor M₁').complex.Space}
    {q : (N.tensor N').complex.Space → (N₁.tensor N₁').complex.Space}
    (h : IsoAlong W W₁ f g) (h' : IsoAlong V V₁ f' g') (hp : IsSum f f' p) (hq : IsSum g g' q) :
    IsoAlong (W.tensor V) (W₁.tensor V₁) p q := by
  obtain ⟨a, hi, ho⟩ := h
  obtain ⟨b, hi', ho'⟩ := h'
  obtain ⟨u, hu⟩ := exists_isAlong_disjointUnion a b
  have key : ∀ {X Y X₁ Y₁ : DefectObj D} {m m' m₁ m₁' : ℕ → ℕ}
      {f : X.complex.Space → X₁.complex.Space} {f' : Y.complex.Space → Y₁.complex.Space}
      {p : (X.tensor Y).complex.Space → (X₁.tensor Y₁).complex.Space},
      IsAlong u ((2 * ·) ∘ m) ((2 * ·) ∘ m₁) f →
      IsAlong u ((2 * · + 1) ∘ m') ((2 * · + 1) ∘ m₁') f' → IsSum f f' p →
      IsAlong u (pairMap m m') (pairMap m₁ m₁') p := by
    intro X Y X₁ Y₁ m m' m₁ m₁' f f' p h h' hp x y hy
    rcases exists_point_tensor x with ⟨z, hz⟩ | ⟨z, hz⟩
    · rw [hz, markPoint_markPoint (marks_left.mem_vertexFinset z)] at hy
      rw [hp.left z x hz, markPoint_markPoint (marks_left.mem_vertexFinset (f z)),
        show pairMap m₁ m₁' ∘ (2 * ·) = (2 * ·) ∘ m₁ from funext (pairMap_two_mul m₁ m₁')]
      exact h z y (hy.trans (by
        rw [show pairMap m m' ∘ (2 * ·) = (2 * ·) ∘ m from funext (pairMap_two_mul m m')]))
    · rw [hz, markPoint_markPoint (marks_right.mem_vertexFinset z)] at hy
      rw [hp.right z x hz, markPoint_markPoint (marks_right.mem_vertexFinset (f' z)),
        show pairMap m₁ m₁' ∘ (2 * · + 1) = (2 * · + 1) ∘ m₁' from
          funext (pairMap_two_mul_add_one m₁ m₁')]
      exact h' z y (hy.trans (by
        rw [show pairMap m m' ∘ (2 * · + 1) = (2 * · + 1) ∘ m' from
          funext (pairMap_two_mul_add_one m m')]))
  exact ⟨u, key (hu.1 (marks_in hW) (marks_in hW₁) hi) (hu.2 (marks_in hV) (marks_in hV₁) hi') hp,
    key (hu.1 (marks_out hW) (marks_out hW₁) ho) (hu.2 (marks_out hV) (marks_out hV₁) ho') hq⟩

/-- Isomorphisms of the summands give one of the disjoint unions. -/
theorem exists_iso_tensor (e : Iso M.complex N.complex) (e' : Iso M'.complex N'.complex) :
    ∃ t : Iso (M.tensor M').complex (N.tensor N').complex,
      IsSum e.toHomeomorph e'.toHomeomorph t.toHomeomorph := by
  obtain ⟨u, hu⟩ := exists_isAlong_disjointUnion e e'
  have hm : ∀ M : DefectObj D, Marks M.complex M.complex id := fun M =>
    ⟨Set.injOn_id _, fun s hs => by rwa [Finset.image_id]⟩
  have hid : ∀ {M : DefectObj D} (x : M.complex.Space),
      markPoint id M.complex.vertexFinset x.1 = x.1 := fun x => (markPoint_id _ _).trans
    (funext fun v => ite_eq_left_iff.2 fun h => (x.2.2.1 v h).symm)
  have h : ∀ {M N : DefectObj D} (e : Iso M.complex N.complex),
      IsAlong (R := M.complex) (R' := N.complex) e id id e.toHomeomorph := fun e x y hy => by
    rw [hid] at hy ⊢
    rw [Subtype.ext hy]
  exact ⟨u, hu.1 (hm M) (hm N) (h e), hu.2 (hm M') (hm N') (h e')⟩

/-- The morphism of the disjoint union of two isomorphisms. -/
theorem isoHom_tensor {e : Iso M.complex N.complex} {e' : Iso M'.complex N'.complex}
    {t : Iso (M.tensor M').complex (N.tensor N').complex}
    (h : IsSum e.toHomeomorph e'.toHomeomorph t.toHomeomorph) :
    isoHom t = DefectObj.tensorMor (isoHom e) (isoHom e') := by
  have hU := (exists_mapCylinder e).choose_spec
  have hV := (exists_mapCylinder e').choose_spec
  refine (toHom_eq_isoHom (U := .tensor _ _) (e := t) ((isoAlong_tensor (q := id)
    (exists_mapCylinder e).choose.hasEnds (exists_mapCylinder e').choose.hasEnds
    (hasEnds_cylinder N) (hasEnds_cylinder N') hU hV h ⟨fun _ _ h => h, fun _ _ h => h⟩).trans
    (.of_isoRelEnds (isoRelEnds_tensor_cylinder N N').symm))).symm

end FurtherTheory.PointDefects

end
