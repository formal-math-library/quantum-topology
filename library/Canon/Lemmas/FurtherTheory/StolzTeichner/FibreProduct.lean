import Canon.Lemmas.FurtherTheory.StolzTeichner.GermMaps
import Canon.Lemmas.FurtherTheory.StolzTeichner.HomCover
import Canon.Lemmas.FurtherTheory.StolzTeichner.ReducedManifold

/-!
# Fibre products of supermanifolds

Two morphisms to a supermanifold have a fibre product if they have one near each pair of points with
the same image.

## Main definitions

* `FurtherTheory.CSManifold.IsProductOn f p U a b`: the morphisms `a` and `b` are the projections of
  the part of the fibre product of `f` and `p` over the open set `U` of its points.
* `FurtherTheory.CSManifold.ProductAtlas f p m q`: such parts of dimension `m|q` near all points.

## Main results

* `FurtherTheory.CSManifold.ProductAtlas.isProductOn_glued`: they are glued to the fibre product.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace FurtherTheory.CSManifold

variable {A B S D T : CSManifold.{u}} {f : Hom A S} {p : Hom B S}

/-- The points of the fibre product of two morphisms. -/
abbrev FibrePoints (f : Hom A S) (p : Hom B S) : Type u :=
  {x : A.space × B.space // f x.1 = p x.2}

/-- The map of points that belongs to two morphisms with equal composites. -/
def toPoints {a : Hom T A} {b : Hom T B} (h : f.comp a = p.comp b) : C(T.space, FibrePoints f p) :=
  ⟨fun t => ⟨(a t, b t), congrArg (fun k : Hom T S => k t) h⟩,
    (a.toContinuousMap.continuous.prodMk b.toContinuousMap.continuous).subtype_mk _⟩

/-- The supermanifold `D` with the morphisms `a` and `b` is the part of the fibre product of `f` and
`p` over the open set `U` of its points. -/
structure IsProductOn (f : Hom A S) (p : Hom B S) (U : Opens (FibrePoints f p)) (a : Hom D A)
    (b : Hom D B) : Prop where
  comm : f.comp a = p.comp b
  isOpenEmbedding : IsOpenEmbedding (toPoints comm)
  range_toPoints : range (toPoints comm) = U
  existsUnique : ∀ (T : CSManifold.{u}) (a' : Hom T A) (b' : Hom T B) (h : f.comp a' = p.comp b'),
    (∀ t, toPoints h t ∈ U) → ∃! g : Hom T D, a.comp g = a' ∧ b.comp g = b'

theorem IsProductOn.ext {U : Opens (FibrePoints f p)} {a : Hom D A} {b : Hom D B}
    (h : IsProductOn f p U a b) {g g' : Hom T D} (e : a.comp g = a.comp g')
    (e' : b.comp g = b.comp g') : g = g' :=
  (h.existsUnique T (a.comp g') (b.comp g') (congrArg (Hom.comp · g') h.comm) fun t =>
    h.range_toPoints.subset ⟨g' t, rfl⟩).unique ⟨e, e'⟩ ⟨rfl, rfl⟩

/-- The points of the fibre product over a point correspond to the points of the second factor over
its image. -/
theorem IsProductOn.bijOn_fibre {a : Hom D A} {b : Hom D B} (h : IsProductOn f p ⊤ a b)
    (s : A.space) : BijOn b (a ⁻¹' {s}) (p ⁻¹' {f s}) := by
  refine ⟨?_, fun x hx x' hx' e => ?_, fun y hy => ?_⟩
  · rintro x rfl
    exact congrArg (fun k : Hom D S => k x) h.comm.symm
  · exact h.isOpenEmbedding.injective (Subtype.ext (Prod.ext (hx.trans hx'.symm) e))
  · obtain ⟨x, hx⟩ := h.range_toPoints.superset (mem_univ ⟨(s, y), hy.symm⟩)
    exact ⟨x, congrArg (fun z : FibrePoints f p => z.1.1) hx,
      congrArg (fun z : FibrePoints f p => z.1.2) hx⟩

/-- If one of two morphisms is proper on a set, then so is its pullback on the preimage. -/
theorem IsProductOn.isProperMap_preimage {a : Hom D A} {b : Hom D B} (h : IsProductOn f p ⊤ a b)
    {C : Set B.space} (hC : IsProperMap fun y : C => p y) :
    IsProperMap fun x : b ⁻¹' C => a x := by
  refine isProperMap_iff_ultrafilter.2
    ⟨a.toContinuousMap.continuous.comp continuous_subtype_val, fun U s hU => ?_⟩
  have hb : Filter.Tendsto ((fun y : C => p y) ∘ C.restrictPreimage b) U (𝓝 (f s)) :=
    ((f.toContinuousMap.continuous.tendsto s).comp hU).congr fun x =>
      congrArg (fun k : Hom D S => k x) h.comm
  obtain ⟨y, hy, hUy⟩ := hC.ultrafilter_le_nhds_of_tendsto (𝒰 := U.map (C.restrictPreimage b))
    (Filter.tendsto_map' hb)
  obtain ⟨x, rfl, hx⟩ := (h.bijOn_fibre s).surjOn hy
  refine ⟨⟨x, (hx.symm ▸ y.2 : b x ∈ C)⟩, rfl, ?_⟩
  rw [nhds_subtype_eq_comap, h.isOpenEmbedding.nhds_eq_comap, nhds_subtype_eq_comap,
    Filter.comap_comap, Filter.comap_comap, nhds_prod_eq]
  have hbx : Filter.Tendsto (fun x : b ⁻¹' C => b x) U (𝓝 (b x)) :=
    hx.symm ▸ (continuous_subtype_val.tendsto y).comp hUy
  exact Filter.map_le_iff_le_comap.1 (hU.prodMk hbx)

/-- The pullback of a proper morphism is proper. -/
theorem IsProductOn.isProperMap {a : Hom D A} {b : Hom D B} (h : IsProductOn f p ⊤ a b)
    (hp : IsProperMap p) : IsProperMap a :=
  (h.isProperMap_preimage (C := univ) (hp.comp (Homeomorph.Set.univ _).isProperMap)).comp
    (Homeomorph.Set.univ _).symm.isProperMap

/-- If a morphism is proper on the set `C`, then near each point of the first factor every
neighbourhood of the preimage of `C` contains the preimage of a neighbourhood of `C`. -/
theorem IsProductOn.exists_opens {a : Hom D A} {b : Hom D B} (h : IsProductOn f p ⊤ a b)
    {C : Set B.space} (hC : IsProperMap fun y : C => p y) {V : Opens D.space} (hV : b ⁻¹' C ⊆ V)
    (s : A.space) : ∃ (U : Opens B.space) (N : Opens A.space),
      C ⊆ U ∧ s ∈ N ∧ b ⁻¹' U ∩ a ⁻¹' N ⊆ V := by
  obtain ⟨O, hO, e⟩ := (IsEmbedding.subtypeVal.comp h.isOpenEmbedding.isEmbedding).isOpen_iff.1 V.2
  have hOV (x : D.space) : (a x, b x) ∈ O ↔ x ∈ V := (congrArg (x ∈ ·) e).to_iff
  obtain ⟨N, W, hN, hW, hs, hCW, hO⟩ := generalized_tube_lemma (isCompact_singleton (x := s))
    ((hC.isCompact_preimage (isCompact_singleton (x := f s))).image continuous_subtype_val) hO (by
      rintro ⟨_, _⟩ ⟨rfl, y, hy, rfl⟩
      obtain ⟨x, rfl, hx⟩ := (h.bijOn_fibre _).surjOn hy
      exact hx ▸ (hOV x).2 (hV (hx ▸ y.2 : b x ∈ C)))
  obtain ⟨P, Q, hP, hQ, hsP, hCQ, hPQ⟩ := SeparatedNhds.of_isCompact_isClosed
    (isCompact_singleton (x := f s))
    (hC.isClosedMap _ (hW.preimage continuous_subtype_val).isClosed_compl)
    (disjoint_singleton_left.2 fun ⟨y, hy, e⟩ => hy (hCW ⟨y, e, rfl⟩))
  refine ⟨⟨W ∪ p ⁻¹' Q, hW.union (hQ.preimage p.toContinuousMap.continuous)⟩,
    ⟨N ∩ f ⁻¹' P, hN.inter (hP.preimage f.toContinuousMap.continuous)⟩, fun y hy => ?_,
    ⟨hs rfl, hsP rfl⟩, ?_⟩
  · by_cases hyW : y ∈ W
    · exact .inl hyW
    · exact .inr (hCQ ⟨⟨y, hy⟩, hyW, rfl⟩)
  · rintro x ⟨hx | hx, hxN, hxP⟩
    · exact (hOV x).1 (hO ⟨hxN, hx⟩)
    · exact (disjoint_left.1 hPQ hxP
        ((congrArg (fun k : Hom D S => k x) h.comm).symm ▸ hx : f (a x) ∈ Q)).elim

variable (f p) in
/-- Fibre products of dimension `m|q` near each point. -/
structure ProductAtlas (m q : ℕ) where
  /-- The fibre products. -/
  piece : FibrePoints f p → CSManifold.{u}
  /-- The projections to the first factor. -/
  fst : ∀ x, Hom (piece x) A
  /-- The projections to the second factor. -/
  snd : ∀ x, Hom (piece x) B
  /-- The open sets of points. -/
  opens : FibrePoints f p → Opens (FibrePoints f p)
  isProductOn : ∀ x, IsProductOn f p (opens x) (fst x) (snd x)
  mem_opens : ∀ x, x ∈ opens x
  exists_trivialization : ∀ x d, ∃ t : (piece x).Trivialization m q, d ∈ t.domain

namespace ProductAtlas

variable {m q : ℕ} (P : ProductAtlas f p m q)

/-- The points of a piece. -/
def point (x : FibrePoints f p) : C((P.piece x).space, FibrePoints f p) :=
  toPoints (P.isProductOn x).comm

/-- The functions on an open set of points: functions on all pieces with the same pullbacks to every
supermanifold with morphisms to two of them that are the same pair of morphisms. -/
def functions (V : Opens (FibrePoints f p)) :
    Subalgebra ℂ (∀ x, (P.piece x).functions (Opens.comap (P.point x) V)) where
  carrier := {s | ∀ x y (T : CSManifold.{u}) (g : Hom T (P.piece x)) (g' : Hom T (P.piece y)),
    (P.fst x).comp g = (P.fst y).comp g' → (P.snd x).comp g = (P.snd y).comp g' →
      ∀ (h : ∀ t, g t ∈ Opens.comap (P.point x) V) (h' : ∀ t, g' t ∈ Opens.comap (P.point y) V),
        g.onOpen _ h (s x) = g'.onOpen _ h' (s y)}
  mul_mem' hs ht x y T g g' e e' h h' := by
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, map_mul, hs x y T g g' e e' h h',
      ht x y T g g' e e' h h']
  add_mem' hs ht x y T g g' e e' h h' := by
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add, hs x y T g g' e e' h h',
      ht x y T g g' e e' h h']
  algebraMap_mem' c x y T g g' e e' h h' := by
    rw [Pi.algebraMap_apply, Pi.algebraMap_apply, AlgHom.commutes, AlgHom.commutes]

/-- The superalgebra of functions on an open set of points. -/
def algebra (V : Opens (FibrePoints f p)) : ComplexSuperalgebra.{u} where
  carrier := P.functions V
  parity := AlgEquiv.ofBijective
    { toFun := fun s => ⟨fun x => ((P.piece x).functions _).parity (s.1 x),
        fun x y T g g' e e' h h' => (((g.onOpen _ h).map_parity _).trans
          ((congrArg (T.functions ⊤).parity (s.2 x y T g g' e e' h h')).trans
            ((g'.onOpen _ h').map_parity _).symm))⟩
      map_one' := Subtype.ext (funext fun _ => map_one _)
      map_mul' := fun _ _ => Subtype.ext (funext fun _ => map_mul _ _ _)
      map_zero' := Subtype.ext (funext fun _ => map_zero _)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _)
      commutes' := fun r => Subtype.ext (funext fun x =>
        ((P.piece x).functions _).parity_algebraMap (r : ℂ)) }
    (Function.Involutive.bijective fun _ =>
      Subtype.ext (funext fun x => ((P.piece x).functions _).parity_parity _))
  parity_parity _ := Subtype.ext (funext fun x => ((P.piece x).functions _).parity_parity _)
  even_comm _ _ h := Subtype.ext (funext fun x =>
    ((P.piece x).functions _).even_comm _ _ (congrFun (congrArg Subtype.val h) x))
  odd_comm _ _ h := Subtype.ext (funext fun x =>
    ((P.piece x).functions _).odd_comm _ _ (congrFun (congrArg Subtype.val h) x))
  coe_smul _ _ := rfl
  parity_smul c _ := Subtype.ext (funext fun x => ((P.piece x).functions _).parity_smul c _)

/-- The restriction of functions. -/
def restrict {U V : Opens (FibrePoints f p)} (h : U ≤ V) :
    ComplexSuperalgebra.Hom (P.algebra V) (P.algebra U) where
  toAlgHom :=
    { toFun := fun s => ⟨fun x => (P.piece x).restrict (fun _ hx => h hx) (s.1 x),
        fun x y T g g' e e' k k' => (Hom.onOpen_restrict' _ k _).trans
          ((s.2 x y T g g' e e' _ _).trans (Hom.onOpen_restrict' _ k' _).symm)⟩
      map_one' := Subtype.ext (funext fun _ => map_one _)
      map_mul' := fun _ _ => Subtype.ext (funext fun _ => map_mul _ _ _)
      map_zero' := Subtype.ext (funext fun _ => map_zero _)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _)
      commutes' := fun c => Subtype.ext (funext fun x =>
        ((P.piece x).restrict _).toAlgHom.commutes c) }
  map_parity _ := Subtype.ext (funext fun x => ((P.piece x).restrict _).map_parity _)

theorem point_eq {x y : FibrePoints f p} {g : Hom T (P.piece x)} {g' : Hom T (P.piece y)}
    (h : (P.fst x).comp g = (P.fst y).comp g') (h' : (P.snd x).comp g = (P.snd y).comp g')
    (t : T.space) : P.point x (g t) = P.point y (g' t) :=
  Subtype.ext
    (Prod.ext (congrArg (fun k : Hom T A => k t) h) (congrArg (fun k : Hom T B => k t) h'))

theorem existsUnique_glue {κ : Type u} (U : κ → Opens (FibrePoints f p))
    (s : ∀ k, P.algebra (U k)) (hs : ∀ k l, P.restrict (inf_le_left : U k ⊓ U l ≤ U k) (s k) =
      P.restrict (inf_le_right : U k ⊓ U l ≤ U l) (s l)) :
    ∃! a : P.algebra (iSup U), ∀ k, P.restrict (le_iSup U k) a = s k := by
  choose a ha hu using fun x => CSManifold.existsUnique_glue (M := P.piece x)
    (U := Opens.comap (P.point x) (iSup U)) (W := fun k => Opens.comap (P.point x) (U k))
    (fun k _ hx => le_iSup U k hx)
    (fun d (hd : P.point x d ∈ iSup U) => (Opens.mem_iSup.1 hd).imp fun _ hk => hk)
    (fun k => (s k).1 x)
    fun k l => congrFun (congrArg Subtype.val (hs k l)) x
  refine ⟨⟨a, fun x y T g g' e e' h h' => eq_of_locally_eq fun t _ => ?_⟩,
    fun k => Subtype.ext (funext fun x => ha x k), fun b hb =>
      Subtype.ext (funext fun x => hu x _ fun k => congrFun (congrArg Subtype.val (hb k)) x)⟩
  obtain ⟨k, hk⟩ := Opens.mem_iSup.1 (h t)
  let Q : Opens T.space := Opens.comap g.toContinuousMap (Opens.comap (P.point x) (U k))
  have hQ : ∀ t' : Q, g' t'.1 ∈ Opens.comap (P.point y) (U k) := fun t' =>
    (P.point_eq e e' t'.1 ▸ t'.2 : P.point y (g' t'.1) ∈ U k)
  refine ⟨Q, le_top, hk, (isIsoOnto_incl T Q).bijective_onOpen.1 ?_⟩
  rw [Hom.onOpen_restrict, Hom.onOpen_restrict, ← Hom.onOpen_comp, ← Hom.onOpen_comp]
  have hs' := (s k).2 x y _ (g.comp (T.incl Q)) (g'.comp (T.incl Q))
    (congrArg (Hom.comp · (T.incl Q)) e) (congrArg (Hom.comp · (T.incl Q)) e') (fun t => t.2) hQ
  rw [← ha, ← ha] at hs'
  exact ((Hom.onOpen_restrict' _ _ _).symm.trans hs').trans
    (Hom.onOpen_restrict' _ _ _)

/-- The functions on an open set of points that is covered by a piece are those on the piece. -/
theorem bijective_apply {x : FibrePoints f p} {V : Opens (FibrePoints f p)} (hV : V ≤ P.opens x) :
    Function.Bijective fun s : P.algebra V => s.1 x := by
  let W y : Opens (P.piece y).space := Opens.comap (P.point y) V
  have hb y := (isIsoOnto_incl (P.piece y) (W y)).bijective_onOpen
  have hu y := (P.isProductOn x).existsUnique _ ((P.fst y).comp ((P.piece y).incl (W y)))
    ((P.snd y).comp ((P.piece y).incl (W y)))
    (congrArg (Hom.comp · ((P.piece y).incl (W y))) (P.isProductOn y).comm) fun t => hV t.2
  choose G hG using fun y => (hu y).exists
  have hGV : ∀ y t, G y t ∈ W x := fun y t =>
    (P.point_eq (hG y).1 (hG y).2 t ▸ t.2 : P.point x (G y t) ∈ V)
  refine ⟨fun s s' e => Subtype.ext (funext fun y => (hb y).1 ?_), fun c => ?_⟩
  · have k (s : P.algebra V) := s.2 x y _ (G y) _ (hG y).1 (hG y).2 (hGV y) fun t => t.2
    exact (k s).symm.trans ((congrArg ((G y).onOpen _ (hGV y)) e).trans (k s'))
  · choose s hs using fun y => (hb y).2 ((G y).onOpen _ (hGV y) c)
    have key y (T : CSManifold.{u}) (g : Hom T (P.piece y)) (h : ∀ t, g t ∈ W y) :
        g.onOpen _ h (s y) = ((G y).comp (g.lift h)).onOpen _ (fun t => hGV y _) c :=
      (Hom.onOpen_congr (incl_comp_lift g h).symm h (fun t => h t) (s y)).trans
        ((((P.piece y).incl (W y)).onOpen_comp _ (fun t => t.2) _ _).trans
          ((congrArg (g.lift h).onGlobal.toAlgHom (hs y)).trans
            ((G y).onOpen_comp _ (hGV y) _ _).symm))
    have lift y (T : CSManifold.{u}) (g : Hom T (P.piece y)) (h : ∀ t, g t ∈ W y) :
        (P.fst x).comp ((G y).comp (g.lift h)) = (P.fst y).comp g ∧
          (P.snd x).comp ((G y).comp (g.lift h)) = (P.snd y).comp g :=
      ⟨(congrArg (Hom.comp · (g.lift h)) (hG y).1).trans
        (congrArg (P.fst y).comp (incl_comp_lift g h)),
        (congrArg (Hom.comp · (g.lift h)) (hG y).2).trans
          (congrArg (P.snd y).comp (incl_comp_lift g h))⟩
    refine ⟨⟨s, fun y z T g g' e e' h h' => (key y T g h).trans (Eq.trans ?_ (key z T g' h').symm)⟩,
      ?_⟩
    · refine Hom.onOpen_congr (((P.isProductOn x).existsUnique T ((P.fst y).comp g)
        ((P.snd y).comp g) (congrArg (Hom.comp · g) (P.isProductOn y).comm)
          fun t => hV (h t)).unique (lift y T g h) ?_) _ _ _
      rw [e, e']
      exact lift z T g' h'
    · exact (hb x).1 ((hs x).trans
        (Hom.onOpen_congr ((hu x).unique (hG x) ⟨rfl, rfl⟩) (hGV x) (fun t => t.2) c))

/-- The functions on an open set of points that is covered by a piece. -/
def applyEquiv {x : FibrePoints f p} {V : Opens (FibrePoints f p)} (hV : V ≤ P.opens x) :
    P.algebra V ≃ₐ[ℂ] (P.piece x).functions (Opens.comap (P.point x) V) :=
  AlgEquiv.ofBijective
    { toFun := fun s => s.1 x
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl } (P.bijective_apply hV)

/-- The fibre product. -/
def glued : CSManifold.{u} where
  space := FibrePoints f p
  secondCountable := Subtype.secondCountableTopology _
  functions := P.algebra
  restrict := P.restrict
  restrict_refl _ _ := Subtype.ext (funext fun x => (P.piece x).restrict_refl _ _)
  restrict_restrict _ _ _ := Subtype.ext (funext fun x => (P.piece x).restrict_restrict _ _ _)
  glue := P.existsUnique_glue
  evenDim := m
  oddDim := q
  locallyTrivial x := by
    have hr := (P.isProductOn x).range_toPoints
    obtain ⟨d, hd⟩ := hr.symm.subset (P.mem_opens x)
    obtain ⟨t, ht⟩ := P.exists_trivialization x d
    let e : (⊤ : Opens (P.piece x).space) → FibrePoints f p := fun y => P.point x y.1
    have he : IsOpenEmbedding e :=
      (P.isProductOn x).isOpenEmbedding.comp (Opens.isOpenEmbedding' ⊤)
    have hV' : ∀ V : Opens (FibrePoints f p), (V : Set _) ⊆ range e → V ≤ P.opens x :=
      fun V hV y hy => by
        obtain ⟨z, rfl⟩ := hV hy
        exact hr.subset ⟨z.1, rfl⟩
    have hV : ∀ V : Opens (FibrePoints f p), subImage (Opens.comap ⟨e, he.continuous⟩ V) =
        Opens.comap (P.point x) V := fun V => by
      ext y
      exact ⟨fun ⟨z, hz, e⟩ => e ▸ hz, fun hy => ⟨⟨y, trivial⟩, hy, rfl⟩⟩
    obtain ⟨t', ht'⟩ := t.exists_of_isOpenEmbedding (functions := P.algebra)
      (restrict := P.restrict) he
      (fun V hVe => (P.applyEquiv (hV' V hVe)).trans ((P.piece x).restrictEquiv (hV V)))
      (fun V _ a => ((P.piece x).restrict (hV V).le).map_parity _)
      (fun V V' hVV _ a => ((P.piece x).restrict_restrict _ _ _).trans
        ((P.piece x).restrict_restrict _ _ _).symm) ht trivial
    exact ⟨t', hd ▸ ht'⟩

/-- The inclusion of a piece. -/
def ofPiece (x : FibrePoints f p) : Hom (P.piece x) P.glued where
  toContinuousMap := P.point x
  pullback _ :=
    { toFun := fun s => s.1 x
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl
      map_parity := fun _ => rfl }
  pullback_restrict _ _ := rfl

theorem isIsoOnto_ofPiece (x : FibrePoints f p) : (P.ofPiece x).IsIsoOnto (P.opens x) := by
  have h := (P.isProductOn x).range_toPoints
  have e := (P.ofPiece x).isIsoOnto_of_bijective (P.isProductOn x).isOpenEmbedding fun V hV =>
    P.bijective_apply (hV.trans h.subset)
  exact (Opens.ext h : (⟨_, (P.isProductOn x).isOpenEmbedding.isOpen_range⟩ : Opens _) = _) ▸ e

/-- A morphism from the fibre product that is given on the pieces. -/
def desc {N : CSManifold.{u}} (φ : C(FibrePoints f p, N.space)) (k : ∀ x, Hom (P.piece x) N)
    (hφ : ∀ x d, φ (P.point x d) = k x d) (hk : ∀ x y (T : CSManifold.{u}) (g : Hom T (P.piece x))
      (g' : Hom T (P.piece y)), (P.fst x).comp g = (P.fst y).comp g' →
        (P.snd x).comp g = (P.snd y).comp g' → (k x).comp g = (k y).comp g') : Hom P.glued N :=
  let K V x : ComplexSuperalgebra.Hom (N.functions V)
      ((P.piece x).functions (Opens.comap (P.point x) (Opens.comap φ V))) :=
    ((P.piece x).restrict fun d hd => (hφ x d ▸ hd : k x d ∈ V)).comp ((k x).pullback V)
  { toContinuousMap := φ
    pullback := fun V =>
      { toFun := fun a => ⟨fun x => K V x a, fun x y T g g' e e' h h' => by
          refine (Hom.onOpen_restrict' _ h _).trans ?_
          refine Eq.trans ?_ (Hom.onOpen_restrict' _ h' _).symm
          exact Hom.onOpen_congr (hk x y T g g' e e') (fun t => (hφ x _ ▸ h t : k x (g t) ∈ V))
            (fun t => (hφ y _ ▸ h' t : k y (g' t) ∈ V)) a⟩
        map_one' := Subtype.ext (funext fun x => map_one (K V x).toAlgHom)
        map_mul' := fun _ _ => Subtype.ext (funext fun x => map_mul (K V x).toAlgHom _ _)
        map_zero' := Subtype.ext (funext fun x => map_zero (K V x).toAlgHom)
        map_add' := fun _ _ => Subtype.ext (funext fun x => map_add (K V x).toAlgHom _ _)
        commutes' := fun c => Subtype.ext (funext fun x => (K V x).toAlgHom.commutes c)
        map_parity := fun a => Subtype.ext (funext fun x => (K V x).map_parity a) }
    pullback_restrict := fun h a => Subtype.ext (funext fun x =>
      ((k x).restrict_pullback h _ a).trans ((P.piece x).restrict_restrict _ _ _).symm) }

theorem desc_comp {N : CSManifold.{u}} {φ : C(FibrePoints f p, N.space)}
    {k : ∀ x, Hom (P.piece x) N} {hφ hk} (x : FibrePoints f p) :
    (P.desc φ k hφ hk).comp (P.ofPiece x) = k x :=
  Hom.ext_onGlobal fun _ => (P.piece x).restrict_restrict _ _ _

theorem hom_ext {N : CSManifold.{u}} {k k' : Hom P.glued N}
    (h : ∀ x, k.comp (P.ofPiece x) = k'.comp (P.ofPiece x)) : k = k' :=
  Hom.ext_onGlobal fun a => Subtype.ext (funext fun x =>
    ((P.piece x).restrictEquiv (map_top (Opens.comap (P.point x))).symm).injective
      ((Hom.onGlobal_comp _ _ _).symm.trans ((congrArg (fun k : Hom (P.piece x) N => k.onGlobal a)
        (h x)).trans (Hom.onGlobal_comp _ _ _))))

/-- The projection to the first factor. -/
def left : Hom P.glued A :=
  P.desc ⟨fun x => x.1.1, continuous_fst.comp continuous_subtype_val⟩ P.fst (fun _ _ => rfl)
    fun _ _ _ _ _ e _ => e

/-- The projection to the second factor. -/
def right : Hom P.glued B :=
  P.desc ⟨fun x => x.1.2, continuous_snd.comp continuous_subtype_val⟩ P.snd (fun _ _ => rfl)
    fun _ _ _ _ _ _ e => e

theorem left_comp_ofPiece (x : FibrePoints f p) : P.left.comp (P.ofPiece x) = P.fst x :=
  P.desc_comp x

theorem right_comp_ofPiece (x : FibrePoints f p) : P.right.comp (P.ofPiece x) = P.snd x :=
  P.desc_comp x

theorem ext_left_right {g g' : Hom T P.glued} (h : P.left.comp g = P.left.comp g')
    (h' : P.right.comp g = P.right.comp g') : g = g' := by
  have e : ∀ t, g t = g' t := fun t => Subtype.ext
    (Prod.ext (congrArg (fun k : Hom T A => k t) h) (congrArg (fun k : Hom T B => k t) h'))
  refine Hom.ext_of_cover
    (Q := fun x : FibrePoints f p => Opens.comap g.toContinuousMap (P.opens x))
    (fun t => ⟨g t, P.mem_opens _⟩) fun x => ?_
  let i := T.incl (Opens.comap g.toContinuousMap (P.opens x))
  obtain ⟨k, hk, -⟩ := (P.isIsoOnto_ofPiece x).2 _ (g.comp i) fun s => s.2
  obtain ⟨k', hk', -⟩ := (P.isIsoOnto_ofPiece x).2 _ (g'.comp i) fun s =>
    (e s.1 ▸ s.2 : g' s.1 ∈ P.opens x)
  obtain rfl : k = k' := (P.isProductOn x).ext
    ((congrArg (Hom.comp · k) (P.left_comp_ofPiece x)).symm.trans ((congrArg P.left.comp hk).trans
      ((congrArg (Hom.comp · i) h).trans ((congrArg P.left.comp hk').symm.trans
        (congrArg (Hom.comp · k') (P.left_comp_ofPiece x))))))
    ((congrArg (Hom.comp · k) (P.right_comp_ofPiece x)).symm.trans
      ((congrArg P.right.comp hk).trans ((congrArg (Hom.comp · i) h').trans
        ((congrArg P.right.comp hk').symm.trans
          (congrArg (Hom.comp · k') (P.right_comp_ofPiece x))))))
  exact hk.symm.trans hk'

/-- The glued supermanifold is the fibre product. -/
theorem isProductOn_glued : IsProductOn f p ⊤ P.left P.right := by
  have comm : f.comp P.left = p.comp P.right := P.hom_ext fun x =>
    (congrArg f.comp (P.left_comp_ofPiece x)).trans
      ((P.isProductOn x).comm.trans (congrArg p.comp (P.right_comp_ofPiece x)).symm)
  refine ⟨comm, .id, range_id, fun T a b h _ => ?_⟩
  let Q t : Opens T.space := Opens.comap (toPoints h) (P.opens (toPoints h t))
  choose k hk using fun t => ((P.isProductOn (toPoints h t)).existsUnique _ (a.comp (T.incl (Q t)))
    (b.comp (T.incl (Q t))) (congrArg (Hom.comp · (T.incl (Q t))) h) fun s => s.2).exists
  have hl t : P.left.comp ((P.ofPiece (toPoints h t)).comp (k t)) = a.comp (T.incl (Q t)) :=
    (congrArg (Hom.comp · (k t)) (P.left_comp_ofPiece _)).trans (hk t).1
  have hr t : P.right.comp ((P.ofPiece (toPoints h t)).comp (k t)) = b.comp (T.incl (Q t)) :=
    (congrArg (Hom.comp · (k t)) (P.right_comp_ofPiece _)).trans (hk t).2
  have hQ : ∀ t, ∃ s, t ∈ Q s := fun t => ⟨t, P.mem_opens _⟩
  have hi s t : (T.incl (Q s)).comp (T.inclusion (inf_le_left : Q s ⊓ Q t ≤ Q s)) =
      (T.incl (Q t)).comp (T.inclusion inf_le_right) :=
    (incl_comp_inclusion _).trans (incl_comp_inclusion _).symm
  obtain ⟨g, hg, -⟩ := Hom.existsUnique_of_cover hQ
    (fun t => (P.ofPiece (toPoints h t)).comp (k t)) fun s t => P.ext_left_right
      ((congrArg (Hom.comp · (T.inclusion inf_le_left)) (hl s)).trans
        ((congrArg a.comp (hi s t)).trans
          (congrArg (Hom.comp · (T.inclusion inf_le_right)) (hl t)).symm))
      ((congrArg (Hom.comp · (T.inclusion inf_le_left)) (hr s)).trans
        ((congrArg b.comp (hi s t)).trans
          (congrArg (Hom.comp · (T.inclusion inf_le_right)) (hr t)).symm))
  have hgl : P.left.comp g = a :=
    Hom.ext_of_cover hQ fun t => (congrArg P.left.comp (hg t)).trans (hl t)
  have hgr : P.right.comp g = b :=
    Hom.ext_of_cover hQ fun t => (congrArg P.right.comp (hg t)).trans (hr t)
  exact ⟨g, ⟨hgl, hgr⟩, fun g' hg' =>
    P.ext_left_right (hg'.1.trans hgl.symm) (hg'.2.trans hgr.symm)⟩

end ProductAtlas

end FurtherTheory.CSManifold

end
