import Canon.Lemmas.BlobComplex.Maps
import Canon.Lemmas.Links.Proofs.BlobComplex.Comparison
import Canon.Lemmas.Links.Proofs.BlobComplex.ExpandedBall
import Canon.Lemmas.Links.Proofs.BlobComplex.HomotopicMaps
import Canon.Lemmas.Links.Proofs.BlobComplex.RemovedBall

/-!
# Skein modules of topological and of piecewise-linear manifolds

The skein module is defined twice: `PLBlob.LocalRelations.SkeinModule` for compact piecewise-linear
manifolds and `BlobComplex.SystemOfFields.LocalRelations.SkeinModule` for compact topological ones.
In the first case the relations live on piecewise-linear balls, in the second one on all topological
balls that are a piece of a gluing decomposition.

The two definitions apply to different kinds of systems of fields.  Where the systems can be
compared, there is a natural map of the skein modules,
`Published.Links.BlobSkein.Comparison.skeinMap`.  For maps to a space, with local relations that
identify homotopic maps, it is an isomorphism: a relation on a topological ball is moved, by a
homotopy, to a small ball inside, which lies in a piecewise-linear ball.

## Main definitions

* `Published.Links.BlobSkein.IdentifiesHomotopic U`: local relations that identify homotopic maps.
* `Published.Links.BlobSkein.restrictPL`: their restriction to piecewise-linear manifolds.

## Main results

* `Published.Links.BlobSkein.exists_skeinModule_equiv`: the skein modules agree.
-/

open Set Topology SharedLemmasB
open BlobComplex.FieldsSanity renaming maps → topMaps
open PLBlob.PLFieldsSanity renaming maps → plMaps

universe w

noncomputable section

namespace Published.Links.BlobSkein

variable {n k N : ℕ} {T : Type} [TopologicalSpace T] {K : Type w} [CommRing K]

/-- The boundary value of a map in both senses. -/
theorem bd_eq_map {X : PLBlob.Manifold (k + 1)} (x : (plMaps N T).Field X) :
    (topMaps N T).bd (X := toTopological X) x =
      (topMaps N T).map (boundaryHomeo X) ((plMaps N T).bd x) :=
  BlobComplex.FieldsSanity.MapField.ext fun p =>
    (congrFun ((plMaps N T).restricts_bd x) ((boundaryHomeo X).symm p)).symm

/-- The action of a piecewise-linear homeomorphism on maps in both senses. -/
theorem map_eq_map {X Y : PLBlob.Manifold k} (e : X.Homeo Y) (x : (plMaps N T).Field X) :
    (plMaps N T).map e x =
      (topMaps N T).map (X := toTopological X) (Y := toTopological Y) e.toHomeomorph x :=
  Subtype.ext (ContinuousMap.ext fun p => congrFun ((plMaps N T).restricts_map_symm e x) p)

variable (N T) in
/-- A map from a piecewise-linear manifold to `T`, as a map from the underlying topological
manifold. -/
def mapsComparison : Comparison (plMaps N T) (topMaps N T) where
  toFun x := x
  bd_toFun := bd_eq_map
  glueAlong_toFun {_ _ _ _ _ _ _} hij h {w x y} hx hy :=
    (BlobComplex.FieldsSanity.glueAlong_eq_some _ _ _).2 <| by
      refine fun p => (congrArg w.1 (sumGluing_proj hij h p)).trans ?_
      rcases p with p | p
      exacts [(congrFun hx p).symm, (congrFun hy p).symm]

/-- The **local relations identify homotopic maps**: the difference of two maps of a ball that are
homotopic relative to the boundary is a local relation. -/
def IdentifiesHomotopic (U : (topMaps (n + 1) T).LocalRelations K) : Prop :=
  ∀ (B : BlobComplex.Manifold (n + 1)) (hB : B.IsBall) (f g : (topMaps (n + 1) T).Field B),
    f.1.HomotopicRel g.1 (TopManifold.boundary (n + 1) B) →
      Finsupp.single f 1 - Finsupp.single g 1 ∈ U.rel B hB ((topMaps (n + 1) T).bd f)

variable {U : (topMaps (n + 1) T).LocalRelations K} (hU : IdentifiesHomotopic U)

theorem range_incl (X : PLBlob.Manifold (k + 1)) :
    range X.incl = TopManifold.boundary (k + 1) (toTopological X) :=
  Set.ext fun _ => PLBlob.Manifold.mem_range_incl_iff

include hU in
theorem sub_mem_rel (B : PLBlob.Manifold (n + 1)) (hB : B.IsBall) (f g : (plMaps (n + 1) T).Field B)
    (h : f.1.HomotopicRel g.1 (range B.incl)) : Finsupp.single f 1 - Finsupp.single g 1 ∈
      U.rel (toTopological B) (isBall hB)
        ((topMaps (n + 1) T).map (boundaryHomeo B) ((plMaps (n + 1) T).bd f)) := by
  rw [range_incl] at h
  exact bd_eq_map f ▸ hU (toTopological B) (isBall hB) f g h

/-- Local relations on maps from topological manifolds restrict to maps from piecewise-linear
manifolds, if they identify homotopic maps. -/
def restrictPL : PLBlob.LocalRelations (plMaps (n + 1) T) K where
  rel B hB b := U.rel (toTopological B) (isBall hB) ((topMaps (n + 1) T).map (boundaryHomeo B) b)
  bd_eq_of_mem {B hB b u} hu x hx := ((topMaps (n + 1) T).map (boundaryHomeo B)).injective
    ((bd_eq_map x).symm.trans ((Finsupp.mem_supported K u).1 (U.rel_le _ _ _ hu) hx))
  map_rel {B B'} hB hB' e b := by
    refine (congrArg (fun f => Submodule.map (Finsupp.lmapDomain K K f) _)
      (funext (map_eq_map e))).trans ((U.map_rel (toTopological B) (toTopological B') (isBall hB)
        (isBall hB') e.toHomeomorph _).trans (congrArg (U.rel _ _) ?_))
    exact BlobComplex.FieldsSanity.MapField.ext fun p => (congrFun
      ((plMaps (n + 1) T).restricts_map_symm e.boundary b) ((boundaryHomeo B').symm p)).symm
  sub_mem_of_extendedIsotopic {B b} hB x y h :=
    h.1.1 ▸ sub_mem_rel hU B hB x y (PLBlob.PLFieldsSanity.homotopicRel_of_extendedIsotopic h.2)
  ideal {P R Z B i j} hP hB h r glued {b b' u} hij hu hglued := by
    classical
    have key := (glueLinear_withField (S := topMaps (n + 1) T) (K := K) (sumGluing hij h) r (u := u)
      fun p hp => (mapsComparison (n + 1) T).glueAlong_toFun hij h (hglued p hp).1
        (hglued p hp).2.1).subst (motive := (· ∈ ⨆ b', U.rel _ _ b'))
          (U.ideal (R := toTopological R) (isBall hP) (isBall hB) (sumGluing hij h) _ u r hu)
    refine mem_rel_of_mem_iSup U _ key fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
    exact (bd_eq_map _).trans (congrArg _ (hglued p hp).2.2)

variable {X : PLBlob.Manifold (n + 1)} {c : (plMaps (n + 1) T).Field X.boundary}

open Metric in
/-- A local relation on a topological ball in a piecewise-linear manifold, glued to a map on the
rest, is a combination of local relations on piecewise-linear balls. -/
theorem exists_mem_relations {P R : BlobComplex.Manifold (n + 1)} (hP : P.IsBall)
    (h : BlobComplex.GluingSequence (P.sum R) (toTopological X))
    (hinj : Function.Injective fun p => h.proj (.inl p)) {b : (topMaps (n + 1) T).Field P.boundary}
    {u : (topMaps (n + 1) T).LinearFields K P} (r : (topMaps (n + 1) T).Field R)
    (hu : u ∈ U.rel P hP b)
    (hc : (topMaps (n + 1) T).glueLinear K h ((topMaps (n + 1) T).withField K r u) ∈
      (topMaps (n + 1) T).withBoundary K (toTopological X)
        ((topMaps (n + 1) T).map (boundaryHomeo X) c)) :
    ∃ w ∈ (restrictPL hU).relations c, w.mapDomain Subtype.val =
      (topMaps (n + 1) T).glueLinear K h ((topMaps (n + 1) T).withField K r u) := by
  classical
  obtain hy | ⟨w₀, hw₀⟩ := ((topMaps (n + 1) T).glueLinear K h
    ((topMaps (n + 1) T).withField K r u)).support.eq_empty_or_nonempty
  · exact ⟨0, zero_mem _, Finsupp.mapDomain_zero.trans (Finsupp.support_eq_empty.1 hy).symm⟩
  obtain ⟨_, ha, hp₀w⟩ := (topMaps (n + 1) T).exists_of_mem_support_glueLinear K hw₀
  obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support ha)
  have hub {p} (hp : p ∈ u.support) : (topMaps (n + 1) T).bd p = b :=
    (Finsupp.mem_supported K u).1 (U.rel_le P hP b hu) hp
  -- the terms of the combination on `X`
  have hglue : ∀ p ∈ u.support, ∃ w : {x : (plMaps (n + 1) T).Field X //
      (plMaps (n + 1) T).bd x = c}, ∀ x, w.1.1 (h.proj x) =
        ((topMaps (n + 1) T).sumEquiv P R (p, r)).1 x := fun p hp => by
    obtain ⟨w, hw, hbd⟩ := (topMaps (n + 1) T).bd_glueAlong_congr h _
      ((topMaps (n + 1) T).sumEquiv P R (p, r)) w₀ (by
        rw [(topMaps (n + 1) T).bd_sumEquiv, (topMaps (n + 1) T).bd_sumEquiv, hub hp₀, hub hp]) hp₀w
    exact ⟨⟨w, ((topMaps (n + 1) T).map (boundaryHomeo X)).injective ((bd_eq_map _).symm.trans
      (hbd.symm.trans ((Finsupp.mem_supported K _).1 hc hw₀)))⟩,
        (BlobComplex.FieldsSanity.glueAlong_eq_some h _ w).1 hw⟩
  have : Nonempty {x : (plMaps (n + 1) T).Field X // (plMaps (n + 1) T).bd x = c} :=
    ⟨(hglue p₀ hp₀).choose⟩
  choose! w hw using hglue
  have hwP {p} (hp : p ∈ u.support) (q : P) : (w p).1.1 (h.proj (.inl q)) = p.1 q :=
    hw p hp (.inl q)
  have hwR {p} (hp : p ∈ u.support) (q : R) : (w p).1.1 (h.proj (.inr q)) = r.1 q :=
    hw p hp (.inr q)
  refine ⟨u.mapDomain w, ?_, Finsupp.mapDomain_comp.symm.trans
    (glueLinear_withField (S := topMaps (n + 1) T) (K := K) h r (w := fun p => (w p).1) fun p hp =>
      (BlobComplex.FieldsSanity.glueAlong_eq_some h _ _).2 (hw p hp)).symm⟩
  -- a small ball `M` around the centre of `P`
  obtain ⟨ψ⟩ := id hP
  let ι (v : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : X := h.proj (.inl (ψ.symm v))
  have hι : Continuous ι := h.proj.continuous.comp (continuous_inl.comp ψ.symm.continuous)
  have h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  obtain ⟨O, M, M', a, a', hO, hzO, -⟩ := exists_isBallAround (ι ⟨0, h0⟩) Filter.univ_mem
  obtain ⟨N, s, s', hab⟩ := hO.exists_isCover
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 (hO.isOpen.preimage hι) _ hzO
  let δ := min (ε / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hε) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  -- it contains the image of a still smaller ball in `P`
  have hD1 (v : EuclideanSpace ℝ (Fin (n + 1))) : shrink δ v ∈ closedBall 0 1 :=
    mem_closedBall_zero_iff.2 ((norm_shrink_le hδ.le v).trans hδ1)
  have hDO (v : EuclideanSpace ℝ (Fin (n + 1))) : ι ⟨shrink δ v, hD1 v⟩ ∈ O := hεO <| by
    rw [mem_ball, Subtype.dist_eq, dist_zero_right]
    exact (norm_shrink_le hδ.le v).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
  let A := (hab.isPL_left.continuous.isClosedEmbedding hab.injective_left).isEmbedding.toHomeomorph
  let D (v : EuclideanSpace ℝ (Fin (n + 1))) : toTopological M :=
    A.symm ⟨ι ⟨shrink δ v, hD1 v⟩, hO.subset_range (hDO v)⟩
  have haD (v) : a (D v) = ι ⟨shrink δ v, hD1 v⟩ :=
    congrArg Subtype.val (A.apply_symm_apply ⟨ι ⟨shrink δ v, hD1 v⟩, hO.subset_range (hDO v)⟩)
  have hD : Continuous D := A.symm.continuous.comp
    ((hι.comp (continuous_shrink.subtype_mk _)).subtype_mk _)
  have hDi : Function.Injective D := fun v v' hv => shrink_injective hδ (congrArg Subtype.val
    (ψ.symm.injective (hinj ((haD v).symm.trans ((congrArg a hv).trans (haD v'))))))
  obtain ⟨R', h', hP', hR'⟩ := exists_gluingSequence_ball ψ hD hDi
  -- expand the smaller ball
  obtain ⟨H, H0, Hb, Hin, Hout⟩ := exists_expansion ψ h hδ hδ1
  let w' (p) : {x : (plMaps (n + 1) T).Field X // (plMaps (n + 1) T).bd x = c} :=
    ⟨⟨(w p).1.1.comp (H.comp ⟨fun m => (1, m), by fun_prop⟩), le_rfl⟩,
      Eq.trans (bd_eq_bd fun q => congrArg (w p).1.1
        (Hb 1 _ (PLBlob.Manifold.mem_range_incl_iff.1 ⟨q, rfl⟩))) (w p).2⟩
  have h1 (p) : Finsupp.single (w p) 1 - Finsupp.single (w' p) 1 ∈ (restrictPL hU).relations c :=
    sub_mem_relations_of_homotopicRel (sub_mem_rel hU) ⟨⟨⟨(w p).1.1.comp H,
      fun m => congrArg (w p).1.1 (H0 m), fun m => rfl⟩, fun t m hm =>
        congrArg (w p).1.1 (Hb t m (PLBlob.Manifold.mem_range_incl_iff.1 hm))⟩⟩
  -- the expanded maps agree outside of the smaller ball
  have hagree {p} (hp : p ∈ u.support) {m : X}
      (hm : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, a (D v) ≠ m) :
      (w' p).1.1 m = (w' p₀).1.1 m := by
    show (w p).1.1 (H (1, m)) = (w p₀).1.1 (H (1, m))
    obtain ⟨q, ⟨v, hv, hq⟩, rfl⟩ | ⟨q, hq, hm'⟩ | ⟨q, hm'⟩ := Hout m
    · exact absurd ((haD v).trans (congrArg (fun q => h.proj (.inl q))
        (ψ.symm_apply_eq.2 (Subtype.ext hq)))) (hm v hv)
    · rw [hm']
      exact (hwP hp q).trans ((congrArg
        (fun f : (topMaps (n + 1) T).Field P.boundary => f.1 ⟨q, hq⟩)
          ((hub hp).trans (hub hp₀).symm)).trans (hwP hp₀ q).symm)
    · rw [hm']
      exact (hwR hp q).trans (hwR hp₀ q).symm
  -- on the ball `M` they form a local relation
  let y (p) : (plMaps (n + 1) T).Field M :=
    ⟨(w' p).1.1.comp ⟨a, hab.isPL_left.continuous⟩, le_rfl⟩
  let r₁ : (topMaps (n + 1) T).Field R' :=
    ⟨(y p₀).1.comp (h'.proj.comp ⟨Sum.inr, continuous_inr⟩), le_rfl⟩
  have hy : ∀ p ∈ u.support, (topMaps (n + 1) T).glueAlong h'
      ((topMaps (n + 1) T).sumEquiv P R' (p, r₁)) = some (y p) := fun p hp =>
    (BlobComplex.FieldsSanity.glueAlong_eq_some h' _ (y p)).2 <| by
      rintro (q | q)
      · refine (congrArg (y p).1 (hP' q)).trans ((congrArg (fun m => (w p).1.1 (H (1, m)))
          (haD (ψ q))).trans ((congrArg (w p).1.1 (Hin q _ ?_)).trans (hwP hp q)))
        exact congrArg Subtype.val (ψ.apply_symm_apply _)
      · exact hagree hp fun v hv hv' => hR' q ⟨v, hv, hab.injective_left hv'⟩
  have h2 : u.mapDomain y ∈ (restrictPL hU).rel M hO.isBall ((plMaps (n + 1) T).bd (y p₀)) := by
    refine mem_rel_of_mem_iSup U _ ((glueLinear_withField (S := topMaps (n + 1) T) (K := K) h' r₁
      (w := y) hy).subst (motive := (· ∈ ⨆ b', U.rel _ _ b'))
        (U.ideal hP (isBall hO.isBall) h' b u r₁ hu)) fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
    obtain ⟨x, hx, hbd⟩ := (topMaps (n + 1) T).bd_glueAlong_congr h' _
      ((topMaps (n + 1) T).sumEquiv P R' (p, r₁)) _ (by
        rw [(topMaps (n + 1) T).bd_sumEquiv, (topMaps (n + 1) T).bd_sumEquiv, hub hp₀, hub hp])
          (hy p₀ hp₀)
    obtain rfl : x = y p := Option.some.inj (hx.symm.trans (hy p hp))
    exact hbd.symm.trans (bd_eq_map (y p₀))
  have h3 : u.mapDomain w' ∈ (restrictPL hU).relations c :=
    mapDomain_mem_relations _ hab hO.isBall h2
      (r := ⟨(w' p₀).1.1.comp ⟨a', hab.isPL_right.continuous⟩, le_rfl⟩) fun p hp =>
        ⟨rfl, funext fun q => (hagree hp fun v _ hv' =>
          disjoint_left.1 hO.disjoint_range (hDO v) ⟨q, hv'.symm.trans (haD v)⟩).symm⟩
  have h4 : u.mapDomain w - u.mapDomain w' = u.sum fun p t =>
      t • (Finsupp.single (w p) (1 : K) - Finsupp.single (w' p) 1) := by
    simp [Finsupp.mapDomain, Finsupp.sum, smul_sub, Finset.sum_sub_distrib]
  exact sub_add_cancel (u.mapDomain w) (u.mapDomain w') ▸ add_mem
    (h4 ▸ Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (h1 p)) h3

theorem respectsRelations : (mapsComparison (n + 1) T).RespectsRelations (restrictPL hU) U :=
  fun _ _ _ _ hu => Finsupp.mapDomain_id.symm.subst (motive := (· ∈ U.rel _ _ _)) hu

variable (c) in
/-- The map of skein modules is bijective. -/
theorem bijective_skeinMap :
    Function.Bijective (Comparison.skeinMap (respectsRelations hU) c) := by
  have hval : Function.Injective fun x : {x : (plMaps (n + 1) T).Field X //
    (plMaps (n + 1) T).bd x = c} => x.1 := Subtype.val_injective
  refine ⟨(injective_iff_map_eq_zero _).2 fun q hq => ?_, fun q => ?_⟩
  · obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hw := (Submodule.Quotient.mk_eq_zero _).1 hq
    have hle : U.skeinRelations (toTopological X) ((topMaps (n + 1) T).map (boundaryHomeo X) c) ≤
        ((restrictPL hU).relations c).map (Finsupp.lmapDomain K K Subtype.val) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨hc, P, R, hP, h, hinj, b, u, r, hu, rfl⟩
      exact exists_mem_relations hU hP h hinj r hu hc
    obtain ⟨w', hw', h⟩ := hle hw
    exact (Submodule.Quotient.mk_eq_zero _).2 (Finsupp.mapDomain_injective hval h ▸ hw')
  · obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨Submodule.Quotient.mk (Finsupp.comapDomain _ y hval.injOn), congrArg
      Submodule.Quotient.mk (Subtype.ext (Finsupp.mapDomain_comapDomain _ hval y fun x hx => ?_))⟩
    exact ⟨⟨x, ((topMaps (n + 1) T).map (boundaryHomeo X)).injective
      ((bd_eq_map x).symm.trans ((Finsupp.mem_supported K y).1 hy hx))⟩, rfl⟩

/-- **The two skein modules agree for maps to a space.**  Let `U` be local relations on maps from
topological manifolds to `T` that identify homotopic maps.  For every compact piecewise-linear
manifold `X` and every boundary value `c` the skein module `PLBlob.LocalRelations.SkeinModule` of
`X`, with the restriction of `U` to piecewise-linear balls, is isomorphic to the skein module
`BlobComplex.SystemOfFields.LocalRelations.SkeinModule` of the underlying topological manifold.  The
isomorphism takes the class of a map to the class of the same map. -/
theorem exists_skeinModule_equiv (X : PLBlob.Manifold (n + 1))
    (c : (plMaps (n + 1) T).Field X.boundary) :
    ∃ e : (restrictPL hU).SkeinModule c ≃ₗ[K]
        U.SkeinModule (toTopological X) ((topMaps (n + 1) T).map (boundaryHomeo X) c),
      ∀ x : {x : (plMaps (n + 1) T).Field X // (plMaps (n + 1) T).bd x = c},
        e (((restrictPL hU).relations c).mkQ (.single x 1)) =
          U.skeinMk _ _ ⟨.single ((mapsComparison (n + 1) T).toFun x.1) 1,
            Finsupp.single_mem_supported K 1 ((bd_eq_map x.1).trans (congrArg _ x.2))⟩ :=
  ⟨.ofBijective _ (bijective_skeinMap hU c), fun _ =>
    congrArg (U.skeinMk _ _) (Subtype.ext Finsupp.mapDomain_single)⟩

end Published.Links.BlobSkein

end
