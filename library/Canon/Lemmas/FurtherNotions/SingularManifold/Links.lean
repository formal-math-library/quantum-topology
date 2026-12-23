import Canon.Lemmas.FurtherNotions.SingularManifold.Conical
import Canon.Lemmas.FurtherNotions.SingularManifold.WallMap

/-!
# The pullback of the links to an open stratum is the wall over it

For a space with strata that is glued from the strata of a member of a tuple, with the labels of
that member, the pullback of the links to an open stratum is the part of the wall over it, by the
identification of the wall.

## Main definitions

* `CobordismSingularities.StratifiedFrames.IsGluedFrom p β φ`: the strata and their labels are
  those of the member `β` of `p`, by the homeomorphism `φ`.
* `CobordismSingularities.StratifiedFrames.IsGluedFrom.linksHomeo`: the homeomorphism.

## Main results

* `CobordismSingularities.StratifiedFrames.IsGluedFrom.openWallPoint_linksHomeo`: it is over the
  open stratum.
* `CobordismSingularities.StratifiedFrames.IsGluedFrom.cone_toWall`: the cone on the wall moves a
  point of the wall by the radial coordinate.
* `CobordismSingularities.StratifiedFrames.IsGluedFrom.isGlued`: with the cones on the walls as its
  maps the space is glued with its cones.
-/

open Bundle HigherBord Set Topology

namespace CobordismSingularities.StratifiedFrames

open StructuredSingularityDatum

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : StructuredSingularityDatum n k} {M : Type}
  [TopologicalSpace M] (S : StratifiedFrames X M) (p : X.toStructuredShape.Tuple m K l)
  (β : Fin m)

/-- The strata of `M` and their labels are those of the member `β` of the tuple `p`, by a
homeomorphism with the space glued from the strata of `p`. -/
structure IsGluedFrom (φ : M ≃ₜ ConeSpace.Space (p.isConfiguration_pointSets β) k) : Prop where
  /-- The codimensions agree. -/
  codim_eq : ∀ x, S.codim x = (φ x).idx
  /-- The labels agree. -/
  hasLabel : ∀ (j : Fin (k + 1)) (s : S.Stratum j), X.HasLabel p β j (φ s.1).point (S.label s)

namespace IsGluedFrom

variable {S p β} {φ : M ≃ₜ ConeSpace.Space (p.isConfiguration_pointSets β) k}
  (hS : S.IsGluedFrom p β φ) (i : Fin k)
include hS

/-- A point of a link over a point of the stratum is one of the pullback. -/
theorem mem_pullback {j : Fin ((i : ℕ) + 1)} (x : S.linkPoints i j) :
    ((φ x.1.2).point, x.1.1) ∈ X.pullback p β i j :=
  ⟨_, hS.hasLabel _ x.1.2, x.2⟩

/-- The point of the wall that a point of a link gives. -/
noncomputable def linkPiece (x : Σ j, S.linkPoints i j) :
    ConeSpace.Pieces (p.pointSets β) (i : ℕ) :=
  ⟨⟨linkCodim x.1, Nat.le_of_lt_succ x.1.isLt⟩, X.wallMap p β i x.1 ((φ x.2.1.2).point, x.2.1.1),
    (image_wallMap.subset (mem_image_of_mem _ (hS.mem_pullback i x.2))).1⟩

/-- The class of that point in the wall over the open stratum. -/
noncomputable def toWall (x : Σ j, S.linkPoints i j) :
    ConeSpace.OpenWall (p.isConfiguration_pointSets β) i :=
  ⟨⟨ConeSpace.glue _ (hS.linkPiece i x), (ConeSpace.radialOn_glue _ le_rfl _).trans
    (radial_wallMap (hS.mem_pullback i x.2)).1⟩, fun i' hi' => by
      have hidx : (φ x.2.1.2).idx = i.succ := (hS.codim_eq _).symm.trans x.2.1.2.2
      rw [ConeSpace.radialOn_glue _ (Fin.le_def.1 hi'.le), ← ConeSpace.radial_stratumPoint hi']
      change ConeSpace.radial i' (ConeSpace.stratumPoint i (X.wallMap p β i x.1 _)) ≠ 0
      rw [(radial_wallMap (hS.mem_pullback i x.2)).2]
      refine (φ x.2.1.2).offWalls i' ?_ i'.isLt
      rw [hidx]
      exact Nat.succ_le_of_lt (Fin.lt_def.1 hi')⟩

/-- It lies over the point of the stratum. -/
theorem openWallPoint_toWall (x : Σ j, S.linkPoints i j) :
    ConeSpace.openStratum (p.isConfiguration_pointSets β) i.succ
      (ConeSpace.openWallPoint (hS.toWall i x)) = φ x.2.1.2 := by
  refine ConeSpace.space_ext _ ((hS.codim_eq _).symm.trans x.2.1.2.2).symm ?_
  refine Eq.trans ?_ (radial_wallMap (hS.mem_pullback i x.2)).2
  exact (ConeSpace.eq_comp_glue (p.isConfiguration_pointSets β)
    (fun y : ConeSpace.Pieces (p.pointSets β) (i : ℕ) => ConeSpace.stratumPoint i y.2.1)
    (fun y i' _ hi' _ => (ConeSpace.stratumPoint_stratumPoint (Fin.le_def.2 hi'.le) y.2.1).symm)
    (hS.linkPiece i x)).symm

/-- A point of a wall of a link and the point beneath it give the same class. -/
theorem toWall_eq_of_isBeneath {x y : Σ j, S.linkPoints i j} (h : IsBeneath (S.linkPoints i) x y) :
    hS.toWall i x = hS.toWall i y := by
  obtain @⟨i', j, hj, x, y, h0, hy⟩ := h
  obtain ⟨-, h1, h2⟩ := stratumPoint_wallMap (hS.mem_pullback i x) hj h0
  refine Subtype.ext (Subtype.ext ?_)
  refine Eq.trans (ConeSpace.glue_step _ (hS.linkPiece i ⟨j, x⟩) (i'.castLE i.isLt.le) hj i'.isLt
    h1).symm (congrArg _ (Sigma.ext rfl (heq_of_eq (Subtype.ext (h2.trans ?_)))))
  change _ = X.wallMap p β i i'.succ ((φ y.1.2).point, y.1.1)
  rw [hy]

/-- Every point of the wall over the open stratum comes from a point of a link. -/
theorem toWall_surjective : Function.Surjective (hS.toWall i) := by
  intro a
  let j : Fin ((i : ℕ) + 1) := ⟨a.1.1.idx, Nat.lt_succ_of_le a.1.1.idx_le⟩
  obtain ⟨q, hq, hqe⟩ := (image_wallMap (X := X) (p := p) (β := β) (i := i) (j := j)).superset
    ⟨a.1.1.mem, a.1.2⟩
  have h1 := (radial_wallMap hq).2
  rw [hqe] at h1
  obtain ⟨b, hb, hbe⟩ := hq
  let s : S.Stratum i.succ :=
    ⟨φ.symm (ConeSpace.openStratum _ i.succ (ConeSpace.openWallPoint a)), by
      rw [hS.codim_eq, φ.apply_symm_apply]
      rfl⟩
  have hs : (φ s.1).point = q.1 := by
    rw [φ.apply_symm_apply]
    exact h1
  have hlab : S.label s = b := (hS.hasLabel i.succ s).unique (hs ▸ hb)
  let x : S.linkPoints i j := ⟨(q.2, s), by
    change (S.label s, (q.2, 0)) ∈ X.toStructuredShape.linkVectors i j
    rw [hlab]
    exact hbe⟩
  refine ⟨⟨j, x⟩, Subtype.ext (Subtype.ext ?_)⟩
  have e : hS.linkPiece i ⟨j, x⟩ = ConeSpace.repr _ a.1.1 :=
    Sigma.ext rfl (heq_of_eq (Subtype.ext (by
      change X.wallMap p β i j ((φ s.1).point, q.2) = a.1.1.point
      rw [hs]
      exact hqe)))
  change ConeSpace.glue _ (hS.linkPiece i ⟨j, x⟩) = a.1.1
  rw [e]
  exact ConeSpace.glue_repr _ a.1.1

omit hS in
/-- The open strata of `M` are the strata of the member off their walls. -/
noncomputable def stratumHomeo (hS : S.IsGluedFrom p β φ) (j : Fin (k + 1)) :
    S.Stratum j ≃ₜ ConeSpace.OpenPoints (p.pointSets β) j :=
  (φ.subtype fun x => by
    rw [hS.codim_eq]
    constructor
    · rintro rfl
      exact ⟨⟨⟨_, (φ x).mem⟩, (φ x).offWalls⟩, rfl⟩
    · rintro ⟨y, hy⟩
      exact congrArg ConeSpace.Space.idx hy.symm).trans
    (ConeSpace.isEmbedding_openStratum (p.isConfiguration_pointSets β) j).toHomeomorph.symm

/-- The homeomorphism of the open strata is the given one. -/
theorem openStratum_stratumHomeo (j : Fin (k + 1)) (s : S.Stratum j) :
    ConeSpace.openStratum (p.isConfiguration_pointSets β) j (hS.stratumHomeo j s) = φ s.1 :=
  congrArg Subtype.val ((ConeSpace.isEmbedding_openStratum
    (p.isConfiguration_pointSets β) j).toHomeomorph.apply_symm_apply _)

/-- The point of the stratum of the tuple that a point of an open stratum gives. -/
theorem stratumHomeo_point (j : Fin (k + 1)) (s : S.Stratum j) :
    (hS.stratumHomeo j s).1.1 = (φ s.1).point :=
  congrArg ConeSpace.Space.point (hS.openStratum_stratumHomeo j s)

/-- The points of the links are the points of the pullback over the open stratum. -/
theorem isEmbedding_place (j : Fin ((i : ℕ) + 1)) :
    IsEmbedding fun x : S.linkPoints i j => ((φ x.1.2).point, x.1.1) := by
  have hp : IsEmbedding fun s : S.Stratum i.succ => (φ s.1).point := by
    rw [show (fun s : S.Stratum i.succ => (φ s.1).point) = fun s => (hS.stratumHomeo i.succ s).1.1
      from funext fun s => (hS.stratumHomeo_point i.succ s).symm]
    exact (IsEmbedding.subtypeVal.comp .subtypeVal).comp (hS.stratumHomeo i.succ).isEmbedding
  exact (hp.prodMap .id).comp ((Homeomorph.prodComm _ _).isEmbedding.comp .subtypeVal)

/-- The point of a link gives a point of the wall continuously. -/
theorem continuous_toWall : Continuous (hS.toWall i) := by
  refine continuous_sigma fun j => Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  have hw : Continuous fun x : S.linkPoints i j =>
      (⟨X.wallMap p β i j ((φ x.1.2).point, x.1.1), (hS.linkPiece i ⟨j, x⟩).2.2⟩ :
        p.pointSets β (linkCodim j)) :=
    (continuousOn_wallMap.comp_continuous (hS.isEmbedding_place i j).continuous
      fun x => hS.mem_pullback i x).subtype_mk _
  exact (ConeSpace.isQuotientMap_glue _).continuous.comp
    ((continuous_sigmaMk (i := (⟨linkCodim j, Nat.le_of_lt_succ j.isLt⟩ :
        {j : Fin (k + 1) // (j : ℕ) ≤ (i : ℕ)}))
      (σ := fun j : {j : Fin (k + 1) // (j : ℕ) ≤ (i : ℕ)} => p.pointSets β j.1)).comp hw)

/-- The links over a compact set of points of the stratum are compact. -/
theorem isProperMap_base : IsProperMap fun x : Σ j, S.linkPoints i j =>
    hS.stratumHomeo i.succ x.2.1.2 := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_sigma fun j =>
    (hS.stratumHomeo i.succ).continuous.comp (continuous_snd.comp continuous_subtype_val),
    fun K hK => ?_⟩
  have e : (fun x : Σ j, S.linkPoints i j => hS.stratumHomeo i.succ x.2.1.2) ⁻¹' K =
      ⋃ j, Sigma.mk j '' {x : S.linkPoints i j | hS.stratumHomeo i.succ x.1.2 ∈ K} := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_image, mem_ofPred_eq]
    constructor
    · exact fun hx => ⟨x.1, x.2, hx, rfl⟩
    · rintro ⟨j, y, hy, rfl⟩
      exact hy
  rw [e]
  refine isCompact_iUnion fun j => IsCompact.image ?_ continuous_sigmaMk
  rw [(hS.isEmbedding_place i j).isCompact_iff]
  have hK' : IsCompact ((fun y : ConeSpace.OpenPoints (p.pointSets β) i.succ => y.1.1) '' K) :=
    hK.image (continuous_subtype_val.comp continuous_subtype_val)
  convert (X.isCompact_pullbackPoints p i j β (T := Prod.snd ''
    ((fun y : ConeSpace.OpenPoints (p.pointSets β) i.succ => y.1.1) '' K)) ?_
    (hK'.image continuous_snd)).inter_right (hK'.isClosed.preimage continuous_fst) using 1
  · ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, hz, h1, h2⟩ := hS.hasLabel i.succ x.1.2
      have hm : (φ x.1.2.1).point ∈
          (fun y : ConeSpace.OpenPoints (p.pointSets β) i.succ => y.1.1) '' K :=
        ⟨_, hx, hS.stratumHomeo_point i.succ x.1.2⟩
      exact ⟨⟨⟨_, hm, rfl⟩, z, hz, (x.1.1, 0), h2.symm ▸ x.2,
        Prod.ext (congrArg Prod.fst h1).symm rfl⟩, hm⟩
    · rintro ⟨⟨-, z, hz, v, hv, rfl⟩, y, hy, hyz⟩
      obtain ⟨s, rfl⟩ := (hS.stratumHomeo i.succ).surjective y
      have hs : (φ s.1).point = z.1.1 := (hS.stratumHomeo_point i.succ s).symm.trans hyz
      have hlab : S.label s = z.2.proj :=
        (hS.hasLabel i.succ s).unique (hs ▸ .of_mem hz)
      refine ⟨⟨(v.1, s), ?_⟩, hy, Prod.ext hs rfl⟩
      change (S.label s, (v.1, 0)) ∈ X.toStructuredShape.linkVectors i j
      rw [hlab]
      exact X.zero_vector_mem_linkVectors i j hv
  · rintro _ ⟨_, ⟨y, -, rfl⟩, rfl⟩
    exact (p.isConfiguration_pointSets β).subset_box _ _ y.1.2

/-- The map to the wall is proper. -/
theorem isProperMap_toWall : IsProperMap (hS.toWall i) := by
  have := ConeSpace.t2Space (p.isConfiguration_pointSets β) (c := (i : ℕ))
  refine isProperMap_of_comp_of_t2 (hS.continuous_toWall i)
    (g := fun z : ConeSpace.OpenWall (p.isConfiguration_pointSets β) i => ConeSpace.openWallPoint z)
    ((ConeSpace.continuous_wallPoint.comp continuous_subtype_val).subtype_mk _) ?_
  convert hS.isProperMap_base i using 1
  refine funext fun x => (ConeSpace.isEmbedding_openStratum (p.isConfiguration_pointSets β)
    i.succ).injective ?_
  exact (hS.openWallPoint_toWall i x).trans (hS.openStratum_stratumHomeo i.succ x.2.1.2).symm

/-- A point of the open stratum of a link stays in that stratum. -/
theorem toWall_of_mem {j : Fin ((i : ℕ) + 1)} {x : S.linkPoints i j}
    (hx : x ∈ S.openLinkPoints i j) : (hS.toWall i ⟨j, x⟩).1.1.idx = linkCodim j ∧
      (hS.toWall i ⟨j, x⟩).1.1.point = X.wallMap p β i j ((φ x.1.2).point, x.1.1) := by
  have hoff : ConeSpace.IsOffWalls (i : ℕ) (linkCodim j)
      (X.wallMap p β i j ((φ x.1.2).point, x.1.1)) := fun i' h1 h2 h0 =>
    hx ⟨i', h2⟩ h1 ((radial_wallMap_iff (hS.mem_pullback i x) (i' := ⟨i', h2⟩) h1).1 h0)
  have e := ConeSpace.glue_repr (p.isConfiguration_pointSets β)
    ⟨linkCodim j, Nat.le_of_lt_succ j.isLt, _, (hS.linkPiece i ⟨j, x⟩).2.2, hoff⟩
  exact ⟨congrArg ConeSpace.Space.idx e, congrArg ConeSpace.Space.point e⟩

/-- Every point of the pullback of the links is one of an open stratum of the links. -/
theorem exists_mk_eq (x : Σ j, S.linkPoints i j) : ∃ y : Σ j, S.linkPoints i j,
    y.2 ∈ S.openLinkPoints i y.1 ∧ (GluedSpace.mk x.1 x.2 : S.Links i) = GluedSpace.mk y.1 y.2 := by
  induction hd : (i : ℕ) - (x.1 : ℕ) using Nat.strong_induction_on generalizing x with
  | _ d ih =>
    by_cases hx : x.2 ∈ S.openLinkPoints i x.1
    · exact ⟨x, hx, rfl⟩
    · simp only [openLinkPoints, mem_ofPred_eq, not_forall, not_not] at hx
      obtain ⟨i', hj, h0⟩ := hx
      obtain ⟨⟨b, hb, hbe⟩, -⟩ := stratumPoint_wallMap (hS.mem_pullback i x.2) hj h0
      have hlab := (hS.hasLabel i.succ x.2.1.2).unique hb
      let y : S.linkPoints i i'.succ :=
        ⟨((stratumCoords i ((i' : ℕ) + 1)).indicator x.2.1.1, x.2.1.2), by
          change (S.label x.2.1.2, (_, 0)) ∈ X.toStructuredShape.linkVectors i i'.succ
          rw [hlab]
          exact hbe⟩
      obtain ⟨z, hz, he⟩ := ih ((i : ℕ) - ((i' : ℕ) + 1)) (by have := i'.isLt; omega)
        ⟨i'.succ, y⟩ rfl
      exact ⟨z, hz, (Quot.sound (.mk hj x.2 y h0 rfl)).trans he⟩

/-- The map from the pullback of the links to the wall. -/
noncomputable def ofLinks : S.Links i → ConeSpace.OpenWall (p.isConfiguration_pointSets β) i :=
  Quot.lift (hS.toWall i) fun _ _ => hS.toWall_eq_of_isBeneath i

/-- The map from the pullback of the links to the wall is a homeomorphism. -/
theorem isHomeomorph_ofLinks : IsHomeomorph (hS.ofLinks i) := by
  refine isHomeomorph_iff_isQuotientMap_injective.2 ⟨.of_comp continuous_quot_mk
    (continuous_quot_lift _ (hS.continuous_toWall i)) ((hS.isProperMap_toWall i).isClosedMap
      |>.isQuotientMap (hS.continuous_toWall i) (hS.toWall_surjective i)), ?_⟩
  rintro ⟨x⟩ ⟨x'⟩ e
  obtain ⟨⟨j, y⟩, hy, h⟩ := hS.exists_mk_eq i x
  obtain ⟨⟨j', y'⟩, hy', h'⟩ := hS.exists_mk_eq i x'
  have e' : hS.toWall i ⟨j, y⟩ = hS.toWall i ⟨j', y'⟩ :=
    (congrArg (hS.ofLinks i) h).symm.trans (e.trans (congrArg (hS.ofLinks i) h'))
  obtain ⟨h1, h2⟩ := hS.toWall_of_mem i hy
  obtain ⟨h3, h4⟩ := hS.toWall_of_mem i hy'
  rw [e'] at h1 h2
  obtain rfl : j = j' := Fin.ext (congrArg Fin.val (h1.symm.trans h3) :)
  refine h.trans (Eq.trans ?_ h'.symm)
  exact congrArg _ ((hS.isEmbedding_place i j).injective
    (injOn_wallMap (hS.mem_pullback i y) (hS.mem_pullback i y') (h2.symm.trans h4)))

/-- The pullback of the links to the open stratum of codimension `i + 1` is the wall over it. -/
noncomputable def linksHomeo :
    S.Links i ≃ₜ ConeSpace.OpenWall (p.isConfiguration_pointSets β) i :=
  (hS.isHomeomorph_ofLinks i).homeomorph

/-- A point of a link goes to the point of the wall given by the identification of the wall. -/
theorem linksHomeo_mk (j : Fin ((i : ℕ) + 1)) (x : S.linkPoints i j) :
    hS.linksHomeo i (GluedSpace.mk j x) = hS.toWall i ⟨j, x⟩ :=
  rfl

/-- The homeomorphism is over the open stratum. -/
theorem openWallPoint_linksHomeo (z : S.Links i) :
    ConeSpace.openStratum (p.isConfiguration_pointSets β) i.succ
      (ConeSpace.openWallPoint (hS.linksHomeo i z)) = φ z.param := by
  obtain ⟨x⟩ := z
  exact hS.openWallPoint_toWall i x

variable {w : (Fin n → ℝ) × ExtSimplex l → ℝ}

/-- The cone on the wall moves the point of the wall given by a point of a link by the radial
coordinate. -/
theorem cone_toWall {i : Fin k} (hw : ConeSpace.IsCollarHeight (P := p.pointSets β)
      (B := boxFamily p.intervals) i w) {j : Fin ((i : ℕ) + 1)} (x : S.linkPoints i j) {r : ℝ}
    (h0 : 0 ≤ r) (hr : r < w (φ x.1.2).point.2) :
    ∃ hm, ConeSpace.cone hw (r, hS.toWall i ⟨j, x⟩) =
      ConeSpace.glue (p.isConfiguration_pointSets β)
        ⟨⟨linkCodim j, Nat.le_of_lt_succ (Fin.isLt _)⟩,
          ConeSpace.setRadial i r (X.wallMap p β i j ((φ x.1.2).point, x.1.1)), hm⟩ := by
  let b := hS.linkPiece i ⟨j, x⟩
  have hb : ConeSpace.setRadial i r b.2.1 ∈ p.pointSets β b.1.1 :=
    hw.free _ b.1.2 _ b.2.2 ((radial_wallMap (hS.mem_pullback i x)).1.trans_lt (h0.trans_lt hr))
      r h0 hr
  have hq : (r, hS.toWall i ⟨j, x⟩) ∈ ConeSpace.coneSet (p.isConfiguration_pointSets β) i w :=
    ⟨h0, hr.trans_eq (congrArg w (ConeSpace.time_glue _ b).symm)⟩
  refine ⟨hb, (ConeSpace.cone_of_mem hw ⟨_, hq⟩).trans (Eq.trans (congrArg _ ?_)
    (ConeSpace.squash_glue (p.isConfiguration_pointSets β) i.is_lt.le
      ⟨b.1, ConeSpace.setRadial i r b.2.1, hb⟩))⟩
  obtain ⟨h1, h2⟩ := ConeSpace.glue_setRadial (h := p.isConfiguration_pointSets β) r b hb
  exact ConeSpace.space_ext _ h1.symm h2.symm

end IsGluedFrom

/-- A space with strata and maps from cones is glued with its cones when it is glued from the strata
of a member of a tuple and the maps are the cones on the walls. -/
theorem IsGluedFrom.isGlued {S : ConeMaps X M} {p : X.toStructuredShape.Tuple m K l} {β : Fin m}
    {φ : M ≃ₜ ConeSpace.Space (p.isConfiguration_pointSets β) k}
    (hS : S.toStratifiedFrames.IsGluedFrom p β φ) {w : (Fin n → ℝ) × ExtSimplex l → ℝ}
    (hw : ∀ i, ConeSpace.IsCollarHeight (P := p.pointSets β) (B := boxFamily p.intervals) i w)
    (hwidth : ∀ x, S.width x = w (φ x).point.2)
    (hcone : ∀ i q, φ (S.cone i q) = ConeSpace.cone (hw i) (q.1, hS.linksHomeo i q.2)) :
    S.IsGlued hw φ hS.linksHomeo :=
  ⟨hS.codim_eq, hwidth, fun i z => (hS.openWallPoint_linksHomeo i z).symm,
    fun i _ _ hx => (hS.toWall_of_mem i hx).1, hcone⟩

end CobordismSingularities.StratifiedFrames
