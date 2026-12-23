/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Exists
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Slide.BordismTwist

/-!
# Isotopies of the triangles of a region

The triangles of a regular region are moved by an isotopy of their union.  Their vertices stay off
the graph, and the paths to the base point there are carried along.  The state sum does not change
if labels and states move with them: the isotopy is extended to the region along a collar, and the
systems of tetrahedra move as well.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.withFaces`: the region with other triangles and paths.
* `FurtherTheorems.GraphHQFT.Region.RimIsotopy`: isotopies of the triangles.

## Main results

* `FurtherTheorems.GraphHQFT.Region.RimIsotopy.isRegular`: the region stays regular.
* `FurtherTheorems.GraphHQFT.Region.RimIsotopy.sum_eq`: the state sum does not change.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface AlgebraicTopology
open FieldTheoryResults.Orbifold (freeFaces endsMap range_endsMap injective_endsMap)
open scoped Manifold ContDiff unitInterval

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

section Holonomy

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G) {M : Type} [TopologicalSpace M] (g : C(M, X))

/-- The holonomy of a path that carries the paths at its ends to one another. -/
theorem holonomy_eq_one {a b : M} {γa : Path (g a) x} {γb : Path (g b) x} {p : Path a b}
    (h : γa.Homotopic ((p.map g.continuous).trans γb)) : holonomy φ g γa γb p = 1 := by
  rw [holonomy_congr φ g h (.refl _) (.refl _), holonomy,
    ← map_one φ, FundamentalGroup.Concat.one_eq_mk_refl]
  exact congrArg φ (concatMk_congr
    ((Path.Homotopic.trans_assoc _ _ _).trans (Path.Homotopic.symm_trans _)))

/-- The holonomy for other paths at the ends. -/
theorem holonomy_change {a b : M} (γa ηa : Path (g a) x) (γb ηb : Path (g b) x) (p : Path a b) :
    holonomy φ g γa γb p = holonomy φ g γa ηa (Path.refl a) * holonomy φ g ηa ηb p *
      (holonomy φ g γb ηb (Path.refl b))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, ← holonomy_trans, ← holonomy_trans]
  exact holonomy_congr φ g (.refl _) (.refl _)
    ((Path.Homotopic.trans_refl p).trans (Path.Homotopic.refl_trans p).symm)

end Holonomy

namespace Region

variable {X : Type v'} [TopologicalSpace X] {x : X} (P : Region X x)

/-- The region with other triangles and other paths to the base point. -/
def withFaces (f : P.Index → C(stdSimplex ℝ (Fin 3), P.around.W)) (η : ∀ q, Path (P.map q) x) :
    Region X x :=
  { P with
    face := f
    path := η }

/-- **An isotopy of the triangles** of a region to others: it moves their union.  Up to homotopy there
the vertices run off the graph, and they carry the paths to the base point along. -/
structure RimIsotopy (f : P.Index → C(stdSimplex ℝ (Fin 3), P.around.W))
    (η : ∀ q, Path (P.map q) x) where
  /-- The isotopy. -/
  map : C(I × P.rim, P.rim)
  map_zero : ∀ q, map (0, q) = q
  bijective : ∀ t, Bijective fun q => map (t, q)
  face_eq : ∀ i q, f i q = map (1, P.rimFace i q)
  exists_way : ∀ i l, ∃ (h : P.face i (stdSimplex.vertex l) ∉ P.graph)
    (h' : f i (stdSimplex.vertex l) ∉ P.graph) (p : Path (⟨_, h⟩ : ↥P.graphᶜ) ⟨_, h'⟩)
    (H : C(I × I, P.rim)), (∀ t, H (0, t) = map (t, P.rimFace i (stdSimplex.vertex l))) ∧
      (∀ t, (H (1, t) : P.around.W) = p t) ∧ (∀ s, H (s, 0) = H (0, 0) ∧ H (s, 1) = H (0, 1)) ∧
        (P.path ⟨_, h⟩).Homotopic ((p.map P.map.continuous).trans (η ⟨_, h'⟩))

namespace RimIsotopy

variable {P} {f : P.Index → C(stdSimplex ℝ (Fin 3), P.around.W)} {η : ∀ q, Path (P.map q) x}

/-- A vertex that runs off the graph. -/
theorem exists_way_of_eq {map : C(I × P.rim, P.rim)} {i : P.Index} {l : Fin 3}
    (h : ∃ (h : P.face i (stdSimplex.vertex l) ∉ P.graph)
      (h' : f i (stdSimplex.vertex l) ∉ P.graph) (p : Path (⟨_, h⟩ : ↥P.graphᶜ) ⟨_, h'⟩),
      (∀ t, (p t : P.around.W) = map (t, P.rimFace i (stdSimplex.vertex l))) ∧
        (P.path ⟨_, h⟩).Homotopic ((p.map P.map.continuous).trans (η ⟨_, h'⟩))) :
    ∃ (h : P.face i (stdSimplex.vertex l) ∉ P.graph)
      (h' : f i (stdSimplex.vertex l) ∉ P.graph) (p : Path (⟨_, h⟩ : ↥P.graphᶜ) ⟨_, h'⟩)
      (H : C(I × I, P.rim)), (∀ t, H (0, t) = map (t, P.rimFace i (stdSimplex.vertex l))) ∧
        (∀ t, (H (1, t) : P.around.W) = p t) ∧ (∀ s, H (s, 0) = H (0, 0) ∧ H (s, 1) = H (0, 1)) ∧
          (P.path ⟨_, h⟩).Homotopic ((p.map P.map.continuous).trans (η ⟨_, h'⟩)) := by
  obtain ⟨h, h', p, hp, e⟩ := h
  exact ⟨h, h', p, ⟨fun z => map (z.2, P.rimFace i (stdSimplex.vertex l)), by fun_prop⟩,
    fun _ => rfl, fun t => (hp t).symm, fun _ => ⟨rfl, rfl⟩, e⟩

variable (h : P.RimIsotopy f η)

include h in
theorem rim_eq : (P.withFaces f η).rim = P.rim := by
  ext q
  constructor
  · intro hq
    obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hq
    exact (h.face_eq i p).symm ▸ (h.map _).2
  · intro hq
    obtain ⟨⟨q', hq'⟩, e⟩ := (h.bijective 1).2 ⟨q, hq⟩
    obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hq'
    exact mem_iUnion.2 ⟨i, p, (h.face_eq i p).trans (congrArg Subtype.val e)⟩

/-- A model of the region with the moved triangles. -/
def model (D : P.Model) : (P.withFaces f η).Model where
  cob := D.cob
  isEmpty_out := D.isEmpty_out
  place := D.place
  injective_place := D.injective_place
  range_place := D.range_place
  image_boundary := D.image_boundary.trans h.rim_eq.symm
  isLocalCycleAt_iff := D.isLocalCycleAt_iff

/-- The end of the isotopy as a homeomorphism. -/
def endHomeomorph [CompactSpace P.rim] : P.rim ≃ₜ (P.withFaces f η).rim :=
  (show Continuous (Equiv.ofBijective _ (h.bijective 1)) from
    h.map.continuous.comp (Continuous.prodMk_right 1)).homeoOfEquivCompactToT2.trans
      (Homeomorph.setCongr h.rim_eq.symm)

include h in
/-- **The region stays regular.** -/
theorem isRegular (hP : P.IsRegular) : (P.withFaces f η).IsRegular where
  nonempty_model := hP.nonempty_model.map h.model
  isClosedPattern := by
    obtain ⟨n, e, positive, mate, hc⟩ := hP.isClosedPattern
    have : Finite P.Index := .of_equiv _ e
    have : CompactSpace P.rim := isCompact_iff_compactSpace.1
      (isCompact_iUnion fun i => isCompact_range (P.face i).continuous)
    refine ⟨n, e, positive, mate, ?_⟩
    convert hc.comp_homeomorph h.endHomeomorph using 2 with i
    exact ContinuousMap.ext fun q => Subtype.ext (h.face_eq (e i) q)
  inner_subset := by
    rw [h.rim_eq]
    exact hP.inner_subset
  isOpen_inner := by
    rw [h.rim_eq]
    exact hP.isOpen_inner
  graph_inter_subset := by
    rw [h.rim_eq]
    exact hP.graph_inter_subset
  vertex_notMem i l := (h.exists_way i l).choose_spec.choose

/-- The isotopy on the ends of a model. -/
def endsMotion (D : P.Model) :
    C(I × ((toClosedSurface D.bare.xBase₀).carrier ⊕ (toClosedSurface D.bare.xBase₁).carrier),
      (toClosedSurface D.bare.xBase₀).carrier ⊕ (toClosedSurface D.bare.xBase₁).carrier) :=
  ⟨fun z => D.endsHomeomorph.symm (h.map (z.1, D.endsHomeomorph z.2)),
    D.endsHomeomorph.symm.continuous.comp (h.map.continuous.comp
      (continuous_fst.prodMk (D.endsHomeomorph.continuous.comp continuous_snd)))⟩

theorem endsMotion_zero (D : P.Model) (p) : h.endsMotion D (0, p) = p :=
  (congrArg D.endsHomeomorph.symm (h.map_zero _)).trans (D.endsHomeomorph.symm_apply_apply p)

/-- The isotopy extended to a model. -/
def motion (D : P.Model) : C(I × D.cob.W, D.cob.W) :=
  bordismTwist D.bordism (h.endsMotion D) (h.endsMotion_zero D)

theorem bijective_motion (D : P.Model) (t : I) : Bijective fun z => h.motion D (t, z) :=
  bijective_bordismTwist D.bordism _ _ (fun t => D.endsHomeomorph.symm.bijective.comp
    ((h.bijective t).comp D.endsHomeomorph.bijective)) t

/-- On the triangles it is the isotopy. -/
theorem place_motion (D : P.Model) (t : I) {z : D.cob.W} {q : P.rim} (hz : D.place z = q) :
    D.place (h.motion D (t, z)) = h.map (t, q) := by
  have hb : z ∈ (𝓡∂ (2 + 1)).boundary D.cob.W := (D.mem_boundary_iff z).2 (hz ▸ q.2)
  obtain ⟨p, rfl⟩ := (range_endsMap D.bordism).ge hb
  obtain rfl : D.endsHomeomorph p = q := Subtype.ext hz
  exact (congrArg D.place (bordismTwist_endsMap D.bordism _ _ t p)).trans
    (congrArg Subtype.val (D.endsHomeomorph.apply_symm_apply _))

/-- The moved embedding of a model. -/
def endPlace (D : P.Model) : C(D.cob.W, P.around.W) :=
  D.place.comp ((h.motion D).comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)))

theorem injective_endPlace (D : P.Model) : Injective (h.endPlace D) :=
  D.injective_place.comp (h.bijective_motion D 1).1

theorem endPlace_mem_iff (D : P.Model) (z : D.cob.W) :
    h.endPlace D z ∈ P.rim ↔ z ∈ (𝓡∂ (2 + 1)).boundary D.cob.W := by
  rw [D.mem_boundary_iff]
  constructor
  · intro hz
    obtain ⟨q, hq⟩ := (h.bijective 1).2 ⟨_, hz⟩
    obtain ⟨z', hz', e⟩ := D.image_boundary.ge q.2
    have e' : z' = z := (h.bijective_motion D 1).1
      (D.injective_place ((h.place_motion D 1 e).trans (congrArg Subtype.val hq)))
    exact e' ▸ e.symm ▸ q.2
  · intro hz
    exact (h.place_motion D 1 (q := ⟨_, hz⟩) rfl).symm ▸ (h.map _).2

theorem endPlace_eq_iff (D : P.Model) {z : D.cob.W} {i : P.Index} {q : stdSimplex ℝ (Fin 3)} :
    h.endPlace D z = f i q ↔ D.place z = P.face i q := by
  constructor
  · intro hz
    obtain ⟨z', -, e⟩ := D.image_boundary.ge (P.rimFace i q).2
    have e' : z' = z := (h.bijective_motion D 1).1
      (D.injective_place ((h.place_motion D 1 e).trans ((h.face_eq i q).symm.trans hz.symm)))
    exact e' ▸ e
  · intro hz
    exact (h.place_motion D 1 (q := P.rimFace i q) hz).trans (h.face_eq i q).symm

theorem range_endPlace (D : P.Model) : range (h.endPlace D) = P.carrier := by
  rw [← D.range_place]
  exact (h.bijective_motion D 1).2.range_comp D.place

/-- The way of a point in the isotopy of a model. -/
def way (D : P.Model) (z : D.cob.W) : Path z (h.motion D (1, z)) where
  toFun t := h.motion D (t, z)
  continuous_toFun := (h.motion D).continuous.comp (Continuous.prodMk_left z)
  source' := bordismTwist_zero D.bordism _ _ z
  target' := rfl

/-- Another path of a point of the triangles. -/
theorem exists_homotopic_way (D : P.Model) {z : D.cob.W} {v : P.rim} (hz : D.place z = v)
    {H : C(I × I, P.rim)} (hH : ∀ t, H (0, t) = h.map (t, v))
    (hs : ∀ s, H (s, 0) = H (0, 0) ∧ H (s, 1) = H (0, 1)) :
    ∃ w : Path z (h.motion D (1, z)), (h.way D z).Homotopic w ∧ ∀ t, D.place (w t) = H (1, t) := by
  let K : C(I × I, D.cob.W) := ⟨fun y => endsMap D.bordism (D.endsHomeomorph.symm (H y)),
    (D.bordism.inEnd.continuous.sumElim D.bordism.outEnd.continuous).comp
      (D.endsHomeomorph.symm.continuous.comp H.continuous)⟩
  have hK : ∀ y, D.place (K y) = H y := fun y =>
    congrArg Subtype.val (D.endsHomeomorph.apply_symm_apply (H y))
  have h₀ : ∀ t, K (0, t) = h.way D z t := fun t => D.injective_place
    ((hK _).trans ((congrArg Subtype.val (hH t)).trans (h.place_motion D t hz).symm))
  have h₁ : ∀ s, K (s, 0) = z := fun s => (D.injective_place ((hK _).trans
    ((congrArg Subtype.val (hs s).1).trans (hK _).symm))).trans ((h₀ 0).trans (h.way D z).source)
  have h₂ : ∀ s, K (s, 1) = h.motion D (1, z) := fun s => (D.injective_place ((hK _).trans
    ((congrArg Subtype.val (hs s).2).trans (hK _).symm))).trans ((h₀ 1).trans (h.way D z).target)
  refine ⟨⟨K.comp ((ContinuousMap.const _ 1).prodMk (.id _)), h₁ 1, h₂ 1⟩, ⟨⟨⟨K, h₀, fun _ => rfl⟩,
    fun s t ht => ?_⟩⟩, fun t => hK _⟩
  rcases ht with rfl | rfl
  · exact (h₁ s).trans (h.way D z).source.symm
  · exact (h₂ s).trans (h.way D z).target.symm

variable {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G}

/-- The degree of a moved path. -/
theorem deg_motion (D : P.Model) (ρ : PathDegree D.cob.W G) {a b : D.cob.W} (p : Path a b)
    {a' b' : D.cob.W} (p' : Path a' b') (h' : ∀ t, p' t = h.motion D (1, p t)) :
    ρ.deg p = ρ.deg (h.way D a) * ρ.deg p' * (ρ.deg (h.way D b))⁻¹ := by
  have hc : Continuous fun z => h.motion D (1, z) :=
    (h.motion D).continuous.comp (Continuous.prodMk_right 1)
  have key := ρ.deg_square ((h.motion D).comp ⟨fun z : I × I => (z.2, p z.1), by fun_prop⟩) p
    (h.way D b) (h.way D a) (p.map hc) (fun t => (h.way D (p t)).source.symm)
    (fun t => congrArg (fun w => h.motion D (t, w)) p.target.symm)
    (fun t => congrArg (fun w => h.motion D (t, w)) p.source.symm) fun _ => rfl
  rw [ρ.deg_eq_of_apply_eq p' (p.map hc) h', ← key, mul_inv_cancel_right]

variable (S : P.System φ) (D : P.Model)

theorem image_toModel_eq :
    S.toModel D '' (S.place ⁻¹' P.rim) = h.endPlace D ⁻¹' (P.withFaces f η).rim := by
  rw [S.image_toModel, h.rim_eq]
  exact Set.ext fun z => (h.endPlace_mem_iff D z).symm

open scoped Classical in
/-- The gauge of a moved system. -/
def gauge (z : D.cob.W) : G :=
  (if hz : h.endPlace D z ∉ P.graph then
      holonomy φ P.map (P.path ⟨_, hz⟩) (η ⟨_, hz⟩) (Path.refl _) else 1)⁻¹ *
    S.gauge ((S.toModel D).symm (h.motion D (1, z))) *
      ((S.degree.comap ((S.toModel D).symm : C(D.cob.W, S.Space))).deg (h.way D z))⁻¹

theorem gauge_of_notMem {z : D.cob.W} {w : P.around.W} (hz : h.endPlace D z = w)
    (hw : w ∉ P.graph) : h.gauge S D z =
      (holonomy φ P.map (P.path ⟨w, hw⟩) (η ⟨w, hw⟩) (Path.refl _))⁻¹ *
        S.gauge ((S.toModel D).symm (h.motion D (1, z))) *
          ((S.degree.comap ((S.toModel D).symm : C(D.cob.W, S.Space))).deg (h.way D z))⁻¹ := by
  subst hz
  rw [gauge, dif_pos hw]

/-- **A system moved along an isotopy of the triangles.** -/
def system : (P.withFaces f η).System φ where
  Space := D.cob.W
  place := h.endPlace D
  isEmbedding := ((h.endPlace D).continuous.isClosedEmbedding (h.injective_endPlace D)).isEmbedding
  range_place := h.range_endPlace D
  system := S.system.map (S.toModel D) (h.image_toModel_eq S D)
  isGlued := isGlued_map _ _ (h.image_toModel_eq S D) S.isGlued
  isLocalCycleAt z hz := by
    have hint : h.motion D (1, z) ∈ (𝓡∂ (2 + 1)).interior D.cob.W := by
      rw [← ModelWithCorners.compl_boundary, mem_compl_iff, D.mem_boundary_iff, ← h.rim_eq]
      exact hz
    have hc := (isFundamentalCycle_bordismTwist D.bordism _ (h.endsMotion_zero D) (fun t =>
      D.endsHomeomorph.symm.bijective.comp ((h.bijective t).comp D.endsHomeomorph.bijective)) 1
        (S.isOriented_onModel D)).2.2 _ hint
    exact (singularChainPush_comp 3 D.place _ (S.onModel D).chain).symm ▸
      (D.isLocalCycleAt_iff _ hint _).1 hc
  mem_freeFaces g := (S.mem_freeFaces_onModel D g).trans
    (exists_congr fun _ => forall_congr' fun _ => (h.endPlace_eq_iff D).symm)
  degree := S.degree.comap ((S.toModel D).symm : C(D.cob.W, S.Space))
  gauge := h.gauge S D
  gauge_vertex z i l hz := by
    obtain ⟨h₀, h₁, p, H, hH, hp, hs, hη⟩ := h.exists_way i l
    have hz' : D.place z = P.face i (stdSimplex.vertex l) := (h.endPlace_eq_iff D).1 hz
    obtain ⟨w, hw, hwH⟩ := h.exists_homotopic_way D (v := P.rimFace i (stdSimplex.vertex l)) hz' hH hs
    have hwp : ∀ t, S.place ((S.toModel D).symm (w t)) = p t := fun t =>
      (S.place_toModel_symm D _).trans ((hwH t).trans (hp t))
    have hm : ∀ t, (S.toModel D).symm (w t) ∈ P.free S.place := fun t => by
      show S.place _ ∉ P.graph
      rw [hwp]
      exact (p t).2
    let q : Path (⟨_, hm 0⟩ : P.free S.place) ⟨_, hm 1⟩ :=
      { toFun t := ⟨_, hm t⟩
        continuous_toFun := ((S.toModel D).symm.continuous.comp w.continuous).subtype_mk _
        source' := rfl
        target' := rfl }
    have e₁ := S.degree_free q
    rw [S.gauge_vertex _ i l ((hwp 0).trans (congrArg Subtype.val p.source)),
      PathDegree.deg_eq_of_apply_eq _ (q.map (P.freeMap S.place).continuous) p fun t =>
        Subtype.ext (hwp t)] at e₁
    have e₂ : (pathsDegree φ P.map P.path).deg p *
        holonomy φ P.map (P.path ⟨_, h₁⟩) (η ⟨_, h₁⟩) (Path.refl _) = 1 :=
      (holonomy_trans φ P.map _ _ _ _ _).symm.trans ((holonomy_congr φ P.map (.refl _) (.refl _)
        (Path.Homotopic.trans_refl p)).trans (holonomy_eq_one φ P.map hη))
    have e₃ : S.degree.deg ((h.way D z).map (S.toModel D).symm.continuous) = _ :=
      (S.degree.deg_congr (hw.map ((S.toModel D).symm : C(D.cob.W, S.Space)))).trans
        ((S.degree.deg_eq_of_apply_eq (w.map (S.toModel D).symm.continuous)
          (q.map continuous_subtype_val) fun _ => rfl).trans e₁)
    refine (h.gauge_of_notMem S D hz h₁).trans ((congrArg (_ * ·⁻¹) e₃).trans ?_)
    rw [eq_inv_of_mul_eq_one_left e₂, inv_one, one_mul]
    exact (congrArg (fun y => _ * (_ * S.gauge ((S.toModel D).symm y))⁻¹) w.target).trans
      (mul_inv_cancel _)
  degree_free {a b} p := by
    have hj : ∀ q : (P.withFaces f η).free (h.endPlace D),
        (S.toModel D).symm (h.motion D (1, q.1)) ∈ P.free S.place := fun q => by
      show S.place _ ∉ P.graph
      rw [S.place_toModel_symm]
      exact q.2
    have hc : Continuous fun z => h.motion D (1, z) :=
      (h.motion D).continuous.comp (Continuous.prodMk_right 1)
    let j : C((P.withFaces f η).free (h.endPlace D), P.free S.place) :=
      ⟨fun q => ⟨_, hj q⟩, ((S.toModel D).symm.continuous.comp
        (hc.comp continuous_subtype_val)).subtype_mk hj⟩
    have e₁ := S.degree_free (p.map j.continuous)
    rw [PathDegree.deg_eq_of_apply_eq _ ((p.map j.continuous).map (P.freeMap S.place).continuous)
      (p.map ((P.withFaces f η).freeMap (h.endPlace D)).continuous) fun t =>
        Subtype.ext (S.place_toModel_symm D _)] at e₁
    rw [h.deg_motion D _ _ ((p.map continuous_subtype_val).map hc) fun _ => rfl]
    rw [h.gauge_of_notMem S D rfl a.2, h.gauge_of_notMem S D rfl b.2]
    have e₂ := holonomy_change φ P.map (P.path ⟨_, a.2⟩) (η ⟨_, a.2⟩) (P.path ⟨_, b.2⟩)
      (η ⟨_, b.2⟩) (p.map ((P.withFaces f η).freeMap (h.endPlace D)).continuous)
    refine (congrArg (_ * · * _) (e₁.trans (congrArg (_ * · * _) e₂))).trans ?_
    simp only [mul_assoc, mul_inv_rev, inv_inv]
    rfl

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  [Nonempty R.Label] {Ψ Ψ' : (P.around.W → R.Label) → (P.around.W → ℕ) → k}
  (hΨ : ∀ ⦃χ χ' s s'⦄,
    (∀ i m, χ (P.face i (sideMiddlePoint m)) = χ' (f i (sideMiddlePoint m))) →
      (∀ i, s (P.face i stdSimplex.barycenter) = s' (f i stdSimplex.barycenter)) →
        Ψ χ s = Ψ' χ' s')

/-- Values on a system read on the moved triangles. -/
theorem extend_endPlace {A : Type*} (hP : P.IsRegular) (χ : S.Space → A) (χ₀ : P.around.W → A)
    (i : P.Index) (q : stdSimplex ℝ (Fin 3)) :
    extend (h.endPlace D) (χ ∘ (S.toModel D).symm) χ₀ (f i q) =
      extend S.place χ χ₀ (P.face i q) := by
  obtain ⟨z, hz : _ = P.face i q⟩ := D.range_place.ge (hP.rim_subset (P.rimFace i q).2)
  rw [← (h.endPlace_eq_iff D).2 hz, (h.injective_endPlace D).extend_apply, ← hz,
    ← S.place_toModel_symm D, S.isEmbedding.injective.extend_apply]
  rfl

include hΨ in
/-- The sum of a moved system. -/
theorem value_system (hP : P.IsRegular) : (h.system S D).value R Ψ' = S.value R Ψ := by
  refine (systemSumWith_map S.system (S.toModel D) (h.image_toModel_eq S D) (ρ₁ := S.degree)
    _ _ _ _ _ _ S.isGlued (fun p => PathDegree.deg_eq_of_apply_eq _ _ _ fun t =>
      ((S.toModel D).symm_apply_apply _).symm) _).trans ?_
  exact congrArg (systemSumWith _ _ _ _ _ _ _ _) (funext₂ fun χ s => (hΨ
    (fun i m => (h.extend_endPlace S D hP χ _ i _).symm)
    fun i => (h.extend_endPlace S D hP s _ i _).symm).symm)

include h hΨ in
/-- **The state sum does not change along an isotopy of the triangles** if labels and states move
with them. -/
theorem sum_eq (hP : P.IsRegular) (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (hw : P.IsWeight R Ψ)
    (hw' : (P.withFaces f η).IsWeight R Ψ') :
    (P.withFaces f η).sum φ R Ψ' = P.sum φ R Ψ := by
  obtain ⟨S, -⟩ := hP.exists_system φ
  obtain ⟨D⟩ := hP.nonempty_model
  rw [sum_eq_value hP hγ hc S hw, sum_eq_value (h.isRegular hP) hγ hc (h.system S D) hw',
    h.value_system S D hΨ hP]

end RimIsotopy

end Region

end FurtherTheorems.GraphHQFT

end
