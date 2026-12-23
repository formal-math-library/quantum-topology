/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Existence
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Degree
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Region

/-!
# Regular regions have systems, and all of them have one state sum

A smooth model of a regular region carries a glued oriented system whose free faces are the
triangles.  Every system in the region is carried to the model by a homeomorphism, where the sums
of two systems with one closed pattern of free faces are equal.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.Model.bordism`: the bordism of a model.
* `FurtherTheorems.GraphHQFT.Region.Model.endsHomeomorph`: its ends are the union of the triangles.
* `FurtherTheorems.GraphHQFT.Region.System.toModel`: the space of a system is that of the model.

## Main results

* `FurtherTheorems.GraphHQFT.Region.IsRegular.exists_system`: regular regions have systems.
* `FurtherTheorems.GraphHQFT.Region.System.value_eq`: the sums of two systems are equal.
* `FurtherTheorems.GraphHQFT.Region.sum_eq_value`: the state sum of a region by any system.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface AlgebraicTopology
open FieldTheoryResults.Orbifold (faceMapping freeFaces endsMap range_endsMap injective_endsMap)
open scoped Manifold ContDiff

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x}

namespace Model

variable (D : P.Model)

/-- The model over a point. -/
def bare : XCobordism.{0} PUnit.{1} PUnit.unit 2 :=
  { D.cob with
    charMap := ContinuousMap.const _ PUnit.unit
    charMap_basepoint₀ := fun _ _ => rfl
    charMap_basepoint₁ := fun _ _ => rfl }

/-- The bordism of a model. -/
def bordism : BordismB (toClosedSurface D.bare.xBase₀) (toClosedSurface D.bare.xBase₁) :=
  cobordismBordism D.bare

/-- The points of the boundary of a model are those over the triangles. -/
theorem mem_boundary_iff (z : D.cob.W) :
    z ∈ (𝓡∂ (2 + 1)).boundary D.cob.W ↔ D.place z ∈ P.rim := by
  rw [← D.image_boundary, D.injective_place.mem_set_image]

theorem isEmbedding_place : Topology.IsEmbedding D.place :=
  (D.place.continuous.isClosedEmbedding D.injective_place).isEmbedding

/-- Values on the triangles are those on the boundary of the model. -/
theorem extend_place_face (i : P.Index) (q : stdSimplex ℝ (Fin 3)) {A : Type*}
    {χ χ' : D.cob.W → A} (χ₀ : P.around.W → A)
    (h : EqOn χ χ' ((𝓡∂ (2 + 1)).boundary D.cob.W)) :
    extend D.place χ χ₀ (P.face i q) = extend D.place χ' χ₀ (P.face i q) := by
  obtain ⟨z, hz, ez⟩ := D.image_boundary.ge
    (mem_iUnion.2 ⟨i, mem_range_self q⟩ : P.face i q ∈ P.rim)
  rw [← ez, D.injective_place.extend_apply, D.injective_place.extend_apply, h hz]

theorem place_endsMap_mem (p) : D.place (endsMap D.bordism p) ∈ P.rim :=
  (D.mem_boundary_iff _).1 ((range_endsMap D.bordism).le (mem_range_self p))

/-- The ends of a model are the union of the triangles. -/
def endsHomeomorph : (toClosedSurface D.bare.xBase₀).carrier ⊕
    (toClosedSurface D.bare.xBase₁).carrier ≃ₜ P.rim :=
  (show Continuous (Equiv.ofBijective (fun p => (⟨D.place (endsMap D.bordism p),
      D.place_endsMap_mem p⟩ : P.rim))
      ⟨fun a b h => injective_endsMap D.bordism (D.injective_place (congrArg Subtype.val h)),
        fun ⟨q, hq⟩ => by
          obtain ⟨z, hz, rfl⟩ := D.image_boundary.ge hq
          obtain ⟨p, rfl⟩ := (range_endsMap D.bordism).ge hz
          exact ⟨p, rfl⟩⟩) from
    (D.place.continuous.comp (D.bordism.inEnd.continuous.sumElim
      D.bordism.outEnd.continuous)).subtype_mk _).homeoOfEquivCompactToT2

theorem coe_endsHomeomorph (p) :
    (D.endsHomeomorph p : P.around.W) = D.place (endsMap D.bordism p) :=
  rfl

end Model

variable {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G}

theorem barycenter_ne_zero (l : Fin 3) : (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) l ≠ 0 :=
  (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'

/-- The triangles of a regular region are different and lie in it. -/
theorem IsRegular.isProper (hP : P.IsRegular) : P.IsProper where
  rim_subset := by
    obtain ⟨D⟩ := hP.nonempty_model
    rw [← D.image_boundary, ← D.range_place]
    exact image_subset_range _ _
  injective_face i i' h := by
    obtain ⟨n, e, positive, mate, hc⟩ := hP.isClosedPattern
    have key : ∀ {z z'}, Relation.EqvGen (EdgeStep mate) z z' →
        z = z' ∨ (∃ l, z.2 l = 0) ∧ ∃ l, z'.2 l = 0 := fun {z z'} hz => by
      induction hz with
      | rel z z' hz =>
        obtain ⟨l, q, hq, rfl⟩ := hz
        exact Or.inr ⟨⟨l, by rw [hq]; exact stdSimplex.map_succAbove_apply_self l q⟩,
          _, stdSimplex.map_succAbove_apply_self _ q⟩
      | refl z => exact Or.inl rfl
      | symm z z' _ ih => exact ih.imp Eq.symm And.symm
      | trans z z' z'' _ _ ih ih' =>
        rcases ih with rfl | ih
        · exact ih'
        · rcases ih' with rfl | ih'
          · exact Or.inr ih
          · exact Or.inr ⟨ih.1, ih'.2⟩
    rcases key (hc.glued (e.symm i, stdSimplex.barycenter) (e.symm i', stdSimplex.barycenter)
      (Subtype.ext (by simp [rimFace, h]))) with h | ⟨⟨l, hl⟩, -⟩
    · exact e.symm.injective (Prod.ext_iff.1 h).1
    · exact absurd hl (barycenter_ne_zero l)

theorem IsRegular.rim_subset (hP : P.IsRegular) : P.rim ⊆ P.carrier :=
  hP.isProper.rim_subset

section

variable (S : P.System φ)

/-- Every triangle is a free face of a system. -/
theorem System.exists_faceMapping_eq (hP : P.IsProper) (i : P.Index) :
    ∃ a, S.system.mate a = none ∧ ∀ q, S.place (faceMapping S.system a q) = P.face i q := by
  have h : ∀ q, ∃ z, S.place z = P.face i q := fun q => by
    have := hP.rim_subset (mem_iUnion.2 ⟨i, mem_range_self q⟩)
    rwa [← S.range_place] at this
  choose f hf using h
  obtain ⟨a, ha, e⟩ := (S.mem_freeFaces f).2 ⟨i, hf⟩
  exact ⟨a, ha, fun q => e ▸ hf q⟩

include S in
/-- **An inner point of a triangle lies in this triangle only.** -/
theorem System.eq_of_face_eq (hP : P.IsProper) {i i' : P.Index} {y y' : stdSimplex ℝ (Fin 3)}
    (hy : ∀ l, y l ≠ 0) (h : P.face i y = P.face i' y') : i = i' ∧ y = y' := by
  obtain ⟨a, ha, hai⟩ := S.exists_faceMapping_eq hP i
  obtain ⟨b, hb, hbi⟩ := S.exists_faceMapping_eq hP i'
  have h0 : ∀ r, stdSimplex.map a.2.succAbove y r = 0 → r = a.2 := fun r hr => by
    by_contra hne
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hne
    exact hy l ((stdSimplex.map_succAbove_apply a.2 y l).symm.trans hr)
  have hcard : (Finset.univ.filter fun r => stdSimplex.map a.2.succAbove y r = 0).card ≤ 1 :=
    Finset.card_le_one.2 fun r hr r' hr' =>
      (h0 r (Finset.mem_filter.1 hr).2).trans (h0 r' (Finset.mem_filter.1 hr').2).symm
  obtain ⟨e₁, e₂⟩ := eq_face_of_cell_eq hb hcard
    (S.isEmbedding.injective ((hai y).trans (h.trans (hbi y').symm)))
  have hab : a = b := Prod.ext e₁
    (h0 b.2 (e₂ ▸ stdSimplex.map_succAbove_apply_self b.2 y')).symm
  subst hab
  refine ⟨hP.injective_face (ContinuousMap.ext fun q => (hai q).symm.trans (hbi q)),
    stdSimplex.ext (funext fun l => ?_)⟩
  have := congrArg (fun z : stdSimplex ℝ (Fin 4) => z (a.2.succAbove l)) e₂
  exact (stdSimplex.map_succAbove_apply a.2 y l).symm.trans
    (this.trans (stdSimplex.map_succAbove_apply a.2 y' l))

/-- A vertex of a system over the triangles is over a vertex of one. -/
theorem System.exists_vertex_eq (hP : P.IsProper) {v : S.Space} (hv : v ∈ S.system.vertexPoints)
    (h : S.place v ∈ P.rim) : ∃ i l, S.place v = P.face i (stdSimplex.vertex l) := by
  obtain ⟨i, q, hq⟩ := mem_iUnion.1 h
  obtain ⟨a, -, ha⟩ := S.exists_faceMapping_eq hP i
  obtain ⟨t, r, rfl⟩ := S.system.mem_vertexPoints.1 hv
  have e : S.system.cell t (stdSimplex.vertex r) =
      S.system.cell a.1 (stdSimplex.map a.2.succAbove q) :=
    S.isEmbedding.injective (hq.symm.trans (ha q).symm)
  obtain ⟨K, hK, eK⟩ := (exists_cellCentre_of_eqvGen
    (S.isGlued (t, stdSimplex.vertex r) (a.1, stdSimplex.map a.2.succAbove q) e) Nat.one_pos).1
    ⟨{r}, Finset.card_singleton r, (FieldTheoryResults.Orbifold.cellCentre_singleton r).symm⟩
  obtain ⟨T, hT, rfl⟩ :=
    exists_of_map_succAbove_eq_cellCentre (Finset.card_pos.1 (hK ▸ Nat.one_pos)) eK
  obtain ⟨l, rfl⟩ := Finset.card_eq_one.1 (hT.trans hK)
  exact ⟨i, l, by rw [← hq, FieldTheoryResults.Orbifold.cellCentre_singleton]⟩

/-- The vertices of a system in a regular region are off the graph. -/
theorem System.vertex_notMem (hP : P.IsRegular) {v : S.Space} (hv : v ∈ S.system.vertexPoints) :
    S.place v ∉ P.graph := fun h => by
  obtain ⟨i, l, e⟩ := S.exists_vertex_eq hP.isProper hv
    (hP.graph_inter_subset ⟨h, S.range_place ▸ mem_range_self v⟩)
  exact hP.vertex_notMem i l (e ▸ h)

end

/-- The points of a model over the graph are on the boundary. -/
theorem Model.preimage_graph_subset (hP : P.IsRegular) (D : P.Model) :
    D.place ⁻¹' P.graph ⊆ (𝓡∂ (2 + 1)).boundary D.cob.W := fun z hz =>
  (D.mem_boundary_iff z).2 (hP.graph_inter_subset ⟨hz, D.range_place ▸ mem_range_self z⟩)

/-- A model has a glued oriented system with the triangles as free faces. -/
theorem Model.exists_system (hP : P.IsRegular) (D : P.Model) :
    ∃ U : TetraSystem D.cob.W ((𝓡∂ (2 + 1)).boundary D.cob.W), U.IsGlued ∧
      U.IsOriented D.cob.orientation.toOrientation ∧
      ∀ f, f ∈ freeFaces U ↔ ∃ i, ∀ q, D.place (f q) = P.face i q := by
  obtain ⟨n, e, positive, mate, h⟩ := hP.isClosedPattern
  have : IsEmpty (toClosedSurface D.bare.xBase₁).carrier := D.isEmpty_out
  let u : (toClosedSurface D.bare.xBase₀).carrier ≃ₜ P.rim :=
    (Homeomorph.sumEmpty _ _).symm.trans D.endsHomeomorph
  have hu : ∀ i q, D.place (D.bordism.inEnd (u.symm (P.rimFace i q))) = P.face i q := fun i q =>
    congrArg Subtype.val (u.apply_symm_apply (P.rimFace i q))
  obtain ⟨τ'⟩ := nonempty_orderedTriangulation (toClosedSurface D.bare.xBase₁)
  obtain ⟨U, hU, hUo, hUf⟩ :=
    exists_system_of_closedPattern D.bordism (h.comp_homeomorph u.symm) τ'
  refine ⟨U, hU, hUo, fun f => (Set.ext_iff.1 hUf f).trans ?_⟩
  constructor
  · rintro (⟨i, rfl⟩ | ⟨r, -⟩)
    · exact ⟨e i, hu (e i)⟩
    · exact isEmptyElim (r.toSingular stdSimplex.barycenter)
  · rintro ⟨i, hi⟩
    refine .inl ⟨e.symm i, funext fun q => D.injective_place (Eq.trans ?_ (hi q).symm)⟩
    rw [← hu i q]
    simp

/-- **Regular regions have systems**, and the gauge may be one. -/
theorem IsRegular.exists_system (hP : P.IsRegular) (φ : FundamentalGroup.Concat X x ≃* G) :
    ∃ S : P.System φ, ∀ z, S.gauge z = 1 := by
  obtain ⟨D⟩ := hP.nonempty_model
  obtain ⟨U, hU, hUo, hUf⟩ := D.exists_system hP
  have hB : (𝓡∂ (2 + 1)).boundary D.cob.W = D.place ⁻¹' P.rim := Set.ext D.mem_boundary_iff
  have hloc : ∀ z, D.place z ∉ P.rim → Manifold.IsLocalCycleAt
      P.around.orientation.toOrientation (singularChainPush 3 D.place U.chain) (D.place z) :=
    fun z hz => by
      have hz' : z ∈ (𝓡∂ (2 + 1)).interior D.cob.W := by
        rwa [← ModelWithCorners.compl_boundary, mem_compl_iff, D.mem_boundary_iff]
      exact (D.isLocalCycleAt_iff z hz' _).1 (hUo.2.2 z hz')
  obtain ⟨g, η, hη⟩ := exists_pathsDegree_extend (V := D.bordism) (D.preimage_graph_subset hP) φ
    (P.map.comp (P.freeMap D.place)) fun q => P.path (P.freeMap D.place q)
  obtain ⟨T, hT, hTl, hTf⟩ : ∃ T : TetraSystem D.cob.W (D.place ⁻¹' P.rim), T.IsGlued ∧
      (∀ z, D.place z ∉ P.rim → Manifold.IsLocalCycleAt P.around.orientation.toOrientation
        (singularChainPush 3 D.place T.chain) (D.place z)) ∧
      ∀ f, f ∈ freeFaces T ↔ ∃ i, ∀ q, D.place (f q) = P.face i q :=
    hB ▸ ⟨U, hU, hloc, hUf⟩
  exact ⟨{
    Space := D.cob.W
    place := D.place
    isEmbedding := D.isEmbedding_place
    range_place := D.range_place
    system := T
    isGlued := hT
    isLocalCycleAt := hTl
    mem_freeFaces := hTf
    degree := pathsDegree φ g η
    gauge _ := 1
    gauge_vertex _ _ _ _ := rfl
    degree_free p := (hη p).trans (by rw [inv_one, one_mul, mul_one]; rfl) }, fun _ => rfl⟩

section

variable (S : P.System φ) (D : P.Model)

/-- The space of a system is that of the model. -/
def System.toModel : S.Space ≃ₜ D.cob.W :=
  S.isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr
    (S.range_place.trans D.range_place.symm)).trans D.isEmbedding_place.toHomeomorph.symm)

theorem System.place_toModel (z : S.Space) : D.place (S.toModel D z) = S.place z :=
  congrArg Subtype.val (D.isEmbedding_place.toHomeomorph.apply_symm_apply
    (Homeomorph.setCongr (S.range_place.trans D.range_place.symm)
      (S.isEmbedding.toHomeomorph z)))

theorem System.place_toModel_symm (w : D.cob.W) : S.place ((S.toModel D).symm w) = D.place w := by
  rw [← S.place_toModel D, Homeomorph.apply_symm_apply]

/-- Values on the space of a system read on the manifold around, and through the model. -/
theorem System.extend_place_toModel {A : Type*} (χ : S.Space → A) (χ₀ : P.around.W → A) :
    extend D.place (χ ∘ (S.toModel D).symm) χ₀ = extend S.place χ χ₀ :=
  (extend_comp_symm D.injective_place (S.toModel D).toEquiv χ χ₀).trans
    (congrArg (extend · χ χ₀) (funext (S.place_toModel D)))

theorem System.image_toModel :
    S.toModel D '' (S.place ⁻¹' P.rim) = (𝓡∂ (2 + 1)).boundary D.cob.W := by
  ext w
  rw [D.mem_boundary_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rwa [place_toModel]
  · intro hw
    exact ⟨(S.toModel D).symm w, by rwa [mem_preimage, place_toModel_symm],
      (S.toModel D).apply_symm_apply w⟩

/-- A system carried to the model. -/
def System.onModel : TetraSystem D.cob.W ((𝓡∂ (2 + 1)).boundary D.cob.W) :=
  S.system.map (S.toModel D) (S.image_toModel D)

theorem System.isGlued_onModel : (S.onModel D).IsGlued :=
  isGlued_map _ _ (S.image_toModel D) S.isGlued

theorem System.mem_freeFaces_onModel (f : stdSimplex ℝ (Fin 3) → D.cob.W) :
    f ∈ freeFaces (S.onModel D) ↔ ∃ i, ∀ q, D.place (f q) = P.face i q := by
  refine (Set.ext_iff.1 (freeFaces_map (T := S.system) (h := S.toModel D)
    (hB := S.image_toModel D)) f).trans ?_
  constructor
  · rintro ⟨f', hf', rfl⟩
    obtain ⟨i, hi⟩ := (S.mem_freeFaces f').1 hf'
    exact ⟨i, fun q => (S.place_toModel D _).trans (hi q)⟩
  · rintro ⟨i, hi⟩
    refine ⟨fun q => (S.toModel D).symm (f q), (S.mem_freeFaces _).2 ⟨i, fun q => ?_⟩,
      funext fun q => (S.toModel D).apply_symm_apply _⟩
    rw [place_toModel_symm, hi]

theorem System.isOriented_onModel :
    (S.onModel D).IsOriented D.cob.orientation.toOrientation := by
  refine Manifold.isFundamentalCycle_iff.2 ⟨finrank_euclideanSpace_fin,
    (S.onModel D).boundary_chain_mem ((𝓡∂ 3).isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0)),
    fun z hz => (D.isLocalCycleAt_iff z hz _).2 ?_⟩
  have hz' : D.place z ∉ P.rim := fun h =>
    disjoint_left.1 ((𝓡∂ (2 + 1)).disjoint_interior_boundary (M := D.cob.W)) hz
      ((D.mem_boundary_iff z).2 h)
  have e : (S.onModel D).chain =
      singularChainPush 3 (S.toModel D : C(S.Space, D.cob.W)) S.system.chain := by
    simp [onModel, TetraSystem.chain, TetraSystem.map, map_sum, singularChainPush_single_ofMap]
    rfl
  have e' : singularChainPush 3 D.place (S.onModel D).chain =
      singularChainPush 3 S.place S.system.chain := by
    rw [e, ← singularChainPush_comp]
    exact congrArg (fun f => singularChainPush 3 f S.system.chain)
      (ContinuousMap.ext (S.place_toModel D))
  have h := S.isLocalCycleAt ((S.toModel D).symm z) (by rwa [place_toModel_symm])
  rwa [place_toModel_symm, ← e'] at h

/-- The degrees of a system read on the model, between points off the graph. -/
theorem System.deg_onModel (hP : P.IsRegular) {g : C(D.cob.W, X)} {η : ∀ p, Path (g p) x}
    (hη : ∀ {a b : P.free D.place} (p : Path a b),
      (pathsDegree φ g η).deg (p.map continuous_subtype_val) =
        (pathsDegree φ P.map P.path).deg (p.map (P.freeMap D.place).continuous))
    {a b : D.cob.W} (ha : D.place a ∉ P.graph) (hb : D.place b ∉ P.graph) (p : Path a b) :
    ((pathsDegree φ g η).gauge fun w => S.gauge ((S.toModel D).symm w)).deg p =
      S.degree.deg (p.map (S.toModel D).symm.continuous) := by
  refine deg_eq_of_forall_free (V := D.bordism) (D.preimage_graph_subset hP)
    (ρ' := S.degree.comap ((S.toModel D).symm : C(D.cob.W, S.Space)))
    (fun {a b} p => (PathDegree.gauge_deg _ _ _).trans ((congrArg (_ * · * _) (hη p)).trans ?_))
    ha hb p
  have hj : ∀ q : P.free D.place, (S.toModel D).symm q.1 ∈ P.free S.place := fun q => by
    show S.place _ ∉ P.graph
    rw [place_toModel_symm]
    exact q.2
  let j : C(P.free D.place, P.free S.place) :=
    ⟨fun q => ⟨(S.toModel D).symm q.1, hj q⟩,
      ((S.toModel D).symm.continuous.comp continuous_subtype_val).subtype_mk hj⟩
  refine Eq.trans ?_ (S.degree_free (p.map j.continuous)).symm
  exact congrArg (_ * · * _) (PathDegree.deg_eq_of_apply_eq _ _ _ fun t =>
    Subtype.ext (S.place_toModel_symm D _).symm)

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  [Nonempty R.Label]

/-- The state sum of a system read on the model. -/
theorem System.value_eq_onModel (hP : P.IsRegular) {g : C(D.cob.W, X)} {η : ∀ p, Path (g p) x}
    (hη : ∀ {a b : P.free D.place} (p : Path a b),
      (pathsDegree φ g η).deg (p.map continuous_subtype_val) =
        (pathsDegree φ P.map P.path).deg (p.map (P.freeMap D.place).continuous))
    (Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k) :
    S.value R Ψ = systemSumWith ((pathsDegree φ g η).gauge fun w => S.gauge ((S.toModel D).symm w))
      (S.onModel D) R.gp R.gn R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e)) R.weight
      (PivotalCategoryB.categoryDim k (R.S 1)) fun χ s =>
        Ψ (extend D.place χ fun _ => Classical.arbitrary R.Label)
          (extend D.place s fun _ => 0) := by
  set e := S.toModel D
  have hv : ∀ t a, D.place ((S.onModel D).cell t (stdSimplex.vertex a)) ∉ P.graph :=
    fun t a h => S.vertex_notMem hP (S.system.mem_vertexPoints.2 ⟨t, a, rfl⟩)
      ((S.place_toModel D _) ▸ h)
  have hdeg : ∀ t a b, ((pathsDegree φ g η).gauge fun w => S.gauge (e.symm w)).deg
      ((S.onModel D).edge t a b) =
        (S.degree.comap (e.symm : C(D.cob.W, S.Space))).deg ((S.onModel D).edge t a b) :=
    fun t a b => S.deg_onModel D hP hη (hv t a) (hv t b) _
  rw [systemSumWith_congr_degree _ _ _ _ _ _ _ (S.isGlued_onModel D) hdeg]
  refine Eq.trans ?_ (systemSumWith_map S.system e (S.image_toModel D) (ρ₁ := S.degree) _ _ _ _ _ _
    S.isGlued (fun p => ?_) _).symm
  · refine congrArg (systemSumWith _ _ _ _ _ _ _ _) (funext₂ fun χ s => ?_)
    exact congrArg₂ Ψ (S.extend_place_toModel D χ _).symm (S.extend_place_toModel D s _).symm
  · exact PathDegree.deg_eq_of_apply_eq _ _ _ fun t => (e.symm_apply_apply _).symm

/-- The free faces of a system on the model. -/
theorem System.freeFaces_onModel {n : ℕ} (e : Fin n ≃ P.Index) :
    freeFaces (S.onModel D) = range fun i =>
      endsMap D.bordism ∘ ((D.endsHomeomorph.symm : C(_, _)).comp (P.rimFace (e i))) := by
  have hu : ∀ i q, D.place (endsMap D.bordism (D.endsHomeomorph.symm (P.rimFace i q))) =
      P.face i q := fun i q =>
    congrArg Subtype.val (D.endsHomeomorph.apply_symm_apply (P.rimFace i q))
  refine Set.ext fun f => (S.mem_freeFaces_onModel D f).trans ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    refine ⟨e.symm i, funext fun q => D.injective_place (Eq.trans ?_ (hi q).symm)⟩
    rw [← hu i q]
    simp
  · rintro ⟨i, rfl⟩
    exact ⟨e i, hu (e i)⟩

/-- **The sums of two systems in a regular region are equal.** -/
theorem System.value_eq (hP : P.IsRegular) (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (S S' : P.System φ)
    {Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k} (hΨ : P.IsWeight R Ψ) :
    S.value R Ψ = S'.value R Ψ := by
  obtain ⟨D⟩ := hP.nonempty_model
  obtain ⟨n, e, positive, mate, h⟩ := hP.isClosedPattern
  obtain ⟨g, η, hη⟩ := exists_pathsDegree_extend (V := D.bordism) (D.preimage_graph_subset hP) φ
    (P.map.comp (P.freeMap D.place)) fun q => P.path (P.freeMap D.place q)
  have key := fun S : P.System φ => systemSumWith_congr_freeFaces (V := D.bordism) φ R hγ hc
    (h.comp_homeomorph D.endsHomeomorph.symm) (S'.isGlued_onModel D) (S'.isOriented_onModel D)
    (S.isGlued_onModel D) (S.isOriented_onModel D) (S'.freeFaces_onModel D e)
    (S.freeFaces_onModel D e) g η (fun w => S.gauge ((S.toModel D).symm w))
    (fun a ha i => by
      obtain ⟨j, hj⟩ := (S'.mem_freeFaces_onModel D _).1 ⟨a, ha, rfl⟩
      exact S.gauge_vertex _ j i ((S.place_toModel_symm D _).trans (hj _)))
    (Ψ := fun χ s => Ψ (extend D.place χ fun _ => Classical.arbitrary R.Label)
      (extend D.place s fun _ => 0))
    fun χ χ' s s' hχ hs => hΨ (fun i _ => D.extend_place_face i _ _ hχ) fun i =>
      D.extend_place_face i _ _ hs
  rw [S.value_eq_onModel D hP hη, S'.value_eq_onModel D hP hη]
  exact (key S).symm.trans (key S')

end

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  [Nonempty R.Label]

/-- **The state sum of a regular region is that of any system in it.** -/
theorem sum_eq_value (hP : P.IsRegular) (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (S : P.System φ)
    {Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k} (hΨ : P.IsWeight R Ψ) :
    P.sum φ R Ψ = S.value R Ψ :=
  (dif_pos ⟨S⟩).trans (System.value_eq hP hγ hc _ S hΨ)

end FurtherTheorems.GraphHQFT.Region

end
