/-
The differentials with values in the pulled back cotangent bundle on the parts of a joined curve.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Nodes
import Canon.Lemmas.GromovWitten.FixedMaps.MarkResidueLimit
import Canon.Lemmas.GromovWitten.ToricMaps.EndForms
import Canon.Lemmas.GromovWitten.ToricMaps.JoinedMap
import Canon.Lemmas.GromovWitten.ToricSpace.TangentPullback

/-!
# Differentials on a joined curve with values in the cotangent bundle

Let `f` be a stable map to the toric threefold `X` that is given along a graph.  A regular
differential of its curve with values in `f^*T^*X` is given by its restrictions to the curves at the
vertices and to the spheres of the edges.  The map is constant on the curves at the vertices, so
there the restriction consists of three differentials with simple poles where edges end.

## Main definitions

* `GromovWitten.CurveGraph.JoinedCurve.endSet`: the branches of the nodes and the ends of the edges.
* `GromovWitten.ToricTriangulation.MapGraph.vertexForm`: the restriction to the curve of a vertex.
* `GromovWitten.ToricTriangulation.MapGraph.coverForm`: the restriction to a sphere.

## Main results

* `GromovWitten.ToricTriangulation.MapGraph.hasSimpleResidue_vertexForm`: the residues at a node are
  opposite.
* `GromovWitten.ToricTriangulation.MapGraph.coverForm_mem_coverForms`: the residues at every vertex
  add up to zero.
-/

open Filter Function Set Topology Canon.Models.RiemannSphereOnePoint
open StableMappingClass.Moduli RiemannSurface
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

open FixedMaps (endPoint)

namespace ToricTriangulation

variable {X : ToricTriangulation} {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [RiemannSurface Y] [Finite κ] {node : κ → Y × Y} {f : Y → X.ComplexPoints}
  {θ : Fin X.numTriangles → Fin 3 → atlas ℂ Y → ℂ → ℂ}

/-- The set off which the coefficients of a regular differential are zero is open. -/
theorem isOpen_preimage_source_diff (hf : Continuous f) (σ : Fin X.numTriangles) :
    IsOpen (f ⁻¹' (chart σ).source \ branches node) :=
  (isOpen_preimage_source hf σ).sdiff ((finite_range _).union (finite_range _)).isClosed

/-- A regular differential has a residue at every point, which is zero off the nodes. -/
theorem exists_hasSimpleResidue_of_mem_tangentForms (hθ : θ ∈ tangentForms node f)
    (hf : Continuous f) {σ : Fin X.numTriangles} {y : Y} (hy : f y ∈ (chart σ).source) (l : Fin 3) :
    ∃ r, HasSimpleResidue (θ σ l) y r ∧ (y ∉ branches node → r = 0) := by
  by_cases hb : y ∈ branches node
  · exact (hθ.1.2.2 σ l y hb hy).imp fun r h => ⟨h, fun h' => absurd hb h'⟩
  · refine ⟨0, ?_, fun _ => rfl⟩
    set e : atlas ℂ Y := ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩
    have h1 := ((hθ.1.1 σ l e e).1.continuousOn.continuousAt
      ((e.1.isOpen_inter_preimage_symm (isOpen_preimage_source_diff hf σ)).mem_nhds
        ⟨mem_chart_target ℂ y, by
          rw [mem_preimage, e.1.left_inv (mem_chart_source ℂ y)]
          exact ⟨hy, hb⟩⟩)).tendsto
    have h2 := ((continuous_sub_right (chartAt ℂ y y)).tendsto _).mul h1
    rw [sub_self, zero_mul] at h2
    exact h2.mono_left nhdsWithin_le_nhds

/-- A regular differential is zero if it is so off a finite set. -/
theorem eq_zero_of_mem_tangentForms (hθ : θ ∈ tangentForms node f) (hf : Continuous f) {S : Set Y}
    (hS : S.Finite) (h : ∀ σ l (e : atlas ℂ Y), ∀ z ∈ e.1.target, e.1.symm z ∉ S → θ σ l e z = 0) :
    θ = 0 := by
  funext σ l e z
  by_cases hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (f ⁻¹' (chart σ).source \ branches node)
  · have hc := ((hθ.1.1 σ l e e).1.continuousOn.continuousAt
      ((e.1.isOpen_inter_preimage_symm (isOpen_preimage_source_diff hf σ)).mem_nhds hz)).tendsto
    refine tendsto_nhds_unique (hc.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ)))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((e.1.continuousAt_symm hz.1).preimage_mem_nhds
      ((hS.sdiff (t := {e.1.symm z})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)),
      mem_nhdsWithin_of_mem_nhds (e.1.open_target.mem_nhds hz.1), self_mem_nhdsWithin]
      with w h1 h2 h3
    exact (h σ l e w h2 fun h4 => h1 ⟨h4, fun h5 => h3 (e.1.symm.injOn h2 hz.1 h5)⟩).symm
  · exact (hθ.1.1 σ l e e).2.1 hz

end ToricTriangulation

namespace CurveGraph.JoinedCurve

variable {V E : Type} [DecidableEq V] {n : ℕ} {Γ : CurveGraph V E n} (A : JoinedCurve Γ)

/-- The branches of the nodes and the ends of the edges. -/
def endSet : Set A.domain.carrier :=
  branches A.domain.node ∪ range fun s : E × Bool => A.cover s.1 (endPoint s.2)

theorem finite_endSet [Finite E] : A.endSet.Finite :=
  ((finite_range _).union (finite_range _)).union (finite_range _)

theorem curve_preimage_endSet {v : V} (hv : ¬ Γ.IsPoint v) :
    A.curve v ⁻¹' A.endSet = branches (A.part v).node ∪ (A.part v).mark '' Γ.endMarks v := by
  ext x
  rw [mem_preimage, endSet, mem_union, A.isJoined.mem_branches_curve hv, or_iff_left]
  rintro ⟨s, hs⟩
  exact A.isJoined.curve_ne_cover hv x _ _ hs.symm

theorem cover_preimage_endSet (k : E) :
    A.cover k ⁻¹' A.endSet = {((0 : ℂ) : OnePoint ℂ), ∞} := by
  ext z
  constructor
  · rintro (h | ⟨s, hs⟩)
    · obtain ⟨s, rfl⟩ := A.isJoined.exists_eq_endPoint h
      cases s <;> simp [endPoint]
    · rw [← (A.isJoined.cover_injective hs).2]
      obtain ⟨k', s⟩ := s
      cases s <;> simp [endPoint]
  · rintro (rfl | rfl)
    exacts [.inr ⟨(k, false), rfl⟩, .inr ⟨(k, true), rfl⟩]

end CurveGraph.JoinedCurve

namespace CurveGraph

variable {V E : Type} [DecidableEq V] {n : ℕ} {Γ : CurveGraph V E n} {v : V}

/-- The **end of an edge** at a marked point of the curve of a vertex. -/
def markEnd (x : Γ.endMarks v) : E × Bool :=
  (mem_endMarks.1 x.2).choose

theorem getElem?_markEnd (x : Γ.endMarks v) : (Γ.slots v)[(x : ℕ)]? = some (.inl (markEnd x)) :=
  (mem_endMarks.1 x.2).choose_spec

/-- The edges that end at a vertex with a curve do so at its marked points. -/
theorem sum_markEnd [Fintype E] {M : Type*} [AddCommMonoid M] (hv : ¬ Γ.IsPoint v)
    (f : E × Bool → M) : ∑ x : Γ.endMarks v, f (markEnd x) = ∑ s ∈ Γ.edgeEnds v, f s := by
  refine Finset.sum_bij (fun x _ => markEnd x)
    (fun x _ => mem_edgeEnds.2 (slotVertex_of_getElem? (getElem?_markEnd x)))
    (fun x _ y _ h => ?_) (fun s hs => ?_) fun _ _ => rfl
  · refine Subtype.ext (Fin.ext ((List.getElem?_inj (by
      rw [← numPoints_of_not_isPoint hv]; exact x.1.2) nodup_slots).1 ?_))
    rw [getElem?_markEnd, getElem?_markEnd, h]
  · obtain ⟨x, hx, hsx⟩ := exists_getElem?_slots (Γ := Γ) (.inl s)
    rw [slotVertex_inl, mem_edgeEnds.1 hs] at hx hsx
    rw [← numPoints_of_not_isPoint hv] at hx
    have hx' : ⟨x, hx⟩ ∈ Γ.endMarks v := mem_endMarks.2 ⟨s, hsx⟩
    refine ⟨⟨⟨x, hx⟩, hx'⟩, Finset.mem_univ _, ?_⟩
    exact Sum.inl_injective (Option.some_injective _ ((getElem?_markEnd ⟨⟨x, hx⟩, hx'⟩).symm.trans
      hsx))

/-- At a point where two edges meet no other edge ends. -/
theorem edgeEnds_eq_pair [Fintype E] [DecidableEq E] {s t : E × Bool}
    (hs : Γ.IsPoint (Γ.ends s.1 s.2)) (hst : s ≠ t) (h : Γ.ends s.1 s.2 = Γ.ends t.1 t.2) :
    Γ.edgeEnds (Γ.ends s.1 s.2) = {s, t} := by
  ext r
  rw [mem_edgeEnds, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hr => ?_, ?_⟩
  · have h1 := eq_or_eq_of_isPoint hs (x := .inl s) (y := .inl t) (z := .inl r) rfl h.symm hr
      (Sum.inl_injective.ne hst)
    exact h1.imp (fun h => Sum.inl_injective h) fun h => Sum.inl_injective h
  · rintro (rfl | rfl)
    exacts [rfl, h.symm]

theorem edgeEnds_eq_singleton [Fintype E] {s : E × Bool}
    (h : ¬ ∃ t, s ≠ t ∧ Γ.ends s.1 s.2 = Γ.ends t.1 t.2) :
    Γ.edgeEnds (Γ.ends s.1 s.2) = {s} := by
  ext r
  rw [mem_edgeEnds, Finset.mem_singleton]
  exact ⟨fun hr => by_contra fun h' => h ⟨r, Ne.symm h', hr.symm⟩, fun h => h ▸ rfl⟩

end CurveGraph

namespace ToricTriangulation.MapGraph

variable {X : ToricTriangulation} {V E : Type} [DecidableEq V] {n : ℕ} (L : X.MapGraph V E n)
  (A : CurveGraph.JoinedCurve L.toCurveGraph)

/-- The branches of the nodes and the ends of the edges are mapped to fixed points. -/
theorem exists_toMap_eq_fixedPoint {y : A.domain.carrier} (hy : y ∈ A.endSet) :
    ∃ σ, L.toMap A y = X.fixedPoint σ := by
  obtain ⟨⟨v, x⟩ | ⟨k, z⟩, rfl⟩ := A.isJoined.bijective.2 y
  · exact ⟨_, toMap_curve A v.2 x⟩
  · have hz : z ∈ A.cover k ⁻¹' A.endSet := hy
    rw [A.cover_preimage_endSet] at hz
    obtain rfl | rfl := hz
    · exact ⟨_, (toMap_cover A k _).trans (coverMap_endPoint k false)⟩
    · exact ⟨_, (toMap_cover A k _).trans (coverMap_endPoint k true)⟩

/-- They lie in the chart of one triangle only. -/
theorem eq_of_toMap_mem_source {y : A.domain.carrier} (hy : y ∈ A.endSet)
    {σ τ : Fin X.numTriangles} (hσ : L.toMap A y ∈ (chart σ).source)
    (hτ : L.toMap A y ∈ (chart τ).source) : σ = τ := by
  obtain ⟨ρ, hρ⟩ := L.exists_toMap_eq_fixedPoint A hy
  rw [hρ, fixedPoint_mem_source] at hσ hτ
  rw [← hσ, hτ]

theorem toMap_curve_mem_source {v : V} (hv : ¬ L.IsPoint v) (x : (A.part v).carrier) :
    L.toMap A (A.curve v x) ∈ (chart (L.place v)).source := by
  rw [toMap_curve A hv, fixedPoint_mem_source]

theorem toMap_endPoint_mem_source (s : E × Bool) :
    L.toMap A (A.cover s.1 (endPoint s.2)) ∈ (chart (L.place (L.ends s.1 s.2))).source := by
  rw [toMap_cover, coverMap_endPoint, fixedPoint_mem_source]

/-- **The restriction to the curve of a vertex**, in the frame of its triangle. -/
def vertexForm {v : V} (hv : ¬ L.IsPoint v) (l : Fin 3) :
    tangentForms A.domain.node (L.toMap A) →ₗ[ℂ]
      poleForms (A.part v).node ((A.part v).mark '' L.endMarks v) :=
  (pullForm (A.curve v) ∘ₗ LinearMap.proj l ∘ₗ LinearMap.proj (L.place v) ∘ₗ
    Submodule.subtype _).codRestrict _ fun θ => by
    obtain ⟨h1, h2⟩ := A.isJoined.curve v hv
    have := nonempty_carrier (A.part v)
    have hc := (L.mdifferentiable_toMap A).continuous
    refine ⟨?_, fun k => ?_, fun x _ => ?_⟩
    · have h := pullForm_mem_formsOn h2 h1 (isOpen_preimage_source_diff hc (L.place v))
        (θ.2.1.1 (L.place v) l)
      have hset : A.curve v ⁻¹' (L.toMap A ⁻¹' (chart (L.place v)).source \
          branches A.domain.node) =
            (branches (A.part v).node ∪ (A.part v).mark '' L.endMarks v)ᶜ := ext fun x =>
        (and_iff_right (L.toMap_curve_mem_source A hv x)).trans
          (not_congr (A.isJoined.mem_branches_curve hv))
      exact hset ▸ h
    · have hk : s(A.curve v ((A.part v).node k).1, A.curve v ((A.part v).node k).2) ∈
          A.domain.nodePairs := (A.isJoined.mem_nodePairs _).2 (.inl ⟨v, hv, _, ⟨k, rfl⟩, rfl⟩)
      exact (exists_opposite_tangentResidues (L.toMap_node A) θ.2 hk
        (L.toMap_curve_mem_source A hv _) l).imp fun r h =>
          ⟨h.1.pullForm h2 h1 (θ.2.1.1 _ _), h.2.pullForm h2 h1 (θ.2.1.1 _ _)⟩
    · exact (exists_hasSimpleResidue_of_mem_tangentForms θ.2 hc
        (L.toMap_curve_mem_source A hv x) l).imp fun r h => h.1.pullForm h2 h1 (θ.2.1.1 _ _)

theorem coe_vertexForm {v : V} (hv : ¬ L.IsPoint v) (l : Fin 3)
    (θ : tangentForms A.domain.node (L.toMap A)) :
    (L.vertexForm A hv l θ : atlas ℂ (A.part v).carrier → ℂ → ℂ) =
      pullForm (A.curve v) (θ.1 (L.place v) l) :=
  rfl

section

variable [Finite E]

theorem indicator_pullForm_mem_sphereForms (k : E) (θ : tangentForms A.domain.node (L.toMap A)) :
    (fun σ l e => (e.1.symm ⁻¹' {((0 : ℂ) : OnePoint ℂ), ∞}ᶜ).indicator
      (pullForm (A.cover k) (θ.1 σ l) e)) ∈ L.sphereForms k := by
  obtain ⟨h1, h2⟩ := A.isJoined.cover k
  have hc := (L.mdifferentiable_toMap A).continuous
  obtain ⟨θ', hθ', heq⟩ := exists_mem_tangentPoleForms A.finite_endSet subset_union_left
    (fun x hx σ τ => L.eq_of_toMap_mem_source A hx) θ.2 fun σ l x _ hσ =>
      (exists_hasSimpleResidue_of_mem_tangentForms θ.2 hc hσ l).imp fun r h => h.1
  have h3 := pullForm_mem_tangentPoleForms hθ' A.finite_endSet.isClosed hc h2 h1
  rw [A.cover_preimage_endSet, show L.toMap A ∘ A.cover k = L.coverMap k from
    funext (toMap_cover A k)] at h3
  refine (congrArg (· ∈ L.sphereForms k) (funext₂ fun σ l => funext₂ fun e z => ?_)).mpr h3
  by_cases hz : e.1.symm z ∈ ({((0 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ))
  · exact (indicator_of_notMem (s := e.1.symm ⁻¹' {((0 : ℂ) : OnePoint ℂ), ∞}ᶜ) (fun h => h hz)
      _).trans ((h3.1 σ l e e).2.1 fun h => h.2.2 hz).symm
  · refine (indicator_of_mem (s := e.1.symm ⁻¹' {((0 : ℂ) : OnePoint ℂ), ∞}ᶜ) hz _).trans
      (pullForm_congr fun e' he' => (heq σ l e' _ ?_).symm)
    rwa [e'.1.left_inv he', ← mem_preimage, A.cover_preimage_endSet]

/-- **The restriction to a sphere**, set to zero at the ends. -/
def coverForm (k : E) : tangentForms A.domain.node (L.toMap A) →ₗ[ℂ] L.sphereForms k where
  toFun θ := ⟨_, L.indicator_pullForm_mem_sphereForms A k θ⟩
  map_add' _ _ := Subtype.ext <| funext₂ fun _ _ => funext fun e =>
    (congrArg _ (congrFun (map_add (pullForm (A.cover k)) _ _) e)).trans (indicator_add ..)
  map_smul' c _ := Subtype.ext <| funext₂ fun _ _ => funext fun e =>
    (congrArg _ (congrFun (map_smul (pullForm (A.cover k)) c _) e)).trans
      (indicator_const_smul _ c _)

theorem coverForm_apply (k : E) (θ : tangentForms A.domain.node (L.toMap A))
    (σ : Fin X.numTriangles) (l : Fin 3) (e : atlas ℂ (OnePoint ℂ)) {z : ℂ}
    (hz : e.1.symm z ∉ ({((0 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ))) :
    (L.coverForm A k θ).1 σ l e z = pullForm (A.cover k) (θ.1 σ l) e z :=
  indicator_of_mem (s := e.1.symm ⁻¹' {((0 : ℂ) : OnePoint ℂ), ∞}ᶜ) hz _

variable {L A}

/-- **The residue at an end of an edge** is that of the differential. -/
theorem endResidue_coverForm {s : E × Bool} {l : Fin 3} {θ : tangentForms A.domain.node (L.toMap A)}
    {r : ℂ} (hr : HasSimpleResidue (θ.1 (L.place (L.ends s.1 s.2)) l)
      (A.cover s.1 (endPoint s.2)) r) : L.endResidue s l (L.coverForm A s.1 θ) = r := by
  obtain ⟨h1, h2⟩ := A.isJoined.cover s.1
  exact (L.hasSimpleResidue_endResidue s l _).unique (hasSimpleResidue_congr (toFinite _)
    (fun e z _ hz => L.coverForm_apply A s.1 θ _ l e hz) (hr.pullForm h2 h1 (θ.2.1.1 _ _)))

variable (L A)

/-- **The residue at a marked point** where an edge ends is opposite to that at the end. -/
theorem hasSimpleResidue_vertexForm {v : V} (hv : ¬ L.IsPoint v) {x : Fin (L.numPoints v)}
    {s : E × Bool} (hs : (L.slots v)[(x : ℕ)]? = some (.inl s)) (l : Fin 3)
    (θ : tangentForms A.domain.node (L.toMap A)) :
    HasSimpleResidue (L.vertexForm A hv l θ : atlas ℂ (A.part v).carrier → ℂ → ℂ)
      ((A.part v).mark x) (-L.endResidue s l (L.coverForm A s.1 θ)) := by
  obtain ⟨h1, h2⟩ := A.isJoined.curve v hv
  have := nonempty_carrier (A.part v)
  obtain ⟨r, h3, h4⟩ := exists_opposite_tangentResidues (L.toMap_node A) θ.2
    ((A.isJoined.mem_nodePairs _).2 (.inr (.inl ⟨v, x, s, hv, hs, rfl⟩)))
    (L.toMap_curve_mem_source A hv _) l
  have hsv : L.ends s.1 s.2 = v := CurveGraph.slotVertex_of_getElem? hs
  rw [endResidue_coverForm (hsv ▸ h4), neg_neg]
  exact h3.pullForm h2 h1 (θ.2.1.1 _ _)

end

section

variable [Fintype E]

/-- **The residues at every vertex add up to zero.** -/
theorem coverForm_mem_coverForms (θ : tangentForms A.domain.node (L.toMap A)) :
    (fun k => L.coverForm A k θ) ∈ L.coverForms := by
  classical
  refine mem_coverForms.2 fun v l => ?_
  by_cases hv : L.IsPoint v
  · obtain h | ⟨s, hs⟩ := (L.edgeEnds v).eq_empty_or_nonempty
    · rw [h, Finset.sum_empty]
    obtain rfl : L.ends s.1 s.2 = v := CurveGraph.mem_edgeEnds.1 hs
    by_cases ht : ∃ t, s ≠ t ∧ L.ends s.1 s.2 = L.ends t.1 t.2
    · obtain ⟨t, hst, hvt⟩ := ht
      rw [CurveGraph.edgeEnds_eq_pair hv hst hvt, Finset.sum_pair hst]
      obtain ⟨r, h1, h2⟩ := exists_opposite_tangentResidues (L.toMap_node A) θ.2
        ((A.isJoined.mem_nodePairs _).2 (.inr (.inr ⟨s, t, hst, hvt, hv, rfl⟩)))
        (L.toMap_endPoint_mem_source A s) l
      rw [endResidue_coverForm h1, endResidue_coverForm (hvt ▸ h2), add_neg_cancel]
    · rw [CurveGraph.edgeEnds_eq_singleton ht, Finset.sum_singleton]
      obtain ⟨r, h1, h2⟩ := exists_hasSimpleResidue_of_mem_tangentForms θ.2
        (L.mdifferentiable_toMap A).continuous (L.toMap_endPoint_mem_source A s) l
      rw [endResidue_coverForm h1]
      exact h2 (A.isJoined.mem_branches_cover.not.2 (not_or.2 ⟨not_not.2 hv, ht⟩))
  · rw [← CurveGraph.sum_markEnd hv, ← neg_eq_zero, ← Finset.sum_neg_distrib]
    have h := sum_residue_marks (L.vertexForm A hv l θ).2
      (r := fun x => if hx : x ∈ L.endMarks v then
        -L.endResidue (CurveGraph.markEnd ⟨x, hx⟩) l (L.coverForm A _ θ) else 0) fun x hx => by
      rw [dif_pos hx]
      exact L.hasSimpleResidue_vertexForm A hv (CurveGraph.getElem?_markEnd ⟨x, hx⟩) l θ
    rw [← h, ← Finset.sum_coe_sort (L.endMarks v)]
    exact Finset.sum_congr rfl fun x _ => by rw [dif_pos x.2]

end

end ToricTriangulation.MapGraph

end GromovWitten
