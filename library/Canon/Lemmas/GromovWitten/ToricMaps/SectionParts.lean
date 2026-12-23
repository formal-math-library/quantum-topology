/-
The sections of the tangent bundle along a fixed map to a toric threefold.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Nodes
import Canon.Lemmas.GromovWitten.FixedMaps.AssemblySections
import Canon.Lemmas.GromovWitten.ToricMaps.Assembly
import Canon.Lemmas.GromovWitten.ToricMaps.EndValues
import Canon.Lemmas.GromovWitten.ToricMaps.TangentPoles

/-!
# Sections of the tangent bundle along an assembled map

Let `F` be a map from a nodal curve `D` to a toric threefold `X` that is assembled along a graph.  A
section of `F^*TX` is constant on the curves of the vertices.  So it is given by a vector at every
vertex and its restrictions to the spheres of the edges, which agree at the ends of the edges.

## Main definitions

* `GromovWitten.ToricTriangulation.MapGraph.IsAssembly.sectionParts`: the values at the vertices and
  the restrictions to the spheres.
* `GromovWitten.ToricTriangulation.MapGraph.IsAssembly.sectionEquiv`: the space `H⁰(D, F^*TX)` is
  the kernel of the difference at the ends.

## Main results

* `GromovWitten.ToricTriangulation.MapGraph.IsAssembly.sectionParts_tangentSectionAction`
-/

open Filter Function Set Topology RiemannSurface Canon.Models.RiemannSphereOnePoint
  StableMappingClass.Moduli
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation}

/-- The coefficients of a section agree at the branches of a node. -/
theorem apply_eq_of_mem_nodePairs {n : ℕ} {D : NodalCurve n} {F : D.carrier → X.ComplexPoints}
    {w : Fin X.numTriangles → Fin 3 → D.carrier → ℂ} (hw : w ∈ tangentSections D.node F)
    {z : Sym2 D.carrier} (hz : z ∈ D.nodePairs) {x y : D.carrier} (hx : x ∈ z) (hy : y ∈ z)
    (σ : Fin X.numTriangles) (l : Fin 3) : w σ l x = w σ l y := by
  obtain ⟨k, rfl⟩ := hz
  have h := hw.2.2 σ l k
  rcases Sym2.mem_iff.1 hx with rfl | rfl <;> rcases Sym2.mem_iff.1 hy with rfl | rfl
  exacts [rfl, h, h.symm, rfl]

namespace MapGraph

open FixedMaps CurveGraph

variable {V E : Type} [DecidableEq V] {n : ℕ} {Γ : X.MapGraph V E n}
  {C : ∀ v, StableNodalCurve (Γ.genus v) (Γ.numPoints v)} {D : NodalCurve n}
  {F : D.carrier → X.ComplexPoints} {i : ∀ v, (C v).carrier → D.carrier}
  {j : E → OnePoint ℂ → D.carrier}

variable (Γ i j) in
/-- The points of a joined curve **at a vertex**: those of the curve of the vertex, and the ends of
the spheres there. -/
def vertexSet (v : V) : Set D.carrier :=
  {y | ¬ Γ.IsPoint v ∧ y ∈ range (i v)} ∪
    {y | ∃ s, Γ.slotVertex (.inl s) = v ∧ j s.1 (endPoint s.2) = y}

/-- There is a point at every vertex. -/
theorem nonempty_vertexSet (hp : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v) (v : V) :
    (vertexSet Γ i j v).Nonempty := by
  by_cases hv : Γ.IsPoint v
  · obtain ⟨s, hs⟩ := hp v hv
    exact ⟨_, .inr ⟨s, hs, rfl⟩⟩
  · obtain ⟨z⟩ := (C v).connected.toNonempty
    exact ⟨_, .inl ⟨hv, z.out, rfl⟩⟩

namespace IsAssembly

variable (hA : Γ.IsAssembly C D F i j)
include hA

/-- A node lies at a vertex. -/
theorem exists_mem_vertexSet {z : Sym2 D.carrier} (hz : z ∈ D.nodePairs) :
    ∃ v, ∀ y ∈ z, y ∈ vertexSet Γ i j v := by
  obtain ⟨v, hv, z, -, rfl⟩ | ⟨v, x, s, hv, hs, rfl⟩ | ⟨s, t, -, hst, hv, rfl⟩ :=
    (hA.mem_nodePairs z).1 hz
  · refine ⟨v, fun y hy => ?_⟩
    obtain ⟨x, -, rfl⟩ := Sym2.mem_map.1 hy
    exact .inl ⟨hv, x, rfl⟩
  · refine ⟨v, fun y hy => ?_⟩
    rcases Sym2.mem_iff.1 hy with rfl | rfl
    exacts [.inl ⟨hv, _, rfl⟩, .inr ⟨s, slotVertex_of_getElem? hs, rfl⟩]
  · refine ⟨Γ.ends s.1 s.2, fun y hy => ?_⟩
    rcases Sym2.mem_iff.1 hy with rfl | rfl
    exacts [.inr ⟨s, rfl, rfl⟩, .inr ⟨t, hst.symm, rfl⟩]

/-- The points at a vertex are mapped to its fixed point. -/
theorem apply_of_mem_vertexSet {v : V} {y : D.carrier} (hy : y ∈ vertexSet Γ i j v) :
    F y = X.fixedPoint (Γ.place v) := by
  rcases hy with ⟨hv, x, rfl⟩ | ⟨s, rfl, rfl⟩
  · exact hA.apply_curve v hv x
  · rw [hA.apply_cover, coverMap_endPoint]
    rfl

/-- **A section is constant on the curves of the vertices.** -/
theorem section_curve_eq {w : Fin X.numTriangles → Fin 3 → D.carrier → ℂ}
    (hw : w ∈ tangentSections D.node F) {v : V} (hv : ¬ Γ.IsPoint v) (σ : Fin X.numTriangles)
    (l : Fin 3) (x y : (C v).carrier) : w σ l (i v x) = w σ l (i v y) := by
  have h (x : (C v).carrier) : F (i v x) ∈ (chart σ).source ↔ Γ.place v = σ := by
    rw [hA.apply_curve v hv]
    exact fixedPoint_mem_source
  by_cases hσ : Γ.place v = σ
  · exact eq_of_mdifferentiable (C v) (f := w σ l ∘ i v)
      (fun x => ((hw.1 σ l (i v x)).1 ((h x).2 hσ)).comp x ((hA.curve v hv).1 x))
      (fun k => apply_eq_of_mem_nodePairs hw ((hA.mem_nodePairs _).2
        (.inl ⟨v, hv, _, ⟨k, rfl⟩, rfl⟩)) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) σ l) x y
  · rw [(hw.1 σ l _).2 (mt (h x).1 hσ), (hw.1 σ l _).2 (mt (h y).1 hσ)]

/-- **A section has one value at a vertex**: on the curve and at the ends of the spheres. -/
theorem section_eq_of_mem_vertexSet {w : Fin X.numTriangles → Fin 3 → D.carrier → ℂ}
    (hw : w ∈ tangentSections D.node F) {v : V} {x y : D.carrier} (hx : x ∈ vertexSet Γ i j v)
    (hy : y ∈ vertexSet Γ i j v) (σ : Fin X.numTriangles) (l : Fin 3) : w σ l x = w σ l y := by
  by_cases hv : Γ.IsPoint v
  · obtain ⟨s, hs, rfl⟩ := hx.resolve_left fun h => h.1 hv
    obtain ⟨t, ht, rfl⟩ := hy.resolve_left fun h => h.1 hv
    rcases eq_or_ne s t with rfl | h
    · rfl
    · exact apply_eq_of_mem_nodePairs hw
        ((hA.mem_nodePairs _).2 (.inr (.inr ⟨s, t, h, hs.trans ht.symm, hs ▸ hv, rfl⟩)))
        (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) σ l
  · have key {x} (hx : x ∈ vertexSet Γ i j v) (y) : w σ l x = w σ l (i v y) := by
      rcases hx with ⟨-, x, rfl⟩ | ⟨s, rfl, rfl⟩
      · exact hA.section_curve_eq hw hv σ l x y
      · obtain ⟨z, hz, hs⟩ := exists_getElem?_slots (Γ := Γ.toCurveGraph) (.inl s)
        rw [← numPoints_of_not_isPoint hv] at hz
        rw [hA.section_curve_eq hw hv σ l y ((C _).mark ⟨z, hz⟩)]
        exact apply_eq_of_mem_nodePairs hw ((hA.mem_nodePairs _).2 (.inr (.inl
          ⟨_, ⟨z, hz⟩, s, hv, hs, rfl⟩))) (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) σ l
    obtain ⟨z⟩ := (C v).connected.toNonempty
    rw [key hx z.out, key hy z.out]

/-- The restriction of a section to the sphere of an edge is a section there. -/
theorem section_cover_mem {w : Fin X.numTriangles → Fin 3 → D.carrier → ℂ}
    (hw : w ∈ tangentSections D.node F) (k : E) :
    (fun σ l z => w σ l (j k z)) ∈ Γ.coverSections k := by
  refine ⟨fun σ l z => ?_, fun σ τ z => ?_, fun _ _ => isEmptyElim⟩
  · rw [← hA.apply_cover]
    exact ⟨fun h => ((hw.1 σ l (j k z)).1 h).comp z ((hA.cover k).1 z), (hw.1 σ l (j k z)).2⟩
  · rw [← hA.apply_cover]
    exact hw.2.1 σ τ (j k z)

/-- The **parts of a section**: its values at the vertices, in the frames of their triangles, and
its restrictions to the spheres. -/
def sectionParts (hp : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v) :
    tangentSections D.node F →ₗ[ℂ] (V → Fin 3 → ℂ) × ∀ k, Γ.coverSections k where
  toFun w := (fun v l => w.1 (Γ.place v) l (nonempty_vertexSet (i := i) (j := j) hp v).some,
    fun k => ⟨_, hA.section_cover_mem w.2 k⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (hp : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v)

/-- The value at a vertex may be taken at any of its points. -/
theorem sectionParts_fst_eq (w : tangentSections D.node F) {v : V} {y : D.carrier}
    (hy : y ∈ vertexSet Γ i j v) (l : Fin 3) :
    (hA.sectionParts hp w).1 v l = w.1 (Γ.place v) l y :=
  hA.section_eq_of_mem_vertexSet w.2 (nonempty_vertexSet hp v).some_mem hy _ l

/-- The parts of a section agree at the ends of the edges. -/
theorem endDifference_sectionParts (w : tangentSections D.node F) :
    Γ.endDifference (hA.sectionParts hp w) = 0 :=
  funext₂ fun s l => sub_eq_zero.2 (hA.sectionParts_fst_eq hp w (.inr ⟨s, rfl, rfl⟩) l).symm

/-- **Sections with given parts** exist if these agree at the ends of the edges. -/
theorem exists_sectionParts_eq {x : (V → Fin 3 → ℂ) × ∀ k, Γ.coverSections k}
    (hx : Γ.endDifference x = 0) : ∃ w, hA.sectionParts hp w = x := by
  set e := Equiv.ofBijective _ hA.bijective
  have hei (v : {v // ¬ Γ.IsPoint v}) (x : (C v).carrier) : e (.inl ⟨v, x⟩) = i v x := rfl
  have hej (k : E) (z : OnePoint ℂ) : e (.inr ⟨k, z⟩) = j k z := rfl
  obtain ⟨w, hi, hj⟩ : ∃ w : Fin X.numTriangles → Fin 3 → D.carrier → ℂ,
      (∀ v, ¬ Γ.IsPoint v → ∀ σ l y, w σ l (i v y) = if Γ.place v = σ then x.1 v l else 0) ∧
        ∀ k σ l z, w σ l (j k z) = (x.2 k).1 σ l z := by
    refine ⟨fun σ l y => Sum.elim (fun p => if Γ.place p.1 = σ then x.1 p.1 l else 0)
      (fun p => (x.2 p.1).1 σ l p.2) (e.symm y), fun v hv σ l y => ?_, fun k σ l z => ?_⟩
    · simp only [← hei ⟨v, hv⟩, Equiv.symm_apply_apply, Sum.elim_inl]
    · simp only [← hej, Equiv.symm_apply_apply, Sum.elim_inr]
  have hcov (y : D.carrier) : (∃ v, ¬ Γ.IsPoint v ∧ ∃ x, i v x = y) ∨ ∃ k z, j k z = y := by
    obtain ⟨⟨v, x⟩ | ⟨k, z⟩, rfl⟩ := e.surjective y
    exacts [.inl ⟨v, v.2, x, (hei v x).symm⟩, .inr ⟨k, z, (hej k z).symm⟩]
  have hv {v y} (hy : y ∈ vertexSet Γ i j v) (σ l) :
      w σ l y = if Γ.place v = σ then x.1 v l else 0 := by
    rcases hy with ⟨hv, y, rfl⟩ | ⟨s, rfl, rfl⟩
    · exact hi v hv σ l y
    · rw [hj]
      split_ifs with h
      · subst h
        exact sub_eq_zero.1 (congrFun (congrFun hx s) l)
      · refine ((x.2 s.1).2.1 σ l _).2 ?_
        rw [coverMap_endPoint]
        exact fun h' => h (fixedPoint_mem_source.1 h')
  have hs {v : V} (hv : ¬ Γ.IsPoint v) (x : (C v).carrier) (σ) :
      F (i v x) ∈ (chart σ).source ↔ Γ.place v = σ := by
    rw [hA.apply_curve v hv]
    exact fixedPoint_mem_source
  have hw : w ∈ tangentSections D.node F := by
    refine ⟨fun σ l y => ?_, fun σ τ y hσ hτ => ?_, fun σ l k => ?_⟩
    · obtain ⟨v, hv, y, rfl⟩ | ⟨k, z, rfl⟩ := hcov y
      · obtain ⟨h1, h2⟩ := hA.curve v hv
        refine ⟨fun _ => mdifferentiableAt_of_comp h1 h2 ?_, fun h => ?_⟩
        · exact mdifferentiableAt_const.congr_of_eventuallyEq
            (Eventually.of_forall fun x => hi v hv σ l x)
        · rw [hi v hv, if_neg (mt (hs hv y σ).2 h)]
      · obtain ⟨h1, h2⟩ := hA.cover k
        rw [hA.apply_cover]
        refine ⟨fun h => mdifferentiableAt_of_comp h1 h2 ?_, fun h => ?_⟩
        · exact (((x.2 k).2.1 σ l z).1 h).congr_of_eventuallyEq
            (Eventually.of_forall fun z => hj k σ l z)
        · rw [hj]
          exact ((x.2 k).2.1 σ l z).2 h
    · obtain ⟨v, hv, y, rfl⟩ | ⟨k, z, rfl⟩ := hcov y
      · obtain rfl := (hs hv y σ).1 hσ
        obtain rfl := (hs hv y τ).1 hτ
        rw [changeOfFrame_self]
        rfl
      · simp only [hj]
        rw [hA.apply_cover] at hσ hτ ⊢
        exact (x.2 k).2.2.1 σ τ z hσ hτ
    · obtain ⟨v, h⟩ := hA.exists_mem_vertexSet ⟨k, rfl⟩
      rw [hv (h _ (Sym2.mem_mk_left _ _)), hv (h _ (Sym2.mem_mk_right _ _))]
  refine ⟨⟨w, hw⟩, Prod.ext (funext₂ fun v l => ?_) (funext fun k => Subtype.ext
    (funext₂ fun σ l => funext fun z => hj k σ l z))⟩
  exact (hv (nonempty_vertexSet hp v).some_mem _ l).trans (if_pos rfl)

/-- A section is zero if its parts are. -/
theorem injective_sectionParts : Injective (hA.sectionParts hp) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw =>
    Subtype.ext (funext₂ fun σ l => funext fun y => ?_)
  obtain ⟨⟨v, x⟩ | ⟨k, z⟩, rfl⟩ := hA.bijective.2 y
  · change w.1 σ l (i v x) = 0
    by_cases hσ : Γ.place v = σ
    · subst hσ
      rw [← hA.sectionParts_fst_eq hp w (.inl ⟨v.2, x, rfl⟩) l, hw]
      rfl
    · refine (w.2.1 σ l _).2 ?_
      rw [hA.apply_curve v v.2]
      exact fun h => hσ (fixedPoint_mem_source.1 h)
  · exact congrFun (congrFun (congrFun (congrArg Subtype.val (congrFun (congrArg Prod.snd hw) k)) σ)
      l) z

/-- **The sections of `F^*TX`** are the vectors at the vertices and sections on the spheres that
agree at the ends of the edges. -/
def sectionEquiv : tangentSections D.node F ≃ₗ[ℂ] LinearMap.ker Γ.endDifference :=
  .ofBijective ((hA.sectionParts hp).codRestrict _ (hA.endDifference_sectionParts hp))
    ⟨fun _ _ h => hA.injective_sectionParts hp (congrArg Subtype.val h), fun x =>
      (hA.exists_sectionParts_eq hp x.2).imp fun _ h => Subtype.ext h⟩

variable {S : Set D.carrier} {u : Fin 3 → ℂ} {ξ : atlas ℂ D.carrier → ℂ → ℂ}

/-- **The torus acts on the parts of a section.** -/
theorem sectionParts_tangentSectionAction (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) F)
    (hξ : IsTorusField D.node F u ξ) (hr : IsRotation S j (Γ.speed u) ξ)
    (w : tangentSections D.node F) : hA.sectionParts hp (tangentSectionAction hF hξ w) =
      Γ.partAction u (hA.sectionParts hp w) := by
  have h2 : (hA.sectionParts hp (tangentSectionAction hF hξ w)).2 =
      (Γ.partAction u (hA.sectionParts hp w)).2 := by
    funext k
    refine Subtype.ext (funext₂ fun σ l => funext fun z => ?_)
    by_cases hz : F (j k z) ∈ (chart σ).source
    · refine (tangentSectionAction_apply hF hξ w l hz).trans (Eq.trans ?_
        (tangentSectionAction_apply (mdifferentiable_coverMap k) (isTorusField_coverMap u k)
          ((hA.sectionParts hp w).2 k) l (hA.apply_cover k z ▸ hz)).symm)
      rw [← fieldDerivative_tensorMap (hr.mdifferentiable k) (hr.isOpenEmbedding k) hr.mem.1
        ((w.2.1 σ l _).1 hz), hr.tensorMap_eq]
      rfl
    · exact (((tangentSectionAction hF hξ w).2.1 σ l _).2 hz).trans
        (((Γ.coverAction u k ((hA.sectionParts hp w).2 k)).2.1 σ l z).2
          (hA.apply_cover k z ▸ hz)).symm
  refine Prod.ext (funext fun v => ?_) h2
  by_cases hv : Γ.IsPoint v
  · obtain ⟨s, hs⟩ := hp v hv
    obtain rfl : Γ.ends s.1 s.2 = v := hs
    have h (w : tangentSections D.node F) : (hA.sectionParts hp w).1 (Γ.ends s.1 s.2) =
        Γ.endValue s ((hA.sectionParts hp w).2 s.1) :=
      (sub_eq_zero.1 (congrFun (hA.endDifference_sectionParts hp w) s)).symm
    rw [h, h2]
    exact (endValue_coverAction u s _).trans (congrArg (X.torusField u _) (h w).symm)
  · obtain ⟨z⟩ := (C v).connected.toNonempty
    have hy : i v z.out ∈ vertexSet Γ i j v := .inl ⟨hv, z.out, rfl⟩
    funext l
    have hs : F (i v z.out) ∈ (chart (Γ.place v)).source := by
      rw [hA.apply_curve v hv, fixedPoint_mem_source]
    rw [hA.sectionParts_fst_eq hp _ hy, tangentSectionAction_apply hF hξ w l hs,
      ← hA.sectionParts_fst_eq hp _ hy, fieldDerivative, hr.eq_zero, zero_mul, sub_zero]
    · rfl
    · rintro k ⟨x, hx⟩
      refine hA.curve_ne_cover hv z.out k x ?_
      rw [hx]
      exact ((chartAt ℂ _).left_inv (mem_chart_source ℂ _)).symm

end IsAssembly

end MapGraph

end GromovWitten.ToricTriangulation
