/-
A differential with values in the pulled back cotangent bundle is given by its restrictions.
-/
import Canon.Lemmas.GromovWitten.ToricMaps.FormParts

/-!
# The coordinates of a differential on a joined curve

Let `f` be a stable map to the toric threefold `X` that is given along a graph.  The regular
differentials of its curve with values in `f^*T^*X` are given by three regular differentials of the
curve at every vertex and by differentials on the spheres whose residues at every vertex add up to
zero.  These are arbitrary.

## Main definitions

* `GromovWitten.ToricTriangulation.MapGraph.vertexPart`: the differentials at the vertices.
* `GromovWitten.ToricTriangulation.MapGraph.coverPart`: the differentials on the spheres.
* `GromovWitten.ToricTriangulation.MapGraph.formParts`: the isomorphism.

## Main results

* `GromovWitten.ToricTriangulation.MapGraph.vertexForm_eq_poleSum`: the restriction to the curve of
  a vertex is given by the two parts.
* `GromovWitten.ToricTriangulation.MapGraph.exists_vertexForm_eq`: differentials on the parts whose
  residues fit together come from one of the whole curve.
-/

open Filter Function Set Topology Canon.Models.RiemannSphereOnePoint
open StableMappingClass.Moduli RiemannSurface
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

open FixedMaps (endPoint laterMarks poleSum markResidue markResidue_poleSum
  hasSimpleResidue_markResidue)

/-- **A differential with given residues** at the marks of `S`, whose sum is zero. -/
theorem markResidue_poleSum_of_sum_eq_zero {g n : ℕ} {S : Finset (Fin n)} {C : StableNodalCurve g n}
    {r : S → ℂ} (hr : ∑ x, r x = 0) (θ : regularOneForms C.node) (x : S) :
    markResidue S C x (poleSum S C (θ, fun x => r ⟨x, (Finset.mem_filter.1 x.2).1⟩)) = r x := by
  by_cases hx : x.1 ∈ laterMarks S
  · rw [markResidue_poleSum, dif_pos hx]
  have h0 (y : S) (hy : y ≠ x) : y.1 ∈ laterMarks S := Finset.mem_filter.2 ⟨y.2, x, x.2,
    lt_of_le_of_ne (not_lt.1 fun h => hx (Finset.mem_filter.2 ⟨x.2, y, y.2, h⟩))
      fun h => hy (Subtype.ext h.symm)⟩
  set η := poleSum S C (θ, fun x => r ⟨x, (Finset.mem_filter.1 x.2).1⟩)
  have h1 := sum_residue_marks (r := fun k => if h : k ∈ S then markResidue S C ⟨k, h⟩ η else 0) η.2
    fun k hk => by
      rw [dif_pos hk]
      exact hasSimpleResidue_markResidue _ ⟨k, hk⟩
  have h2 : ∑ y, (markResidue S C y η - r y) = 0 := by
    rw [Finset.sum_sub_distrib, hr, sub_zero, ← h1, ← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun y _ => by rw [dif_pos y.2]
  rw [Finset.sum_eq_single x (fun y _ hy => ?_) fun h => absurd (Finset.mem_univ _) h] at h2
  · exact sub_eq_zero.1 h2
  · rw [markResidue_poleSum, dif_pos (h0 y hy), sub_self]

/-- A differential with poles is the sum of its regular part and its residues. -/
theorem eq_poleSum {g n : ℕ} {S : Finset (Fin n)} {C : StableNodalCurve g n}
    {θ : poleForms C.node (C.mark '' S)} {r : laterMarks S → ℂ}
    (h : ∀ x : laterMarks S, HasSimpleResidue (θ : atlas ℂ C.carrier → ℂ → ℂ) (C.mark x) (r x)) :
    θ = poleSum S C (((poleSum S C).symm θ).1, r) := by
  obtain ⟨w, rfl⟩ := (poleSum S C).surjective θ
  have h1 : w.2 = r := funext fun x => by
    have h2 := (hasSimpleResidue_markResidue (poleSum S C w)
      ⟨x, (Finset.mem_filter.1 x.2).1⟩).unique (h x)
    rwa [markResidue_poleSum, dif_pos x.2] at h2
  rw [LinearEquiv.symm_apply_apply, ← h1]

namespace ToricTriangulation

variable {X : ToricTriangulation}

/-- Differentials on a part that is mapped to a fixed point. -/
theorem single_mem_tangentPoleForms {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z]
    {g : Z → X.ComplexPoints} {ρ : Fin X.numTriangles} (hg : ∀ x, g x = X.fixedPoint ρ) {S : Set Z}
    {p : Fin 3 → atlas ℂ Z → ℂ → ℂ} (hp : ∀ l, p l ∈ formsOn Sᶜ)
    (hr : ∀ l, ∀ x ∈ S, ∃ r, HasSimpleResidue (p l) x r) :
    (Pi.single ρ p : Fin X.numTriangles → Fin 3 → atlas ℂ Z → ℂ → ℂ) ∈ tangentPoleForms S g := by
  have h {σ x} (hx : g x ∈ (chart σ).source) : ρ = σ := fixedPoint_mem_source.1 (hg x ▸ hx)
  refine ⟨fun σ l => ?_, fun σ τ e z _ h1 h2 w => ?_, fun σ l x hx hσ => ?_⟩
  · obtain rfl | hσ := eq_or_ne σ ρ
    · rw [Pi.single_eq_same]
      have h1 : g ⁻¹' (chart σ).source \ S = Sᶜ := ext fun x => and_iff_right (by
        rw [mem_preimage, hg, fixedPoint_mem_source])
      exact h1 ▸ hp l
    · rw [Pi.single_eq_of_ne hσ]
      exact zero_mem _
  · obtain rfl := h h1
    obtain rfl := h h2
    rw [changeOfFrame_self]
    rfl
  · obtain rfl := h hσ
    rw [Pi.single_eq_same]
    exact hr l x hx

namespace MapGraph

variable {V E : Type} [DecidableEq V] {n : ℕ} (L : X.MapGraph V E n)
  (A : CurveGraph.JoinedCurve L.toCurveGraph)

variable {L A} in
/-- A differential is **determined by its restrictions** to the parts. -/
theorem eq_zero_of_coverForm_eq_zero [Finite E] {θ : tangentForms A.domain.node (L.toMap A)}
    (h1 : ∀ v (hv : ¬ L.IsPoint v) l, L.vertexForm A hv l θ = 0)
    (h2 : ∀ k, L.coverForm A k θ = 0) : θ = 0 := by
  refine Subtype.ext (eq_zero_of_mem_tangentForms θ.2 (L.mdifferentiable_toMap A).continuous
    A.finite_endSet fun σ l e z hz hzS => ?_)
  obtain ⟨⟨⟨v, hv⟩, x⟩ | ⟨k, w⟩, hx⟩ := A.isJoined.bijective.2 (e.1.symm z)
  · obtain ⟨h3, h4⟩ := A.isJoined.curve v hv
    by_cases hσ : σ = L.place v
    · subst hσ
      exact apply_eq_of_pullForm_eq h4 h3 (θ.2.1.1 _ _) (zero_mem (formsOn univ))
        ((congrArg Subtype.val (h1 v hv l)).trans (map_zero _).symm) hz ⟨x, hx⟩
    · refine (θ.2.1.1 σ l e e).2.1 fun h => hσ ?_
      have h5 : L.toMap A (e.1.symm z) ∈ (chart σ).source := h.2.1
      rw [← hx] at h5
      change L.toMap A (A.curve v x) ∈ _ at h5
      rw [toMap_curve A hv, fixedPoint_mem_source] at h5
      exact h5.symm
  · obtain ⟨h3, h4⟩ := A.isJoined.cover k
    replace hx : A.cover k w = e.1.symm z := hx
    obtain ⟨D, hD, h5⟩ := exists_pullForm_apply h4 h3 (e := ⟨chartAt ℂ w, chart_mem_atlas ℂ w⟩)
      (e' := e) (mem_chart_source ℂ w) (hx ▸ e.1.map_target hz)
    have h6 := h5 (θ.2.1.1 σ l)
    rw [← L.coverForm_apply A k θ, h2, hx, e.1.right_inv hz] at h6
    · exact (mul_eq_zero.1 h6.symm).resolve_right hD
    · rwa [(chartAt ℂ w).left_inv (mem_chart_source ℂ w), ← A.cover_preimage_endSet k, mem_preimage,
        hx]

variable [Fintype E]

/-- The **residue on the curve of a vertex** at a marked point where an edge ends. -/
def partResidue {v : V} (x : L.endMarks v) (l : Fin 3) : L.coverForms →ₗ[ℂ] ℂ :=
  -(L.endResidue (CurveGraph.markEnd x) l ∘ₗ LinearMap.proj (CurveGraph.markEnd x).1 ∘ₗ
    L.coverForms.subtype)

theorem partResidue_apply {v : V} (x : L.endMarks v) (l : Fin 3) (η : L.coverForms) :
    L.partResidue x l η = -L.endResidue (CurveGraph.markEnd x) l (η.1 _) :=
  rfl

theorem sum_partResidue {v : V} (hv : ¬ L.IsPoint v) (l : Fin 3) (η : L.coverForms) :
    ∑ x : L.endMarks v, L.partResidue x l η = 0 := by
  simp only [partResidue_apply]
  rw [Finset.sum_neg_distrib, CurveGraph.sum_markEnd hv fun s => L.endResidue s l (η.1 s.1),
    mem_coverForms.1 η.2, neg_zero]

/-- The residues at the marked points but the first. -/
def laterResidues (v : V) (l : Fin 3) : L.coverForms →ₗ[ℂ] laterMarks (L.endMarks v) → ℂ :=
  LinearMap.pi fun x => L.partResidue (v := v) ⟨x.1, (Finset.mem_filter.1 x.2).1⟩ l

/-- The restrictions to the spheres. -/
def coverPart : tangentForms A.domain.node (L.toMap A) →ₗ[ℂ] L.coverForms :=
  (LinearMap.pi (L.coverForm A)).codRestrict _ (L.coverForm_mem_coverForms A)

/-- The restrictions to the curves at the vertices, without their poles. -/
def vertexPart : tangentForms A.domain.node (L.toMap A) →ₗ[ℂ]
    ∀ v : {v // ¬ L.IsPoint v}, Fin 3 → regularOneForms (A.part v).node :=
  LinearMap.pi fun v => LinearMap.pi fun l => LinearMap.fst ℂ _ (laterMarks (L.endMarks v.1) → ℂ) ∘ₗ
    (poleSum (L.endMarks v.1) (A.part v)).symm.toLinearMap ∘ₗ L.vertexForm A v.2 l

/-- The restriction to the curve of a vertex is given by its regular part and by the spheres. -/
theorem vertexForm_eq_poleSum (v : {v // ¬ L.IsPoint v}) (l : Fin 3)
    (θ : tangentForms A.domain.node (L.toMap A)) : L.vertexForm A v.2 l θ =
      poleSum (L.endMarks v.1) (A.part v)
        (L.vertexPart A θ v l, L.laterResidues v.1 l (L.coverPart A θ)) := by
  have h (x : laterMarks (L.endMarks v.1)) :
      HasSimpleResidue (L.vertexForm A v.2 l θ : atlas ℂ (A.part v).carrier → ℂ → ℂ)
        ((A.part v).mark x) (L.laterResidues v.1 l (L.coverPart A θ) x) :=
    L.hasSimpleResidue_vertexForm A v.2
      (CurveGraph.getElem?_markEnd ⟨x.1, (Finset.mem_filter.1 x.2).1⟩) l θ
  exact eq_poleSum h

variable [Fintype V]

/-- Differentials on the parts are the restrictions of one differential with poles. -/
theorem exists_pullForm_curve_eq
    {τ : ∀ v : {v // ¬ L.IsPoint v},
      Fin X.numTriangles → Fin 3 → atlas ℂ (A.part v).carrier → ℂ → ℂ}
    (hτ : ∀ v, τ v ∈ tangentPoleForms (A.curve v.1 ⁻¹' A.endSet) (L.toMap A ∘ A.curve v.1))
    (η : ∀ k, L.sphereForms k) : ∃ θ ∈ tangentPoleForms A.endSet (L.toMap A),
      (∀ v σ l, pullForm (A.curve v.1) (θ σ l) = τ v σ l) ∧
        ∀ k σ l, pullForm (A.cover k) (θ σ l) = (η k).1 σ l := by
  classical
  have hc := (L.mdifferentiable_toMap A).continuous
  have hS := A.finite_endSet.isClosed
  have hv (v : {v // ¬ L.IsPoint v}) : ∃ θ ∈ tangentPoleForms A.endSet (L.toMap A),
      (∀ σ l, pullForm (A.curve v.1) (θ σ l) = τ v σ l) ∧
        ∀ σ l (e : atlas ℂ A.domain.carrier) z, e.1.symm z ∉ range (A.curve v.1) →
          θ σ l e z = 0 := by
    obtain ⟨h1, h2⟩ := A.isJoined.curve v v.2
    have := nonempty_carrier (A.part v)
    have := (A.part v).compactSpace
    obtain ⟨θ, h3, h4, h5, -⟩ := exists_tangentPoleForms_pullForm_eq (hτ v) hS hc h2 h1
      (isCompact_range h2.continuous).isClosed
    exact ⟨θ, h3, h4, h5⟩
  have hk (k : E) : ∃ θ ∈ tangentPoleForms A.endSet (L.toMap A),
      (∀ σ l, pullForm (A.cover k) (θ σ l) = (η k).1 σ l) ∧
        ∀ σ l (e : atlas ℂ A.domain.carrier) z, e.1.symm z ∉ range (A.cover k) →
          θ σ l e z = 0 := by
    obtain ⟨h1, h2⟩ := A.isJoined.cover k
    obtain ⟨θ, h3, h4, h5, -⟩ := exists_tangentPoleForms_pullForm_eq (f := L.toMap A)
      (i := A.cover k) (η := (η k).1) (by
        rw [A.cover_preimage_endSet, show L.toMap A ∘ A.cover k = L.coverMap k from
          funext (toMap_cover A k)]
        exact (η k).2) hS hc h2 h1 (isCompact_range h2.continuous).isClosed
    exact ⟨θ, h3, h4, h5⟩
  choose θ₁ h1 h2 h3 using hv
  choose θ₂ h4 h5 h6 using hk
  refine ⟨∑ v, θ₁ v + ∑ k, θ₂ k, add_mem (sum_mem fun v _ => h1 v) (sum_mem fun k _ => h4 k),
    fun v σ l => ?_, fun k σ l => ?_⟩
  · simp only [Pi.add_apply, Finset.sum_apply, map_add, map_sum]
    rw [Finset.sum_eq_single v (fun v' _ hv' => ?_) fun h => absurd (Finset.mem_univ _) h,
      Finset.sum_eq_zero fun k _ => ?_, add_zero, h2]
    · refine pullForm_eq_zero (R := range (A.cover k)) (fun x hx => ?_) (h6 k σ l)
      obtain ⟨x', hx'⟩ := hx
      exact A.isJoined.curve_ne_cover v.2 x k x' hx'.symm
    · refine pullForm_eq_zero (R := range (A.curve v')) (fun x hx => ?_) (h3 v' σ l)
      obtain ⟨x', hx'⟩ := hx
      exact hv' (Subtype.ext (congrArg Sigma.fst (A.isJoined.curve_injective v'.2 v.2 hx')))
  · simp only [Pi.add_apply, Finset.sum_apply, map_add, map_sum]
    rw [Finset.sum_eq_single k (fun k' _ hk' => ?_) fun h => absurd (Finset.mem_univ _) h,
      Finset.sum_eq_zero fun v _ => ?_, zero_add, h5]
    · refine pullForm_eq_zero (R := range (A.curve v.1)) (fun x hx => ?_) (h3 v σ l)
      obtain ⟨x', hx'⟩ := hx
      exact A.isJoined.curve_ne_cover v.2 x' k x hx'
    · refine pullForm_eq_zero (R := range (A.cover k')) (fun x hx => ?_) (h6 k' σ l)
      obtain ⟨x', hx'⟩ := hx
      exact hk' (A.isJoined.cover_injective hx').1

/-- **Differentials on the parts whose residues fit together** are the restrictions of a regular
differential of the curve. -/
theorem exists_vertexForm_eq
    (p : ∀ v : {v // ¬ L.IsPoint v}, Fin 3 →
      poleForms (A.part v).node ((A.part v).mark '' L.endMarks v.1)) (η : L.coverForms)
    (h : ∀ (v : {v // ¬ L.IsPoint v}) l (x : L.endMarks v.1),
      HasSimpleResidue (p v l : atlas ℂ (A.part v).carrier → ℂ → ℂ) ((A.part v).mark x)
        (L.partResidue x l η)) :
    ∃ θ : tangentForms A.domain.node (L.toMap A),
      (∀ v l, L.vertexForm A v.2 l θ = p v l) ∧ ∀ k, L.coverForm A k θ = η.1 k := by
  classical
  have hc := (L.mdifferentiable_toMap A).continuous
  obtain ⟨θ, hθ, h1, h2⟩ := L.exists_pullForm_curve_eq A
    (τ := fun v => Pi.single (L.place v) fun l => (p v l : atlas ℂ (A.part v).carrier → ℂ → ℂ))
    (fun v => single_mem_tangentPoleForms (toMap_curve A v.2)
      (fun l => by rw [A.curve_preimage_endSet v.2]; exact (p v l).2.1) fun l x hx => by
        rw [A.curve_preimage_endSet v.2] at hx
        obtain (⟨k, rfl⟩ | ⟨k, rfl⟩) | hx := hx
        · exact ((p v l).2.2.1 k).imp fun r h => h.1
        · obtain ⟨r, h⟩ := (p v l).2.2.1 k
          exact ⟨-r, h.2⟩
        · exact (p v l).2.2.2 x hx) η.1
  have hv {v : {v // ¬ L.IsPoint v}} {l x r} (hx : A.curve v.1 x ∈ A.endSet)
      (hr : HasSimpleResidue (p v l : atlas ℂ (A.part v).carrier → ℂ → ℂ) x r) :
      HasSimpleResidue (θ (L.place v) l) (A.curve v.1 x) r := by
    obtain ⟨h3, h4⟩ := A.isJoined.curve v v.2
    obtain ⟨r', hr'⟩ := hθ.2.2 (L.place v) l _ hx (L.toMap_curve_mem_source A v.2 x)
    have := nonempty_carrier (A.part v)
    have h5 := hr'.pullForm h4 h3 (hθ.1 _ _)
    rw [h1 v, Pi.single_eq_same] at h5
    rwa [hr.unique h5]
  have hk (s : E × Bool) (l) : HasSimpleResidue (θ (L.place (L.ends s.1 s.2)) l)
      (A.cover s.1 (endPoint s.2)) (L.endResidue s l (η.1 s.1)) := by
    obtain ⟨h3, h4⟩ := A.isJoined.cover s.1
    obtain ⟨r', hr'⟩ := hθ.2.2 (L.place (L.ends s.1 s.2)) l _ (.inr ⟨s, rfl⟩)
      (L.toMap_endPoint_mem_source A s)
    have h5 := hr'.pullForm h4 h3 (hθ.1 _ _)
    rw [h2 s.1] at h5
    rwa [(L.hasSimpleResidue_endResidue s l _).unique h5]
  have hop (w) (hw : w ∈ A.domain.nodePairs) : ∃ x y, w = s(x, y) ∧ ∀ σ l,
      L.toMap A x ∈ (chart σ).source →
        ∃ r, HasSimpleResidue (θ σ l) x r ∧ HasSimpleResidue (θ σ l) y (-r) := by
    obtain ⟨v, hv', _, ⟨k, rfl⟩, rfl⟩ | ⟨v, x, s, hv', hs, rfl⟩ | ⟨s, t, hst, hvt, hs, rfl⟩ :=
      (A.isJoined.mem_nodePairs w).1 hw
    · refine ⟨_, _, rfl, fun σ l hσ => ?_⟩
      obtain rfl := fixedPoint_mem_source.1 (toMap_curve A hv' _ ▸ hσ)
      obtain ⟨r, h3, h4⟩ := (p ⟨v, hv'⟩ l).2.2.1 k
      exact ⟨r, hv (v := ⟨v, hv'⟩) ((A.curve_preimage_endSet hv').ge (.inl (.inl ⟨k, rfl⟩))) h3,
        hv (v := ⟨v, hv'⟩) ((A.curve_preimage_endSet hv').ge (.inl (.inr ⟨k, rfl⟩))) h4⟩
    · refine ⟨_, _, rfl, fun σ l hσ => ?_⟩
      obtain rfl := fixedPoint_mem_source.1 (toMap_curve A hv' _ ▸ hσ)
      obtain rfl : L.ends s.1 s.2 = v := CurveGraph.slotVertex_of_getElem? hs
      have hx : x ∈ L.endMarks (L.ends s.1 s.2) := CurveGraph.mem_endMarks.2 ⟨s, hs⟩
      have hsx : CurveGraph.markEnd ⟨x, hx⟩ = s := Sum.inl_injective (Option.some_injective _
        ((CurveGraph.getElem?_markEnd ⟨x, hx⟩).symm.trans hs))
      have h3 := h ⟨_, hv'⟩ l ⟨x, hx⟩
      rw [partResidue_apply, hsx] at h3
      exact ⟨_, hv (v := ⟨_, hv'⟩) ((A.curve_preimage_endSet hv').ge (.inr ⟨x, hx, rfl⟩)) h3, by
        rw [neg_neg]; exact hk s l⟩
    · refine ⟨_, _, rfl, fun σ l hσ => ?_⟩
      replace hvt : L.ends s.1 s.2 = L.ends t.1 t.2 := hvt
      obtain rfl := L.eq_of_toMap_mem_source A (.inr ⟨s, rfl⟩) (L.toMap_endPoint_mem_source A s) hσ
      have h3 := mem_coverForms.1 η.2 (L.ends s.1 s.2) l
      rw [CurveGraph.edgeEnds_eq_pair hs hst hvt, Finset.sum_pair hst] at h3
      refine ⟨_, hk s l, ?_⟩
      rw [← eq_neg_of_add_eq_zero_right h3, hvt]
      exact hk t l
  obtain ⟨θ', hθ', heq⟩ := exists_mem_tangentForms (node := A.domain.node) A.finite_endSet
    subset_union_left (fun x hx σ τ => L.eq_of_toMap_mem_source A hx) hθ hc (fun σ l k hσ => by
      obtain ⟨x, y, hxy, h⟩ := hop _ ⟨k, rfl⟩
      obtain ⟨h3, h4⟩ | ⟨h3, h4⟩ := Sym2.eq_iff.1 hxy
      · rw [h3, h4]
        exact h σ l (h3 ▸ hσ)
      · obtain ⟨r, h5, h6⟩ := h σ l (by rwa [← h4, ← L.toMap_node A k])
        rw [h3, h4]
        exact ⟨-r, h6, by rwa [neg_neg]⟩) fun σ l x hx hσ => by
      obtain ⟨s, rfl⟩ := hx.1.resolve_left hx.2
      obtain ⟨h3, h4⟩ := not_or.1 (A.isJoined.mem_branches_cover.not.1 hx.2)
      obtain rfl := L.eq_of_toMap_mem_source A hx.1 (L.toMap_endPoint_mem_source A s) hσ
      have h5 := mem_coverForms.1 η.2 (L.ends s.1 s.2) l
      rw [CurveGraph.edgeEnds_eq_singleton h4, Finset.sum_singleton] at h5
      exact h5 ▸ hk s l
  refine ⟨⟨θ', hθ'⟩, fun v l => Subtype.ext (funext₂ fun e z => ?_), fun k =>
    Subtype.ext (funext₂ fun σ l => funext₂ fun e z => ?_)⟩
  · by_cases hz : z ∈ e.1.target ∩
        e.1.symm ⁻¹' (branches (A.part v).node ∪ (A.part v).mark '' L.endMarks v.1)ᶜ
    · rw [coe_vertexForm, ← show pullForm (A.curve v.1) (θ (L.place v) l) = p v l from
        (h1 v _ l).trans (by rw [Pi.single_eq_same])]
      refine pullForm_congr fun e' he' => heq _ l e' _ (e'.1.map_source he') ?_
      rw [e'.1.left_inv he', ← mem_preimage, A.curve_preimage_endSet v.2]
      exact hz.2
    · exact (((L.vertexForm A v.2 l _).2.1 e e).2.1 hz).trans (((p v l).2.1 e e).2.1 hz).symm
  · by_cases hz : e.1.symm z ∈ ({((0 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ))
    · exact (((L.coverForm A k _).2.1 σ l e e).2.1 fun h => h.2.2 hz).trans
        (((η.1 k).2.1 σ l e e).2.1 fun h => h.2.2 hz).symm
    · rw [L.coverForm_apply A k _ σ l e hz, ← h2]
      refine pullForm_congr fun e' he' => heq _ l e' _ (e'.1.map_source he') ?_
      rwa [e'.1.left_inv he', ← mem_preimage, A.cover_preimage_endSet]

theorem bijective_prod_coverPart : Bijective ((L.vertexPart A).prod (L.coverPart A)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun θ h => ?_, fun ⟨a, η⟩ => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    refine eq_zero_of_coverForm_eq_zero (fun v hv l => ?_) fun k =>
      congrFun (congrArg Subtype.val h2) k
    rw [L.vertexForm_eq_poleSum A ⟨v, hv⟩, show L.vertexPart A θ = 0 from h1,
      show L.coverPart A θ = 0 from h2, map_zero]
    exact map_zero _
  · obtain ⟨θ, h1, h2⟩ := L.exists_vertexForm_eq A
      (fun v l => poleSum (L.endMarks v.1) (A.part v) (a v l, L.laterResidues v.1 l η)) η
      fun v l x => by
        have h := markResidue_poleSum_of_sum_eq_zero (C := A.part v) (L.sum_partResidue v.2 l η)
          (a v l) x
        exact h ▸ hasSimpleResidue_markResidue _ x
    refine ⟨θ, Prod.ext (funext₂ fun v l => ?_) (Subtype.ext (funext h2))⟩
    exact congrArg Prod.fst (((poleSum _ _).symm_apply_eq).2 (h1 v l))

/-- **A differential is given by its parts**: regular differentials on the curves at the vertices
and differentials on the spheres whose residues at every vertex add up to zero. -/
def formParts : tangentForms A.domain.node (L.toMap A) ≃ₗ[ℂ]
    (∀ v : {v // ¬ L.IsPoint v}, Fin 3 → regularOneForms (A.part v).node) × L.coverForms :=
  .ofBijective _ (L.bijective_prod_coverPart A)

end MapGraph

end ToricTriangulation

end GromovWitten
