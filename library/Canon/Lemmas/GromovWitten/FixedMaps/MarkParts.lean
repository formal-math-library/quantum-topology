/-
The parts of an assembled map and the differentials with poles at marked points.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.FixedSpace
import Canon.Lemmas.GromovWitten.FixedMaps.MarkAction

/-!
# Differentials with poles at marked points on the parts of a map

A fixed stable map is put together from the curves at the vertices of a graph and from covers of a
line.  We describe the marked points for discs on these parts, and show that a differential with
poles at these points is determined by its restrictions to the parts.

## Main definitions

* `GromovWitten.FixedMaps.poleMarks`: the marked points where a curve meets a cover or a disc.

## Main results

* `GromovWitten.FixedMaps.AssembledMap.pullForm_mem_poleForms`: the restriction to the curve of a
  vertex.
* `GromovWitten.FixedMaps.AssembledMap.markForms_ext`: the restrictions determine a differential.
-/

open Filter Function Set Topology RiemannSurface GromovWitten.TorusKnotBrane
  StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- Differentials with poles are equal if they are so off a finite set. -/
theorem markForms_ext_of_finite {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] [Finite κ] {node : κ → Y × Y} {φ : Y → OnePoint ℂ} {l : ℤ} {S : Set Y}
    (hφ : Continuous φ) (hS : S.Finite) {θ η : markForms node φ l S} {T : Set Y} (hT : T.Finite)
    (h : ∀ b (e : atlas ℂ Y), ∀ z ∈ e.1.target, e.1.symm z ∉ T → θ.1 b e z = η.1 b e z) :
    θ = η := by
  refine Subtype.ext (funext₂ fun b e => funext fun z => ?_)
  by_cases hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (branches node ∪ S ∪ φ ⁻¹' {framePole b})ᶜ
  · have hz' := not_or.1 hz.2
    have hc (ζ : markForms node φ l S) := (analyticAt_of_mem_markForms hφ hS ζ.2 hz.1 hz'.1
      hz'.2).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
    refine tendsto_nhds_unique (hc θ) ((hc η).congr' ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((e.1.continuousAt_symm hz.1).preimage_mem_nhds
      ((hT.sdiff (t := {e.1.symm z})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)),
      mem_nhdsWithin_of_mem_nhds (e.1.open_target.mem_nhds hz.1), self_mem_nhdsWithin]
      with w h1 h2 h3
    exact (h b e w h2 fun h4 => h1 ⟨h4, fun h5 => h3 (e.1.symm.injOn h2 hz.1 h5)⟩).symm
  · exact ((θ.2.1 b e e).2.1 hz).trans ((η.2.1 b e e).2.1 hz).symm

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

variable (Γ m) in
open scoped Classical in
/-- The marked points of the curve at a vertex **at which covers end or discs can be joined**. -/
def poleMarks (v : Fin a ⊕ Fin b) : Finset (Fin (numPoints Γ m v)) :=
  {y | y ∈ endMarks Γ m v _ ∨
    ∃ j : Fin h, (slots Γ m v)[(y : ℕ)]? = some (.inr (j.castAdd n))}

theorem mem_poleMarks {v : Fin a ⊕ Fin b} {y : Fin (numPoints Γ m v)} : y ∈ poleMarks Γ m v ↔
    y ∈ endMarks Γ m v _ ∨ ∃ j : Fin h, (slots Γ m v)[(y : ℕ)]? = some (.inr (j.castAdd n)) := by
  classical
  simp [poleMarks]

/-- Discs are not joined at nodes. -/
theorem StableMap.disjoint_discMarks (F : StableMap g (h + n) d) :
    Disjoint (branches F.curve.node) (discMarks F) := by
  rw [disjoint_right]
  rintro _ ⟨j, rfl⟩ (⟨k, hk⟩ | ⟨k, hk⟩)
  exacts [F.curve.mark_ne_branch _ (k, false) hk.symm, F.curve.mark_ne_branch _ (k, true) hk.symm]

namespace AssembledMap

variable (A : AssembledMap Γ m) {l : ℤ}

/-- The marked points for the discs lie over `0`. -/
theorem toFun_discMarks {y : A.map.curve.carrier} (hy : y ∈ discMarks A.map) :
    A.map.toFun y = ((0 : ℂ) : OnePoint ℂ) := by
  obtain ⟨j, rfl⟩ := hy
  refine (A.isAssembly.toFun_mark _).trans ?_
  simp [slotVertex, endPoint]

/-- A marked point for a disc on a cover is its end over `0`. -/
theorem eq_zero_of_cover_mem_discMarks {k : Fin e} {z : OnePoint ℂ}
    (hz : A.cover k z ∈ discMarks A.map) : z = ((0 : ℂ) : OnePoint ℂ) :=
  (map_pow_eq_framePole_iff (b := true) (Γ.degree_pos k).ne').1
    (((A.isAssembly.cover k).2.2 z).symm.trans (A.toFun_discMarks hz))

/-- **The marked points for the discs on the curve of a vertex.** -/
theorem curve_mem_discMarks_iff {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v)
    {x : (A.part v).carrier} : A.curve v x ∈ discMarks A.map ↔
      ∃ (y : Fin (numPoints Γ m v)) (j : Fin h),
        (slots Γ m v)[(y : ℕ)]? = some (.inr (j.castAdd n)) ∧ (A.part v).mark y = x := by
  constructor
  · rintro ⟨j, hj⟩
    by_cases hp : IsPoint Γ m (slotVertex Γ m (.inr (j.castAdd n)))
    · obtain ⟨t, ht⟩ := A.isAssembly.exists_slotVertex_eq hp
      exact (A.isAssembly.curve_ne_cover hv _ _ _
        (hj.symm.trans (A.isAssembly.mark_cover _ t ht.symm (ht ▸ hp)))).elim
    · obtain ⟨k, hk, hky⟩ := exists_getElem?_slots (Γ := Γ) (m := m) (.inr (j.castAdd n))
      rw [A.isAssembly.length_slots _ hp] at hk
      cases A.isAssembly.curve_injective hv hp
        (hj.symm.trans (A.isAssembly.mark_curve _ ⟨k, hk⟩ _ hp hky))
      exact ⟨⟨k, hk⟩, j, hky, rfl⟩
  · rintro ⟨y, j, hy, rfl⟩
    exact ⟨j, A.isAssembly.mark_curve v y _ hv hy⟩

/-- The poles on the curve of a vertex. -/
theorem preimage_curve_poles {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v) :
    A.curve v ⁻¹' (branches A.map.curve.node ∪ discMarks A.map) =
      branches (A.part v).node ∪ (A.part v).mark '' poleMarks Γ m v := by
  ext x
  rw [mem_preimage, mem_union, A.isAssembly.mem_branches_curve hv, A.curve_mem_discMarks_iff hv,
    mem_union, mem_union, or_assoc]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨y, j, hy, rfl⟩)
    exacts [⟨y, mem_poleMarks.2 (.inl hy), rfl⟩, ⟨y, mem_poleMarks.2 (.inr ⟨j, hy⟩), rfl⟩]
  · rintro ⟨y, hy, rfl⟩
    exact (mem_poleMarks.1 hy).imp (fun h => ⟨y, h, rfl⟩) fun ⟨j, h⟩ => ⟨y, j, h, rfl⟩

/-- The poles on the curve of a vertex are special points. -/
theorem curve_notMem_poles {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v) {x : (A.part v).carrier}
    (hx : x ∉ range (specialPoint (A.part v))) :
    A.curve v x ∉ branches A.map.curve.node ∪ discMarks A.map := fun h => hx <| by
  rw [range_specialPoint]
  exact ((A.preimage_curve_poles hv).le h).imp_right fun ⟨y, _, hy⟩ => ⟨y, hy⟩

/-- **The restriction to the curve of a vertex** has simple poles at the nodes and the marked points
at which covers end or discs can be joined. -/
theorem pullForm_mem_poleForms (θ : markForms A.map.curve.node A.map.toFun l (discMarks A.map))
    {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v) : pullForm (A.curve v) (θ.1 v.isRight) ∈
      poleForms (A.part v).node ((A.part v).mark '' poleMarks Γ m v) := by
  obtain ⟨h1, h2, h3⟩ := A.isAssembly.curve v hv
  have := nonempty_carrier (A.part v)
  have hb (x) : A.map.toFun (A.curve v x) ≠ framePole v.isRight :=
    (h3 x).trans_ne (endPoint_ne_framePole _)
  refine ⟨?_, fun k => ?_, fun x hx => ?_⟩
  · have h := pullForm_mem_formsOn h2 h1 ((((((finite_range _).union (finite_range _)).union
      (finite_range _)).isClosed).union
        (isClosed_singleton.preimage A.map.mdifferentiable.continuous)).isOpen_compl)
          (θ.2.1 v.isRight)
    have hset : A.curve v ⁻¹' (branches A.map.curve.node ∪ discMarks A.map ∪
        A.map.toFun ⁻¹' {framePole v.isRight})ᶜ =
          (branches (A.part v).node ∪ (A.part v).mark '' poleMarks Γ m v)ᶜ :=
      congrArg compl ((congrArg₂ (· ∪ ·) (A.preimage_curve_poles hv)
        (eq_empty_of_forall_notMem hb)).trans (union_empty _))
    exact hset ▸ h
  · have hk : s(A.curve v ((A.part v).node k).1, A.curve v ((A.part v).node k).2) ∈
        A.map.curve.nodePairs :=
      (A.isAssembly.mem_nodePairs _).2 (.inl ⟨v, hv, _, ⟨k, rfl⟩, rfl⟩)
    exact (exists_opposite_markResidues θ.2 hk (hb _)).imp fun r h =>
      ⟨h.1.pullForm h2 h1 (θ.2.1 _), h.2.pullForm h2 h1 (θ.2.1 _)⟩
  · have h := (A.preimage_curve_poles hv).ge (.inr hx)
    obtain h | h := h
    · obtain ⟨w, hw, hxw⟩ := mem_branches_iff.1 h
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hxw
      exact (exists_opposite_markResidues θ.2 hw (hb x)).imp fun r h => h.1.pullForm h2 h1 (θ.2.1 _)
    · exact (θ.2.2.2.2 _ _ h (hb x)).imp fun r h => h.pullForm h2 h1 (θ.2.1 _)

variable {A}

/-- **The restrictions** to the curves of the vertices and to the covers determine a
differential. -/
theorem markForms_ext {θ η : markForms A.map.curve.node A.map.toFun l (discMarks A.map)}
    (hv : ∀ v, ¬ IsPoint Γ m v → ∀ x ∉ range (specialPoint (A.part v)),
      pullForm (A.curve v) (θ.1 v.isRight) ⟨_, chart_mem_atlas ℂ x⟩ (chartAt ℂ x x) =
        pullForm (A.curve v) (η.1 v.isRight) ⟨_, chart_mem_atlas ℂ x⟩ (chartAt ℂ x x))
    (hk : ∀ k, ∀ z ≠ 0, pullForm (A.cover k) (θ.1 false) ⟨chartZero, chartZero_mem_atlas⟩ z =
      pullForm (A.cover k) (η.1 false) ⟨chartZero, chartZero_mem_atlas⟩ z) : θ = η := by
  refine markForms_ext_of_finite A.map.mdifferentiable.continuous (finite_range _)
    (T := endSet A.map A.cover ∪ ⋃ v, A.curve v '' range (specialPoint (A.part v)))
    (finite_endSet.union (finite_iUnion fun v => (finite_range _).image _)) fun b E z hz hzT => ?_
  have hmul {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
      {i : X → A.map.curve.carrier} (h1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) (h2 : IsOpenEmbedding i)
      {x : X} (hx : i x = E.1.symm z) {e' : atlas ℂ X} (he' : x ∈ e'.1.source) {b : Bool}
      (h : pullForm i (θ.1 b) e' (e'.1 x) = pullForm i (η.1 b) e' (e'.1 x)) :
      θ.1 b E z = η.1 b E z := by
    obtain ⟨D, hD, h3⟩ := exists_pullForm_apply h2 h1 (e := e') (e' := E) he'
      (hx ▸ E.1.map_target hz)
    rw [h3 (θ.2.1 b), h3 (η.2.1 b), hx, E.1.right_inv hz] at h
    exact mul_right_cancel₀ hD h
  obtain ⟨hzT, hzv⟩ := not_or.1 hzT
  obtain ⟨⟨v, x⟩ | ⟨k, w⟩, hy⟩ := A.isAssembly.bijective.2 (E.1.symm z)
  · obtain ⟨h1, h2, h3⟩ := A.isAssembly.curve v v.2
    by_cases hb : v.1.isRight = b
    · subst hb
      exact hmul h1 h2 hy (e' := ⟨_, chart_mem_atlas ℂ x⟩) (mem_chart_source ℂ x)
        (hv v v.2 x fun hx => hzv (mem_iUnion.2 ⟨v, x, hx, hy⟩))
    · have h0 : E.1.symm z ∈ A.map.toFun ⁻¹' {framePole b} := by
        rw [mem_preimage, ← hy, mem_singleton_iff]
        refine (h3 x).trans ((framePole_not _).symm.trans (congrArg _ ?_))
        cases b <;> simpa using hb
      exact ((θ.2.1 b E E).2.1 fun h => h.2 (.inr h0)).trans
        ((η.2.1 b E E).2.1 fun h => h.2 (.inr h0)).symm
  · obtain ⟨h1, h2, h3⟩ := A.isAssembly.cover k
    have hw : w ∉ ({((0 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ)) := by
      rw [← A.isAssembly.mem_endSet_cover k]
      exact fun h => hzT (hy ▸ h)
    obtain ⟨c, rfl⟩ := OnePoint.ne_infty_iff_exists.1 fun h => hw (.inr h)
    have hc : c ≠ 0 := fun h => hw (.inl (congrArg _ h))
    have h0 : θ.1 false E z = η.1 false E z := by
      refine hmul h1 h2 hy (e' := ⟨chartZero, chartZero_mem_atlas⟩)
        (by rw [chartZero_source]; exact ⟨c, rfl⟩) ?_
      rw [show chartZero (c : OnePoint ℂ) = c from chartZero_coe c]
      exact hk k c hc
    have h4 := (congrArg A.map.toFun hy.symm).trans (h3 c)
    have hcd : c ^ (Γ.degree k : ℕ) ≠ 0 := pow_ne_zero _ hc
    cases b
    · exact h0
    · rw [θ.2.2.1 E z hz _ hcd h4, η.2.2.1 E z hz _ hcd h4] at h0
      exact mul_left_cancel₀ (zpow_ne_zero _ hcd) h0

variable (A)

/-- The residue is that of the first coefficient. -/
theorem hasSimpleResidue_discResidue
    (θ : markForms A.map.curve.node A.map.toFun l (discMarks A.map)) (j : Fin h) :
    HasSimpleResidue (θ.1 false) (A.map.curve.mark (j.castAdd n)) (A.discResidue l j θ) := by
  have h1 := hasSimpleResidue_markResidues θ ⟨_, mem_range_self j⟩
  have h2 : frameAt A.map.toFun (A.map.curve.mark (j.castAdd n)) = false := by
    rw [frameAt, A.toFun_discMarks ⟨j, rfl⟩]
    simp
  rwa [h2] at h1

end AssembledMap

end GromovWitten.FixedMaps
