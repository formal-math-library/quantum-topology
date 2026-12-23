/-
The residues of differentials at the marked points for discs.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.FormLimit
import Canon.Lemmas.GromovWitten.FixedMaps.MarkParts

/-!
# The residues at the marked points for discs

The differentials on a fixed stable map with poles at the marked points for discs have residues
there.  Isomorphisms of maps respect these, the torus acts on them by the weight of the fibre over
`0`, and they converge when the differentials do.

## Main results

* `GromovWitten.FixedMaps.AssembledMap.discResidue_markAction`: the torus on the residues.
* `GromovWitten.FixedMaps.TendsToMarkForm.tendsto_discResidue`: the residues converge.
-/

open Filter Function Set Topology RiemannSurface GromovWitten.TorusKnotBrane
  StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- A differential with poles has a residue wherever its frame is defined. -/
theorem exists_hasSimpleResidue_of_mem_markForms {Y κ : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] [RiemannSurface Y] [Finite κ] {node : κ → Y × Y} {φ : Y → OnePoint ℂ} {l : ℤ}
    {S : Set Y} (hφ : Continuous φ) (hn : ∀ k, φ (node k).1 = φ (node k).2) (hS : S.Finite)
    {θ : Bool → atlas ℂ Y → ℂ → ℂ} (hθ : θ ∈ markForms node φ l S) {b : Bool} {y : Y}
    (hy : φ y ≠ framePole b) : ∃ r, HasSimpleResidue (θ b) y r := by
  by_cases h : y ∈ branches node ∪ S
  · obtain (⟨k, rfl⟩ | ⟨k, rfl⟩) | h := h
    · exact (hθ.2.2.1 b k hy).imp fun r h => h.1
    · exact (hθ.2.2.1 b k (hn k ▸ hy)).elim fun r h => ⟨-r, h.2⟩
    · exact hθ.2.2.2 b y h hy
  · have h1 := (analyticAt_of_mem_markForms hφ hS hθ (b := b)
      (e := ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩) (mem_chart_target ℂ y)
        (by rwa [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)])
        (by rwa [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)])).continuousAt.tendsto
    have h2 := ((continuous_sub_right (chartAt ℂ y y)).tendsto _).mul h1
    rw [sub_self, zero_mul] at h2
    exact ⟨0, h2.mono_left nhdsWithin_le_nhds⟩

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

namespace AssembledMap

variable (A : AssembledMap Γ m) {l : ℤ}

/-- **The torus on the residues** at the marked points for discs. -/
theorem discResidue_markAction (t w : ℂ)
    (θ : markForms A.map.curve.node A.map.toFun l (discMarks A.map)) (j : Fin h) :
    A.discResidue l j (A.markAction t w l θ) = w * A.discResidue l j θ :=
  (A.hasSimpleResidue_discResidue _ j).unique
    (hasSimpleResidue_markAction A.map.mdifferentiable.continuous (finite_range _)
      (A.isTorusField t) (A.torusField_mem t) w θ.2 (b := false)
        (by rw [A.toFun_discMarks ⟨j, rfl⟩]; exact OnePoint.coe_ne_infty _) (.inr ⟨j, rfl⟩)
          (A.hasSimpleResidue_discResidue θ j))

/-- Isomorphisms respect the residues at the marked points for discs. -/
theorem Iso.discResidue_pullMarkForms {A A' : AssembledMap Γ m} (I : A.Iso A')
    (θ : markForms A'.map.curve.node A'.map.toFun l (discMarks A'.map)) (j : Fin h) :
    A.discResidue l j (I.isIso.pullMarkForms l θ) = A'.discResidue l j θ := by
  have := A.map.nonempty_carrier
  have h1 := A'.hasSimpleResidue_discResidue θ j
  rw [← I.isIso.2.1] at h1
  exact (A.hasSimpleResidue_discResidue _ j).unique
    (h1.pullForm I.isOpenEmbedding I.domain.mdifferentiable_toFun (θ.2.1 false))

/-- **The restriction to a cover** of a differential with poles is `p(z) dz / z` for a polynomial
`p`. -/
theorem exists_markPolynomial (θ : markForms A.map.curve.node A.map.toFun l (discMarks A.map))
    (k : Fin e) : ∃ p : Polynomial ℂ,
      (∀ z ≠ 0, pullForm (A.cover k) (θ.1 false) ⟨chartZero, chartZero_mem_atlas⟩ z =
        p.eval z / z) ∧ p.natDegree ≤ (l * (Γ.degree k : ℕ)).toNat ∧
      HasSimpleResidue (θ.1 false) (A.cover k ((0 : ℂ) : OnePoint ℂ)) (p.coeff 0) := by
  obtain ⟨h1, h2, h3⟩ := A.isAssembly.cover k
  have hc := A.map.mdifferentiable.continuous
  have hr (b y) : ∃ r, A.map.toFun y ≠ framePole b → HasSimpleResidue (θ.1 b) y r := by
    by_cases hy : A.map.toFun y = framePole b
    · exact ⟨0, fun h => (h hy).elim⟩
    · obtain ⟨r, hr⟩ := exists_hasSimpleResidue_of_mem_markForms hc A.map.toFun_node
        (finite_range _) θ.2 hy
      exact ⟨r, fun _ => hr⟩
  choose α hα using hr
  set S : Set A.map.curve.carrier := endSet A.map A.cover ∪ discMarks A.map
  have hS : S.Finite := finite_endSet.union (finite_range _)
  have hSk : A.cover k ⁻¹' S = {((0 : ℂ) : OnePoint ℂ), ∞} := by
    rw [preimage_union, A.isAssembly.mem_endSet_cover]
    exact union_eq_left.2 fun z hz => .inl (A.eq_zero_of_cover_mem_discMarks hz)
  have hval (b) {E : atlas ℂ A.map.curve.carrier} {z : ℂ} (hz : E.1.symm z ∉ S) :
      (E.1.symm ⁻¹' (S ∪ A.map.toFun ⁻¹' {framePole b})ᶜ).indicator (θ.1 b E) z = θ.1 b E z := by
    by_cases hb : E.1.symm z ∈ A.map.toFun ⁻¹' {framePole b}
    · refine (indicator_of_notMem (not_not.2 (.inr hb)) _).trans ((θ.2.1 b E E).2.1 fun h =>
        h.2 (.inr hb)).symm
    · exact indicator_of_mem (s := E.1.symm ⁻¹' (S ∪ _)ᶜ) (not_or.2 ⟨hz, hb⟩) _
  have hθ : HasLinePoles A.map.toFun l (fun b E =>
      (E.1.symm ⁻¹' (S ∪ A.map.toFun ⁻¹' {framePole b})ᶜ).indicator (θ.1 b E)) S α := by
    refine ⟨fun b => indicator_mem_formsOn (θ.2.1 b) (compl_subset_compl.2
      (union_subset_union_left _ (union_subset_union_left _ subset_union_left))),
      fun E z hz c hc hcz => ?_, fun b x _ hb =>
        hasSimpleResidue_congr hS (fun E z _ hz => hval b hz) (hα b x hb)⟩
    by_cases hzS : E.1.symm z ∈ S
    · rw [indicator_of_notMem (not_not.2 (.inl hzS)), indicator_of_notMem (not_not.2 (.inl hzS)),
        mul_zero]
    · rw [hval _ hzS, hval _ hzS]
      exact θ.2.2.1 E z hz c hc hcz
  have hσ := hθ.pullForm hS.isClosed hc h2 h1
  rw [hSk, show A.map.toFun ∘ A.cover k = OnePoint.map fun z : ℂ => z ^ (Γ.degree k : ℕ) from
    funext h3] at hσ
  obtain ⟨p, hp, hp1, hp2, -⟩ := hσ.exists_polynomial (Γ.degree_pos k).ne'
  refine ⟨p, fun z hz => ?_, Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun r hr =>
    hp1 r (by omega), ?_⟩
  · rw [← hp z hz]
    refine pullForm_congr fun e' he' => (hval false ?_).symm
    rw [e'.1.left_inv he', ← mem_preimage, hSk]
    exact not_or.2 ⟨fun h => hz (OnePoint.coe_injective h), OnePoint.coe_ne_infty z⟩
  · rw [hp2]
    exact hα false _ ((A.isAssembly.toFun_endPoint (k, false)).trans_ne (endPoint_ne_framePole _))

/-- The residue at a marked point that is the end of a cover. -/
theorem discResidue_eq_coeff (θ : markForms A.map.curve.node A.map.toFun l (discMarks A.map))
    {j : Fin h} {k : Fin e} (hv : IsPoint Γ m (slotVertex Γ m (.inr (j.castAdd n))))
    (hk : slotVertex Γ m (.inl (k, false)) = slotVertex Γ m (.inr (j.castAdd n))) {p : Polynomial ℂ}
    (hp : ∀ z ≠ 0, pullForm (A.cover k) (θ.1 false) ⟨chartZero, chartZero_mem_atlas⟩ z =
      p.eval z / z) : A.discResidue l j θ = p.coeff 0 := by
  obtain ⟨q, hq, -, hq0⟩ := A.exists_markPolynomial θ k
  obtain rfl : p = q := eq_of_eval_div fun z hz => (hp z hz).symm.trans (hq z hz)
  have h1 : A.map.curve.mark (j.castAdd n) = A.cover k ((0 : ℂ) : OnePoint ℂ) :=
    A.isAssembly.mark_cover _ (k, false) hk.symm (hk ▸ hv)
  exact (A.hasSimpleResidue_discResidue θ j).unique (h1 ▸ hq0)

/-- The residue at a marked point on the curve of a vertex. -/
theorem hasSimpleResidue_pullForm_curve
    (θ : markForms A.map.curve.node A.map.toFun l (discMarks A.map)) {v : Fin a ⊕ Fin b}
    (hv : ¬ IsPoint Γ m v) {y : Fin (numPoints Γ m v)} {j : Fin h}
    (hy : (slots Γ m v)[(y : ℕ)]? = some (.inr (j.castAdd n))) :
    HasSimpleResidue (pullForm (A.curve v) (θ.1 v.isRight)) ((A.part v).mark y)
      (A.discResidue l j θ) := by
  obtain ⟨h1, h2, -⟩ := A.isAssembly.curve v hv
  have := nonempty_carrier (A.part v)
  have hb : v.isRight = false := by
    rw [← slotVertex_of_getElem? hy]
    simp [slotVertex]
  have h3 := A.hasSimpleResidue_discResidue θ j
  rw [A.isAssembly.mark_curve v y _ hv hy, ← hb] at h3
  exact h3.pullForm h2 h1 (θ.2.1 _)

end AssembledMap

variable {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m} {l : ℤ}
  {φ : ∀ v k, (A.part v).carrier → ((D k).part v).carrier}
  {θ : ∀ k, markForms (D k).map.curve.node (D k).map.toFun l (discMarks (D k).map)}
  {θ₀ : markForms A.map.curve.node A.map.toFun l (discMarks A.map)}

/-- **The residues at the marked points for discs converge.** -/
theorem TendsToMarkForm.tendsto_discResidue (H : TendsToMarkForm φ θ θ₀)
    (hφ : ∀ v, IsNearLimit (A.part v) (fun k => (D k).part v) (φ v)) (j : Fin h) :
    Tendsto (fun k => (D k).discResidue l j (θ k)) atTop (𝓝 (A.discResidue l j θ₀)) := by
  by_cases hv : IsPoint Γ m (slotVertex Γ m (.inr (j.castAdd n)))
  · obtain ⟨⟨i, s⟩, hs⟩ := A.isAssembly.exists_slotVertex_eq hv
    obtain rfl : s = false := (isRight_slotVertex (Γ := Γ) (m := m) (i, s)).symm.trans
      ((congrArg Sum.isRight hs).trans (by simp [slotVertex]))
    choose p hp hp1 using fun (B : AssembledMap Γ m)
      (θ : markForms B.map.curve.node B.map.toFun l (discMarks B.map)) =>
        B.exists_markPolynomial θ i
    simp only [fun (B : AssembledMap Γ m) θ => B.discResidue_eq_coeff θ hv hs (hp B θ)]
    refine Polynomial.tendsto_coeff_of_tendsto_eval (fun k => (hp1 _ _).1) (hp1 _ _).1
      (finite_singleton (0 : ℂ)) (fun z hz => ?_) 0
    have h1 (B : AssembledMap Γ m)
        (θ : markForms B.map.curve.node B.map.toFun l (discMarks B.map)) :
        (p B θ).eval z = pullForm (B.cover i) (θ.1 false) ⟨chartZero, chartZero_mem_atlas⟩ z * z :=
      by rw [hp B θ z hz, div_mul_cancel₀ _ hz]
    simp only [h1]
    exact (H.cover i z hz).mul_const z
  · obtain ⟨y, hy, hjy⟩ := exists_getElem?_slots (Γ := Γ) (m := m) (.inr (j.castAdd n))
    rw [A.isAssembly.length_slots _ hv] at hy
    have hy' : (⟨y, hy⟩ : Fin _) ∈ poleMarks Γ m (slotVertex Γ m (.inr (j.castAdd n))) :=
      mem_poleMarks.2 (.inr ⟨j, hjy⟩)
    have h1 (B : AssembledMap Γ m)
        (θ : markForms B.map.curve.node B.map.toFun l (discMarks B.map)) :
        markResidue _ _ ⟨_, hy'⟩ ⟨_, B.pullForm_mem_poleForms θ hv⟩ = B.discResidue l j θ :=
      (hasSimpleResidue_markResidue _ _).unique (B.hasSimpleResidue_pullForm_curve θ hv hjy)
    simp only [← h1]
    exact tendsto_markResidue (hφ _) (tendsToVector_of_tendsToForm (hφ _) (finite_range _)
      (H.curve _ hv)) _

end GromovWitten.FixedMaps
