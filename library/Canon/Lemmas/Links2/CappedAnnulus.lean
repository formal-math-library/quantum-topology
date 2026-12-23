import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.Diagram.SphereDiagrams
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Two circles about the origin

The plane without `0` is an annulus with circles about `0`. Two of these circles and the points `0`
and `∞` of the sphere form a pointed Heegaard diagram.

## Main definitions

* `Published2.polarDiagram`: the diagram on the sphere with the basepoints `0` and `∞`.
* `Published2.annulusCircle b`: the circle of radius `exp b` in the plane without `0`.
* `Published2.annulusToSphere`: the inclusion of the plane without `0` in the sphere.
-/

open Set Topology
open Canon.Models.RiemannSphereOnePoint FloerAnalysis FloerAnalysis.PlaneCircles
  FloerAnalysis.SphereDiagrams TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Published2

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- A circle about `0` separates `0` from `∞`. -/
theorem existsUnique_polar {r : ℝ} (hr : 0 < r) :
    ∀ p ∉ ⋃ _ : Fin 1, range (planeCircle 0 r), ∃! m, (![((0 : ℂ) : OnePoint ℂ), OnePoint.infty] :
      Fin 2 → OnePoint ℂ) m ∈ connectedComponentIn (⋃ _ : Fin 1, range (planeCircle 0 r))ᶜ p := by
  set K : Set (OnePoint ℂ) := ⋃ _ : Fin 1, range (planeCircle 0 r)
  have hK : K = range (planeCircle 0 r) := iUnion_const _
  have h2 : r < ‖((2 * r : ℝ) : ℂ) - 0‖ := by
    rw [sub_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hO : IsPreconnected (((↑) : ℂ → OnePoint ℂ) '' {z | r < ‖z - 0‖} ∪ {OnePoint.infty}) :=
    ((isPreconnected_outside 0 hr.le).image _ OnePoint.continuous_coe.continuousOn).subset_closure
      subset_union_left (union_subset subset_closure (singleton_subset_iff.2
        (infty_mem_closure_image (R := r) fun z hz => by simpa using hz)))
  have hinf : OnePoint.infty ∈ connectedComponentIn Kᶜ (((2 * r : ℝ) : ℂ) : OnePoint ℂ) := by
    refine hO.subset_connectedComponentIn (Or.inl ⟨_, h2, rfl⟩) ?_ (Or.inr rfl)
    rw [hK]
    rintro _ (⟨z, hz, rfl⟩ | rfl)
    · exact fun h => hz.ne' ((coe_mem_range_planeCircle hr).1 h)
    · exact infty_notMem_range_planeCircle 0 r
  have hmem : ∀ p, OnePoint.infty ∈ connectedComponentIn Kᶜ p ↔
      (((2 * r : ℝ) : ℂ) : OnePoint ℂ) ∈ connectedComponentIn Kᶜ p := fun p => by
    constructor <;> intro h
    · rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hinf]
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hinf⟩)
    · rwa [connectedComponentIn_eq h]
  refine fun p hp => (existsUnique_congr fun m => ?_).1
    (existsUnique_component_one (w₀ := 0) hr (Or.inl ⟨by simpa using hr, h2⟩) p hp)
  fin_cases m
  · exact Iff.rfl
  · exact (hmem p).symm

/-- The diagram of genus zero with the basepoints `0` and `∞` whose lower and upper circles are the
circles about `0` of radii `exp b` and `exp (-b)`. -/
def polarDiagram {b : ℝ} (hb : |(0 : ℝ)| ≠ |b|) : PointedDiagram where
  genus := 0
  k := 2
  d := 1
  d_add_one := rfl
  d_pos := Nat.one_pos
  Surface := OnePoint ℂ
  isOfType := Surface.isOfType_onePoint_complex
  lower _ := planeCircle 0 (Real.exp b)
  upper _ := planeCircle 0 (Real.exp (-b))
  w := ![((0 : ℂ) : OnePoint ℂ), OnePoint.infty]
  lower_isSmoothEmbedding _ := isSmoothEmbedding_planeCircle 0 (Real.exp_pos b).ne'
  upper_isSmoothEmbedding _ := isSmoothEmbedding_planeCircle 0 (Real.exp_pos (-b)).ne'
  lower_disjoint i j hij := absurd (Subsingleton.elim i j) hij
  upper_disjoint i j hij := absurd (Subsingleton.elim i j) hij
  transverse _ _ := velocity_independent (Real.exp_pos b) (Real.exp_pos (-b))
    (fun h => hb (by
      rw [sub_self, norm_zero, eq_comm, abs_eq_zero, sub_eq_zero, Real.exp_eq_exp, self_eq_neg] at h
      rw [h]))
    (by simpa using (add_pos (Real.exp_pos b) (Real.exp_pos (-b))).ne)
  w_injective i j h := by
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  w_notMem m := by
    rw [iUnion_const, iUnion_const]
    fin_cases m
    · simp [coe_mem_range_planeCircle (Real.exp_pos b),
        coe_mem_range_planeCircle (Real.exp_pos (-b)), (Real.exp_pos b).ne, (Real.exp_pos (-b)).ne]
    · exact fun h => h.elim (infty_notMem_range_planeCircle 0 _)
        (infty_notMem_range_planeCircle 0 _)
  lower_component := existsUnique_polar (Real.exp_pos b)
  upper_component := existsUnique_polar (Real.exp_pos (-b))

/-- The lower and the upper circle differ. -/
theorem range_polarDiagram_ne {b : ℝ} (hb : |(0 : ℝ)| ≠ |b|) (i j : Fin 1) :
    range ((polarDiagram hb).lower i) ≠ range ((polarDiagram hb).upper j) := fun h => by
  have h1 := (coe_mem_range_planeCircle (c := 0) (z := (Real.exp b : ℂ)) (Real.exp_pos (-b))).1
    (h.subset ((coe_mem_range_planeCircle (Real.exp_pos b)).2 (by simp)))
  rw [sub_zero, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos b).le, Real.exp_eq_exp,
    self_eq_neg] at h1
  exact hb (congrArg _ h1.symm)

/-- The plane without `0`, an open annulus. -/
abbrev Annulus : Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The circle of radius `exp b` about `0` in the plane without `0`. -/
def annulusCircle (b : ℝ) (z : Circle) : Annulus :=
  ⟨Real.exp b * z, mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos b).ne') z.coe_ne_zero⟩

/-- The inclusion of the plane without `0` in the sphere. -/
def annulusToSphere (z : Annulus) : OnePoint ℂ := (z : ℂ)

theorem contMDiff_annulusToSphere : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ annulusToSphere :=
  contMDiff_coe.comp contMDiff_subtype_val

theorem isOpenEmbedding_annulusToSphere : IsOpenEmbedding annulusToSphere :=
  OnePoint.isOpenEmbedding_coe.comp Annulus.isOpen.isOpenEmbedding_subtypeVal

/-- The differential of the inclusion of the plane in the sphere. -/
theorem hasMFDerivAt_coe (z : ℂ) : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : ℂ → OnePoint ℂ) z
    (ContinuousLinearMap.id ℝ ℂ) :=
  ⟨OnePoint.continuous_coe.continuousAt,
    (hasFDerivWithinAt_id z _).congr (fun w _ => chartZero_coe w) (chartZero_coe _)⟩

theorem isOrientationPreservingOn_coe :
    IsOrientationPreservingOn ((↑) : ℂ → OnePoint ℂ) univ := fun z _ => by
  rw [(hasMFDerivAt_coe z).mfderiv]
  exact one_pos.trans_eq (LinearMap.det_id (A := ℝ) (M := ℂ)).symm

theorem isOrientationPreservingOn_annulusToSphere :
    IsOrientationPreservingOn annulusToSphere univ := fun z _ => by
  have e : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) annulusToSphere z = ContinuousLinearMap.id ℝ ℂ := by
    refine (mfderiv_comp z (hasMFDerivAt_coe z).mdifferentiableAt
      ((contMDiff_subtype_val (n := 1) z).mdifferentiableAt one_ne_zero)).trans ?_
    rw [Manifold.mfderiv_opens_subtype_val, (hasMFDerivAt_coe z).mfderiv]
    rfl
  rw [e]
  exact one_pos.trans_eq (LinearMap.det_id (A := ℝ) (M := ℂ)).symm

variable {b : ℝ}

/-- The plane without `0` leaves out the basepoints of the sphere. -/
theorem range_annulusToSphere (hb : |(0 : ℝ)| ≠ |b|) :
    range annulusToSphere = (range (polarDiagram hb).w)ᶜ := by
  ext p
  induction p using OnePoint.rec with
  | infty =>
    exact iff_of_false (fun ⟨_, hz⟩ => OnePoint.coe_ne_infty _ hz) fun h => h ⟨(1 : Fin 2), rfl⟩
  | coe z =>
    constructor
    · rintro ⟨y, hy⟩ ⟨m, hm⟩
      change Fin 2 at m
      obtain rfl : (y : ℂ) = z := OnePoint.coe_injective hy
      fin_cases m
      · exact y.2 (OnePoint.coe_injective hm).symm
      · exact OnePoint.coe_ne_infty _ hm.symm
    · exact fun h => ⟨⟨z, fun hz => h ⟨(0 : Fin 2), congrArg _ hz.symm⟩⟩, rfl⟩

/-- The circles about `0` are those of the sphere. -/
theorem range_annulusToSphere_comp (b : ℝ) :
    range (annulusToSphere ∘ annulusCircle b) = range (planeCircle 0 (Real.exp b)) :=
  congrArg range (funext fun _ => congrArg ((↑) : ℂ → OnePoint ℂ) (zero_add _).symm)

end Published2
