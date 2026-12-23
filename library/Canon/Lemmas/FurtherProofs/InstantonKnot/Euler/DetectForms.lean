/-
Slices on which closed differential forms are detected.
-/
import Canon.Lemmas.Manifold.CircleLattice.FirstBetti
import Canon.Lemmas.Manifold.NullHomotopy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Detection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.FrameForms
import Canon.Manifold.DeRhamMap

/-!
# Maps which detect closed forms

A map into a manifold detects the closed forms of one degree if they are exact as soon as their
pull-backs are.  This is a property of the smooth manifold alone.  If the slices of an end of a
Riemannian manifold have it, then the end detects closed forms given by their components.

## Main definition

* `FurtherProofs.InstantonKnot.DetectsForms J I s q`: the map `s` detects closed forms of degree
  `q`.

## Main results

* `FurtherProofs.InstantonKnot.detectsForms_of_homotopy`: deformation retracts.
* `FurtherProofs.InstantonKnot.detectsForms_level`: levels of the product with the line.
* `FurtherProofs.InstantonKnot.DetectsForms.of_comp`: diffeomorphisms.
* `FurtherProofs.InstantonKnot.MetricFrame.End.detectsOneForms`,
  `FurtherProofs.InstantonKnot.MetricFrame.End.detectsTwoForms`: ends.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Module

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type} [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} {P : Type} [TopologicalSpace P] [ChartedSpace H'' P]
  [IsManifold K ∞ P] {s : N → M} {q : ℕ}

variable (J I) in
/-- A closed form of degree `q` is exact if its pull-back along `s` is exact. -/
def DetectsForms (s : N → M) (q : ℕ) : Prop :=
  ∀ ⦃θ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ⦄, IsSmoothForm I θ →
    Manifold.extDeriv I θ = 0 → pullback J I s θ ∈ exactForms J N q → θ ∈ exactForms I M q

/-- **A deformation retract** detects closed forms. -/
theorem detectsForms_of_homotopy [FiniteDimensional ℝ E] [I.Boundaryless] {r : M → N}
    (hr : ContMDiff I J ∞ r) (hs : ContMDiff J I ∞ s) {h : M × ℝ → M}
    (hh : ContMDiff (I.prod 𝓘(ℝ)) I ∞ h) (h1 : ∀ x, h (x, 1) = x) (h0 : ∀ x, h (x, 0) = s (r x)) :
    DetectsForms J I s q := fun θ hθ hd hs' => by
  have h2 := pullback_sub_mem_exactForms_of_homotopy (f := id) (g := s ∘ r) hh h1 h0 hθ hd
  rw [pullback_id, pullback_comp (hs.mdifferentiable (by simp)) (hr.mdifferentiable (by simp))]
    at h2
  simpa using add_mem h2 (pullback_mem_exactForms ⟨r, hr⟩ hs')

/-- **A level of the product with the line** detects closed forms. -/
theorem detectsForms_level [FiniteDimensional ℝ E] [I.Boundaryless] (f : N ≃ₘ⟮J, I⟯ M) (c : ℝ)
    (q : ℕ) : DetectsForms J (𝓘(ℝ, ℝ).prod I) (fun y => (c, f y)) q :=
  detectsForms_of_homotopy (r := fun x : ℝ × M => f.symm x.2)
    (h := fun p => (c + p.2 * (p.1.1 - c), p.1.2)) (f.symm.contMDiff.comp contMDiff_snd)
    (contMDiff_const.prodMk f.contMDiff)
    ((contMDiff_const.add (contMDiff_snd.mul ((contMDiff_fst.comp contMDiff_fst).sub
      contMDiff_const))).prodMk (contMDiff_snd.comp contMDiff_fst)) (fun x => by simp)
    fun x => by simp

/-- Detection is invariant under diffeomorphisms. -/
theorem DetectsForms.of_comp {a : M → P} {b : P → M} (ha : ContMDiff I K ∞ a)
    (hb : ContMDiff K I ∞ b) (hba : ∀ x, b (a x) = x) (hs : ContMDiff J I ∞ s)
    (h : DetectsForms J K (a ∘ s) q) : DetectsForms J I s q := fun θ hθ hd hs' => by
  have ha' := ha.mdifferentiable (by simp)
  have h1 : pullback I K a (pullback K I b θ) = θ := by
    rw [← pullback_comp (hb.mdifferentiable (by simp)) ha', show b ∘ a = id from funext hba,
      pullback_id]
  rw [← h1]
  refine pullback_mem_exactForms ⟨a, ha⟩ (h (hθ.pullback hb) ?_ ?_)
  · rw [extDeriv_pullback hθ hb, hd, pullback_zero]
  · rw [pullback_comp ha' (hs.mdifferentiable (by simp)), h1]
    exact hs'

/-- A form is determined by its values on the frame. -/
theorem MetricFrame.ext_form {n : ℕ} (T : MetricFrame I M n) {x : M}
    {η θ : TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}
    (h : ∀ v : Fin q → Fin n, η (fun i => T.frame (v i) x) = θ fun i => T.frame (v i) x) :
    η = θ := by
  obtain ⟨b, hb⟩ := T.exists_basis_eq_frame x
  refine ContinuousAlternatingMap.toAlternatingMap_injective (b.ext_alternating fun v _ => ?_)
  simp only [hb]
  exact h v

/-- A two-form is determined by its values on pairs of the frame. -/
theorem MetricFrame.ext_twoForm {n : ℕ} (T : MetricFrame I M n) {x : M}
    {η θ : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ i j, η ![T.frame i x, T.frame j x] = θ ![T.frame i x, T.frame j x]) : η = θ :=
  T.ext_form fun v => by
    have h1 : (fun i => T.frame (v i) x) = ![T.frame (v 0) x, T.frame (v 1) x] := by
      funext i
      fin_cases i <;> rfl
    rw [h1]
    exact h _ _

/-- **A one-form is exact** if its components are the derivatives of a function. -/
theorem MetricFrame.mem_exactForms_one_iff {n : ℕ} (T : MetricFrame I M n)
    {θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} : θ ∈ exactForms I M 1 ↔
      ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ T.components θ = (trivial T ℝ).gradient f := by
  refine (Manifold.mem_exactForms_one_iff θ).trans (exists_congr fun f => and_congr_right fun _ =>
    ⟨fun h => funext fun x => PiLp.ext fun i => (h x _).trans (deriv_trivial i f x).symm,
      fun h x v => ?_⟩)
  obtain ⟨b, hb⟩ := T.exists_basis_eq_frame x
  have h1 (w : E) : θ x ![w] = (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)).symm
      (θ x) w := congrArg (θ x) (funext fun i => by fin_cases i; rfl)
  have h2 : ((ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)).symm (θ x)).toLinearMap =
      (mvfderiv I f x).toLinearMap := b.ext fun i => by
    have h3 := congrArg (fun a : PiLp 2 fun _ : Fin n => ℝ => a i) (congrFun h x)
    rw [hb]
    exact (h1 _).symm.trans (h3.trans (deriv_trivial i f x))
  exact (h1 v).trans (LinearMap.congr_fun h2 v)

namespace MetricFrame.End

variable {T : MetricFrame I M 4} (e : T.End J) {t : ℝ}

/-- The slices are smooth. -/
theorem contMDiff_slice (ht : 0 < e.sign * t) : ContMDiff J I ∞ fun y => e.map (t, y) := fun y =>
  (e.isIdentification.contMDiffAt ((e.mem_source_map (t, y)).2 ht)).comp y
    (contMDiff_const.prodMk contMDiff_id y)

/-- The frame of a slice. -/
theorem mfderiv_slice_frame (ht : 0 < e.sign * t) (i : Fin 3) (y : e.Slice) :
    mfderiv J I (fun y => e.map (t, y)) y (e.frame.frame i y) = T.frame i.succ (e.map (t, y)) := by
  have hp := (e.mem_source_map (t, y)).2 ht
  have h0 : ContMDiff J (𝓘(ℝ, ℝ).prod J) ∞ fun y : e.Slice => (t, y) :=
    contMDiff_const.prodMk contMDiff_id
  have h1 := mfderiv_comp y ((e.isIdentification.contMDiffAt hp).mdifferentiableAt (by simp))
    (h0.mdifferentiable (by simp) y)
  rw [← e.isIdentification.mfderiv_frame i.succ (t, y) hp]
  refine (congrArg (fun L : E' →L[ℝ] E => L (e.frame.frame i y)) h1).trans ?_
  rw [mfderiv_prod_right]
  rfl

/-- The pull-back of a form to a slice on the frame. -/
theorem pullback_slice_frame (ht : 0 < e.sign * t) {q : ℕ}
    (θ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) (y : e.Slice) (v : Fin q → Fin 3) :
    pullback J I (fun y => e.map (t, y)) θ y (fun i => e.frame.frame (v i) y) =
      θ (e.map (t, y)) fun i => T.frame (v i).succ (e.map (t, y)) :=
  congrArg (θ (e.map (t, y))) (funext fun i => e.mfderiv_slice_frame ht (v i) y)

variable [FiniteDimensional ℝ E'] [J.Boundaryless] (ht : 0 < e.sign * t)
include ht

/-- The slices of an end are homotopic to each other. -/
theorem detectsForms_slice {q : ℕ} (h : DetectsForms J I (fun y => e.map (t, y)) q) {t' : ℝ}
    (ht' : 0 < e.sign * t') : DetectsForms J I (fun y => e.map (t', y)) q := fun θ hθ hd hs => by
  let u (s : ℝ) : ℝ := t' + Real.smoothTransition s * (t - t')
  have hu (s : ℝ) : 0 < e.sign * u s := by
    have h1 := Real.smoothTransition.nonneg s
    have h2 := Real.smoothTransition.le_one s
    have h3 : e.sign * u s = (1 - Real.smoothTransition s) * (e.sign * t') +
      Real.smoothTransition s * (e.sign * t) := by ring
    obtain h4 | h4 := h1.eq_or_lt
    · rw [h3, ← h4]
      linarith
    · nlinarith
  have h0 : ContDiff ℝ ∞ u :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have h1 := pullback_sub_mem_exactForms_of_homotopy (a := 0) (b := 1)
    (h := fun p : e.Slice × ℝ => e.map (u p.2, p.1)) (fun p =>
      (e.isIdentification.contMDiffAt ((e.mem_source_map _).2 (hu p.2))).comp p
        ((h0.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst p)) (fun _ => rfl) (fun _ => rfl)
    hθ hd
  have h2 : u 1 = t := by simp [u]
  have h3 : u 0 = t' := by simp [u]
  simp only [h2, h3] at h1
  exact h hθ hd (by simpa using add_mem h1 hs)

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M]

/-- **An end detects closed one-forms** if one of its slices does. -/
theorem detectsOneForms (h : DetectsForms J I (fun y => e.map (t, y)) 1) : e.DetectsOneForms := by
  rintro a ha hd ⟨t', ht', g, hg, hga⟩
  obtain ⟨θ, hθ, rfl⟩ := T.exists_components_eq ha
  refine (T.mem_exactForms_one_iff).1 (e.detectsForms_slice ht h ht' hθ (funext fun x =>
    T.ext_twoForm fun i j => (T.extDeriv_components hθ i j x).symm.trans (hd i j x))
    (e.frame.mem_exactForms_one_iff.2 ⟨g, hg, funext fun y => PiLp.ext fun i => ?_⟩))
  refine Eq.trans ?_ (hga y i)
  have h1 := e.pullback_slice_frame ht' θ y fun _ => i
  rwa [← Matrix.vec_single_eq_const, ← Matrix.vec_single_eq_const] at h1

/-- **An end detects closed two-forms** if one of its slices does. -/
theorem detectsTwoForms (h : DetectsForms J I (fun y => e.map (t, y)) 2) : e.DetectsTwoForms := by
  rintro b hb ⟨t', ht', g, hg, hgb⟩
  have h0 (x : M) : ∃ θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm I θ ∧
      ∀ᶠ y in 𝓝 x, ∀ i j, b i j y = Manifold.extDeriv I θ y ![T.frame i y, T.frame j y] := by
    obtain ⟨a, ha, hab⟩ := hb x
    obtain ⟨θ, hθ, rfl⟩ := T.exists_components_eq ha
    exact ⟨θ, hθ, hab.mono fun y hy i j => (hy i j).trans (T.extDeriv_components hθ i j y)⟩
  choose θ hθ hθb using h0
  let η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ := fun x => Manifold.extDeriv I (θ x) x
  have hη (x : M) : ∀ᶠ y in 𝓝 x, η y = Manifold.extDeriv I (θ x) y := (hθb x).mono fun y hy =>
    T.ext_twoForm fun i j => ((hθb y).self_of_nhds i j).symm.trans (hy i j)
  have hs : IsSmoothForm I η := isSmoothForm_of_forall_contDiffWithinAt fun x => by
    have h1 : formInChartB I x η =ᶠ[𝓝[range I] (extChartAt I x x)]
        formInChartB I x (Manifold.extDeriv I (θ x)) :=
      formInChart_eventuallyEq_of_eventuallyEq x (mem_extChartAt_target x)
        (by rw [extChartAt_to_inv]; exact hη x)
    exact (((hθ x).extDeriv x _ (mem_extChartAt_target x)).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin x)).congr_of_eventuallyEq h1
        (h1.self_of_nhdsWithin (mem_range_self _))
  have hd : Manifold.extDeriv I η = 0 := funext fun x =>
    (extDeriv_congr_of_eventuallyEq (hη x)).trans (congrFun (extDeriv_extDeriv (hθ x)) x)
  obtain ⟨γ, hγ, rfl⟩ := e.frame.exists_components_eq hg
  have h1 : pullback J I (fun y => e.map (t', y)) η = Manifold.extDeriv J γ :=
    funext fun y => e.frame.ext_twoForm fun i j => by
      refine Eq.trans ?_ ((((hθb _).self_of_nhds _ _).symm.trans (hgb y i j)).trans
        (e.frame.extDeriv_components hγ i j y))
      exact congrArg (η (e.map (t', y))) (funext fun k => by
        fin_cases k <;> exact e.mfderiv_slice_frame ht' _ y)
  obtain ⟨α, hα⟩ := e.detectsForms_slice ht h ht' hs hd ⟨⟨γ, hγ⟩, h1.symm⟩
  refine ⟨T.components α.1, T.isSmooth_components α.2, funext fun i => funext fun j =>
    funext fun x => ?_⟩
  rw [T.extDeriv_components α.2, (hθb x).self_of_nhds i j]
  exact congrArg (fun L : E [⋀^Fin 2]→L[ℝ] ℝ => L ![T.frame i x, T.frame j x]) (congrFun hα x).symm

end MetricFrame.End

end FurtherProofs.InstantonKnot
