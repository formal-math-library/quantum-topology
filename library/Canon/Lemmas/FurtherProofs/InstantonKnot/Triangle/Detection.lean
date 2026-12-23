/-
Closed differential forms on the cobordisms of a triangle of surgeries.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Bridge

/-!
# Closed forms on the cobordisms of a triangle of surgeries

The levels near the ends of a cobordism of the triangle detect closed one-forms.  At an end whose
core is not null-homologous over the real numbers they detect closed two-forms too.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.detectsForms_one`,
  `FurtherProofs.InstantonKnot.Circuit.detectsForms_two`: levels.
* `FurtherProofs.InstantonKnot.Circuit.detectsOneForms`,
  `FurtherProofs.InstantonKnot.Circuit.detectsTwoForms`: ends for any metric.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.Circuit

section

variable {i l : Fin 3} {z₀ : Circle}
  {Y Y' : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y']
  {τ : Circle × ℂ → Y} {ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Y' ∞} {τ' : Circle × ℂ → Y'}
  (hτ : IsTube τ)

variable (h : IsFilling i τ ψ τ')
include h

omit [IsManifold (𝓡 3) ∞ Y'] in
/-- The projection to the filling is smooth. -/
theorem contMDiff_side : ContMDiff (𝓡 4) (𝓡 3) ∞ fun x : side hτ l i =>
    (levelMap hτ ψ τ' i (x : bridge hτ l)).2 := fun x => by
  obtain ⟨Φ, h1, h2, -⟩ := exists_levels hτ h
  have h4 := (Φ.isLocalDiffeomorphAt _ _ _ (h2.ge x.2)).contMDiffAt
  rw [funext h1] at h4
  exact contMDiffAt_snd.comp x (h4.comp x ((contMDiff_subtype_val.comp contMDiff_subtype_val) x))

/-- The levels over the arc of a line detect closed forms off the core. -/
theorem detectsForms_side (hi : i ≠ l) (hz : z₀ ∈ arc i) (hz' : z₀ ∈ around l)
    {s : Y' → side hτ l i} (hs : ∀ y, levelMap hτ ψ τ' i (s y : bridge hτ l) = (z₀, y)) :
    ContMDiff (𝓡 3) (𝓡 4) ∞ s ∧ ∀ q, DetectsForms (𝓡 3) (𝓡 4) s q := by
  obtain ⟨Φ, h1, h2, h3⟩ := exists_levels hτ h
  have hx (x : side hτ l i) : ((x : bridge hτ l) : Circuit hτ) ∈ Φ.source := h2 ▸ x.2
  have hfst {q : Circle × Y'} (hq : q ∈ Φ.target) : height hτ (Φ.symm q) = q.1 := by
    rw [← levelMap_fst hτ h, ← h1]
    exact congrArg Prod.fst (Φ.right_inv hq)
  have hs' (y : Y') : ((s y : bridge hτ l) : Circuit hτ) = Φ.symm (z₀, y) := by
    rw [← hs y, ← h1]
    exact (Φ.left_inv (hx _)).symm
  have hq (x : side hτ l i) (t : ℝ) : (slide z₀ (height hτ (x : bridge hτ l)) t,
      (levelMap hτ ψ τ' i (x : bridge hτ l)).2) ∈ Φ.target := by
    have h4 := Φ.map_source (hx x)
    rw [h3] at h4 ⊢
    have h5 : height hτ (x : bridge hτ l) = (Φ (x : bridge hτ l)).1 := by
      rw [h1, levelMap_fst hτ h]
    refine h4.imp (fun h6 => ?_) fun h6 =>
      slide_mem_arc hi hz hz' (h5 ▸ h6) (x : bridge hτ l).2 t
    rwa [h1] at h6
  have hsm : ContMDiff (𝓡 3) (𝓡 4) ∞ s := by
    refine contMDiff_opens_iff.2 (contMDiff_opens_iff.2 ?_)
    simp only [hs']
    exact fun y => ((Φ.symm.isLocalDiffeomorphAt _ _ _ (h3 ▸ Or.inr hz :
      (z₀, y) ∈ Φ.target)).contMDiffAt).comp y (contMDiffAt_const.prodMk contMDiffAt_id)
  have hv : ContMDiff (𝓡 4) (𝓡 4) ∞ fun x : side hτ l i => ((x : bridge hτ l) : Circuit hτ) :=
    contMDiff_subtype_val.comp contMDiff_subtype_val
  have hr := contMDiff_side hτ h (l := l)
  refine ⟨hsm, fun q => detectsForms_of_homotopy hr hsm (h := fun p =>
    ⟨⟨Φ.symm (slide z₀ (height hτ (p.1 : bridge hτ l)) p.2,
      (levelMap hτ ψ τ' i (p.1 : bridge hτ l)).2), ?_⟩, ?_⟩) ?_ (fun x => ?_) fun x => ?_⟩
  · show height hτ _ ∈ around l
    rw [hfst (hq p.1 p.2)]
    exact slide_mem_around hz' (p.1 : bridge hτ l).2 p.2
  · exact h2.le (Φ.map_target (hq p.1 p.2))
  · refine contMDiff_opens_iff.2 (contMDiff_opens_iff.2 fun p => ?_)
    have h4 : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : side hτ l i × ℝ => (height hτ (p.1 : bridge hτ l), p.2)) p :=
      (((contMDiff_height hτ).comp (hv.comp contMDiff_fst)).prodMk contMDiff_snd) p
    have h5 := (contMDiffAt_slide hz' (p.1 : bridge hτ l).2 p.2).comp p h4
    exact (Φ.symm.isLocalDiffeomorphAt _ _ _ (hq p.1 p.2)).contMDiffAt.comp
      (f := fun p : side hτ l i × ℝ => (slide z₀ (height hτ (p.1 : bridge hτ l)) p.2,
        (levelMap hτ ψ τ' i (p.1 : bridge hτ l)).2)) p (h5.prodMk ((hr.comp contMDiff_fst) p))
  · refine Subtype.ext (Subtype.ext ?_)
    simp only [slide_one, ← levelMap_fst hτ h, ← h1]
    exact Φ.left_inv (hx x)
  · refine Subtype.ext (Subtype.ext ?_)
    simp only [slide_zero, hs']

omit [IsManifold (𝓡 3) ∞ Y'] in
/-- The levels over the arc of a line have coordinates about the line. -/
theorem mem_side_of_levelMap_eq (hz : z₀ ∈ arc i) {x : bridge hτ l} {y : Y'}
    (hx : levelMap hτ ψ τ' i x = (z₀, y)) : x ∈ side hτ l i := Or.inr (by
  show height hτ x ∈ arc i
  rwa [← levelMap_fst hτ h, hx])

variable [SecondCountableTopology Y] (hi : i ≠ l) (hz : z₀ ∈ arc i) (hz' : z₀ ∈ around l)
  {s : Y' → bridge hτ l} (hs : ∀ y, levelMap hτ ψ τ' i (s y) = (z₀, y))
include hi hz hz' hs

/-- **A level over the arc of a line detects closed one-forms** on the part between two arcs. -/
theorem detectsForms_one : DetectsForms (𝓡 3) (𝓡 4) s 1 := by
  obtain ⟨i', h1, h2⟩ := (by decide : ∀ i l : Fin 3, i ≠ l → ∃ i', i' ≠ l ∧ i ≠ i') i l hi
  obtain ⟨b, hb, -⟩ := exists_isHandle hτ hi h1 h2
  obtain ⟨h3, h4⟩ := detectsForms_side hτ h hi hz hz'
    (s := fun y => ⟨s y, mem_side_of_levelMap_eq hτ h hz (hs y)⟩) hs
  exact hb.detectsForms_one h3 (h4 1)

/-- **A level over the arc of a line detects closed two-forms** on the part between two arcs, if a
closed one-form on the filling is not exact on the core. -/
theorem detectsForms_two {α : (y : Y') → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡 3) α) (hd : Manifold.extDeriv (𝓡 3) α = 0)
    (hα' : pullback (𝓡 1) (𝓡 3) (fun a => τ' (a, 0)) α ∉ exactForms (𝓡 1) Circle 1) :
    DetectsForms (𝓡 3) (𝓡 4) s 2 := by
  obtain ⟨i', h1, h2⟩ := (by decide : ∀ i l : Fin 3, i ≠ l → ∃ i', i' ≠ l ∧ i ≠ i') i l hi
  obtain ⟨b, hb, p, hp, hp'⟩ := exists_isHandle hτ hi h1 h2
  obtain ⟨h3, h4⟩ := detectsForms_side hτ h hi hz hz'
    (s := fun y => ⟨s y, mem_side_of_levelMap_eq hτ h hz (hs y)⟩) hs
  have hr := contMDiff_side hτ h (l := l)
  have hk (a : Circle) : b (a, 0) ∈ side hτ l i := (hb.apply_mem_iff _).2 a.coe_ne_zero
  refine hb.detectsForms_two h3 (h4 2) (hα.pullback hr) (by rw [extDeriv_pullback hα hr, hd,
    pullback_zero]) (k := fun a => ⟨b (a, 0), hk a⟩) (fun _ => rfl) fun h5 => hα' ?_
  have hks : ContMDiff (𝓡 1) (𝓡 4) ∞ fun a : Circle => (⟨b (a, 0), hk a⟩ : side hτ l i) :=
    contMDiff_opens_iff.2 hb.contMDiff_circle
  rw [← pullback_comp (hr.mdifferentiable (by simp)) (hks.mdifferentiable (by simp))] at h5
  have h6 (a : Circle) : (levelMap hτ ψ τ' i (b (a, 0))).2 = τ' (tube i (p a)) := by
    rw [hp, levelMap_plane]
  obtain h7 | h7 := hp'
  · rwa [show (fun a : Circle => τ' (a, 0)) = _ from funext fun a =>
      ((h6 a).trans (congrArg τ' (h7 a))).symm]
  · let c : C^∞⟮𝓡 1, Circle; 𝓡 1, Circle⟯ := ⟨_, contMDiff_inv (𝓡 1) ∞⟩
    have h8 := pullback_mem_exactForms c h5
    rw [← pullback_comp ((hr.comp hks).mdifferentiable (by simp))
      (c.contMDiff.mdifferentiable (by simp))] at h8
    rwa [show (fun a : Circle => τ' (a, 0)) = _ from funext fun a => ((h6 a⁻¹).trans
      ((congrArg τ' (h7 a⁻¹)).trans (by rw [inv_inv]))).symm]

end

section End

variable {i l : Fin 3} {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {τ : Circle × ℂ → Y} (hτ : IsTube τ)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {a : M → Circuit hτ} (ha : IsLocalDiffeomorph I (𝓡 4) ∞ a) (ha' : Function.Injective a)
  (hal : range a = height hτ ⁻¹' around l) {e : T.End (𝓡 3)}
  {ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y e.Slice ∞} {τ' : Circle × ℂ → e.Slice}
  (h : IsFilling i τ ψ τ') (hi : i ≠ l) {t : ℝ} (ht : 0 < e.sign * t) {z : Circle} (hz : z ∈ arc i)
  (he : ∀ y, levelMap hτ ψ τ' i (a (e.map (t, y))) = (z, y))
include ha ha' hal h ht hz he

/-- A slice of an end is a level. -/
private theorem detectsForms_slice {q : ℕ} (hq : z ∈ around l → ∀ {s : e.Slice → bridge hτ l},
    (∀ y, levelMap hτ ψ τ' i (s y) = (z, y)) → DetectsForms (𝓡 3) (𝓡 4) s q) :
    DetectsForms (𝓡 3) I (fun y => e.map (t, y)) q := by
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_injective ha ha' (W := bridge hτ l) hal.symm
  have h1 : z ∈ around l := by
    have h2 := levelMap_fst hτ h (a (e.map (t, τ' (1, 0))))
    rw [he] at h2
    rw [show z = height hτ _ from h2]
    exact hal.le (mem_range_self _)
  exact DetectsForms.of_comp Φ.contMDiff Φ.symm.contMDiff Φ.symm_apply_apply (e.contMDiff_slice ht)
    (hq h1 fun y => (congrArg _ (hΦ _)).trans (he y))

variable [SecondCountableTopology Y] [FiniteDimensional ℝ E] [BoundarylessManifold I M]
include hi

/-- **The ends of a cobordism of the triangle detect closed one-forms.** -/
theorem detectsOneForms : e.DetectsOneForms :=
  e.detectsOneForms ht <| detectsForms_slice hτ ha ha' hal h ht hz he
    fun hz' _ hs => detectsForms_one hτ h hi hz hz' hs

/-- **An end of a cobordism of the triangle detects closed two-forms**, if a closed one-form on the
slice is not exact on the core. -/
theorem detectsTwoForms {α : (y : e.Slice) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓡 3) α) (hd : Manifold.extDeriv (𝓡 3) α = 0)
    (hα' : pullback (𝓡 1) (𝓡 3) (fun a => τ' (a, 0)) α ∉ exactForms (𝓡 1) Circle 1) :
    e.DetectsTwoForms :=
  e.detectsTwoForms ht <| detectsForms_slice hτ ha ha' hal h ht hz he
    fun hz' _ hs => detectsForms_two hτ h hi hz hz' hs hα hd hα'

end End

end FurtherProofs.InstantonKnot.Circuit
