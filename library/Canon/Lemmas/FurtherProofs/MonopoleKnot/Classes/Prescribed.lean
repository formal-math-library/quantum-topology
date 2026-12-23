/-
Spin-c structures which are prescribed along a piece.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Forms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Rephase
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Spin-c structures which are prescribed along a piece

Let a spin-c structure over a manifold be isomorphic over an open piece to another one.  Then there
is an isomorphic structure which is the other one near a given closed part of the piece, and the
first one off the piece, both with their connections.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.IsIso.exists_isIdentification`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {T' : MetricFrame I' N 4}
  {j : OpenPartialHomeomorph N M} {g : N → ℂ} {S' : SpincBundle T'} {S : SpincBundle T}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- If the identifications of the fibres are turned by an isomorphism and the form of the difference
of the connections is added, then the isomorphism becomes an identification. -/
private theorem isIdentification_aux {F' : MetricBundle T' ℍ[ℝ]} {F F₁ : MetricBundle T ℍ[ℝ]}
    {f : M → ℂ} {θ : N → PiLp 2 fun _ : Fin 4 => ℝ} {a : M → PiLp 2 fun _ : Fin 4 => ℝ}
    (hj : T'.IsIdentification T j) (hF : ∀ φ : M → ℍ[ℝ], ∀ x ∈ j.source, F.IsSmoothAt φ (j x) →
      F'.IsSmoothAt (fun y => phase (g y) (φ (j y))) x ∧ ∀ i,
        F'.deriv i (fun y => phase (g y) (φ (j y))) x =
          phase (g x) (F.deriv i φ (j x) + θ x i • phase Complex.I (φ (j x))))
    (hF₁ : ∀ (u : M → ℍ[ℝ]) y, F₁.IsSmoothAt u y → F.IsSmoothAt (fun z => phase (f z)⁻¹ (u z)) y ∧
      ∀ i, F₁.deriv i u y = phase (f y) (F.deriv i (fun z => phase (f z)⁻¹ (u z)) y) +
        a y i • phase Complex.I (u y))
    (hf1 : ∀ y, ‖f y‖ = 1) (hf : ∀ x ∈ j.source, f (j x) = g x)
    (ha : ∀ x ∈ j.source, a (j x) = θ x) : F'.IsIdentification F₁ j := by
  have h0 (z : M) (p : ℍ[ℝ]) : phase (f z) (phase (f z)⁻¹ p) = p := by
    rw [← phase_mul, mul_inv_cancel₀ (norm_ne_zero_iff.1 (hf1 z ▸ one_ne_zero)), phase_one]
  refine MetricBundle.isIdentification_of_forall hj fun u x hx hu => ?_
  obtain ⟨h1, h2⟩ := hF₁ u _ hu
  obtain ⟨h3, h4⟩ := hF _ x hx h1
  have h5 : u ∘ j =ᶠ[𝓝 x] fun y => phase (g y) (phase (f (j y))⁻¹ (u (j y))) := by
    filter_upwards [j.open_source.mem_nhds hx] with y hy
    rw [← hf y hy, h0]
    rfl
  refine ⟨h3.congr_of_eventuallyEq h5, fun i => ?_⟩
  rw [MetricBundle.deriv_congr_of_eventuallyEq h5, h4, h2, ← hf x hx, map_add, map_smul, phase_comm,
    h0, ha x hx]

namespace SpincBundle.IsIso

/-- Part of an isomorphism is one. -/
theorem restrOpen (h : S'.IsIso S j g) {s : Set N} (hs : IsOpen s) :
    S'.IsIso S (j.restrOpen s hs) g where
  toIsIdentification := ((h.toIsIdentification.trivial (V := ℝ)).restrOpen hs).toIsIdentification
  norm_eq_one x hx := h.norm_eq_one x hx.1
  isSmoothAt_iff φ x hx := h.isSmoothAt_iff φ x hx.1

/-- **An isomorphism becomes an identification** if the identifications of the fibres are turned by
it and the form of the difference of the connections is added. -/
theorem isIdentification_twist (h : S'.IsIso S j g) {θ : N → PiLp 2 fun _ : Fin 4 => ℝ}
    (hp : ∀ φ, ∀ x ∈ j.source, S.plus.IsDiffAt φ (j x) → ∀ i,
      S'.plus.deriv i (fun y => phase (g y) (φ (j y))) x =
        phase (g x) (S.plus.deriv i φ (j x) + θ x i • phase Complex.I (φ (j x))))
    (hm : ∀ φ, ∀ x ∈ j.source, S.minus.IsDiffAt φ (j x) → ∀ i,
      S'.minus.deriv i (fun y => phase (g y) (φ (j y))) x =
        phase (g x) (S.minus.deriv i φ (j x) + θ x i • phase Complex.I (φ (j x))))
    {f : M → ℂ} (h1 : ∀ y, ‖f y‖ = 1) (hf : @Measurable M ℂ (borel M) (borel ℂ) f)
    {a : M → PiLp 2 fun _ : Fin 4 => ℝ} (ha : (MetricBundle.trivial T ℝ).forms.IsSmooth a)
    (hfg : ∀ x ∈ j.source, f (j x) = g x) (hθ : ∀ x ∈ j.source, a (j x) = θ x) :
    S'.plus.IsIdentification ((S.rephase h1 hf).twist ha).plus j ∧
      S'.minus.IsIdentification ((S.rephase h1 hf).twist ha).minus j :=
  ⟨isIdentification_aux h.toIsIdentification
    (fun φ x hx hφ => ⟨(h.isSmoothAt_iff φ x hx).2 hφ, hp φ x hx hφ.isDiffAt⟩)
    (fun _ _ hu => ⟨hu, fun i => plus_deriv_twist _ ha i⟩) h1 hfg hθ,
  isIdentification_aux h.toIsIdentification
    (fun φ x hx hφ => ⟨(h.isSmoothAt_minus_iff φ hx).2 hφ, hm φ x hx hφ.isDiffAt⟩)
    (fun u y hu => ⟨hu, fun i => MetricBundle.deriv_twist (MetricBundle.isSkewForm_smul
      (S.rephase h1 hf).isParallel_minus inner_phase_I ha) i u y⟩) h1 hfg hθ⟩

/-- **Structures which are prescribed along a piece.** -/
theorem exists_isIdentification [T2Space M] [SigmaCompactSpace M]
    (h : S'.IsIso S j g) {C : Set M} (hC : IsClosed C) (hCj : C ⊆ j.target) :
    ∃ (S₁ : SpincBundle T) (f : M → ℂ) (s : Set N) (hs : IsOpen s) (D : Set M) (hD : IsOpen D),
      C ⊆ (j.restrOpen s hs).target ∧ j.targetᶜ ⊆ D ∧ S₁.IsIso S (.refl M) f ∧
      (∀ x ∈ (j.restrOpen s hs).source, f (j x) = g x) ∧ (∀ y ∈ D, f y = 1) ∧
      S'.plus.IsIdentification S₁.plus (j.restrOpen s hs) ∧
      S'.minus.IsIdentification S₁.minus (j.restrOpen s hs) ∧
      S.plus.IsIdentification S₁.plus (.ofSet D hD) ∧
      S.minus.IsIdentification S₁.minus (.ofSet D hD) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨O, hO, hCO, hOj⟩ := normal_exists_closure_subset hC j.open_target hCj
  obtain ⟨χ, h1, h2, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤) hC
    (hCO.trans (interior_maximal subset_rfl hO))
  obtain ⟨W, hW, hCW, hW1⟩ := eventually_nhdsSet_iff_exists.1 h1
  have hWO : W ⊆ O := fun y hy => by_contra fun hn => one_ne_zero ((hW1 y hy).symm.trans (h2 y hn))
  obtain ⟨f, hfm, hf1, hfO, hf⟩ := h.exists_measurable hO (subset_closure.trans hOj)
  obtain ⟨θ, hθ, hθp, hθm⟩ := h.exists_isSmoothAt_form
  let a (y : M) : PiLp 2 fun _ : Fin 4 => ℝ := χ y • θ (j.symm y)
  have ha (y : M) : a y = χ y • θ (j.symm y) := rfl
  have has : (MetricBundle.trivial T ℝ).forms.IsSmooth a := by
    refine MetricBundle.isSmooth_iff.2 fun y => ?_
    by_cases hy : y ∈ closure O
    · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y :=
        ⟨j.symm y, j.map_target (hOj hy), j.right_inv (hOj hy)⟩
      refine MetricBundle.IsSmoothAt.smul χ.contMDiff.contMDiffAt
        (((h.toIsIdentification.trivial (V := ℝ)).forms.isSmoothAt_comp_iff hx).1
          ((hθ x hx).congr_of_eventuallyEq ?_))
      filter_upwards [j.open_source.mem_nhds hx] with z hz
      exact congrArg θ (j.left_inv hz)
    · refine (MetricBundle.isSmooth_zero.isSmoothAt y).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy] with z hz
      rw [ha, h2 z fun hzO => hz (subset_closure hzO), zero_smul]
      rfl
  have hs := j.isOpen_inter_preimage hW
  have hj (x : N) (hx : x ∈ (j.restrOpen _ hs).source) : f (j x) = g x := by
    rw [hfO _ (hWO hx.2.2), j.left_inv hx.1]
  have haj (x : N) (hx : x ∈ (j.restrOpen _ hs).source) : a (j x) = θ x := by
    rw [ha, hW1 _ hx.2.2, j.left_inv hx.1, one_smul]
  have hS := S.isIso_rephase hf1 hfm
  have h3 := (h.restrOpen hs).isIdentification_twist (fun φ x hx => hθp φ x hx.1)
    (fun φ x hx => hθm φ x hx.1) hf1 hfm has hj haj
  have h4 := (of_isIdentification (S.plus.isIdentification_ofSet
    (isClosed_closure (s := O)).isOpen_compl)).isIdentification_twist (θ := 0)
      (fun φ x _ _ i => by simp [phase_one]) (fun φ x _ _ i => by simp [phase_one]) hf1 hfm has
        (fun x hx => hf x fun h => hx (subset_closure h)) fun x hx => (ha x).trans (by
          rw [h2 x fun h => hx (subset_closure h), zero_smul]
          rfl)
  refine ⟨(S.rephase hf1 hfm).twist has, f, _, hs, _, _, fun y hy => ⟨hCj hy,
    j.map_target (hCj hy), ?_⟩, compl_subset_compl.2 hOj, ⟨hS.1, hS.2, hS.3⟩, hj,
    fun y hy => hf y fun h => hy (subset_closure h), h3.1, h3.2, h4.1, h4.2⟩
  rw [mem_preimage, j.right_inv (hCj hy)]
  exact hCW hy

end SpincBundle.IsIso

end FurtherProofs.MonopoleKnot
