/-
Marked necks for every complex structure of the torus.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ShortNeck
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.StructureSurface

/-!
# The surfaces of necks

The complex structure of the old piece of a model and any structure of the torus are one structure
of the surface of the model, so they are the complex structure of a marked surface.

## Main results

* `FurtherProofs.FloerNaturality.exists_isNeckMarking`: the marked surface.
-/

open Set Function Metric FloerAnalysis FloerAnalysis.Beltrami FloerAnalysis.Stab HeegaardFloer
open FloerAnalysis.PairBlend FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.FloerNaturality

section Pieces

variable {R S : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [TopologicalSpace S]
  [ChartedSpace ℂ S] {P : EndomorphismField 𝓘(ℝ, ℂ) S} {G : EndomorphismField 𝓘(ℝ, ℂ) R}

/-- The derivative of a holomorphic piece is multiplication by a number. -/
theorem exists_mfderiv_piece {f : OpenPartialHomeomorph R S}
    (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source) (hf' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target)
    {x : R} (hx : x ∈ f.source) : ∃ n : ℂ, n ≠ 0 ∧
      ∀ v : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = n * v := by
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x
  have hI : L Complex.I = Complex.I * L 1 := by
    have h := mfderiv_mul_I f hf hx 1
    rw [mul_one] at h
    exact h
  refine ⟨L 1, fun h => one_ne_zero (α := ℂ) ((bijective_mfderiv f hf hf' hx).1
    (show L 1 = L 0 from h.trans (map_zero L).symm)), fun v => ?_⟩
  show L v = _
  rw [map_eq_dz_add_dbar L v, dzMap, dbarMap, hI]
  linear_combination (L 1 * (conj v - v) / 2) * Complex.I_mul_I

/-- Coordinates for a structure, read through a holomorphic piece. -/
theorem IsStructureChart.comp {e : OpenPartialHomeomorph S ℂ} (he : IsStructureChart P e)
    {f : OpenPartialHomeomorph R S} (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source)
    (hf' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target)
    (h : ∀ x ∈ f.source, ∀ u : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x (G x u) =
      P (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x u)) : IsStructureChart G (f ≫ₕ e) := by
  have hd : ∀ x ∈ (f ≫ₕ e).source, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ≫ₕ e) x : ℂ →L[ℝ] ℂ) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (f x) : ℂ →L[ℝ] ℂ).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ) := fun x hx =>
    mfderiv_comp x
      ((he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hx.2)).mdifferentiableAt (by simp))
      (((contMDiffOn_real hf).contMDiffAt
        (f.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp))
  refine ⟨he.contMDiffOn.comp ((contMDiffOn_real hf).mono fun x hx => hx.1) fun x hx => hx.2,
    (contMDiffOn_real hf').comp (he.contMDiffOn_symm.mono fun z hz => hz.1) fun z hz => hz.2,
    fun x hx => ?_, fun x hx u => ?_⟩
  · obtain ⟨n, hn, hn'⟩ := exists_mfderiv_piece hf hf' hx.1
    set A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (f x)
    have hA : 0 < A.det := he.det_pos _ hx.2
    obtain ⟨h1, h2⟩ := dz_dbar_of_comp_right (M := A) (c := n) fun ζ =>
      (DFunLike.congr_fun (hd x hx) ζ).trans (congrArg A (hn' ζ))
    refine lt_of_lt_of_eq ?_ (det_eq _).symm
    rw [h1, h2, norm_mul, norm_mul, Complex.norm_conj, mul_pow, mul_pow, ← sub_mul, ← det_eq]
    exact mul_pos hA (pow_pos (norm_pos_iff.2 hn) 2)
  · refine (DFunLike.congr_fun (hd x hx) _).trans (Eq.trans ?_
      (congrArg (Complex.I * ·) (DFunLike.congr_fun (hd x hx) u).symm))
    exact (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (f x)) (h x hx.1 u)).trans (he.map_eq _ hx.2 _)

end Pieces

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus}

/-- The structure of the torus and the complex structure of the old piece are one structure of the
surface of the model. -/
theorem exists_gluedStructure (hP : IsTorusStructure P) :
    ∃ G : EndomorphismField 𝓘(ℝ, ℂ) (ModelSurface c),
      (∀ q ∈ (oldMap c).target, ∀ u : ℂ, G q u = (Complex.I * u : ℂ)) ∧
      ∀ y ∈ (newMap c).source, ∀ u : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (newMap c) y (P y u) =
        G (newMap c y) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (newMap c) y u) := by
  classical
  have hmd : (newMap c).MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) :=
    ⟨(contMDiffOn_real (contMDiffOn_newMap c).1).mdifferentiableOn (by simp),
      (contMDiffOn_real (contMDiffOn_newMap c).2).mdifferentiableOn (by simp)⟩
  let G : EndomorphismField 𝓘(ℝ, ℂ) (ModelSurface c) := fun q =>
    if q ∈ (newMap c).target then
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (newMap c) ((newMap c).symm q) : ℂ →L[ℝ] ℂ).comp
        ((P ((newMap c).symm q) : ℂ →L[ℝ] ℂ).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (newMap c).symm q : ℂ →L[ℝ] ℂ))
    else (Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  have hG : ∀ y ∈ (newMap c).source, ∀ u : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (newMap c) y (P y u) =
      G (newMap c y) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (newMap c) y u) := fun y hy u => by
    have h1 : G (newMap c y) = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (newMap c) y : ℂ →L[ℝ] ℂ).comp
        ((P y : ℂ →L[ℝ] ℂ).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (newMap c).symm (newMap c y) : ℂ →L[ℝ] ℂ)) := by
      refine (if_pos ((newMap c).map_source hy)).trans ?_
      rw [(newMap c).left_inv hy]
    rw [h1]
    exact congrArg (fun w : ℂ => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (newMap c) y (P y w)))
      (DFunLike.congr_fun (hmd.symm_comp_deriv hy) u).symm
  refine ⟨G, fun q hq u => ?_, hG⟩
  by_cases hn : q ∈ (newMap c).target
  · obtain ⟨y, hy, rfl⟩ : ∃ y ∈ (newMap c).source, newMap c y = q :=
      ⟨_, (newMap c).map_target hn, (newMap c).right_inv hn⟩
    obtain ⟨-, -, hyT, -⟩ := coord_of_oldMap_eq_newMap c ((oldMap c).map_target hq) hy
      ((oldMap c).right_inv hq)
    obtain ⟨n, hn0, hn'⟩ :=
      exists_mfderiv_piece (contMDiffOn_newMap c).1 (contMDiffOn_newMap c).2 hy
    have h1 := hG y hy (n⁻¹ * u : ℂ)
    rw [hP.eq_I y ((mem_torusCoordinates_source y).1 hyT)] at h1
    have h2 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (newMap c) y (n⁻¹ * u : ℂ) : ℂ) = u :=
      (hn' _).trans (mul_inv_cancel_left₀ hn0 u)
    refine (congrArg (G (newMap c y)) h2).symm.trans (h1.symm.trans ((hn' _).trans ?_))
    field_simp
  · exact DFunLike.congr_fun (if_neg hn : G q = _) u

/-- **Marked necks exist** for every structure of the torus. -/
theorem exists_isNeckMarking (c : BoundaryCoordinates D.Surface 1) (hP : IsTorusStructure P) :
    ∃ X, IsNeckMarking c P X := by
  obtain ⟨G, hGo, hGn⟩ := exists_gluedStructure (c := c) hP
  obtain ⟨X, hX⟩ := exists_markedSurface_of_structure (P := G) fun q => by
    rcases mem_oldMap_target_or c q with hq | hq
    · obtain ⟨e, hqe, he⟩ := exists_isStructureChart (S := D.Surface)
        (P := fun _ => (Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
        ComplexStructurePath.isAlmostComplexPath_smul_I (fun x u hu => by
          show 0 < (conj u * (Complex.I * u)).im
          rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.im_mul_ofReal, Complex.I_im,
            one_mul]
          exact Complex.normSq_pos.2 hu) ((oldMap c).symm q)
      refine ⟨(oldMap c).symm ≫ₕ e, ⟨hq, hqe⟩, he.comp (contMDiffOn_oldMap c).2
        (contMDiffOn_oldMap c).1 fun q' hq' u => ?_⟩
      rw [hGo q' hq']
      exact mfderiv_mul_I (oldMap c).symm (contMDiffOn_oldMap c).2 hq' u
    · obtain ⟨e, hqe, he⟩ := exists_isStructureChart hP.isAlmostComplexPath hP.pos
        ((newMap c).symm q)
      refine ⟨(newMap c).symm ≫ₕ e, ⟨hq, hqe⟩, he.comp (contMDiffOn_newMap c).2
        (contMDiffOn_newMap c).1 fun q' hq' u => ?_⟩
      obtain ⟨y, hy, rfl⟩ : ∃ y ∈ (newMap c).source, newMap c y = q' :=
        ⟨_, (newMap c).map_target hq', (newMap c).right_inv hq'⟩
      have hmd : (newMap c).MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) :=
        ⟨(contMDiffOn_real (contMDiffOn_newMap c).1).mdifferentiableOn (by simp),
          (contMDiffOn_real (contMDiffOn_newMap c).2).mdifferentiableOn (by simp)⟩
      obtain ⟨w, rfl⟩ := (hmd.mfderiv_bijective hy).2 u
      have h1 := fun v : ℂ => DFunLike.congr_fun (hmd.symm_comp_deriv hy) v
      rw [(newMap c).left_inv hy]
      exact ((congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (newMap c).symm (newMap c y))
        (hGn y hy w)).symm.trans (h1 _)).trans (congrArg (P y) (h1 w).symm)
  have hcomp : ∀ {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] {f : R → ModelSurface c}
      {x : R}, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x → ∀ u : ℂ,
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (X.map ∘ f) x u) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x u) := fun hf u =>
    DFunLike.congr_fun (mfderiv_comp _ (X.map.mdifferentiable (by simp) _) hf) u
  refine ⟨X, fun x hx u => ?_, fun y hy u => ?_⟩
  · have hd := ((contMDiffOn_real (contMDiffOn_oldMap c).1).contMDiffAt
      ((oldMap c).open_source.mem_nhds hx)).mdifferentiableAt (by simp)
    refine (hcomp hd _).trans (Eq.trans ?_ (congrArg (Complex.I * ·) (hcomp hd u)).symm)
    exact (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map (oldMap c x))
      ((mfderiv_mul_I (oldMap c) (contMDiffOn_oldMap c).1 hx u).trans
        (hGo _ ((oldMap c).map_source hx) _).symm)).trans (hX _ _)
  · have hd := ((contMDiffOn_real (contMDiffOn_newMap c).1).contMDiffAt
      ((newMap c).open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    refine (hcomp hd _).trans (Eq.trans ?_ (congrArg (Complex.I * ·) (hcomp hd u)).symm)
    exact (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map (newMap c y)) (hGn y hy u)).trans (hX _ _)

end FurtherProofs.FloerNaturality

end
