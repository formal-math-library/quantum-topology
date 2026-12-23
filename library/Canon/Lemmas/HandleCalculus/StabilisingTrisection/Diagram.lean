/-
The diagram of a trisection of genus one of the 4-sphere.
-/
import Canon.Lemmas.HandleCalculus.OneHandlebody.Homotopy
import Canon.Lemmas.Manifold3.HeegaardSphereCircle
import Canon.Lemmas.Trisection.TorusDiagram

/-!
# The diagram of the genus-one trisection `(1; 0, 1, 0)`

On the torus with the angles `(α, γ)` the curve of the colour `0` runs along `α` and the two
curves of the colours `1`, `2` run along `γ`, over `α = 0` and `α = π`.  The pair of the parallel
curves is the Heegaard diagram of genus one of `S¹ × S²`, the two others are diagrams of `S³`.

* `HandleCalculus.Stabilising.diagram`: the diagram.
-/

open Set Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.Stabilising

open Trisection TorusCurves
open Manifold (FlatTorus)

/-- The shift of the first angle by `a`. -/
def shiftShear (a : ℝ) : Shear where
  f _ := a
  g t := t
  contDiff_f := contDiff_const
  contDiff_g := contDiff_id
  periodic_f _ := rfl
  g_add _ := rfl
  strictMono_g _ _ h := h

/-- The three curves. -/
def diagramCurve (c : Fin 3) : Fin 1 → Circle → FlatTorus 2 :=
  ![TorusCurves.curves Shear.id π 0, TorusCurves.curves Shear.id π 1,
    TorusCurves.curves (shiftShear π) π 1] c

/-- The first angle of the curve of colour `c` at the angle `t`, and the second. -/
def diagramAngles (c : Fin 3) (t : ℝ) : ℝ × ℝ :=
  ![(t, 0), (0, t), (π, t)] c

theorem diagramCurve_exp (c : Fin 3) (i : Fin 1) (t : ℝ) :
    diagramCurve c i (Circle.exp t) =
      FlatTorus.proj ((2 * π)⁻¹ • !₂[(diagramAngles c t).1, (diagramAngles c t).2]) := by
  fin_cases c <;>
    simp [diagramCurve, diagramAngles, curves_exp, path, angles, Shear.id, shiftShear]

theorem coord_diagramCurve (c : Fin 3) (i : Fin 1) (t : ℝ) :
    coord (diagramCurve c i (Circle.exp t)) =
      (Circle.exp (diagramAngles c t).1, Circle.exp (diagramAngles c t).2) := by
  have hpi := Real.pi_ne_zero
  have e : ∀ x : ℝ, 2 * π * ((2 * π)⁻¹ * x) = x := fun x => by field_simp
  rw [diagramCurve_exp, coord_proj]
  simp only [PiLp.smul_apply, smul_eq_mul, e]
  simp

theorem velocity_diagramCurve (c : Fin 3) (i : Fin 1) (t : ℝ) :
    velocity (diagramCurve c i) t =
      (2 * π)⁻¹ • !₂[(![(1, 0), (0, 1), (0, 1)] c : ℝ × ℝ).1,
        (![(1, 0), (0, 1), (0, 1)] c : ℝ × ℝ).2] := by
  fin_cases c
  · exact (TorusCurves.mfderiv_curves _ _ 0 i t).trans (by simp [vel, dir, Shear.id]; rfl)
  · exact (TorusCurves.mfderiv_curves _ _ 1 i t).trans (by simp [vel, dir, Shear.id]; rfl)
  · exact (TorusCurves.mfderiv_curves _ _ 1 i t).trans (by simp [vel, dir, shiftShear]; rfl)

theorem disjoint_parallel (i j : Fin 1) :
    Disjoint (range (diagramCurve 1 i)) (range (diagramCurve 2 j)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  obtain ⟨t, rfl⟩ := Circle.exp_surjective v
  have h := congrArg (fun q => (((coord q).1 : Circle) : ℂ).re) hv
  simp only [coord_diagramCurve] at h
  simp [diagramAngles] at h
  norm_num at h

/-- Two curves that are a first and a second coordinate circle in some coordinates of the torus
form a Heegaard diagram of the boundary of the model without handles. -/
theorem exists_heegaard_crossing {f : FlatTorus 2 → Circle × Circle} (hf : Continuous f)
    (hb : Function.Bijective f) {α β : Fin 1 → Circle → FlatTorus 2} (a b : Circle)
    (ha : ∀ i u, f (α i u) = (u, a)) (hb' : ∀ i u, f (β i u) = (b, u)) :
    ∃ (j : FlatTorus 2 → frontier (model 0)) (H₁ H₂ : Set (frontier (model 0))),
      Topology.IsEmbedding j ∧ range j = H₁ ∩ H₂ ∧
        Manifold3.IsHeegaardDiagram 1 H₁ H₂ (fun i => j ∘ α i) fun i => j ∘ β i := by
  rw [TorusDiagram.frontier_model_zero]
  exact ⟨clifford ∘ f, _, _, isEmbedding_clifford hf hb.1, range_clifford hb.2,
    Manifold3.isHeegaardDiagram_clifford_sphere a b (fun i u => by simp [coe_clifford, ha])
      fun i u => by simp [coe_clifford, hb']⟩

/-- The point of the equator of the 2-sphere in the direction `u`. -/
def equatorPoint (u : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[(u : ℂ).re, (u : ℂ).im, 0], by
    have h : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
      have := Circle.normSq_coe u
      rw [Complex.normSq_apply] at this
      linear_combination this
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simpa using h⟩

/-- Two curves that are second coordinate circles in some coordinates of the torus form a
Heegaard diagram of the boundary of the model with one handle. -/
theorem exists_heegaard_parallel {f : FlatTorus 2 → Circle × Circle} (hf : Continuous f)
    (hb : Function.Bijective f) {α β : Fin 1 → Circle → FlatTorus 2} (a b : Circle)
    (ha : ∀ i u, f (α i u) = (a, u)) (hb' : ∀ i u, f (β i u) = (b, u)) :
    ∃ (j : FlatTorus 2 → frontier (model 1)) (H₁ H₂ : Set (frontier (model 1))),
      Topology.IsEmbedding j ∧ range j = H₁ ∩ H₂ ∧
        Manifold3.IsHeegaardDiagram 1 H₁ H₂ (fun i => j ∘ α i) fun i => j ∘ β i := by
  obtain ⟨e⟩ := OneHandlebody.nonempty_homeomorph_frontier_model_one
  let h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle ≃ₜ frontier (model 1) :=
    (Homeomorph.prodComm _ _).trans e
  let j : FlatTorus 2 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
    fun q => (equatorPoint (f q).2, (f q).1)
  have hd := Manifold3.isHeegaardDiagram_sphereCircle a b
    (α := fun i => j ∘ α i) (β := fun i => j ∘ β i)
    (fun i u => by simp [j, ha, equatorPoint]) (fun i u => by simp [j, ha])
    (fun i u => by simp [j, hb', equatorPoint]) fun i u => by simp [j, hb']
  have hcont : Continuous j := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) hf.fst
    have hc : Continuous fun q => ((f q).2 : ℂ) := continuous_subtype_val.comp hf.snd
    fun_prop
  have hinj : Function.Injective j := fun q q' he => by
    refine hb.1 (Prod.ext (congrArg Prod.snd he) (Circle.ext ?_))
    have h0 := congrArg (fun p => (p.1 : EuclideanSpace ℝ (Fin 3)) 0) he
    have h1 := congrArg (fun p => (p.1 : EuclideanSpace ℝ (Fin 3)) 1) he
    simp [j, equatorPoint] at h0 h1
    exact Complex.ext h0 h1
  refine ⟨h ∘ j, _, _, h.isEmbedding.comp (hcont.isClosedEmbedding hinj).isEmbedding, ?_,
    hd.image h⟩
  rw [range_comp, ← image_inter h.injective]
  congr 1
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    simp [j, equatorPoint]
  · rintro ⟨h1, h2⟩
    have h0 : (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 := le_antisymm h1 h2
    have hn := p.1.2
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
    simp [h0] at hn
    let u : Circle := ⟨⟨(p.1 : EuclideanSpace ℝ (Fin 3)) 0, (p.1 : EuclideanSpace ℝ (Fin 3)) 1⟩,
      mem_sphere_zero_iff_norm.2 (by
        rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
        linear_combination hn)⟩
    obtain ⟨q, hq⟩ := hb.2 (p.2, u)
    refine ⟨q, ?_⟩
    simp only [j, hq]
    refine Prod.ext (Subtype.ext (PiLp.ext fun i => ?_)) rfl
    fin_cases i <;> simp [equatorPoint, u, h0]

/-- The curves form a trisection diagram of genus one with parameters `(0, 1, 0)`. -/
theorem areDiagramCurves_diagramCurve : AreDiagramCurves 1 (Pi.single 1 1) diagramCurve where
  isSmoothEmbedding c i := by
    fin_cases c <;> refine TorusCurves.isSmoothEmbedding_curves _ _ _ i fun t h => ?_ <;>
    · have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h
      simp [vel, dir, Shear.id, shiftShear, Real.pi_ne_zero] at h0 h1
  transverse c c' hc i j s t he := by
    have hne : ∀ a b : Fin 1, diagramCurve 1 a (Circle.exp s) ≠ diagramCurve 2 b (Circle.exp t) ∧
        diagramCurve 2 a (Circle.exp s) ≠ diagramCurve 1 b (Circle.exp t) := fun a b =>
      ⟨fun h => disjoint_left.1 (disjoint_parallel a b) (mem_range_self _) ⟨_, h.symm⟩,
        fun h => disjoint_left.1 (disjoint_parallel b a) ⟨_, h.symm⟩ (mem_range_self _)⟩
    rw [velocity_diagramCurve, velocity_diagramCurve]
    fin_cases c <;> fin_cases c' <;>
      first
      | exact absurd rfl hc
      | exact absurd he (hne i j).1
      | exact absurd he (hne i j).2
      | exact TorusCurves.linearIndependent_pair (by simp [Real.pi_ne_zero])
  noTriple i j l := (disjoint_parallel j l).mono_left inter_subset_right
  heegaard c := by
    fin_cases c
    · refine exists_heegaard_crossing continuous_coord coord_bijective 1 1 (fun i u => ?_)
        fun i u => ?_ <;>
        (obtain ⟨t, rfl⟩ := Circle.exp_surjective u; simp [coord_diagramCurve, diagramAngles])
    · refine exists_heegaard_parallel continuous_coord coord_bijective 1 (Circle.exp π)
        (fun i u => ?_) fun i u => ?_ <;>
        (obtain ⟨t, rfl⟩ := Circle.exp_surjective u; simp [coord_diagramCurve, diagramAngles])
    · refine exists_heegaard_crossing (f := Prod.swap ∘ coord)
        (continuous_swap.comp continuous_coord) (Prod.swap_bijective.comp coord_bijective)
        (Circle.exp π) 1 (fun i u => ?_) fun i u => ?_ <;>
        (obtain ⟨t, rfl⟩ := Circle.exp_surjective u; simp [coord_diagramCurve, diagramAngles])

/-- The diagram of the trisection of genus one of the 4-sphere with parameters `(0, 1, 0)`. -/
def diagram : Diagram :=
  .ofCurves { carrier := FlatTorus 2, orientation := Manifold.FlatTorus.orientation 2 }
    areDiagramCurves_diagramCurve

end HandleCalculus.Stabilising

end
