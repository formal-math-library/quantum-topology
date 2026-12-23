/-
The area form of an odd torus and the one-form of its product with the circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Agree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Join.AreaForm
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.PartForms
import Canon.Lemmas.FurtherProofs.Orbifold.TorusRing.Floer
import Canon.Lemmas.FurtherProofs.Orbifold.TorusRing.Ring

/-!
# The one-form of the three-torus

The first direction of the three-torus belongs to the area form of the torus which the other two
directions span.

## Main result

* `FurtherProofs.Orbifold.TorusRing.IsOddFrame.isFormNear`
-/

open scoped Manifold ContDiff Matrix Quaternion Topology
open Set Filter
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj)

noncomputable section

namespace FurtherProofs.Orbifold.TorusRing

open InstantonKnot (cylinderTurn)
open Join (areaForm ring)

/-- The area form in other coordinates of the torus. -/
private theorem cylinderTurn_mul_areaForm (B : Matrix (Fin 2) (Fin 2) ℝ) :
    cylinderTurn (cylinderTurn B) * areaForm * (cylinderTurn (cylinderTurn B))ᵀ =
      B.det • areaForm := by
  have h1 : cylinderTurn (cylinderTurn B) =
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, B 0 0, B 0 1; 0, 0, B 1 0, B 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [h1, Matrix.det_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [areaForm, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

attribute [local instance] plainSpace

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} {N : Type*} [TopologicalSpace N] [ChartedSpace H₀ N]
  [IsManifold I₀ ∞ N] {T₀ : InstantonKnot.MetricFrame I₀ N 2} {φ : ℝ × ℝ → N}
  {G₀ : InstantonKnot.QuaternionBundle T₀} {V : ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [OrbifoldSpace J S]
  {T : MetricFrame J S 2} {G : QuaternionBundle T} {e : N → S}

/-- **The pull-back of the area form** to the cylinder over the three-torus. -/
theorem IsOddFrame.isPulledBackAt (h : IsOddFrame G₀ φ V)
    (hW : G.toMetricBundle.IsWindow G₀.toMetricBundle e)
    (hS : (OrbifoldSpace.regular : Set (OrbifoldSpace.Cover J S)) = univ) {p : ℝ × slice.Slice}
    {j : OpenPartialHomeomorph (ℝ × slice.Slice) (ℝ × ℝ × S)} (hp : p ∈ j.source)
    (hj : j =ᶠ[𝓝 p] ring (ringMap (e ∘ φ)))
    (hjp : slice.frame.cylinder.IsPositive T.cylinder.cylinder j) :
    IsPulledBackAt slice.frame.cylinder T.cylinder.cylinder j (fun _ => areaForm) p areaForm := by
  have hr (x : OrbifoldSpace.Cover J S) : x ∈ OrbifoldSpace.regular := hS ▸ mem_univ x
  obtain ⟨y, hy⟩ := FlatTorus.proj_surjective p.2
  obtain ⟨i, hyi, hi, hip, B, hB, hB'⟩ := h.keepsOrientation.exists_isPositive y
  rw [hy] at hyi hB'
  have hs : ∀ x ∈ i.source, (ringMap (e ∘ φ) x).1 = e (i x).2 := by
    intro x hx
    obtain ⟨z, rfl, h1⟩ := hi x hx
    exact (congrArg Prod.fst (ringMap_proj (h.comp_eq_iff hW) z)).trans
      (congrArg (fun p : ℝ × N => e p.2) h1.self_of_nhds).symm
  have h1 := hip.prod (φ := .refl ℝ) contDiffOn_id contDiffOn_id fun t _ => by
    show 0 < deriv id t
    simp
  have h2 := hW.cylinder.cylinder
  have h3 (x : OrbifoldSpace.Cover (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) (ℝ × ℝ × S))
      (_ : OrbifoldSpace.proj x ∈ range (Prod.map id (Prod.map id e))) :
      x ∈ OrbifoldSpace.regular := ⟨mem_univ _, mem_univ _, hr x.2.2⟩
  have h4 := (h.isCovered_fibreMap hi).prod (.refl ℝ)
  obtain ⟨C, hC, hCe, hCp, -⟩ := h2.isCoveredAt h3 isPlain_plainSlice.cylinder h1 h4 (x := p)
    ⟨mem_univ _, hyi⟩
  have h5 := h2.isPulledBackAt h3 isPlain_plainSlice.cylinder h1 h4 (x := p) ⟨mem_univ _, hyi⟩
    hC hCe fun _ => areaForm
  have h6 := Join.isPulledBackAt_areaForm (TS := T) (fun x => hr _) (hCp.symm.trans hjp)
    (p := C p) ⟨C.map_source hC, (congrArg (· ∈ j.source) (C.left_inv hC)).mpr hp⟩ (by
      have h6 := (C.continuousAt_symm (C.map_source hC)).tendsto
      rw [C.left_inv hC] at h6
      filter_upwards [C.open_target.mem_nhds (C.map_source hC), h6.eventually hj,
        h6.eventually hCe, h6.eventually (continuous_snd.continuousAt.eventually_mem
          (i.open_source.mem_nhds hyi))] with q hq hq1 hq2 hq3
      refine (congrArg (fun z : ℝ × ℝ × S => z.2.2) hq1).trans ((hs _ hq3).trans ?_)
      exact (congrArg (fun z : ℝ × ℝ × S => z.2.2) hq2).symm.trans
        (congrArg (fun z : ℝ × ℝ × S => z.2.2) (C.right_inv hq)))
  have h7 := (h5.trans h6).congr hp (by
    filter_upwards [C.open_source.mem_nhds hC] with q hq
    exact congrArg j (C.left_inv hq).symm)
  have h8 : (InstantonKnot.cubeTorus 3).cylinder.derivMatrix T₀.cylinder.cylinder
      ((OpenPartialHomeomorph.refl ℝ).prod i) p = cylinderTurn (cylinderTurn B) :=
    (InstantonKnot.MetricFrame.derivMatrix_prodMap (r := i) _ _
      ((hip.contMDiffOn.contMDiffAt (i.open_source.mem_nhds hyi)).mdifferentiableAt
        (by simp))).trans (congrArg cylinderTurn hB')
  obtain ⟨l, hl, c, hc, h9⟩ := h7
  refine ⟨l, hl, c * B.det, mul_pos hc hB, Eq.trans ?_ h9⟩
  rw [mul_smul, ← cylinderTurn_mul_areaForm]
  exact congrArg (fun D : Matrix (Fin 4) (Fin 4) ℝ => c • (D * areaForm * Dᵀ)) h8.symm

/-- **The area form** of the torus belongs to the one-form on the three-torus. -/
theorem IsOddFrame.isFormNear (h : IsOddFrame G₀ φ V)
    (hW : G.toMetricBundle.IsWindow G₀.toMetricBundle e)
    (hS : (OrbifoldSpace.regular : Set (OrbifoldSpace.Cover J S)) = univ) (p : ℝ × floer.Space) :
    symmetry.IsFormNear T.cylinder.cylinder (ring (ringMap (e ∘ φ))) (fun _ => areaForm) p :=
  fun j hp hj hjp => by
    refine ⟨areaForm, h.isPulledBackAt hW hS hp hj hjp, fun i => ?_, fun i => ?_⟩
    · fin_cases i <;> rfl
    · rw [unitForm_symmetry]
      fin_cases i <;> simp [areaForm, PropertyP.selfDual]

end FurtherProofs.Orbifold.TorusRing
