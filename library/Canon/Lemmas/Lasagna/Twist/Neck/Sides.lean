/-
The modules of the link of a neck.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Neck.CapBall
import Canon.Lemmas.Lasagna.TwoHandle.Neck.ModelDiagrams
import Canon.Lemmas.Lasagna.UnlinkValues

/-!
# The link of a neck

The link of a side of a neck is a round unknot, and the split diagram spans the modules of the link
of the neck.  If the algebra has the values of `gl₂` homology on unlinks, each of them is therefore
spanned by two classes.

## Main results

* `Lasagna.AxisCircles.isMappedTo_of_apply`: links of circles matched by an isometry.
* `Lasagna.TubeNeck.exists_span_pair_neckLink`: two classes span each module of the neck's link.
-/

open scoped Manifold ContDiff DirectSum
open Set Metric Module

noncomputable section

namespace Lasagna

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- Circles whose sweeps an isometry matches have matched links. -/
theorem AxisCircles.isMappedTo_of_apply {n : ℕ} (C C' : AxisCircles n)
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (h : ∀ i t, A (C.point i t) = C'.point i t)
    (h₃ : A (EuclideanSpace.single 3 1) = EuclideanSpace.single 3 1)
    (hc : ∀ i, C.field i = C'.field i) :
    C.link.IsMappedTo (Manifold.sphereEquiv A) C'.link := by
  have hA : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) (Manifold.sphereEquiv A) x := fun x =>
    ((Manifold.contMDiff_sphereEquiv (n := 3) A) x).mdifferentiableAt (by simp)
  have hsweep : ∀ i, Manifold.sphereEquiv A ∘ C.sweep i = C'.sweep i := fun i =>
    funext fun q => Subtype.ext (by
      show A (C.sweepFun i q) = C'.sweepFun i q
      simp only [sweepFun, map_smul, map_add, h, h₃, hc])
  have hcurve : ∀ i, Manifold.sphereEquiv A ∘ C.curve i = C'.curve i := fun i =>
    funext fun t => congrFun (hsweep i) (t, 0)
  have hvel : ∀ (D : AxisCircles n) i t (a : ℝ),
      (⟨D.curve i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (D.curve i) t (1 : ℝ)⟩ :
        TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
        tangentMap 𝓘(ℝ, ℝ) (𝓡 3) (D.curve i) ⟨t, a⟩ := fun D i t a => by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    exact (map_smul _ a _).symm.trans (congrArg _ (mul_one a))
  have hvelA : ∀ i t (a : ℝ), tangentMap (𝓡 3) (𝓡 3) (Manifold.sphereEquiv A)
      ⟨C.curve i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (C.curve i) t (1 : ℝ)⟩ =
      ⟨C'.curve i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (C'.curve i) t (1 : ℝ)⟩ := fun i t a => by
    rw [hvel C, hvel C', ← tangentMap_comp_at _ (hA _)
      ((C.contMDiff_curve i).mdifferentiable (by simp) _), hcurve]
  have hfield : ∀ i t, tangentMap (𝓡 3) (𝓡 3) (Manifold.sphereEquiv A) (C.fieldVector i t) =
      C'.fieldVector i t := fun i t => by
    rw [fieldVector, fieldVector, ← tangentMap_comp_at _ (hA _)
      ((C.contMDiff_sweep i).mdifferentiable (by simp) _), hsweep]
  refine ⟨?_, ?_⟩ <;> ext v
  · exact ⟨fun ⟨_, ⟨i, t, a, ha, e⟩, e'⟩ => ⟨i, t, a, ha, e' ▸ e ▸ hvelA i t a⟩,
      fun ⟨i, t, a, ha, e⟩ => ⟨_, ⟨i, t, a, ha, rfl⟩, e ▸ hvelA i t a⟩⟩
  · exact ⟨fun ⟨_, ⟨i, t, e⟩, e'⟩ => ⟨i, t, e' ▸ e ▸ hfield i t⟩,
      fun ⟨i, t, e⟩ => ⟨_, ⟨i, t, rfl⟩, e ▸ hfield i t⟩⟩

namespace TubeNeck

/-- The half turn of the coordinates `x₀` and `x₂`. -/
def sideTurn : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 4 =>
    if i = 0 ∨ i = 2 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem sideTurn_apply (y : EuclideanSpace ℝ (Fin 4)) :
    sideTurn y = !₂[-y 0, y 1, -y 2, y 3] := by
  ext i
  fin_cases i <;> simp [sideTurn, LinearIsometryEquiv.piLpCongrRight]

theorem det_sideTurn : LinearMap.det
    (sideTurn.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    Matrix.det_succ_row_zero]
  simp [Matrix.det_fin_three, LinearMap.toMatrix_apply, sideTurn_apply,
    Fin.succAbove]

/-- The half turn carries the link of one side of a neck to that of the other. -/
theorem isMappedTo_sideTurn :
    (FoldModel.sideLink true).IsMappedTo (Manifold.sphereEquiv sideTurn)
      (FoldModel.sideLink false) := by
  refine AxisCircles.isMappedTo_of_apply _ _ sideTurn (fun i t => ?_) ?_ fun _ => rfl
  · ext j
    fin_cases j <;> simp [sideTurn_apply, AxisCircles.point, FoldModel.sideCircle]
  · ext j
    fin_cases j <;> simp [sideTurn_apply]

variable {k : Type} [Field k] {A : Theory.{0} k 2}

/-- The module of the round unknot in each bidegree is spanned by one class, and is zero outside
`(0, ±1)`. -/
theorem exists_span_singleton_roundUnknot (hA : A.HasUnlinkValues) (p : ℤ × ℤ) :
    ∃ u : A.space roundUnknot p, (∀ y, ∃ c : k, c • u = y) ∧
      (p ≠ (0, 1) → p ≠ (0, -1) → u = 0) := by
  by_cases h : ∃ z : A.space roundUnknot p, z ≠ 0
  · obtain ⟨z, hz⟩ := h
    exact ⟨z, fun y => hA.exists_smul_eq_of_unknot p z y hz, hA.eq_zero_of_unknot p z⟩
  · exact ⟨0, fun y => ⟨0, by rw [zero_smul, not_not.1 (not_exists.1 h y)]⟩, fun _ _ => rfl⟩

/-- The same for the link of a side of a neck. -/
theorem exists_span_singleton_sideLink (hA : A.HasUnlinkValues) (b : Bool) (p : ℤ × ℤ) :
    ∃ u : A.space (FoldModel.sideLink b) p, (∀ y, ∃ c : k, c • u = y) ∧
      (p ≠ (0, 1) → p ≠ (0, -1) → u = 0) := by
  have he : Nonempty (A.space roundUnknot p ≃ₗ[k] A.space (FoldModel.sideLink b) p) := by
    have e := A.transport FoldModel.capSphere FoldModel.preserves_capSphere _ _
      FoldModel.isMappedTo_capSphere p
    cases b
    · exact ⟨e.trans (A.transport
        { toEquiv := Manifold.sphereEquiv sideTurn
          contMDiff_toFun := (Manifold.contMDiff_sphereEquiv sideTurn).of_le le_top
          contMDiff_invFun := (Manifold.contMDiff_sphereEquiv sideTurn.symm).of_le le_top }
        ((Manifold.preserves_sphereEquiv_iff 3 sideTurn).2 (det_sideTurn ▸ one_pos)) _ _
        isMappedTo_sideTurn p)⟩
    · exact ⟨e⟩
  obtain ⟨e⟩ := he
  obtain ⟨u, hu, hu0⟩ := exists_span_singleton_roundUnknot hA p
  refine ⟨e u, fun y => ?_, fun h h' => by rw [hu0 h h', map_zero]⟩
  obtain ⟨c, hc⟩ := hu (e.symm y)
  exact ⟨c, by rw [← map_smul, hc, LinearEquiv.apply_symm_apply]⟩

/-- **Two classes span each module of the link of the neck.** -/
theorem exists_span_pair_neckLink (hA : A.HasUnlinkValues) (p : ℤ × ℤ) :
    ∃ u v : A.space FoldModel.neckLink p, ∀ y, ∃ a b : k, a • u + b • v = y := by
  obtain ⟨E, hE, -⟩ := FoldModel.exists_splitDiagram
  choose g hg hg0 using exists_span_singleton_sideLink hA
  let G : (Bool → ℤ × ℤ) → A.space FoldModel.neckLink p := fun d =>
    DirectSum.component k (ℤ × ℤ) (fun q => A.space FoldModel.neckLink q) p
      (DirectSum.of (fun q => A.space FoldModel.neckLink q) (E.surface.degree 2 d)
        (A.evaluate E d fun b => g b (d b)))
  let d' : ℤ → ℤ → Bool → ℤ × ℤ := fun s t b => (0, if b then s else t)
  have hdeg : ∀ s t, E.surface.degree 2 (d' s t) =
      (0, s + t) + (0, (1 - ((2 : ℕ) : ℤ)) *
        AlgebraicTopology.eulerCharacteristic E.surface.carrier) := fun s t => by
    simp [Surface.degree, d']
  let u := if p = E.surface.degree 2 (d' 1 1) then G (d' 1 1)
    else if p = E.surface.degree 2 (d' (-1) (-1)) then G (d' (-1) (-1)) else G (d' 1 (-1))
  refine ⟨u, G (d' (-1) 1), fun y => Submodule.mem_span_pair.1 ?_⟩
  have hG : ∀ d, G d ∈ Submodule.span k {u, G (d' (-1) 1)} := fun d => by
    by_cases hp : E.surface.degree 2 d = p
    swap
    · simp only [G, ← DirectSum.lof_eq_of k, DirectSum.component.of, dif_neg hp]
      exact Submodule.zero_mem _
    by_cases hd : ∀ b, d b = (0, 1) ∨ d b = (0, -1)
    · have hd' : ∀ s t, d true = (0, s) → d false = (0, t) → d = d' s t := fun s t h h' =>
        funext fun b => by cases b <;> simp [d', h, h']
      rcases hd true with h | h <;> rcases hd false with h' | h' <;>
        obtain rfl := hd' _ _ h h' <;>
        first
          | exact Submodule.subset_span (Or.inr rfl)
          | refine Submodule.subset_span (Or.inl ?_)
            subst hp
            simp [u, hdeg]
    · obtain ⟨b, hb⟩ := not_forall.1 hd
      rw [not_or] at hb
      have h0 : A.evaluate E d (fun b => g b (d b)) = 0 :=
        MultilinearMap.map_coord_zero _ b (hg0 b _ hb.1 hb.2)
      simp [G, h0]
  have hle : (⊤ : Submodule k (⨁ q, A.space FoldModel.neckLink q)) ≤
      (Submodule.span k {u, G (d' (-1) 1)}).comap (DirectSum.component k (ℤ × ℤ) _ p) := by
    rw [← hA.isNeckCutting.span_split E hE, Submodule.span_le]
    rintro _ ⟨⟨d, w⟩, rfl⟩
    choose c hc using fun b => hg b (d b) (w b)
    obtain rfl : (fun b => c b • g b (d b)) = w := funext hc
    show DirectSum.component k (ℤ × ℤ) (fun q => A.space FoldModel.neckLink q) p
      (DirectSum.of (fun q => A.space FoldModel.neckLink q) (E.surface.degree 2 d)
        (A.evaluate E d fun b => c b • g b (d b))) ∈
      (Submodule.span k {u, G (d' (-1) 1)} : Submodule k (A.space FoldModel.neckLink p))
    rw [(A.evaluate E d).map_smul_univ c, ← DirectSum.lof_eq_of k, map_smul, map_smul,
      DirectSum.lof_eq_of]
    exact Submodule.smul_mem _ _ (hG d)
  have := hle (Submodule.mem_top (x := DirectSum.of (fun q => A.space FoldModel.neckLink q) p y))
  rwa [Submodule.mem_comap, ← DirectSum.lof_eq_of k, DirectSum.component.lof_self] at this

end TubeNeck

end Lasagna

end
