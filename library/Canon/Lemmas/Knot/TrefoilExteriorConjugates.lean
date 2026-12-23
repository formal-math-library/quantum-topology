/-
In the group of a trefoil exterior a meridian does not commute with the squares of some of its
conjugates.
-/
import Canon.Knot.SolidTorusOrientation
import Canon.Lemmas.Knot.ExteriorGroup
import Canon.Lemmas.Knot.MeridianPair
import Canon.Lemmas.Knot.TorusKnotTubeOrientation
import Canon.Lemmas.Knot.TubeCone

/-!
# Conjugate meridians of the trefoil

* `Knot.Tube.preservesOrientation_apply_arg`: a tube that preserves orientation, read on
  `S¹ × D²`, preserves orientation.
* `Knot.exists_trefoil_exterior_conjugates`: in the exterior of an oriented tube of the trefoil
  there are the meridian loop `m` and a loop class `g` such that, with `n = g⁻¹ m g`, the class
  `n⁻¹ m n` differs both from `n m n⁻¹` and from `m`.
-/

open Metric Topology unitInterval
open scoped Manifold

noncomputable section

namespace Knot

/-- A tube of a knot that preserves orientation, read on the solid torus through the argument of
the circle factor, preserves orientation in the sense of `Knot.PreservesOrientation`. -/
theorem Tube.preservesOrientation_apply_arg
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Tube K)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    Knot.PreservesOrientation fun p : Circle × closedBall (0 : ℂ) 1 =>
      T 0 (Complex.arg (p.1 : ℂ), (p.2 : ℂ)) := by
  intro u hu0 hu1
  refine ((Tube.preservesOrientation_sphere_iff_cone T).1 hT 0 u hu0 hu1).congr ?_
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 4) | v 2 ^ 2 + v 3 ^ 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  filter_upwards [hopen.mem_nhds hu1] with v hv
  show v 0 • (T 0 (v 1, ⟨v 2, v 3⟩) : EuclideanSpace ℝ (Fin 4)) =
    v 0 • (T 0 (Complex.arg (Circle.exp (v 1) : ℂ), (discPoint ⟨v 2, v 3⟩ : ℂ)) :
      EuclideanSpace ℝ (Fin 4))
  rw [T.apply_arg_exp]
  congr 4
  have h1 : ‖(⟨v 2, v 3⟩ : ℂ)‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_mk]
    nlinarith [hv]
  show (⟨v 2, v 3⟩ : ℂ) = _
  simp [discPoint, max_eq_left h1]

/-- **Conjugate meridians of the trefoil.**  An oriented tube `ν` of the trefoil, read on
`S¹ × ℂ`, leaves an exterior in which the meridian loop `m` at `ν (1, 1)` and some class `g` give
`n = g⁻¹ m g` with `n⁻¹ m n` different from `n m n⁻¹` and from `m`. -/
theorem exists_trefoil_exterior_conjugates :
    ∃ ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsOpenEmbedding ν ∧ PreservesOrientation (fun p => ν (p.1, (p.2 : ℂ))) ∧
        ∃ (x₀ : ↥(ν '' {p | ‖p.2‖ < 1})ᶜ) (m : Path x₀ x₀),
          (x₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = ν (1, 1) ∧
          (∀ t : I, (m t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
            ν (1, (Circle.exp (2 * Real.pi * t) : ℂ))) ∧
          ∃ g n : Path.Homotopic.Quotient x₀ x₀,
            n = g.symm.trans ((Path.Homotopic.Quotient.mk m).trans g) ∧
            n.symm.trans ((Path.Homotopic.Quotient.mk m).trans n) ≠
              n.trans ((Path.Homotopic.Quotient.mk m).trans n.symm) ∧
            n.symm.trans ((Path.Homotopic.Quotient.mk m).trans n) ≠
              Path.Homotopic.Quotient.mk m := by
  have h23 : Int.gcd 2 3 = 1 := by decide
  let T := TorusKnotTube.tube 2 3 h23 (-6)
  let ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun p => T 0 (Complex.arg (p.1 : ℂ), p.2)
  have hopen : IsOpenEmbedding ν := T.isOpenEmbedding_apply_arg
  refine ⟨ν, hopen, T.preservesOrientation_apply_arg
    (TorusKnotTube.preservesOrientation_tube 2 3 h23 (-6)), ?_⟩
  have hmem : ∀ w : Circle, ν (1, (w : ℂ)) ∈ (ν '' {p | ‖p.2‖ < 1})ᶜ := by
    rintro w ⟨q, hq, hqw⟩
    rw [Set.mem_ofPred_eq, hopen.injective hqw, Circle.norm_coe] at hq
    exact lt_irrefl 1 hq
  let x₀ : ↥(ν '' {p | ‖p.2‖ < 1})ᶜ := ⟨ν (1, ((1 : Circle) : ℂ)), hmem 1⟩
  let m : Path x₀ x₀ :=
    ⟨⟨fun t => ⟨ν (1, (Circle.exp (2 * Real.pi * t) : ℂ)), hmem _⟩,
      (hopen.continuous.comp (by fun_prop)).subtype_mk _⟩, by simp [x₀], by simp [x₀]⟩
  refine ⟨x₀, m, by simp [x₀], fun t => rfl, ?_⟩
  -- the inclusion of the exterior into the complement of the knot
  have hE : (ν '' {p | ‖p.2‖ < 1})ᶜ = T.exterior := by
    rw [T.image_apply_arg_unitTube, Tube.exterior]
  let e : ContinuousMap.HomotopyEquiv ↥(ν '' {p | ‖p.2‖ < 1})ᶜ
      ↥(Set.range (torusKnot 2 3 h23 0))ᶜ :=
    ((Homeomorph.setCongr hE).toHomotopyEquiv.trans T.exteriorHomotopyEquiv).trans
      (Homeomorph.setCongr (Tube.coe_complement_knot _)).toHomotopyEquiv
  let Ψ := FundamentalGroup.mulEquivOfHomotopyEquiv e x₀
  have hv : ∀ (w : ℂ) (θ : ℝ), ((ν (Circle.exp θ, w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = TorusKnotTube.tubeFun 2 3 (-6) (θ, w) := fun w θ => by
    show ((T 0 (Complex.arg (Circle.exp θ : ℂ), w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = _
    rw [T.apply_arg_exp, TorusKnotTube.coe_tube]
  have hpar : ∀ t : I, ν (Circle.exp (2 * Real.pi * t), ((1 : Circle) : ℂ)) ∈
      (ν '' {p | ‖p.2‖ < 1})ᶜ := by
    rintro t ⟨q, hq, hqw⟩
    rw [Set.mem_ofPred_eq, hopen.injective hqw, Circle.norm_coe] at hq
    exact lt_irrefl 1 hq
  let γ : Path x₀ x₀ :=
    ⟨⟨fun t => ⟨ν (Circle.exp (2 * Real.pi * t), ((1 : Circle) : ℂ)), hpar t⟩,
      (hopen.continuous.comp (by fun_prop)).subtype_mk _⟩, by simp [x₀], by simp [x₀]⟩
  obtain ⟨x, y, -, huniv, hx, -⟩ := TorusKnotTube.exists_braid_generators_two_three h23
    (m.map e.toFun.continuous) (γ.map e.toFun.continuous) (fun s => by
      show ((ν (1, (Circle.exp (2 * Real.pi * s) : ℂ)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = _
      rw [← Circle.exp_zero, hv, Circle.coe_exp]
      push_cast
      rfl) (fun s => by
      show ((ν (Circle.exp (2 * Real.pi * s), ((1 : Circle) : ℂ)) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) = _
      rw [hv, Circle.coe_one])
  have hne₁ : ∀ X Y : Matrix.SpecialLinearGroup (Fin 2) ℤ, (X : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, 1; 0, 1] → (Y : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -1, 1] →
      (Y * X * Y⁻¹ * X * (Y * X * Y⁻¹)⁻¹ ≠ (Y * X * Y⁻¹)⁻¹ * X * (Y * X * Y⁻¹)) ∧
        Y * X * Y⁻¹ * X * (Y * X * Y⁻¹)⁻¹ ≠ X := by
    intro X Y hX hY
    let N : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
      ⟨!![2, 1; -1, 0], by simp [Matrix.det_fin_two]⟩
    have hN : Y * X * Y⁻¹ = N := by
      rw [mul_inv_eq_iff_eq_mul]
      refine Subtype.ext ?_
      show (Y : Matrix (Fin 2) (Fin 2) ℤ) * (X : Matrix (Fin 2) (Fin 2) ℤ) =
        !![2, 1; -1, 0] * (Y : Matrix (Fin 2) (Fin 2) ℤ)
      rw [hX, hY]
      simp
    rw [hN]
    constructor <;> intro h
    · have h' : N * N * X = X * (N * N) := by
        calc N * N * X = N * (N * X * N⁻¹) * N := by group
          _ = N * (N⁻¹ * X * N) * N := by rw [h]
          _ = X * (N * N) := by group
      have h'' : (!![2, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![2, 1; -1, 0] *
          (X : Matrix (Fin 2) (Fin 2) ℤ) = (X : Matrix (Fin 2) (Fin 2) ℤ) * (!![2, 1; -1, 0] * !![2, 1; -1, 0]) := congrArg Subtype.val h'
      rw [hX] at h''
      simp at h''
    · rw [mul_inv_eq_iff_eq_mul] at h
      have h'' : (!![2, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) * (X : Matrix (Fin 2) (Fin 2) ℤ) =
          (X : Matrix (Fin 2) (Fin 2) ℤ) * !![2, 1; -1, 0] := congrArg Subtype.val h
      rw [hX] at h''
      simp at h''
  let X : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 1; 0, 1], by decide +kernel⟩
  let Y : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 0; -1, 1], by decide +kernel⟩
  obtain ⟨f, ⟨hfx, hfy⟩, -⟩ := huniv _ X Y (by decide +kernel)
  let Φ : FundamentalGroup _ x₀ →* Matrix.SpecialLinearGroup (Fin 2) ℤ := f.comp Ψ.toMonoidHom
  obtain ⟨g, hg⟩ := Ψ.surjective y
  let a : FundamentalGroup _ x₀ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)
  have ha : Φ a = X := by
    rw [← hfx, ← hx]
    rfl
  have hg' : Φ g = Y := by
    rw [← hfy, ← hg]
    rfl
  let n : FundamentalGroup _ x₀ := g * a * g⁻¹
  refine ⟨g, n, rfl, fun h => ?_, fun h => ?_⟩
  · have h1 : Φ (n * a * n⁻¹) = Φ (n⁻¹ * a * n) := congrArg Φ h
    simp only [n, map_mul, map_inv, ha, hg'] at h1
    exact (hne₁ X Y rfl rfl).1 h1
  · have h1 : Φ (n * a * n⁻¹) = Φ a := congrArg Φ h
    simp only [n, map_mul, map_inv, ha, hg'] at h1
    exact (hne₁ X Y rfl rfl).2 h1

end Knot
