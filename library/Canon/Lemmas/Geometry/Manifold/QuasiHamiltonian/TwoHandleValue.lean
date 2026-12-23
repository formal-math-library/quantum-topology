/-
A value of the fusion of two fused doubles of the units of the quaternions.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian.FusionProduct
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Fusion
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.MomentDeriv
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Quaternion
import Canon.Lemmas.Manifold.EuclideanTransfer
import Mathlib.Algebra.Group.Commutator

/-!
# Two fused doubles of `ℍˣ`

At the point `((i, 1), (i, 1))` of `(ℍˣ)⁴`, where both commutators are `1`, the fusion of two
fused doubles along their commutators pairs `((0, j), 0)` with `(0, (0, j))` to `-2`.

## Main results

* `LieGroup.TwoHandle.fusionProductForm_value`: that value.
* `LieGroup.TwoHandle.exists_point`: charts on `(ℍˣ)⁴` with such a point and two such vectors.
-/

open scoped Manifold ContDiff Quaternion commutatorElement

noncomputable section

namespace LieGroup.TwoHandle

/-- The unit quaternion `i`. -/
def handleUnit : ℍ[ℝ]ˣ :=
  ⟨Quaternion.ofFour 0 1 0 0, Quaternion.ofFour 0 (-1) 0 0, by ext <;> simp, by ext <;> simp⟩

/-- The quaternion `j`, as a velocity. -/
def handleVector : ℍ[ℝ] :=
  Quaternion.ofFour 0 0 1 0

/-- The logarithmic derivative of the commutator at `(i, 1)` on `(0, y)` is `i y i⁻¹ - y`. -/
theorem momentDeriv_commutator (y : ℍ[ℝ]) :
    @id ℍ[ℝ] (momentDeriv 𝓘(ℝ, ℍ[ℝ]) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => ⁅q.1, q.2⁆) (handleUnit, 1)
      ((0 : ℍ[ℝ]), y)) =
      (handleUnit : ℍ[ℝ]) * y * ((handleUnit⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) - y := by
  set x : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ := (handleUnit, 1) with hx
  set v : TangentSpace (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) x := ((0 : ℍ[ℝ]), y) with hv
  have ha : MDifferentiableAt (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ]) (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.1) x :=
    mdifferentiableAt_fst
  have hb : MDifferentiableAt (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ]) (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.2) x :=
    mdifferentiableAt_snd
  have hai : MDifferentiableAt (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ]) (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.1⁻¹) x :=
    (contMDiff_fst.inv).mdifferentiableAt (n := ∞) (by simp)
  have hbi : MDifferentiableAt (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ]) (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.2⁻¹) x :=
    (contMDiff_snd.inv).mdifferentiableAt (n := ∞) (by simp)
  have hab : MDifferentiableAt (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ]) (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.1 * q.2) x :=
    (contMDiff_fst.mul contMDiff_snd).mdifferentiableAt (n := ∞) (by simp)
  have haba : MDifferentiableAt (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ])
      (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.1 * q.2 * q.1⁻¹) x :=
    ((contMDiff_fst.mul contMDiff_snd).mul contMDiff_fst.inv).mdifferentiableAt (n := ∞) (by simp)
  have hd1 : momentDeriv 𝓘(ℝ, ℍ[ℝ]) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.1) x v = 0 := by
    show mfderiv 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) _ _
      (mfderiv (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ]) (Prod.fst : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ → ℍ[ℝ]ˣ) x v) = _
    rw [mfderiv_fst]
    exact map_zero _
  have hd2 : momentDeriv 𝓘(ℝ, ℍ[ℝ]) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => q.2) x v = y := by
    show mfderiv 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) (fun g => (1 : ℍ[ℝ]ˣ)⁻¹ * g) 1
      (mfderiv (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ]) (Prod.snd : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ → ℍ[ℝ]ˣ) x v) = _
    rw [mfderiv_snd, show (fun g : ℍ[ℝ]ˣ => (1 : ℍ[ℝ]ˣ)⁻¹ * g) = id from funext fun g => by simp,
      mfderiv_id]
    rfl
  rw [show (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => ⁅q.1, q.2⁆) = fun q => q.1 * q.2 * q.1⁻¹ * q.2⁻¹ from rfl,
    momentDeriv_mul haba hbi, momentDeriv_mul hab hai, momentDeriv_mul ha hb, momentDeriv_inv ha,
    momentDeriv_inv hb, hd1, hd2]
  simp only [map_zero, neg_zero, zero_add, add_zero, hx]
  have e1 : ∀ z : GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ,
      adjointEquiv 𝓘(ℝ, ℍ[ℝ]) (1 : ℍ[ℝ]ˣ) z = z := fun z =>
    adjointRep_one (I := 𝓘(ℝ, ℍ[ℝ])) z
  have e2 : (adjointEquiv 𝓘(ℝ, ℍ[ℝ]) handleUnit⁻¹).symm y =
      ((handleUnit : ℍ[ℝ]) * y * ((handleUnit⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) :) := by
    refine (LinearEquiv.symm_apply_eq _).2 ?_
    refine Eq.symm ((adjointRep_units_eq handleUnit⁻¹ _).trans ?_)
    simp [mul_assoc]
  refine (congrArg₂ (fun a b : ℍ[ℝ] => a + -b) (((congrArg
    (fun g : ℍ[ℝ]ˣ => (adjointEquiv 𝓘(ℝ, ℍ[ℝ]) g).symm _) inv_one).trans
      ((LinearEquiv.symm_apply_eq _).2 (e1 _).symm)).trans e2) (e1 y)).trans
    (sub_eq_add_neg (_ : ℍ[ℝ]) y).symm

variable {F K M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]

/-- The value of the fusion of two fused doubles pulled back by `a` and `b`, at a point over
`(i, 1)` of both, on a vector moving only the second letter of `a` along `j` and one moving only
that of `b`. -/
theorem fusionProductForm_value (m : OrthogonalStructure 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ)
    (hm : ∀ X Y : ℍ[ℝ], m.form X Y = (X * Y).re) {a b : M → ℍ[ℝ]ˣ × ℍ[ℝ]ˣ}
    (ha : MDifferentiable J (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) a) (hb : MDifferentiable J (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) b) {x : M}
    (hax : a x = (handleUnit, 1)) (hbx : b x = (handleUnit, 1)) {v w : TangentSpace J x}
    (hav : @id (ℍ[ℝ] × ℍ[ℝ]) (mfderiv J (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) a x v) = (0, handleVector))
    (hbv : @id (ℍ[ℝ] × ℍ[ℝ]) (mfderiv J (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) b x v) = 0)
    (haw : @id (ℍ[ℝ] × ℍ[ℝ]) (mfderiv J (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) a x w) = 0)
    (hbw : @id (ℍ[ℝ] × ℍ[ℝ]) (mfderiv J (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) b x w) = (0, handleVector)) :
    m.fusionProductForm J
      [(Manifold.pullback J (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) a m.fusedDoubleForm, fun p => ⁅(a p).1, (a p).2⁆),
        (Manifold.pullback J (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) b m.fusedDoubleForm, fun p => ⁅(b p).1, (b p).2⁆)] x ![v, w] =
      -2 := by
  have hc : MDifferentiable (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) 𝓘(ℝ, ℍ[ℝ]) fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => ⁅q.1, q.2⁆ :=
    (((contMDiff_fst.mul contMDiff_snd).mul contMDiff_fst.inv).mul
      contMDiff_snd.inv).mdifferentiable (n := ∞) (by simp)
  have hd : ∀ {c : M → ℍ[ℝ]ˣ × ℍ[ℝ]ˣ} (_ : MDifferentiable J (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) c) (_ : c x = (handleUnit, 1))
      (u : TangentSpace J x) (y : ℍ[ℝ]) (_ : @id (ℍ[ℝ] × ℍ[ℝ]) (mfderiv J (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) c x u) = (0, y)),
      @id ℍ[ℝ] (momentDeriv 𝓘(ℝ, ℍ[ℝ]) J (fun p => ⁅(c p).1, (c p).2⁆) x u) =
        (handleUnit : ℍ[ℝ]) * y * ((handleUnit⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) - y := by
    intro c hdc hcx u y hu
    rw [show (fun p => ⁅(c p).1, (c p).2⁆) = (fun q : ℍ[ℝ]ˣ × ℍ[ℝ]ˣ => ⁅q.1, q.2⁆) ∘ c from rfl,
      momentDeriv_comp (hc _) (hdc x)]
    refine Eq.trans ?_ (momentDeriv_commutator y)
    rw [hcx]
    exact congrArg (fun z => @id ℍ[ℝ] (momentDeriv 𝓘(ℝ, ℍ[ℝ]) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) _ (handleUnit, 1) z)) hu
  have hσa : Manifold.pullback J (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) a m.fusedDoubleForm x ![v, w] = 0 := by
    rw [Manifold.pullback_apply]
    exact ContinuousAlternatingMap.map_coord_zero _ (i := 1) haw
  have hσb : Manifold.pullback J (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) b m.fusedDoubleForm x ![v, w] = 0 := by
    rw [Manifold.pullback_apply]
    exact ContinuousAlternatingMap.map_coord_zero _ (i := 0) hbv
  rw [← ContinuousAlternatingMap.toBilin_apply]
  show (m.fusionForm J (Manifold.pullback J (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) a m.fusedDoubleForm +
      m.fusionForm J (Manifold.pullback J (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) b m.fusedDoubleForm + 0) _ (fun _ => 1))
    _ (fun p => ⁅(b p).1, (b p).2⁆ * 1) x).toBilin v w = _
  rw [fusionForm_toBilin, ContinuousAlternatingMap.toBilin_apply]
  show Manifold.pullback J (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) a m.fusedDoubleForm x ![v, w] +
      m.fusionForm J _ _ _ x ![v, w] + _ = _
  rw [hσa, ← ContinuousAlternatingMap.toBilin_apply, fusionForm_toBilin, momentDeriv_const,
    momentDeriv_const, add_zero, ContinuousAlternatingMap.toBilin_apply, hσb]
  simp only [mul_one, map_zero, sub_self, mul_zero, add_zero, zero_add]
  have h1 : ∀ X : ℍ[ℝ],
      @id ℍ[ℝ] (adjointEquiv 𝓘(ℝ, ℍ[ℝ]) (⁅(b x).1, (b x).2⁆ : ℍ[ℝ]ˣ) X) = X := fun X => by
    rw [hbx, show ⁅(handleUnit, (1 : ℍ[ℝ]ˣ)).1, (handleUnit, (1 : ℍ[ℝ]ˣ)).2⁆ = 1 from
      commutatorElement_one_right _]
    exact congrArg (@id ℍ[ℝ]) (adjointRep_one (I := 𝓘(ℝ, ℍ[ℝ])) X)
  refine (congrArg (2⁻¹ * ·) (congrArg₂ (· - ·)
    (((hm _ _).trans (congrArg₂ (fun s t : ℍ[ℝ] => (s * t).re) (hd ha hax v _ hav)
      ((h1 _).trans (hd hb hbx w _ hbw)))))
    (((hm _ _).trans (congrArg₂ (fun s t : ℍ[ℝ] => (s * t).re) (hd ha hax w 0 haw)
      ((h1 _).trans (hd hb hbx v 0 hbv))))))).trans ?_
  norm_num [handleUnit, handleVector, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]

/-- `(ℍˣ)⁴`, read as two handles without classes, carries charts in some `ℝᵏ` in which the two
projections are smooth and jointly immersive, with a point over `(i, 1)` twice and vectors that
move one second letter each. -/
theorem exists_point (κ : Fin 0 → ℍ[ℝ]ˣ) :
    ∃ (k : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin k))
        ((Fin 2 → ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) × ((j : Fin 0) → MulAction.orbit (ConjAct ℍ[ℝ]ˣ) (κ j))))
      (_ : IsManifold (𝓡 k) ∞
        ((Fin 2 → ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) × ((j : Fin 0) → MulAction.orbit (ConjAct ℍ[ℝ]ˣ) (κ j)))),
      (∀ i, ContMDiff (𝓡 k) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) ∞
        fun p : (Fin 2 → ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) × ((j : Fin 0) → MulAction.orbit (ConjAct ℍ[ℝ]ˣ) (κ j)) =>
          p.1 i) ∧
      (∀ (p : (Fin 2 → ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) × ((j : Fin 0) → MulAction.orbit (ConjAct ℍ[ℝ]ˣ) (κ j)))
        (v : TangentSpace (𝓡 k) p),
        (∀ i, mfderiv (𝓡 k) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (fun q => q.1 i) p v = 0) → v = 0) ∧
      ∃ (p : (Fin 2 → ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) × ((j : Fin 0) → MulAction.orbit (ConjAct ℍ[ℝ]ˣ) (κ j)))
        (v w : TangentSpace (𝓡 k) p),
        p.1 0 = (handleUnit, 1) ∧ p.1 1 = (handleUnit, 1) ∧
        @id (ℍ[ℝ] × ℍ[ℝ]) (mfderiv (𝓡 k) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (fun q => q.1 0) p v) = (0, handleVector) ∧
        @id (ℍ[ℝ] × ℍ[ℝ]) (mfderiv (𝓡 k) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (fun q => q.1 1) p v) = 0 ∧
        @id (ℍ[ℝ] × ℍ[ℝ]) (mfderiv (𝓡 k) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (fun q => q.1 0) p w) = 0 ∧
        @id (ℍ[ℝ] × ℍ[ℝ]) (mfderiv (𝓡 k) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (fun q => q.1 1) p w) = (0, handleVector) := by
  let e : (Fin 2 → ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) × ((j : Fin 0) → MulAction.orbit (ConjAct ℍ[ℝ]ˣ) (κ j)) ≃ₜ
      (ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) × (ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) :=
    { toFun := fun p => (p.1 0, p.1 1)
      invFun := fun q => (![q.1, q.2], fun j => j.elim0)
      left_inv := fun p => Prod.ext (funext fun i => by fin_cases i <;> rfl)
        (funext fun j => j.elim0)
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_apply 0).comp continuous_fst).prodMk
        ((continuous_apply 1).comp continuous_fst)
      continuous_invFun := (continuous_pi fun i => by
        fin_cases i
        · exact continuous_fst
        · exact continuous_snd).prodMk (continuous_pi fun j => j.elim0) }
  obtain ⟨k, cs, hk, he, he'⟩ := e.exists_euclidean_chartedSpace (((𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))).prod (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])))
  have hinv : ∀ (q : (ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) × (ℍ[ℝ]ˣ × ℍ[ℝ]ˣ))
      (u : TangentSpace (((𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))).prod (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))) q),
      mfderiv (𝓡 k) (((𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))).prod (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))) e (e.symm q) (mfderiv (((𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))).prod (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))) (𝓡 k) e.symm q u) = u := by
    intro q u
    have hc := mfderiv_comp q ((he.mdifferentiable (n := ∞) (by simp)) (e.symm q))
      ((he'.mdifferentiable (n := ∞) (by simp)) q)
    rw [show e ∘ e.symm = id from funext e.apply_symm_apply, mfderiv_id] at hc
    exact (DFunLike.congr_fun hc u).symm
  have hp : ∀ (p : (Fin 2 → ℍ[ℝ]ˣ × ℍ[ℝ]ˣ) ×
      ((j : Fin 0) → MulAction.orbit (ConjAct ℍ[ℝ]ˣ) (κ j))) (u : TangentSpace (𝓡 k) p),
      @id (ℍ[ℝ] × ℍ[ℝ]) (mfderiv (𝓡 k) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (fun q => q.1 0) p u) =
          (@id ((ℍ[ℝ] × ℍ[ℝ]) × (ℍ[ℝ] × ℍ[ℝ])) (mfderiv (𝓡 k) (((𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))).prod (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))) e p u)).1 ∧
      @id (ℍ[ℝ] × ℍ[ℝ]) (mfderiv (𝓡 k) (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])) (fun q => q.1 1) p u) =
          (@id ((ℍ[ℝ] × ℍ[ℝ]) × (ℍ[ℝ] × ℍ[ℝ])) (mfderiv (𝓡 k) (((𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))).prod (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))) e p u)).2 := by
    intro p u
    have he0 := (he.mdifferentiable (n := ∞) (by simp)) p
    constructor
    · refine (mfderiv_comp_apply (g := Prod.fst) (f := e) p
        (mdifferentiableAt_fst (I := (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))) (I' := (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])))) he0 u).trans ?_
      rw [mfderiv_fst]
      rfl
    · refine (mfderiv_comp_apply (g := Prod.snd) (f := e) p
        (mdifferentiableAt_snd (I := (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))) (I' := (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])))) he0 u).trans ?_
      rw [mfderiv_snd]
      rfl
  refine ⟨k, cs, hk, fun i => ?_, fun p u hu => ?_,
    e.symm ((handleUnit, 1), (handleUnit, 1)),
    mfderiv (((𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))).prod (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))) (𝓡 k) e.symm ((handleUnit, 1), (handleUnit, 1))
      (((0 : ℍ[ℝ]), handleVector), (0 : ℍ[ℝ] × ℍ[ℝ])),
    mfderiv (((𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))).prod (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))) (𝓡 k) e.symm ((handleUnit, 1), (handleUnit, 1))
      ((0 : ℍ[ℝ] × ℍ[ℝ]), ((0 : ℍ[ℝ]), handleVector)), rfl, rfl, ?_, ?_, ?_, ?_⟩
  · fin_cases i
    · exact (contMDiff_fst (I := (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))) (J := (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])))).comp he
    · exact (contMDiff_snd (I := (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))) (J := (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ])))).comp he
  · have hc := mfderiv_comp p ((he'.mdifferentiable (n := ∞) (by simp)) (e p))
      ((he.mdifferentiable (n := ∞) (by simp)) p)
    rw [show e.symm ∘ e = id from funext e.symm_apply_apply, mfderiv_id] at hc
    refine (DFunLike.congr_fun hc u).trans ?_
    show (mfderiv (((𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))).prod (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))) (𝓡 k) e.symm (e p)) (mfderiv (𝓡 k) (((𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))).prod (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))) e p u) = _
    rw [show mfderiv (𝓡 k) (((𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))).prod (𝓘(ℝ, ℍ[ℝ]).prod 𝓘(ℝ, ℍ[ℝ]))) e p u = 0 from
      Prod.ext (((hp p u).1).symm.trans (hu 0)) (((hp p u).2).symm.trans (hu 1)), map_zero]
    rfl
  · exact (hp _ _).1.trans (congrArg (fun z : (ℍ[ℝ] × ℍ[ℝ]) × (ℍ[ℝ] × ℍ[ℝ]) => z.1) (hinv _ _))
  · exact (hp _ _).2.trans (congrArg (fun z : (ℍ[ℝ] × ℍ[ℝ]) × (ℍ[ℝ] × ℍ[ℝ]) => z.2) (hinv _ _))
  · exact (hp _ _).1.trans (congrArg (fun z : (ℍ[ℝ] × ℍ[ℝ]) × (ℍ[ℝ] × ℍ[ℝ]) => z.1) (hinv _ _))
  · exact (hp _ _).2.trans (congrArg (fun z : (ℍ[ℝ] × ℍ[ℝ]) × (ℍ[ℝ] × ℍ[ℝ]) => z.2) (hinv _ _))

end LieGroup.TwoHandle
