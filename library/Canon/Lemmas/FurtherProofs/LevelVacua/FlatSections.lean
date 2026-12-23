/-
The covariantly constant sections of the vacua twisted by the power of the abelian vacua that the
Lagrangian subgroup fixes.
-/
import Canon.TopologicalTheories.ConformalBlocks.BergmanConnection
import Canon.TopologicalTheories.ConformalBlocks.FlatSections
import Canon.TopologicalTheories.ConformalBlocks.Frame
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.ConnectionOperator
import Canon.Lemmas.FurtherProofs.LevelVacua.Vacua

/-!
# Covariantly constant sections of the vacua

The connection of Tsuchiya, Ueno and Yamada on the vacua of central charge `c` becomes flat when
tensored with the power `c / 2` of the abelian vacua, those of the ghosts of central charge `-2`.
A Lagrangian subgroup `L` gives the abelian vacua a preferred frame `e`, the wedge of the
holomorphic forms with unit periods on `L`, and along a motion with expansions `ℓ` the power of
`e` has the connection form `(c / 12) ∑ Res (S_L ℓ)`, for `S_L` the projective connection
normalised on `L`.  So `Φ ⊗ e ^ (c / 2)` is covariantly constant for the product of the two
connections when `Φ' = Φ ∘ (-T[ℓ] + (c / 12) ∑ Res (S_L ℓ))`: this is the twisted connection here,
and it depends on `L`.  Its covariantly constant sections over the pointed curves of a marked
surface are the spaces of the modular functor of conformal field theory.

## Main definitions

* `LevelVacua.IsHorizontal`: covariant constancy along a path.
* `LevelVacua.flatSections`: the covariantly constant sections.
* `LevelVacua.IsPushforward`: the form which a diffeomorphism carries to another.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open BordismB FarTopology.ConformalBlocks

namespace LevelVacua

variable (D : LevelData) {S : MarkedSurface}

/-- A family of forms, one on the state space of each pointed curve on the marked surface. -/
abbrev FormFamily (l : S.points → D.Label) : Type :=
  ∀ m, PointedCurve S m → Module.Dual ℂ (StateSpace D l m)

/-- The operator of the twisted connection on a tensor: the operator of the expansions `ℓ` of a
motion, plus `c / 12` times the sum of the residues of `σ ℓ`. -/
def connectionOperator {m : ℕ} (l : S.points → D.Label)
    (ℓ σ : PointIndex S m → LaurentSeries ℂ) : Module.End ℂ (StateSpace D l m) :=
  motionOperator D l ℓ + (D.centralCharge / 12 * ∑ i, (σ i * ℓ i).coeff (-1)) • LinearMap.id

/-- **Covariant constancy along a path** of pointed curves, for the connection of Tsuchiya, Ueno
and Yamada tensored with the power `c / 2` of the abelian vacua, read in the frame that the
Lagrangian subgroup `L` gives these: for every motion, with expansions `ℓ`, the derivative at
every tensor `u` is the value at the Sugawara operator of `ℓ` applied to `u`, plus `c / 12` times
the sum of the residues of `S_L ℓ` times the value at `u`.  The second term is the connection form
of the abelian factor. -/
def IsHorizontal {m : ℕ} (c : ℝ → PointedCurve S m) (l : S.points → D.Label)
    (Φ : ℝ → Module.Dual ℂ (StateSpace D l m))
    (L : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1) :=
      S.lagrangian) : Prop :=
  ∀ t V (ℓ σ : PointIndex S m → LaurentSeries ℂ), PointedCurve.IsMotion c t V ℓ →
    IsNormalisedConnectionAt (c t) σ L → ∀ u,
      HasDerivAt (fun τ => Φ τ u) (Φ t (connectionOperator D l ℓ σ u)) t

/-- **The covariantly constant sections** of the vacua of a labelled marked surface tensored with
the power `c / 2` of the abelian vacua, trivialised by the frame which the Lagrangian subgroup `L`
fixes: the families which give to each pointed curve a vacuum of it, are compatible with
propagation of vacua, and along every smooth path are covariantly constant for the twisted
connection of `L`.  For the subgroup of the surface they are the space which the modular functor
of conformal field theory assigns to it.

The value `Φ` at a curve stands for `Φ ⊗ e`, where `e` is the power `c / 2` of the frame of the
abelian vacua which is the wedge of the holomorphic forms with unit periods on `L`.  So passing
from `L` to `L'` multiplies `Φ` by `exp (c / 2 Λ)`, `Λ` the exponent of the change of frame, as a
morphism does by `frameFactor`. -/
def flatSections (l : S.points → D.Label)
    (L : Submodule ℤ (AlgebraicTopology.singularCohomologyB ℤ S.surface.carrier ℤ 1) :=
      S.lagrangian) : Submodule ℂ (FormFamily D l) where
  carrier := {Φ | (∀ m c, Φ m c ∈ vacua D c l) ∧
    (∀ (m m' : ℕ) (j : Fin m ↪ Fin m') (c : PointedCurve S m) (c' : PointedCurve S m'),
      IsExtension j c c' → IsPropagation D j l (Φ m c) (Φ m' c')) ∧
    ∀ (m : ℕ) (c : ℝ → PointedCurve S m), PointedCurve.IsSmoothPath c →
      IsHorizontal D c l (fun t => Φ m (c t)) L}
  zero_mem' := by
    refine ⟨fun m c => Submodule.zero_mem _, fun m m' j c c' _ u u' _ _ _ => rfl,
      fun m c _ t V ℓ σ _ _ u => ?_⟩
    simpa using hasDerivAt_const t (0 : ℂ)
  add_mem' := by
    rintro Φ Ψ ⟨h₁, h₂, h₃⟩ ⟨k₁, k₂, k₃⟩
    refine ⟨fun m c => Submodule.add_mem _ (h₁ m c) (k₁ m c),
      fun m m' j c c' h u u' a b d => ?_, fun m c hc t V ℓ σ hV hσ u => ?_⟩
    · exact congrArg₂ (· + ·) (h₂ m m' j c c' h u u' a b d) (k₂ m m' j c c' h u u' a b d)
    · exact ((h₃ m c hc t V ℓ σ hV hσ u).add (k₃ m c hc t V ℓ σ hV hσ u)).congr_deriv
        (by simp only [Pi.add_apply, LinearMap.add_apply])
  smul_mem' := by
    rintro a Φ ⟨h₁, h₂, h₃⟩
    refine ⟨fun m c => Submodule.smul_mem _ a (h₁ m c),
      fun m m' j c c' h u u' p q r => congrArg (a * ·) (h₂ m m' j c c' h u u' p q r),
      fun m c hc t V ℓ σ hV hσ u => ?_⟩
    exact ((h₃ m c hc t V ℓ σ hV hσ u).const_mul a).congr_deriv
      (by simp only [Pi.smul_apply, LinearMap.smul_apply, smul_eq_mul])

/-- Modules of equal weights are equal. -/
def moduleCast {w w' : D.Label} (h : w = w') : D.module w ≃ₗ[ℂ] D.module w' :=
  h ▸ LinearEquiv.refl ℂ _

/-- The form `Φ'` is the **push-forward** of `Φ` under a diffeomorphism `φ` of marked surfaces
which carries the weights `l` to the weights `l'`: at the image of a tensor, its factor at a
marked point moved to the image point, `Φ'` has the value of `Φ` at the tensor. -/
def IsPushforward {S' : MarkedSurface} {m : ℕ}
    (φ : MarkedSurface.Morphism.MarkedDiffeo S S') (l : S.points → D.Label)
    (l' : S'.points → D.Label)
    (hl : ∀ p : S.points, l' ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩ = l p)
    (Φ : Module.Dual ℂ (StateSpace D l m)) (Φ' : Module.Dual ℂ (StateSpace D l' m)) : Prop :=
  ∀ (u : ∀ i : PointIndex S m, D.module (pointWeight D l i))
    (u' : ∀ i : PointIndex S' m, D.module (pointWeight D l' i)),
    (∀ p, moduleCast D (hl p) (u' (Sum.inl ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩)) =
      u (Sum.inl p)) → (∀ k, u' (Sum.inr k) = u (Sum.inr k)) →
        Φ' (PiTensorProduct.tprod ℂ u') = Φ (PiTensorProduct.tprod ℂ u)

end LevelVacua

end
