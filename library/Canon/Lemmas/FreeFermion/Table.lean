import Canon.Lemmas.FreeFermion.PointValues
import Canon.Lemmas.FreeFermion.Suspension
import Mathlib.Data.ZMod.Defs

/-!
# The classes by degree and the momentum cube

The ten classes indexed by their degree in `ZMod 8` or `ZMod 2`, the shift of the degree by one
for data with one generator more, the values at a point by degree, and the cube `[-1, 1]^d` of
momenta with its symmetry.

## Main definitions

* `FreeFermion.realClass`, `FreeFermion.complexClass`: symmetry data by degree.
* `FreeFermion.realShift`, `FreeFermion.complexShift`: one generator more lowers the degree by one.
* `FreeFermion.CubePhases`: phases on the cube relative to its boundary.
-/

namespace FreeFermion

open Matrix

variable {G : Symm} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']

/-- The data of the eight real classes by degree. -/
abbrev realClass : ZMod 8 → Symm
  | ⟨0, _⟩ => timeSymm 1
  | ⟨1, _⟩ => bothSymm 1 1
  | ⟨2, _⟩ => chargeSymm 1
  | ⟨3, _⟩ => bothSymm (-1) 1
  | ⟨4, _⟩ => timeSymm (-1)
  | ⟨5, _⟩ => bothSymm (-1) (-1)
  | ⟨6, _⟩ => chargeSymm (-1)
  | ⟨7, _⟩ => bothSymm 1 (-1)

/-- The data of the two complex classes by degree. -/
abbrev complexClass : ZMod 2 → Symm
  | ⟨0, _⟩ => noSymm
  | ⟨1, _⟩ => chiralSymm

/-- Equal data have the same phases. -/
noncomputable def congrSymm {G' : Symm} (h : G = G') (τ : C(X, X)) (Y : Set X) :
    Phases G (momAct G τ) Y ≃+ Phases G' (momAct G' τ) Y :=
  h ▸ AddEquiv.refl _

/-- A generator more lowers the degree of a real class by one. -/
noncomputable def realShift {τ : C(X, X)} (hτ : ∀ x, τ (τ x) = x) (Y : Set X) :
    ∀ s : ZMod 8, Phases ((realClass s).ext (realClass s).phi) (momAct _ τ) Y ≃+
      Phases (realClass (s - 1)) (momAct _ τ) Y
  | ⟨0, _⟩ => (shiftTime hτ 1).trans (congrSymm rfl τ Y)
  | ⟨1, _⟩ => (shiftBothEq hτ 1).trans (congrSymm rfl τ Y)
  | ⟨2, _⟩ => (shiftCharge hτ 1).trans (congrSymm rfl τ Y)
  | ⟨3, _⟩ => (shiftBothNeg hτ 1).trans (congrSymm rfl τ Y)
  | ⟨4, _⟩ => (shiftTime hτ (-1)).trans (congrSymm rfl τ Y)
  | ⟨5, _⟩ => (shiftBothEq hτ (-1)).trans (congrSymm rfl τ Y)
  | ⟨6, _⟩ => (shiftCharge hτ (-1)).trans (congrSymm rfl τ Y)
  | ⟨7, _⟩ => ((congrSymm (congrArg (fun G : Symm => G.ext G.phi)
      (show bothSymm 1 (-1) = bothSymm (-(-1)) (-1) by rfl)) τ Y).trans
      (shiftBothNeg hτ (-1))).trans (congrSymm rfl τ Y)

/-- A generator more exchanges the two complex classes. -/
noncomputable def complexShift (τ : C(X, X)) (Y : Set X) :
    ∀ s : ZMod 2, Phases ((complexClass s).ext (complexClass s).phi) (momAct _ τ) Y ≃+
      Phases (complexClass (s - 1)) (momAct _ τ) Y
  | ⟨0, _⟩ => shiftNo τ
  | ⟨1, _⟩ => shiftChiral τ

/-- The phases of the real classes at a point. -/
theorem pointPhases_realClass (s : ZMod 8) :
    ((s = 0 ∨ s = 4) → Nonempty (PointPhases (realClass s) ≃+ ℤ)) ∧
    ((s = 1 ∨ s = 2) → Nonempty (PointPhases (realClass s) ≃+ ZMod 2)) ∧
    ((s = 3 ∨ s = 5 ∨ s = 6 ∨ s = 7) → Subsingleton (PointPhases (realClass s))) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (rfl | rfl)
    exacts [pointPhases_timeSymm 1, pointPhases_timeSymm (-1)]
  · rintro (rfl | rfl)
    exacts [pointPhases_bothSymm_one, pointPhases_chargeSymm_one]
  · rintro (rfl | rfl | rfl | rfl)
    exacts [subsingleton_pointPhases_bothSymm_opposite (-1),
      subsingleton_pointPhases_bothSymm_neg_one, subsingleton_pointPhases_chargeSymm_neg_one,
      subsingleton_pointPhases_bothSymm_opposite 1]

/-- The phases of the complex classes at a point. -/
theorem pointPhases_complexClass (s : ZMod 2) :
    (s = 0 → Nonempty (PointPhases (complexClass s) ≃+ ℤ)) ∧
    (s = 1 → Subsingleton (PointPhases (complexClass s))) := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact pointPhases_noSymm
  · rintro rfl; exact subsingleton_pointPhases_chiralSymm

/-- An equivariant homeomorphism of pairs gives an isomorphism of phases. -/
noncomputable def Phases.mapEquiv {τ : G.ι → C(X, X)} {τ' : G.ι → C(X', X')} {Y : Set X}
    {Y' : Set X'} (f : C(X', X)) (f' : C(X, X')) (hf : Data.IsMap τ' Y' τ Y f)
    (hf' : Data.IsMap τ Y τ' Y' f') (left : ∀ x, f (f' x) = x) (right : ∀ x, f' (f x) = x) :
    Phases G τ Y ≃+ Phases G τ' Y' :=
  AddMonoidHom.toAddEquiv (Phases.map f hf) (Phases.map f' hf')
    (Phases.hom_ext fun d => by
      rw [AddMonoidHom.comp_apply, Phases.map_cls, Phases.map_cls, AddMonoidHom.id_apply]
      congr 1
      simp [Data.comap, left])
    (Phases.hom_ext fun d => by
      rw [AddMonoidHom.comp_apply, Phases.map_cls, Phases.map_cls, AddMonoidHom.id_apply]
      congr 1
      simp [Data.comap, right])

/-! ### The cube -/

/-- The cube of momenta. -/
abbrev Cube (d : ℕ) : Type := Fin d → SI

/-- The reversal of momenta on the cube. -/
noncomputable def cubeNeg (d : ℕ) : C(Cube d, Cube d) :=
  ⟨fun x i => siAct (-1) (x i),
    continuous_pi fun i => (siAct (-1)).continuous.comp (continuous_apply i)⟩

/-- The boundary of the cube. -/
def cubeBoundary (d : ℕ) : Set (Cube d) := {x | ∃ i, |(x i : ℝ)| = 1}

/-- The phases of the data `G` on the cube of momenta relative to its boundary. -/
abbrev CubePhases (G : Symm) (d : ℕ) : Type :=
  Phases G (momAct G (cubeNeg d)) (cubeBoundary d)

end FreeFermion
