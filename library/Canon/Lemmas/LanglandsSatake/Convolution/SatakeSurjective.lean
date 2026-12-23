import Canon.Lemmas.LanglandsSatake.Convolution.LiftLinear
import Canon.Lemmas.LanglandsSatake.Convolution.SatakeWindows

/-!
# The windows from zero are filled by the Satake category

Every module of the window `(0, n)` is the member at level `n` of an object of the Satake category
of level `n`, and the lifts of the windows out of order vanish.

## Main results

* `LanglandsSatake.exists_satakeMember_iso`: the windows `(0, n)` are filled.
* `LanglandsSatake.isZero_moduleWindowLift`: lifts of windows out of order are zero.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsStatement.MatrixRealisation

namespace LanglandsSatake

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

/-- The windows contain zero. -/
instance containsZero_windowModules (a b : ℕ) : (windowModules ρ P a b).ContainsZero where
  exists_zero := open ZeroObject in ⟨0, isZero_zero _, windowModules_of_isZero (isZero_zero _)⟩

/-- The windows out of order have only zero objects, so zero lifts. -/
theorem isZero_moduleWindowLift {a b : ℕ} (hab : ¬a ≤ b)
    (Y : (windowModules ρ P a b).FullSubcategory) :
    IsZero ((moduleWindowLift ρ P a b).obj Y) :=
  (graphLift ρ a b).map_isZero (Y.property.2.2.resolve_left hab)

variable [ConnectedSpace (PrimeSpectrum H)]

/-- **Every module of the window `(0, n)` is the member of an object of level `n`.** -/
theorem exists_satakeMember_iso (hG : HopfAlgebra.IsReductive k H) (n : ℕ)
    (Y : (windowModules ρ P 0 n).FullSubcategory) :
    ∃ (A : ρ.SatakeCategory P) (hA : satakeLevel ρ P A ≤ n - 0),
      Nonempty ((satakeMember ρ P 0 n).obj ⟨A, hA⟩ ≅ Y) := by
  obtain ⟨A, ⟨e⟩, hstart, hsat⟩ := exists_satakeCategory_of_module ρ hG Y.property.1
  have hlev : HasSatakeLevel ρ P A n := by
    refine ⟨hstart, fun b hb => ⟨hsat b hb, ?_⟩⟩
    induction b, hb using Nat.le_induction with
    | base => exact VanishesOffLevel.of_iso e.symm Y.property.2.1
    | succ b hb ih => exact ih.push.of_iso (A.obj.iso b (hstart.trans hb))
  refine ⟨A, Nat.sInf_le hlev, ?_⟩
  rw [satakeMember_eq ρ P (Nat.zero_le n)]
  exact ⟨(windowModules ρ P 0 n).isoMk e⟩

end LanglandsSatake

end
