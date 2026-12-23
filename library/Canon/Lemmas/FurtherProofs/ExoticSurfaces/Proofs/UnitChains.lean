/-
Products with chains of the empty record.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Split.EmptyRecord
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.RecordValues

/-!
# The empty record is a unit

The product of a chain of the empty record with a chain of a record beside it is a multiple of that
chain.

## Main results

* `FurtherProofs.ExoticSurfaces.exists_pairing_unionEmpty_eq`.
-/

noncomputable section

open CategoryTheory BarNatan Lasagna
open scoped Manifold
open TopologicalFour.BallSurfaces

namespace FurtherProofs.ExoticSurfaces

variable {so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)}

/-- The product of a chain of the empty record with another chain is a multiple of this chain. -/
theorem exists_pairing_unionEmpty_eq {X Y : OrientedTangleDiagram []} (hn : X.numCrossings = 0)
    (hl : X.arcs.loops = 0) (hr : X.regions = 1) (b : (X.chainsOver ℤ (so X)).X 0) :
    ∃ n : ℤ, (n = 0 → b = 0) ∧ ∀ (q : ℤ) (hq : 0 + q = q) (y : (Y.chainsOver ℤ (so Y)).X q),
      (OrientedTangleDiagram.unionEmpty Y hn hl hr).pairing ℤ (so X) (so Y) (so Y) 0 q q hq b y =
        n • y := by
  have hE : IsEmpty (Fin X.numCrossings) := by rw [hn]; infer_instance
  have hneg : X.numNegative = 0 :=
    Nat.eq_zero_of_le_zero ((Finset.card_le_univ _).trans (by simp [hn]))
  let s₀ : X.LayerState 0 := ⟨fun _ => false, by
    rw [hneg, cubeHeight, Finset.eq_empty_of_isEmpty (Finset.filter _ _)]; rfl⟩
  let a₀ : X.EnhancedLayer 0 := ⟨s₀, ∅⟩
  have ha : ∀ a : X.EnhancedLayer 0, a = a₀ := by
    rintro ⟨s, S⟩
    obtain rfl : s = s₀ := Subtype.ext (funext fun c => hE.elim c)
    have := OrientedTangleDiagram.Union.isEmpty_loop_of_empty hn hl s₀.1
    rw [Finset.eq_empty_of_isEmpty S]
  set B := OrientedTangleDiagram.stateBasis ℤ (so X) 0
  have hb : b = B.repr b a₀ • B a₀ := B.repr.injective (Finsupp.ext fun a => by
    rw [ha a, map_zsmul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one])
  refine ⟨B.repr b a₀, fun h => by rw [hb, h, zero_smul], fun q hq y => ?_⟩
  have hcross : (OrientedTangleDiagram.unionEmpty Y hn hl hr).crossingOfEmpty hn = Equiv.refl _ :=
    Equiv.ext fun _ => rfl
  have hloop : (OrientedTangleDiagram.unionEmpty Y hn hl hr).loopOfEmpty hl = Equiv.refl _ :=
    Equiv.ext fun _ => rfl
  have h := (OrientedTangleDiagram.unionEmpty Y hn hl hr).pairing_of_empty ℤ (so X) (so Y) (so Y)
    hn hl a₀ q hq y
  have hid : ∀ f, f = 𝟙 ((toKob 0).obj (khovanovBracket Y Fin.instLinearOrder (so Y))) →
      ((OrientedTangleDiagram.mapOver ℤ (so Y) (so Y) f).f q).hom y = y := by
    rintro _ rfl
    have h := ((Mat_.lift (khovanovTQFTOver ℤ ⋙ GradedModuleCatB.forget)).mapHomologicalComplex
      (ComplexShape.up ℤ)).map_id ((toKob 0).obj (khovanovBracket Y Fin.instLinearOrder (so Y))).obj
    exact congrArg (fun f => (f.f q).hom y) h
  rw [OrientedTangleDiagram.orientedSign_unionEmpty, Int.cast_smul_eq_zsmul, one_zsmul,
    hid _ (OrientedTangleDiagram.bracketMap_relabelEntry_refl _ _ hcross _ hloop _)] at h
  let P := AddMonoidHom.mk' (fun b => (OrientedTangleDiagram.unionEmpty Y hn hl hr).pairing ℤ
    (so X) (so Y) (so Y) 0 q q hq b y) fun b c => LinearMap.congr_fun (map_add _ b c) y
  exact (congrArg P hb).trans ((map_zsmul P _ _).trans (congrArg (B.repr b a₀ • ·) h))

end FurtherProofs.ExoticSurfaces

end
