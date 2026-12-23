import Canon.Lemmas.FurtherTheory.StolzTeichner.CollarClifford
import Canon.Lemmas.FurtherTheory.StolzTeichner.EmptyCollar
import Canon.Lemmas.FurtherTheory.StolzTeichner.FreeLine

/-!
# The Clifford algebra of an empty collar

An empty collar has no spinors, so that its Clifford algebra consists of the multiples of its unit.

## Main results

* `FurtherTheory.Collar.isCliffordAlgebra_of_isEmpty`: the functions are the Clifford algebra.
* `FurtherTheory.Collar.IsCliffordAlgebra.isFreeOn`: every Clifford algebra is free on its unit.
-/

open TopologicalSpace

noncomputable section

universe u

namespace FurtherTheory.Collar

open CSManifold ModuleSheaf

variable {S : CSManifold.{u}} {Y : Collar S} [hY : IsEmpty Y.core.space]

include hY

theorem IsPairing.eq_zero {a b : Y.core.oddFunctions ⊤} {w : ℂ} (h : Y.IsPairing a b w) :
    w = 0 := by
  obtain ⟨-, k, ℓ, γ, F, -, -, -, rfl⟩ := h
  have : IsEmpty (Fin k) := ⟨fun i => hY.elim (γ i 0)⟩
  exact Finset.sum_of_isEmpty _

/-- The functions on the parameter space are the Clifford algebra of an empty collar. -/
theorem isCliffordAlgebra_of_isEmpty (hS : S.IsPoint) :
    Y.IsCliffordAlgebra (mulBilinear S) (1 : S.functions ⊤) 0 := by
  refine ⟨hS, ⟨mul_assoc (G := S.functions ⊤), fun x => ⟨one_mul (M := S.functions ⊤) x,
    mul_one (M := S.functions ⊤) x⟩, ?_, fun a => ?_, fun a b w hw => ?_⟩, fun {W} m' e' j' h => ?_⟩
  · exact @continuous_const _ _ ((Y.core.functionsTopology ⊤).induced Subtype.val) _ 0
  · exact (map_zero _).trans neg_zero.symm
  · obtain rfl := hw.eq_zero
    exact (congrArg₂ (· + ·) (zero_mul (M₀ := S.functions ⊤) 0)
      (zero_mul (M₀ := S.functions ⊤) 0)).trans ((add_zero _).trans
        (zero_smul ℂ (A := (functionsSheaf S).sections ⊤) _).symm)
  · have he := Bilinear.parity_one h.2.1
    have h₁ := smulHom_one W e' he
    have hL (x : S.functions ⊤) : (smulHom W e' he).app ⊤ x = x • e' :=
      congrArg (x • ·) (W.restrict_refl ⊤ e')
    refine ⟨smulHom W e' he, ⟨h₁, fun x y => ?_, fun a => ?_⟩,
      fun L hL' => hom_ext (hL'.1.trans h₁.symm)⟩
    · exact (hL _).trans ((mul_smul (α := S.functions ⊤) x y e').trans
        ((congrArg₂ (m'.app ⊤ · ·) (hL x) (hL y)).trans ((m'.app_smul_left ⊤ x e' _).trans
          (congrArg _ (h.2.1 _).1))).symm)
    · obtain rfl : a = 0 := Subtype.ext (Subsingleton.elim _ _)
      exact (map_zero _).trans (map_zero j').symm

variable {V : ModuleSheaf S} {m : Bilinear V V V} {e : V.sections ⊤}
  {j : Y.core.oddFunctions ⊤ →ₗ[ℂ] V.sections ⊤}

/-- The Clifford algebra of an empty collar is free on its unit. -/
theorem IsCliffordAlgebra.isFreeOn (h : Y.IsCliffordAlgebra m e j) : V.IsFreeOn e := by
  obtain ⟨-, hO, hU⟩ := isCliffordAlgebra_of_isEmpty (Y := Y) h.1
  obtain ⟨L, ⟨h₁, h₂, h₃⟩, -⟩ := h.2.2 _ _ _ hO
  obtain ⟨M, ⟨h₁', h₂', h₃'⟩, -⟩ := hU m e j h.2.1
  rw [← h₁']
  refine (isFreeOn_functionsSheaf S).of_comp_eq (L := L) ?_ ?_
  · refine (h.2.2 m e j h.2.1).unique ⟨?_, fun x y => ?_, fun a => ?_⟩
      ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩
    · exact (congrArg (M.app ⊤) h₁).trans h₁'
    · exact (congrArg (M.app ⊤) (h₂ x y)).trans (h₂' _ _)
    · exact (congrArg (M.app ⊤) (h₃ a)).trans (h₃' a)
  · exact hom_ext ((congrArg (L.app ⊤) h₁').trans h₁)

theorem IsCliffordAlgebra.exists_smul_unit (h : Y.IsCliffordAlgebra m e j) (a : V.sections ⊤) :
    ∃ c : S.functions ⊤, c • e = a := by
  let := S.functionsTopology ⊤
  obtain ⟨c, hc⟩ := (h.isFreeOn ⊤).surjective a
  exact ⟨c, (congrArg (c • ·) (V.restrict_refl ⊤ _)).symm.trans hc⟩

end FurtherTheory.Collar
