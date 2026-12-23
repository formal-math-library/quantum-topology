/-
Retracts of foams as retracts of the bimodules of webs.
-/
import Canon.Lemmas.FoamCategories.Comparison.GradedBimodules
import Canon.Lemmas.FoamCategories.Comparison.LiftFunctor
import Canon.Lemmas.FoamCategories.Invariance.FoamRetracts

/-!
# Retracts of bimodules of webs

Foams equal modulo the relations give one map of bimodules.  So a foam in the middle of a composite
with a non-zero map of bimodules has a non-zero map.

* `FoamCat.foamQuotMap_congr`: equal foams give one map.
* `FoamCat.foamQuotMap_ne_zero_of_mul`: the middle of a foam with a non-zero map has one.
-/

noncomputable section

namespace FoamCat

open MvPolynomial PresentedBicategory SymModel Koszul

variable {n : ℕ} {w w' : List WebStep} {l l' : List ℕ}
  (h : wordAct (webAct n) w (some l) = some l') (h' : wordAct (webAct n) w' (some l) = some l')
  {k : Type} [Field k] [CharZero k] {K : Type*} [Field K] [Algebra k K] {x : Fin n → K}
  {hx : AlgebraicIndependent k x} {hl : l.sum ≤ n} {N : ℕ}

/-- **Equal foams give one map.** -/
theorem foamQuotMap_congr {m m' : FoamCell k}
    {hm : m ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) w w'}
    {hm' : m' ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) w w'}
    (e : FoamEq k n (some l) w w' m m') :
    foamQuotMap h h' hx hl N m hm = foamQuotMap h h' hx hl N m' hm' := by
  have hd := sub_mem hm hm'
  have := foamQuotMap_add h h' (hx := hx) (hl := hl) N (hm := hd) (hm' := hm')
    (by rw [sub_add_cancel]; exact hm)
  rw [foamQuotMap_eq_zero h h' N (hm := hd) e, zero_add] at this
  simpa only [sub_add_cancel] using this

/-- **The middle of a foam with a non-zero map has a non-zero map.** -/
theorem foamQuotMap_ne_zero_of_mul
    {w₀ w₁ w₂ w₃ : List WebStep} (h₀ : wordAct (webAct n) w₀ (some l) = some l')
    (h₁ : wordAct (webAct n) w₁ (some l) = some l') (h₂ : wordAct (webAct n) w₂ (some l) = some l')
    (h₃ : wordAct (webAct n) w₃ (some l) = some l') {v f u r : FoamCell k}
    (hv : v ∈ foamCells k n (some l) w₀ w₁) (hf : f ∈ foamCells k n (some l) w₁ w₂)
    (hu : u ∈ foamCells k n (some l) w₂ w₃) (hr : r ∈ foamCells k n (some l) w₀ w₃)
    (e : FoamEq k n (some l) w₀ w₃ (v * f * u) r) (hne : foamQuotMap h₀ h₃ hx hl N r hr ≠ 0) :
    foamQuotMap h₁ h₂ hx hl N f hf ≠ 0 := fun h0 => hne <| by
  rw [← foamQuotMap_congr h₀ h₃ e (hm := mul_mem_cells (mul_mem_cells hv hf) hu),
    foamQuotMap_mul h₀ h₂ h₃ N (hm := mul_mem_cells hv hf) (hm' := hu),
    foamQuotMap_mul h₀ h₁ h₂ N (hm := hv) (hm' := hf), h0, LinearMap.zero_comp,
    LinearMap.comp_zero]

end FoamCat

end
