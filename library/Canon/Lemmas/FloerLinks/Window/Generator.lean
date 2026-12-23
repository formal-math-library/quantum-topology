/-
Uniqueness up to homotopy of maps that are linear over an outside.
-/
import Canon.Lemmas.FloerLinks.FoamKom
import Canon.Lemmas.FloerLinks.Monochrome.Cycle
import Canon.Lemmas.FloerLinks.Window.OutsideLinear
import Canon.Lemmas.FoamCategories.Lasagna.ScalarMap

/-!
# Generators of maps linear over an outside

A pair of diagrams with an outside has a generator in a degree when every map of that degree
linear over the outside is an integer multiple of one map up to homotopy.  Homotopy equivalences
that are linear over outsides carry a generator from one pair to another, so it suffices to have
one when the insides have no crossing.  Two maps that such a generator covers are homotopic when
their values at one pigment agree and are not zero.

## Main definitions

* `FloerLinks.Window.HasGenerator`: every linear map is a multiple of one up to homotopy.

## Main results

* `FloerLinks.Window.HasGenerator.mono`, `FloerLinks.Window.HasGenerator.of_equivalence`.
* `FloerLinks.Window.HasGenerator.isHomotopic`: equal values force homotopic maps.
* `FloerLinks.Window.monochromeValue_eq_of_isHomotopic`: the value depends on the class alone.
-/

noncomputable section

open CategoryTheory GlFoam FoamCat
open FloerLinks.Monochrome

namespace FloerLinks.Window

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' E E' : DrawnDiagram} {d d' : ℤ}

/-- Every map of degree `d` linear over the outside is homotopic to an integer multiple of one
map. -/
def HasGenerator (N : ℕ) {D D' : DrawnDiagram} (O : Outside D D') (d : ℤ) : Prop :=
  ∃ C : GradedChainMap N D D' d, ∀ f : GradedChainMap N D D' d, IsOutsideLinear O f →
    ∃ u : ℤ, FoamKom.IsHomotopic f (FoamKom.compose (scalarMap N D u) C)

/-- A generator stays one when more is matched. -/
theorem HasGenerator.mono {O O' : Outside D D'} (h : HasGenerator N O' d) (hle : O' ≤ O) :
    HasGenerator N O d :=
  let ⟨C, hC⟩ := h
  ⟨C, fun f hf => hC f (hf.mono hle)⟩

/-- A map of a degree that equals `d'` is one of degree `d'`. -/
theorem exists_degree_eq (f : GradedChainMap N D D' d) (h : d = d') :
    ∃ g : GradedChainMap N D D' d', FoamKom.IsHomotopic f g ∧
      ∀ O : Outside D D', IsOutsideLinear O f → IsOutsideLinear O g := by
  subst h
  exact ⟨f, .refl f, fun _ h => h⟩

/-- The class of a multiple followed by a map is that of the map followed by the multiple. -/
theorem homMk_scalarMap_comm (u : ℤ) (f : GradedChainMap N D D' d) :
    FoamKom.homMk (X := ⟨D⟩) (Y := ⟨D⟩) (scalarMap N D u) ≫
        FoamKom.homMk (X := ⟨D⟩) (Y := ⟨D'⟩) f =
      FoamKom.homMk (X := ⟨D⟩) (Y := ⟨D'⟩) f ≫
        FoamKom.homMk (X := ⟨D'⟩) (Y := ⟨D'⟩) (scalarMap N D' u) := by
  rw [← FoamKom.homMk_compose, ← FoamKom.homMk_compose, FoamKom.homMk_eq_iff]
  refine FoamKom.isHomotopic_of_eq (add_comm _ _) fun i => ?_
  show (f.toFun i).comp (u • LinearMap.id) = (u • LinearMap.id).comp (f.toFun i)
  rw [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_id, LinearMap.id_comp]

/-- **Equivalences carry a generator.**  Maps linear over outsides with one-sided inverses up to
homotopy carry a generator over an outside contained in the composite one. -/
theorem HasGenerator.of_equivalence {O : Outside D D'} {Oe : Outside E E'} {P : Outside E D}
    {P' : Outside D' E'} {φ : GradedChainMap N E D 0} {φ' : GradedChainMap N D E 0}
    {ψ : GradedChainMap N D' E' 0} {ψ' : GradedChainMap N E' D' 0}
    (hφ : IsOutsideLinear P φ) (hψ : IsOutsideLinear P' ψ)
    (hφ' : FoamKom.homMk (X := ⟨D⟩) (Y := ⟨E⟩) φ' ≫ FoamKom.homMk (X := ⟨E⟩) (Y := ⟨D⟩) φ = 𝟙 _)
    (hψ' : FoamKom.homMk (X := ⟨D'⟩) (Y := ⟨E'⟩) ψ ≫
      FoamKom.homMk (X := ⟨E'⟩) (Y := ⟨D'⟩) ψ' = 𝟙 _)
    (hle : Oe ≤ (P.trans O).trans P') (h : HasGenerator N Oe d) : HasGenerator N O d := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC', -⟩ := exists_degree_eq (FoamKom.compose φ' (FoamKom.compose C ψ'))
    (show 0 + (d + 0) = d by ring)
  refine ⟨C', fun f hf => ?_⟩
  obtain ⟨g, hg, hlin⟩ := exists_degree_eq (FoamKom.compose (FoamKom.compose φ f) ψ)
    (show 0 + d + 0 = d by ring)
  obtain ⟨u, hu⟩ := hC g ((hlin _ ((hφ.compose hf).compose hψ)).mono hle)
  refine ⟨u, (FoamKom.homMk_eq_iff (X := ⟨D⟩) (Y := ⟨D'⟩)).1 ?_⟩
  have hg' := (FoamKom.homMk_eq_iff (X := ⟨E⟩) (Y := ⟨E'⟩)).2 (hg.trans hu)
  have hC'' := (FoamKom.homMk_eq_iff (X := ⟨D⟩) (Y := ⟨D'⟩)).2 hC'
  simp only [FoamKom.homMk_compose (X := ⟨E⟩) (Y := ⟨D'⟩) (Z := ⟨E'⟩),
    FoamKom.homMk_compose (X := ⟨E⟩) (Y := ⟨D⟩) (Z := ⟨D'⟩),
    FoamKom.homMk_compose (X := ⟨E⟩) (Y := ⟨E⟩) (Z := ⟨E'⟩)] at hg'
  rw [FoamKom.homMk_compose (X := ⟨D⟩) (Y := ⟨E⟩) (Z := ⟨D'⟩),
    FoamKom.homMk_compose (X := ⟨E⟩) (Y := ⟨E'⟩) (Z := ⟨D'⟩)] at hC''
  calc FoamKom.homMk (X := ⟨D⟩) (Y := ⟨D'⟩) f
      = (FoamKom.homMk (X := ⟨D⟩) (Y := ⟨E⟩) φ' ≫ FoamKom.homMk (X := ⟨E⟩) (Y := ⟨D⟩) φ) ≫
          FoamKom.homMk (X := ⟨D⟩) (Y := ⟨D'⟩) f ≫ (FoamKom.homMk (X := ⟨D'⟩) (Y := ⟨E'⟩) ψ ≫
            FoamKom.homMk (X := ⟨E'⟩) (Y := ⟨D'⟩) ψ') := by
        rw [hφ', hψ', Category.id_comp, Category.comp_id]
    _ = FoamKom.homMk (X := ⟨D⟩) (Y := ⟨E⟩) φ' ≫
          ((FoamKom.homMk (X := ⟨E⟩) (Y := ⟨D⟩) φ ≫ FoamKom.homMk (X := ⟨D⟩) (Y := ⟨D'⟩) f) ≫
            FoamKom.homMk (X := ⟨D'⟩) (Y := ⟨E'⟩) ψ) ≫
          FoamKom.homMk (X := ⟨E'⟩) (Y := ⟨D'⟩) ψ' := by
        simp only [Category.assoc]
    _ = (FoamKom.homMk (X := ⟨D⟩) (Y := ⟨E⟩) φ' ≫
          FoamKom.homMk (X := ⟨E⟩) (Y := ⟨E⟩) (scalarMap N E u)) ≫
          FoamKom.homMk (X := ⟨E⟩) (Y := ⟨E'⟩) C ≫ FoamKom.homMk (X := ⟨E'⟩) (Y := ⟨D'⟩) ψ' := by
        rw [hg']
        simp only [Category.assoc]
    _ = (FoamKom.homMk (X := ⟨D⟩) (Y := ⟨D⟩) (scalarMap N D u) ≫
          FoamKom.homMk (X := ⟨D⟩) (Y := ⟨E⟩) φ') ≫
          FoamKom.homMk (X := ⟨E⟩) (Y := ⟨E'⟩) C ≫ FoamKom.homMk (X := ⟨E'⟩) (Y := ⟨D'⟩) ψ' := by
        rw [homMk_scalarMap_comm]
    _ = _ := by
        rw [FoamKom.homMk_compose (X := ⟨D⟩) (Y := ⟨D⟩) (Z := ⟨D'⟩), ← hC'']
        simp only [Category.assoc]

section Value

variable (hD : D.IsUncoloured) (hD' : D'.IsUncoloured) (a : Fin N)
include hD'

/-- The value at a pigment depends only on the class up to homotopy. -/
theorem monochromeValue_eq_of_isHomotopic {f : GradedChainMap N D D' d}
    {g : GradedChainMap N D D' d'} (h : FoamKom.IsHomotopic f g) :
    monochromeValue hD a (f.toFun 0) = monochromeValue hD a (g.toFun 0) := by
  obtain ⟨-, h₀, -, -, he⟩ := h
  have h' : HomotopicInZero (g.toFun 0) (f.toFun 0) :=
    ⟨h₀ 0 (-1), h₀ 1 0, by simpa using he 0⟩
  exact (eq_of_sub_mem (monochromeFunctional_differential hD' a)
    (h'.sub_mem (extendedDifferential_monochromeCycle hD a))).symm

omit hD' in
set_option maxHeartbeats 800000 in
/-- The value of a multiple. -/
theorem monochromeValue_scalarMap_compose (u : ℤ) (C : GradedChainMap N D D' d) :
    monochromeValue hD a ((FoamKom.compose (scalarMap N D u) C).toFun 0) =
      (u : RatFunInt N) * monochromeValue hD a (C.toFun 0) := by
  have e : (FoamKom.compose (scalarMap N D u) C).toFun 0 = (u : SymPoly N ℤ) • C.toFun 0 := by
    show (C.toFun 0).comp (u • LinearMap.id) = _
    rw [LinearMap.comp_smul, LinearMap.comp_id, Int.cast_smul_eq_zsmul]
  unfold monochromeValue
  rw [e, show extendedMap (RatFunInt N) ((u : SymPoly N ℤ) • C.toFun 0) (monochromeCycle hD a) =
    algebraMap (SymPoly N ℤ) (RatFunInt N) u •
      extendedMap (RatFunInt N) (C.toFun 0) (monochromeCycle hD a) from
    baseChange_smul_apply (RatFunInt N) (C.toFun 0) (u : SymPoly N ℤ) (monochromeCycle hD a),
    map_smul, smul_eq_mul, map_intCast]

/-- **Equal values force homotopic maps.** -/
theorem HasGenerator.isHomotopic {O : Outside D D'} (h : HasGenerator N O d)
    {f g : GradedChainMap N D D' d} (hf : IsOutsideLinear O f) (hg : IsOutsideLinear O g)
    (hv : monochromeValue hD a (f.toFun 0) = monochromeValue hD a (g.toFun 0))
    (hne : monochromeValue hD a (g.toFun 0) ≠ 0) : FoamKom.IsHomotopic f g := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨u, hu⟩ := hC f hf
  obtain ⟨v, hv'⟩ := hC g hg
  rw [monochromeValue_eq_of_isHomotopic hD hD' a hu,
    monochromeValue_eq_of_isHomotopic hD hD' a hv', monochromeValue_scalarMap_compose,
    monochromeValue_scalarMap_compose] at hv
  rw [monochromeValue_eq_of_isHomotopic hD hD' a hv', monochromeValue_scalarMap_compose] at hne
  have huv : u = v := by
    have h1 := mul_right_cancel₀ (right_ne_zero_of_mul hne) hv
    rw [← map_intCast (algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)) u,
      ← map_intCast (algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)) v] at h1
    exact Int.cast_injective (IsFractionRing.injective (MvPolynomial (Fin N) ℤ) (RatFunInt N) h1)
  exact hu.trans (huv ▸ hv'.symm)

end Value

end FloerLinks.Window

end
