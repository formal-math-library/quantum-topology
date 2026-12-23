/-
Filtered chain homotopy equivalences of knot complexes.
-/
import Canon.FloerAnalysis.FilteredHomotopy
import Canon.Lemmas.FloerAnalysis.MINUS.FilteredLaws
import Canon.Lemmas.KnotFloer.SurgeryFormula.RegionMaps

/-!
# Equivalences of knot complexes

Two knot complexes are equivalent when filtered chain maps over `F₂[U]` of degree zero go both
ways and their composites are homotopic to the identities by filtered maps of degree one.  Two
knot complexes that are filtered chain homotopy equivalent to one filtered complex are equivalent,
and an equivalence gives homotopy equivalences of the quotient complexes of every region closed
upwards.

## Main results

* `SurgeryFormula.KnotEquivalence`: the data.
* `SurgeryFormula.nonempty_knotEquivalence`: from equivalences to one filtered complex.
* `SurgeryFormula.KnotEquivalence.isRegionHomotopy`: the homotopies on regions.
-/

noncomputable section

open HeegaardFloer

namespace KnotFloer.SurgeryFormula

open Finsupp

variable {G G' : Type*}

/-- A filtered chain homotopy equivalence of knot complexes, with its homotopies. -/
structure KnotEquivalence (C : KnotComplex G) (C' : KnotComplex G') where
  /-- The map. -/
  toMap : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)] (G'
      →₀ MvPolynomial (Fin 1) (ZMod 2))
  /-- The map back. -/
  invMap : (G' →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)] (G
      →₀ MvPolynomial (Fin 1) (ZMod 2))
  /-- The homotopy on the source. -/
  homotopy : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)] (G
      →₀ MvPolynomial (Fin 1) (ZMod 2))
  /-- The homotopy on the target. -/
  homotopy' : (G' →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)] (G'
      →₀ MvPolynomial (Fin 1) (ZMod 2))
  /-- The map is filtered of degree zero. -/
  isFilteredMap_toMap : IsFilteredMap C C' 0 toMap
  /-- The map back is filtered of degree zero. -/
  isFilteredMap_invMap : IsFilteredMap C' C 0 invMap
  /-- The homotopy on the source is filtered of degree one. -/
  isFilteredMap_homotopy : IsFilteredMap C C 1 homotopy
  /-- The homotopy on the target is filtered of degree one. -/
  isFilteredMap_homotopy' : IsFilteredMap C' C' 1 homotopy'
  /-- The map is a chain map. -/
  toMap_comm : toMap ∘ₗ C.differential = C'.differential ∘ₗ toMap
  /-- The map back is a chain map. -/
  invMap_comm : invMap ∘ₗ C'.differential = C.differential ∘ₗ invMap
  /-- The composite on the source is homotopic to the identity. -/
  invMap_comp_toMap :
    invMap ∘ₗ toMap + LinearMap.id = homotopy ∘ₗ C.differential + C.differential ∘ₗ homotopy
  /-- The composite on the target is homotopic to the identity. -/
  toMap_comp_invMap :
    toMap ∘ₗ invMap + LinearMap.id = homotopy' ∘ₗ C'.differential + C'.differential ∘ₗ homotopy'

namespace KnotEquivalence

variable {C : KnotComplex G} {C' : KnotComplex G'}

/-- The equivalence read backwards. -/
def symm (E : KnotEquivalence C C') : KnotEquivalence C' C where
  toMap := E.invMap
  invMap := E.toMap
  homotopy := E.homotopy'
  homotopy' := E.homotopy
  isFilteredMap_toMap := E.isFilteredMap_invMap
  isFilteredMap_invMap := E.isFilteredMap_toMap
  isFilteredMap_homotopy := E.isFilteredMap_homotopy'
  isFilteredMap_homotopy' := E.isFilteredMap_homotopy
  toMap_comm := E.invMap_comm
  invMap_comm := E.toMap_comm
  invMap_comp_toMap := E.toMap_comp_invMap
  toMap_comp_invMap := E.invMap_comp_toMap

variable (E : KnotEquivalence C C') {S : Set (ℤ × ℤ)}

/-- The map of a region closed upwards is a chain map. -/
theorem isRegionMap (hS : IsUpperSet S) :
    IsRegionMap (region C S hS.ordConnected) (region C' S hS.ordConnected) 0
      (onRegion C C' S E.toMap) :=
  E.isFilteredMap_toMap.isRegionMap E.toMap_comm hS

/-- On a region closed upwards the composite is homotopic to the identity. -/
theorem isRegionHomotopy (hS : IsUpperSet S) :
    IsRegionHomotopy (region C S hS.ordConnected) (region C S hS.ordConnected) 0
      (onRegion C' C S E.invMap ∘ₗ onRegion C C' S E.toMap) LinearMap.id
      (onRegion C C S E.homotopy) := by
  rw [E.isFilteredMap_invMap.onRegion_comp _ hS]
  exact E.isFilteredMap_homotopy.isRegionHomotopy E.invMap_comp_toMap hS

end KnotEquivalence

section Constructor

variable {C : KnotComplex G} {C' : KnotComplex G'}

/-- A map over `F₂[U]` that shifts the Maslov pieces by `c` and keeps the Alexander levels is
filtered of degree `c`. -/
theorem isFilteredMap_of_pieces {c : ℤ} {f : (G →₀ MvPolynomial (Fin 1) (ZMod 2))
    →ₗ[MvPolynomial (Fin 1) (ZMod 2)] (G' →₀ MvPolynomial (Fin 1) (ZMod 2))}
    (h₁ : ∀ e, ∀ a ∈ maslovPiece C.maslov e, f a ∈ maslovPiece C'.maslov (e + c))
    (h₂ : ∀ s, ∀ a ∈ alexanderLevel (id : Fin 1 → Fin 1) (fun x _ => (C.alexander x : ℚ)) s,
      f a ∈ alexanderLevel (id : Fin 1 → Fin 1) (fun x _ => (C'.alexander x : ℚ)) s) :
    IsFilteredMap C C' c f := by
  intro x y m hm
  have hx : (single x 1 : G →₀ MvPolynomial (Fin 1) (ZMod 2)) ∈ maslovPiece C.maslov (C.maslov x) :=
    AddSubgroup.subset_closure ⟨x, 0, by simp, by simp⟩
  have hx' : (single x 1 : G →₀ MvPolynomial (Fin 1) (ZMod 2)) ∈ alexanderLevel (id : Fin 1 → Fin 1)
      (fun x _ => (C.alexander x : ℚ)) (fun _ => (C.alexander x : ℚ)) :=
    Submodule.subset_span ⟨x, 0, fun j => by simp, by simp⟩
  have hM := FloerAnalysis.MinusLaws.mem_maslovPiece_iff.1 (h₁ _ _ hx) y m hm
  have hA := FloerAnalysis.MinusLaws.mem_alexanderLevel_iff.1 (h₂ _ _ hx') y m hm 0
  refine ⟨by simpa using hM, ?_⟩
  rw [show (Finset.univ.filter fun i : Fin 1 => id i = 0) = {0} by decide,
    Finset.sum_singleton] at hA
  exact_mod_cast hA

/-- Two homotopy equivalences with a common target compose to one. -/
theorem homotopy_comp_of_common_target {A X : Type*} [AddCommGroup A] [Module (MvPolynomial
    (Fin 1) (ZMod 2)) A]
    [AddCommGroup X] [Module (MvPolynomial (Fin 1) (ZMod 2)) X]
    {φ : A →ₗ[MvPolynomial (Fin 1) (ZMod 2)] X} {ψ : X →ₗ[MvPolynomial (Fin 1) (ZMod 2)] A}
        {d H : A →ₗ[MvPolynomial (Fin 1) (ZMod 2)] A} {dX K P : X →ₗ[MvPolynomial (Fin 1)
        (ZMod 2)] X}
    (c1 : φ ∘ₗ d = dX ∘ₗ φ) (c2 : ψ ∘ₗ dX = d ∘ₗ ψ) (e1 : d ∘ₗ H + H ∘ₗ d = ψ ∘ₗ φ - LinearMap.id)
    (e2 : dX ∘ₗ K + K ∘ₗ dX = P - LinearMap.id) :
    ψ ∘ₗ P ∘ₗ φ + LinearMap.id =
      (H + ψ ∘ₗ K ∘ₗ φ) ∘ₗ d + d ∘ₗ (H + ψ ∘ₗ K ∘ₗ φ) := by
  refine LinearMap.ext fun a => ?_
  have two : a + a = 0 := by
    rw [← two_smul (MvPolynomial (Fin 1) (ZMod 2)) a, show (2 : MvPolynomial (Fin 1)
        (ZMod 2)) = 0 from CharTwo.two_eq_zero, zero_smul]
  have hP : P (φ a) = φ a + dX (K (φ a)) + K (dX (φ a)) := by
    rw [add_assoc, ← sub_eq_iff_eq_add']
    exact (LinearMap.congr_fun e2 (φ a)).symm
  have h1 : ψ (φ a) = a + d (H a) + H (d a) := by
    rw [add_assoc, ← sub_eq_iff_eq_add']
    exact (LinearMap.congr_fun e1 a).symm
  have hd : φ (d a) = dX (φ a) := LinearMap.congr_fun c1 a
  have hψ : ψ (dX (K (φ a))) = d (ψ (K (φ a))) := LinearMap.congr_fun c2 _
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, map_add, hd, ← hψ]
  rw [hP, map_add, map_add, h1]
  linear_combination (norm := module) two

/-- Knot complexes filtered chain homotopy equivalent to one filtered complex are equivalent. -/
theorem nonempty_knotEquivalence {X : Type*} [AddCommGroup X] [Module (MvPolynomial (Fin 1)
    (ZMod 2)) X]
    {g g' : Fin 1 → Fin 1 → ℚ} {gradeX : ℤ → AddSubgroup X}
    {levelX : (Fin 1 → ℚ) → Submodule (MvPolynomial (Fin 1) (ZMod 2)) X} {dX : X →ₗ[MvPolynomial
        (Fin 1) (ZMod 2)] X}
    (h : FloerAnalysis.FilteredHomotopyEquivalent g (maslovPiece C.maslov)
      (alexanderLevel id fun x _ => (C.alexander x : ℚ)) C.differential gradeX levelX dX)
    (h' : FloerAnalysis.FilteredHomotopyEquivalent g' (maslovPiece C'.maslov)
      (alexanderLevel id fun x _ => (C'.alexander x : ℚ)) C'.differential gradeX levelX dX) :
    Nonempty (KnotEquivalence C C') := by
  obtain ⟨-, -, φ, ψ, H, K, f1, g1, u1, v1, f2, g2, u2, v2, c1, c2, e1, e2⟩ := h
  obtain ⟨-, -, φ', ψ', H', K', f1', g1', u1', v1', f2', g2', u2', v2', c1', c2', e1', e2'⟩ := h'
  refine ⟨{
    toMap := ψ' ∘ₗ φ
    invMap := ψ ∘ₗ φ'
    homotopy := H + ψ ∘ₗ K' ∘ₗ φ
    homotopy' := H' + ψ' ∘ₗ K ∘ₗ φ'
    isFilteredMap_toMap := isFilteredMap_of_pieces
      (fun e a ha => by rw [add_zero]; exact g1' _ _ (f1 _ _ ha))
      fun s a ha => g2' _ _ (f2 _ _ ha)
    isFilteredMap_invMap := isFilteredMap_of_pieces
      (fun e a ha => by rw [add_zero]; exact g1 _ _ (f1' _ _ ha))
      fun s a ha => g2 _ _ (f2' _ _ ha)
    isFilteredMap_homotopy := isFilteredMap_of_pieces
      (fun e a ha => add_mem (u1 _ _ ha) (g1 _ _ (v1' _ _ (f1 _ _ ha))))
      fun s a ha => add_mem (u2 _ _ ha) (g2 _ _ (v2' _ _ (f2 _ _ ha)))
    isFilteredMap_homotopy' := isFilteredMap_of_pieces
      (fun e a ha => add_mem (u1' _ _ ha) (g1' _ _ (v1 _ _ (f1' _ _ ha))))
      fun s a ha => add_mem (u2' _ _ ha) (g2' _ _ (v2 _ _ (f2' _ _ ha)))
    toMap_comm := by
      rw [LinearMap.comp_assoc, c1, ← LinearMap.comp_assoc, c2', LinearMap.comp_assoc]
    invMap_comm := by
      rw [LinearMap.comp_assoc, c1', ← LinearMap.comp_assoc, c2, LinearMap.comp_assoc]
    invMap_comp_toMap := by
      simpa only [LinearMap.comp_assoc] using homotopy_comp_of_common_target c1 c2 e1 e2'
    toMap_comp_invMap := by
      simpa only [LinearMap.comp_assoc] using homotopy_comp_of_common_target c1' c2' e1' e2 }⟩

end Constructor

end KnotFloer.SurgeryFormula

end
