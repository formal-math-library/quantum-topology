/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CellGenerator
import Canon.Lemmas.KTheory.FHT.TorusPart
import Canon.Lemmas.KTheory.FHT.ValueWeights
import Canon.Lemmas.KTheory.Banach.SymbolTransfer
import Canon.Lemmas.KTheory.Spinors.ThomTorus

/-!
# The combination of multiples of the generator given by the spinors and a representation

A class of the coordinate space whose functions are the exterior product of the symbol of the
spinors on the fixed space, in any linear coordinates, with a representation divided by a
character of weight `μ` is a combination of multiples of the generator by characters.  Times the
weight `μ` the combination has, with one sign for all representations, the values of the
antisymmetrisation of `e^ρ f` for `f` the character of the representation.

## Main results

* `LieStrata.IsCompactFrame.exists_eq_sum_twistPart_coordClass`: the combination.
-/

open Function Set Topology LieAlgebra QuantumGroup Verlinde.AlcoveComplex Matrix
open KTheory KTheory.Spinors KTheory.ConjugationTwisting KTheory.CompactOperatorBundle
open scoped Matrix.Norms.Operator

noncomputable section

namespace KTheory

section Symbol

variable {K W : Type*} [Group K] [TopologicalSpace K] [AddCommGroup W] [Module ℝ W]
  [TopologicalSpace W] [T2Space W] {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
  [DecidableEq β] {ρ : K →* Matrix α α ℂ} {π : K →* Matrix β β ℂ}
  {c : WithTrivialAction K W → Matrix β α ℂ} {q : WithTrivialAction K W → ℝ}

/-- A symbol whose class is a multiple of the Bott class keeps this form in other linear
coordinates. -/
theorem IsProperSymbol.symbolClass_comp_linear (hc : IsProperSymbol ρ π c q) (hρ : Continuous ρ)
    (hπ : Continuous π) (A : W ≃L[ℝ] W) {k : ℕ} (e : W ≃L[ℝ] (Fin (2 * k) → ℝ)) {ι : Type*}
    [Fintype ι] (σ : ℤ) (a : ι → ℤ) (χ : ι → (K →* ℂ)) (hχ : ∀ s, Continuous (χ s))
    (hsym : hc.symbolClass hρ hπ = σ • exteriorMul (WithTrivialAction K W)
      (1 : K →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) (bottClass K e)
      (∑ s, a s • charClass (χ s) (hχ s)))
    (hc' : IsProperSymbol ρ π (fun x => c (WithTrivialAction.mk (A x.out)))
      fun x => q (WithTrivialAction.mk (A x.out))) :
    hc'.symbolClass hρ hπ = exteriorMul (WithTrivialAction K W) (1 : K →* (ℂ →ₐ[ℂ] ℂ))
      (fun _ => continuous_id) (bottClass K (A.trans e))
      (∑ s, (σ * a s) • charClass (χ s) (hχ s)) := by
  let f : WithTrivialAction K W ≃ₜ WithTrivialAction K W := A.toHomeomorph
  have hb : equivariantK0.map (onePointPullback f)
      (onePointPullback_onePointAction (fun _ _ => rfl) (1 : K →* (ℂ →ₐ[ℂ] ℂ))
        fun _ => continuous_id) (bottClass K e) = bottClass K (A.trans e) :=
    (standardSpinors K e).isProperSymbol.map_symbolClass_comp f (fun _ _ => rfl)
      (standardSpinors K e).continuous_evenRep (standardSpinors K e).continuous_oddRep
  refine (hc.map_symbolClass_comp f (fun _ _ => rfl) hρ hπ).symm.trans ?_
  rw [hsym, map_zsmul]
  refine (congrArg (σ • ·) ((map_onePointPullback_exteriorMul (1 : K →* (ℂ →ₐ[ℂ] ℂ))
    (fun _ => continuous_id) f (fun _ _ => rfl) _ _).trans
      (congrArg (exteriorMul (WithTrivialAction K W) (1 : K →* (ℂ →ₐ[ℂ] ℂ))
        (fun _ => continuous_id) · (∑ s, a s • charClass (χ s) (hχ s))) hb))).trans ?_
  rw [← map_zsmul, Finset.smul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun s _ => smul_smul _ _ _)

end Symbol

namespace CompactOperatorBundle

variable {K ι : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [Fintype ι] [DecidableEq ι] {l : List ι} (hl : l.Nodup) (hmem : ∀ i, i ∈ l) {j m : ℕ}
  (hj : j + l.length = 2 * m)
  (hS : ∀ y : WithTrivialAction K (ι → ℝ), y ∈ coordBox (G := K) (axisBox (∅ : Finset ι) univ))
  {k : ℕ} (e : ((ι → ℝ) × EuclideanSpace ℝ (Fin j)) ≃L[ℝ] (Fin (2 * k) → ℝ))

/-- A class over the Bott class times characters times a representation with commuting values is a
combination of the multiples of the generator with the values of the product. -/
theorem exists_eq_sum_twistPart_of_repClass {z : (AlgAction.scalarMatrixAction K).k0}
    (hgen : ∀ w, cellK K (trivialTwisting K (WithTrivialAction K (ι → ℝ)) ℂ)
        (coordBox (axisBox ∅ univ)) hS j w = bottClass K e →
      w = (trivialTwisting K (WithTrivialAction K (ι → ℝ)) ℂ).coordClass hl hmem hj z)
    {A : Type*} [Fintype A] (a : A → ℤ) (χ : A → (K →* ℂ)) (hχ : ∀ s, Continuous (χ s))
    {d : ℕ} (R : K →* Matrix (Fin d) (Fin d) ℂ) (hR : Continuous R)
    (hcomm : ∀ g g', Commute (R g) (R g'))
    {w : (trivialTwisting K (WithTrivialAction K (ι → ℝ)) ℂ).PartK
      (coordBox (axisBox ∅ univ)) j}
    (hw : cellK K (trivialTwisting K (WithTrivialAction K (ι → ℝ)) ℂ)
        (coordBox (axisBox ∅ univ)) hS j w =
      exteriorMul (WithTrivialAction K ((ι → ℝ) × EuclideanSpace ℝ (Fin j)))
        (1 : K →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id)
        (exteriorMul (WithTrivialAction K ((ι → ℝ) × EuclideanSpace ℝ (Fin j)))
          (1 : K →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) (bottClass K e)
          (∑ s, a s • charClass (χ s) (hχ s))) (repClass R hR)) :
    ∃ (N : ℕ) (b : Fin N → ℤ) (ω : Fin N → (K →* ℂ)) (hω : ∀ t, Continuous (ω t)),
      w = ∑ t, b t • twistPart (hω t) _ _ j
        ((trivialTwisting K (WithTrivialAction K (ι → ℝ)) ℂ).coordClass hl hmem hj z) ∧
      ∀ g, ∑ t, (b t : ℂ) * ω t g = (∑ s, (a s : ℂ) * χ s g) * (R g).trace := by
  obtain ⟨ω, hω, hrep, htr⟩ := exists_repClass_eq_sum_charClass R hR hcomm
  let u := Fintype.equivFin (Fin d × A)
  refine ⟨_, fun t => 1 * a (u.symm t).2, fun t => ω (u.symm t).1 * χ (u.symm t).2,
    fun t => continuous_character_mul (hω (u.symm t).1) (hχ (u.symm t).2), ?_, fun g => ?_⟩
  · refine (eq_sum_twistPart_coordClass hl hmem hj hS e hgen a χ hχ (fun _ => (1 : ℤ)) ω hω
      (hw.trans ?_)).trans (Equiv.sum_comp u.symm fun p : Fin d × A => (1 * a p.2) •
        twistPart (continuous_character_mul (hω p.1) (hχ p.2)) _ _ j
          ((trivialTwisting K (WithTrivialAction K (ι → ℝ)) ℂ).coordClass hl hmem hj z)).symm
    simp only [hrep, one_smul]
  · rw [htr, Finset.sum_mul_sum, ← Equiv.sum_comp u, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    simp only [Equiv.symm_apply_apply, MonoidHom.mul_apply, one_mul]
    ring

end CompactOperatorBundle

end KTheory

namespace LieStrata.IsCompactFrame

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {B : LieAlgebra.Basis (Σ j, I j) H} {n : Type*} [Fintype n] [DecidableEq n]
  {G : Subgroup (Matrix.unitaryGroup n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (hF : IsCompactFrame (matrixSubmonoid G) φ B θ)
  (hsimple : ∀ j, (C j).IsSimple)
  (hsame : ∀ j i i', B.A ⟨j, i⟩ ⟨j, i'⟩ = (C j).cartan i' i)
  (hother : ∀ j j' i i', j ≠ j' → B.A ⟨j, i⟩ ⟨j', i'⟩ = 0) {d : ℕ} (S : SpinOrientation G d)
  (A : ((Σ j, I j) → ℝ) ≃L[ℝ] ((Σ j, I j) → ℝ)) {l : List (Σ j, I j)} (hl : l.Nodup)
  (hmem : ∀ i, i ∈ l) {m' : ℕ} (hd : d + l.length = 2 * m')

include hsimple hsame hother

-- the classes over the compactification are compared by unfolding the changes of coordinates
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- **The combination.**  One sign `δ` and one class `z` of constant character serve all
representations. -/
theorem exists_eq_sum_twistPart_coordClass :
    ∃ (δ ε : ℤ) (z : (AlgAction.scalarMatrixAction hF.torusGroup).k0), (δ = 1 ∨ δ = -1) ∧
      (ε = 1 ∨ ε = -1) ∧
      (∀ k, equivariantK0.character k (AlgAction.scalarClass hF.torusGroup
        (z : equivariantK0 (AlgAction.scalarMatrixAction hF.torusGroup).unitAction)) = (ε : ℂ)) ∧
      ∀ {m : ℕ} {V : G →* Matrix (Fin m) (Fin m) ℂ} (hV : Continuous V)
        {f : AddMonoidAlgebra ℤ (∀ j, I j → ℤ)}, IsInvariant C f →
        (∀ y, (V (hF.torusElement y)).trace = AddMonoidAlgebra.lift ℤ ℂ _ (torusWeight y) f) →
      ∀ {ν : hF.torusGroup →* ℂ} (hν : Continuous ν) {μ : (Σ j, I j) → ℤ},
        (∀ y, ν ⟨hF.torusElement y, hF.torusElement_mem y⟩ = weightExp μ y) →
      ∀ (hc : IsProperSymbol
          (X := WithTrivialAction hF.torusGroup (((Σ j, I j) → ℝ) × EuclideanSpace ℝ (Fin d)))
          (S.lie.evenRep.comp hF.torusGroup.subtype) (S.lie.oddRep.comp hF.torusGroup.subtype)
          (fun x => S.lie.halfClifford (thomTorusVector d hF (A x.out.1, x.out.2)))
          fun x => thomForm (thomTorusVector d hF (A x.out.1, x.out.2)))
        (hS : ∀ y : WithTrivialAction hF.torusGroup ((Σ j, I j) → ℝ),
          y ∈ coordBox (G := hF.torusGroup) (axisBox (∅ : Finset (Σ j, I j)) univ))
        {w : (trivialTwisting hF.torusGroup
            (WithTrivialAction hF.torusGroup ((Σ j, I j) → ℝ)) ℂ).PartK
          (coordBox (axisBox ∅ univ)) d},
        cellK hF.torusGroup _ (coordBox (axisBox ∅ univ)) hS d w = exteriorMul
          (WithTrivialAction hF.torusGroup (((Σ j, I j) → ℝ) × EuclideanSpace ℝ (Fin d)))
          (1 : hF.torusGroup →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id)
          (hc.symbolClass (S.lie.continuous_evenRep.comp continuous_subtype_val)
            (S.lie.continuous_oddRep.comp continuous_subtype_val))
          (repClass (invTwistRep (V.comp hF.torusGroup.subtype) ν)
            (continuous_invTwistRep (hV.comp continuous_subtype_val) hν)) →
        ∃ (N : ℕ) (b : Fin N → ℤ) (χ : Fin N → (hF.torusGroup →* ℂ))
          (hχ : ∀ t, Continuous (χ t)),
          w = ∑ t, b t • twistPart (hχ t) _ _ d
            ((trivialTwisting hF.torusGroup
              (WithTrivialAction hF.torusGroup ((Σ j, I j) → ℝ)) ℂ).coordClass hl hmem hd z) ∧
          ∀ y, ∑ t, (b t : ℂ) * ((weightExp μ y : ℂ) *
              χ t ⟨hF.torusElement y, hF.torusElement_mem y⟩) =
            δ * ((antisymmetrization C (rhoShift C f)).mapDomain
              fun ν (p : Σ j, I j) => ν p.1 p.2).sum fun ν k => (k : ℂ) * weightExp ν y := by
  have hT : ∀ g : hF.torusGroup,
      ∃ y, toMatrix G (hF.torusGroup.subtype g) = torusPoint B φ y := fun g => by
    obtain ⟨y, hy⟩ := g.2
    exact ⟨y, (congrArg (toMatrix G) hy.symm).trans (hF.toMatrix_torusElement y)⟩
  obtain ⟨k, P, β, ρ, e, σ, χ₀, hχ₀, hβ, hrange, hρ, -, hw₀, -, hsym⟩ :=
    exists_symbolClass_torus hF S.lie hF.torusGroup.subtype continuous_subtype_val hT
  let A' := A.prodCongr (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)))
  refine (exists_eq_coordClass_of_cellK_eq_bottClass (K := hF.torusGroup) hl hmem hd
    (fun y => mem_coordBox_axisBox_empty y) (A'.trans e)).elim fun ε h₁ => h₁.elim fun z h₂ => ?_
  refine ⟨(σ : ℤ), ε, z, Int.units_eq_one_or σ |>.imp (congrArg Units.val) (congrArg Units.val),
    h₂.1, h₂.2.1, fun {m V} hV {f} hf htr {ν} hν {μ} hνμ hc hS {w} hw => ?_⟩
  have hcomm : ∀ a b, Commute (invTwistRep (V.comp hF.torusGroup.subtype) ν a)
      (invTwistRep (V.comp hF.torusGroup.subtype) ν b) := fun a b => by
    simp only [invTwistRep_apply, MonoidHom.comp_apply, Subgroup.coe_subtype]
    exact (((hF.commute_of_mem_torusGroup a.2 b.2).map V).smul_right _).smul_left _
  refine (exists_eq_sum_twistPart_of_repClass hl hmem hd hS (A'.trans e) h₂.2.2
    (fun s => (σ : ℤ) * planeSign s) χ₀ hχ₀ (invTwistRep (V.comp hF.torusGroup.subtype) ν)
    (continuous_invTwistRep (hV.comp continuous_subtype_val) hν) hcomm (hw.trans ?_)).elim
      fun N h₁ => h₁.elim fun b h₂ => h₂.elim fun ω h₃ => h₃.elim fun hω h₄ =>
        ⟨N, b, ω, hω, h₄.1, fun y => ?_⟩
  · refine congrArg (exteriorMul (WithTrivialAction hF.torusGroup
      (((Σ j, I j) → ℝ) × EuclideanSpace ℝ (Fin d))) (1 : hF.torusGroup →* (ℂ →ₐ[ℂ] ℂ))
      (fun _ => continuous_id) · _) ?_
    exact (isProperSymbol_torus hF S.lie hF.torusGroup.subtype hT).symbolClass_comp_linear
      _ _ A' e (σ : ℤ) planeSign χ₀ hχ₀ hsym hc
  · rw [← hF.weightExp_mul_sum_planeSign_mul_trace hβ hrange hsimple hsame hother hρ hf
      (V.comp hF.torusGroup.subtype) ν χ₀ (k := (⟨hF.torusElement y, hF.torusElement_mem y⟩ :
        hF.torusGroup)) (hνμ y) (fun s => hw₀ s _ y (hF.toMatrix_torusElement y)) (htr y)]
    simp only [mul_left_comm _ (weightExp μ y : ℂ), ← Finset.mul_sum, h₄.2]
    push_cast
    simp only [mul_assoc, ← Finset.mul_sum]

end LieStrata.IsCompactFrame

end
