/-
Automorphisms keep the signs which compare a slice with its parts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.PartSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Symmetry
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedTrajectories
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.KeptFormSigns

/-!
# Automorphisms keep the signs which compare a slice with its parts

A slice is a disjoint union of parts.  Each critical connection has a sign which compares the signs
over the cylinder for the whole slice as an end with those for its parts as ends.  Automorphisms of
the bundle keep both kinds of signs over the cylinder, so the comparing sign is the same for all
critical connections in an orbit.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.NormalSigns.HasParts.ArePartSigns.eq_of_carry_eq`:
  automorphisms keep the signs.
* `FurtherProofs.Orbifold.SliceDatum.NormalSigns.HasParts.ArePartSigns.eq_of_forall_orbit_eq`:
  **the sign of an orbit.**
-/

open scoped Manifold Quaternion
open Function MeasureTheory Set
open FurtherProofs.InstantonKnot (ImaginaryForm IsMultiple carried corner_carried
  isInvertible_carried pathForm)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.Orbifold.LongNeck (bothLabels bothSigns)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J}

/-- The linearised equations at constant connections. -/
private theorem operator_eq_comp {U : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {d : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {hU : N.bundle.IsTurn N.bundle U d}
    (hN : hU.Keeps N.term.toFun)
    {a : N.bundle.cylinder.imaginaryForms.jets ≃L[ℝ] N.bundle.cylinder.imaginaryForms.jets}
    {b : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume ≃L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} (hab : N.IsCylinderAction U a b)
    {A A' : {A // N.term.IsCritical A}} (hA : hU.carry A.1 = A'.1) :
    N.operator (pathForm fun _ => A'.1) =
      b.toContinuousLinearMap ∘L N.operator (pathForm fun _ => A.1) ∘L
        a.symm.toContinuousLinearMap := by
  have h1 := hab.operator_carry hN (SliceDatum.isField_constant A.2.1)
  rwa [SliceDatum.carry_pathForm hU, hA] at h1

section

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {K : κ → SliceDatum J} {ε : κ → ℝ}
  {W : N.bundle.cylinder.Ends K ε} {DK : ∀ k, (K k).NormalSigns} {r : κ → ℕ}
  {w : N.bundle.cylinder.TwoForm} {σ} (hσ : W.AreFormSigns DK r w σ)
  (hK : ∀ k, (K k).term.IsRegular) {U : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {d : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {hU : N.bundle.IsTurn N.bundle U d}
  (hN : hU.Keeps N.term.toFun) {u : ∀ k, (K k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {c : ∀ k, (K k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {hu : ∀ k, (K k).bundle.IsTurn (K k).bundle (u k) (c k)}
  (hW : W.IsSymmetry (fun (_ : Unit) p => U p.2) (fun _ => hu) 0)
  (hD : ∀ k, (DK k).IsKeptBy (u k))
  {a : N.bundle.cylinder.imaginaryForms.jets ≃L[ℝ] N.bundle.cylinder.imaginaryForms.jets}
  {b : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume ≃L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} (hab : N.IsCylinderAction U a b)
  {A A' : {A // N.term.IsCritical A}} (hA : hU.carry A.1 = A'.1)
  {x x' : ∀ k, {A // (K k).term.IsCritical A}} (hx : ∀ k, (hu k).carry (x k).1 = (x' k).1)
include hσ hK hN hW hD hab hA hx

/-- An automorphism keeps the signs over a cylinder. -/
private theorem isMultiple_carried
    (hL : N.operator (pathForm fun _ => A.1) ∈
      W.labelClass (v := fun k => (DK k).unitForm) (fun k => .inl (x k)) 1)
    (hL' : N.operator (pathForm fun _ => A'.1) ∈
      W.labelClass (v := fun k => (DK k).unitForm) (fun k => .inl (x' k)) 1) :
    IsMultiple 1 (W.labelClass (v := fun k => (DK k).unitForm) (fun k => .inl (x k)) 1)
      (σ (fun k => .inl (x k)) 1) ((σ (fun k => .inl (x' k)) 1).carried a.symm b.symm) := by
  choose a₀ b₀ g hg using fun k => (hW.isFreeSymmetry () k).exists_isAction (hu k) (hK k) (hD k)
  have h1 : (fun k => g k (.inl (x k))) = fun k => .inl (x' k) := funext fun k => by
    obtain ⟨hB, h1⟩ := (hg k).apply_inl (x k)
    exact h1.trans (congrArg _ (Subtype.ext (hx k)))
  have h2 := hσ.isMultiple_carried hU.cylinder hW hab.jetValue_apply (hab.coeFn_apply hU) hg hK hL
    (x₁ := fun k => .inl (x' k)) (operator_eq_comp hN hab hA ▸ hL') fun k => .inl (x k)
  rwa [h1] at h2

end

section

variable {π : Type*} [Fintype π] [DecidableEq π] {P : π → SliceDatum J} {ε : π ⊕ Fin 1 → ℝ}
  {W : N.bundle.cylinder.Ends (Sum.elim P fun _ : Fin 1 => N) ε} {D : N.NormalSigns}
  {DP : ∀ a, (P a).NormalSigns} {r : π ⊕ Fin 1 → ℕ} {w : N.bundle.cylinder.TwoForm} {σ}
  (hσ : W.AreFormSigns (bothSigns DP fun _ : Fin 1 => D) r w σ) (hN : N.term.IsRegular)
  (hP : ∀ a, (P a).term.IsRegular) {U : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {d : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {hU : N.bundle.IsTurn N.bundle U d}
  (hs : N.IsFreeSymmetry hU) (hD : D.IsKeptBy U) {u : ∀ a, (P a).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {c : ∀ a, (P a).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {hu : ∀ a, (P a).bundle.IsTurn (P a).bundle (u a) (c a)} (hsP : ∀ a, (P a).IsFreeSymmetry (hu a))
  (hDP : ∀ a, (DP a).IsKeptBy (u a)) (hW : ∀ a p, U ((W.endAt (.inl a)).map p).2 = u a p.2)
  (hW' : ∀ k p, U ((W.endAt (.inr k)).map p).2 = U p.2)
  {a : N.bundle.cylinder.imaginaryForms.jets ≃L[ℝ] N.bundle.cylinder.imaginaryForms.jets}
  {b : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume ≃L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} (hab : N.IsCylinderAction U a b)
  {A A' : {A // N.term.IsCritical A}} (hA : hU.carry A.1 = A'.1)
  {x x' : ∀ a, {A // (P a).term.IsCritical A}} (hx : ∀ a, (hu a).carry (x a).1 = (x' a).1)
include hσ hN hP hs hD hsP hDP hW hW' hab hA hx

/-- An automorphism keeps the signs for the parts and the whole slice as ends. -/
private theorem isMultiple_carried_both
    (hL : N.operator (pathForm fun _ => A.1) ∈ W.labelClass (bothLabels (DK := DP)
      (DN := fun _ => D) (fun a => .inl (x a)) fun _ => .inl A) 1)
    (hL' : N.operator (pathForm fun _ => A'.1) ∈ W.labelClass (bothLabels (DK := DP)
      (DN := fun _ => D) (fun a => .inl (x' a)) fun _ => .inl A') 1) :
    IsMultiple 1 (W.labelClass (bothLabels (DK := DP) (DN := fun _ => D) (fun a => .inl (x a))
        fun _ => .inl A) 1) (σ (bothLabels (fun a => .inl (x a)) fun _ => .inl A) 1)
      ((σ (bothLabels (fun a => .inl (x' a)) fun _ => .inl A') 1).carried a.symm b.symm) := by
  have h1 := isMultiple_carried hσ (Sum.rec hP fun _ => hN) hs.keeps (u := Sum.rec u fun _ => U)
    (c := Sum.rec c fun _ => d) (hu := Sum.rec hu fun _ => hU)
    ⟨le_rfl, fun _ => Sum.rec (fun a p _ => hW a p) fun k p _ => hW' k p,
      fun _ => Sum.rec hsP fun _ => hs⟩ (Sum.rec hDP fun _ => hD) hab hA
    (x := Sum.rec x fun _ => A) (x' := Sum.rec x' fun _ => A') (Sum.rec hx fun _ => hA)
  rw [bothLabels_inl, bothLabels_inl] at h1
  exact h1 hL hL'

end

namespace SliceDatum.NormalSigns.HasParts

variable {π : Type*} [Fintype π] [DecidableEq π] {P : π → SliceDatum J}
  {j : ∀ a, OpenPartialHomeomorph (P a).Slice N.Slice} {D : N.NormalSigns}
  {DP : ∀ a, (P a).NormalSigns} {h : D.HasParts DP j} {r : π → ℕ} {c : N.CriticalClass → ℤˣ}
  (hc : h.ArePartSigns r c) (hr : Injective r) (hN : N.term.IsRegular)
  (hP : ∀ a, (P a).term.IsRegular)
include hc hr hN hP

/-- **Automorphisms keep the signs** which compare a slice with its parts. -/
theorem ArePartSigns.eq_of_carry_eq {U : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {d : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {hU : N.bundle.IsTurn N.bundle U d}
    (hs : N.IsFreeSymmetry hU) (hD : D.IsKeptBy U)
    {e : ∀ a, (P a).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {he : ∀ a, (P a).bundle.IsTurn (P a).bundle (U ∘ j a) (e a)}
    (hsP : ∀ a, (P a).IsFreeSymmetry (he a)) (hDP : ∀ a, (DP a).IsKeptBy (U ∘ j a))
    {A A' : {A // N.term.IsCritical A}} (hA : hU.carry A.1 = A'.1) : c ⟦A⟧ = c ⟦A'⟧ := by
  have hV : IsStatic N.cylinder :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, N.isCylindricalAfter_family.isCylindrical⟩
  obtain ⟨σ, hσ⟩ := hV.exists_areFormSigns (by norm_num) D hN
  obtain ⟨σ', hσ'⟩ := hV.exists_areFormSigns_divide h (by norm_num) hr hN hP
  obtain ⟨a, b, hab⟩ := exists_isCylinderAction hU
  obtain ⟨p, q, S, hS, i⟩ := ((hσ.areLabelSigns.orientsMoving _).isOperatorClass 1)
    |>.exists_corner_eq (hV.operator_mem A)
  have h1 := isMultiple_carried_both hσ hN (fun _ => hN) hs hD (fun _ => hs) (fun _ => hD)
    (fun _ _ => rfl) (fun _ _ => rfl) hab hA (fun _ => hA) (hV.operator_mem A)
    (hV.operator_mem A') S (hS ▸ hV.operator_mem A) i
  have h2 := isMultiple_carried_both hσ' hN hP hs hD hsP hDP
    (fun _ _ => rfl) (fun _ _ => rfl) hab hA (x := fun a => h.restrict a A)
      (x' := fun a => h.restrict a A') (fun a => (h.carry_comp hU (he a) A.1).symm.trans
        (congrArg (· ∘ j a) hA)) (hV.operator_mem_divide h A)
    (hV.operator_mem_divide h A') S (hS ▸ hV.operator_mem_divide h A) i
  have h3 := hc hσ hσ' A S (hS ▸ hV.operator_mem A) i
  have h4 := hc hσ hσ' A' (carried a b S) (by
    rw [corner_carried, hS]
    exact operator_eq_comp hs.keeps hab hA ▸ hV.operator_mem A') (isInvertible_carried i)
  have h5 := ((hσ.areLabelSigns.orientsMoving _).orients 1).mul_self (hS ▸ hV.operator_mem A) i
  refine Units.ext (mul_right_cancel₀ (left_ne_zero_of_mul (h5.trans_ne one_ne_zero)) ?_)
  exact h3.symm.trans ((one_mul _).symm.trans (h2.symm.trans (h4.trans
    (congrArg (_ * ·) (h1.trans (one_mul _))))))

/-- **The signs are the same** for all critical connections in an orbit of automorphisms which are
gauge transformations over an open set. -/
theorem ArePartSigns.eq_of_forall_orbit_eq {O : Set N.Slice}
    (hD : ∀ u ∈ N.bundle.innerOver O, D.IsKeptBy u)
    {G : ∀ a, Subgroup ((P a).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    (hG : ∀ a, G a = (P a).bundle.innerOver {y | j a y ∈ O})
    (hPG : ∀ a, (P a).IsSymmetryGroup (G a)) (hDP : ∀ a, ∀ u ∈ G a, (DP a).IsKeptBy u)
    {x y : N.CriticalClass} (hxy : ∀ a, orbit (G a) (h.restrictClass a x) =
      orbit (G a) (h.restrictClass a y)) : c x = c y := by
  have hO := h.isSymmetryGroup fun a => hG a ▸ hPG a
  obtain ⟨p, ⟨U, hU, d, hd, hp⟩, rfl⟩ := hO.orbit_eq_iff.1 ((h.orbit_eq_iff hO hG hPG).2 hxy)
  obtain ⟨A, A', rfl, hA', hA⟩ := hp x
  have h1 (a : π) : U ∘ j a ∈ G a := hG a ▸ h.mem_innerOver_iff.1 hU a
  choose e he using fun a => (P a).bundle.exists_isTurn ((hPG a).le_automorphisms (h1 a))
  exact hA' ▸ hc.eq_of_carry_eq hr hN hP (hO.isFreeSymmetry hd hU) (hD U hU)
    (fun a => (hPG a).isFreeSymmetry (he a) (h1 a)) (fun a => hDP a _ (h1 a)) hA

end SliceDatum.NormalSigns.HasParts

end FurtherProofs.Orbifold
