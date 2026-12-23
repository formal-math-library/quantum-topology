/-
Rigid discs of links and of cobordisms, turned about, as signed marked discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.TurnedPieces
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.RigidDiscs

/-!
# Turned rigid discs are signed marked discs

A rigid disc that is turned about, such that its first puncture is at infinity, is regular, and its
linearised equation has the same index.  So it is marked by as many equations as there are
symmetries, and the marked disc has the sign of this linearised equation.

## Main results

* `KnotContact.IsDisc.isSolution_symmetries`: the velocities of the symmetries solve the equation.
* `KnotContact.IsDisc.hasIndex_turn_of_isTame`: the index of the linearised equation.
* `KnotContact.Cobordism.hasEnds_turn_disc`: its ends, for discs of a cobordism.
* `KnotContact.IsDisc.exists_isSigned_turn`: discs of a link.
* `KnotContact.Cobordism.exists_isSigned_turn`: discs of a cobordism.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact

open Compactness (Target punctured)
open Gluing (MarkedDisc)
open LinkCoordinates (turnedPoint)

/-- **The velocities of the symmetries are solutions**, if the structure does not see the scale of
the covectors or this is no symmetry. -/
theorem IsDisc.isSolution_symmetries {L : Set Phase} {F : FramedTarget} {k : ℕ} {x : Fin k → ℝ}
    {u top : ℂ → Phase} {ends : Fin k → ℂ → Phase} {r : Vec} {κ : Option (Fin k) → ℝ}
    (hu : IsDisc L F.acs x u top ends) (hF : F.IsComplex)
    (h : F.HasInvariantEnds x u top ends r κ) {n : ℕ} (hn : n = 3 → IsCylindrical F.acs)
    (i : Fin n) : F.IsSolution x u r (F.symmetries x u n i) := by
  have key := hu.isSolution_field hF h
  have h1 : F.IsSolution x u r (F.translationField x u) := by
    have h := key 1 0 0
    simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, zero_smul] at h
    exact h fun z hz => hu.dbarOperator_velocity hF hz (hasDerivAt_const z (1 : ℂ))
  have h2 : F.IsSolution x u r (F.scalingField x u) := by
    have h := key 0 1 0
    simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_add, zero_smul, add_zero] at h
    exact h fun z hz => hu.dbarOperator_velocity hF hz (hasDerivAt_id z)
  rw [FramedTarget.symmetries]
  split_ifs with h3
  · have h4 : F.IsSolution x u r (F.radialField x u) := by
      have h := key 0 0 1
      simp only [Complex.ofReal_zero, zero_mul, add_zero, map_zero, one_smul, zero_add] at h
      exact h fun z hz => hu.dbarOperator_radialField hF hz (by
        filter_upwards [Ioi_mem_nhds (zero_lt_one (α := ℝ))] with c hc v
        exact (hn h3).apply_scale _ c (hu.fibre_ne_zero z hz) hc v)
    generalize Fin.ofNat 3 (i : ℕ) = j
    fin_cases j
    exacts [h1, h2, h4]
  · generalize Fin.ofNat 2 (i : ℕ) = j
    fin_cases j
    exacts [h2, h1]

variable {k : ℕ} {x : Fin (k + 1) → ℝ} {u : ℂ → Phase} {N : Phase → Phase} {𝒯 : Set Target}
  {T : Target} {top : EndOperator} {E : Fin (k + 1) → EndOperator} {σ : ℤˣ}

/-- The index does not change when a disc is turned about. -/
theorem IsDisc.hasIndex_turn_of_isTame {L : Set Phase} {F : FramedTarget} {r r' : Vec}
    {U V : ℂ → Phase} {e e' : Fin (k + 1) → ℂ → Phase} {κ : Option (Fin (k + 1)) → ℝ}
    (hu : IsDisc L F.acs x u U e) (hF : F.IsTame L)
    (hv : IsDisc L F.acs (turnedPoint x) (fun z => u (x 0 - z⁻¹)) V e')
    (h : F.HasInvariantEnds (turnedPoint x) (fun z => u (x 0 - z⁻¹)) V e' r' κ) (hr : r' ≠ 0)
    {m : ℤ} (hm : (F.problem x u r).HasIndex m) :
    (F.problem (turnedPoint x) (fun z => u (x 0 - z⁻¹)) r').HasIndex m := by
  let W (e : Option (Fin (k + 1))) : ℂ → Phase := e.elim V e'
  have hW (e) : IsCylinderMap (W e) (κ e) := by
    cases e
    exacts [h.isCylinderMap_top, h.isCylinderMap _]
  exact hu.hasIndex_turn hF.toIsComplex hm
    (hv.hasRadial_of_isTame (U := W) hW h.ne_zero hF h hr)
    fun j => hv.image_mem_discTargets_of_isTame (U := W) hW h.ne_zero hF j

/-- **Rigid discs of a link, turned about, are signed marked discs.** -/
theorem IsDisc.exists_isSigned_turn {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    {a : LinkChord K p} {c : Fin (k + 1) → LinkChord K p}
    (hu : IsDisc (conormalCone K ∪ fibreCone p) J x u (a.cylinder false)
      fun i => (c i).cylinder false)
    (hJ : IsAdmissible J) (h : HasMorseLinkChords K p)
    (hreg : ((linkTarget K p J).problem x u (a.radial J)).IsRegular)
    (hdeg : a.degree = ∑ i, (c i).degree + 1) (htop : IsCocapping J (c 0) top)
    (hE : ∀ i : Fin k, IsCapping J (c i.succ) (E i.castSucc))
    (hlast : IsCocapping J a (E (Fin.last k)))
    (hσ : (linkTarget K p J).HasSign (turnedPoint x) (fun z => u (x 0 - z⁻¹)) ((c 0).radial J)
      ((linkTarget K p J).symmetries (turnedPoint x) (fun z => u (x 0 - z⁻¹)) 3) top E σ)
    (hN : IsRetraction (conormalCone K ∪ fibreCone p) N) (hT : T ∈ 𝒯)
    (hTJ : EqOn T.acs J punctured) :
    ∃ M : MarkedDisc (k + 1) 3, M.target = T ∧ M.point = turnedPoint x ∧
      M.map = (fun z => u (x 0 - z⁻¹)) ∧ M.IsRegular 𝒯 (conormalCone K ∪ fibreCone p) N ∧
        M.IsSigned (linkTarget K p J) ((c 0).radial J) top E σ := by
  have hp := h.notMem
  have hF := isTame_linkTarget hJ.1 hp
  have hv := hu.turn_cylinder hJ.1.apply_apply
  have he := hv.hasInvariantEnds (T := linkTarget K p J) rfl hJ.1 subset_rfl (fun _ _ => rfl) hp
  have hi : ((linkTarget K p J).problem (turnedPoint x) (fun z => u (x 0 - z⁻¹))
      ((c 0).radial J)).HasIndex 3 := by
    have h1 := hu.hasIndex (T := linkTarget K p J) (b := fun _ => false) rfl hJ.1 subset_rfl
      (fun _ _ => rfl) h
    have h2 : (a.degree + 2 + ∑ i, if false then ((c i).degree : ℤ) else -(c i).degree : ℤ) =
        3 := by
      simp only [hdeg, Bool.false_eq_true, if_false, Finset.sum_neg_distrib]
      push_cast
      ring
    exact hu.hasIndex_turn_of_isTame hF hv he ((c 0).radial_ne_zero hJ.1) (h2 ▸ h1)
  obtain ⟨n, ρ, f, hn, hf, hfr, hS, hR⟩ := hv.exists_markedDisc (F := linkTarget K p J) hF he hi
    ((hu.isRegular_turn_iff (T := linkTarget K p J) (b₀ := false) (b := fun _ => false) rfl hJ.1
      subset_rfl (fun _ _ => rfl) hp).2 hreg) hN (fun y hy => hN.ker_fderiv_eq hp hy)
    (Compactness.isFamily_cylindricalTargets hJ.1) (S := ⟨J, fun x => ‖x.2‖⁻¹⟩)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ rfl hT hTJ
  obtain rfl : n = 3 := by exact_mod_cast hn
  refine ⟨⟨T, turnedPoint x, _, ρ, f⟩, rfl, rfl, rfl, ⟨hS, hR⟩, hTJ, hf, hi, ?_, ?_,
    hv.isSolution_symmetries (F := linkTarget K p J) hF.toIsComplex he fun _ => hJ.1, hσ⟩
  · refine hv.hasEnds (T := linkTarget K p J) rfl subset_rfl (fun _ _ => rfl) h htop
      (Fin.lastCases ?_ fun i => ?_)
    · simp only [Fin.snoc_last]
      exact hlast
    · simp only [Fin.snoc_castSucc]
      exact hE i
  · rw [hS.read_eq _ hTJ hv.fibre_ne_zero]
    exact hfr

/-- The ends of the linearised equation of a disc of a cobordism turned about. -/
theorem Cobordism.hasEnds_turn_disc {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space}
    {J₀ J₁ : Phase → Phase →L[ℝ] Phase} {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} (hC : C.IsShort)
    {a : LinkChord K₁ p₁} {c : Fin (k + 1) → LinkChord K₀ p₀}
    (hu : IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs x u (C.upperCylinder a false)
      fun i => C.endCylinder (.inl (c i)))
    (h₀ : HasMorseLinkChords K₀ p₀) (h₁ : HasMorseLinkChords K₁ p₁)
    (htop : IsCocapping J₀ (c 0) top) (hE : ∀ i : Fin k, IsCapping J₀ (c i.succ) (E i.castSucc))
    (hlast : IsCocapping J₁ a (E (Fin.last k))) : (C.target.problem (turnedPoint x)
      (fun z => u (x 0 - z⁻¹)) ((c 0).radial J₀)).HasEnds top E := by
  have hv : IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs (turnedPoint x)
      (fun z => u (x 0 - z⁻¹)) ((c 0).cylinder true) fun i => C.endCylinder
        ((Fin.snoc (fun i => .inl (c i.succ)) (.inr a) :
          Fin (k + 1) → LinkChord K₀ p₀ ⊕ LinkChord K₁ p₁) i) := by
    have h1 : C.turnedCylinder a (fun i => .inl (c i)) none = (c 0).cylinder true :=
      funext ((c 0).cylinder_sub false)
    have h2 (i) : C.turnedCylinder a (fun i => .inl (c i)) (some i) = C.endCylinder
        ((Fin.snoc (fun i => .inl (c i.succ)) (.inr a) :
          Fin (k + 1) → LinkChord K₀ p₀ ⊕ LinkChord K₁ p₁) i) := by
      induction i using Fin.lastCases with
      | last =>
        simp [turnedCylinder, endCylinder, upperCylinder, LinkChord.cylinder_sub, funext_iff]
      | cast i => simp [turnedCylinder]
    have h3 := isDisc_turn hu
    simp only [h1, h2] at h3
    exact h3
  refine C.hasEnds_turn hC h₀ h₁ hv htop (Fin.lastCases ?_ fun i => ?_)
  · simpa using hlast
  · simpa using hE i

/-- **Rigid discs of a cobordism, turned about, are signed marked discs.** -/
theorem Cobordism.exists_isSigned_turn {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space}
    {J₀ J₁ : Phase → Phase →L[ℝ] Phase} {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} (hC : C.IsShort)
    {a : LinkChord K₁ p₁} {c : Fin (k + 1) → LinkChord K₀ p₀}
    (hu : IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs x u (C.upperCylinder a false)
      fun i => (c i).cylinder false)
    (hJ₀ : IsAdmissible J₀) (hJ₁ : IsAdmissible J₁) (h₀ : HasMorseLinkChords K₀ p₀)
    (h₁ : HasMorseLinkChords K₁ p₁) (hreg : (C.target.problem x u (a.radial J₁)).IsRegular)
    (hdeg : a.degree = ∑ i, (c i).degree) (htop : IsCocapping J₀ (c 0) top)
    (hE : ∀ i : Fin k, IsCapping J₀ (c i.succ) (E i.castSucc))
    (hlast : IsCocapping J₁ a (E (Fin.last k)))
    (hσ : C.target.HasSign (turnedPoint x) (fun z => u (x 0 - z⁻¹)) ((c 0).radial J₀)
      (C.target.symmetries (turnedPoint x) (fun z => u (x 0 - z⁻¹)) 2) top E σ)
    (hN : IsRetraction (conormalCone K₀ ∪ fibreCone p₀) N) (hT : T ∈ 𝒯)
    (hTJ : EqOn T.acs C.acs punctured) :
    ∃ M : MarkedDisc (k + 1) 2, M.target = T ∧ M.point = turnedPoint x ∧
      M.map = (fun z => u (x 0 - z⁻¹)) ∧ M.IsRegular 𝒯 (conormalCone K₀ ∪ fibreCone p₀) N ∧
        M.IsSigned C.target ((c 0).radial J₀) top E σ := by
  have hu' : IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs x u (C.upperCylinder a false)
    fun i => C.endCylinder (.inl (c i)) := hu
  have hv := isDisc_turn hu'
  have he := hasInvariantEnds_turn hC hJ₀.1 hJ₁.1 hu' rfl h₀.notMem
  have hi := hasIndex_turn hC hJ₀.1 hJ₁.1 hu' rfl h₀ h₁
  obtain ⟨ρ, f, hf, hfr, hS, hR⟩ := exists_markedDisc_turn (n := 2) hC hJ₀.1 hJ₁.1 h₀ h₁ hu hreg
    (by rw [hdeg]; push_cast; ring) hN hT hTJ
  refine ⟨⟨T, turnedPoint x, _, ρ, f⟩, rfl, rfl, rfl, ⟨hS, hR⟩, hTJ, hf, ?_, ?_, ?_,
    hv.isSolution_symmetries (F := C.target) (C.isComplex_target hC) he fun h => ?_, hσ⟩
  · simpa [hdeg] using hi
  · exact hasEnds_turn_disc hC hu' h₀ h₁ htop hE hlast
  · rw [hS.read_eq _ hTJ hv.fibre_ne_zero]
    exact hfr
  · simp at h

end KnotContact

end
