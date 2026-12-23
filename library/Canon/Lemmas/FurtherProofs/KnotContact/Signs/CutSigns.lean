/-
The signs of discs for motions of the domain as unknowns.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnergy
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CutUnknowns
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Elimination
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.EndDilation
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.EndMotions
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FramedSolutions

/-!
# Signed discs with motions as unknowns

The unknowns of the linearised equation of a signed disc may be motions of the domain that are cut
off about its punctures.  The equations of the disc do not see them, and frame this equation too.

## Main results

* `KnotContact.Compactness.IsEndDisc.cutVariation_sub_mem`: up to admitted sections these motions
  are the variations at the punctures.
* `KnotContact.Gluing.MarkedDisc.IsSigned.exists_cutProblem`: the equation with these unknowns, and
  its sign.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact

open Compactness

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ν : Type*} {V : Cylinders ν} {T : Target}
  {k : ℕ} {b : Fin k → ℝ} {c : ν} {e : Fin k → ν} {w : ℂ → Phase}

/-- A disc of the setting is asymptotic to itself. -/
theorem Compactness.IsEndDisc.isDisc_self (hw : IsEndDisc T L R V b c e w) (hb : StrictMono b)
    {J : Phase → Phase →L[ℝ] Phase} (hJ : EqOn T.acs J punctured) :
    IsDisc L J b w (fun z => w (Complex.exp z)) fun i z => w (b i + Complex.exp z) := by
  have h := hw.isBoundedCurve.toIsCurve
  have hz {z} (hz : z ∈ puncturedHalf b) : z ∈ {z : ℂ | ∀ i, z ≠ b i} ∩ upperHalf := hz.symm
  refine ⟨hb, h.contDiffOn.mono fun z => hz, fun z h0 => h.mapsTo (hz h0), fun z h0 => ?_,
    fun s hs => h.boundary ⟨fun i => Complex.ofReal_injective.ne (hs i),
      ofReal_mem_frontier_upperHalf s⟩, ⟨1, one_pos, ?_⟩, fun i => ⟨1, one_pos, ?_⟩⟩
  · rw [← hJ (h.mapsTo (hz h0))]
    exact h.holomorphic z (hz h0)
  all_goals exact (isExpDecaying_zero _).congr (R := 0) fun w _ _ => by simp

/-- Discs move along the boundary spaces when their boundary is translated. -/
theorem FramedTarget.SpansVelocities.fderivWithin_mem {F : FramedTarget}
    {J : Phase → Phase →L[ℝ] Phase} {top : ℂ → Phase} {ends : Fin k → ℂ → Phase}
    (hL : F.SpansVelocities L) (hu : IsDisc L J b w top ends) {s : ℝ} (h0 : ∀ i, s ≠ b i) :
    fderivWithin ℝ w upperHalf s 1 ∈ range (F.boundary (w s)) := by
  have hs : (s : ℂ) ∈ puncturedHalf b :=
    ⟨by simp, fun i => Complex.ofReal_injective.ne (h0 i)⟩
  have h1 : HasDerivAt (fun t : ℝ => w t) (fderivWithin ℝ w upperHalf s 1) s :=
    (((hu.contDiffOn s hs).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
      (puncturedHalf_mem_nhdsWithin hs)).hasFDerivWithinAt.comp_hasDerivAt s
      Complex.ofRealCLM.hasDerivAt (.of_forall fun t => by simp [upperHalf])
  rw [← h1.deriv]
  exact hL _ s ((eventually_all.2 fun i => eventually_ne_nhds (h0 i)).mono hu.boundary)
    h1.differentiableAt

/-- The boundary spaces contain the covectors. -/
theorem FramedTarget.SpansVelocities.radial_mem {F : FramedTarget} (hL : F.SpansVelocities L)
    (h : IsLagrangianCone L) {y : Phase} (hy : y ∈ L) :
    ((0 : Space), y.2) ∈ range (F.boundary y) := by
  have h1 : HasDerivAt (fun t : ℝ => scaleFibre t y) (0, y.2) 1 := by
    have h2 := (hasDerivAt_const (1 : ℝ) y.1).prodMk ((hasDerivAt_id (1 : ℝ)).smul_const y.2)
    rwa [one_smul] at h2
  have h2 := hL _ 1 ((eventually_gt_nhds one_pos).mono fun t ht => h.scale_mem _ hy t ht)
    h1.differentiableAt
  rwa [h1.deriv, show scaleFibre 1 y = y by simp [scaleFibre]] at h2

/-- Up to admitted sections the motions that are cut off about the punctures are the variations
there. -/
theorem Compactness.IsEndDisc.cutVariation_sub_mem {F : FramedTarget} {r : Vec}
    {κ : Option (Fin k) → ℝ} {ρ : ℝ} (hV : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯) (hF : F.IsTame L)
    (hL : F.SpansVelocities L) (hw : IsEndDisc T L R V b c e w) (hb : StrictMono b)
    (hJ : EqOn T.acs F.acs punctured) (hs : F.IsSolution b w r (F.scalingField b w))
    (hκ : ∀ i, κ (some i) ≠ 0 ∧ ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
      V.map (e i) (a * z) = scaleFibre (a ^ κ (some i)) (V.map (e i) z))
    (hρ : 0 < ρ) (hbρ : ∀ i j, i ≠ j → 4 * ρ < |b i - b j|) (j : Fin (k * 2)) :
    F.cutVariation κ b ρ b w j - F.endVariation b w j ∈ (F.problem b w r).sections := by
  have hu := hw.isDisc_self hb hJ
  obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective j
  have key := hu.motionField_sub_sum_mem (r := r) hF.toIsComplex
    (fun i => hw.isExpDecaying_dilation hV hT hF hs (hκ i).2 (hκ i).1)
    (fun s h0 => hL.fderivWithin_mem hu h0)
    (fun s h0 => hL.radial_mem hV.isLagrangianCone (hu.boundary s h0))
    (Gluing.contDiff_bump hρ) (Gluing.eventually_bump_eq hρ hbρ i)
    (Gluing.eventually_bump_eq_zero hρ (b i))
  have hi : (finProdFinEquiv (i, l)).divNat = i :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, l))
  have hl : (finProdFinEquiv (i, l)).modNat = l :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, l))
  simp only [FramedTarget.cutVariation, hi, hl]
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at key
  fin_cases l
  · have h1 := key (κ (some i))⁻¹ (-((κ (some i))⁻¹ * b i))
    rw [inv_mul_cancel₀ (hκ i).1, add_neg_cancel, one_smul, zero_smul, add_zero] at h1
    simpa only [Complex.ofReal_neg, Complex.ofReal_mul, ← sub_eq_add_neg, ← mul_sub,
      Complex.real_smul, Fin.zero_eta, if_true] using h1
  · have h1 := key 0 1
    rw [zero_mul, zero_mul, zero_smul, zero_add, zero_add, one_smul] at h1
    simpa only [Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, Fin.mk_one,
      one_ne_zero, if_false] using h1

namespace Gluing.MarkedDisc

variable {n : ℕ} {D : MarkedDisc k n} {G : FramedTarget} {r : Vec} {top : EndOperator}
  {C : Fin k → EndOperator} {s : Fin k → Vec} {σ : ℤˣ}

/-- **Signed discs with motions as unknowns.**  The unknowns of the linearised equation of a signed
disc may be motions of the domain that are cut off about the punctures; the sign for the equations
of the disc is that of the disc and of their values on the symmetries. -/
theorem IsSigned.exists_cutProblem (h : D.IsSigned G r top C σ) (hn : 0 < n)
    (hV : IsSetting 𝒯 L R V) (hG : G.IsTame L) (hL : G.SpansVelocities L) (hT : D.target ∈ 𝒯)
    (hD : StrictMono D.point) (hw : IsEndDisc D.target L R V D.point c e D.map)
    {κ : Option (Fin k) → ℝ}
    (hκ : ∀ i, κ (some i) ≠ 0 ∧ ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
      V.map (e i) (a * z) = scaleFibre (a ^ κ (some i)) (V.map (e i) z))
    (htop : top.IsCap r) (hC : ∀ i, (C i).IsCap (s i)) :
    (Matrix.of fun i j => D.read G i (G.symmetries D.point D.map n j)).det ≠ 0 ∧
      ∃ ρ₀ > 0, ∀ ρ ∈ Ioo (0 : ℝ) ρ₀, let P := G.cutProblem κ D.point ρ D.point D.map r
        P.HasIndex n ∧ P.HasEnds top C ∧ P.IsFramedBy (D.read G) ∧ ∀ τ : ℤˣ, 0 < ((τ : ℤ) : ℝ) *
          (Matrix.of fun i j => D.read G i (G.symmetries D.point D.map n j)).det →
            P.HasSign top C (D.read G) (σ * τ) := by
  have hu := hw.isDisc_self hD h.acs_eq
  have hG' := hG.toIsComplex
  have hsmooth (j) := hu.contDiffOn_endVariation hG' j
  have hc := FramedTarget.cutoffRadius_pos hD.injective
  have hsol : G.IsSolution D.point D.map r (G.scalingField D.point D.map) := by
    by_cases hn3 : n = 3
    · subst hn3
      exact h.isSolution 1
    · have h1 := h.isSolution ⟨0, hn⟩
      rwa [FramedTarget.symmetries, if_neg hn3] at h1
  have hread {ξ : ℂ → Vec} (i) (hξ : ∀ z ∈ (D.form i).support, ξ z = 0) : D.read G i ξ = 0 :=
    Finset.sum_eq_zero fun z hz => by simp [hξ z hz]
  have hend (i j) : ∀ z ∈ (D.form i).support, G.endVariation D.point D.map j z = 0 := fun z hz => by
    rw [FramedTarget.endVariation, Real.smoothTransition.zero_of_nonpos, zero_smul]
    rw [sub_nonpos, le_div_iff₀ hc]
    exact (h.form_mem i z hz _).le
  have hnil {α : Type} {m : ℕ} (f : Fin m → α) (g : Fin (0 * 2) → α) : Fin.append f g = f :=
    funext (Fin.append_left f g)
  refine ⟨?_, FramedTarget.cutoffRadius D.point, hc, fun ρ hρ => ?_⟩
  · have h1 := h.hasSign.det_ne_zero (m := 0 * 2) hsmooth h.isSolution
      (ζ := G.endVariation D.point D.map) (fun j => by
        rw [sub_self]
        exact (discSectionSpace D.point (G.boundaryFrame D.map) r).zero_mem) (η := Fin.elim0)
      (fun l => l.elim0) (Q := D.read G) fun i j => hread i (hend i j)
    simp only [hnil] at h1
    exact h1 h.isFramedBy
  · have hb (i j) (hij : i ≠ j) : 4 * ρ < |D.point i - D.point j| := by
      linarith [FramedTarget.four_mul_cutoffRadius_lt hD.injective i j hij, hρ.2]
    have hx (i) : |D.point i - D.point i| < ρ := by simpa using hρ.1
    have hsec := hw.cutVariation_sub_mem hV hT hG hL hD h.acs_eq hsol hκ hρ.1 hb
    have hcut (i j) : ∀ z ∈ (D.form i).support,
        G.cutVariation κ D.point ρ D.point D.map j z = 0 := fun z hz => by
      rw [FramedTarget.cutVariation, FramedTarget.motionField, FramedTarget.field,
        bump_eq_zero hρ.1 (by linarith [h.form_mem i z hz j.divNat, hρ.2]), zero_smul, map_zero,
        map_zero, ite_self]
    have himage := FramedTarget.image_cutProblem_mem (κ := κ) (r := r) hu hG' hρ.1 hb hx
    have hends := FramedTarget.hasEnds_cutProblem (κ := κ) hu hG' hρ.1 hb hx h.hasEnds
    have hframed : (G.cutProblem κ D.point ρ D.point D.map r).IsFramedBy (D.read G) := by
      refine h.isFramedBy.of_image (c := 1) (fun _ => one_ne_zero) hsec
        (fun i j => hread i fun z hz => by
          rw [Pi.sub_apply, hcut i j z hz, hend i j z hz, sub_zero]) (fun j => ?_) himage
      have h1 := dbarOperator_add (B := G.potential D.map) (hsmooth j) (hsec j).2.1
      rw [add_sub_cancel] at h1
      exact h1.trans (congrArg (· + _) (one_smul ℝ _).symm)
    refine ⟨h.hasIndex.of_image himage, hends, hframed, fun τ hτ => ?_⟩
    have h1 := h.hasSign.addUnknowns (m := 0) (τ := τ) h.hasIndex htop hC h.hasEnds hsmooth
      h.isSolution hsec (η := Fin.elim0) (fun l => l.elim0) (Q := D.read G)
        fun i j => hread i (hcut i j)
    rw [hnil, hnil] at h1
    exact h1 hends hframed hτ

end Gluing.MarkedDisc

end KnotContact

end

