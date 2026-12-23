/-
Signs of operators beside partners while the complex structures change.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.MovedPartners
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SquareSigns

/-!
# Partners over squares of complex structures

The limits of partners may move only strongly along a path, and so do the limits on both copies.  If
the complex structures are changed between both ends of the path, then the signs at both ends are
compared along the partners.

## Main result

* `FurtherProofs.InstantonKnot.AreCopiesSigns.agreeAlong_besidePath_of_square`: signs which agree
  with complex ones **agree along partners** for other complex structures.
-/

open Filter Set Topology
open AffineMap (lineMap_apply_module')

open private IsCopiesStructure.eq from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SquareSigns

noncomputable section

namespace FurtherProofs.InstantonKnot

section Strong

/-- Operators which move strongly over a compact space have continuous values along sections. -/
private theorem continuous_apply_of_strong {Y E F : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {X : Y → E →L[ℝ] F} (hX : ∀ e, Continuous fun y => X y e) {x : Y → E}
    (hx : Continuous x) : Continuous fun y => X y (x y) := by
  obtain ⟨c, hc⟩ := banach_steinhaus (g := X) fun e => by
    obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn (hX e).continuousOn
    exact ⟨c, fun y => hc y (mem_univ y)⟩
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  have h1 : Tendsto (fun y => X y (x y - x y₀)) (𝓝 y₀) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun y => c * ‖x y - x y₀‖)
      (fun y => (X y).le_of_opNorm_le (hc y) _) ?_
    have h1 : Continuous fun y => c * ‖x y - x y₀‖ := by fun_prop
    simpa using h1.tendsto y₀
  simpa [ContinuousAt] using h1.add ((hX (x y₀)).tendsto y₀)

variable {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup K'] [InnerProductSpace ℝ K'] [CompleteSpace K'] {W : Type*}
  [TopologicalSpace W] [CompactSpace W]

/-- The paths of limits move strongly if the limits do. -/
private theorem continuous_besidePath_apply {J C : W → WithLp 2 (K × K') →L[ℝ] WithLp 2 (K × K')}
    (hJ : Continuous J) (hC : Continuous C) {p : W → unitInterval → K →L[ℝ] K}
    (hp : ∀ k, Continuous fun y : W × unitInterval => p y.1 y.2 k)
    {q : W → unitInterval → K' →L[ℝ] K'}
    (hq : ∀ k, Continuous fun y : W × unitInterval => q y.1 y.2 k) (k : WithLp 2 (K × K')) :
    Continuous fun y : W × unitInterval => besidePath (J y.1) (C y.1) (p y.1) (q y.1) y.2 k := by
  have h1 {a : unitInterval → ℝ} (ha : Continuous a) :
      Continuous fun y : W × unitInterval => projIcc 0 1 zero_le_one (a y.2) :=
    continuous_projIcc.comp (ha.comp continuous_snd)
  have h2 := continuous_fst.prodMk (h1 (a := fun z => 2 * z) (by fun_prop))
  have h3 := h1 (a := fun z => 2 * z - 1) (by fun_prop)
  let β (y : W × unitInterval) : WithLp 2 (K × K') →L[ℝ] WithLp 2 (K × K') :=
    termSum (p y.1 (projIcc 0 1 zero_le_one (2 * y.2 : ℝ)))
      (q y.1 (projIcc 0 1 zero_le_one (2 * y.2 : ℝ)))
  have h4 (k : WithLp 2 (K × K')) : Continuous fun y => β y k :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ K K').symm.continuous.comp
      (((hp k.fst).comp h2).prodMk ((hq k.snd).comp h2))
  have h5 := hJ.comp (continuous_fst (X := W) (Y := unitInterval))
  have h6 := hC.comp (continuous_fst (X := W) (Y := unitInterval))
  have h7 := continuous_apply_of_strong h4 (h5.clm_apply (continuous_const (y := k)))
  have h8 : Continuous fun y : W × unitInterval => β y k + (projIcc 0 1 zero_le_one
      (2 * y.2 - 1 : ℝ) / 2 : ℝ) • (-(J y.1 (β y (J y.1 k)) + J y.1 (C y.1 k)) - β y k) :=
    (h4 k).add (((continuous_subtype_val.comp h3).div_const 2).smul
      (((h5.clm_apply h7).add (h5.clm_apply (h6.clm_apply continuous_const))).neg.sub (h4 k)))
  refine h8.congr fun y => ?_
  simp [besidePath, linearTerm, conjugateTerm, lineMap_apply_module', β, add_comm]

variable {S S' : W → Type*} [∀ w, NormedAddCommGroup (S w)] [∀ w, InnerProductSpace ℝ (S w)]
  [∀ w, NormedAddCommGroup (S' w)] [∀ w, InnerProductSpace ℝ (S' w)]

/-- The paths of limits move strongly if the limits and the spaces of values do. -/
private theorem continuous_besidePath_family_apply {A : ∀ w, S w ≃L[ℝ] K} {A' : ∀ w, S' w ≃L[ℝ] K'}
    {J C : ∀ w, WithLp 2 (S w × S' w) →L[ℝ] WithLp 2 (S w × S' w)}
    (hJ : Continuous fun w => (pairEquiv (A w) (A' w)).arrowCongr (pairEquiv (A w) (A' w)) (J w))
    (hC : Continuous fun w => (pairEquiv (A w) (A' w)).arrowCongr (pairEquiv (A w) (A' w)) (C w))
    {p : ∀ w, unitInterval → S w →L[ℝ] S w}
    (hp : ∀ k, Continuous fun y : W × unitInterval => (A y.1).arrowCongr (A y.1) (p y.1 y.2) k)
    {q : ∀ w, unitInterval → S' w →L[ℝ] S' w}
    (hq : ∀ k, Continuous fun y : W × unitInterval => (A' y.1).arrowCongr (A' y.1) (q y.1 y.2) k)
    (k : WithLp 2 (K × K')) :
    Continuous fun y : W × unitInterval => (pairEquiv (A y.1) (A' y.1)).arrowCongr
      (pairEquiv (A y.1) (A' y.1)) (besidePath (J y.1) (C y.1) (p y.1) (q y.1) y.2) k := by
  have h1 := continuous_besidePath_apply hJ hC (p := fun w z => (A w).arrowCongr (A w) (p w z)) hp
    (q := fun w z => (A' w).arrowCongr (A' w) (q w z)) hq k
  exact h1.congr fun y => congrArg (fun T : WithLp 2 (K × K') →L[ℝ] WithLp 2 (K × K') => T k)
    (arrowCongr_besidePath (A y.1) (A' y.1) (J y.1) (C y.1) (p y.1) (q y.1) y.2).symm

end Strong

variable {H H' K K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup K]
  [InnerProductSpace ℝ K] [CompleteSpace K] [NormedAddCommGroup K'] [InnerProductSpace ℝ K']
  [CompleteSpace K'] {W : Type*} [TopologicalSpace W] {S S' : W → Type*}
  [∀ w, NormedAddCommGroup (S w)] [∀ w, InnerProductSpace ℝ (S w)] [∀ w, CompleteSpace (S w)]
  [∀ w, NormedAddCommGroup (S' w)] [∀ w, InnerProductSpace ℝ (S' w)] [∀ w, CompleteSpace (S' w)]
  {A : ∀ w, S w ≃L[ℝ] K} {A' : ∀ w, S' w ≃L[ℝ] K'} {σ : ℝ} {hσ : σ * σ = 1}
  {R : PathOperator H} {G : ∀ w, PathOperator (S w)} {R' : PathOperator H'}
  {G' : ∀ w, PathOperator (S' w)}
  {J C : ∀ w, Copies H (S w) H' (S' w) →L[ℝ] Copies H (S w) H' (S' w)}
  {f : ∀ w, (unitInterval → Copies H (S w) H' (S' w) →L[ℝ] Copies H (S w) H' (S' w)) →
    BorderFunction (SquarePaths (Copies H (S w) H' (S' w)))
      (SquarePaths (Copies H (S w) H' (S' w)))} {a b : ℝ}

/-- **Signs which agree with complex ones** agree along partners whose limits move strongly, and
which become complex linear for other complex structures between both ends of the path. -/
theorem AreCopiesSigns.agreeAlong_besidePath_of_square (hf : AreCopiesSigns A A' hσ R G R' G' J C f)
    (hJ : AreCopiesStructures A A' R G R' G' J C) (ha : a ≠ 0) (hb : b ≠ 0) (hR : IsStatic a R)
    (hG : ∀ w, IsStatic b (G w)) (hR' : IsStatic a R') (hG' : ∀ w, IsStatic b (G' w))
    (hGc : Continuous fun w => operatorEquiv (A w) (G w))
    (hGc' : Continuous fun w => operatorEquiv (A' w) (G' w)) {ℓ : unitInterval → W}
    (hℓ : Continuous ℓ)
    {J₁ C₁ : ∀ y : unitInterval × unitInterval, Copies H (S (ℓ y.1)) H' (S' (ℓ y.1)) →L[ℝ]
      Copies H (S (ℓ y.1)) H' (S' (ℓ y.1))}
    (h₁ : AreCopiesStructures (fun y => A (ℓ y.1)) (fun y => A' (ℓ y.1)) R (fun y => G (ℓ y.1)) R'
      (fun y => G' (ℓ y.1)) J₁ C₁)
    (hJ₁ : ∀ v, J₁ (v, 0) = J (ℓ v)) (h₁₀ : ∀ s, J₁ (0, s) = J (ℓ 0))
    (h₁₁ : ∀ s, J₁ (1, s) = J (ℓ 1))
    {p : ∀ v, unitInterval → WithLp 2 (H × S (ℓ v)) →L[ℝ] WithLp 2 (H × S (ℓ v))}
    {q : ∀ v, unitInterval → WithLp 2 (H' × S' (ℓ v)) →L[ℝ] WithLp 2 (H' × S' (ℓ v))}
    (h : ∀ v, ArePartnerPaths (greenSum R (G (ℓ v))) (greenSum R' (G' (ℓ v))) (J₁ (v, 1))
      (C₁ (v, 1)) (p v) (q v))
    (hp : ∀ k, Continuous fun y : unitInterval × unitInterval =>
      (pairEquiv (.refl ℝ H) (A (ℓ y.1))).arrowCongr (pairEquiv (.refl ℝ H) (A (ℓ y.1)))
        (p y.1 y.2) k)
    (hp₀ : Continuous fun v => (pairEquiv (.refl ℝ H) (A (ℓ v))).arrowCongr
      (pairEquiv (.refl ℝ H) (A (ℓ v))) (p v 0))
    (hq : ∀ k, Continuous fun y : unitInterval × unitInterval =>
      (pairEquiv (.refl ℝ H') (A' (ℓ y.1))).arrowCongr (pairEquiv (.refl ℝ H') (A' (ℓ y.1)))
        (q y.1 y.2) k)
    (hq₀ : Continuous fun v => (pairEquiv (.refl ℝ H') (A' (ℓ v))).arrowCongr
      (pairEquiv (.refl ℝ H') (A' (ℓ v))) (q v 0)) :
    AgreeAlong (fun v => copiesEquiv H H' (A (ℓ v)) (A' (ℓ v))) σ
      (fun v => copiesGreen R (G (ℓ v)) R' (G' (ℓ v))) (fun v => termSum (p v 0) (q v 0))
        (f (ℓ 0) (besidePath (J (ℓ 0)) (C (ℓ 0)) (p 0) (q 0)))
          (f (ℓ 1) (besidePath (J (ℓ 1)) (C (ℓ 1)) (p 1) (q 1))) := by
  have h2 := h₁.continuous_structure.comp (f := fun v : unitInterval => (v, 1)) (by fun_prop)
  have h3 := h₁.continuous_term.comp (f := fun v : unitInterval => (v, 1)) (by fun_prop)
  have h4 (v) := (h₁.isCopiesStructure (v, 1)).isComplexFor ha hb hR (hG _) hR' (hG' _)
  have h5 := hf.agreeAlong_of_square hJ ha hb hR hG hR' hG' hGc hGc' hℓ h₁ hJ₁ h₁₀ h₁₁
    (x := fun v => besidePath (J₁ (v, 1)) (C₁ (v, 1)) (p v) (q v)) (fun k => ?_) ?_ fun v =>
      ⟨continuous_besidePath (h v).continuous_fst (h v).continuous_snd, (h v).isInvertible (h4 v),
        by rw [besidePath_one]; exact (h4 v).conjugateTerm_linearTerm _⟩
  · have hC₁ (v) (h : J₁ (v, 1) = J (ℓ v)) : C₁ (v, 1) = C (ℓ v) :=
      IsCopiesStructure.eq (h₁.isCopiesStructure (v, 1)) (hJ.isCopiesStructure (ℓ v)) h ha hb hR
        (hG _) hR' (hG' _)
    simp only [besidePath_zero] at h5
    rw [h₁₀, h₁₁, hC₁ 0 (h₁₀ 1), hC₁ 1 (h₁₁ 1)] at h5
    exact h5
  · exact continuous_besidePath_family_apply (A := fun v => pairEquiv (.refl ℝ H) (A (ℓ v)))
      (A' := fun v => pairEquiv (.refl ℝ H') (A' (ℓ v))) h2 h3 hp hq k
  · simp only [besidePath_zero]
    exact continuous_termSum hp₀ hq₀

end FurtherProofs.InstantonKnot
