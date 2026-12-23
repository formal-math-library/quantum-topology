/-
The sign of a turned framed strip along a turned path of operators.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Exists
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.FieldOperators
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.PushTransport
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Correspondence
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.EndRates
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Potential
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.ScaledPaths

/-!
# The sign of a turned framed strip

Let the structures of a framed strip at the height be those of a family at the dual height at the
turned points, and let terms along the family have the limits of the ends.  The turned terms make
with the scalings of the strip framed strips and their operators are the conjugates by the turn of
the operators at the dual height, in isomorphisms that vary continuously with the structures.  So
the sign of a turned border is computed by the turn of the model at the parameter zero.

## Main results

* `FloerTheory.RectangleSigns.continuousOn_changeFields`: the isomorphisms vary continuously.
* `FloerTheory.RectangleSigns.isFramedStrip_turned`: the turned terms.
* `FloerTheory.RectangleSigns.rectangleFramedSign_turned`: **the sign of a turned strip**.
-/

open Set Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.Punctured
open Complex (equivRealProdCLM)
open ContinuousLinearMap (IsFredholm)
open scoped Real Topology ENNReal ContDiff

noncomputable section

namespace FloerTheory.RectangleSigns

section Conjugate

variable {W E W' E' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup W']
  [NormedSpace ℝ W'] [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- A transport carried by fixed isomorphisms and a continuous family that starts at the
identity. -/
theorem isBanachTransport_push_family {e : W' ≃L[ℝ] W} {q Q : E' ≃L[ℝ] E} {R : ℝ → E ≃L[ℝ] E}
    (hRc : ContinuousOn (fun τ => (R τ : E →L[ℝ] E)) (Icc 0 1))
    (hR0 : R 0 = ContinuousLinearEquiv.refl ℝ E) (hR1 : ∀ w, R 1 (q w) = Q w)
    {D : ℝ → W' →L[ℝ] E'} (hDc : ContinuousOn D (Icc 0 1)) {N : ℝ → W →L[ℝ] E}
    (hN : ∀ τ ∈ Icc (0 : ℝ) 1, N τ = conjOperator (ContinuousLinearEquiv.refl ℝ W) (R τ)
      ((q : E' →L[ℝ] E).comp ((D τ).comp (e.symm : W →L[ℝ] W'))))
    (hF : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (N τ)) {g₀ g : Border W' E'}
    (hg₀ : g₀.IsFraming (D 0) ⊤ ⊤ (boundedForms W'))
    (hg : g.IsFraming (D 1) ⊤ ⊤ (boundedForms W')) {σ : ℤ}
    (hσ : TransportSign (fun τ => ⇑(D τ)) ((⊤ : Submodule ℝ W') : Set W')
      (⊤ : Submodule ℝ E') (boundedForms W') g₀ g σ) :
    ContinuousOn N (Icc 0 1) ∧
      ((operatorEquiv e q).push g₀).IsFraming (N 0) ⊤ ⊤ (boundedForms W) ∧
      ((operatorEquiv e Q).push g).IsFraming (N 1) ⊤ ⊤ (boundedForms W) ∧
      IsBanachTransport N ((operatorEquiv e q).push g₀) ((operatorEquiv e Q).push g) σ ∧
      N 0 = (q : E' →L[ℝ] E).comp ((D 0).comp (e.symm : W →L[ℝ] W')) := by
  set L : ℝ → W →L[ℝ] E := fun τ =>
    (q : E' →L[ℝ] E).comp ((D τ).comp (e.symm : W →L[ℝ] W')) with hL
  have hLc : ContinuousOn L (Icc 0 1) :=
    continuousOn_const.clm_comp (hDc.clm_comp continuousOn_const)
  have hLF : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (L τ) := fun τ hτ => by
    have h : L τ = conjOperator (ContinuousLinearEquiv.refl ℝ W) (R τ).symm (N τ) := by
      refine ContinuousLinearMap.ext fun u => ?_
      simp [hN τ hτ, hL, conjOperator]
    rw [h]
    exact (FloerAnalysis.isFredholm_equiv_comp (hF τ hτ) _ _).1
  have hi : ∀ t u, L t ((operatorEquiv e q).unknown u) = (operatorEquiv e q).rhs (D t u) :=
    fun t u => by simp [hL, operatorEquiv]
  have h₀ := ((operatorEquiv e q).isFraming_push_iff (hi 0) g₀).2 hg₀
  have h₁ := ((operatorEquiv e q).isFraming_push_iff (hi 1) g).2 hg
  have e₁ : conjBorder (ContinuousLinearEquiv.refl ℝ W) (R 1) ((operatorEquiv e q).push g) =
      (operatorEquiv e Q).push g :=
    push_push (operatorEquiv e q) (conjBorderEquiv (ContinuousLinearEquiv.refl ℝ W) (R 1))
      (operatorEquiv e Q) hR1 (fun _ => rfl) g
  have e₀ : conjBorder (ContinuousLinearEquiv.refl ℝ W) (R 0) ((operatorEquiv e q).push g₀) =
      (operatorEquiv e q).push g₀ := by
    rw [hR0]
    exact push_push (operatorEquiv e q) (conjBorderEquiv (ContinuousLinearEquiv.refl ℝ W)
      (ContinuousLinearEquiv.refl ℝ E)) (operatorEquiv e q) (fun _ => rfl) (fun _ => rfl) g₀
  have ht := transportSign_push_family (P := fun _ => ContinuousLinearEquiv.refl ℝ W) (Q := R)
    continuousOn_const hRc hLF hLc h₀ h₁
    ((operatorEquiv e q).transportSign_push (fun _ _ _ _ => trivial) trivial hi hσ)
  rw [e₁, e₀] at ht
  refine ⟨(hRc.clm_comp (hLc.clm_comp continuousOn_const)).congr hN, ?_, ?_,
    transportSign_congr (fun τ hτ u _ => (congrArg (fun T => T u) (hN τ hτ)).symm) ht, ?_⟩
  · rw [← e₀, hN 0 (left_mem_Icc.2 zero_le_one)]
    exact (isFraming_conjBorder _ _).2 h₀
  · rw [← e₁, hN 1 (right_mem_Icc.2 zero_le_one)]
    exact (isFraming_conjBorder _ _).2 h₁
  · rw [hN 0 (left_mem_Icc.2 zero_le_one), hR0]
    ext u
    simp [conjOperator]

end Conjugate

variable {d : ℕ} {h h' : ℝ} {T T' : ℂ → ℂ}

/-- Fields of one class have one change of the right-hand sides. -/
theorem changeFields_congr {A A' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hT : IsWeightChange ({0, h} : Finset ℝ) {0, h'} T T')
    (hA : IsPuncturedTerm fun x => A x - Gauge.mulI d)
    (hA' : IsPuncturedTerm fun x => A' x - Gauge.mulI d)
    (he : ∀ x ∈ interior strip, A x = A' x) (f : RectangleE d h') :
    changeFields hT hA f = changeFields hT hA' f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_changeFields hT hA f, coeFn_changeFields hT hA' f,
    ae_mem_interior ({0, h} : Finset ℝ)] with x h₁ h₂ hx
  rw [h₁, h₂, he x hx]

/-- **The changes of the right-hand sides vary continuously** with the structures. -/
theorem continuousOn_changeFields {Z : Type*} [TopologicalSpace Z] {S : Set Z}
    {A : Z → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hT : IsWeightChange ({0, h} : Finset ℝ) {0, h'} T T') (hA : IsFieldContinuous A S)
    (hAt : ∀ z ∈ S, IsPuncturedTerm fun x => A z x - Gauge.mulI d)
    {L : Z → RectangleE d h' →L[ℝ] RectangleE d h}
    (hL : ∀ z (hz : z ∈ S), ∀ f, L z f = changeFields hT (hAt z hz) f) :
    ContinuousOn L S := by
  have h0 : IsPuncturedTerm fun x : ℝ × ℝ =>
      (fun _ => (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) x - Gauge.mulI d :=
    ⟨continuousOn_const, ‖(0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) - Gauge.mulI d‖, fun _ _ => le_rfl⟩
  have h1 : IsPuncturedTerm fun x : ℝ × ℝ =>
      (fun _ => ContinuousLinearMap.id ℝ (Fin d → ℂ)) x - Gauge.mulI d :=
    ⟨continuousOn_const, ‖ContinuousLinearMap.id ℝ (Fin d → ℂ) - Gauge.mulI d‖, fun _ _ => le_rfl⟩
  have hAt' : ∀ z ∈ S, IsPuncturedTerm (A z) := fun z hz => by
    obtain ⟨M, hM⟩ := exists_norm_le_of_isPuncturedTerm (hAt z hz)
    exact ⟨((hAt z hz).continuousOn.add continuousOn_const).congr
      fun x _ => (sub_add_cancel _ _).symm, M, hM⟩
  set S₀ : RectangleE d h' →L[ℝ] RectangleE d h := changeFields hT h0
  set S₁ : RectangleE d h' →L[ℝ] RectangleE d h := changeFields hT h1
  refine ((continuousOn_const (c := S₀)).add
    ((hA.continuousOn_multiplier hAt').clm_comp (continuousOn_const (c := S₁ - S₀)))).congr
    fun z hz => ContinuousLinearMap.ext fun f => Lp.ext ?_
  rw [hL z hz f]
  filter_upwards [coeFn_changeFields hT (hAt z hz) f, coeFn_changeFields hT h0 f,
    coeFn_changeFields hT h1 f, Lp.coeFn_add (S₀ f) (multiplier h (A z) ((S₁ - S₀) f)),
    coeFn_multiplier (hAt' z hz) ((S₁ - S₀) f), Lp.coeFn_sub (S₁ f) (S₀ f)]
    with x e₁ e₂ e₃ e₄ e₅ e₆
  simp only [Pi.add_apply, add_apply, ContinuousLinearMap.comp_apply]
  rw [e₁, e₄, Pi.add_apply, e₅, sub_apply, e₆, Pi.sub_apply, e₂, e₃]
  simp [conjAction_apply, sub_eq_add_neg]

/-- **A term with limits in the ends makes a framed strip** with the scalings of the structures of
one. -/
theorem isFramedStrip_scaled_of_limits {K' : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {B' T₁ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {ψ : Fin 4 → Fin d → ℝ}
    (hK' : IsFramedStrip ({0, h} : Finset ℝ) K' B' (ψ 3) (ψ 0) (cornerEnds h ψ))
    (hh : 1 / 5 ≤ h) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hcont : ContinuousOn T₁ (puncturedStrip ({0, h} : Finset ℝ)))
    (key : ∀ j, Tendsto (rectangleEndTerm h (fun x => K' (τ, x)) T₁ j)
      (𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter j) (𝓝 (diagI (ψ j)))) :
    IsFramedStrip ({0, h} : Finset ℝ) (scaledFamily K' τ) T₁ (ψ 3) (ψ 0) (cornerEnds h ψ) := by
  have hk0 : 0 < h := pos_of_fifth_le hh
  have hS := isFramedStrip_scaled hK' (isSpaced_pair hh) hτ
  have hat : ∀ {l : Filter ℝ} {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {a : Fin d → ℝ},
      Tendsto A (𝓟 (Icc (0 : ℝ) 1) ×ˢ l) (𝓝 (diagI a)) → ∀ s ∈ Icc (0 : ℝ) 1,
        Tendsto A ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 (diagI a)) := fun hA s _ =>
    hA.mono_left (prod_mono (show 𝓝[Icc (0 : ℝ) 1] s ≤ 𝓟 (Icc 0 1) from inf_le_right) le_rfl)
  have hpull : ∀ (c : ℝ) (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      cornerPullTerm c (scaledFamily K' τ) B = cornerPullTerm c (fun q => K' (τ, q.2)) B :=
    fun c B => funext fun w => by simp [cornerPullTerm, scaledFamily]
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  have k3 := key 3
  simp only [rectangleEndTerm, rectangleEndFilter, Matrix.cons_val] at k0 k1 k2 k3
  obtain ⟨Jt, hJt⟩ := hS.top
  obtain ⟨Jb, hJb⟩ := hS.bot
  refine
    { sq := hS.sq
      start := hS.start
      tamed := hS.tamed
      contDiffOn := hS.contDiffOn
      continuousOn_term := hcont
      top := ⟨Jt, { hJt with tendsto_term := hat k3 }⟩
      bot := ⟨Jb, { hJb with tendsto_term := hat k0 }⟩
      corner := fun c => ?_ }
  obtain ⟨Jc, hJc⟩ := hS.corner c
  refine ⟨Jc, { hJc with tendsto_term := ?_ }⟩
  rw [hpull]
  obtain ⟨c, hc⟩ := c
  rcases Finset.mem_insert.1 hc with rfl | hc'
  · simpa [cornerEnds, diagI] using hat k1
  · obtain rfl := Finset.mem_singleton.1 hc'
    simpa [cornerEnds, hk0.ne', diagI] using hat k2

variable {k : ℝ} {φ : Fin 4 → Fin d → ℝ}
  {K K' : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {C : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  (hK' : IsFramedStrip ({0, k} : Finset ℝ) K' B' (turnedEnds φ 3) (turnedEnds φ 0)
    (cornerEnds k (turnedEnds φ)))
  (hKK : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ puncturedStrip ({0, k} : Finset ℝ),
    K' (τ, x) = K (τ, holoMap (turnStrip k) x))
include hK' hKK

/-- **The turned terms make framed strips** with the scalings of the turned structures. -/
theorem isFramedStrip_turned (hk : 1 / 5 ≤ k) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hCc : ContinuousOn (C τ) (puncturedStrip ({0, dualHeight k} : Finset ℝ)))
    (hlim : ∀ j, Tendsto (rectangleEndTerm (dualHeight k) (fun y => K (τ, y)) (C τ) j)
      (𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter j) (𝓝 (diagI (φ j)))) :
    IsFramedStrip ({0, k} : Finset ℝ) (scaledFamily K' τ)
      (turnedTerm (turnStrip k) (turnDeriv k) (fun x => K' (τ, x)) (C τ))
      (turnedEnds φ 3) (turnedEnds φ 0) (cornerEnds k (turnedEnds φ)) := by
  have hk0 : 0 < k := pos_of_fifth_le hk
  have hC := isSpaced_pair hk
  obtain ⟨M, hM⟩ := exists_bound_family hK' hC
  obtain ⟨R, -, hR⟩ := exists_rectangleEndLine hk0 0
  have hmem : ∀ j, ∀ᶠ w in 𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter j,
      rectangleEndLine k j w ∈ puncturedStrip ({0, k} : Finset ℝ) := fun j => by
    filter_upwards [prod_mem_prod (mem_principal_self _) (rectangleEndTimes_mem R j).2.1]
      with w hw
    exact rectangleStrip_eq k ▸ (hR j w hw).1
  have key : ∀ j, Tendsto (rectangleEndTerm k (fun x => K' (τ, x))
      (turnedTerm (turnStrip k) (turnDeriv k) (fun x => K' (τ, x)) (C τ)) j)
      (𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter j) (𝓝 (diagI (turnedEnds φ j))) := by
    intro j
    have hpure : ∀ {m : Filter (ℝ × ℝ)} {F : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
        {X : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
        Tendsto (fun q : Unit × ℝ × ℝ => F q.2) ((pure () : Filter Unit) ×ˢ m) (𝓝 X) ↔
          Tendsto F m (𝓝 X) := fun {m F X} => by
      rw [pure_prod, tendsto_map'_iff]
      rfl
    have := hpure.1 (tendsto_turnedTerm_ends (l := (pure () : Filter Unit)) (K := fun _ => k)
      (k₀ := k) tendsto_const_nhds hk0 (M := M) (L := fun _ y => K (τ, y)) (B := fun _ => C τ)
      (A := fun j => diagI (φ j)) j ?_ (hpure.2 (hlim (j + 1))))
    · have hsign : turnEndSign j • diagI (φ (j + 1)) = diagI (turnedEnds φ j) := by
        ext v i
        fin_cases j <;> simp [turnEndSign, turnedEnds, diagI]
      rw [hsign] at this
      refine this.congr' ?_
      filter_upwards [hmem j] with w hw
      have e := hKK τ hτ _ hw
      fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, rectangleEndLine, rectangleEndTerm,
          Matrix.cons_val, id] at e ⊢ <;>
        simp only [turnedTerm, cornerPullTerm, e]
    · rw [pure_prod]
      refine eventually_map.2 ((hmem j).mono fun w hw => ?_)
      simp only [← hKK τ hτ _ hw]
      exact ⟨hM τ hτ _ hw, hK'.sq τ hτ _ hw⟩
  have hT : ContinuousOn (holoMap (turnStrip k)) (puncturedStrip ({0, k} : Finset ℝ)) :=
    continuousOn_holoMap_turnStrip k
  have hd : ContinuousOn (fun x => turnDeriv k (equivRealProdCLM.symm x))
      (puncturedStrip ({0, k} : Finset ℝ)) :=
    (continuousOn_const.add (continuousOn_cornerDeriv (C := ({0, k} : Finset ℝ)) (c := k)
      (by simp))).neg
  have hcont : ContinuousOn (turnedTerm (turnStrip k) (turnDeriv k) (fun x => K' (τ, x)) (C τ))
      (puncturedStrip ({0, k} : Finset ℝ)) :=
    (((Complex.continuous_re.comp_continuousOn hd).smul continuousOn_const).sub
      ((Complex.continuous_im.comp_continuousOn hd).smul (continuousOn_slice hK' hτ))).clm_comp
      (hCc.comp hT (mapsTo_turnStrip_puncturedStrip hk0))
  exact isFramedStrip_scaled_of_limits hK' hk hτ hcont key

/-- The turned operators are the turn of those at the dual height, in continuous isomorphisms
that are the identity at the parameter zero. -/
theorem exists_turnIso (hk : 1 / 5 ≤ k) (hk' : 1 / 5 ≤ dualHeight k)
    (hA : ∀ τ ∈ Icc (0 : ℝ) 1, IsPuncturedTerm fun y => K (τ, y) - Gauge.mulI d)
    (hB : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsPuncturedTerm fun y => scale ({0, dualHeight k} : Finset ℝ) y • C τ y)
    (hstrip : ∀ τ ∈ Icc (0 : ℝ) 1, IsFramedStrip ({0, k} : Finset ℝ) (scaledFamily K' τ)
      (turnedTerm (turnStrip k) (turnDeriv k) (fun x => K' (τ, x)) (C τ))
      (turnedEnds φ 3) (turnedEnds φ 0) (cornerEnds k (turnedEnds φ)))
    {Q : RectangleE d (dualHeight k) ≃L[ℝ] RectangleE d k}
    (hQ : ∀ f, ⇑(Q f) =ᵐ[puncturedMeasure ({0, k} : Finset ℝ)] fun x =>
      conjAction (K' (1, x))
        (changeFactor ({0, k} : Finset ℝ) {0, dualHeight k} (turnStrip k) (turnDeriv k) x)
        (f (holoMap (turnStrip k) x))) :
    ∃ R : ℝ → RectangleE d k ≃L[ℝ] RectangleE d k,
      ContinuousOn (fun τ => (R τ : RectangleE d k →L[ℝ] RectangleE d k)) (Icc 0 1) ∧
      R 0 = ContinuousLinearEquiv.refl ℝ _ ∧
      (∀ w, R 1 (turnTarget (pos_of_fifth_le hk) w) = Q w) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, rectangleFieldMap hk (fun x => K' (τ, x))
          (turnedTerm (turnStrip k) (turnDeriv k) (fun x => K' (τ, x)) (C τ)) =
        conjOperator (ContinuousLinearEquiv.refl ℝ _) (R τ)
          ((turnTarget (d := d) (pos_of_fifth_le hk) : _ →L[ℝ] _).comp
            ((rectangleFieldMap hk' (fun y => K (τ, y)) (C τ)).comp
              ((turnSections (d := d) hk hk').symm : _ →L[ℝ] RectangleW d hk'))) := by
  have hk0 : 0 < k := pos_of_fifth_le hk
  have hC := isSpaced_pair hk
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hturn : ∀ {τ}, τ ∈ Icc (0 : ℝ) 1 → ∀ x ∈ interior strip,
      K (τ, holoMap (turnStrip k) x) = K' (τ, x) := fun hτ x hx =>
    (hKK _ hτ x (interior_strip_subset hx)).symm
  have hA' : ∀ {τ}, τ ∈ Icc (0 : ℝ) 1 → IsPuncturedTerm fun x => K' (τ, x) - Gauge.mulI d :=
    fun hτ => (isPuncturedTerm_scaled hK' hk hτ).1
  have hsq : ∀ {τ}, τ ∈ Icc (0 : ℝ) 1 → ∀ x ∈ interior strip, ∀ v,
      K' (τ, x) (K' (τ, x) v) = -v := fun hτ x hx => hK'.sq _ hτ x (interior_strip_subset hx)
  have hsq' : ∀ {τ}, τ ∈ Icc (0 : ℝ) 1 → ∀ y ∈ interior strip, ∀ v,
      K (τ, y) (K (τ, y) v) = -v := fun hτ y hy => by
    rw [← turned_field_inverse (A := fun x => K' (_, x)) (A' := fun y => K (_, y))
      (hturn hτ) hy]
    exact hsq hτ _ (by
      rw [mem_interior_strip_iff, holoMap, ContinuousLinearEquiv.symm_apply_apply]
      exact mapsTo_turnBack (mem_interior_strip_iff.1 hy))
  set U : ∀ τ, τ ∈ Icc (0 : ℝ) 1 → RectangleE d (dualHeight k) ≃L[ℝ] RectangleE d k :=
    fun τ hτ => turnFields hk0 (hA' hτ) (hA τ hτ) (hsq hτ) (hsq' hτ) (hturn hτ)
  classical
  set Q₀ := turnTarget (d := d) hk0
  set R : ℝ → RectangleE d k ≃L[ℝ] RectangleE d k := fun τ =>
    if hτ : τ ∈ Icc (0 : ℝ) 1 then Q₀.symm.trans (U τ hτ) else ContinuousLinearEquiv.refl ℝ _
  refine ⟨R, ?_, ?_, fun w => ?_, fun τ hτ => ?_⟩
  · have hF : IsFieldContinuous (fun τ x => K' (τ, x)) (Icc (0 : ℝ) 1) := fun τ₀ hτ₀ ε hε => by
      obtain ⟨δ, hδ, hclose⟩ := exists_close_family hK' hC hε
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds τ₀ hδ)] with τ hτ hd x hx
      exact hclose τ hτ τ₀ hτ₀ hd x (interior_strip_subset hx)
    set L : ℝ → RectangleE d (dualHeight k) →L[ℝ] RectangleE d k := fun τ =>
      if hτ : τ ∈ Icc (0 : ℝ) 1 then (U τ hτ : _ →L[ℝ] _) else 0
    have hL : ContinuousOn L (Icc 0 1) :=
      continuousOn_changeFields (isWeightChange_turnStrip hk0) hF (fun τ hτ => hA' hτ)
        fun τ hτ f => by simp only [L, dif_pos hτ]; rfl
    refine (hL.clm_comp (continuousOn_const (c := (Q₀.symm : RectangleE d k →L[ℝ] _)))).congr
      fun τ hτ => ?_
    simp only [R, L, dif_pos hτ]
    rfl
  · refine ContinuousLinearEquiv.ext (funext fun f => ?_)
    simp only [R, dif_pos i0, ContinuousLinearEquiv.trans_apply]
    conv_rhs => rw [ContinuousLinearEquiv.refl_apply, ← Q₀.apply_symm_apply f]
    exact changeFields_congr (isWeightChange_turnStrip hk0) (hA' i0) (mulI_field_props d).1
      (fun x _ => hK'.start x) _
  · simp only [R, dif_pos i1, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.symm_apply_apply]
    refine Lp.ext ?_
    filter_upwards [coeFn_changeFields (isWeightChange_turnStrip hk0) (hA' i1) w, hQ w]
      with x h₁ h₂
    rw [h₂]
    exact h₁
  · refine ContinuousLinearMap.ext fun ζ => ?_
    obtain ⟨ξ, rfl⟩ := (turnSections hk hk').surjective ζ
    have := rectangleFieldMap_turn (hh := hk) (hh' := hk') (hA' hτ) (hA τ hτ) (hsq hτ) (hsq' hτ)
      (hturn hτ) (hB τ hτ) (isPuncturedTerm_one (hstrip τ hτ) hk).2 ξ
    refine this.trans ?_
    simp only [conjOperator, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply,
      ContinuousLinearEquiv.symm_apply_apply, R, dif_pos hτ, ContinuousLinearEquiv.trans_apply, U]

omit hK' hKK in
/-- At the parameter zero the operator at the dual height is that of the standard structure. -/
theorem rectangleFieldMap_start (hk' : 1 / 5 ≤ dualHeight k)
    (hA : IsPuncturedTerm fun y => K (0, y) - Gauge.mulI d)
    (hK0 : ∀ y ∈ interior strip, K (0, y) = Gauge.mulI d)
    (hC₀ : IsRectanglePotential (dualHeight k) φ (C 0)) :
    rectangleFieldMap hk' (fun y => K (0, y)) (C 0) = rectangleModelMap hk' (C 0) := by
  have hB := hC₀.isPuncturedTerm hk'
  rw [← rectangleFieldMap_mulI hk' _ hB]
  refine ContinuousLinearMap.ext fun ξ => Lp.ext ?_
  filter_upwards [coeFn_rectangleFieldMap (hh := hk') hA hB ξ,
    coeFn_rectangleFieldMap (hh := hk') (A := fun _ => Gauge.mulI d)
      (mulI_field_props d).1 hB ξ,
    ae_mem_interior ({0, dualHeight k} : Finset ℝ)] with y e₁ e₂ hy
  rw [e₁, e₂, hK0 y hy]

omit hK' hKK in
/-- The operator of a turned potential is the turn of that of the potential. -/
theorem rectangleModelMap_turned_comp (hk : 1 / 5 ≤ k) (hk' : 1 / 5 ≤ dualHeight k)
    {B₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB₀ : IsRectanglePotential (dualHeight k) φ B₀) :
    rectangleModelMap hk (turnedPotential k B₀) =
      (turnTarget (d := d) (pos_of_fifth_le hk) : _ →L[ℝ] _).comp ((rectangleModelMap hk' B₀).comp
        ((turnSections (d := d) hk hk').symm : _ →L[ℝ] RectangleW d hk')) := by
  refine ContinuousLinearMap.ext fun ζ => ?_
  obtain ⟨ξ, rfl⟩ := (turnSections hk hk').surjective ζ
  rw [rectangleModelMap_turned hB₀ ξ]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

/-- **The sign of a turned strip.** -/
theorem rectangleFramedSign_turned (hk : 1 / 5 ≤ k) (hk' : 1 / 5 ≤ dualHeight k)
    (hφ : IsGenericEnds φ)
    {s' : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hk → ℤ}
    (hs' : IsRectangleModelSign hk (turnedEnds φ) s')
    (hA : ∀ τ ∈ Icc (0 : ℝ) 1, IsPuncturedTerm fun y => K (τ, y) - Gauge.mulI d)
    (hB : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsPuncturedTerm fun y => scale ({0, dualHeight k} : Finset ℝ) y • C τ y)
    (hCc : ∀ τ ∈ Icc (0 : ℝ) 1,
      ContinuousOn (C τ) (puncturedStrip ({0, dualHeight k} : Finset ℝ)))
    (hlim : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j,
      Tendsto (rectangleEndTerm (dualHeight k) (fun y => K (τ, y)) (C τ) j)
        (𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter j) (𝓝 (diagI (φ j))))
    (hc : ContinuousOn (fun τ => rectangleFieldMap hk' (fun y => K (τ, y)) (C τ)) (Icc 0 1))
    (hC₀ : IsRectanglePotential (dualHeight k) φ (C 0))
    (hone : rectangleFieldMap hk (fun x => K' (1, x))
        (turnedTerm (turnStrip k) (turnDeriv k) (fun x => K' (1, x)) (C 1)) =
      rectangleFramedMap hk K' B' 1)
    {Q : RectangleE d (dualHeight k) ≃L[ℝ] RectangleE d k}
    (hQ : ∀ f, ⇑(Q f) =ᵐ[puncturedMeasure ({0, k} : Finset ℝ)] fun x =>
      conjAction (K' (1, x))
        (changeFactor ({0, k} : Finset ℝ) {0, dualHeight k} (turnStrip k) (turnDeriv k) x)
        (f (holoMap (turnStrip k) x)))
    {g₀ g : RectangleBorder d hk'}
    (hg₀ : IsRectangleFraming g₀ (rectangleModelMap hk' (C 0)))
    (hg : IsRectangleFraming g (rectangleFieldMap hk' (fun y => K (1, y)) (C 1))) {σ : ℤ}
    (hσ : IsBanachTransport
      (fun τ => rectangleFieldMap hk' (fun y => K (τ, y)) (C τ)) g₀ g σ) :
    rectangleFramedSign hk s' K' B' ((operatorEquiv (turnSections hk hk') Q).push g) =
      σ * s' (turnedPotential k (C 0))
        ((operatorEquiv (turnSections hk hk') (turnTarget (pos_of_fifth_le hk))).push g₀) := by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hstrip := fun τ hτ => isFramedStrip_turned hK' hKK hk (τ := τ) hτ (hCc τ hτ) (hlim τ hτ)
  obtain ⟨R, hRc, hR0, hR1, hN⟩ := exists_turnIso hK' hKK hk hk' hA hB hstrip hQ
  have hF : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (rectangleFieldMap hk (fun x => K' (τ, x))
      (turnedTerm (turnStrip k) (turnDeriv k) (fun x => K' (τ, x)) (C τ))) := fun τ hτ => by
    have h₁ := (isFredholm_index_rectangleFramedMap (hstrip τ hτ)
      (isGenericEnds_turnedEnds hφ) hk i1).1
    rw [rectangleFramedMap_one (hstrip τ hτ) hk] at h₁
    simpa only [scaledFamily, mul_one] using h₁
  have hD0 := rectangleFieldMap_start hk' (hA 0 i0)
    (fun y hy => by
      rw [← turned_field_inverse (A := fun x => K' (0, x)) (A' := fun y => K (0, y))
        (fun x hx => (hKK 0 i0 x (interior_strip_subset hx)).symm) hy, hK'.start]) hC₀
  have hg₀' : IsRectangleFraming g₀ (rectangleFieldMap hk' (fun y => K (0, y)) (C 0)) := by
    rw [hD0]; exact hg₀
  obtain ⟨hNc, hf₀, hf, ht, hN0⟩ := isBanachTransport_push_family hRc hR0 hR1 hc hN hF hg₀' hg hσ
  have hC0' : turnedTerm (turnStrip k) (turnDeriv k) (fun x => K' (0, x)) (C 0) =
      turnedPotential k (C 0) := by
    simp only [turnedPotential, hK'.start]
  have hmodel : rectangleModelMap hk (turnedPotential k (C 0)) =
      rectangleFieldMap hk (fun x => K' (0, x))
        (turnedTerm (turnStrip k) (turnDeriv k) (fun x => K' (0, x)) (C 0)) := by
    rw [hN0, hD0, rectangleModelMap_turned_comp hk hk' hC₀]
  rw [hone] at hf
  rw [← hmodel] at hf₀
  rw [rectangleFramedSign_eq_of_path hK' hstrip (isGenericEnds_turnedEnds hφ) hs' hone
    hNc (g := (operatorEquiv (turnSections hk hk') (turnTarget (pos_of_fifth_le hk))).push g₀)
    (by rw [hC0']; exact hf₀) hf ht, hC0']

end FloerTheory.RectangleSigns

end
