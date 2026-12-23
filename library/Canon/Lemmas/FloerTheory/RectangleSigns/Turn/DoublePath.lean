/-
The sign of a framed strip turned twice along a path of operators turned twice.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoublePotential
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnedPath

/-!
# The sign of a framed strip turned twice

Let the structures of a framed strip be those of a family at the doubly turned points, and let
terms along the family have the limits of the ends.  The terms turned twice make with the scalings
of the strip framed strips, and their operators are the conjugates by the double turn of the given
ones in isomorphisms that vary continuously with the structures.  So the sign of a doubly turned
border is computed by the double turn of the model at the parameter zero.

## Main results

* `FloerTheory.RectangleSigns.isFramedStrip_doubleTurned`: the terms turned twice.
* `FloerTheory.RectangleSigns.rectangleFramedSign_doubleTurned`: **the sign of such a strip**.
-/

open Set Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.Punctured
open Complex (equivRealProdCLM)
open ContinuousLinearMap (IsFredholm)
open scoped Real Topology ENNReal ContDiff

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {H : ℝ}

/-- Up to the edges the double turn undoes itself. -/
theorem holoMap_doubleTurn_involutive (hH : 0 < H) :
    EqOn (fun x => holoMap (doubleTurn H) (holoMap (doubleTurn H) x)) id
      (puncturedStrip ({0, H} : Finset ℝ)) := by
  have hc := continuousOn_holoMap_doubleTurn hH
  refine EqOn.of_subset_closure (s := interior strip) (fun x hx => ?_)
    (hc.comp hc (mapsTo_doubleTurn_puncturedStrip hH)) continuousOn_id interior_strip_subset
    fun x hx => ?_
  · have hz := mem_interior_strip_iff.1 hx
    simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply, doubleTurn_doubleTurn hH hz,
      ContinuousLinearEquiv.apply_symm_apply, id]
  · rw [strip, interior_prod_eq, interior_Icc, interior_univ, closure_prod_eq,
      closure_Ioo zero_ne_one, closure_univ]
    exact ⟨hx.1.1, trivial⟩

variable {φ : Fin 4 → Fin d → ℝ}
  {K K' : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {C : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  (hK' : IsFramedStrip ({0, H} : Finset ℝ) K' B' (turnedEnds (turnedEnds φ) 3)
    (turnedEnds (turnedEnds φ) 0) (cornerEnds H (turnedEnds (turnedEnds φ))))
  (hKK : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x ∈ puncturedStrip ({0, H} : Finset ℝ),
    K' (τ, x) = K (τ, holoMap (doubleTurn H) x))
include hK' hKK

/-- The structures of the family are bounded and square to minus one. -/
theorem doubleTurned_structure_spec (hh : 1 / 5 ≤ H) :
    ∃ M, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ puncturedStrip ({0, H} : Finset ℝ),
      ‖K (τ, y)‖ ≤ M ∧ ∀ u, K (τ, y) (K (τ, y) u) = -u := by
  obtain ⟨M, hM⟩ := exists_bound_family hK' (isSpaced_pair hh)
  refine ⟨M, fun τ hτ y hy => ?_⟩
  have hm := mapsTo_doubleTurn_puncturedStrip (pos_of_fifth_le hh) hy
  have e := hKK τ hτ _ hm
  rw [show holoMap (doubleTurn H) (holoMap (doubleTurn H) y) = y from
    holoMap_doubleTurn_involutive (pos_of_fifth_le hh) hy] at e
  rw [← e]
  exact ⟨hM τ hτ _ hm, hK'.sq τ hτ _ hm⟩

/-- **The terms turned twice make framed strips** with the scalings of the turned structures. -/
theorem isFramedStrip_doubleTurned (hh : 1 / 5 ≤ H) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hCc : ContinuousOn (C τ) (puncturedStrip ({0, H} : Finset ℝ)))
    (hlim : ∀ j, Tendsto (rectangleEndTerm H (fun y => K (τ, y)) (C τ) j)
      (𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter j) (𝓝 (diagI (φ j)))) :
    IsFramedStrip ({0, H} : Finset ℝ) (scaledFamily K' τ)
      (turnedTerm (doubleTurn H) (doubleDeriv H) (fun x => K' (τ, x)) (C τ))
      (turnedEnds (turnedEnds φ) 3) (turnedEnds (turnedEnds φ) 0)
      (cornerEnds H (turnedEnds (turnedEnds φ))) := by
  have hH : 0 < H := pos_of_fifth_le hh
  have hD := dualHeight_pos hH
  obtain ⟨M, hM⟩ := doubleTurned_structure_spec hK' hKK hh
  have hmem : ∀ {h : ℝ}, 0 < h → ∀ j, ∀ᶠ w in 𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter j,
      rectangleEndLine h j w ∈ puncturedStrip ({0, h} : Finset ℝ) := fun {h} hh' j => by
    obtain ⟨R, -, hR⟩ := exists_rectangleEndLine hh' 0
    filter_upwards [prod_mem_prod (mem_principal_self _) (rectangleEndTimes_mem R j).2.1]
      with w hw
    exact rectangleStrip_eq h ▸ (hR j w hw).1
  have hpure : ∀ {m : Filter (ℝ × ℝ)} {F : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
      {X : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      Tendsto (fun q : Unit × ℝ × ℝ => F q.2) ((pure () : Filter Unit) ×ˢ m) (𝓝 X) ↔
        Tendsto F m (𝓝 X) := fun {m F X} => by
    rw [pure_prod, tendsto_map'_iff]
    rfl
  have hsign : ∀ (ψ : Fin 4 → Fin d → ℝ) j,
      turnEndSign j • diagI (ψ (j + 1)) = diagI (turnedEnds ψ j) := fun ψ j => by
    ext u i
    fin_cases j <;> simp [turnEndSign, turnedEnds, diagI]
  set T₀ := holoMap (turnStrip (dualHeight H)) with hT₀
  set A₁ := turnedTerm (turnStrip (dualHeight H)) (turnDeriv (dualHeight H))
    (fun y => K (τ, T₀ y)) (C τ) with hA₁
  have hmap₀ : MapsTo T₀ (puncturedStrip ({0, dualHeight H} : Finset ℝ))
      (puncturedStrip ({0, H} : Finset ℝ)) := by
    have h := mapsTo_turnStrip_puncturedStrip hD
    rwa [dualHeight_dualHeight hH] at h
  have first : ∀ j, Tendsto (rectangleEndTerm (dualHeight H) (fun y => K (τ, T₀ y)) A₁ j)
      (𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter j) (𝓝 (diagI (turnedEnds φ j))) := fun j => by
    rw [← hsign]
    refine hpure.1 (tendsto_turnedTerm_ends (l := (pure () : Filter Unit))
      (K := fun _ => dualHeight H) (k₀ := dualHeight H) tendsto_const_nhds hD (M := M)
      (L := fun _ y => K (τ, y)) (B := fun _ => C τ) (A := fun j => diagI (φ j)) j ?_ (hpure.2 ?_))
    · rw [pure_prod]
      exact eventually_map.2 ((hmem hD j).mono fun w hw => hM τ hτ _ (hmap₀ hw))
    · rw [dualHeight_dualHeight hH]
      exact hlim (j + 1)
  have second : ∀ j, Tendsto (rectangleEndTerm H (fun x => K (τ, T₀ (holoMap (turnStrip H) x)))
      (turnedTerm (turnStrip H) (turnDeriv H)
        (fun x => K (τ, T₀ (holoMap (turnStrip H) x))) A₁) j)
      (𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter j)
      (𝓝 (diagI (turnedEnds (turnedEnds φ) j))) := fun j => by
    rw [← hsign]
    refine hpure.1 (tendsto_turnedTerm_ends (l := (pure () : Filter Unit))
      (K := fun _ => H) (k₀ := H) tendsto_const_nhds hH (M := M)
      (L := fun _ y => K (τ, T₀ y)) (B := fun _ => A₁)
      (A := fun j => diagI (turnedEnds φ j)) j ?_ (hpure.2 (first (j + 1))))
    rw [pure_prod]
    exact eventually_map.2 ((hmem hH j).mono fun w hw =>
      hM τ hτ _ (hmap₀ (mapsTo_turnStrip_puncturedStrip hH hw)))
  have hcomp : ∀ x ∈ puncturedStrip ({0, H} : Finset ℝ),
      K' (τ, x) = K (τ, T₀ (holoMap (turnStrip H) x)) ∧
      turnedTerm (turnStrip H) (turnDeriv H) (fun x => K (τ, T₀ (holoMap (turnStrip H) x))) A₁ x =
        turnedTerm (doubleTurn H) (doubleDeriv H) (fun x => K' (τ, x)) (C τ) x := fun x hx => by
    have e : K' (τ, x) = K (τ, T₀ (holoMap (turnStrip H) x)) := by
      rw [hT₀, ← holoMap_doubleTurn]
      exact hKK τ hτ x hx
    refine ⟨e, ContinuousLinearMap.ext fun u => ?_⟩
    simp only [hA₁, turnedTerm, ContinuousLinearMap.comp_apply, ← e]
    rw [conjAction_conjAction (hK'.sq τ hτ x hx), holoMap_doubleTurn, mul_comm]
    simp only [doubleDeriv, holoMap, ContinuousLinearEquiv.symm_apply_apply]
  have key : ∀ j, Tendsto (rectangleEndTerm H (fun x => K' (τ, x))
      (turnedTerm (doubleTurn H) (doubleDeriv H) (fun x => K' (τ, x)) (C τ)) j)
      (𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter j)
      (𝓝 (diagI (turnedEnds (turnedEnds φ) j))) := fun j => by
    refine (second j).congr' ?_
    filter_upwards [hmem hH j] with w hw
    obtain ⟨e, e'⟩ := hcomp _ hw
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, rectangleEndLine, rectangleEndTerm,
        Matrix.cons_val, id] at e e' ⊢ <;>
      simp only [cornerPullTerm, e, e']
  refine isFramedStrip_scaled_of_limits hK' hh hτ ?_ key
  have hd : ∀ k, ContinuousOn (fun x => turnDeriv k (equivRealProdCLM.symm x))
      (puncturedStrip ({0, k} : Finset ℝ)) := fun k =>
    (continuousOn_const.add (continuousOn_cornerDeriv (C := ({0, k} : Finset ℝ)) (c := k)
      (by simp))).neg
  have hdd : ContinuousOn (fun x => doubleDeriv H (equivRealProdCLM.symm x))
      (puncturedStrip ({0, H} : Finset ℝ)) := by
    refine (((hd (dualHeight H)).comp (continuousOn_holoMap_turnStrip H)
      (mapsTo_turnStrip_puncturedStrip hH)).mul (hd H)).congr fun x _ => ?_
    simp only [doubleDeriv, Pi.mul_apply, Function.comp_apply, holoMap,
      ContinuousLinearEquiv.symm_apply_apply]
  exact (((Complex.continuous_re.comp_continuousOn hdd).smul continuousOn_const).sub
      ((Complex.continuous_im.comp_continuousOn hdd).smul (continuousOn_slice hK' hτ))).clm_comp
      (hCc.comp (continuousOn_holoMap_doubleTurn hH) (mapsTo_doubleTurn_puncturedStrip hH))

/-- The operators turned twice are the double turn of the given ones, in continuous isomorphisms
that are the identity at the parameter zero. -/
theorem exists_doubleTurnIso (hh : 1 / 5 ≤ H)
    (hA : ∀ τ ∈ Icc (0 : ℝ) 1, IsPuncturedTerm fun y => K (τ, y) - Gauge.mulI d)
    (hB : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsPuncturedTerm fun y => scale ({0, H} : Finset ℝ) y • C τ y)
    (hstrip : ∀ τ ∈ Icc (0 : ℝ) 1, IsFramedStrip ({0, H} : Finset ℝ) (scaledFamily K' τ)
      (turnedTerm (doubleTurn H) (doubleDeriv H) (fun x => K' (τ, x)) (C τ))
      (turnedEnds (turnedEnds φ) 3) (turnedEnds (turnedEnds φ) 0)
      (cornerEnds H (turnedEnds (turnedEnds φ))))
    {Q : RectangleE d H ≃L[ℝ] RectangleE d H}
    (hQ : ∀ f, ⇑(Q f) =ᵐ[puncturedMeasure ({0, H} : Finset ℝ)] fun x =>
      conjAction (K' (1, x))
        (changeFactor ({0, H} : Finset ℝ) {0, H} (doubleTurn H) (doubleDeriv H) x)
        (f (holoMap (doubleTurn H) x))) :
    ∃ R : ℝ → RectangleE d H ≃L[ℝ] RectangleE d H,
      ContinuousOn (fun τ => (R τ : RectangleE d H →L[ℝ] RectangleE d H)) (Icc 0 1) ∧
      R 0 = ContinuousLinearEquiv.refl ℝ _ ∧
      (∀ w, R 1 (doubleTarget (pos_of_fifth_le hh) w) = Q w) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, rectangleFieldMap hh (fun x => K' (τ, x))
          (turnedTerm (doubleTurn H) (doubleDeriv H) (fun x => K' (τ, x)) (C τ)) =
        conjOperator (ContinuousLinearEquiv.refl ℝ _) (R τ)
          ((doubleTarget (d := d) (pos_of_fifth_le hh) : _ →L[ℝ] _).comp
            ((rectangleFieldMap hh (fun y => K (τ, y)) (C τ)).comp
              ((doubleSections (d := d) hh).symm : _ →L[ℝ] RectangleW d hh))) := by
  have hH : 0 < H := pos_of_fifth_le hh
  have hC := isSpaced_pair hh
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨M, hM⟩ := doubleTurned_structure_spec hK' hKK hh
  have hturn : ∀ {τ}, τ ∈ Icc (0 : ℝ) 1 → ∀ x ∈ interior strip,
      K (τ, holoMap (doubleTurn H) x) = K' (τ, x) := fun hτ x hx =>
    (hKK _ hτ x (interior_strip_subset hx)).symm
  have hA' : ∀ {τ}, τ ∈ Icc (0 : ℝ) 1 → IsPuncturedTerm fun x => K' (τ, x) - Gauge.mulI d :=
    fun hτ => (isPuncturedTerm_scaled hK' hh hτ).1
  have hsq : ∀ {τ}, τ ∈ Icc (0 : ℝ) 1 → ∀ x ∈ interior strip, ∀ v,
      K' (τ, x) (K' (τ, x) v) = -v := fun hτ x hx => hK'.sq _ hτ x (interior_strip_subset hx)
  have hsq' : ∀ {τ}, τ ∈ Icc (0 : ℝ) 1 → ∀ y ∈ interior strip, ∀ v,
      K (τ, y) (K (τ, y) v) = -v := fun hτ y hy => (hM _ hτ y (interior_strip_subset hy)).2
  set U : ∀ τ, τ ∈ Icc (0 : ℝ) 1 → RectangleE d H ≃L[ℝ] RectangleE d H :=
    fun τ hτ => doubleFields hH (hA' hτ) (hA τ hτ) (hsq hτ) (hsq' hτ) (hturn hτ)
  classical
  set Q₀ := doubleTarget (d := d) hH
  set R : ℝ → RectangleE d H ≃L[ℝ] RectangleE d H := fun τ =>
    if hτ : τ ∈ Icc (0 : ℝ) 1 then Q₀.symm.trans (U τ hτ) else ContinuousLinearEquiv.refl ℝ _
  refine ⟨R, ?_, ?_, fun w => ?_, fun τ hτ => ?_⟩
  · have hF : IsFieldContinuous (fun τ x => K' (τ, x)) (Icc (0 : ℝ) 1) := fun τ₀ hτ₀ ε hε => by
      obtain ⟨δ, hδ, hclose⟩ := exists_close_family hK' hC hε
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds τ₀ hδ)] with τ hτ hd x hx
      exact hclose τ hτ τ₀ hτ₀ hd x (interior_strip_subset hx)
    set L : ℝ → RectangleE d H →L[ℝ] RectangleE d H := fun τ =>
      if hτ : τ ∈ Icc (0 : ℝ) 1 then (U τ hτ : _ →L[ℝ] _) else 0
    have hL : ContinuousOn L (Icc 0 1) :=
      continuousOn_changeFields (isWeightChange_doubleTurn hH) hF (fun τ hτ => hA' hτ)
        fun τ hτ f => by simp only [L, dif_pos hτ]; rfl
    refine (hL.clm_comp (continuousOn_const (c := (Q₀.symm : RectangleE d H →L[ℝ] _)))).congr
      fun τ hτ => ?_
    simp only [R, L, dif_pos hτ]
    rfl
  · refine ContinuousLinearEquiv.ext (funext fun f => ?_)
    simp only [R, dif_pos i0, ContinuousLinearEquiv.trans_apply]
    conv_rhs => rw [ContinuousLinearEquiv.refl_apply, ← Q₀.apply_symm_apply f]
    exact changeFields_congr (isWeightChange_doubleTurn hH) (hA' i0) (mulI_field_props d).1
      (fun x _ => hK'.start x) _
  · simp only [R, dif_pos i1, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.symm_apply_apply]
    refine Lp.ext ?_
    filter_upwards [coeFn_changeFields (isWeightChange_doubleTurn hH) (hA' i1) w, hQ w]
      with x h₁ h₂
    rw [h₂]
    exact h₁
  · refine ContinuousLinearMap.ext fun ζ => ?_
    obtain ⟨ξ, rfl⟩ := (doubleSections hh).surjective ζ
    have := rectangleFieldMap_doubleTurn (hh := hh) (hA' hτ) (hA τ hτ) (hsq hτ) (hsq' hτ)
      (hturn hτ) (hB τ hτ) (isPuncturedTerm_one (hstrip τ hτ) hh).2 ξ
    refine this.trans ?_
    simp only [conjOperator, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply,
      ContinuousLinearEquiv.symm_apply_apply, R, dif_pos hτ, ContinuousLinearEquiv.trans_apply,
      U, Q₀]

omit hK' hKK in
/-- The operator of a potential turned twice is the double turn of that of the potential. -/
theorem rectangleModelMap_doublePotential_comp (hh : 1 / 5 ≤ H)
    {B₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hB₀ : IsRectanglePotential H φ B₀) :
    rectangleModelMap hh (doublePotential H B₀) =
      (doubleTarget (d := d) (pos_of_fifth_le hh) : _ →L[ℝ] _).comp ((rectangleModelMap hh B₀).comp
        ((doubleSections (d := d) hh).symm : _ →L[ℝ] RectangleW d hh)) := by
  refine ContinuousLinearMap.ext fun ζ => ?_
  obtain ⟨ξ, rfl⟩ := (doubleSections hh).surjective ζ
  rw [rectangleModelMap_doublePotential hB₀ ξ]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

/-- **The sign of a doubly turned strip.** -/
theorem rectangleFramedSign_doubleTurned (hh : 1 / 5 ≤ H) (hφ : IsGenericEnds φ)
    {s' : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ}
    (hs' : IsRectangleModelSign hh (turnedEnds (turnedEnds φ)) s')
    (hA : ∀ τ ∈ Icc (0 : ℝ) 1, IsPuncturedTerm fun y => K (τ, y) - Gauge.mulI d)
    (hB : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsPuncturedTerm fun y => scale ({0, H} : Finset ℝ) y • C τ y)
    (hCc : ∀ τ ∈ Icc (0 : ℝ) 1, ContinuousOn (C τ) (puncturedStrip ({0, H} : Finset ℝ)))
    (hlim : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ j, Tendsto (rectangleEndTerm H (fun y => K (τ, y)) (C τ) j)
      (𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter j) (𝓝 (diagI (φ j))))
    (hc : ContinuousOn (fun τ => rectangleFieldMap hh (fun y => K (τ, y)) (C τ)) (Icc 0 1))
    (hC₀ : IsRectanglePotential H φ (C 0))
    (hone : rectangleFieldMap hh (fun x => K' (1, x))
        (turnedTerm (doubleTurn H) (doubleDeriv H) (fun x => K' (1, x)) (C 1)) =
      rectangleFramedMap hh K' B' 1)
    {Q : RectangleE d H ≃L[ℝ] RectangleE d H}
    (hQ : ∀ f, ⇑(Q f) =ᵐ[puncturedMeasure ({0, H} : Finset ℝ)] fun x =>
      conjAction (K' (1, x))
        (changeFactor ({0, H} : Finset ℝ) {0, H} (doubleTurn H) (doubleDeriv H) x)
        (f (holoMap (doubleTurn H) x)))
    {g₀ g : RectangleBorder d hh}
    (hg₀ : IsRectangleFraming g₀ (rectangleModelMap hh (C 0)))
    (hg : IsRectangleFraming g (rectangleFieldMap hh (fun y => K (1, y)) (C 1))) {σ : ℤ}
    (hσ : IsBanachTransport
      (fun τ => rectangleFieldMap hh (fun y => K (τ, y)) (C τ)) g₀ g σ) :
    rectangleFramedSign hh s' K' B' ((operatorEquiv (doubleSections hh) Q).push g) =
      σ * s' (doublePotential H (C 0))
        ((operatorEquiv (doubleSections hh) (doubleTarget (pos_of_fifth_le hh))).push g₀) := by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hφ'' := isGenericEnds_turnedEnds (isGenericEnds_turnedEnds hφ)
  have hstrip := fun τ hτ =>
    isFramedStrip_doubleTurned hK' hKK hh (τ := τ) hτ (hCc τ hτ) (hlim τ hτ)
  obtain ⟨R, hRc, hR0, hR1, hN⟩ := exists_doubleTurnIso hK' hKK hh hA hB hstrip hQ
  have hF : ∀ τ ∈ Icc (0 : ℝ) 1, IsFredholm (rectangleFieldMap hh (fun x => K' (τ, x))
      (turnedTerm (doubleTurn H) (doubleDeriv H) (fun x => K' (τ, x)) (C τ))) := fun τ hτ => by
    have h₁ := (isFredholm_index_rectangleFramedMap (hstrip τ hτ) hφ'' hh
      (right_mem_Icc.2 zero_le_one)).1
    rw [rectangleFramedMap_one (hstrip τ hτ) hh] at h₁
    simpa only [scaledFamily, mul_one] using h₁
  have hD0 : rectangleFieldMap hh (fun y => K (0, y)) (C 0) = rectangleModelMap hh (C 0) := by
    rw [← rectangleFieldMap_mulI hh _ (hC₀.isPuncturedTerm hh)]
    refine ContinuousLinearMap.ext fun ξ => Lp.ext ?_
    filter_upwards [coeFn_rectangleFieldMap (hh := hh) (hA 0 i0) (hC₀.isPuncturedTerm hh) ξ,
      coeFn_rectangleFieldMap (hh := hh) (A := fun _ => Gauge.mulI d) (mulI_field_props d).1
        (hC₀.isPuncturedTerm hh) ξ,
      ae_mem_interior ({0, H} : Finset ℝ)] with y e₁ e₂ hy
    rw [e₁, e₂, ← doubleTurned_field_inverse (A := fun x => K' (0, x)) (A' := fun y => K (0, y))
      (pos_of_fifth_le hh) (fun x hx => (hKK 0 i0 x (interior_strip_subset hx)).symm) hy,
      hK'.start]
  have hg₀' : IsRectangleFraming g₀ (rectangleFieldMap hh (fun y => K (0, y)) (C 0)) := by
    rw [hD0]; exact hg₀
  obtain ⟨hNc, hf₀, hf, ht, hN0⟩ := isBanachTransport_push_family hRc hR0 hR1 hc hN hF hg₀' hg hσ
  have hC0' : turnedTerm (doubleTurn H) (doubleDeriv H) (fun x => K' (0, x)) (C 0) =
      doublePotential H (C 0) := by
    simp only [doublePotential, hK'.start]
  have hmodel : rectangleModelMap hh (doublePotential H (C 0)) =
      rectangleFieldMap hh (fun x => K' (0, x))
        (turnedTerm (doubleTurn H) (doubleDeriv H) (fun x => K' (0, x)) (C 0)) := by
    rw [hN0, hD0, rectangleModelMap_doublePotential_comp hh hC₀]
  rw [hone] at hf
  rw [← hmodel] at hf₀
  rw [rectangleFramedSign_eq_of_path hK' hstrip hφ'' hs' hone hNc
    (g := (operatorEquiv (doubleSections hh) (doubleTarget (pos_of_fifth_le hh))).push g₀)
    (by rw [hC0']; exact hf₀) hf ht, hC0']

end FloerTheory.RectangleSigns

end
