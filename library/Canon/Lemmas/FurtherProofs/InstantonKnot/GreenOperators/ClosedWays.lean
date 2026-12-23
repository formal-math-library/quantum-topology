/-
Signs of operators over a line which move with a parameter.
-/
import Canon.Lemmas.Covering.Continuation
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LinearSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ReferenceSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MovingStructures

/-!
# Signs of operators over a line along closed ways

Green operators and complex structures go along a closed way which shrinks to a point, so they
belong to the points of a simply connected space.  Operators `1 + b R` lead from a limit `r`, which
moves as well, to limits which can be moved to complex linear ones.  Signs of such operators which
agree with the complex signs are unique up to one common sign, so they are continued to all points.

## Main definition

* `FurtherProofs.InstantonKnot.AreLinearSignsOver A hσ R J C r f`: signs for all parameters.

## Main result

* `FurtherProofs.InstantonKnot.exists_areLinearSigns`: **signs over a simply connected space**.
-/

open Filter MeasureTheory Set Topology
open AffineMap (lineMap_apply_module' lineMap_same_apply)
open FloerAnalysis (fibreMul)
open FurtherProofs.PropertyP

noncomputable section

/-- **Signs which are constant up to a sign** are made constant over a simply connected space. -/
private theorem exists_forall_eventually_mul_eq {Z ι : Type*} [TopologicalSpace Z]
    [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z] {U : ι → Set Z} (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ z, ∃ i, z ∈ U i) {g : ι → Z → ℤ} (hg : ∀ i, ∀ z ∈ U i, g i z * g i z = 1)
    (h : ∀ i j, ∀ z ∈ U i ∩ U j, ∀ᶠ w in 𝓝 z, g i w * g j w = g i z * g j z) :
    ∃ κ : Z → ℤ, (∀ z, κ z * κ z = 1) ∧
      ∀ i, ∀ z ∈ U i, ∀ᶠ w in 𝓝 z, κ w * g i w = κ z * g i z := by
  have h1 (i j) (z) (hz : z ∈ U i ∩ U j) : ∃ u : ℤˣ, ∀ᶠ w in 𝓝 z, g j w = u • g i w := by
    have h1 : g i z * g j z * (g i z * g j z) = 1 := by
      rw [mul_mul_mul_comm, hg i z hz.1, hg j z hz.2, one_mul]
    refine ⟨.mkOfMulEqOne _ _ h1, ?_⟩
    filter_upwards [h i j z hz, (hU i).mem_nhds hz.1] with w hw hw'
    change g j w = g i z * g j z * g i w
    linear_combination g i w * hw - g j w * hg i w hw'
  obtain ⟨κ, hκ⟩ := exists_forall_eventually_eq_smul hU hcov h1 fun i z hz u hu => by
    have h2 : (u : ℤ) * g i z = g i z := hu.self_of_nhds
    refine Units.ext ?_
    rw [Units.val_one]
    linear_combination g i z * h2 - (u - 1) * hg i z hz
  have h2 (i) (z) (hz : z ∈ U i) : ∃ u : ℤˣ, ∀ᶠ w in 𝓝 z, w ∈ U i ∧ κ w = u * g i w := by
    obtain ⟨u, hu⟩ := hκ i z hz
    exact ⟨u, ((hU i).eventually_mem hz).and hu⟩
  refine ⟨κ, fun z => ?_, fun i z hz => ?_⟩
  · obtain ⟨i, hi⟩ := hcov z
    obtain ⟨u, hu⟩ := h2 i z hi
    rw [hu.self_of_nhds.2, mul_mul_mul_comm, hg i z hi, mul_one, ← Units.val_mul,
      Int.units_mul_self, Units.val_one]
  · obtain ⟨u, hu⟩ := h2 i z hz
    filter_upwards [hu] with w hw
    rw [hw.2, hu.self_of_nhds.2, mul_assoc, mul_assoc, hg i w hw.1, hg i z hz]

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The signs `f w` belong to the parameters `w`, with values in spaces which are isomorphic to one
space.  They agree with the complex signs and do not jump along paths of parameters. -/
structure AreLinearSignsOver {W : Type*} [TopologicalSpace W] {S : W → Type*}
    [∀ w, NormedAddCommGroup (S w)] [∀ w, InnerProductSpace ℝ (S w)] (A : ∀ w, S w ≃L[ℝ] H) {σ : ℝ}
    (hσ : σ * σ = 1) (R : ∀ w, PathOperator (S w)) (J C r : ∀ w, S w →L[ℝ] S w)
    (f : ∀ w, (unitInterval → S w →L[ℝ] S w) →
      BorderFunction (SquarePaths (S w)) (SquarePaths (S w))) : Prop where
  areLinearSigns (w : W) : AreLinearSigns hσ (R w) (J w) (C w) (r w) (f w)
  eq_of_continuous {ℓ : unitInterval → W} {x : ∀ v, unitInterval → S (ℓ v) →L[ℝ] S (ℓ v)} {p q : ℕ}
    {T : ∀ v, SquarePaths (S (ℓ v)) × (Fin p → ℝ) →L[ℝ] SquarePaths (S (ℓ v)) × (Fin q → ℝ)}
    (hℓ : Continuous ℓ)
    (hx : Continuous fun y : unitInterval × unitInterval =>
      (A (ℓ y.1)).arrowCongr (A (ℓ y.1)) (x y.1 y.2))
    (hT : Continuous fun v => carried (pathEquiv (A (ℓ v))) (pathEquiv (A (ℓ v))) (T v))
    (hp : ∀ v, IsLinearPath (R (ℓ v)) (J (ℓ v)) (C (ℓ v)) (x v))
    (hT' : ∀ v, corner (T v) ∈ greenHull σ (R (ℓ v)) (r (ℓ v)) (x v 0))
    (hTi : ∀ v, (T v).IsInvertible) : f (ℓ 0) (x 0) (T 0) = f (ℓ 1) (x 1) (T 1)

/-- Green operators, complex structures and limits which move with a parameter. -/
private structure IsComplexFamily {W : Type*} [TopologicalSpace W] (R : W → PathOperator H)
    (J C r : W → H →L[ℝ] H) : Prop where
  continuous_green : Continuous R
  continuous_structure : Continuous J
  continuous_term : Continuous C
  continuous_limit : Continuous r
  isGreen (w : W) : IsGreen (R w)
  isComplexFor (w : W) : IsComplexFor (R w) (J w) (C w)
  isInvertible (w : W) : (greenOperator (R w) (.const ℝ (r w))).IsInvertible

/-- Operators `S w` with the limits `r w` and `x w 0`, and limits `x w z` which lead to complex
linear ones; all of them move with a parameter. -/
private structure IsOperatorFamily {W : Type*} [TopologicalSpace W] (σ : ℝ) (R : W → PathOperator H)
    (J C r : W → H →L[ℝ] H) (x : W → unitInterval → H →L[ℝ] H) {m n : ℕ}
    (S : W → SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)) : Prop where
  continuous_limit : Continuous fun y : W × unitInterval => x y.1 y.2
  continuous_operator : Continuous S
  conjugateTerm_eq (w : W) : conjugateTerm (J w) (C w) (x w 1) = x w 1
  corner_mem (w : W) : corner (S w) ∈ greenHull σ (R w) (r w) (x w 0)

/-- All limits `p z` and the operator `S` are invertible. -/
private structure IsRegular (R : PathOperator H) (p : unitInterval → H →L[ℝ] H) {m n : ℕ}
    (S : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)) : Prop where
  isInvertible_limit (z : unitInterval) : (greenOperator R (.const ℝ (p z))).IsInvertible
  isInvertible : S.IsInvertible

section Families

variable {σ : ℝ} {V W : Type*} [TopologicalSpace V] [TopologicalSpace W] {R : W → PathOperator H}
  {J C r : W → H →L[ℝ] H} {x : W → unitInterval → H →L[ℝ] H} {m n : ℕ}
  {S : W → SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)}

private theorem IsComplexFamily.comp {ℓ : V → W} (hℓ : Continuous ℓ)
    (h : IsComplexFamily R J C r) :
    IsComplexFamily (fun v => R (ℓ v)) (fun v => J (ℓ v)) (fun v => C (ℓ v)) fun v => r (ℓ v) :=
  ⟨h.continuous_green.comp hℓ, h.continuous_structure.comp hℓ, h.continuous_term.comp hℓ,
    h.continuous_limit.comp hℓ, fun _ => h.isGreen _, fun _ => h.isComplexFor _,
      fun _ => h.isInvertible _⟩

private theorem IsOperatorFamily.comp {ℓ : V → W} (hℓ : Continuous ℓ)
    (h : IsOperatorFamily σ R J C r x S) : IsOperatorFamily σ (fun v => R (ℓ v)) (fun v => J (ℓ v))
      (fun v => C (ℓ v)) (fun v => r (ℓ v)) (fun v => x (ℓ v)) fun v => S (ℓ v) :=
  ⟨h.continuous_limit.comp (f := fun y : V × unitInterval => (ℓ y.1, y.2)) (by fun_prop),
    h.continuous_operator.comp hℓ, fun _ => h.conjugateTerm_eq _, fun _ => h.corner_mem _⟩

private theorem IsOperatorFamily.isLinearPath (h : IsOperatorFamily σ R J C r x S) {w : W}
    (hi : IsRegular (R w) (x w) (S w)) : IsLinearPath (R w) (J w) (C w) (x w) :=
  ⟨h.continuous_limit.comp (f := fun z => (w, z)) (by fun_prop), hi.isInvertible_limit,
    h.conjugateTerm_eq w⟩

private theorem IsOperatorFamily.mul_self (h : IsOperatorFamily σ R J C r x S) {w : W}
    (hi : IsRegular (R w) (x w) (S w)) {hσ : σ * σ = 1}
    {f : (unitInterval → H →L[ℝ] H) → BorderFunction (SquarePaths H) (SquarePaths H)}
    (hf : AreLinearSigns hσ (R w) (J w) (C w) (r w) f) : f (x w) (S w) * f (x w) (S w) = 1 :=
  (hf.orients (h.isLinearPath hi)).mul_self (h.corner_mem w) hi.isInvertible

private theorem IsOperatorFamily.eventually_isRegular [CompleteSpace H]
    (h : IsOperatorFamily σ R J C r x S) (hR : Continuous R) {w : W}
    (hi : IsRegular (R w) (x w) (S w)) : ∀ᶠ w' in 𝓝 w, IsRegular (R w') (x w') (S w') := by
  have h1 := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := w)
    (P := fun w' z => (greenOperator (R w') (.const ℝ (x w' z))).IsInvertible) fun z _ =>
      (continuous_greenOperator_const (R := fun y : W × unitInterval => R y.1)
        (hR.comp continuous_fst) h.continuous_limit).continuousAt.eventually
          (hi.isInvertible_limit z).eventually_nhds
  filter_upwards [h1, h.continuous_operator.continuousAt.eventually hi.isInvertible.eventually_nhds]
    with w' h1 h2 using ⟨fun z => h1 z (mem_univ z), h2⟩

/-- Families of operators exist near each parameter. -/
private theorem IsComplexFamily.exists_isOperatorFamily [CompleteSpace H] (hσ : σ * σ = 1)
    (h : IsComplexFamily R J C r) {w : W} {γ : H →L[ℝ] H} (hγ : conjugateTerm (J w) (C w) γ = γ)
    (hi : (greenOperator (R w) (.const ℝ γ)).IsInvertible) :
    ∃ (x : W → unitInterval → H →L[ℝ] H) (m n : ℕ)
      (S : W → SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)),
      IsOperatorFamily σ R J C r x S ∧ IsRegular (R w) (x w) (S w) := by
  let β (w' : W) := linearTerm (J w') (C w') 1 γ
  have hβw : β w = γ := by
    change linearTerm (J w) (C w) 1 γ = γ
    rw [linearTerm, hγ, lineMap_same_apply]
  have hβ : Continuous β := by
    have := h.continuous_structure
    have := h.continuous_term
    simp only [β, linearTerm, conjugateTerm, lineMap_apply_module']
    fun_prop
  obtain ⟨b, hb, h1⟩ := exists_terms hσ h.continuous_limit hβ
  have h2 (w') : greenOperator (R w') (b w') ∈ greenOperators σ (R w') (r w') (β w') :=
    ⟨b w', (h1 w').1, (h1 w').2, rfl⟩
  obtain ⟨m, n, S, hS, i⟩ := ((h.isGreen w).isOperatorClass hσ (h.isInvertible w)
    (hβw.symm ▸ hi)).exists_corner_eq (h2 w)
  refine ⟨fun w' _ => β w', m, n, fun w' => withCorner S (greenOperator (R w') (b w')),
    ⟨hβ.comp continuous_fst, (continuous_withCorner S).comp (continuous_const.add
      (((fibreMul volume 2).continuous.comp hb).clm_comp h.continuous_green)),
        fun w' => (h.isComplexFor w').conjugateTerm_linearTerm γ, fun w' => ?_⟩, fun _ => ?_, ?_⟩
  · rw [corner_withCorner]
    exact subset_hull _ (h2 w')
  · simpa only [hβw] using hi
  · change (withCorner S (greenOperator (R w) (b w))).IsInvertible
    rwa [← hS, withCorner_corner]

end Families

private theorem continuous_compLpL :
    Continuous fun J : H →L[ℝ] H => J.compLpL 2 (volume : Measure ℝ) :=
  (ContinuousLinearMap.compLpL₂ 2 volume (.id ℝ (H →L[ℝ] H))).continuous

variable [CompleteSpace H] {σ : ℝ} {hσ : σ * σ = 1}

/-- **Signs do not jump along a path.** -/
private theorem IsComplexFamily.mul_eq_mul {R : unitInterval → PathOperator H}
    {J C r : unitInterval → H →L[ℝ] H} (h : IsComplexFamily R J C r)
    {x x' : unitInterval → unitInterval → H →L[ℝ] H} {m n m' n' : ℕ}
    {S : unitInterval → SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)}
    {S' : unitInterval → SquarePaths H × (Fin m' → ℝ) →L[ℝ] SquarePaths H × (Fin n' → ℝ)}
    (hS : IsOperatorFamily σ R J C r x S) (hS' : IsOperatorFamily σ R J C r x' S')
    (hi : ∀ w, IsRegular (R w) (x w) (S w)) (hi' : ∀ w, IsRegular (R w) (x' w) (S' w))
    {f : unitInterval → (unitInterval → H →L[ℝ] H) → BorderFunction (SquarePaths H) (SquarePaths H)}
    (hf : ∀ w, AreLinearSigns hσ (R w) (J w) (C w) (r w) (f w)) :
    f 1 (x 1) (S 1) * f 1 (x' 1) (S' 1) = f 0 (x 0) (S 0) * f 0 (x' 0) (S' 0) := by
  have := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let L (y : unitInterval × unitInterval) (o : Option Bool) : H →L[ℝ] H :=
    o.elim (r y.1) fun i => cond i (x' y.1 y.2) (x y.1 y.2)
  have hL : ∀ o, Continuous fun y => L y o := Option.forall.2
    ⟨h.continuous_limit.comp continuous_fst,
      Bool.forall_bool.2 ⟨hS.continuous_limit, hS'.continuous_limit⟩⟩
  have hLi : ∀ o y, (greenOperator (R y.1) (.const ℝ (L y o))).IsInvertible :=
    Option.forall.2 ⟨fun y => h.isInvertible y.1, Bool.forall_bool.2
      ⟨fun y => (hi y.1).isInvertible_limit y.2, fun y => (hi' y.1).isInvertible_limit y.2⟩⟩
  have hR := h.continuous_green
  obtain ⟨τ, hτ⟩ := (h.isGreen 0).exists_isGreenLine_of_isInvertible hσ (hLi · (0, 0))
  obtain ⟨ς, hς, -, h2⟩ := hτ.exists_orientsMoving (β := L) (z₀ := (0, 0))
    (R := fun y : unitInterval × unitInterval => R y.1) (by fun_prop) (fun y => h.isGreen y.1) hL
      hLi
  have hJC := h.isComplexFor
  obtain ⟨D, hD⟩ := h2 (some false) (some true)
  -- the complex signs do not jump
  have h3 := hD.comap (f := fun w => (w, 1)) (by fun_prop)
  have h4 := h3.toIsMoving.orientsMoving_complexSigns_of_continuous
    (J := fun w => onUnknowns (R w) (J w) (C w)) (J' := fun w => (J w).compLpL 2 volume)
    (fun w => ContinuousLinearMap.ext (hJC w).onUnknowns_onUnknowns)
    (fun w => ContinuousLinearMap.ext (hJC w).apply_apply)
    ((continuous_compLpL.comp h.continuous_structure).add
      ((continuous_compLpL.comp h.continuous_term).clm_comp hR))
    (continuous_compLpL.comp h.continuous_structure) fun w T hT => (hJC w).isAlmostComplex
      (h3.isOperatorClass w) (hS.conjugateTerm_eq w) (hS'.conjugateTerm_eq w) hT
  obtain ⟨c, -, h5⟩ := (h4.orients 0).exists_isMultiple (h3.orients 0) (h3.isOperatorClass 0)
  have h6 (w) := (hf w).mul_eq (hς (w, 0)) (k := none) (i := some false) (j := some true) rfl
    (hS.isLinearPath (hi w)) (hS'.isLinearPath (hi' w)) rfl rfl (hS.corner_mem w)
    (hi w).isInvertible (hS'.corner_mem w) (hi' w).isInvertible
    ⟨_, _, hD.comap (f := fun z => (w, z)) (by fun_prop), .refl _ _, h4.isMultiple h3 h5 w⟩
  obtain ⟨_, h7⟩ := h2 none (some false)
  obtain ⟨_, h8⟩ := h2 none (some true)
  have h9 := (h7.comap (f := fun w => (w, 0)) (by fun_prop)).eq_of_continuous hS.continuous_operator
    hS.corner_mem (fun w => (hi w).isInvertible) 1 0
  have h10 := (h8.comap (f := fun w => (w, 0)) (by fun_prop)).eq_of_continuous
    hS'.continuous_operator hS'.corner_mem (fun w => (hi' w).isInvertible) 1 0
  have h11 := (h7.orients (0, 0)).mul_self (hS.corner_mem 0) (hi 0).isInvertible
  have h12 := (h8.orients (0, 0)).mul_self (hS'.corner_mem 0) (hi' 0).isInvertible
  have h13 := (h6 1).trans (h6 0).symm
  rw [h9, h10] at h13
  generalize ς (0, 0) none (some false) (S 0) = a at *
  generalize ς (0, 0) none (some true) (S' 0) = b at *
  linear_combination a * b * h13 - (f 1 (x 1) (S 1) * f 1 (x' 1) (S' 1) -
    f 0 (x 0) (S 0) * f 0 (x' 0) (S' 0)) * (b * b * h11 + h12)

section Local

variable {W : Type*} [TopologicalSpace W] [LocallyPathConnectedSpace W] {R : W → PathOperator H}
  {J C r : W → H →L[ℝ] H}
  {f : W → (unitInterval → H →L[ℝ] H) → BorderFunction (SquarePaths H) (SquarePaths H)}

/-- **Signs do not jump.** -/
private theorem IsComplexFamily.eventually_mul_eq (h : IsComplexFamily R J C r)
    {x x' : W → unitInterval → H →L[ℝ] H} {m n m' n' : ℕ}
    {S : W → SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)}
    {S' : W → SquarePaths H × (Fin m' → ℝ) →L[ℝ] SquarePaths H × (Fin n' → ℝ)}
    (hS : IsOperatorFamily σ R J C r x S) (hS' : IsOperatorFamily σ R J C r x' S')
    (hf : ∀ w, AreLinearSigns hσ (R w) (J w) (C w) (r w) (f w)) {w : W}
    (hi : IsRegular (R w) (x w) (S w)) (hi' : IsRegular (R w) (x' w) (S' w)) :
    ∀ᶠ w' in 𝓝 w, f w' (x w') (S w') * f w' (x' w') (S' w') =
      f w (x w) (S w) * f w (x' w) (S' w) := by
  obtain ⟨V, ⟨hV, hVc⟩, hV'⟩ := (path_connected_basis w).mem_iff.1
    ((hS.eventually_isRegular h.continuous_green hi).and
      (hS'.eventually_isRegular h.continuous_green hi'))
  filter_upwards [hV] with w' hw'
  obtain ⟨ℓ, hℓ⟩ := hVc.joinedIn w (mem_of_mem_nhds hV) w' hw'
  have h3 := (h.comp ℓ.continuous).mul_eq_mul (hS.comp ℓ.continuous) (hS'.comp ℓ.continuous)
    (fun t => (hV' (hℓ t)).1) (fun t => (hV' (hℓ t)).2) fun t => hf (ℓ t)
  rwa [ℓ.source, ℓ.target] at h3

/-- **Signs over a simply connected space** which do not jump along paths. -/
private theorem IsComplexFamily.exists_areLinearSigns [SimplyConnectedSpace W] (hσ : σ * σ = 1)
    (h : IsComplexFamily R J C r) (hq : ∀ w, ∃ γ, conjugateTerm (J w) (C w) γ = γ ∧
      (greenOperator (R w) (.const ℝ γ)).IsInvertible) :
    ∃ f : W → (unitInterval → H →L[ℝ] H) → BorderFunction (SquarePaths H) (SquarePaths H),
      (∀ w, AreLinearSigns hσ (R w) (J w) (C w) (r w) (f w)) ∧
      ∀ {ℓ : unitInterval → W}, Continuous ℓ →
      ∀ {x : unitInterval → unitInterval → H →L[ℝ] H} {m n : ℕ}
        {S : unitInterval → SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)},
        IsOperatorFamily σ (fun v => R (ℓ v)) (fun v => J (ℓ v)) (fun v => C (ℓ v))
          (fun v => r (ℓ v)) x S → (∀ v, IsRegular (R (ℓ v)) (x v) (S v)) →
            f (ℓ 0) (x 0) (S 0) = f (ℓ 1) (x 1) (S 1) := by
  have := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  choose f hf using fun w => (h.isGreen w).exists_areLinearSigns hσ (h.isComplexFor w)
    (h.isInvertible w)
  choose γ hγ hγi using hq
  choose x m n S hS hi using fun w => h.exists_isOperatorFamily hσ (hγ w) (hγi w)
  obtain ⟨κ, hκ, h1⟩ := exists_forall_eventually_mul_eq
    (U := fun i => {w | IsRegular (R w) (x i w) (S i w)}) (g := fun i w => f w (x i w) (S i w))
    (fun i => isOpen_iff_mem_nhds.2 fun w => (hS i).eventually_isRegular h.continuous_green)
    (fun w => ⟨w, hi w⟩) (fun i w hw => (hS i).mul_self hw (hf w))
    fun i j w hw => h.eventually_mul_eq (hS i) (hS j) hf hw.1 hw.2
  refine ⟨fun w p => ⟨fun S => κ w * f w p S⟩, fun w => ⟨fun hp =>
    ((hf w).orients hp).of_isMultiple (fun _ _ _ _ _ => rfl) (hκ _), fun hp hp' i =>
      ((hf w).multiplies hp hp' i).mono fun a ha => ((h.isGreen w).isGlueing hσ a (h.isInvertible w)
        (hp.isInvertible 0) (hp'.isInvertible 0)).hull.multiplies_const_mul ha (hκ _)⟩,
    fun {ℓ} hℓ {x' m' n' S'} hS' hi' => ((IsLocallyConstant.iff_eventually_eq
      fun v => κ (ℓ v) * f (ℓ v) (x' v) (S' v)).2 fun v => ?_).apply_eq_of_preconnectedSpace 0 1⟩
  have h2 := hℓ.continuousAt.eventually (h1 (ℓ v) (ℓ v) (hi _))
  have h3 := (h.comp hℓ).eventually_mul_eq hS' ((hS (ℓ v)).comp hℓ) (fun v => hf (ℓ v)) (hi' v)
    (hi _)
  have h4 := hℓ.continuousAt.eventually
    ((hS (ℓ v)).eventually_isRegular h.continuous_green (hi (ℓ v)))
  filter_upwards [h2, h3, h4] with v' h2 h3 h4
  have h6 := (hS (ℓ v)).mul_self h4 (hf _)
  have h7 := (hS (ℓ v)).mul_self (hi (ℓ v)) (hf _)
  generalize f (ℓ v') (x (ℓ v) (ℓ v')) (S (ℓ v) (ℓ v')) = a at *
  generalize f (ℓ v) (x (ℓ v) (ℓ v)) (S (ℓ v) (ℓ v)) = b at *
  generalize f (ℓ v') (x' v') (S' v') = c at *
  generalize f (ℓ v) (x' v) (S' v) = d at *
  linear_combination a * c * h2 + κ (ℓ v) * b * h3 - κ (ℓ v') * c * h6 + κ (ℓ v) * d * h7

end Local

/-- **Signs over a simply connected space.**  Green operators, complex structures and limits `r`
move with a parameter, and the spaces of their values are isomorphic to one space.  Then there are
signs of the operators from `r` to limits which can be made complex linear, for all parameters, such
that they agree with the complex signs and do not jump. -/
theorem exists_areLinearSigns {W : Type*} [TopologicalSpace W] [SimplyConnectedSpace W]
    [LocallyPathConnectedSpace W] {S : W → Type*} [∀ w, NormedAddCommGroup (S w)]
    [∀ w, InnerProductSpace ℝ (S w)] [∀ w, CompleteSpace (S w)] (A : ∀ w, S w ≃L[ℝ] H)
    {R : ∀ w, PathOperator (S w)} (hR : Continuous fun w => operatorEquiv (A w) (R w))
    (hG : ∀ w, IsGreen (R w)) {J C r : ∀ w, S w →L[ℝ] S w}
    (hJ : Continuous fun w => (A w).arrowCongr (A w) (J w))
    (hC : Continuous fun w => (A w).arrowCongr (A w) (C w))
    (hr : Continuous fun w => (A w).arrowCongr (A w) (r w))
    (hJC : ∀ w, IsComplexFor (R w) (J w) (C w))
    (hri : ∀ w, (greenOperator (R w) (.const ℝ (r w))).IsInvertible)
    (hq : ∀ w, ∃ γ, conjugateTerm (J w) (C w) γ = γ ∧
      (greenOperator (R w) (.const ℝ γ)).IsInvertible) :
    ∃ f, AreLinearSignsOver A hσ R J C r f := by
  have hd : IsComplexFamily (fun w => operatorEquiv (A w) (R w))
      (fun w => (A w).arrowCongr (A w) (J w)) (fun w => (A w).arrowCongr (A w) (C w))
      fun w => (A w).arrowCongr (A w) (r w) :=
    ⟨hR, hJ, hC, hr, fun w => (hG w).congr (A w), fun w => (hJC w).congr (A w),
      fun w => isInvertible_greenOperator_congr (A w) (hri w)⟩
  obtain ⟨f, hf, h1⟩ := hd.exists_areLinearSigns hσ fun w => by
    obtain ⟨γ, h1, h2⟩ := hq w
    have h3 := IsLinearPath.congr (A w) (p := fun _ => γ) ⟨continuous_const, fun _ => h2, h1⟩
    exact ⟨_, h3.conjugateTerm_one, h3.isInvertible 0⟩
  refine ⟨fun w p => (f w fun z => (A w).arrowCongr (A w) (p z)).carried (pathEquiv (A w)).symm
    (pathEquiv (A w)).symm, fun w => (hf w).congr (A w) (hG w) (hJC w) (hri w),
      fun {ℓ x p q T} hℓ hx hT hp hT' hTi => ?_⟩
  exact h1 hℓ (x := fun v z => (A (ℓ v)).arrowCongr (A (ℓ v)) (x v z))
    (S := fun v => carried (pathEquiv (A (ℓ v))) (pathEquiv (A (ℓ v))) (T v))
    ⟨hx, hT, fun v => ((hp v).congr (A (ℓ v))).conjugateTerm_one, fun v => by
      rw [corner_carried, ← carriedClass_greenHull]
      exact comp_comp_mem_carriedClass (hT' v)⟩
    fun v => ⟨((hp v).congr (A (ℓ v))).isInvertible, isInvertible_carried (hTi v)⟩

end FurtherProofs.InstantonKnot
