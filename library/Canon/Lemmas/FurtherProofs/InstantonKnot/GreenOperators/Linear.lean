/-
Signs of operators over a line which become complex linear.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Rebased
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LinearPairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingGiven
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowSigns

/-!
# Operators over a line which become complex linear

Let a complex structure of the values commute with the inverse of a Green operator `R` up to a
constant term.  If an operator `1 + b R` is joined to its complex linear part, then its coherent
sign is the product of two numbers, which belong to the limits.  Isomorphisms which keep the signs
and the complex structure change all these numbers in the same way.

## Main definitions

* `FurtherProofs.InstantonKnot.IsComplexFor R J C`: the complex structure `J`.
* `FurtherProofs.InstantonKnot.onUnknowns R J C`: the complex structure of the unknowns.
* `FurtherProofs.InstantonKnot.linearised R J C z S`: the path to the complex linear part.
* `FurtherProofs.InstantonKnot.linearTerm J C z β`: the same path for a limit.

## Main results

* `FurtherProofs.InstantonKnot.IsComplexFor.isAlmostComplex`: operators whose limits are complex
  linear.
* `FurtherProofs.InstantonKnot.IsGreenLine.exists_isMultiple_complexSigns`: coherent signs are
  complex signs.
* `FurtherProofs.InstantonKnot.IsGreenLine.exists_linear`: **the signs of operators which become
  complex linear.**
-/

open scoped BoundedContinuousFunction Topology
open Filter MeasureTheory
open FurtherProofs.PropertyP
open FloerAnalysis (fibreMul coeFn_fibreMul)
open AffineMap (lineMap lineMap_apply_module')

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H}
  {J C : H →L[ℝ] H}

/-- The complex structure `J` of the values commutes with `R⁻¹` up to the term `C`. -/
structure IsComplexFor (R : PathOperator H) (J C : H →L[ℝ] H) : Prop where
  comp_self : J ∘L J = -.id ℝ H
  comp_comm : C ∘L J = -(J ∘L C)
  comm (f : SquarePaths H) : J.compLpL 2 volume (R f) - R (J.compLpL 2 volume f) =
    R (C.compLpL 2 volume (R f))

/-- The complex structure `R⁻¹ J R` of the unknowns. -/
def onUnknowns (R : PathOperator H) (J C : H →L[ℝ] H) : PathOperator H :=
  J.compLpL 2 volume + C.compLpL 2 volume ∘L R

section Values

variable {H' H'' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [NormedAddCommGroup H'']
  [InnerProductSpace ℝ H'']

theorem compLpL_compLpL (A : H' →L[ℝ] H'') (B : H →L[ℝ] H') (f : SquarePaths H) :
    A.compLpL 2 volume (B.compLpL 2 volume f) = (A ∘L B).compLpL 2 volume f := by
  refine Lp.ext ?_
  filter_upwards [A.coeFn_compLpL (p := 2) (B.compLpL 2 volume f), B.coeFn_compLpL (p := 2) f,
    (A ∘L B).coeFn_compLpL (p := 2) f] with t h1 h2 h3
  rw [h1, h2, h3]
  rfl

theorem neg_compLpL (A : H →L[ℝ] H') (f : SquarePaths H) :
    (-A).compLpL 2 volume f = -A.compLpL 2 volume f := by
  refine Lp.ext ?_
  filter_upwards [A.coeFn_compLpL (p := 2) f, (-A).coeFn_compLpL (p := 2) f,
    Lp.coeFn_neg (A.compLpL 2 volume f)] with t h1 h2 h3
  rw [h2, h3, Pi.neg_apply, h1]
  rfl

private theorem zero_compLpL : (0 : H →L[ℝ] H').compLpL 2 (volume : Measure ℝ) = 0 := by
  simpa using ContinuousLinearMap.add_compLpL (p := 2) (μ := (volume : Measure ℝ))
    (0 : H →L[ℝ] H') 0

end Values

namespace IsComplexFor

variable (h : IsComplexFor R J C)

include h

theorem apply_apply (f : SquarePaths H) : J.compLpL 2 volume (J.compLpL 2 volume f) = -f := by
  rw [compLpL_compLpL, h.comp_self, neg_compLpL, neg_inj]
  exact Lp.ext ((ContinuousLinearMap.id ℝ H).coeFn_compLpL f)

theorem apply_onUnknowns (f : SquarePaths H) :
    R (onUnknowns R J C f) = J.compLpL 2 volume (R f) := by
  rw [onUnknowns, add_apply, map_add, ContinuousLinearMap.comp_apply, ← h.comm, add_sub_cancel]

theorem onUnknowns_onUnknowns (f : SquarePaths H) : onUnknowns R J C (onUnknowns R J C f) = -f := by
  have h1 : onUnknowns R J C (onUnknowns R J C f) =
      J.compLpL 2 volume (J.compLpL 2 volume f + C.compLpL 2 volume (R f)) +
        C.compLpL 2 volume (J.compLpL 2 volume (R f)) :=
    congrArg (_ + C.compLpL 2 volume ·) (h.apply_onUnknowns f)
  rw [h1, map_add, h.apply_apply, compLpL_compLpL, compLpL_compLpL, h.comp_comm, neg_compLpL]
  abel

end IsComplexFor

/-- The conjugate of a term. -/
def conjugateTerm (J C β : H →L[ℝ] H) : H →L[ℝ] H := -(J ∘L β ∘L J + J ∘L C)

theorem continuous_conjugateTerm (J C : H →L[ℝ] H) : Continuous (conjugateTerm J C) :=
  ((continuous_const.clm_comp (continuous_id.clm_comp continuous_const)).add continuous_const).neg

/-- The complex linear part of the limit `β` for `z = 1`, and `β` for `z = 0`. -/
def linearTerm (J C : H →L[ℝ] H) (z : unitInterval) (β : H →L[ℝ] H) : H →L[ℝ] H :=
  lineMap β (conjugateTerm J C β) (z / 2 : ℝ)

theorem linearTerm_zero (J C β : H →L[ℝ] H) : linearTerm J C 0 β = β := by
  simp [linearTerm]

theorem continuous_linearTerm (J C β : H →L[ℝ] H) : Continuous fun z => linearTerm J C z β :=
  AffineMap.lineMap_continuous.comp (continuous_subtype_val.div_const 2)

/-- The complex linear part is equal to its conjugate. -/
theorem IsComplexFor.conjugateTerm_linearTerm (h : IsComplexFor R J C) (β : H →L[ℝ] H) :
    conjugateTerm J C (linearTerm J C 1 β) = linearTerm J C 1 β := by
  have h1 (x : H) : J (J x) = -x := DFunLike.congr_fun h.comp_self x
  have h2 (x : H) : C (J x) = -J (C x) := DFunLike.congr_fun h.comp_comm x
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [linearTerm, lineMap_apply_module', conjugateTerm, add_apply, neg_apply, sub_apply,
    smul_apply, ContinuousLinearMap.comp_apply, map_add, map_sub, map_smul, map_neg, h1, h2,
    Set.Icc.coe_one]
  module

private theorem exists_eq_conjugateTerm (J C : H →L[ℝ] H) (b : ℝ →ᵇ H →L[ℝ] H) :
    ∃ b' : ℝ →ᵇ H →L[ℝ] H, ∀ t, b' t = conjugateTerm J C (b t) :=
  ⟨-((ContinuousLinearMap.compL ℝ H H H J ∘L
    (ContinuousLinearMap.compL ℝ H H H).flip J).compLeftContinuousBounded ℝ b + .const ℝ (J ∘L C)),
      fun _ => rfl⟩

/-- The conjugate of an operator has the conjugate term. -/
theorem IsComplexFor.comp_greenOperator_comp (h : IsComplexFor R J C) {b b' : ℝ →ᵇ H →L[ℝ] H}
    (hb : ∀ t, b' t = conjugateTerm J C (b t)) :
    J.compLpL 2 volume ∘L greenOperator R b ∘L onUnknowns R J C = -greenOperator R b' := by
  refine ContinuousLinearMap.ext fun f => ?_
  have h1 (g : SquarePaths H) : fibreMul volume 2 b' g =
      -(J.compLpL 2 volume (fibreMul volume 2 b (J.compLpL 2 volume g)) +
        J.compLpL 2 volume (C.compLpL 2 volume g)) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_fibreMul b' g, Lp.coeFn_neg (J.compLpL 2 volume (fibreMul volume 2 b
        (J.compLpL 2 volume g)) + J.compLpL 2 volume (C.compLpL 2 volume g)),
      Lp.coeFn_add (J.compLpL 2 volume (fibreMul volume 2 b (J.compLpL 2 volume g)))
        (J.compLpL 2 volume (C.compLpL 2 volume g)),
      J.coeFn_compLpL (p := 2) (fibreMul volume 2 b (J.compLpL 2 volume g)),
      coeFn_fibreMul b (J.compLpL 2 volume g), J.coeFn_compLpL (p := 2) g,
      J.coeFn_compLpL (p := 2) (C.compLpL 2 volume g), C.coeFn_compLpL (p := 2) g] with
      t h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1, h2, Pi.neg_apply, h3, Pi.add_apply, h4, h5, h6, h7, h8, hb]
    rfl
  change J.compLpL 2 volume (J.compLpL 2 volume f + C.compLpL 2 volume (R f) +
    fibreMul volume 2 b (R (onUnknowns R J C f))) = -(f + fibreMul volume 2 b' (R f))
  rw [map_add, map_add, h.apply_onUnknowns, h.apply_apply, h1]
  abel

variable {σ : ℝ} {β₀ β₁ : H →L[ℝ] H} {T : PathOperator H}

/-- The limits of the conjugate of an operator. -/
theorem IsComplexFor.neg_comp_comp_mem_greenHull (h : IsComplexFor R J C)
    (hT : T ∈ greenHull σ R β₀ β₁) : -(J.compLpL 2 volume ∘L T ∘L onUnknowns R J C) ∈
      greenHull σ R (conjugateTerm J C β₀) (conjugateTerm J C β₁) := by
  obtain ⟨_, ⟨b, h₀, h₁, rfl⟩, hK⟩ := hT
  obtain ⟨b', hb⟩ := exists_eq_conjugateTerm J C b
  refine ⟨_, ⟨b', ?_, ?_, rfl⟩, ?_⟩
  · simp only [hb]
    exact ((continuous_conjugateTerm J C).tendsto _).comp h₀
  · simp only [hb]
    exact ((continuous_conjugateTerm J C).tendsto _).comp h₁
  · have h1 : -(J.compLpL 2 volume ∘L T ∘L onUnknowns R J C) - greenOperator R b' =
        -(J.compLpL 2 volume ∘L (T - greenOperator R b) ∘L onUnknowns R J C) := by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, h.comp_greenOperator_comp hb]
      abel
    rw [h1]
    exact neg_mem (comp_mem_approximable _ (mem_approximable_comp hK _))

/-- The complex linear part `(S - J S J) / 2` for `z = 1`, and `S` for `z = 0`. -/
def linearised (R : PathOperator H) (J C : H →L[ℝ] H) (z : unitInterval) {p q : ℕ}
    (S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)) :
    SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ) :=
  S - (z / 2 : ℝ) • (S + (J.compLpL 2 volume).prodMap (pairI q) ∘L S ∘L
    (onUnknowns R J C).prodMap (pairI p))

section Linearised

variable {p q : ℕ} (S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ))

theorem linearised_zero : linearised R J C 0 S = S := by
  simp [linearised]

theorem continuous_linearised : Continuous fun z => linearised R J C z S :=
  continuous_const.sub ((continuous_subtype_val.div_const 2).smul continuous_const)

theorem corner_linearised (z : unitInterval) : corner (linearised R J C z S) =
    lineMap (corner S) (-(J.compLpL 2 volume ∘L corner S ∘L onUnknowns R J C)) (z / 2 : ℝ) := by
  rw [lineMap_apply_module']
  refine ContinuousLinearMap.ext fun f => ?_
  have h1 : pairI p (0 : Fin p → ℝ) = 0 := map_zero _
  change (S (f, 0)).1 - (z / 2 : ℝ) • ((S (f, 0)).1 +
    J.compLpL 2 volume (S (onUnknowns R J C f, pairI p 0)).1) = (z / 2 : ℝ) •
      (-J.compLpL 2 volume (S (onUnknowns R J C f, 0)).1 - (S (f, 0)).1) + (S (f, 0)).1
  rw [h1]
  module

/-- Complex linear operators. -/
theorem linearised_one_comp (h : IsComplexFor R J C) (hp : Even p) (hq : Even q) :
    linearised R J C 1 S ∘L (onUnknowns R J C).prodMap (pairI p) =
      (J.compLpL 2 volume).prodMap (pairI q) ∘L linearised R J C 1 S := by
  have h1 (u : SquarePaths H × (Fin p → ℝ)) : (onUnknowns R J C).prodMap (pairI p)
      ((onUnknowns R J C).prodMap (pairI p) u) = -u :=
    Prod.ext (h.onUnknowns_onUnknowns u.1) (DFunLike.congr_fun (pairI_comp_pairI hp) u.2)
  have h2 (w : SquarePaths H × (Fin q → ℝ)) : (J.compLpL 2 volume).prodMap (pairI q)
      ((J.compLpL 2 volume).prodMap (pairI q) w) = -w :=
    Prod.ext (h.apply_apply w.1) (DFunLike.congr_fun (pairI_comp_pairI hq) w.2)
  refine ContinuousLinearMap.ext fun u => ?_
  change S ((onUnknowns R J C).prodMap (pairI p) u) - ((1 : unitInterval) / 2 : ℝ) •
    (S ((onUnknowns R J C).prodMap (pairI p) u) + (J.compLpL 2 volume).prodMap (pairI q)
      (S ((onUnknowns R J C).prodMap (pairI p) ((onUnknowns R J C).prodMap (pairI p) u)))) =
    (J.compLpL 2 volume).prodMap (pairI q) (S u - ((1 : unitInterval) / 2 : ℝ) • (S u +
      (J.compLpL 2 volume).prodMap (pairI q) (S ((onUnknowns R J C).prodMap (pairI p) u))))
  rw [h1, map_neg, map_neg, map_sub, map_smul, map_add, h2, Set.Icc.coe_one]
  module

end Linearised

/-- Operators whose limits are equal to their conjugates are **almost complex linear**. -/
theorem IsComplexFor.isAlmostComplex (hJ : IsComplexFor R J C)
    (hc : IsOperatorClass (greenHull σ R β₀ β₁)) (h₀ : conjugateTerm J C β₀ = β₀)
    (h₁ : conjugateTerm J C β₁ = β₁) (hT : T ∈ greenHull σ R β₀ β₁) :
    IsAlmostComplex (onUnknowns R J C) (J.compLpL 2 volume) T := by
  have h1 := hJ.neg_comp_comp_mem_greenHull hT
  rw [h₀, h₁] at h1
  have h2 := comp_mem_approximable (J.compLpL 2 volume) (hc.sub_mem hT h1)
  have h3 : J.compLpL 2 volume ∘L (-(J.compLpL 2 volume ∘L T ∘L onUnknowns R J C) - T) =
      T ∘L onUnknowns R J C - J.compLpL 2 volume ∘L T := by
    refine ContinuousLinearMap.ext fun f => ?_
    change J.compLpL 2 volume (-J.compLpL 2 volume (T (onUnknowns R J C f)) - T f) =
      T (onUnknowns R J C f) - J.compLpL 2 volume (T f)
    rw [map_sub, map_neg, hJ.apply_apply, neg_neg]
  rwa [h3] at h2

variable [CompleteSpace H] {hσ : σ * σ = 1} {𝓛 : Type*} {β : 𝓛 → H →L[ℝ] H}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}

omit [CompleteSpace H] in
private theorem onUnknowns_zero (R : PathOperator H) (J : H →L[ℝ] H) :
    onUnknowns R J 0 = J.compLpL 2 volume := by
  have h2 : (0 : H →L[ℝ] H).compLpL 2 (volume : Measure ℝ) = 0 := by
    simpa using ContinuousLinearMap.add_compLpL (p := 2) (μ := (volume : Measure ℝ))
      (0 : H →L[ℝ] H) 0
  rw [onUnknowns, h2, ContinuousLinearMap.zero_comp, add_zero]

/-- Coherent signs are complex signs if the complex structure commutes with `R`. -/
private theorem IsGreenLine.exists_isMultiple_zero (h : IsGreenLine hσ R β τ)
    (hJ : IsComplexFor R J 0) (hβ : ∀ s, conjugateTerm J 0 (β s) = β s) :
    ∃ ρ : 𝓛 → ℤ, (∀ s, ρ s * ρ s = 1) ∧ ∀ s t, IsMultiple (ρ s * ρ t)
      (greenHull σ R (β s) (β t)) (τ s t)
        (complexSigns (J.compLpL 2 volume) (J.compLpL 2 volume)) := by
  have h1 : J.compLpL 2 volume ∘L J.compLpL 2 volume = -.id ℝ (SquarePaths H) :=
    ContinuousLinearMap.ext hJ.apply_apply
  refine h.isSignedLine.exists_isMultiple (isSignedLine_complexSigns h1 h1 h.isSignedLine.isGlueing
    (.of_forall fun a => .of_forall fun r => ⟨fun u => ?_, fun u => ?_, fun v => ?_, fun v => ?_⟩)
      fun s t T hT => ?_)
  · exact (Prod.ext (compLpL_cutPath J _ _ u) (compLpL_cutPath J _ _ u)).symm
  · exact (Prod.ext (compLpL_cutPath J _ _ u) (compLpL_cutPath J _ _ u)).symm
  · exact ((map_add (J.compLpL 2 volume) _ _).trans (congrArg₂ (· + ·)
      (compLpL_cutPath J _ _ v.1) (compLpL_cutPath J _ _ v.2))).symm
  · exact ((map_add (J.compLpL 2 volume) _ _).trans (congrArg₂ (· + ·)
      (compLpL_cutPath J _ _ v.1) (compLpL_cutPath J _ _ v.2))).symm
  · have h2 := hJ.isAlmostComplex (h.isSignedLine.isOperatorClass s t) (hβ s) (hβ t) hT
    rwa [onUnknowns_zero] at h2

omit [CompleteSpace H] in
/-- Terms which are equal to their conjugates. -/
private theorem IsComplexFor.conjugateTerm_lineMap (h : IsComplexFor R J C) (β : H →L[ℝ] H) :
    conjugateTerm J C (lineMap β (conjugateTerm J C β) (1 / 2 : ℝ)) =
      lineMap β (conjugateTerm J C β) (1 / 2 : ℝ) := by
  have h1 (x : H) : J (J x) = -x := DFunLike.congr_fun h.comp_self x
  have h2 (x : H) : C (J x) = -J (C x) := DFunLike.congr_fun h.comp_comm x
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [lineMap_apply_module', conjugateTerm, add_apply, neg_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, map_add, map_sub, map_smul, map_neg, h1, h2]
  module

omit [CompleteSpace H] in
/-- Operators `1 + B R` are bounded below if this is so after `R`, on a dense set. -/
theorem isBelow_id_add_comp {B : PathOperator H} {𝒯 : Set (SquarePaths H)} (h𝒯 : Dense 𝒯) {c : ℝ}
    (h : ∀ f ∈ 𝒯, ‖R f‖ ≤ c * ‖f + B (R f)‖) : IsBelow (.id ℝ (SquarePaths H) + B ∘L R) := by
  have hcl : IsClosed {f | ‖R f‖ ≤ c * ‖f + B (R f)‖} := isClosed_le (by fun_prop) (by fun_prop)
  have h1 (f : SquarePaths H) : ‖R f‖ ≤ c * ‖f + B (R f)‖ := hcl.closure_subset_iff.2 h (h𝒯 f)
  refine ⟨(1 + ‖B‖ * |c|)⁻¹, by positivity, fun f => (inv_mul_le_iff₀ (by positivity)).2 ?_⟩
  change ‖f‖ ≤ (1 + ‖B‖ * |c|) * ‖f + B (R f)‖
  calc ‖f‖ ≤ ‖f + B (R f)‖ + ‖B (R f)‖ := by
        simpa using norm_sub_le (f + B (R f)) (B (R f))
    _ ≤ ‖f + B (R f)‖ + ‖B‖ * (|c| * ‖f + B (R f)‖) := by
        gcongr
        exact B.le_of_opNorm_le_of_le le_rfl ((h1 f).trans (by gcongr; exact le_abs_self c))
    _ = _ := by ring

private theorem conjugateTerm_sub {β β' : H →L[ℝ] H} (h : conjugateTerm J C β = β)
    (h' : conjugateTerm J C β' = β') : conjugateTerm J 0 (β - β') = β - β' := by
  conv_rhs => rw [← h, ← h']
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [conjugateTerm, add_apply, neg_apply, sub_apply, ContinuousLinearMap.comp_apply,
    map_sub, zero_apply, map_zero]
  abel

/-- The complex structure commutes with the Green operator of a complex linear operator. -/
private theorem IsComplexFor.comp_symm (h : IsComplexFor R J C) {γ : H →L[ℝ] H}
    (hγ : conjugateTerm J C γ = γ) {G : SquarePaths H ≃L[ℝ] SquarePaths H}
    (hG : G.toContinuousLinearMap = greenOperator R (.const ℝ γ)) :
    IsComplexFor (R ∘L G.symm.toContinuousLinearMap) J 0 ∧
      ∀ f, G (onUnknowns R J C f) = J.compLpL 2 volume (G f) := by
  have h1 (f : SquarePaths H) : G (onUnknowns R J C f) = J.compLpL 2 volume (G f) := by
    have h1 := h.comp_greenOperator_comp (b := .const ℝ γ) (b' := .const ℝ γ) fun _ => hγ.symm
    rw [← hG] at h1
    have h2 := congrArg (J.compLpL 2 volume) (DFunLike.congr_fun h1 f)
    have h3 := (h.apply_apply (G (onUnknowns R J C f))).symm.trans h2
    rw [neg_apply, map_neg, neg_inj] at h3
    exact h3
  refine ⟨⟨h.comp_self, by rw [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero,
    neg_zero], fun f => ?_⟩, h1⟩
  obtain ⟨g, rfl⟩ := G.surjective f
  rw [← h1, zero_compLpL, zero_apply, map_zero]
  change J.compLpL 2 volume (R (G.symm (G g))) - R (G.symm (G (onUnknowns R J C g))) = 0
  rw [G.symm_apply_apply, G.symm_apply_apply, h.apply_onUnknowns, sub_self]

private theorem isBelow_corner {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin 0 → ℝ)}
    (h : IsBelow S) : IsBelow (corner S) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun x => ?_⟩
  have h1 := h (x, 0)
  rwa [Prod.norm_def, Prod.norm_def, Subsingleton.elim (S (x, 0)).2 0, norm_zero,
    max_eq_left (norm_nonneg _), max_eq_left (norm_nonneg _)] at h1

/-- Isomorphisms which respect the complex structures keep complex signs. -/
private theorem complexSigns_carried_eq (hJ : IsComplexFor R J C)
    {a b : SquarePaths H ≃L[ℝ] SquarePaths H} {J' : PathOperator H}
    (ha : ∀ f, a (onUnknowns R J C f) = J' (a f))
    (hb : ∀ f, b (J.compLpL 2 volume f) = J.compLpL 2 volume (b f)) {p q : ℕ}
    {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}
    (hS : IsAlmostComplex (onUnknowns R J C) (J.compLpL 2 volume) (corner S))
    (hi : S.IsInvertible) : complexSigns J' (J.compLpL 2 volume) (carried a b S) =
      complexSigns (onUnknowns R J C) (J.compLpL 2 volume) S := by
  have h1 : a.toContinuousLinearMap ∘L onUnknowns R J C ∘L a.symm.toContinuousLinearMap = J' :=
    ContinuousLinearMap.ext fun f => (ha _).trans (congrArg J' (a.apply_symm_apply f))
  have h2 : b.toContinuousLinearMap ∘L J.compLpL 2 volume ∘L b.symm.toContinuousLinearMap =
      J.compLpL 2 volume :=
    ContinuousLinearMap.ext fun f => (hb _).trans (congrArg _ (b.apply_symm_apply f))
  have h3 := complexSigns_carried (J := onUnknowns R J C) (J' := J.compLpL 2 volume) a b
    (𝒟 := {corner (carried a b S)}) (ContinuousLinearMap.ext hJ.onUnknowns_onUnknowns)
    (ContinuousLinearMap.ext hJ.apply_apply) (by
      rintro _ rfl
      rw [corner_carried]
      convert hS using 1
      ext1 f
      simp) _ rfl (isInvertible_carried hi)
  rw [h1, h2, BorderFunction.carried_apply, one_mul] at h3
  exact h3

/-- **Coherent signs are complex signs** if the limits are complex linear. -/
theorem IsGreenLine.exists_isMultiple_complexSigns (h : IsGreenLine hσ R β τ)
    (hJ : IsComplexFor R J C) (hβ : ∀ s, conjugateTerm J C (β s) = β s) :
    ∃ ρ : 𝓛 → ℤ, (∀ s, ρ s * ρ s = 1) ∧ ∀ s t, IsMultiple (ρ s * ρ t)
      (greenHull σ R (β s) (β t)) (τ s t)
        (complexSigns (onUnknowns R J C) (J.compLpL 2 volume)) := by
  rcases isEmpty_or_nonempty 𝓛 with h𝓛 | ⟨⟨s₀⟩⟩
  · exact ⟨fun _ => 1, fun _ => one_mul 1, fun s => h𝓛.elim s⟩
  obtain ⟨G, hG⟩ := h.isInvertible s₀
  obtain ⟨hJ', h1⟩ := hJ.comp_symm (hβ s₀) hG
  obtain ⟨ρ, hρ, h2⟩ := (h.comp_symm hG).exists_isMultiple_zero hJ' fun s =>
    conjugateTerm_sub (hβ s) (hβ s₀)
  refine ⟨ρ, hρ, fun s t p q S hS i => ?_⟩
  have h3 : corner (carried G (.refl ℝ _) S) ∈
      greenHull σ (R ∘L G.symm.toContinuousLinearMap) (β s - β s₀) (β t - β s₀) := by
    rw [corner_carried]
    exact comp_symm_mem_greenHull hG hS
  have h4 := h2 s t _ h3 (isInvertible_carried i)
  rwa [BorderFunction.carried_apply, complexSigns_carried_eq hJ h1 (fun _ => rfl)
    (hJ.isAlmostComplex (h.isSignedLine.isOperatorClass s t) (hβ s) (hβ t) hS) i] at h4

omit [CompleteSpace H] in
/-- The limits of the paths to the complex linear parts. -/
private theorem carried_mem {γ : unitInterval → 𝓛 → H →L[ℝ] H}
    (hγ : ∀ z s, γ z s = lineMap (β s) (conjugateTerm J C (β s)) (z / 2 : ℝ))
    (hJ : IsComplexFor R J C) {φ : 𝓛 → 𝓛} {a b : SquarePaths H ≃L[ℝ] SquarePaths H}
    (hτ : KeepsLine φ a b (fun s t => greenHull σ R (β s) (β t)) τ)
    (ha : ∀ f, a (onUnknowns R J C f) = onUnknowns R J C (a f))
    (hb : ∀ f, b (J.compLpL 2 volume f) = J.compLpL 2 volume (b f)) {z : unitInterval} {s t : 𝓛}
    (h₀ : (greenHull σ R (β s) (β t)).Nonempty)
    (hc : IsOperatorClass (greenHull σ R (γ z s) (γ z t)))
    (hT : T ∈ greenHull σ R (γ z s) (γ z t)) :
    b.toContinuousLinearMap ∘L T ∘L a.symm.toContinuousLinearMap ∈
      greenHull σ R (γ z (φ s)) (γ z (φ t)) := by
  obtain ⟨K, hK⟩ := h₀
  have ha' (f) : a.symm (onUnknowns R J C f) = onUnknowns R J C (a.symm f) := by
    rw [a.symm_apply_eq, ha, a.apply_symm_apply]
  have h1 : b.toContinuousLinearMap ∘L (-(J.compLpL 2 volume ∘L K ∘L onUnknowns R J C)) ∘L
      a.symm.toContinuousLinearMap = -(J.compLpL 2 volume ∘L (b.toContinuousLinearMap ∘L K ∘L
        a.symm.toContinuousLinearMap) ∘L onUnknowns R J C) := by
    refine ContinuousLinearMap.ext fun f => ?_
    simp [hb, ha']
  rw [hγ, hγ] at hc hT ⊢
  refine comp_lineMap_mem_greenHull hK (hJ.neg_comp_comp_mem_greenHull hK) (hτ.mem hK) ?_ hc hT
  rw [h1]
  exact hJ.neg_comp_comp_mem_greenHull (hτ.mem hK)

/-- **The signs of operators which become complex linear.**  Isomorphisms which keep the signs and
the complex structure change the signs of all limits in the same way. -/
theorem IsGreenLine.exists_linear (h : IsGreenLine hσ R β τ) (hJ : IsComplexFor R J C)
    (hb : ∀ s, ∀ z, IsBelow (linearised R J C z
      (withoutBorder (greenOperator R (.const ℝ (β s)))))) :
    ∃ ρ : 𝓛 → ℤ, (∀ s, ρ s * ρ s = 1) ∧ (∀ {s t p q}
      {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}, Even p → Even q →
        corner S ∈ greenHull σ R (β s) (β t) → S.IsInvertible →
          (∀ z, IsBelow (linearised R J C z S)) → τ s t S = ρ s * ρ t) ∧
      ∀ {φ : 𝓛 → 𝓛} {a b : SquarePaths H ≃L[ℝ] SquarePaths H},
        KeepsLine φ a b (fun s t => greenHull σ R (β s) (β t)) τ →
          (∀ f, a (onUnknowns R J C f) = onUnknowns R J C (a f)) →
          (∀ f, b (J.compLpL 2 volume f) = J.compLpL 2 volume (b f)) →
            ∀ s t, ρ (φ s) * ρ (φ t) = ρ s * ρ t := by
  obtain ⟨γ, hγ⟩ : ∃ γ : unitInterval → 𝓛 → H →L[ℝ] H, ∀ z s,
      γ z s = lineMap (β s) (conjugateTerm J C (β s)) (z / 2 : ℝ) := ⟨_, fun _ _ => rfl⟩
  have hγ0 : γ 0 = β := funext fun s => by simp [hγ]
  have hγ1 (s : 𝓛) : conjugateTerm J C (γ 1 s) = γ 1 s := by
    simpa [hγ] using hJ.conjugateTerm_lineMap (β s)
  have hγb (s : 𝓛) (z : unitInterval) : IsBelow (greenOperator R (.const ℝ (γ z s))) := by
    have h1 := isBelow_corner (hb s z)
    have h2 := hJ.comp_greenOperator_comp (b := .const ℝ (β s))
      (b' := .const ℝ (conjugateTerm J C (β s))) fun _ => rfl
    rw [corner_linearised] at h1
    change IsBelow (lineMap (greenOperator R (.const ℝ (β s)))
      (-(J.compLpL 2 volume ∘L greenOperator R (.const ℝ (β s)) ∘L onUnknowns R J C))
        (z / 2 : ℝ)) at h1
    rw [h2, neg_neg, ← greenOperator_lineMap] at h1
    rw [hγ]
    exact h1
  have h0 := h
  rw [← hγ0] at h0
  obtain ⟨ς, hς, h1, h2⟩ := h0.exists_moving (R := fun _ => R) (β := γ) continuous_const
    (fun _ => h.isGreen) (fun s => by
      simp only [hγ]
      exact (AffineMap.lineMap_continuous (R := ℝ)).comp (continuous_subtype_val.div_const 2)) hγb
  rw [hγ0] at h1
  obtain ⟨ρ, hρ, h4⟩ := (hς 1).exists_isMultiple_complexSigns hJ hγ1
  refine ⟨ρ, hρ, fun {s t p q S} hp hq hS i hS' => ?_, fun {φ a b} hτ ha hb' s t => ?_⟩
  · have h5 (z) : corner (linearised R J C z S) ∈ greenHull σ R (γ z s) (γ z t) := by
      rw [corner_linearised, hγ, hγ]
      exact lineMap_mem_greenHull hS (hJ.neg_comp_comp_mem_greenHull hS) _
    have h6 : (linearised R J C 0 S).IsInvertible := by rwa [linearised_zero]
    have h7 := isInvertible_of_isBelow (continuous_linearised S) hS' h6
    obtain ⟨D, hD⟩ := h2 s t
    have h8 := hD.eq_of_continuous (continuous_linearised S) h5 h7 1 0
    rw [linearised_zero, h1 s t S hS i, one_mul] at h8
    have h9 := h4 s t _ (h5 1) (h7 1)
    rw [complexSigns_eq_one (ContinuousLinearMap.ext hJ.onUnknowns_onUnknowns)
      (ContinuousLinearMap.ext hJ.apply_apply) hp hq (linearised_one_comp S hJ hp hq) (h7 1),
      h8] at h9
    linear_combination -ρ s * ρ t * h9 - τ s t S * (ρ t * ρ t * hρ s + hρ t)
  · have hc (z s t) := (hς z).isSignedLine.isOperatorClass s t
    have hn (s t) : (greenHull σ R (β s) (β t)).Nonempty := by
      obtain ⟨p, q, S, hS, -⟩ := (h.isSignedLine.isOperatorClass s t).exists_isInvertible
      exact ⟨_, hS⟩
    have h5 : KeepsLine φ a b (fun s t => greenHull σ R (γ 0 s) (γ 0 t)) (ς 0) := by
      rw [hγ0]
      exact hτ.of_isMultiple h1
    have h6 := h5.moving (𝒟 := fun z s t => greenHull σ R (γ z s) (γ z t)) h2
      (fun {z s t T} hT => carried_mem hγ hJ hτ ha hb' (hn s t) (hc z s t) hT) 1
    obtain ⟨p, q, S, hS, i⟩ := (hc 1 s t).exists_isInvertible
    have h7 : corner (carried a b S) ∈ greenHull σ R (γ 1 (φ s)) (γ 1 (φ t)) := by
      rw [corner_carried]
      exact h6.mem hS
    have h8 := h4 s t S hS i
    have h9 := h4 (φ s) (φ t) _ h7 (isInvertible_carried i)
    rw [h6.sign_eq hS i, complexSigns_carried_eq hJ ha hb'
      (hJ.isAlmostComplex (hc 1 s t) (hγ1 s) (hγ1 t) hS) i, h8] at h9
    have h10 := ((hς 1).isSignedLine.orients s t).mul_self hS i
    linear_combination -ς 1 s t S * h9 - (ρ (φ s) * ρ (φ t) - ρ s * ρ t) * h10

/-- **The signs of operators which become complex linear.** -/
theorem IsGreenLine.exists_forall_eq_mul (h : IsGreenLine hσ R β τ) (hJ : IsComplexFor R J C)
    (hb : ∀ s, ∀ z, IsBelow (linearised R J C z
      (withoutBorder (greenOperator R (.const ℝ (β s)))))) :
    ∃ ρ : 𝓛 → ℤ, (∀ s, ρ s * ρ s = 1) ∧ ∀ {s t p q}
      {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}, Even p → Even q →
        corner S ∈ greenHull σ R (β s) (β t) → S.IsInvertible →
          (∀ z, IsBelow (linearised R J C z S)) → τ s t S = ρ s * ρ t := by
  obtain ⟨ρ, hρ, h1, -⟩ := h.exists_linear hJ hb
  exact ⟨ρ, hρ, h1⟩

end FurtherProofs.InstantonKnot
