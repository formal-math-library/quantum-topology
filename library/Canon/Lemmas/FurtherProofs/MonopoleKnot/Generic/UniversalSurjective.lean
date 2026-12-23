/-
The linearised problem with self-dual forms as parameters is onto.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.FredholmSlice
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Components
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Forms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.HasNecks
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.UniversalSlices
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Dimension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.FixedParameters
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.SliceBundles
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.WithLimits

/-!
# Self-dual forms make monopoles regular

At a monopole the linearised problem of a family with necks is Fredholm, and it takes all values
which fix the gauge.  If self-dual forms with support in a compact set outside the necks are
parameters as well, it is onto.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.snd_linearization_apply`: conditions on the
  parameters.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsCylindrical.isFredholm`: Fredholm operators.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasNecks.exists_surjective_universal`: the
  problem with self-dual forms as parameters.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory Function

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Family

open InstantonKnot

section Operators

variable {X Λ J Y Φ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup J] [NormedSpace ℝ J] [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {L : (X × Λ) × J →L[ℝ] Y × Φ}

/-- An operator with parameters and conditions on some of them is onto if only zero is orthogonal to
its values for given conditions. -/
private theorem surjective_of_forall_inner_eq_zero (hF : (L ∘L .inr ℝ (X × Λ) J).IsFredholm)
    (h0 : ∀ w a, (L ((w, 0), a)).2 = 0) (hΦ : ∀ φ, ∃ l, (L ((0, l), 0)).2 = φ)
    (h : ∀ p : Y, (∀ w a, ⟪p, (L ((w, 0), a)).1⟫ = 0) → p = 0) : Surjective L := by
  set D : X × J →L[ℝ] Y :=
    .fst ℝ Y Φ ∘L L ∘L (ContinuousLinearMap.inl ℝ X Λ).prodMap (.id ℝ J)
  have : FiniteDimensional ℝ ((Y × Φ) ⧸ (L ∘L .inr ℝ (X × Λ) J).range) := hF.finite_coker
  have h1 : IsClosed (D.range.comap (LinearMap.fst ℝ Y Φ) : Set (Y × Φ)) :=
    Submodule.isClosed_mono_of_finiteDimensional_quotient hF.isClosed_range <| by
      rintro _ ⟨a, rfl⟩
      exact ⟨(0, a), rfl⟩
  have h2 : IsClosed (D.range : Set Y) :=
    h1.preimage (continuous_id.prodMk continuous_const : Continuous fun y : Y => (y, (0 : Φ)))
  have : CompleteSpace D.range := h2.completeSpace_coe
  have h3 : Surjective D := LinearMap.range_eq_top.1 (Submodule.orthogonal_eq_bot_iff.1
    ((Submodule.eq_bot_iff _).2 fun p hp => h p fun w a =>
      (Submodule.mem_orthogonal' _ p).1 hp _ ⟨(w, a), rfl⟩))
  rintro ⟨y, φ⟩
  obtain ⟨l, hl⟩ := hΦ φ
  obtain ⟨⟨w, a⟩, hwa⟩ := h3 (y - (L ((0, l), 0)).1)
  refine ⟨((0, l), 0) + ((w, 0), a), ?_⟩
  rw [map_add]
  exact Prod.ext ((congrArg _ hwa).trans (add_sub_cancel _ _))
    ((congrArg₂ _ hl (h0 w a)).trans (add_zero _))

/-- An operator with more parameters than another one. -/
private theorem surjective_of_eq_add {L₀ : Λ × J →L[ℝ] Y × Φ} {β : X →L[ℝ] Y} {δ : Λ →L[ℝ] Φ}
    (hL : ∀ w a, (L ((w, 0), a)).1 = (L₀ (0, a)).1 + β w) (hδ : ∀ y a, (L (y, a)).2 = δ y.2)
    (hδ' : ∀ a, (L₀ (0, a)).2 = 0) (hδs : Surjective δ) (hF : (L₀ ∘L .inr ℝ Λ J).IsFredholm)
    (h : ∀ p, (∀ a, ⟪p, (L₀ (0, a)).1⟫ = 0) → (∀ w, ⟪p, β w⟫ = 0) → p = 0) :
    Surjective L ∧ (L ∘L .inr ℝ (X × Λ) J).IsFredholm ∧ ∀ a, L (0, a) = ((L₀ (0, a)).1, 0) := by
  have h1 (a : J) : L (0, a) = ((L₀ (0, a)).1, 0) :=
    Prod.ext ((hL 0 a).trans (by simp)) ((hδ 0 a).trans (map_zero δ))
  have h2 : L ∘L .inr ℝ (X × Λ) J = L₀ ∘L .inr ℝ Λ J :=
    ContinuousLinearMap.ext fun a => (h1 a).trans (Prod.ext rfl (hδ' a).symm)
  rw [h2]
  refine ⟨surjective_of_forall_inner_eq_zero (h2 ▸ hF) (fun w a => (hδ _ a).trans (map_zero δ))
    (fun φ => (hδs φ).imp fun l hl => (hδ _ 0).trans hl) fun p hp => ?_, hF, h1⟩
  have h3 (a : J) : ⟪p, (L₀ (0, a)).1⟫ = 0 := by simpa [hL] using hp 0 a
  have h4 : L₀ (0, 0) = 0 := map_zero L₀
  exact h p h3 fun w => by simpa [hL, h4] using hp w 0

end Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : S.Family Λ}

/-- **The derivative of conditions** on the parameters. -/
theorem snd_linearization_apply {Q : Problem S.theory Λ Φ} {f : Λ → Φ}
    (hQ : Q.condition = fun l _ => f l) {l : Λ} {u : M → PairSpace} (hf : DifferentiableAt ℝ f l)
    {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ} (hL : Q.IsLinearization (l, u) L)
    (l' : Λ) (J : S.pairs.jets) : (L (l', J)).2 = fderiv ℝ f l l' := by
  refine MetricBundle.jets_induction (P := fun J => (L (l', J)).2 = fderiv ℝ f l l')
    (isClosed_eq (by fun_prop) continuous_const) (fun J a _ hJ => ?_) J
  have h1 := (hL l' J a hJ).2
  rw [hQ] at h1
  exact h1.unique (hf.hasFDerivAt.hasLineDerivAt l')

/-- Inner products with self-dual forms. -/
private theorem integral_inner_eq_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : X →L[ℝ] S.targets.jets} {η : M → PairSpace} {w : X} (hA : S.targets.IsJet (A w).1 η)
    {c : ℝ} (hc : c ≠ 0) {p : Lp PairSpace 2 T.volume}
    (h : ⟪p, (c • (S.targets.jetValue ∘L A)) w⟫ = 0) : ∫ x, ⟪p x, η x⟫ ∂T.volume = 0 := by
  have h1 : ⟪p, S.targets.jetValue (A w)⟫ = 0 :=
    (mul_eq_zero.1 ((real_inner_smul_right _ _ _).symm.trans h)).resolve_left hc
  rw [← h1, L2.inner_def]
  exact integral_congr_ae (hA.fst_ae_eq.mono fun x hx => congrArg _ hx.symm)

/-- The linearised problem with self-dual forms as parameters is onto. -/
private theorem surjective_of_linearization {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η : X →ₗ[ℝ] M → PairSpace} {K : Set M} (hη : S.IsFormFamily K η) {A : X →L[ℝ] S.targets.jets}
    (hA : ∀ w, S.targets.IsJet (A w).1 (η w)) {c : ℝ} (hc : c ≠ 0)
    {L₀ : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    {L : (X × Λ) × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hL : ∀ w l J, L ((w, l), J) = L₀ (l, J) + (c • S.targets.jetValue (A w), 0)) {δ : Λ →L[ℝ] Φ}
    (hδ : ∀ l J, (L₀ (l, J)).2 = δ l) (hδs : Surjective δ)
    (hF : (L₀ ∘L .inr ℝ Λ S.pairs.jets).IsFredholm)
    (h : ∀ p : Lp PairSpace 2 T.volume, (∀ J, ⟪p, (L₀ (0, J)).1⟫ = 0) →
      (∀ η, S.IsForm η → tsupport η ⊆ interior K → ∫ x, ⟪p x, η x⟫ ∂T.volume = 0) → p = 0) :
    Surjective L ∧ (L ∘L .inr ℝ (X × Λ) S.pairs.jets).IsFredholm ∧
      ∀ J, L (0, J) = ((L₀ (0, J)).1, 0) :=
  surjective_of_eq_add (β := c • (S.targets.jetValue ∘L A))
    (fun w J => congrArg Prod.fst (hL w 0 J))
    (fun y J => (congrArg Prod.snd (hL y.1 y.2 J)).trans ((add_zero _).trans (hδ y.2 J)))
    (fun J => (hδ 0 J).trans (map_zero _)) hδs hF fun p hp hp' => h p hp
      (hη.integral_eq_zero fun w => integral_inner_eq_zero (hA w) hc (hp' w))

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {κ : Type*} [Finite κ]
  {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε}

/-- **The linearised problem at a monopole** is a Fredholm operator. -/
theorem IsCylindrical.isFredholm [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ]
    (hP : P.IsCylindrical W) (hN : ∀ k, (N k).IsRegular) {c : Λ → (M → PairSpace) → Φ}
    (hc : S.theory.IsCondition c) {z : Λ × (M → PairSpace)} (hz : (P.problem c).IsSolution z)
    {x : ∀ k, (N k).CriticalClass} (hx : z.2 ∈ withLimits W.toEnd x)
    {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hL : (P.problem c).IsLinearization z L) : L.IsFredholm := by
  obtain ⟨w, hwf, hw, y, hy, h⟩ := W.exists_isAsymptotic_of_mem_withLimits hN hP.hasEnds hz hx
  have hyn (k : κ) := (hN k).isNondegenerate (hy k).isMonopole
  obtain ⟨d, hd⟩ := exists_hasDimension W.isEndSystem (fun k => (hyn k).1) (fun k => (hyn k).2)
    hP.hasEnds.isAdapted (hP.posDef z.1) hc h.1 h.2
  obtain ⟨L', hL', hF, -⟩ := (P.isGaugeInvariant_problem hc).hasDimension hwf hz.isField
    ((equivalence_isGaugeEquivalent T).symm hw) hd
  exact hL'.eq hL ▸ hF

variable (hP : P.HasNecks W) (hN : ∀ k, (N k).IsRegular)
include hP hN

variable (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, 0 < W.time x) {K : Set M}
  (hK : ∀ m, Disjoint K (P.neckTerm m).support)
  (hKU : ∀ U : Set M, IsClopen U → U.Nonempty → (U ∩ interior K).Nonempty)
include hM hK hKU

/-- The range of the linearised problem at a monopole. -/
private theorem HasNecks.range_linearization {c : Λ → (M → PairSpace) → Φ} {l : Λ}
    {u : M → PairSpace} (hu : P.IsCentre u) (hz : (P.problem c).IsSolution (l, u))
    {x : ∀ k, (N k).CriticalClass} (hx : u ∈ withLimits W.toEnd x)
    {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hL : (P.problem c).IsLinearization (l, u) L) (hF : (L ∘L .inr ℝ Λ S.pairs.jets).IsFredholm) :
    (∀ g : Lp PairSpace 2 T.volume,
      (∀ᵐ x ∂T.volume, (∀ i : Fin 3, (g x).fst i.succ = 0) ∧ (g x).snd = 0) →
        ∃ J, (L (0, J)).1 = g) ∧
    ∀ p : Lp PairSpace 2 T.volume, (∀ J, ⟪p, (L (0, J)).1⟫ = 0) →
      (∀ η, S.IsForm η → tsupport η ⊆ interior K → ∫ x, ⟪p x, η x⟫ ∂T.volume = 0) → p = 0 := by
  have hE := hP.hasEnds
  obtain ⟨ι, t, N', J', hS⟩ := hP.exists_isNeckSystem l
  obtain ⟨R, hR⟩ := W.isEndSystem.exists_isCurvatureBound fun k =>
    (W.toEnd k).isSliceBundle_targets
  have hne (V : Set M) (hV : IsClopen V) (hV0 : V.Nonempty) : ∃ x ∈ V, (u x).snd ≠ 0 :=
    Ends.exists_snd_ne_zero hM hN hE hz hx hV hV0
  exact ⟨fun g hg => hS.exists_apply_eq hu hz.equation_eq_zero hL W.isEndSystem.isExhaustion hR hne
    hF hg, fun p hp hη => hS.eq_zero_of_forall_form hu hz.equation_eq_zero hL
      W.isEndSystem.isExhaustion hR hne isOpen_interior (fun x hx m => .inr
        (disjoint_left.1 (hK m) (interior_subset hx))) hKU hp hη⟩

variable [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Φ] {f : Λ → Φ} (hf : ContDiff ℝ ∞ f) {l : Λ}
  {u : M → PairSpace} (hu : P.IsCentre u) {x : ∀ k, (N k).CriticalClass}
  (hx : u ∈ withLimits W.toEnd x)
include hf hu hx

/-- The linearised problem at a monopole exists. -/
private theorem HasNecks.exists_linearization (hz : (P.problem fun l _ => f l).IsSolution (l, u)) :
    ∃ L, (P.problem fun l _ => f l).IsLinearization (l, u) L ∧
      (L ∘L .inr ℝ Λ S.pairs.jets).IsFredholm ∧
      (∀ g : Lp PairSpace 2 T.volume,
        (∀ᵐ x ∂T.volume, (∀ i : Fin 3, (g x).fst i.succ = 0) ∧ (g x).snd = 0) →
          ∃ J, (L (0, J)).1 = g) ∧
      ∀ p : Lp PairSpace 2 T.volume, (∀ J, ⟪p, (L (0, J)).1⟫ = 0) →
        (∀ η, S.IsForm η → tsupport η ⊆ interior K → ∫ x, ⟪p x, η x⟫ ∂T.volume = 0) → p = 0 := by
  have hc := S.theory.isCondition_of_contDiff hf
  obtain ⟨L, hL⟩ := W.exists_isLinearization hN hP.hasEnds hz hc
  have hF := isFredholm_comp_inr (hP.isFredholm hN hc hz hx hL)
  exact ⟨L, hL, hF, hP.range_linearization hN hM hK hKU hu hz hx hL hF⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {η : X →ₗ[ℝ] M → PairSpace}
  {b : Λ → ℝ} {w : X}

/-- **Self-dual forms make monopoles regular**, if their coefficient is not zero. -/
theorem HasNecks.exists_surjective_universal (hη : S.IsFormFamily K η) (hb : ContDiff ℝ ∞ b)
    (hz : (P.universal b η f).IsSolution ((w, l), u)) (hbl : b l ≠ 0)
    (hfl : Surjective (fderiv ℝ f l)) :
    ∃ L, (P.universal b η f).IsLinearization ((w, l), u) L ∧ Surjective L ∧
      (L ∘L .inr ℝ (X × Λ) S.pairs.jets).IsFredholm ∧ ∀ g : Lp PairSpace 2 T.volume,
        (∀ᵐ x ∂T.volume, (∀ i : Fin 3, (g x).fst i.succ = 0) ∧ (g x).snd = 0) →
          (g, 0) ∈ (L ∘L .inr ℝ (X × Λ) S.pairs.jets).range := by
  obtain ⟨L₀, hL₀, hF₀, h1, h2⟩ := (hP.addForm hb (hη.isForm w)).exists_linearization hN hM hK hKU
    hf ⟨hu.isSmooth, hu.exists_orderSize_le, hu.exists_isConstantFarOut⟩ hx
    ⟨hz.isField, (universal_equation hb _ l u).symm.trans hz.equation_eq_zero,
      hz.condition_eq_zero⟩
  obtain ⟨A, hA⟩ := hη.exists_isJet
  obtain ⟨L, hL, hLA⟩ := exists_isLinearization_universal hb (hη.isForm w) hA hL₀
  obtain ⟨h3, h4, h5⟩ := surjective_of_linearization hη hA hbl hLA
    (snd_linearization_apply rfl (hf.differentiable (by simp) l) hL₀) hfl hF₀ h2
  exact ⟨L, hL, h3, h4, fun g hg => (h1 g hg).imp fun J hJ => (h5 J).trans (Prod.ext hJ rfl)⟩

end FurtherProofs.MonopoleKnot.SpincBundle.Family
