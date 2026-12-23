/-
Transport along equations on slow paths over an orbifold whose terms depend on two times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowTransport
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CoherentTransport
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MovedSlowPaths

/-!
# Transport on slow paths over orbifolds

The borders which orient critical connections and trajectories frame operators on slow paths.  If
the paths have to decay faster than a small exponential, then the borders frame the same operators,
and they have signs over the cylinder.  Transport along equations whose terms depend on two times
gives the product of the signs of four borders.

## Main definitions

* `FurtherProofs.Orbifold.IsSlowSpace.fasterSpaces`: faster paths as sections of class `L²`
  over the cylinder.
* `FurtherProofs.Orbifold.slidingOperator β B δ p q`: the operators over the cylinder.

## Main results

* `FurtherProofs.Orbifold.IsSlidingTerm.eventually_isFraming`: framings on faster paths are
  framings on all slow paths.
* `FurtherProofs.Orbifold.IsSlidingTerm.eventually_exists_hasSign`: framings have signs.
* `FurtherProofs.Orbifold.IsSlidingTerm.eventually_transportSign_of_hasSign`: transport to an
  equation which switches early.
* `FurtherProofs.Orbifold.IsSlidingTerm.eventually_transportSign`: transport from a late to an
  early switch.
-/

open Filter Manifold MeasureTheory Module Set Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border TransportSign)
open SpectralFlow (SolvableOperator)
open FurtherProofs.InstantonKnot
  (AreLocalForms BorderFunction HasRates HasSmoothCore IsGappedTerm IsPathOperator IsSlidingTerm
  IsSlowSpace IsWeakEigenvector WeakSpaces continuous_diagonal cylinderSymbol diagonal
  diagonal_apply eventually_forall_le exists_isHyperbolic_sub_smul fasterPart fasterPart_le
  fasterPart_mono fasterPaths hasRates_mul hasRates_weightExponent orderSize tendsto_coe_add_atBot
  tendsto_coe_add_atTop tendsto_diagonal termCongr termCongr_refl weightedTerm)
open scoped BoundedContinuousFunction ContDiff Manifold RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]

/-- The slices of the cylinder carry the Borel sets. -/
local instance : MeasurableSpace N := borel N

/-- The slices of the cylinder carry the Borel sets. -/
local instance : BorelSpace N := ⟨rfl⟩

variable {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V}
  {A : End ℝ (SmoothSection F)} {hA : SolvableOperator A}
  {k k' : EReal → EReal → End ℝ (SmoothSection F)}
  {B : C(EReal × EReal, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))}
  {X : Type*} [AddCommGroup X] [Module ℝ X] {U : Submodule ℝ X}
  {Φ : U →ₗ[ℝ] ℝ → SmoothSection F} {D : EReal → EReal → X → X}

/-- **Faster paths are dense** among the slow ones. -/
theorem IsSlowSpace.denseRange_value {δ δ' η : ℝ} {φ : ℝ → ℝ} (h : IsSlowSpace hA Φ δ') (hη : 0 < η)
    (hφ : HasRates φ η δ') {U₁ : Submodule ℝ X} {Φ₁ : U₁ →ₗ[ℝ] ℝ → SmoothSection F}
    (h₁ : IsSlowSpace hA Φ₁ δ) (hδ : 0 < δ) (hU : U₁ ≤ U) (hΦ₁ : Φ₁ = Φ ∘ₗ Submodule.inclusion hU) :
    DenseRange fun u : U₁ =>
      ((IsSlowSpace.isSquareSpace h hη hφ).weakSpaces hφ.contDiff).value ⟨u, hU u.2⟩ := by
  subst hΦ₁
  have h2 := IsSlowSpace.isSquareSpace h₁ hδ (hasRates_mul δ)
  have h3 : IsSquareSpace (Φ ∘ₗ Submodule.inclusion hU) φ := ⟨h2.injective, h2.continuous,
    fun u => (IsSlowSpace.isSquareSpace h hη hφ).memLp ⟨u, hU u.2⟩, h2.exists_eq_smul⟩
  exact (h3.weakSpaces hφ.contDiff).denseRange_value

/-- The faster paths as square integrable sections after the weight `exp (δ t)`. -/
abbrev IsSlowSpace.fasterSpaces (h : IsSlowSpace hA Φ 0) {δ : ℝ} (hδ : 0 < δ) :
    WeakSpaces (fasterPart hA Φ δ) F.cylinder.jets (Lp V 2 T.cylinder.volume) :=
  (IsSlowSpace.isSquareSpace (h.faster hδ.le) hδ (hasRates_mul δ)).weakSpaces
    (hasRates_mul δ).contDiff

variable (β B) in
/-- The operator over the cylinder with the terms `B (t + p, t + q)` after the weight
`exp (δ t)`. -/
abbrev slidingOperator (δ : ℝ) (p q : EReal) :
    F.cylinder.jets →L[ℝ] Lp V 2 T.cylinder.volume :=
  diagonalOperator (Ψ := T.earlyEnd) (F := F) (cylinderSymbol β)
    (weightedTerms (.refl ℝ (SmoothSection F)) B δ) p q

variable (B) in
/-- The terms after the weight. -/
theorem sub_smul_id_eq_weightedTerms (δ : ℝ) (z : EReal × EReal) :
    (B z - δ • .id ℝ _ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) =
      weightedTerms (Ψ := T.earlyEnd) (F := F) (.refl ℝ (SmoothSection F)) B δ z :=
  congrArg (· - _) (termCongr_refl (B z)).symm

omit [T2Space N] in
/-- Local forms on the slow paths are local forms on the faster ones. -/
private theorem areLocalForms_fasterPaths {ν : Seminorm ℝ (SmoothSection F)} {Q₀ : Set (X → ℝ)}
    (hQ₀ : AreLocalForms Φ ν Q₀) (δ : ℝ) : AreLocalForms (fasterPaths hA Φ δ) ν Q₀ := fun l hl =>
  let ⟨h, t, C, hC⟩ := hQ₀ l hl
  ⟨(h.mk' _ ∘ₗ Submodule.inclusion fasterPart_le).isLinear, t, C,
    fun u => hC ⟨u, fasterPart_le u.2⟩⟩

namespace IsSlidingTerm

variable (h : IsSlidingTerm hA k B)
  (h' : ∀ p q (v : SmoothSection F), ContinuousLinearMap.adjoint (B (p, q)) v = k' p q v)
  (hc : HasSmoothCore hA) (hΦ : IsSlowSpace hA Φ 0)
  (hD : ∀ p q, IsPathOperator A (fun t => k (t + p) (t + q)) Φ (D p q))
  (hβ : IsParallelSymbol F F β) (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
  (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
  (hβA : -hβ.operator = A)

include h h' hc hΦ hD hs hcl hβA

/-- **The equations are realised** by Fredholm operators over the cylinder after each small
exponential weight. -/
theorem eventually_realises : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) (p q : EReal),
    (slidingOperator β B δ p q).IsFredholm ∧
      (IsSlowSpace.fasterSpaces hΦ hδ).Realises (D p q) (slidingOperator β B δ p q) := by
  have hL : IsTimeOperator A (F.cylinder.diracOperator (cylinderSymbol β) 0) :=
    hβA ▸ hβ.isTimeOperator hs hcl
  filter_upwards [eventually_isFredholm h h' hc hΦ hD hβ hs hcl hβA,
    eventually_isSwitched h h' hc hΦ hD hL 0] with δ h1 h2 hδ p q
  exact ⟨h1 p q, (h2 hδ).realises p q⟩

/-- **Framings on faster paths** are framings on all slow paths. -/
theorem eventually_isFraming {Q₀ : Set (X → ℝ)} (hQ₀ : ∀ l ∈ Q₀, IsLinearMap ℝ fun u : U => l u) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (p q : EReal) {f : Border X X},
      f.IsFraming (D p q) (fasterPart hA Φ δ) (fasterPart hA Φ δ) Q₀ →
        f.IsFraming (D p q) U U Q₀ := by
  filter_upwards [self_mem_nhdsWithin, eventually_forall_le
    ((eventually_realises h h' hc hΦ hD hβ hs hcl hβA).and (h.eventually_gains h' hc hΦ hD))]
    with δ hδ h2 p q f hf
  have h3 {δ' : ℝ} (hδ' : 0 < δ') (hle : δ' ≤ δ) :
      f.IsFraming (D p q) (fasterPart hA Φ δ') (fasterPart hA Φ δ') Q₀ := by
    obtain ⟨h4, h5⟩ := (h2 δ' hδ' hle).1 hδ' p q
    exact h5.isFraming_of_le h4 (fun v hv => (h2 δ hδ le_rfl).2 p q v (fasterPart_le hv))
      (fasterPart_mono hle) (IsSlowSpace.denseRange_value (hΦ.faster hδ'.le) hδ' (hasRates_mul δ')
        (hΦ.faster (le_of_lt hδ)) hδ
        (fasterPart_mono hle) rfl) (fun l hl => ((hQ₀ l hl).mk' _ ∘ₗ
          Submodule.inclusion fasterPart_le).isLinear) hf
  have hQ : IsLinearMap ℝ fun u : U => f.Q u :=
    ⟨fun u v => funext fun k => (hQ₀ _ (hf.2.1 k)).map_add u v,
      fun c u => funext fun k => (hQ₀ _ (hf.2.1 k)).map_smul c u⟩
  refine ⟨fun j => fasterPart_le (hf.1 j), hf.2.1, fun u hu v hv => hQ.map_add ⟨u, hu⟩ ⟨v, hv⟩,
    fun c u hu => hQ.map_smul c ⟨u, hu⟩, fun g hg y => ?_⟩
  obtain ⟨δ', h4, h5⟩ := ((hΦ.eventually_mem_fasterPart hg).and (Ioc_mem_nhdsGT hδ)).exists
  obtain ⟨x, ⟨hx, hx'⟩, hu⟩ := (h3 h5.1 h5.2).2.2.2.2 g h4 y
  refine ⟨x, ⟨fasterPart_le hx, hx'⟩, fun z hz => hu z ⟨?_, hz.2⟩⟩
  refine (h2 δ' h5.1 h5.2).2 p q _ hz.1 ?_
  rw [eq_sub_of_add_eq (congrArg Prod.fst hz.2 : _ + ∑ j, z.2 j • f.ψ j = g)]
  exact sub_mem h4 (sum_mem fun j _ => Submodule.smul_mem _ _ ((h3 h5.1 h5.2).1 j))

/-- **Framings have signs** after each small exponential weight. -/
theorem eventually_exists_hasSign {Q₀ : Set (X → ℝ)} {p q : EReal} {f : Border X X}
    (hf : f.IsFraming (D p q) U U Q₀) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) σ,
      ∃ s, (IsSlowSpace.fasterSpaces hΦ hδ).HasSign (slidingOperator β B δ p q) σ f s := by
  filter_upwards [eventually_realises h h' hc hΦ hD hβ hs hcl hβA, h.eventually_gains h' hc hΦ hD,
    eventually_all.2 fun j => hΦ.eventually_mem_fasterPart (hf.1 j)] with δ h2 h3 h4 hδ σ
  obtain ⟨h5, h6⟩ := h2 hδ p q
  exact h6.exists_hasSign h5 ((h3 p q).isFraming fasterPart_le hf h4) σ

/-- **Equations with moving times** are a continuous family. -/
private theorem exists_realisesFamily
    (hgap : ∀ τ x y, IsWeakEigenvector (-A + k' ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0) {m : ℕ}
    {Q₀ : Set (X → ℝ)} (hQ₀ : AreLocalForms Φ (orderSize hA m) Q₀) :
    ∃ (η : ℝ) (hη : 0 < η), ∀ {p q : ℝ → ℝ}, Continuous p → Continuous q →
      ((IsSlowSpace.isSquareSpace hΦ hη (hasRates_weightExponent η 0)).weakSpaces
        (hasRates_weightExponent η 0).contDiff).RealisesFamily Q₀ (Icc 0 1)
          (fun x => D (p x) (q x)) fun x => F.evolution β (weightedTerm (.refl ℝ (SmoothSection F))
            (hasRates_weightExponent η 0) (diagonal B (p x) (q x))) := by
  have h0 (a b : EReal) (v : SmoothSection F) : B (a, b) v = (k a b v : SmoothSection F) := by
    simpa [diagonal_apply] using (h.isOrderZero a b).apply_coe 0 v
  obtain ⟨η₁, hη₁, h1⟩ := exists_isHyperbolic_sub_smul hA.toRegularOperator.neg (h0 ⊥ ⊥) (h' ⊥ ⊥)
  obtain ⟨η₂, hη₂, h2⟩ := exists_realises_evolution (X := X) hA hc
    (hβA ▸ hβ.isTimeOperator hs hcl) (B (⊥, ⊥))
  have hη := lt_min hη₁ hη₂
  obtain ⟨c, hc', h3⟩ := h1 _ hη (min_le_left _ _)
  refine ⟨min η₁ η₂, hη, fun {p q} hp hq => ?_⟩
  have h4 (x : ℝ) : Tendsto (diagonal B (p x) (q x)) atBot (𝓝 (B (⊥, ⊥))) :=
    tendsto_diagonal (tendsto_coe_add_atBot (EReal.coe_ne_top _))
      (tendsto_coe_add_atBot (EReal.coe_ne_top _))
  have h5 (x : ℝ) : Tendsto (diagonal B (p x) (q x)) atTop (𝓝 (B (⊤, ⊤))) :=
    tendsto_diagonal (tendsto_coe_add_atTop (EReal.coe_ne_bot _))
      (tendsto_coe_add_atTop (EReal.coe_ne_bot _))
  refine (IsSlowSpace.isSquareSpace hΦ hη (hasRates_weightExponent _ 0)).realisesFamily _
    (fun x _ => h2 hΦ hη (hasRates_weightExponent _ 0) (min_le_right _ _) (h.isOrderZero _ _)
      (h4 x) (h5 x) (h' ⊤ ⊤) hgap (hD _ _)) (fun x _ => ?_) ?_ hQ₀
        (fun u => (hΦ.contDiff_embed u m).continuous.norm) fun x _ l hl => ?_
  · exact IsGappedTerm.isFredholm_evolution ⟨h.isOrderZero _ _, h4 x, _, k ⊤ ⊤, k' ⊤ ⊤, h5 x,
      h0 ⊤ ⊤, h' ⊤ ⊤, hgap⟩ hβ hs hcl (fun v => by rw [hβA]; rfl) hc' h3
        (hasRates_weightExponent _ 0)
  · have h6 : Continuous fun x => weightedTerm (.refl ℝ (SmoothSection F))
        (hasRates_weightExponent (min η₁ η₂) 0) (diagonal B (p x) (q x)) :=
      (((termCongr (.refl ℝ (SmoothSection F))).compLeftContinuousBounded ℝ).continuous.comp
        ((continuous_diagonal B).comp (hp.prodMk hq))).sub continuous_const
    exact (continuous_const.add ((F.sliceTerm.continuous.comp h6).clm_comp
      continuous_const)).continuousOn
  · have h6 {f : ℝ → ℝ} (hf : Continuous f) : Tendsto (fun i => ((f i + 0 : ℝ) : EReal)) l
        (𝓝 (f x)) := by
      simp only [add_zero]
      exact ((continuous_coe_real_ereal.comp hf).tendsto x).mono_left
        (hl.trans nhdsWithin_le_nhds)
    exact h.looksLike hc m hΦ.contDiff_embed (fun p q v w =>
      (hΦ.solvesPath_iff hc (h.isOrderZero p q) (hD p q)).2) _ (h6 hp) (h6 hq)

/-- **Transport on faster paths** is transport on all slow paths. -/
private theorem eventually_transportSign_of_faster
    (hgap : ∀ τ x y, IsWeakEigenvector (-A + k' ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0) {m : ℕ}
    {Q₀ : Set (X → ℝ)} (hQ₀ : AreLocalForms Φ (orderSize hA m) Q₀) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ {p q : ℝ → ℝ}, Continuous p → Continuous q →
      ∀ {f g : Border X X} {s : ℤ},
        TransportSign (fun x => D (p x) (q x)) (fasterPart hA Φ δ) (fasterPart hA Φ δ) Q₀ f g s →
          s ≠ 0 → TransportSign (fun x => D (p x) (q x)) U U Q₀ f g s := by
  obtain ⟨η, hη, h1⟩ := exists_realisesFamily h h' hc hΦ hD hβ hs hcl hβA hgap hQ₀
  filter_upwards [self_mem_nhdsWithin, h.eventually_gains h' hc hΦ hD] with δ hδ h2 p q hp hq f g s
    h3 hs
  obtain ⟨h4, h5⟩ := h3.isFraming hs
  exact (h1 hp hq).transportSign_of_le (fun x _ => h2 _ _) fasterPart_le
    (IsSlowSpace.denseRange_value hΦ hη (hasRates_weightExponent η 0) (hΦ.faster (le_of_lt hδ)) hδ
      fasterPart_le rfl) h4 h5 h3

section Transport

variable (hgap : ∀ τ x y, IsWeakEigenvector (-A + k' ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0) {m : ℕ}
  {Q₀ : Set (X → ℝ)} (hQ₀ : AreLocalForms Φ (orderSize hA m) Q₀) {τ : ℝ → X → X}
  (hτ : ∀ c (v w : U), (∀ t, Φ v t = Φ w (t - c)) → v = τ c w)
  (hQτ : ∀ l ∈ Q₀, ∀ c, (fun u => l (τ c u)) ∈ Q₀)
  (hsep : ∀ u ∈ U, (∀ l ∈ Q₀, l u = 0) → u = 0)

include hgap hQ₀ hτ hQτ hsep

/-- **Transport to an equation which switches early** gives the product of the signs of three
borders: one of the equation at the beginning, one of the early equation and one of the late one. -/
theorem eventually_transportSign_of_hasSign :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type*}
      {γ : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
      {σ : 𝓛 → 𝓛 → BorderFunction F.cylinder.jets (Lp V 2 T.cylinder.volume)},
      AreLineSigns (Ψ := T.earlyEnd) (F := F) (cylinderSymbol β) (.id ℝ V) (.id ℝ V)
        F.isIdentification_translate γ σ →
      ∀ {x y z : 𝓛}, γ x = B (⊤, ⊤) - δ • .id ℝ _ → γ y = B (⊤, ⊥) - δ • .id ℝ _ →
      γ z = B (⊥, ⊥) - δ • .id ℝ _ → ∀ {b c f : Border X X} {sb sc sf : ℤ} {p : ℝ},
        (IsSlowSpace.fasterSpaces hΦ hδ).HasSign (slidingOperator β B δ ⊤ 0) (σ x y) b sb →
        (IsSlowSpace.fasterSpaces hΦ hδ).HasSign (slidingOperator β B δ 0 ⊥) (σ y z) c sc →
        (IsSlowSpace.fasterSpaces hΦ hδ).HasSign (slidingOperator β B δ p 0) (σ x z) f sf →
        (∀ k, (fun u => b.Q u k) ∈ Q₀) → (∀ k, (fun u => c.Q u k) ∈ Q₀) →
        (∀ k, (fun u => f.Q u k) ∈ Q₀) → Even c.m → Even c.n → sf * (sc * sb) ≠ 0 →
        ∀ᶠ T : ℝ in atTop, TransportSign (fun r => D ((p + r * (T - p) : ℝ) : EReal) (0 : ℝ)) U U Q₀
          f ((c.transport (τ (-T)) (τ T)).append (b.transport (τ 0) (τ (-0))))
          (sf * (sc * sb)) := by
  filter_upwards [eventually_isSwitched h h' hc hΦ hD (hβA ▸ hβ.isTimeOperator hs hcl) m,
    eventually_transportSign_of_faster h h' hc hΦ hD hβ hs hcl hβA hgap hQ₀] with δ h2 h3 hδ 𝓛 γ σ
      hσ x y z hx hy hz b c f sb sc sf p hb hc' hf hbQ hcQ hfQ hcm hcn h0
  have hΦ₁ := hΦ.faster hδ.le
  have h4 := hσ.eventually_transportSign_iff_of_hasSign (τ := τ) (h2 hδ) rfl
    (hΦ₁.arePaths (fun c v w hvw => hτ c ⟨v, fasterPart_le v.2⟩ ⟨w, fasterPart_le w.2⟩ hvw) m)
    (areLocalForms_fasterPaths hQ₀ δ) hQτ (fun u hu => hsep u (fasterPart_le hu))
    (hΦ₁.tendsto_exp_mul hδ m) (hx.trans (sub_smul_id_eq_weightedTerms ..))
    (hy.trans (sub_smul_id_eq_weightedTerms ..)) (hz.trans (sub_smul_id_eq_weightedTerms ..)) hb hc'
    hbQ hcQ hcm hcn
  filter_upwards [(tendsto_id.atTop_div_const two_pos).eventually h4] with T hT
  have e : 2 * (id T / 2) = T := mul_div_cancel₀ T two_ne_zero
  rw [e] at hT
  refine h3 (p := fun r => p + r * (T - p)) (q := fun _ => 0) (by fun_prop) continuous_const
    ((hT (by fun_prop) continuous_const (by ring) rfl hfQ (by rw [zero_mul, add_zero]; exact hf)
      _).2 rfl) h0

/-- **Transport** along equations whose terms depend on two times gives the product of the signs of
the four borders. -/
theorem eventually_transportSign :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type*}
      {γ : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
      {σ : 𝓛 → 𝓛 → BorderFunction F.cylinder.jets (Lp V 2 T.cylinder.volume)},
      AreLineSigns (Ψ := T.earlyEnd) (F := F) (cylinderSymbol β) (.id ℝ V) (.id ℝ V)
        F.isIdentification_translate γ σ →
      ∀ {x x' y y' : 𝓛}, γ x = B (⊤, ⊥) - δ • .id ℝ _ → γ x' = B (⊥, ⊥) - δ • .id ℝ _ →
      γ y = B (⊤, ⊤) - δ • .id ℝ _ → γ y' = B (⊥, ⊤) - δ • .id ℝ _ →
      ∀ {b c f g : Border X X} {sb sc sf sg : ℤ},
        (IsSlowSpace.fasterSpaces hΦ hδ).HasSign (slidingOperator β B δ ⊤ 0) (σ y x) b sb →
        (IsSlowSpace.fasterSpaces hΦ hδ).HasSign (slidingOperator β B δ ⊥ 0) (σ y' x') c sc →
        (IsSlowSpace.fasterSpaces hΦ hδ).HasSign (slidingOperator β B δ 0 ⊥) (σ x x') f sf →
        (IsSlowSpace.fasterSpaces hΦ hδ).HasSign (slidingOperator β B δ 0 ⊤) (σ y y') g sg →
        (∀ k, (fun u => b.Q u k) ∈ Q₀) → (∀ k, (fun u => c.Q u k) ∈ Q₀) →
        (∀ k, (fun u => f.Q u k) ∈ Q₀) → (∀ k, (fun u => g.Q u k) ∈ Q₀) → Even c.m → Even c.n →
        ∀ᶠ r : ℝ in atTop, TransportSign
          (fun x => D ((2 * r * (1 - x) : ℝ) : EReal) ((2 * r * x : ℝ) : EReal)) U U Q₀
          ((b.transport (τ 0) (τ (-0))).append (f.transport (τ (-(2 * r))) (τ (2 * r))))
          ((c.transport (τ (-(2 * r))) (τ (2 * r))).append (g.transport (τ 0) (τ (-0))))
          ((-1) ^ (b.m * (f.m + f.n)) * (sb * sf * (sc * sg))) := by
  filter_upwards [eventually_isSwitched h h' hc hΦ hD (hβA ▸ hβ.isTimeOperator hs hcl) m,
    eventually_transportSign_of_faster h h' hc hΦ hD hβ hs hcl hβA hgap hQ₀] with δ h2 h3 hδ 𝓛 γ σ
      hσ x x' y y' hx hx' hy hy' b c f g sb sc sf sg hb hc' hf hg hbQ hcQ hfQ hgQ hcm hcn
  have hΦ₁ := hΦ.faster hδ.le
  obtain ⟨h4, h5⟩ := hσ.eventually_transportSign_iff (τ := τ) (h2 hδ) rfl
    (hΦ₁.arePaths (fun c v w hvw => hτ c ⟨v, fasterPart_le v.2⟩ ⟨w, fasterPart_le w.2⟩ hvw) m)
    (areLocalForms_fasterPaths hQ₀ δ) hQτ (fun u hu => hsep u (fasterPart_le hu))
    (hΦ₁.tendsto_exp_mul hδ m) (hx.trans (sub_smul_id_eq_weightedTerms ..))
    (hx'.trans (sub_smul_id_eq_weightedTerms ..)) (hy.trans (sub_smul_id_eq_weightedTerms ..))
    (hy'.trans (sub_smul_id_eq_weightedTerms ..)) hb hc' hf hg hbQ hcQ hfQ hgQ
  rw [pow_add, pow_add, (hcm.mul_right _).neg_one_pow, ((hcm.add hcn).mul_right _).neg_one_pow,
    mul_one, mul_one] at h5
  filter_upwards [h5] with r hr
  exact h3 (p := fun x => 2 * r * (1 - x)) (q := fun x => 2 * r * x) (by fun_prop) (by fun_prop)
    ((hr _).2 rfl) (mul_ne_zero (by simp) h4)

end Transport

end IsSlidingTerm

end FurtherProofs.Orbifold
