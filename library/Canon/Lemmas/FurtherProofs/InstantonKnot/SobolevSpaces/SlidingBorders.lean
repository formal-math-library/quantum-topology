/-
Transport of borders along equations on slow paths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexSpaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowTransport
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.MovedBorders

/-!
# Transport of borders after an exponential weight

The terms `B (t + p, t + q)` of an equation over the cylinder depend on two times.  After an
exponential weight the equation is Fredholm and its borders have signs.  Transport from late first
times to late second times gives the product of the signs of four borders.  So it depends on the
orientations of the equations at the two ends alone, and not on their framings.

## Main results

* `FurtherProofs.InstantonKnot.AreLineSigns.eventually_transportSign_of_hasSign`: the product of
  the signs, which may be signs on other spaces.
* `FurtherProofs.InstantonKnot.IsSlidingTerm.eventually_exists_areLineSigns`: coherent signs
  exist.
* `FurtherProofs.InstantonKnot.IsSlidingTerm.eventually_transportSign_mul`: two transports.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory Module UniformSpace
open FloerAnalysis.Orientation (Realisation)
open SingularInstanton (Border TransportSign relSign)
open SpectralFlow (SolvableOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N]

/-- The slices of the cylinder carry the Borel sets. -/
private local instance : MeasurableSpace N := borel N

/-- The slices of the cylinder carry the Borel sets. -/
private local instance : BorelSpace N := ⟨rfl⟩

variable {n : ℕ} {S : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle S V} {α : Fin n → V →L[ℝ] V}
  {B : C(EReal × EReal, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))} {δ : ℝ}
  {r s : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}

variable (B δ) in
/-- The terms after the weight. -/
theorem sub_smul_id_eq_weightedTerms (z : EReal × EReal) :
    (B z - δ • .id ℝ _ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) =
      weightedTerms (Ψ := S.earlyEnd) (F := F) (.refl ℝ (SmoothSection F)) B δ z :=
  congrArg (· - _) (termCongr_refl (B z)).symm

/-- The equation where the first time is late. -/
theorem slidingOperator_top_zero_mem (hr : r = B (⊤, ⊤) - δ • .id ℝ _)
    (hs : s = B (⊤, ⊥) - δ • .id ℝ _) : slidingOperator α B δ ⊤ 0 ∈
      F.lineOperators (Ψ := S.earlyEnd) F.cylinder (cylinderSymbol α) (.id ℝ V) (.id ℝ V) r s := by
  rw [hr, hs, sub_smul_id_eq_weightedTerms, sub_smul_id_eq_weightedTerms]
  exact diagonalOperator_top_mem rfl

/-- The equation where the second time is early. -/
theorem slidingOperator_zero_bot_mem (hr : r = B (⊤, ⊥) - δ • .id ℝ _)
    (hs : s = B (⊥, ⊥) - δ • .id ℝ _) : slidingOperator α B δ 0 ⊥ ∈
      F.lineOperators (Ψ := S.earlyEnd) F.cylinder (cylinderSymbol α) (.id ℝ V) (.id ℝ V) r s := by
  rw [hr, hs, sub_smul_id_eq_weightedTerms, sub_smul_id_eq_weightedTerms]
  exact diagonalOperator_bot_mem rfl

/-- The equation where the second time is late. -/
theorem slidingOperator_zero_top_mem (hr : r = B (⊤, ⊤) - δ • .id ℝ _)
    (hs : s = B (⊥, ⊤) - δ • .id ℝ _) : slidingOperator α B δ 0 ⊤ ∈
      F.lineOperators (Ψ := S.earlyEnd) F.cylinder (cylinderSymbol α) (.id ℝ V) (.id ℝ V) r s :=
  slidingOperator_top_zero_mem (B := B.comp .prodSwap) hr hs

/-- The equation where the first time is early. -/
theorem slidingOperator_bot_zero_mem (hr : r = B (⊥, ⊤) - δ • .id ℝ _)
    (hs : s = B (⊥, ⊥) - δ • .id ℝ _) : slidingOperator α B δ ⊥ 0 ∈
      F.lineOperators (Ψ := S.earlyEnd) F.cylinder (cylinderSymbol α) (.id ℝ V) (.id ℝ V) r s :=
  slidingOperator_zero_bot_mem (B := B.comp .prodSwap) hr hs

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
  {R : Realisation U0 T0 Q0 F.cylinder.jets (Lp V 2 S.cylinder.volume)} {τ : ℝ → T → T}
  {τ' : ℝ → U → U} {𝓛 : Type*}
  {β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {σ : 𝓛 → 𝓛 → BorderFunction F.cylinder.jets (Lp V 2 S.cylinder.volume)}

/-- **Transport of borders which are moved along a cylinder**, after an exponential weight. -/
theorem AreLineSigns.eventually_transportSign_slidingOperator
    (hσ : AreLineSigns (Ψ := S.earlyEnd) (F := F) (cylinderSymbol α) (.id ℝ V) (.id ℝ V)
      F.isIdentification_translate β σ) (hR : Function.Surjective R.emb)
    {D : EReal → EReal → U → T} (hD : ∀ p q : ℝ, R.Realises (D p q) (slidingOperator α B δ p q))
    {x x' y y' : 𝓛} (hx : β x = B (⊤, ⊥) - δ • .id ℝ _) (hx' : β x' = B (⊥, ⊥) - δ • .id ℝ _)
    (hy : β y = B (⊤, ⊤) - δ • .id ℝ _) (hy' : β y' = B (⊥, ⊤) - δ • .id ℝ _)
    {b c f g : Border U T} {sb sc sf sg : ℤ}
    (hb : R.HasSign (slidingOperator α B δ ⊤ 0) (σ y x) b sb)
    (hc : R.HasSign (slidingOperator α B δ ⊥ 0) (σ y' x') c sc)
    (hf : R.HasSign (slidingOperator α B δ 0 ⊥) (σ x x') f sf)
    (hg : R.HasSign (slidingOperator α B δ 0 ⊤) (σ y y') g sg)
    (hb' : IsMovable (Ψ := S.earlyEnd) (F := F) R τ τ' b)
    (hc' : IsMovable (Ψ := S.earlyEnd) (F := F) R τ τ' c)
    (hf' : IsMovable (Ψ := S.earlyEnd) (F := F) R τ τ' f)
    (hg' : IsMovable (Ψ := S.earlyEnd) (F := F) R τ τ' g) (hm : Even c.m) (hn : Even c.n) :
    ∀ᶠ r : ℝ in atTop, ∀ s, TransportSign
      (fun x => D ((2 * r * (1 - x) : ℝ) : EReal) ((2 * r * x : ℝ) : EReal)) U0 T0 Q0
      ((b.transport (τ 0) (τ' 0)).append (f.transport (τ (-(2 * r))) (τ' (2 * r))))
      ((c.transport (τ (-(2 * r))) (τ' (2 * r))).append (g.transport (τ 0) (τ' 0))) s ↔
        s = (-1) ^ (b.m * (f.m + f.n)) * (sb * sf * (sc * sg)) :=
  hσ.eventually_transportSign rfl hR hD (hx.trans (sub_smul_id_eq_weightedTerms ..))
    (hx'.trans (sub_smul_id_eq_weightedTerms ..)) (hy.trans (sub_smul_id_eq_weightedTerms ..))
    (hy'.trans (sub_smul_id_eq_weightedTerms ..)) hb hc hf hg hb' hc' hf' hg' hm hn

/-- **Transport of borders on other spaces.**  The borders `b` in `𝓑` have the same signs as the
borders `κ b`, which are moved along the cylinder. -/
theorem AreLineSigns.eventually_transportSign_of_hasSign {X : Type*} [AddCommGroup X] [Module ℝ X]
    {X0 : Submodule ℝ X} {W : WeakSpaces X0 F.cylinder.jets (Lp V 2 S.cylinder.volume)}
    {𝓑 : Set (Border X X)} {κ : Border X X → Border U T}
    (hσ : AreLineSigns (Ψ := S.earlyEnd) (F := F) (cylinderSymbol α) (.id ℝ V) (.id ℝ V)
      F.isIdentification_translate β σ) (hR : Function.Surjective R.emb)
    {D : EReal → EReal → U → T} (hD : ∀ p q : ℝ, R.Realises (D p q) (slidingOperator α B δ p q))
    (hκ : ∀ b ∈ 𝓑, IsMovable (Ψ := S.earlyEnd) (F := F) R τ τ' (κ b))
    (hW : ∀ b ∈ 𝓑, ∀ p q x y, slidingOperator α B δ p q ∈ F.lineOperators (Ψ := S.earlyEnd)
      F.cylinder (cylinderSymbol α) (.id ℝ V) (.id ℝ V) (β x) (β y) → ∀ s,
        W.HasSign (slidingOperator α B δ p q) (σ x y) b s →
          R.HasSign (slidingOperator α B δ p q) (σ x y) (κ b) s) {x x' y y' : 𝓛}
    (hx : β x = B (⊤, ⊥) - δ • .id ℝ _) (hx' : β x' = B (⊥, ⊥) - δ • .id ℝ _)
    (hy : β y = B (⊤, ⊤) - δ • .id ℝ _) (hy' : β y' = B (⊥, ⊤) - δ • .id ℝ _) {b c f g : Border X X}
    {sb sc sf sg : ℤ} (hb : W.HasSign (slidingOperator α B δ ⊤ 0) (σ y x) b sb)
    (hc : W.HasSign (slidingOperator α B δ ⊥ 0) (σ y' x') c sc)
    (hf : W.HasSign (slidingOperator α B δ 0 ⊥) (σ x x') f sf)
    (hg : W.HasSign (slidingOperator α B δ 0 ⊤) (σ y y') g sg) (hb' : b ∈ 𝓑) (hc' : c ∈ 𝓑)
    (hf' : f ∈ 𝓑) (hg' : g ∈ 𝓑) (hm : Even (κ c).m) (hn : Even (κ c).n) :
    ∀ᶠ r : ℝ in atTop, ∀ s, TransportSign
      (fun x => D ((2 * r * (1 - x) : ℝ) : EReal) ((2 * r * x : ℝ) : EReal)) U0 T0 Q0
      (((κ b).transport (τ 0) (τ' 0)).append ((κ f).transport (τ (-(2 * r))) (τ' (2 * r))))
      (((κ c).transport (τ (-(2 * r))) (τ' (2 * r))).append ((κ g).transport (τ 0) (τ' 0))) s ↔
        s = (-1) ^ ((κ b).m * ((κ f).m + (κ f).n)) * (sb * sf * (sc * sg)) :=
  hσ.eventually_transportSign_slidingOperator hR hD hx hx' hy hy'
    (hW b hb' _ _ _ _ (slidingOperator_top_zero_mem hy hx) _ hb)
    (hW c hc' _ _ _ _ (slidingOperator_bot_zero_mem hy' hx') _ hc)
    (hW f hf' _ _ _ _ (slidingOperator_zero_bot_mem hx hx') _ hf)
    (hW g hg' _ _ _ _ (slidingOperator_zero_top_mem hy hy') _ hg) (hκ b hb') (hκ c hc') (hκ f hf')
    (hκ g hg') hm hn

/-- **Two transports** differ by the relative signs of their four framings. -/
theorem AreLineSigns.eventually_transportSign_mul
    (hσ : AreLineSigns (Ψ := S.earlyEnd) (F := F) (cylinderSymbol α) (.id ℝ V) (.id ℝ V)
      F.isIdentification_translate β σ) (hR : Function.Surjective R.emb)
    {D : EReal → EReal → U → T} (hL : ∀ p q, (slidingOperator α B δ p q).IsFredholm)
    (hD : ∀ p q, R.Realises (D p q) (slidingOperator α B δ p q)) {x x' y y' : 𝓛}
    (hx : β x = B (⊤, ⊥) - δ • .id ℝ _) (hx' : β x' = B (⊥, ⊥) - δ • .id ℝ _)
    (hy : β y = B (⊤, ⊤) - δ • .id ℝ _) (hy' : β y' = B (⊥, ⊤) - δ • .id ℝ _)
    {b b' c c' f f' g g' : Border U T} (hb : b.IsFraming (D ⊤ 0) U0 T0 Q0)
    (hb' : b'.IsFraming (D ⊤ 0) U0 T0 Q0) (hc : c.IsFraming (D ⊥ 0) U0 T0 Q0)
    (hc' : c'.IsFraming (D ⊥ 0) U0 T0 Q0) (hf : f.IsFraming (D 0 ⊥) U0 T0 Q0)
    (hf' : f'.IsFraming (D 0 ⊥) U0 T0 Q0) (hg : g.IsFraming (D 0 ⊤) U0 T0 Q0)
    (hg' : g'.IsFraming (D 0 ⊤) U0 T0 Q0)
    (hM : ∀ h ∈ ({b, b', c, c', f, f', g, g'} : Set (Border U T)),
      IsMovable (Ψ := S.earlyEnd) (F := F) R τ τ' h) (hbm : Even b.m) (hbm' : Even b'.m)
    (hm : Even c.m) (hn : Even c.n) (hm' : Even c'.m) (hn' : Even c'.n) :
    ∀ᶠ r : ℝ in atTop, ∀ s s', TransportSign
      (fun x => D ((2 * r * (1 - x) : ℝ) : EReal) ((2 * r * x : ℝ) : EReal)) U0 T0 Q0
      ((b.transport (τ 0) (τ' 0)).append (f.transport (τ (-(2 * r))) (τ' (2 * r))))
      ((c.transport (τ (-(2 * r))) (τ' (2 * r))).append (g.transport (τ 0) (τ' 0))) s →
      TransportSign
        (fun x => D ((2 * r * (1 - x) : ℝ) : EReal) ((2 * r * x : ℝ) : EReal)) U0 T0 Q0
      ((b'.transport (τ 0) (τ' 0)).append (f'.transport (τ (-(2 * r))) (τ' (2 * r))))
      ((c'.transport (τ (-(2 * r))) (τ' (2 * r))).append (g'.transport (τ 0) (τ' 0))) s' →
      s * s' = relSign (D ⊤ 0) U0 T0 Q0 b b' * relSign (D 0 ⊥) U0 T0 Q0 f f' *
        (relSign (D ⊥ 0) U0 T0 Q0 c c' * relSign (D 0 ⊤) U0 T0 Q0 g g') := by
  have hS {p q : EReal} {h : Border U T} (hh : h.IsFraming (D p q) U0 T0 Q0) (σ) :
      ∃ s, R.HasSign (slidingOperator α B δ p q) σ h s := by
    obtain ⟨S, hS⟩ := Realisation.exists_isExtension hh.1 hh.2.1 (slidingOperator α B δ p q)
    exact ⟨_, S, hS, hS.isInvertible (hD p q) (hL p q) hh, rfl⟩
  obtain ⟨sb, b₁⟩ := hS hb (σ y x)
  obtain ⟨sb', b₂⟩ := hS hb' (σ y x)
  obtain ⟨sc, c₁⟩ := hS hc (σ y' x')
  obtain ⟨sc', c₂⟩ := hS hc' (σ y' x')
  obtain ⟨sf, f₁⟩ := hS hf (σ x x')
  obtain ⟨sf', f₂⟩ := hS hf' (σ x x')
  obtain ⟨sg, g₁⟩ := hS hg (σ y y')
  obtain ⟨sg', g₂⟩ := hS hg' (σ y y')
  filter_upwards [hσ.eventually_transportSign_slidingOperator hR (fun p q => hD p q) hx hx' hy hy'
      b₁ c₁ f₁ g₁ (hM b (by simp)) (hM c (by simp)) (hM f (by simp)) (hM g (by simp)) hm hn,
    hσ.eventually_transportSign_slidingOperator hR (fun p q => hD p q) hx hx' hy hy' b₂ c₂ f₂ g₂
      (hM b' (by simp)) (hM c' (by simp)) (hM f' (by simp)) (hM g' (by simp)) hm' hn']
    with r h₁ h₂ s s' hs hs'
  rw [(h₁ s).1 hs, (h₂ s').1 hs', (hbm.mul_right _).neg_one_pow, (hbm'.mul_right _).neg_one_pow,
    b₁.relSign_eq b₂ (hD _ _) (hσ.orients y x) (slidingOperator_top_zero_mem hy hx) hb.2.1 hb'.2.1,
    f₁.relSign_eq f₂ (hD _ _) (hσ.orients x x') (slidingOperator_zero_bot_mem hx hx') hf.2.1
      hf'.2.1, c₁.relSign_eq c₂ (hD _ _) (hσ.orients y' x') (slidingOperator_bot_zero_mem hy' hx')
      hc.2.1 hc'.2.1, g₁.relSign_eq g₂ (hD _ _) (hσ.orients y y')
      (slidingOperator_zero_top_mem hy hy') hg.2.1 hg'.2.1]
  ring

variable [Nonempty N] {A : End ℝ (SmoothSection F)} {hA : SolvableOperator A}
  {k k' : EReal → EReal → End ℝ (SmoothSection F)}

/-- **Coherent signs exist** after each small exponential weight. -/
theorem IsSlidingTerm.eventually_exists_areLineSigns (h : IsSlidingTerm hA k B)
    (h' : ∀ p q (v : SmoothSection F), ContinuousLinearMap.adjoint (B (p, q)) v = k' p q v)
    (hα : IsParallelSymbol F F α) (hs : ∀ i p q, ⟪α i p, q⟫ = -⟪p, α i q⟫)
    (hcl : ∀ i j p, α i (α j p) + α j (α i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (hαA : -hα.operator = A) {𝓛 : Type*} [Finite 𝓛] (z : 𝓛 → EReal × EReal) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ σ, AreLineSigns (Ψ := S.earlyEnd) (F := F) (cylinderSymbol α) (.id ℝ V)
      (.id ℝ V) F.isIdentification_translate (fun s => (B (z s) - δ • .id ℝ _ :
        Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))) σ := by
  have h0 (z : EReal × EReal) (v : SmoothSection F) : B z v = (k z.1 z.2 v : SmoothSection F) := by
    simpa [diagonal_apply] using (h.isOrderZero z.1 z.2).apply_coe 0 v
  choose η hη h1 using fun z : EReal × EReal =>
    exists_isHyperbolic_sub_smul hA.toRegularOperator.neg (h0 z) (h' z.1 z.2)
  filter_upwards [eventually_all.2 fun s => Ioc_mem_nhdsGT (hη (z s))] with δ hδ
  refine exists_areLineSigns (Ψ := S.earlyEnd) (F := F) fun s => ?_
  obtain ⟨c, hc, h2⟩ := h1 (z s) δ (hδ s).1 (hδ s).2
  rw [← hαA, neg_neg] at h2
  exact hα.isInvertible_evolution hs hcl hc h2

/-- **Two transports** differ by the relative signs of their four framings, after each small
exponential weight. -/
theorem IsSlidingTerm.eventually_transportSign_mul (h : IsSlidingTerm hA k B)
    (h' : ∀ p q (v : SmoothSection F), ContinuousLinearMap.adjoint (B (p, q)) v = k' p q v)
    (hα : IsParallelSymbol F F α) (hs : ∀ i p q, ⟪α i p, q⟫ = -⟪p, α i q⟫)
    (hcl : ∀ i j p, α i (α j p) + α j (α i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (hαA : -hα.operator = A) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ {U0 : Submodule ℝ U} {T0 : Submodule ℝ T}
      {Q0 : Set (U → ℝ)} {R : Realisation U0 T0 Q0 F.cylinder.jets (Lp V 2 S.cylinder.volume)},
      Function.Surjective R.emb → ∀ {D : EReal → EReal → U → T},
      (∀ p q, (slidingOperator α B δ p q).IsFredholm ∧
        R.Realises (D p q) (slidingOperator α B δ p q)) →
      ∀ {b b' c c' f f' g g' : Border U T}, b.IsFraming (D ⊤ 0) U0 T0 Q0 →
      b'.IsFraming (D ⊤ 0) U0 T0 Q0 → c.IsFraming (D ⊥ 0) U0 T0 Q0 →
      c'.IsFraming (D ⊥ 0) U0 T0 Q0 → f.IsFraming (D 0 ⊥) U0 T0 Q0 →
      f'.IsFraming (D 0 ⊥) U0 T0 Q0 → g.IsFraming (D 0 ⊤) U0 T0 Q0 →
      g'.IsFraming (D 0 ⊤) U0 T0 Q0 → (∀ h ∈ ({b, b', c, c', f, f', g, g'} : Set (Border U T)),
        IsMovable (Ψ := S.earlyEnd) (F := F) R τ τ' h) → Even b.m → Even b'.m → Even c.m →
      Even c.n → Even c'.m → Even c'.n → ∀ᶠ r : ℝ in atTop, ∀ s s', TransportSign
        (fun x => D ((2 * r * (1 - x) : ℝ) : EReal) ((2 * r * x : ℝ) : EReal)) U0 T0 Q0
        ((b.transport (τ 0) (τ' 0)).append (f.transport (τ (-(2 * r))) (τ' (2 * r))))
        ((c.transport (τ (-(2 * r))) (τ' (2 * r))).append (g.transport (τ 0) (τ' 0))) s →
        TransportSign
        (fun x => D ((2 * r * (1 - x) : ℝ) : EReal) ((2 * r * x : ℝ) : EReal)) U0 T0 Q0
        ((b'.transport (τ 0) (τ' 0)).append (f'.transport (τ (-(2 * r))) (τ' (2 * r))))
        ((c'.transport (τ (-(2 * r))) (τ' (2 * r))).append (g'.transport (τ 0) (τ' 0))) s' →
        s * s' = relSign (D ⊤ 0) U0 T0 Q0 b b' * relSign (D 0 ⊥) U0 T0 Q0 f f' *
          (relSign (D ⊥ 0) U0 T0 Q0 c c' * relSign (D 0 ⊤) U0 T0 Q0 g g') := by
  filter_upwards [h.eventually_exists_areLineSigns h' hα hs hcl hαA
    ![(⊤, ⊥), (⊥, ⊥), (⊤, ⊤), (⊥, ⊤)]] with δ ⟨σ, hσ⟩ U0 T0 Q0 R hR D hD b b' c c' f f' g g' hb hb'
      hc hc' hf hf' hg hg' hM
  exact hσ.eventually_transportSign_mul hR (fun p q => (hD p q).1) (fun p q => (hD p q).2)
    (x := 0) (x' := 1) (y := 2) (y' := 3) rfl rfl rfl rfl hb hb' hc hc' hf hf' hg hg' hM

end FurtherProofs.InstantonKnot
