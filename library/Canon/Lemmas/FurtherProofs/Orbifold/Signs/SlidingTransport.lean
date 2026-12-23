/-
Transport on slow paths over an orbifold for equations whose limits may have a kernel.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ShiftedBorders
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowTransport

/-!
# Transport on faster and on slow paths

The terms of an equation on slow paths over a closed orbifold depend on two times.  If the limit at
late times has a kernel, then no exponential weight makes all slow paths square integrable and the
operator Fredholm.  But each slow path decays faster than some small exponential.  So transport on
the paths that decay faster than one small exponential gives the sign of transport on all slow
paths.

## Main definition

* `FurtherProofs.Orbifold.SlidesWithSign`: the sign of transport along operators whose terms
  change places.

## Main results

* `FurtherProofs.Orbifold.IsSlidingTerm.eventually_transportSign_of_fasterPart`: transport on
  faster paths has the sign of transport on all slow paths.
* `FurtherProofs.Orbifold.IsSlidingTerm.eventually_slidesWithSign_iff`: that sign is the product
  of the signs of four borders over the cylinder.
-/

open Filter Manifold MeasureTheory Module Set Topology UniformSpace
open FarTopology.InstantonClosed (IsContinuousFraming)
open SingularInstanton (Border TransportSign mem_Icc_of_subdivision relSign)
open SpectralFlow (SolvableOperator)
open FurtherProofs.InstantonKnot
  (AreLocalForms BorderFunction HasSmoothCore IsPathOperator IsSlidingTerm IsSlowSpace IsTimeShift
  WeakSpaces continuous_diagonal cylinderSymbol eventually_forall_le fasterPart fasterPart_le
  fasterPart_mono fasterPaths hasRates_mul orderSize relSign_eq_of_le)
open scoped BoundedContinuousFunction ContDiff Manifold RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

/-- **Transport on a smaller space** gives the same sign on a larger one, if each section of the
larger space lies in a space between them on which framings of the smaller one have continuous
solutions. -/
private theorem transportSign_of_between {X : Type*} [AddCommGroup X] [Module ℝ X]
    {U U₁ : Submodule ℝ X} {Q₀ : Set (X → ℝ)} {D : ℝ → X → X} {f g : Border X X} {s : ℤ}
    (hU : U₁ ≤ U) (hD : ∀ t ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U => D t u)
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ {b : Border X X},
      b.IsFraming (D t) U₁ U₁ Q₀ → b.IsFraming (D t) U U Q₀)
    (h2 : ∀ w ∈ U, ∃ U₂ : Submodule ℝ X, w ∈ U₂ ∧ U₂ ≤ U ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ {b : Border X X}, b.IsFraming (D t) U₁ U₁ Q₀ →
        ∃ J ∈ 𝓝[Icc 0 1] t, IsContinuousFraming D U₂ U₂ Q₀ J b)
    (hf : f.IsFraming (D 0) U₁ U₁ Q₀) (hg : g.IsFraming (D 1) U₁ U₁ Q₀)
    (hs : TransportSign D U₁ U₁ Q₀ f g s) : TransportSign D U U Q₀ f g s := by
  obtain ⟨-, N, r, c, h₀, h₁, hm, hc, -, hs⟩ := hs
  have hr := mem_Icc_of_subdivision h₀ h₁ hm
  have hi (i : Fin (N + 1)) : Icc (r i.castSucc) (r i.succ) ⊆ Icc 0 1 :=
    Icc_subset_Icc (hr i.castSucc).1 (hr i.succ).2
  refine ⟨fun t ht => ⟨⟨U, rfl, hD t ht⟩, U, rfl⟩, N, r, c, h₀, h₁, hm,
    fun i t ht => h1 t (hi i ht) (hc i t ht), fun i w hw y => ?_, ?_⟩
  · obtain ⟨U₂, hw₂, hU₂, h3⟩ := h2 w hw
    have h4 {t : ℝ} (ht : t ∈ Icc (r i.castSucc) (r i.succ)) :
        ∃ J ∈ 𝓝[Icc (r i.castSucc) (r i.succ)] t, IsContinuousFraming D U₂ U₂ Q₀ J (c i) := by
      obtain ⟨J, hJ, h5⟩ := h3 t (hi i ht) (hc i t ht)
      exact ⟨J, nhdsWithin_mono t (hi i) hJ, h5⟩
    have h5 {t : ℝ} (ht : t ∈ Icc (r i.castSucc) (r i.succ)) :
        Border.solve (D t) U (c i).ψ (c i).Q (c i).M (w, y) =
          Border.solve (D t) U₂ (c i).ψ (c i).Q (c i).M (w, y) := by
      obtain ⟨J, hJ, h6⟩ := h4 ht
      have h7 := (h6.1 t (mem_of_mem_nhdsWithin ht hJ)).2.2.2.2 w hw₂ y
      obtain ⟨x, hx, -⟩ := id h7
      rw [Border.solve_eq h7 hx, Border.solve_eq ((h1 t (hi i ht) (hc i t ht)).2.2.2.2 w hw y)
        ⟨hU₂ hx.1, hx.2⟩]
    refine ⟨fun t ht => ?_, fun q hq t ht => ?_⟩ <;> obtain ⟨J, hJ, h6⟩ := h4 ht
    · exact (((h6.2 w hw₂ y).1 t (mem_of_mem_nhdsWithin ht hJ)).mono_of_mem_nhdsWithin hJ).congr
        (fun t ht => congrArg Prod.snd (h5 ht)) (congrArg Prod.snd (h5 ht))
    · exact (((h6.2 w hw₂ y).2 q hq t (mem_of_mem_nhdsWithin ht hJ)).mono_of_mem_nhdsWithin
        hJ).congr (fun t ht => congrArg (fun x => q x.1) (h5 ht)) (congrArg (fun x => q x.1) (h5 ht))
  · have key {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {b b' : Border X X} (hb : b.IsFraming (D t) U₁ U₁ Q₀)
        (hb' : b'.IsFraming (D t) U₁ U₁ Q₀) :
        relSign (D t) U U Q₀ b b' = relSign (D t) U₁ U₁ Q₀ b b' :=
      (relSign_eq_of_le hU (h1 t ht hb) (h1 t ht hb') hb hb').symm
    have hleft (i : Fin (N + 1)) : r i.castSucc ∈ Icc (r i.castSucc) (r i.succ) :=
      left_mem_Icc.2 (hm.monotone i.castSucc_lt_succ.le)
    have hright (i : Fin (N + 1)) : r i.succ ∈ Icc (r i.castSucc) (r i.succ) :=
      right_mem_Icc.2 (hm.monotone i.castSucc_lt_succ.le)
    rw [key ⟨le_rfl, zero_le_one⟩ hf (hc 0 0 (h₀ ▸ hleft 0)),
      key ⟨zero_le_one, le_rfl⟩ (hc (.last N) 1 (h₁ ▸ hright (.last N))) hg,
      Finset.prod_congr rfl fun i _ => key (hr _) (hc i.castSucc _ (i.succ_castSucc ▸ hright _))
        (hc i.succ _ (hleft _)), hs]

/-- Transport along the operators `O T` compares the framings of four operators.  At its beginning
`b` is placed late and `f` early, at its end `c` is placed early and `g` late, by the translations
`τ`.  For all large times `T` the sign is `s`. -/
def SlidesWithSign {X : Type*} [AddCommGroup X] [Module ℝ X] (O : ℝ → ℝ → X → X) (τ : ℝ → X → X)
    (U : Set X) (Q₀ : Set (X → ℝ)) (b f c g : Border X X) (s : ℤ) : Prop :=
  ∃ T₀ : ℝ, ∀ T ≥ T₀, TransportSign (O T) U U Q₀
    ((b.transport (τ T) (τ (-T))).append (f.transport (τ (-T)) (τ T)))
    ((c.transport (τ (-T)) (τ T)).append (g.transport (τ T) (τ (-T)))) s

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]

/-- The slices of the cylinder carry the Borel sets. -/
local instance fasterSliceMeasurable : MeasurableSpace N := borel N

/-- The slices of the cylinder carry the Borel sets. -/
local instance fasterSliceBorel : BorelSpace N := ⟨rfl⟩

variable {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V}
  {A : End ℝ (SmoothSection F)} {hA : SolvableOperator A}
  {k k' : EReal → EReal → End ℝ (SmoothSection F)}
  {B : C(EReal × EReal, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))}
  {X : Type*} [AddCommGroup X] [Module ℝ X] {U : Submodule ℝ X}
  {Φ : U →ₗ[ℝ] ℝ → SmoothSection F} {D : EReal → EReal → X → X}

/-- The operators over the cylinder have the limits of their terms after the weight. -/
theorem slidingOperator_mem {δ : ℝ} {p q p₀ q₀ p₁ q₁ : EReal}
    {x y : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hx : x = B (p₀, q₀) - δ • .id ℝ _) (hy : y = B (p₁, q₁) - δ • .id ℝ _)
    (hp₀ : Tendsto (fun t : ℝ => (t : EReal) + p) atTop (𝓝 p₀))
    (hq₀ : Tendsto (fun t : ℝ => (t : EReal) + q) atTop (𝓝 q₀))
    (hp₁ : Tendsto (fun t : ℝ => (t : EReal) + p) atBot (𝓝 p₁))
    (hq₁ : Tendsto (fun t : ℝ => (t : EReal) + q) atBot (𝓝 q₁)) :
    slidingOperator β B δ p q ∈ F.lineOperators (Ψ := T.earlyEnd) F.cylinder (cylinderSymbol β)
      (.id ℝ V) (.id ℝ V) x y := by
  rw [hx, hy, sub_smul_id_eq_weightedTerms, sub_smul_id_eq_weightedTerms]
  exact diagonalOperator_mem rfl hp₀ hq₀ hp₁ hq₁

namespace IsSlidingTerm

variable (h : IsSlidingTerm hA k B)
  (h' : ∀ p q (v : SmoothSection F), ContinuousLinearMap.adjoint (B (p, q)) v = k' p q v)
  (hc : HasSmoothCore hA) (hΦ : IsSlowSpace hA Φ 0)
  (hD : ∀ p q, IsPathOperator A (fun t => k (t + p) (t + q)) Φ (D p q))
  (hβ : IsParallelSymbol F F β) (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
  (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
  (hβA : -hβ.operator = A) {m : ℕ} {Q₀ : Set (X → ℝ)} (hQ₀ : AreLocalForms Φ (orderSize hA m) Q₀)

omit [T2Space N] in
include hQ₀ in
/-- Local forms on the slow paths are local forms on the faster ones. -/
private theorem areLocalForms_fasterPaths (δ : ℝ) :
    AreLocalForms (fasterPaths hA Φ δ) (orderSize hA m) Q₀ := fun l hl =>
  let ⟨h, t, C, hC⟩ := hQ₀ l hl
  ⟨(h.mk' _ ∘ₗ Submodule.inclusion fasterPart_le).isLinear, t, C,
    fun u => hC ⟨u, fasterPart_le u.2⟩⟩

include h h' hc hΦ hD hs hcl hβA hQ₀

/-- **Equations with moving times** are a continuous family after each small exponential weight. -/
private theorem eventually_realisesFamily : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {p q : ℝ → ℝ},
    Continuous p → Continuous q → (IsSlowSpace.fasterSpaces hΦ hδ).RealisesFamily Q₀ (Icc 0 1)
      (fun x => D (p x) (q x)) fun x => slidingOperator β B δ (p x) (q x) := by
  filter_upwards [eventually_isSwitched h h' hc hΦ hD (hβA ▸ hβ.isTimeOperator hs hcl) m,
    eventually_isFredholm h h' hc hΦ hD hβ hs hcl hβA] with δ h1 h2 hδ p q hp hq
  have hΦ₁ := hΦ.faster hδ.le
  refine (IsSlowSpace.isSquareSpace hΦ₁ hδ (hasRates_mul δ)).realisesFamily _
    (ν := orderSize hA m) (fun x _ => (h1 hδ).realises _ _) (fun x _ => h2 _ _) ?_
      (areLocalForms_fasterPaths hQ₀ δ) (fun u => (hΦ₁.contDiff_embed u m).continuous.norm)
        fun x _ l hl => ?_
  · exact (continuous_const.add ((continuous_const.clm_comp ((F.sliceTerm.continuous.comp
      ((continuous_diagonal _).comp (hp.prodMk hq))).clm_comp continuous_const)).clm_comp
        continuous_const)).continuousOn
  · have h6 {f : ℝ → ℝ} (hf : Continuous f) : Tendsto (fun i => ((f i + 0 : ℝ) : EReal)) l
        (𝓝 (f x)) := by
      simp only [add_zero]
      exact ((continuous_coe_real_ereal.comp hf).tendsto x).mono_left
        (hl.trans nhdsWithin_le_nhds)
    exact (h1 hδ).looksLike _ (h6 hp) (h6 hq)

/-- **Transport on faster paths** gives the sign of transport on all slow paths. -/
theorem eventually_transportSign_of_fasterPart : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ {p q : ℝ → ℝ},
    Continuous p → Continuous q → ∀ {f g : Border X X} {s : ℤ},
      TransportSign (fun x => D (p x) (q x)) (fasterPart hA Φ δ) (fasterPart hA Φ δ) Q₀ f g s →
        s ≠ 0 → TransportSign (fun x => D (p x) (q x)) U U Q₀ f g s := by
  have hQ (l) (hl : l ∈ Q₀) : IsLinearMap ℝ fun u : U => l u := (hQ₀ l hl).1
  filter_upwards [self_mem_nhdsWithin, eventually_isFraming h h' hc hΦ hD hβ hs hcl hβA hQ,
    eventually_forall_le
      ((eventually_realisesFamily h h' hc hΦ hD hβ hs hcl hβA hQ₀).and
        (h.eventually_gains h' hc hΦ hD))] with δ hδ h1 h2 p q hp hq f g s h3 hs'
  obtain ⟨h4, h5⟩ := h3.isFraming hs'
  refine transportSign_of_between fasterPart_le (fun t _ => hΦ.isLinearMap hc (h.isOrderZero _ _)
    (hD _ _)) (fun t _ b => h1 _ _) (fun w hw => ?_) h4 h5 h3
  obtain ⟨δ', h6, h7⟩ := ((hΦ.eventually_mem_fasterPart hw).and (Ioc_mem_nhdsGT hδ)).exists
  have h8 := (h2 δ' h7.1 h7.2).1 h7.1 hp hq
  refine ⟨fasterPart hA Φ δ', h6, fasterPart_le, fun t ht b hb => ?_⟩
  have h9 : b.IsFraming (D (p t) (q t)) (fasterPart hA Φ δ') (fasterPart hA Φ δ') Q₀ :=
    (h8.realises t ht).isFraming_of_le (h8.isFredholm t ht)
      (fun v hv => (h2 δ hδ le_rfl).2 _ _ v (fasterPart_le hv)) (fasterPart_mono h7.2)
      (IsSlowSpace.denseRange_value (hΦ.faster h7.1.le) h7.1 (hasRates_mul δ')
        (hΦ.faster (le_of_lt hδ)) hδ (fasterPart_mono h7.2) rfl) h8.isLinearMap_form hb
  obtain ⟨J, hJ, -, h10, -⟩ := h8.exists_isContinuousFraming ht h9
  exact ⟨J, hJ, h10⟩

/-- **The transported sign** of borders of equations whose terms depend on two times is the product
of their signs over the cylinder, if their numbers of unknowns and equations have the right
parity. -/
theorem eventually_slidesWithSign_iff {τ : ℝ → X → X}
    (hτ : ∀ c (v w : U), (∀ t, Φ v t = Φ w (t - c)) → v = τ c w)
    (hQτ : ∀ l ∈ Q₀, ∀ c, (fun u => l (τ c u)) ∈ Q₀)
    (hsep : ∀ u ∈ U, (∀ l ∈ Q₀, l u = 0) → u = 0) (hτ₀ : IsTimeShift τ)
    {O : ℝ → ℝ → X → X} (hO : ∀ T r u,
      D (2 * T * (1 - r) : ℝ) (2 * T * r : ℝ) (τ (-T) u) = τ (-T) (O T r u)) :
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
        (∀ k, (fun u => f.Q u k) ∈ Q₀) → (∀ k, (fun u => g.Q u k) ∈ Q₀) →
        Even (b.m * (f.m + f.n) + c.n * (g.m + g.n)) → ∀ s,
          SlidesWithSign O τ U Q₀ b f c g s ↔ s = sb * sf * (sc * sg) := by
  filter_upwards [eventually_isSwitched h h' hc hΦ hD (hβA ▸ hβ.isTimeOperator hs hcl) m,
    eventually_transportSign_of_fasterPart h h' hc hΦ hD hβ hs hcl hβA hQ₀] with δ h2 h3 hδ 𝓛 γ σ
      hσ x x' y y' hx hx' hy hy' b c f g sb sc sf sg hb hc' hf hg hbQ hcQ hfQ hgQ hm s
  have hΦ₁ := hΦ.faster hδ.le
  have hU (c : ℝ) (u : X) (hu : u ∈ U) : τ c u ∈ U := by
    obtain ⟨w, hw, -⟩ := (hΦ.arePaths hτ 0).exists_move c ⟨u, hu⟩
    exact hw ▸ w.2
  obtain ⟨h4, h5⟩ := hσ.eventually_transportSign_iff (τ := τ) (h2 hδ) rfl
    (hΦ₁.arePaths (fun c v w hvw => hτ c ⟨v, fasterPart_le v.2⟩ ⟨w, fasterPart_le w.2⟩ hvw) m)
    (areLocalForms_fasterPaths hQ₀ δ) hQτ (fun u hu => hsep u (fasterPart_le hu))
    (hΦ₁.tendsto_exp_mul hδ m) (hx.trans (sub_smul_id_eq_weightedTerms ..))
    (hx'.trans (sub_smul_id_eq_weightedTerms ..)) (hy.trans (sub_smul_id_eq_weightedTerms ..))
    (hy'.trans (sub_smul_id_eq_weightedTerms ..)) hb hc' hf hg hbQ hcQ hfQ hgQ
  rw [show b.m * (f.m + f.n) + c.m * (g.m + g.n) + (c.m + c.n) * (g.m + g.n) =
    b.m * (f.m + f.n) + c.n * (g.m + g.n) + (c.m * (g.m + g.n) + c.m * (g.m + g.n)) by ring,
    (hm.add (.add_self _)).neg_one_pow, one_mul] at h5
  have h6 : ∀ᶠ T : ℝ in atTop, TransportSign (O T) U U Q₀
      ((b.transport (τ T) (τ (-T))).append (f.transport (τ (-T)) (τ T)))
      ((c.transport (τ (-T)) (τ T)).append (g.transport (τ T) (τ (-T)))) (sb * sf * (sc * sg)) :=
    h5.mono fun T hT => (hτ₀.transportSign_iff hU hQτ (hO T)).2 (h3
      (p := fun x => 2 * T * (1 - x)) (q := fun x => 2 * T * x) (by fun_prop) (by fun_prop)
      ((hT _).2 rfl) h4)
  constructor
  · rintro ⟨T₀, h7⟩
    obtain ⟨T, h8, h9⟩ := (h6.and (eventually_ge_atTop T₀)).exists
    exact (h7 T h9).eq_sign h8
  · rintro rfl
    exact eventually_atTop.1 h6

end IsSlidingTerm

end FurtherProofs.Orbifold
