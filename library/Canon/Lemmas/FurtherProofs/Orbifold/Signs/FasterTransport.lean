/-
Transport of framings along operators on slow paths without a gap in the spectrum.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MatchingSigns

/-!
# Transport on slow paths without a gap

Operators over a cylinder whose terms of order zero depend on two times are Fredholm after each
small exponential weight, also if their limits have a kernel.  So transport of framings along them
can be computed on the paths which decay a little faster, by the signs of the framings.

## Main results

* `FurtherProofs.Orbifold.IsSlidingTerm.eventually_transportSign_of_fasterPart`: transport on
  faster paths is transport on all slow paths.
* `FurtherProofs.Orbifold.IsSlidingTerm.eventually_transportSign_iff_of_even`: **the transported
  sign** is the product of the signs.
-/

open Filter Manifold MeasureTheory Module Set Topology UniformSpace
open FarTopology.InstantonClosed (IsContinuousFraming)
open SingularInstanton (Border TransportSign)
open SingularInstanton.Border (solve solve_eq)
open SpectralFlow (SolvableOperator)
open scoped BoundedContinuousFunction ContDiff Manifold RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (AreLocalForms BorderFunction HasSmoothCore IsPathOperator IsSlidingTerm
  IsSlowSpace IsTimeShift WeakSpaces continuous_diagonal cylinderSymbol eventually_forall_le
  fasterPart fasterPart_le fasterPart_mono fasterPaths hasRates_mul orderSize relSign_eq_of_le)

section Abstract

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {Q₀ : Set (X → ℝ)} {D : ℝ → X → X}

/-- Borders which frame each map of a continuous family frame it continuously. -/
private theorem isContinuousFraming {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Submodule ℝ X} {W : WeakSpaces U E F} {L : ℝ → E →L[ℝ] F} {I J : Set ℝ}
    (h : W.RealisesFamily Q₀ I D L) (hJ : J ⊆ I) {g : Border X X}
    (hg : ∀ t ∈ J, g.IsFraming (D t) U U Q₀) : IsContinuousFraming D U U Q₀ J g := by
  refine ⟨hg, fun w hw y => ?_⟩
  have h2 {t : ℝ} (ht : t ∈ J) := h.exists_isContinuousFraming (hJ ht) (hg t ht)
  refine ⟨fun t ht => ?_, fun q hq t ht => ?_⟩ <;> obtain ⟨J', hJ', -, h3, -⟩ := h2 ht
  · exact ((h3.2 w hw y).1 t (mem_of_mem_nhdsWithin (hJ ht) hJ')).mono_of_mem_nhdsWithin
      (nhdsWithin_mono t hJ hJ')
  · exact ((h3.2 w hw y).2 q hq t (mem_of_mem_nhdsWithin (hJ ht) hJ')).mono_of_mem_nhdsWithin
      (nhdsWithin_mono t hJ hJ')

/-- Transport on a space gives the same sign on the union of larger ones. -/
private theorem transportSign_of_union {ι : Type*} {U U₁ : Submodule ℝ X} {V : ι → Submodule ℝ X}
    (hU₁ : U₁ ≤ U) (hV : ∀ i, V i ≤ U) (hU : ∀ u ∈ U, ∀ v ∈ U, ∃ i, u ∈ V i ∧ v ∈ V i)
    (hD : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : V i => D t u)
    (hle : ∀ t ∈ Icc (0 : ℝ) 1, ∀ {b : Border X X}, b.IsFraming (D t) U₁ U₁ Q₀ →
      b.IsFraming (D t) U U Q₀)
    (hc : ∀ i {J : Set ℝ} {b : Border X X}, J ⊆ Icc 0 1 → (∀ t ∈ J, b.IsFraming (D t) U₁ U₁ Q₀) →
      IsContinuousFraming D (V i) (V i) Q₀ J b) {f g : Border X X} {s : ℤ}
    (hf : f.IsFraming (D 0) U₁ U₁ Q₀) (hg : g.IsFraming (D 1) U₁ U₁ Q₀)
    (h : TransportSign D U₁ U₁ Q₀ f g s) : TransportSign D U U Q₀ f g s := by
  obtain ⟨-, N, r, c, h0, h1, hm, hcr, -, rfl⟩ := h
  have hr := SingularInstanton.mem_Icc_of_subdivision h0 h1 hm
  have hi (i : Fin (N + 1)) : Icc (r i.castSucc) (r i.succ) ⊆ Icc 0 1 :=
    Icc_subset_Icc (hr i.castSucc).1 (hr i.succ).2
  refine ⟨fun t ht => ⟨⟨U, rfl, fun u v => ?_, fun a u => ?_⟩, U, rfl⟩, N, r, c, h0, h1, hm,
    fun i t ht => hle t (hi i ht) (hcr i t ht), fun i w hw y => ?_, ?_⟩
  · obtain ⟨i, hu, hv⟩ := hU u u.2 v v.2
    exact (hD i t ht).map_add ⟨u, hu⟩ ⟨v, hv⟩
  · obtain ⟨i, hu, -⟩ := hU u u.2 u u.2
    exact (hD i t ht).map_smul a ⟨u, hu⟩
  · obtain ⟨k, hk, -⟩ := hU w hw w hw
    have h2 := hc k (hi i) (hcr i)
    have h3 {t : ℝ} (ht : t ∈ Icc (r i.castSucc) (r i.succ)) :
        solve (D t) U (c i).ψ (c i).Q (c i).M (w, y) =
          solve (D t) (V k) (c i).ψ (c i).Q (c i).M (w, y) := by
      obtain ⟨x, hx, -⟩ := (h2.1 t ht).2.2.2.2 w hk y
      rw [solve_eq ((h2.1 t ht).2.2.2.2 w hk y) hx,
        solve_eq ((hle t (hi i ht) (hcr i t ht)).2.2.2.2 w hw y) ⟨hV k hx.1, hx.2⟩]
    exact ⟨(h2.2 w hk y).1.congr fun t ht => congrArg Prod.snd (h3 ht),
      fun q hq => ((h2.2 w hk y).2 q hq).congr fun t ht => congrArg (fun x => q x.1) (h3 ht)⟩
  · have key {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {b b' : Border X X} (hb : b.IsFraming (D t) U₁ U₁ Q₀)
        (hb' : b'.IsFraming (D t) U₁ U₁ Q₀) := (relSign_eq_of_le hU₁ (hle t ht hb) (hle t ht hb')
          hb hb').symm
    have hleft (i : Fin (N + 1)) : r i.castSucc ∈ Icc (r i.castSucc) (r i.succ) :=
      left_mem_Icc.2 (hm.monotone i.castSucc_lt_succ.le)
    have hright (i : Fin (N + 1)) : r i.succ ∈ Icc (r i.castSucc) (r i.succ) :=
      right_mem_Icc.2 (hm.monotone i.castSucc_lt_succ.le)
    rw [key ⟨le_rfl, zero_le_one⟩ hf (hcr 0 0 (h0 ▸ hleft 0)),
      key ⟨zero_le_one, le_rfl⟩ (hcr (.last N) 1 (h1 ▸ hright (.last N))) hg,
      Finset.prod_congr rfl fun i _ => key (hr _) (hcr i.castSucc _ (i.succ_castSucc ▸ hright _))
        (hcr i.succ _ (hleft _))]

end Abstract

namespace IsSlidingTerm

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

omit [T2Space N] in
/-- Local forms on the slow paths are local forms on the faster ones. -/
private theorem areLocalForms_fasterPaths {ν : Seminorm ℝ (SmoothSection F)} {Q₀ : Set (X → ℝ)}
    (hQ₀ : AreLocalForms Φ ν Q₀) (δ : ℝ) : AreLocalForms (fasterPaths hA Φ δ) ν Q₀ := fun l hl =>
  let ⟨h, t, C, hC⟩ := hQ₀ l hl
  ⟨(h.mk' _ ∘ₗ Submodule.inclusion fasterPart_le).isLinear, t, C,
    fun u => hC ⟨u, fasterPart_le u.2⟩⟩

variable (h : IsSlidingTerm hA k B)
  (h' : ∀ p q (v : SmoothSection F), ContinuousLinearMap.adjoint (B (p, q)) v = k' p q v)
  (hc : HasSmoothCore hA) (hΦ : IsSlowSpace hA Φ 0)
  (hD : ∀ p q, IsPathOperator A (fun t => k (t + p) (t + q)) Φ (D p q))
  (hβ : IsParallelSymbol F F β) (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
  (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
  (hβA : -hβ.operator = A) {m : ℕ} {Q₀ : Set (X → ℝ)} (hQ₀ : AreLocalForms Φ (orderSize hA m) Q₀)

include h h' hc hΦ hD hs hcl hβA hQ₀

/-- Equations with moving times are a continuous family after each small exponential weight. -/
private theorem eventually_realisesFamily : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {p q : ℝ → ℝ},
    Continuous p → Continuous q → (IsSlowSpace.fasterSpaces hΦ hδ).RealisesFamily Q₀ (Icc 0 1)
      (fun x => D (p x) (q x)) fun x => slidingOperator β B δ (p x) (q x) := by
  have hL : IsTimeOperator A (F.cylinder.diracOperator (cylinderSymbol β) 0) :=
    hβA ▸ hβ.isTimeOperator hs hcl
  filter_upwards [eventually_isSwitched h h' hc hΦ hD hL m,
    eventually_realises h h' hc hΦ hD hβ hs hcl hβA] with δ h1 h2 hδ p q hp hq
  have hlim {f : ℝ → ℝ} (hf : Continuous f) {l : Filter ℝ} {x : ℝ} (hl : l ≤ 𝓝[Icc 0 1] x) :
      Tendsto (fun i => ((f i + 0 : ℝ) : EReal)) l (𝓝 (f x)) := by
    simp only [add_zero]
    exact ((continuous_coe_real_ereal.comp hf).tendsto x).mono_left (hl.trans nhdsWithin_le_nhds)
  refine (IsSlowSpace.isSquareSpace (hΦ.faster hδ.le) hδ (hasRates_mul δ)).realisesFamily
    (hasRates_mul δ).contDiff (fun x _ => (h2 hδ _ _).2) (fun x _ => (h2 hδ _ _).1) ?_
      (areLocalForms_fasterPaths hQ₀ δ)
      (fun u => ((hΦ.faster hδ.le).contDiff_embed u m).continuous.norm)
      fun x _ l hl => (h1 hδ).looksLike _ (hlim hp hl) (hlim hq hl)
  exact (continuous_const.add ((continuous_const.clm_comp ((F.sliceTerm.continuous.comp
    ((continuous_diagonal _).comp (hp.prodMk hq))).clm_comp continuous_const)).clm_comp
      continuous_const)).continuousOn

/-- **Transport on faster paths** is transport on all slow paths. -/
theorem eventually_transportSign_of_fasterPart : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ {p q : ℝ → ℝ},
    Continuous p → Continuous q → ∀ {f g : Border X X} {s : ℤ}, s ≠ 0 →
      TransportSign (fun x => D (p x) (q x)) (fasterPart hA Φ δ) (fasterPart hA Φ δ) Q₀ f g s →
        TransportSign (fun x => D (p x) (q x)) U U Q₀ f g s := by
  have hlin : ∀ l ∈ Q₀, IsLinearMap ℝ fun u : U => l u := fun l hl => (hQ₀ l hl).1
  filter_upwards [self_mem_nhdsWithin, eventually_forall_le
    ((eventually_realisesFamily h h' hc hΦ hD hβ hs hcl hβA hQ₀).and
      (h.eventually_gains h' hc hΦ hD)),
    eventually_isFraming h h' hc hΦ hD hβ hs hcl hβA hlin] with δ hδ h1 h2 p q hp hq f g s hs h3
  have h4 (η : Ioc 0 δ) := (h1 η η.2.1 η.2.2).1 η.2.1 hp hq
  obtain ⟨hf, hg⟩ := h3.isFraming hs
  refine transportSign_of_union (V := fun η : Ioc 0 δ => fasterPart hA Φ η) fasterPart_le
    (fun _ => fasterPart_le) (fun u hu v hv => ?_)
    (fun η t ht => ((h4 η).realises t ht).isLinearMap)
    (fun t _ b hb => h2 _ _ hb) (fun η J b hJ hb => isContinuousFraming (h4 η) hJ fun t ht =>
      ((h4 η).realises t (hJ ht)).isFraming_of_le ((h4 η).isFredholm t (hJ ht))
        (fun u hu => (h1 δ hδ le_rfl).2 _ _ u (fasterPart_le hu)) (fasterPart_mono η.2.2)
        (IsSlowSpace.denseRange_value (hΦ.faster η.2.1.le) η.2.1 (hasRates_mul _)
          (hΦ.faster (le_of_lt hδ)) hδ (fasterPart_mono η.2.2) rfl)
        (h4 η).isLinearMap_form (hb t ht)) hf hg h3
  obtain ⟨η, hu, hv, hη⟩ := ((hΦ.eventually_mem_fasterPart hu).and
    ((hΦ.eventually_mem_fasterPart hv).and (Ioc_mem_nhdsGT (mem_Ioi.1 hδ)))).exists
  exact ⟨⟨η, hη⟩, hu, hv⟩

/-- **The transported sign** of borders of equations whose terms depend on two times is the product
of their signs over the cylinder. -/
theorem eventually_transportSign_iff_of_even {τ : ℝ → X → X}
    (hτ : ∀ c (v w : U), (∀ t, Φ v t = Φ w (t - c)) → v = τ c w)
    (hQτ : ∀ l ∈ Q₀, ∀ c, (fun u => l (τ c u)) ∈ Q₀)
    (hsep : ∀ u ∈ U, (∀ l ∈ Q₀, l u = 0) → u = 0) (hτ₀ : IsTimeShift τ)
    (hU : ∀ c, ∀ u ∈ U, τ c u ∈ U) {O : ℝ → ℝ → X → X} (hO : ∀ T r u,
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
        (∀ k, (fun u => f.Q u k) ∈ Q₀) → (∀ k, (fun u => g.Q u k) ∈ Q₀) → Even b.m → Even c.m →
        Even c.n → ∀ s, (∃ T₀ : ℝ, ∀ T ≥ T₀, TransportSign (O T) U U Q₀
          ((b.transport (τ T) (τ (-T))).append (f.transport (τ (-T)) (τ T)))
          ((c.transport (τ (-T)) (τ T)).append (g.transport (τ T) (τ (-T)))) s) ↔
            s = sb * sf * (sc * sg) := by
  filter_upwards [eventually_isSwitched h h' hc hΦ hD (hβA ▸ hβ.isTimeOperator hs hcl) m,
    eventually_transportSign_of_fasterPart h h' hc hΦ hD hβ hs hcl hβA hQ₀] with δ h2 h3 hδ 𝓛 γ σ
      hσ x x' y y' hx hx' hy hy' b c f g sb sc sf sg hb hc' hf hg hbQ hcQ hfQ hgQ hbm hcm hcn s
  have hΦ₁ := hΦ.faster hδ.le
  obtain ⟨h4, h5⟩ := hσ.eventually_transportSign_iff (τ := τ) (h2 hδ) rfl
    (hΦ₁.arePaths (fun c v w hvw => hτ c ⟨v, fasterPart_le v.2⟩ ⟨w, fasterPart_le w.2⟩ hvw) m)
    (areLocalForms_fasterPaths hQ₀ δ) hQτ (fun u hu => hsep u (fasterPart_le hu))
    (hΦ₁.tendsto_exp_mul hδ m) (hx.trans (sub_smul_id_eq_weightedTerms ..))
    (hx'.trans (sub_smul_id_eq_weightedTerms ..)) (hy.trans (sub_smul_id_eq_weightedTerms ..))
    (hy'.trans (sub_smul_id_eq_weightedTerms ..)) hb hc' hf hg hbQ hcQ hfQ hgQ
  rw [pow_add, pow_add, (hbm.mul_right _).neg_one_pow, (hcm.mul_right _).neg_one_pow,
    ((hcm.add hcn).mul_right _).neg_one_pow, one_mul, one_mul, one_mul] at h5
  have h6 := h5.mono fun T hT => (hτ₀.transportSign_iff hU hQτ (hO T)).2
    (h3 (p := fun x => 2 * T * (1 - x)) (q := fun x => 2 * T * x) (by fun_prop) (by fun_prop) h4
      ((hT _).2 rfl))
  constructor
  · rintro ⟨T₀, h7⟩
    obtain ⟨T, h8, h9⟩ := (h6.and (eventually_ge_atTop T₀)).exists
    exact (h7 T h9).eq_sign h8
  · rintro rfl
    exact eventually_atTop.1 h6

end IsSlidingTerm

end FurtherProofs.Orbifold
