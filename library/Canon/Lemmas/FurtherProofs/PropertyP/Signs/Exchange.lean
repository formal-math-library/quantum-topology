/-
Exchange of the halves of framed manifolds with a common neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.UniformInverse
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Complex
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.TwistedFields
import Canon.Lemmas.SeibergWitten.CubeLinearization

/-!
# Exchange of halves

Framed manifolds `X a b` are made up of a left half, which only depends on `a`, and a right half,
which only depends on `b`, with a common neck.  Functions on `X a b` and `X a' b'` are cut off and
glued to functions on `X a b'` and `X a' b` by a rotation along the neck.

## Main definitions

* `FurtherProofs.PropertyP.IsExchange`: the identifications of the halves and their cut-offs.
* `FurtherProofs.PropertyP.IsExchanged`: functions glued from the halves of others.

## Main results

* `FurtherProofs.PropertyP.IsExchanged.ae_eq`: the exchange with the opposite sign is the inverse.
* `FurtherProofs.PropertyP.exists_exchange`: the exchange as a bounded operator, which commutes
  with operators on the manifolds up to a small error.
-/

open scoped Manifold ContDiff ENNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {κ κ' : Type*} {X : κ → κ' → Type*} [∀ a b, TopologicalSpace (X a b)]
  [∀ a b, ChartedSpace H (X a b)] {G : Type*} [Group G] [∀ a b, MulAction G (X a b)]
  {ι : Type*}

variable (G) in
/-- Identifications of the left halves and of the right halves of framed manifolds `X a b`, which
only depend on `a` and `b`, with cut-offs `φ` and `ψ`, one on the halves beyond the neck and with
sum of squares one. -/
structure IsExchange (e : ∀ a b, ι → (x : X a b) → TangentSpace I x)
    (l : ∀ a b b', OpenPartialHomeomorph (X a b) (X a b'))
    (r : ∀ a a' b, OpenPartialHomeomorph (X a b) (X a' b)) (δ : ℝ) (φ ψ : ∀ a b, X a b → ℝ) :
    Prop where
  left (a : κ) (b b' : κ') :
    IsTwistedCutoff G (e a b) (e a b') (l a b b') δ (φ a b) (φ a b')
  right (a a' : κ) (b : κ') :
    IsTwistedCutoff G (e a b) (e a' b) (r a a' b) δ (ψ a b) (ψ a' b)
  left_left (a : κ) (b b' : κ') (x : X a b) : φ a b x ≠ 0 → l a b' b (l a b b' x) = x
  right_right (a a' : κ) (b : κ') (x : X a b) : ψ a b x ≠ 0 → r a' a b (r a a' b x) = x
  mul_self_add (a : κ) (b : κ') (x : X a b) : φ a b x * φ a b x + ψ a b x * ψ a b x = 1
  apply_left (a : κ) (b b' : κ') (x : X a b) : φ a b x ≠ 0 → ψ a b' (l a b b' x) = ψ a b x
  apply_right (a a' : κ) (b : κ') (x : X a b) : ψ a b x ≠ 0 → φ a' b (r a a' b x) = φ a b x
  comm (a a' : κ) (b b' : κ') (x : X a b) : φ a b x ≠ 0 → ψ a b x ≠ 0 →
    r a a' b' (l a b b' x) = l a' b b' (r a a' b x)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [∀ a b, IsManifold I ∞ (X a b)]
  [∀ a b, MeasurableSpace (X a b)] [∀ a b, BorelSpace (X a b)] [Fintype ι]
  {e : ∀ a b, ι → (x : X a b) → TangentSpace I x}
  {l : ∀ a b b', OpenPartialHomeomorph (X a b) (X a b')}
  {r : ∀ a a' b, OpenPartialHomeomorph (X a b) (X a' b)} {δ : ℝ} {φ ψ : ∀ a b, X a b → ℝ}
  {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The functions `g` and `g'` are glued from the halves of `f` and `f'`, by a rotation along the
neck. -/
def IsExchanged (e : ∀ a b, ι → (x : X a b) → TangentSpace I x)
    (l : ∀ a b b', OpenPartialHomeomorph (X a b) (X a b'))
    (r : ∀ a a' b, OpenPartialHomeomorph (X a b) (X a' b)) (φ ψ : ∀ a b, X a b → ℝ) (ε : ℝ)
    {a a' : κ} {b b' : κ'} (f : X a b → W) (f' : X a' b' → W) (g : X a b' → W) (g' : X a' b → W) :
    Prop :=
  (g =ᵐ[frameVolume (e a b')] fun x =>
    φ a b' x • f (l a b' b x) + (ε * ψ a b' x) • f' (r a a' b' x)) ∧
  g' =ᵐ[frameVolume (e a' b)] fun x =>
    φ a' b x • f' (l a' b b' x) - (ε * ψ a' b x) • f (r a' a b x)

section Exchanged

variable {ε : ℝ} {a a' : κ} {b b' : κ'} {f : X a b → W} {f' : X a' b' → W} {g : X a b' → W}
  {g' : X a' b → W}

theorem IsExchanged.swap (h : IsExchanged e l r φ ψ ε f f' g g') :
    IsExchanged e l r φ ψ (-ε) f' f g' g := by
  refine ⟨?_, ?_⟩
  · filter_upwards [h.2] with x hx
    rw [hx, neg_mul, neg_smul, sub_eq_add_neg]
  · filter_upwards [h.1] with x hx
    rw [hx, neg_mul, neg_smul, sub_neg_eq_add]

/-- Linear maps of the values which agree on the identified halves respect the exchange. -/
theorem IsExchanged.map {U : Type*} [AddCommGroup U] [Module ℝ U]
    {S : ∀ a b, X a b → W →ₗ[ℝ] U}
    (hl : ∀ a b b' x, φ a b x ≠ 0 → S a b' (l a b b' x) = S a b x)
    (hr : ∀ a a' b x, ψ a b x ≠ 0 → S a' b (r a a' b x) = S a b x)
    (hg : IsExchanged e l r φ ψ ε f f' g g') :
    IsExchanged e l r φ ψ ε (fun x => S a b x (f x)) (fun x => S a' b' x (f' x))
      (fun x => S a b' x (g x)) fun x => S a' b x (g' x) := by
  have hl' : ∀ a b b' x (v : W), φ a b x • S a b' (l a b b' x) v = φ a b x • S a b x v :=
    fun a b b' x v => by
      by_cases h0 : φ a b x = 0
      · rw [h0, zero_smul, zero_smul]
      · rw [hl a b b' x h0]
  have hr' : ∀ a a' b x (v : W), ψ a b x • S a' b (r a a' b x) v = ψ a b x • S a b x v :=
    fun a a' b x v => by
      by_cases h0 : ψ a b x = 0
      · rw [h0, zero_smul, zero_smul]
      · rw [hr a a' b x h0]
  refine ⟨?_, ?_⟩
  · filter_upwards [hg.1] with x hx
    rw [hx, map_add, map_smul, map_smul, hl', mul_smul, mul_smul, hr']
  · filter_upwards [hg.2] with x hx
    rw [hx, map_sub, map_smul, map_smul, hl', mul_smul, mul_smul, hr']

variable [∀ a b, BoundarylessManifold I (X a b)] [∀ a b, SigmaCompactSpace (X a b)]
  (h : IsExchange G e l r δ φ ψ)
include h

private theorem ae_eq_of_isExchanged (hε : ε * ε = 1) {k : X a b → W} {k' : X a' b' → W}
    (hg : IsExchanged e l r φ ψ ε f f' g g') (hk : IsExchanged e l r φ ψ (-ε) g g' k k') :
    k =ᵐ[frameVolume (e a b)] f := by
  filter_upwards [hk.1, (h.left a b b').identification.ae_eq_comp hg.1,
    (h.right a a' b).identification.ae_eq_comp hg.2] with x h1 h2 h3
  have hl : φ a b x • g (l a b b' x) =
      (φ a b x * φ a b x) • f x + (ε * (φ a b x * ψ a b x)) • f' (r a a' b' (l a b b' x)) := by
    by_cases h0 : φ a b x = 0
    · simp [h0]
    have hs : x ∈ (l a b b').source := by_contra fun h' => h0 ((h.left a b b').cutoff.eq_zero h')
    rw [h2 hs, h.left_left a b b' x h0, h.apply_left a b b' x h0,
      (h.left a b b').cutoff.apply_eq x hs]
    module
  have hr : ψ a b x • g' (r a a' b x) =
      (φ a b x * ψ a b x) • f' (l a' b b' (r a a' b x)) - (ε * (ψ a b x * ψ a b x)) • f x := by
    by_cases h0 : ψ a b x = 0
    · simp [h0]
    have hs : x ∈ (r a a' b).source := by_contra fun h' => h0 ((h.right a a' b).cutoff.eq_zero h')
    rw [h3 hs, h.right_right a a' b x h0, h.apply_right a a' b x h0,
      (h.right a a' b).cutoff.apply_eq x hs]
    module
  have hc : (φ a b x * ψ a b x) • f' (r a a' b' (l a b b' x)) =
      (φ a b x * ψ a b x) • f' (l a' b b' (r a a' b x)) := by
    by_cases h0 : φ a b x * ψ a b x = 0
    · rw [h0, zero_smul, zero_smul]
    rw [h.comm a a' b b' x (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
  have h4 := h.mul_self_add a b x
  have h5 : φ a b x * φ a b x + ε * ε * (ψ a b x * ψ a b x) = 1 := by rw [hε, one_mul, h4]
  rw [h1, neg_mul, neg_smul, mul_smul, hr, hl, mul_smul ε, hc]
  calc _ = (φ a b x * φ a b x + ε * ε * (ψ a b x * ψ a b x)) • f x := by module
    _ = f x := by rw [h5, one_smul]

/-- **The exchange of halves is inverted by that with the opposite sign.** -/
theorem IsExchanged.ae_eq (hε : ε * ε = 1) {k : X a b → W} {k' : X a' b' → W}
    (hg : IsExchanged e l r φ ψ ε f f' g g') (hk : IsExchanged e l r φ ψ (-ε) g g' k k') :
    k =ᵐ[frameVolume (e a b)] f ∧ k' =ᵐ[frameVolume (e a' b')] f' :=
  ⟨ae_eq_of_isExchanged h hε hg hk,
    ae_eq_of_isExchanged h (by rwa [neg_mul_neg]) hg.swap hk.swap⟩

/-- Functions which agree almost everywhere are exchanged for the same functions. -/
theorem IsExchanged.congr {f₁ : X a b → W} {f₁' : X a' b' → W}
    (hf : f =ᵐ[frameVolume (e a b)] f₁) (hf' : f' =ᵐ[frameVolume (e a' b')] f₁')
    (hg : IsExchanged e l r φ ψ ε f f' g g') : IsExchanged e l r φ ψ ε f₁ f₁' g g' := by
  have key : ∀ {a a' : κ} {b b' : κ'} {f f₁ : X a b → W} {f' f₁' : X a' b' → W} {g : X a b' → W}
      {ε : ℝ}, f =ᵐ[frameVolume (e a b)] f₁ → f' =ᵐ[frameVolume (e a' b')] f₁' →
      (g =ᵐ[frameVolume (e a b')] fun x =>
        φ a b' x • f (l a b' b x) + (ε * ψ a b' x) • f' (r a a' b' x)) →
      g =ᵐ[frameVolume (e a b')] fun x =>
        φ a b' x • f₁ (l a b' b x) + (ε * ψ a b' x) • f₁' (r a a' b' x) := by
    intro a a' b b' f f₁ f' f₁' g ε hf hf' hg
    filter_upwards [hg, (h.left a b' b).identification.ae_eq_comp hf,
      (h.right a a' b').identification.ae_eq_comp hf'] with x h1 h2 h3
    rw [h1]
    congr 1
    · by_cases hs : x ∈ (l a b' b).source
      · rw [h2 hs]
      · rw [(h.left a b' b).cutoff.eq_zero hs, zero_smul, zero_smul]
    · by_cases hs : x ∈ (r a a' b').source
      · rw [h3 hs]
      · rw [(h.right a a' b').cutoff.eq_zero hs, mul_zero, zero_smul, zero_smul]
  refine ⟨key hf hf' hg.1, ?_⟩
  filter_upwards [key hf' hf hg.swap.1] with x hx
  rw [hx, neg_mul, neg_smul, sub_eq_add_neg]

end Exchanged

section Operators

variable [∀ a b, BoundarylessManifold I (X a b)] [∀ a b, SigmaCompactSpace (X a b)]
  [∀ a b, T2Space (X a b)] {he : ∀ a b, IsLocalFrameOn I E ∞ (e a b) univ} {q : G → ℍ[ℝ]}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {ρ : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {τ : G → W →L[ℝ] W} {W₀ : Submodule ℝ W}
  {T : ∀ a b, TwistedJets ρ V₀ (he a b) →L[ℝ] TwistedLp τ W₀ 2 (frameVolume (e a b))}
  {B : ∀ a b, TwistedJets ρ V₀ (he a b) →L[ℝ] TwistedLp τ W₀ 2 (frameVolume (e a b))}
  {σ : (ι → V) →L[ℝ] W} {η : ℝ}

/-- Gluing of two halves, for functions of class `L²_1` and `L²`. -/
private theorem exists_half (h : IsExchange G e l r δ φ ψ) (ht : ∀ a b, IsTwist (e a b) q)
    (hT : ∀ a b, HasSymbol (T a b) σ (B a b))
    (hl : ∀ a b b', CommutesUpTo (l a b b') (φ a b) (B a b') (B a b) η)
    (hr : ∀ a a' b, CommutesUpTo (r a a' b) (ψ a b) (B a' b) (B a b) η) (hη : 0 ≤ η)
    {ε : ℝ} (hε : |ε| = 1) (a a' : κ) (b b' : κ') :
    ∃ (C : TwistedJets ρ V₀ (he a b) × TwistedJets ρ V₀ (he a' b') →L[ℝ]
        TwistedJets ρ V₀ (he a b'))
      (D : TwistedLp τ W₀ 2 (frameVolume (e a b)) × TwistedLp τ W₀ 2 (frameVolume (e a' b')) →L[ℝ]
        TwistedLp τ W₀ 2 (frameVolume (e a b'))),
      (∀ J, (fun x => ((C J).1.1 x).1) =ᵐ[frameVolume (e a b')] fun x =>
        φ a b' x • (J.1.1.1 (l a b' b x)).1 + (ε * ψ a b' x) • (J.2.1.1 (r a a' b' x)).1) ∧
      (∀ F, (D F).1 =ᵐ[frameVolume (e a b')] fun x =>
        φ a b' x • F.1.1 (l a b' b x) + (ε * ψ a b' x) • F.2.1 (r a a' b' x)) ∧
      (∀ F, ‖D F‖ ≤ 2 * ‖F‖) ∧
      ∀ J, ‖T a b' (C J) - D (T a b J.1, T a' b' J.2)‖ ≤ 2 * (‖σ‖ * δ + η) * ‖J‖ := by
  obtain ⟨C₁, -, hC₁⟩ := (h.left a b' b).exists_cutJets (r := ρ) (V₀ := V₀) (ht a b') (he a b)
    (he a b')
  obtain ⟨C₂, -, hC₂⟩ := (h.right a a' b').exists_cutJets (r := ρ) (V₀ := V₀) (ht a b') (he a' b')
    (he a b')
  obtain ⟨D₁, hD₁, hD₁'⟩ := (h.left a b' b).exists_cutLp (s := τ) (W₀ := W₀)
  obtain ⟨D₂, hD₂, hD₂'⟩ := (h.right a a' b').exists_cutLp (s := τ) (W₀ := W₀)
  let C₁' : TwistedJets ρ V₀ (he a b) →L[ℝ] TwistedJets ρ V₀ (he a b') := C₁
  let C₂' : TwistedJets ρ V₀ (he a' b') →L[ℝ] TwistedJets ρ V₀ (he a b') := C₂
  let D₁' : TwistedLp τ W₀ 2 (frameVolume (e a b)) →L[ℝ] TwistedLp τ W₀ 2 (frameVolume (e a b')) :=
    D₁
  let D₂' : TwistedLp τ W₀ 2 (frameVolume (e a' b')) →L[ℝ]
    TwistedLp τ W₀ 2 (frameVolume (e a b')) := D₂
  refine ⟨C₁' ∘L .fst ℝ _ _ + ε • C₂' ∘L .snd ℝ _ _, D₁' ∘L .fst ℝ _ _ + ε • D₂' ∘L .snd ℝ _ _,
    fun J => ?_, fun F => ?_, fun F => ?_, fun J => ?_⟩
  · filter_upwards [hC₁ J.1, hC₂ J.2, Lp.coeFn_add (C₁ J.1).1.1 (ε • (C₂ J.2).1.1),
      Lp.coeFn_smul ε (C₂ J.2).1.1] with x h3 h4 h5 h6
    refine (congrArg Prod.fst h5).trans ?_
    rw [Pi.add_apply, h6, Pi.smul_apply, h3, h4, mul_smul]
    rfl
  · filter_upwards [hD₁' F.1, hD₂' F.2, Lp.coeFn_add (D₁ F.1).1 (ε • (D₂ F.2).1),
      Lp.coeFn_smul ε (D₂ F.2).1] with x h3 h4 h5 h6
    refine h5.trans ?_
    rw [Pi.add_apply, h6, Pi.smul_apply, h3, h4, mul_smul]
  · have h1 : ‖D₁' F.1‖ ≤ ‖F‖ := (hD₁ F.1).trans (norm_fst_le F)
    have h2 : ‖ε • D₂' F.2‖ ≤ ‖F‖ := by
      rw [norm_smul, Real.norm_eq_abs, hε, one_mul]
      exact (hD₂ F.2).trans (norm_snd_le F)
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (two_mul _).symm)
  · have h1 : ‖T a b' (C₁' J.1) - D₁' (T a b J.1)‖ ≤ (‖σ‖ * δ + η) * ‖J.1‖ :=
      (hT a b).norm_cut_sub_le (hT a b') (h.left a b' b) (hl a b' b) J.1 (hC₁ J.1)
        (hD₁' (T a b J.1))
    have h2 : ‖T a b' (C₂' J.2) - D₂' (T a' b' J.2)‖ ≤ (‖σ‖ * δ + η) * ‖J.2‖ :=
      (hT a' b').norm_cut_sub_le (hT a b') (h.right a a' b') (hr a a' b') J.2 (hC₂ J.2)
        (hD₂' (T a' b' J.2))
    have hK : 0 ≤ ‖σ‖ * δ + η :=
      add_nonneg (mul_nonneg (norm_nonneg _) (h.left a b b').cutoff.nonneg) hη
    have h3 : T a b' (C₁' J.1 + ε • C₂' J.2) - (D₁' (T a b J.1) + ε • D₂' (T a' b' J.2)) =
        (T a b' (C₁' J.1) - D₁' (T a b J.1)) + ε • (T a b' (C₂' J.2) - D₂' (T a' b' J.2)) := by
      rw [map_add, map_smul, smul_sub]
      abel
    refine (congrArg norm h3).trans_le ((norm_add_le _ _).trans ?_)
    rw [norm_smul, Real.norm_eq_abs, hε, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left (norm_fst_le J) hK,
      mul_le_mul_of_nonneg_left (norm_snd_le J) hK]

/-- Twisted functions of class `L²_1` with the same values agree. -/
theorem TwistedJets.ext_value {a : κ} {b : κ'} {J K : TwistedJets ρ V₀ (he a b)}
    (h : (fun x => (J.1.1 x).1) =ᵐ[frameVolume (e a b)] fun x => (K.1.1 x).1) : J = K := by
  refine Subtype.ext (sub_eq_zero.1 (frameSobolevJets_eq_zero_of_fst_ae_eq_zero (he a b) _ ?_))
  filter_upwards [h, Lp.coeFn_sub J.1.1 K.1.1] with x h1 h2
  refine (congrArg Prod.fst h2).trans ?_
  exact sub_eq_zero.2 h1

/-- **The exchange of halves**, for functions of class `L²_1` and `L²`.  It commutes with the
operators `T` up to a small error. -/
theorem exists_exchange (h : IsExchange G e l r δ φ ψ) (ht : ∀ a b, IsTwist (e a b) q)
    (hT : ∀ a b, HasSymbol (T a b) σ (B a b))
    (hl : ∀ a b b', CommutesUpTo (l a b b') (φ a b) (B a b') (B a b) η)
    (hr : ∀ a a' b, CommutesUpTo (r a a' b) (ψ a b) (B a' b) (B a b) η) (hη : 0 ≤ η)
    (a a' : κ) (b b' : κ') :
    ∃ (C : TwistedJets ρ V₀ (he a b) × TwistedJets ρ V₀ (he a' b') →L[ℝ]
        TwistedJets ρ V₀ (he a b') × TwistedJets ρ V₀ (he a' b))
      (D : TwistedLp τ W₀ 2 (frameVolume (e a b)) × TwistedLp τ W₀ 2 (frameVolume (e a' b')) →L[ℝ]
        TwistedLp τ W₀ 2 (frameVolume (e a b')) × TwistedLp τ W₀ 2 (frameVolume (e a' b))),
      C.IsInvertible ∧ D.IsInvertible ∧
      (∀ J, IsExchanged e l r φ ψ 1 (fun x => (J.1.1.1 x).1) (fun x => (J.2.1.1 x).1)
        (fun x => ((C J).1.1.1 x).1) fun x => ((C J).2.1.1 x).1) ∧
      (∀ F, IsExchanged e l r φ ψ 1 F.1.1 F.2.1 (D F).1.1 (D F).2.1) ∧ (∀ F, ‖F‖ ≤ 2 * ‖D F‖) ∧
      ‖((T a b').prodMap (T a' b)) ∘L C - D ∘L ((T a b).prodMap (T a' b'))‖ ≤
        2 * (‖σ‖ * δ + η) := by
  -- the exchange with either sign
  have key : ∀ (ε : ℝ), |ε| = 1 → ∀ (a a' : κ) (b b' : κ'),
      ∃ (C : TwistedJets ρ V₀ (he a b) × TwistedJets ρ V₀ (he a' b') →L[ℝ]
          TwistedJets ρ V₀ (he a b') × TwistedJets ρ V₀ (he a' b))
        (D : TwistedLp τ W₀ 2 (frameVolume (e a b)) ×
            TwistedLp τ W₀ 2 (frameVolume (e a' b')) →L[ℝ]
          TwistedLp τ W₀ 2 (frameVolume (e a b')) × TwistedLp τ W₀ 2 (frameVolume (e a' b))),
        (∀ J, IsExchanged e l r φ ψ ε (fun x => (J.1.1.1 x).1) (fun x => (J.2.1.1 x).1)
          (fun x => ((C J).1.1.1 x).1) fun x => ((C J).2.1.1 x).1) ∧
        (∀ F, IsExchanged e l r φ ψ ε F.1.1 F.2.1 (D F).1.1 (D F).2.1) ∧ (∀ F, ‖D F‖ ≤ 2 * ‖F‖) ∧
        ∀ J, ‖((T a b').prodMap (T a' b)) (C J) - D (((T a b).prodMap (T a' b')) J)‖ ≤
          2 * (‖σ‖ * δ + η) * ‖J‖ := by
    intro ε hε a a' b b'
    obtain ⟨C, D, h1, h2, h3, h4⟩ := exists_half h ht hT hl hr hη hε a a' b b'
    obtain ⟨C', D', h1', h2', h3', h4'⟩ := exists_half h ht hT hl hr hη (ε := -ε)
      (by rwa [abs_neg]) a' a b' b
    refine ⟨C.prod (C' ∘L (ContinuousLinearEquiv.prodComm ℝ _ _).toContinuousLinearMap),
      D.prod (D' ∘L (ContinuousLinearEquiv.prodComm ℝ _ _).toContinuousLinearMap),
      fun J => ⟨h1 J, ?_⟩, fun F => ⟨h2 F, ?_⟩, fun F => ?_, fun J => ?_⟩
    · filter_upwards [h1' J.swap] with x hx
      refine hx.trans ?_
      rw [neg_mul, neg_smul, ← sub_eq_add_neg]
      rfl
    · filter_upwards [h2' F.swap] with x hx
      refine hx.trans ?_
      rw [neg_mul, neg_smul, ← sub_eq_add_neg]
      rfl
    · refine norm_prod_le_iff.2 ⟨h3 F, (h3' F.swap).trans_eq ?_⟩
      rw [Prod.norm_def F, max_comm]
      rfl
    · refine norm_prod_le_iff.2 ⟨h4 J, (h4' J.swap).trans_eq ?_⟩
      rw [Prod.norm_def J, max_comm]
      rfl
  -- the exchange with the one sign inverts that with the other
  obtain ⟨C, D, h1, h2, -, h4⟩ := key 1 abs_one a a' b b'
  obtain ⟨C', D', h1', h2', h3', -⟩ := key (-1) (by simp) a a' b' b
  have hC : ∀ J, C' (C J) = J := fun J => by
    obtain ⟨h5, h6⟩ := IsExchanged.ae_eq h (one_mul 1) (h1 J) (h1' (C J))
    exact Prod.ext (TwistedJets.ext_value h5) (TwistedJets.ext_value h6)
  have hC' : ∀ J, C (C' J) = J := fun J => by
    obtain ⟨h5, h6⟩ := IsExchanged.ae_eq h (by norm_num) (h1' J) (by rw [neg_neg]; exact h1 (C' J))
    exact Prod.ext (TwistedJets.ext_value h5) (TwistedJets.ext_value h6)
  have hD : ∀ F, D' (D F) = F := fun F => by
    obtain ⟨h5, h6⟩ := IsExchanged.ae_eq h (one_mul 1) (h2 F) (h2' (D F))
    exact Prod.ext (Subtype.ext (Lp.ext h5)) (Subtype.ext (Lp.ext h6))
  have hD' : ∀ F, D (D' F) = F := fun F => by
    obtain ⟨h5, h6⟩ := IsExchanged.ae_eq h (by norm_num) (h2' F) (by rw [neg_neg]; exact h2 (D' F))
    exact Prod.ext (Subtype.ext (Lp.ext h5)) (Subtype.ext (Lp.ext h6))
  refine ⟨C, D, .of_inverse (ContinuousLinearMap.ext hC') (ContinuousLinearMap.ext hC),
    .of_inverse (ContinuousLinearMap.ext hD') (ContinuousLinearMap.ext hD), h1, h2, fun F => ?_,
    ContinuousLinearMap.opNorm_le_bound _ ?_ h4⟩
  · simpa only [hD] using h3' (D F)
  · exact mul_nonneg zero_le_two (add_nonneg (mul_nonneg (norm_nonneg _)
      (h.left a b b').cutoff.nonneg) hη)

end Operators

end FurtherProofs.PropertyP
