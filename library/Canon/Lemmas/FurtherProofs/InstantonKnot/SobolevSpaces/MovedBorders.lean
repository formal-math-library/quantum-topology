/-
Transport of borders which are moved along a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CoherentLines
import Canon.Lemmas.FurtherProofs.SingularSigns.Borders
import Canon.Lemmas.FurtherProofs.SingularSigns.MovedApart

/-!
# Transport of borders which are moved along a cylinder

The terms of an equation over the cylinder depend on two times.  If one of them is much later than
the other, then the equation looks like one equation at the first place and like another one at the
second place.  So a border of each of them gives a border of the equation.  Transport from the
equation whose first time is late to the one whose second time is late compares two such borders,
and its sign is the product of the signs of the four borders.

## Main definition

* `FurtherProofs.InstantonKnot.IsMovable R τ τ' b`: the border lies on the first piece of a
  cylinder which is cut late, and after a translation on the second one.

## Main result

* `FurtherProofs.InstantonKnot.AreLineSigns.eventually_transportSign`: transport gives the product
  of the signs.
* `FurtherProofs.InstantonKnot.AreLineSigns.eventually_transportSign_split`: the same if the
  equation does not split at the beginning.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory UniformSpace
open FloerAnalysis.Orientation (Realisation)
open SingularInstanton (Border TransportSign)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

open MetricFrame.End (laterPieces)

/-- The functions of two borders, one after the other. -/
private theorem append_mem {U T : Type*} {Q0 : Set (U → ℝ)} {b c : Border U T}
    (hb : ∀ k, (fun u => b.Q u k) ∈ Q0) (hc : ∀ k, (fun u => c.Q u k) ∈ Q0)
    (k : Fin (b.append c).n) : (fun u => (b.append c).Q u k) ∈ Q0 := by
  obtain ⟨m, n, ψ, Q, N⟩ := b
  obtain ⟨m', n', ψ', Q', N'⟩ := c
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · show (fun u => Fin.append (Q u) (Q' u) (Fin.castAdd n' k)) ∈ Q0
    simpa only [Fin.append_left] using! hb k
  · show (fun u => Fin.append (Q u) (Q' u) (Fin.natAdd n k)) ∈ Q0
    simpa only [Fin.append_right] using! hc k

/-- The border of an operator gives the parity of its class. -/
private theorem hasParity {U T W E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace W] [CompleteSpace E] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T}
    {Q0 : Set (U → ℝ)} {R : Realisation U0 T0 Q0 W E} {L : W →L[ℝ] E} {σ : BorderFunction W E}
    {b : Border U T} {s : ℤ} {𝒟 : Set (W →L[ℝ] E)} (h : R.HasSign L σ b s)
    (h𝒟 : IsOperatorClass 𝒟) (hL : L ∈ 𝒟) : HasParity 𝒟 (b.m + b.n : ℕ) := by
  obtain ⟨e, he⟩ := h𝒟.exists_hasParity
  obtain ⟨S, hS, hi, -⟩ := h
  rwa [he (hS.corner_eq.symm ▸ hL) hi]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {S : MetricFrame I M (n + 1)} {Ψ : S.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle Ψ.frame V} {γ : Fin (n + 1) → V →L[ℝ] V}
  {B : C(EReal × EReal, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))}
  {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {U0 : Submodule ℝ U}
  {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
  {R : Realisation U0 T0 Q0 F.cylinder.jets (Lp V 2 Ψ.frame.cylinder.volume)}
  {τ : ℝ → T → T} {τ' : ℝ → U → U}

variable (R τ τ') in
/-- **Movable borders.**  The border `b` lies on the first piece of a cylinder which is cut late,
and after a translation it lies on the second piece.  The translates of its functions are admitted
for borders. -/
structure IsMovable (b : Border U T) : Prop where
  exists_first (a : ℝ) : ∃ r, R.IsPlaced R atTop (laterPieces V F.isIdentification_translate a)
    (fun _ => τ 0) (fun _ => τ' 0) r b
  exists_second (a : ℝ) : ∃ r, R.IsPlaced R atTop
    (fun i => (laterPieces V F.isIdentification_translate a i).swap)
    (fun i => τ (-(2 * i - 2 * a))) (fun i => τ' (2 * i - 2 * a)) r b
  form_mem (c : ℝ) (k : Fin b.n) : (fun u => b.Q (τ' c u) k) ∈ Q0

variable {𝓛 : Type*}
  {β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {σ : 𝓛 → 𝓛 → BorderFunction F.cylinder.jets (Lp V 2 Ψ.frame.cylinder.volume)}

/-- The equation where both times run through the line. -/
theorem diagonalOperator_coe_mem (hs : Ψ.sign = -1) (p q : ℝ) :
    diagonalOperator γ B p q ∈ F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (B (⊤, ⊤))
      (B (⊥, ⊥)) :=
  diagonalOperator_mem hs (tendsto_coe_add_atTop (EReal.coe_ne_bot p))
    (tendsto_coe_add_atTop (EReal.coe_ne_bot q)) (tendsto_coe_add_atBot (EReal.coe_ne_top p))
      (tendsto_coe_add_atBot (EReal.coe_ne_top q))

namespace AreLineSigns

variable (hσ : AreLineSigns γ (.id ℝ V) (.id ℝ V) F.isIdentification_translate β σ)
  (hs : Ψ.sign = -1) (hR : Function.Surjective R.emb) {x y z : 𝓛} (hx : β x = B (⊤, ⊤))
  (hy : β y = B (⊤, ⊥)) (hz : β z = B (⊥, ⊥)) {b c : Border U T} {s t : ℤ}
  (hb : IsMovable R τ τ' b) (hc : IsMovable R τ τ' c)
  (hb' : R.HasSign (diagonalOperator γ B ⊤ 0) (σ x y) b s)
  (hc' : R.HasSign (diagonalOperator γ B 0 ⊥) (σ y z) c t)

include hσ hs hR hx hy hz hb hc hb' hc'

/-- The border at the first place comes first. -/
private theorem eventually_hasSign_append : ∀ᶠ r : ℝ in atTop,
    R.HasSign (diagonalOperator γ B ((2 * r : ℝ) : EReal) 0) (σ x z)
      ((b.transport (τ 0) (τ' 0)).append (c.transport (τ (-(2 * r))) (τ' (2 * r))))
      ((-1) ^ (b.m * (c.m + c.n)) * (s * t)) := by
  obtain ⟨a, ha⟩ := (hσ.multiplies x y z).exists
  obtain ⟨r₁, h₁⟩ := hb.exists_first a
  obtain ⟨r₂, h₂⟩ := hc.exists_second a
  refine eventually_two_mul (p := fun r => R.HasSign (diagonalOperator γ B (r : EReal) 0) (σ x z)
    ((b.transport (τ 0) (τ' 0)).append (c.transport (τ (-r)) (τ' r)))
      ((-1) ^ (b.m * (c.m + c.n)) * (s * t))) a ?_
  simpa only [one_mul] using Realisation.HasSign.eventually_append
    (MetricFrame.End.isExhausting_laterPieces V F.isIdentification_translate a) h₁ h₂ hR hR
    (isSplitting_diagonalOperator γ B hs a) (hσ.orients x z) ha
    (.of_forall fun i => hx ▸ hz ▸ diagonalOperator_coe_mem hs _ 0)
    (hx ▸ hy ▸ diagonalOperator_top_mem hs) (hy ▸ hz ▸ diagonalOperator_bot_mem hs) hb' hc'

/-- The border at the second place comes first. -/
private theorem eventually_hasSign_append_swap (hm : Even c.m) (hn : Even c.n) :
    ∀ᶠ r : ℝ in atTop, R.HasSign (diagonalOperator γ B ((2 * r : ℝ) : EReal) 0) (σ x z)
      ((c.transport (τ (-(2 * r))) (τ' (2 * r))).append (b.transport (τ 0) (τ' 0))) (t * s) := by
  obtain ⟨a, ha⟩ := (hσ.multiplies x y z).exists
  obtain ⟨r₁, h₁⟩ := hb.exists_first a
  obtain ⟨r₂, h₂⟩ := hc.exists_second a
  refine eventually_two_mul (p := fun r => R.HasSign (diagonalOperator γ B (r : EReal) 0) (σ x z)
    ((c.transport (τ (-r)) (τ' r)).append (b.transport (τ 0) (τ' 0))) (t * s)) a ?_
  have hG := MetricBundle.isGlueing_lineOperators (hF' := F.isIdentification_translate)
    hσ.isInvertible a x y z
  have h3 := hasParity hb' hG.first (hx ▸ hy ▸ diagonalOperator_top_mem hs)
  have h4 := hasParity hc' hG.second (hy ▸ hz ▸ diagonalOperator_bot_mem hs)
  rw [(ZMod.natCast_eq_zero_iff_even).2 (hm.add hn)] at h4
  have h5 := hG.multiplies_swap (hσ.orients x z) h3 h4 ha
  rw [mul_zero, ZMod.val_zero, pow_zero, one_mul] at h5
  simpa only [one_mul, (hm.mul_right _).neg_one_pow] using Realisation.HasSign.eventually_append
    hG.isExhausting.swap h₂ h₁ hR hR
    (fun ε hε => (isSplitting_diagonalOperator γ B hs a ε hε).mono fun _ h => h.swap)
    (hσ.orients x z) h5 (.of_forall fun i => hx ▸ hz ▸ diagonalOperator_coe_mem hs _ 0)
    (hy ▸ hz ▸ diagonalOperator_bot_mem hs) (hx ▸ hy ▸ diagonalOperator_top_mem hs) hc' hb'

end AreLineSigns

/-- Equations with other times are a continuous family. -/
private theorem continuous_diagonalOperator {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) :
    Continuous fun x => diagonalOperator γ B (p x) (q x) :=
  continuous_const.add ((continuous_const.clm_comp ((F.sliceTerm.continuous.comp
    ((continuous_diagonal B).comp (hp.prodMk hq))).clm_comp continuous_const)).clm_comp
      continuous_const)

/-- **Transport of borders which are moved along a cylinder** gives the product of the signs of the
four borders. -/
theorem AreLineSigns.eventually_transportSign
    (hσ : AreLineSigns γ (.id ℝ V) (.id ℝ V) F.isIdentification_translate β σ) (hs : Ψ.sign = -1)
    (hR : Function.Surjective R.emb) {D : EReal → EReal → U → T}
    (hD : ∀ p q : ℝ, R.Realises (D p q) (diagonalOperator γ B p q)) {x x' y y' : 𝓛}
    (hx : β x = B (⊤, ⊥)) (hx' : β x' = B (⊥, ⊥)) (hy : β y = B (⊤, ⊤)) (hy' : β y' = B (⊥, ⊤))
    {b c f g : Border U T} {sb sc sf sg : ℤ}
    (hb : R.HasSign (diagonalOperator γ B ⊤ 0) (σ y x) b sb)
    (hc : R.HasSign (diagonalOperator γ B ⊥ 0) (σ y' x') c sc)
    (hf : R.HasSign (diagonalOperator γ B 0 ⊥) (σ x x') f sf)
    (hg : R.HasSign (diagonalOperator γ B 0 ⊤) (σ y y') g sg) (hb' : IsMovable R τ τ' b)
    (hc' : IsMovable R τ τ' c) (hf' : IsMovable R τ τ' f) (hg' : IsMovable R τ τ' g)
    (hm : Even c.m) (hn : Even c.n) : ∀ᶠ r : ℝ in atTop, ∀ s, TransportSign
      (fun x => D ((2 * r * (1 - x) : ℝ) : EReal) ((2 * r * x : ℝ) : EReal)) U0 T0 Q0
      ((b.transport (τ 0) (τ' 0)).append (f.transport (τ (-(2 * r))) (τ' (2 * r))))
      ((c.transport (τ (-(2 * r))) (τ' (2 * r))).append (g.transport (τ 0) (τ' 0))) s ↔
        s = (-1) ^ (b.m * (f.m + f.n)) * (sb * sf * (sc * sg)) := by
  filter_upwards [hσ.eventually_hasSign_append hs hR hy hx hx' hb' hf' hb hf,
    hσ.eventually_hasSign_append_swap (B := B.comp .prodSwap) hs hR hy hy' hx' hg' hc' hg hc hm hn]
    with r h₀ h₁ s
  have e₀ : diagonalOperator γ B ((2 * r * (1 - 0) : ℝ) : EReal) ((2 * r * 0 : ℝ) : EReal) =
      diagonalOperator γ B ((2 * r : ℝ) : EReal) 0 := by simp
  have e₁ : diagonalOperator γ B ((2 * r * (1 - 1) : ℝ) : EReal) ((2 * r * 1 : ℝ) : EReal) =
      diagonalOperator γ (B.comp .prodSwap) ((2 * r : ℝ) : EReal) 0 := by
    rw [sub_self, mul_zero, mul_one]
    rfl
  refine (Realisation.transportSign_iff_of_hasSign
    (L := fun x => diagonalOperator γ B ((2 * r * (1 - x) : ℝ) : EReal) ((2 * r * x : ℝ) : EReal))
    (fun x _ => hD _ _) (continuous_diagonalOperator (by fun_prop) (by fun_prop)).continuousOn
    (MetricBundle.isOperatorClass_lineOperators F.isIdentification_translate (hσ.isInvertible y)
      (hσ.isInvertible x')) (hσ.orients y x')
    (fun x _ => hy ▸ hx' ▸ diagonalOperator_coe_mem hs _ _) (e₀ ▸ h₀) (e₁ ▸ h₁)
    (append_mem (hb'.form_mem _) (hf'.form_mem _))
    (append_mem (hc'.form_mem _) (hg'.form_mem _))).trans ?_
  refine Eq.congr_right ?_
  ring

/-- **Transport to an equation which splits.**  If the first time runs from `p` to a late one, the
sign is the product of those of the border at the beginning and of the two borders at the end. -/
theorem AreLineSigns.eventually_transportSign_split
    (hσ : AreLineSigns γ (.id ℝ V) (.id ℝ V) F.isIdentification_translate β σ) (hs : Ψ.sign = -1)
    (hR : Function.Surjective R.emb) {D : EReal → EReal → U → T}
    (hD : ∀ p q : ℝ, R.Realises (D p q) (diagonalOperator γ B p q)) {x y z : 𝓛}
    (hx : β x = B (⊤, ⊤)) (hy : β y = B (⊤, ⊥)) (hz : β z = B (⊥, ⊥)) {p : ℝ} {b c f : Border U T}
    {sb sc sf : ℤ} (hb : R.HasSign (diagonalOperator γ B ⊤ 0) (σ x y) b sb)
    (hc : R.HasSign (diagonalOperator γ B 0 ⊥) (σ y z) c sc)
    (hf : R.HasSign (diagonalOperator γ B p 0) (σ x z) f sf) (hb' : IsMovable R τ τ' b)
    (hc' : IsMovable R τ τ' c) (hf' : ∀ k, (fun u => f.Q u k) ∈ Q0) (hm : Even c.m)
    (hn : Even c.n) : ∀ᶠ r : ℝ in atTop, ∀ s, TransportSign
      (fun x => D ((p + x * (2 * r - p) : ℝ) : EReal) (0 : ℝ)) U0 T0 Q0 f
      ((c.transport (τ (-(2 * r))) (τ' (2 * r))).append (b.transport (τ 0) (τ' 0))) s ↔
        s = sf * (sc * sb) := by
  filter_upwards [hσ.eventually_hasSign_append_swap hs hR hx hy hz hb' hc' hb hc hm hn] with r h s
  have e₀ : diagonalOperator γ B ((p + 0 * (2 * r - p) : ℝ) : EReal) (0 : ℝ) =
      diagonalOperator γ B p 0 := by simp
  have e₁ : diagonalOperator γ B ((p + 1 * (2 * r - p) : ℝ) : EReal) (0 : ℝ) =
      diagonalOperator γ B ((2 * r : ℝ) : EReal) 0 := by simp
  exact Realisation.transportSign_iff_of_hasSign
    (L := fun x => diagonalOperator γ B ((p + x * (2 * r - p) : ℝ) : EReal) (0 : ℝ))
    (fun x _ => hD _ _) (continuous_diagonalOperator (by fun_prop) continuous_const).continuousOn
    (MetricBundle.isOperatorClass_lineOperators F.isIdentification_translate (hσ.isInvertible x)
      (hσ.isInvertible z)) (hσ.orients x z) (fun x _ => hx ▸ hz ▸ diagonalOperator_coe_mem hs _ _)
    (e₀ ▸ hf) (e₁ ▸ h) hf' (append_mem (hc'.form_mem _) (hb'.form_mem _))

end FurtherProofs.InstantonKnot
