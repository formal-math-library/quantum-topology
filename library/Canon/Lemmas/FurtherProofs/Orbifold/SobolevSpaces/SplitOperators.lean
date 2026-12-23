/-
Orientations of an operator over the cylinder on a bifold and of the operator which is left when a
complex linear one splits off early.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.TestBorders
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.ComplexFramings
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.DeterminantLines
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.SlidingBorders
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.WeightedPaths
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.Weights

/-!
# Operators over the cylinder on a bifold which split

The terms of an operator over a cylinder depend on two times.  If the first time runs from a fixed
one to a late one, the operator splits into an early one and a late one.  If the early one is
complex linear, its complex framings give a bijection between the orientations of the late operator
and those of the operator at the beginning.

## Main results

* `FurtherProofs.Orbifold.Official.IsSlidingFamily.existsUnique_equiv_detOrientation`: the
  bijection.
-/

open scoped ContDiff Topology
open Set Filter UniformSpace InstantonWeb
open InstantonFloer.Admissible hiding switchTime
open SingularInstanton (Border TransportSign)
open FurtherProofs.InstantonKnot (BorderFunction cylinderSymbol hessianMap_hessianMap
  inner_pairSymbol pairSymbol)
open FurtherProofs.InstantonKnot.Official

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} {b b' c c' f f' : Border (FramePairPath A) (FramePairPath A)}
  {D : EReal → EReal → FramePairPath A → FramePairPath A} {p : ℝ}

/-- Transport from the framing `f` of `D p 0` to the framings `c` of the early operator and `b` of
the late one has the sign `s`. -/
private def SplitSign (P : BifoldBundle A) (D : EReal → EReal → FramePairPath A → FramePairPath A)
    (p : ℝ) (f c b : Border (FramePairPath A) (FramePairPath A)) (s : ℤ) : Prop :=
  IsTransportSign P (fun T x => D ((p + x * (T - p) : ℝ) : EReal) (0 : ℝ)) (fun _ => f)
    (fun T => (c.transport (shift (-T)) (shift T)).append b) s

/-- Transport at one weight has the sign `s`. -/
private def SplitSignAt (P : BifoldBundle A) (D : EReal → EReal → FramePairPath A → FramePairPath A)
    (p : ℝ) (f c b : Border (FramePairPath A) (FramePairPath A)) (δ T : ℝ) (s : ℤ) : Prop :=
  TransportSign (fun x => InstantonFloer.Admissible.extend P δ
      (D ((p + x * (T - p) : ℝ) : EReal) (0 : ℝ))) (sobolevSpace P δ 1) (sobolevSpace P δ 0)
    (classForms A) (classBorder f) (classBorder ((c.transport (shift (-T)) (shift T)).append b)) s

variable [CompactSpace M] [T2Space M] [Nonempty M] {g : BifoldMetric A} {ho : A.IsOriented}
  {hA : ∀ i, Convex ℝ (A.domain i)} {B : FrameOneForm A} {hB : P.IsConnection B}
  {K : C(EReal × EReal, Completion (SmoothPair g ho hA hB) →L[ℝ]
    Completion (SmoothPair g ho hA hB))}

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

namespace IsSlidingFamily

variable (h : IsSlidingFamily g ho hA hB K D)

include h

/-- **Coherent signs** for the three limits. -/
private theorem eventually_exists_areLineSigns : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∃ (γ : Fin 3 → Completion (SmoothPair g ho hA hB) →L[ℝ] Completion (SmoothPair g ho hA hB))
      (σ : Fin 3 → Fin 3 → BorderFunction (PairJets g ho hA hB) (PairValues g ho hA)),
      AreLineSigns (Ψ := (metricFrame g ho hA).earlyEnd)
        (F := (quaternionBundle g ho hA hB).imaginaryPairs) (cylinderSymbol pairSymbol)
          (.id ℝ _) (.id ℝ _)
            (quaternionBundle g ho hA hB).imaginaryPairs.isIdentification_translate γ σ ∧
        γ 0 = K (⊤, ⊤) - δ • .id ℝ _ ∧ γ 1 = K (⊤, ⊥) - δ • .id ℝ _ ∧
          γ 2 = K (⊥, ⊥) - δ • .id ℝ _ := by
  obtain ⟨hT, k, k', hk, hk', -⟩ := h
  have : Nonempty (Bifold A) := ‹Nonempty M›
  exact (IsSlidingTerm.eventually_exists_areLineSigns hk hk'
    (quaternionBundle g ho hA hB).isParallelSymbol_imaginaryPairs inner_pairSymbol
    (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1))
    (congrArg _ (QuaternionBundle.hessian_eq_operator _).symm)
    ![(⊤, ⊤), (⊤, ⊥), (⊥, ⊥)]).mono fun δ h => ⟨_, h.choose, h.choose_spec, rfl, rfl, rfl⟩

variable [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- **The sign of the transport** at one weight. -/
private theorem eventually_exists_transportSign (p : ℝ) (hb : IsFraming P (D ⊤ 0) b)
    (hb' : IsFraming P (D ⊤ 0) b') (hc : IsFraming P (D 0 ⊥) c) (hc' : IsFraming P (D 0 ⊥) c')
    (hf : IsFraming P (D p 0) f) (hf' : IsFraming P (D p 0) f') {s₁ s₂ s₃ : ℤ}
    (h₁ : HasRelSign P (D p 0) f f' s₁) (h₂ : HasRelSign P (D 0 ⊥) c c' s₂)
    (h₃ : HasRelSign P (D ⊤ 0) b b' s₃) (hm : Even c.m) (hn : Even c.n) (hm' : Even c'.m)
    (hn' : Even c'.n) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ s s' : ℤ, s * s = 1 ∧ s * s' = s₁ * s₂ * s₃ ∧
      (∀ᶠ T : ℝ in atTop, ∀ t, SplitSignAt P D p f c b δ T t ↔ t = s) ∧
        ∀ᶠ T : ℝ in atTop, ∀ t, SplitSignAt P D p f' c' b' δ T t ↔ t = s' := by
  obtain ⟨ρ, hρ⟩ := exists_areWeightedPaths g ho hA hB
  filter_upwards [h.eventually_realises, h.eventually_exists_areLineSigns, hb.2, hb'.2, hc.2, hc'.2,
    hf.2, hf'.2, h₁, h₂, h₃] with δ h1 h2 b₁ b₂ c₁ c₂ f₁ f₂ n₁ n₂ n₃
  obtain ⟨γ, σ, hσ, hx, hy, hz⟩ := h2
  have hM {e : Border (FramePairPath A) (FramePairPath A)} (he : IsTestBorder P e) :=
    isCompactBorder_classBorder (hρ δ) he
  obtain ⟨s, s', h3, h4, h5, h6⟩ := AreLineSigns.exists_transportSign_split hσ (hρ δ)
    (fun u => (congrArg Submodule.Quotient.mk (funext fun t => congrArg _ (sub_zero t))).trans
      (Quotient.out_eq u)) (D := fun p q => InstantonFloer.Admissible.extend P δ (D p q))
    (fun p q => (h1 p q).1) (fun p q => (h1 p q).2) hx hy hz b₁ b₂ c₁ c₂ f₁ f₂ (by
      simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq]
      exact ⟨hM hb.1, hM hb'.1, hM hc.1, hM hc'.1⟩) hm hn hm' hn'
  have e {b c : Border (FramePairPath A) (FramePairPath A)} (hc : IsTestBorder P c) (T : ℝ) :
      classBorder ((c.transport (shift (-T)) (shift T)).append b) =
        ((classBorder c).transport (mapClass (shift (-T))) (mapClass (shift T))).append
          (classBorder b) := by
    have h7 := classBorder_transport_shift hc (-T)
    rw [neg_neg] at h7
    rw [InstantonFloer.Admissible.classBorder_append, h7]
  refine ⟨s, s', h3, h4.trans (congrArg₂ (· * ·) (congrArg₂ (· * ·) n₁ n₂) n₃),
    h5.mono fun T h => ?_, h6.mono fun T h => ?_⟩
  · unfold SplitSignAt
    rw [e hc.1]
    exact h
  · unfold SplitSignAt
    rw [e hc'.1]
    exact h

/-- **Two transports** differ by the relative signs of their framings. -/
private theorem splitSign_mul (hb : IsFraming P (D ⊤ 0) b)
    (hb' : IsFraming P (D ⊤ 0) b') (hc : IsFraming P (D 0 ⊥) c) (hc' : IsFraming P (D 0 ⊥) c')
    (hf : IsFraming P (D p 0) f) (hf' : IsFraming P (D p 0) f') {s₁ s₂ s₃ : ℤ}
    (h₁ : HasRelSign P (D p 0) f f' s₁) (h₂ : HasRelSign P (D 0 ⊥) c c' s₂)
    (h₃ : HasRelSign P (D ⊤ 0) b b' s₃) (hm : Even c.m) (hn : Even c.n) (hm' : Even c'.m)
    (hn' : Even c'.n) {s s' : ℤ} (hs : SplitSign P D p f c b s)
    (hs' : SplitSign P D p f' c' b' s') : s * s' = s₁ * s₂ * s₃ := by
  obtain ⟨δ, ⟨t, t', -, h4, h5, h6⟩, hs, hs'⟩ := ((h.eventually_exists_transportSign p hb hb' hc hc'
    hf hf' h₁ h₂ h₃ hm hn hm' hn').and (hs.and hs')).exists
  obtain ⟨T, ⟨h5, h6⟩, hs, hs'⟩ := ((h5.and h6).and (hs.and hs')).exists
  rw [(h5 s).1 hs, (h6 s').1 hs', h4]

/-- **Transport to an operator which splits** has a sign. -/
private theorem exists_splitSign (hb : IsFraming P (D ⊤ 0) b)
    (hc : IsFraming P (D 0 ⊥) c) (hf : IsFraming P (D p 0) f) (hm : Even c.m) (hn : Even c.n) :
    ∃ s : ℤ, IsUnit s ∧ SplitSign P D p f c b s := by
  have h1 := h.eventually_exists_transportSign p hb hb hc hc hf hf
    (hf.hasRelSign_self (h.eventually_isLinearOn p 0)) (hc.hasRelSign_self
      (h.eventually_isLinearOn 0 ⊥)) (hb.hasRelSign_self (h.eventually_isLinearOn ⊤ 0)) hm hn hm hn
  let Q (s : ℤ) (δ : ℝ) : Prop := ∀ᶠ T : ℝ in atTop, SplitSignAt P D p f c b δ T s
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Q 1 δ ∨ Q (-1) δ := h1.mono fun δ ⟨s, _, h3, _, h4, _⟩ => by
    have h5 : Q s δ := h4.mono fun T hT => (hT s).2 rfl
    obtain rfl | rfl := Int.isUnit_iff.1 (.of_mul_eq_one s h3)
    exacts [.inl h5, .inr h5]
  have h3 {s : ℤ} (hs : ∃ᶠ δ in 𝓝[>] (0 : ℝ), Q s δ) := h.isTransportSign_of_frequently
    (p := fun T x => p + x * (T - p)) (q := fun _ _ => 0) (fun T => by fun_prop)
    (fun T => continuous_const) (fun _ => hf.1)
    (fun T => isTestBorder_append (by simpa using isTestBorder_transport_shift hc.1 (-T)) hb.1) hs
  obtain h4 | h4 := frequently_or_distrib.1 h2.frequently
  exacts [⟨1, isUnit_one, h3 h4⟩, ⟨-1, isUnit_one.neg, h3 h4⟩]

variable (ξ : UnitField g) (hD : ∀ u ∈ weightedSections P,
  D 0 ⊥ (fun t => ξ.pairI (u t)) = fun t => ξ.pairI (D 0 ⊥ u t))

include hD

/-- **Complex framings** of the early operator compare the framings of the other two. -/
private theorem splitSign_iff (hc : IsComplexFraming P (D 0 ⊥) (fun u t => ξ.pairI (u t)) c)
    (hc' : IsComplexFraming P (D 0 ⊥) (fun u t => ξ.pairI (u t)) c') (hf : IsFraming P (D p 0) f)
    (hf' : IsFraming P (D p 0) f') (hb : IsFraming P (D ⊤ 0) b) (hb' : IsFraming P (D ⊤ 0) b')
    {s s' t t' : ℤ} (h₁ : HasRelSign P (D p 0) f f' s) (h₂ : HasRelSign P (D ⊤ 0) b b' s')
    (ht : IsUnit t) (hs : SplitSign P D p f c b t) :
    SplitSign P D p f' c' b' t' ↔ t' = t * (s * s') := by
  obtain ⟨h1, hm, hn⟩ := hc.isFraming
  obtain ⟨h2, hm', hn'⟩ := hc'.isFraming
  have h3 {r} (hr : SplitSign P D p f' c' b' r) : r = t * (s * s') := by
    linear_combination t * h.splitSign_mul hb hb' h1 h2 hf hf' h₁
      (h.hasRelSign_of_isComplexFraming ξ hD hc hc') h₂ hm hn hm' hn' hs hr -
        r * Int.isUnit_mul_self ht
  obtain ⟨r, -, h4⟩ := h.exists_splitSign hb' h2 hf' hm' hn'
  exact ⟨h3, fun e => (h3 h4).trans e.symm ▸ h4⟩

/-- **Orientations of an operator which splits.**  If the early operator is complex linear, its
complex framings give exactly one bijection between the orientations of the late operator and those
of the operator itself. -/
theorem existsUnique_equiv_detOrientation (p : ℝ) :
    ∃! e : DetOrientation P (D ⊤ 0) ≃ DetOrientation P (D p 0), ∀ o b f c, o.IsGivenBy b →
      IsFraming P (D p 0) f → IsComplexFraming P (D 0 ⊥) (fun u t => ξ.pairI (u t)) c →
        ((e o).IsGivenBy f ↔ IsTransportSign P
          (fun T x => D ((p + x * (T - p) : ℝ) : EReal) (0 : ℝ)) (fun _ => f)
          (fun T => (c.transport (shift (-T)) (shift T)).append b) 1) := by
  obtain ⟨c₀, hc₀⟩ := h.exists_isComplexFraming ξ hD
  have L₁ := h.eventually_isLinearOn p 0
  have L₂ := h.eventually_isLinearOn ⊤ 0
  have key (o : DetOrientation P (D ⊤ 0)) : ∃ o' : DetOrientation P (D p 0), ∀ b f c,
      o.IsGivenBy b → IsFraming P (D p 0) f → IsComplexFraming P (D 0 ⊥) (fun u t => ξ.pairI (u t))
        c → (o'.IsGivenBy f ↔ SplitSign P D p f c b 1) := by
    obtain ⟨b, hb⟩ := o.exists_isGivenBy
    obtain ⟨f, hf, h1⟩ : ∃ f, IsFraming P (D p 0) f ∧ SplitSign P D p f c₀ b 1 := by
      obtain ⟨f, hf⟩ := h.exists_isFraming p 0
      obtain ⟨h1, hm, hn⟩ := hc₀.isFraming
      obtain ⟨s, hs, h2⟩ := h.exists_splitSign hb.1 h1 hf hm hn
      obtain rfl | rfl := Int.isUnit_iff.1 hs
      · exact ⟨f, hf, h2⟩
      · obtain ⟨f', hf', h3⟩ := hf.exists_hasRelSign_neg L₁
        exact ⟨f', hf', (h.splitSign_iff ξ hD hc₀ hc₀ hf hf' hb.1 hb.1 (h3.symm L₁)
          (hb.1.hasRelSign_self L₂) hs h2).2 rfl⟩
    refine ⟨Quot.mk _ ⟨f, hf⟩, fun b' f' c hb' hf' hc => ?_⟩
    have h2 := ((DetOrientation.isGivenBy_iff L₂ hb).1 hb').2
    have h3 {s} (hs : HasRelSign P (D p 0) f f' s) : SplitSign P D p f' c b' 1 ↔ s = 1 := by
      simpa [eq_comm] using
        h.splitSign_iff ξ hD hc₀ hc hf hf' hb.1 hb'.1 hs h2 isUnit_one h1 (t' := 1)
    obtain ⟨s, -, h4⟩ := h.exists_hasRelSign p 0 hf hf'
    exact (DetOrientation.isGivenBy_iff L₁ ⟨hf, rfl⟩).trans
      ⟨fun h5 => (h3 h5.2).2 rfl, fun h5 => ⟨hf', (h3 h4).1 h5 ▸ h4⟩⟩
  choose F hF using key
  have hi : Function.Injective F := fun o o' e => by
    obtain ⟨b, hb⟩ := o.exists_isGivenBy
    obtain ⟨b', hb'⟩ := o'.exists_isGivenBy
    obtain ⟨f, hf⟩ := (F o).exists_isGivenBy
    obtain ⟨s, -, h1⟩ := h.exists_hasRelSign ⊤ 0 hb.1 hb'.1
    have h2 := (h.splitSign_iff ξ hD hc₀ hc₀ hf.1 hf.1 hb.1 hb'.1 (hf.1.hasRelSign_self L₁) h1
      isUnit_one ((hF o b f c₀ hb hf.1 hc₀).1 hf)).1 ((hF o' b' f c₀ hb' hf.1 hc₀).1 (e ▸ hf))
    rw [one_mul, one_mul] at h2
    exact ((DetOrientation.isGivenBy_iff L₂ hb).2 ⟨hb'.1, h2 ▸ h1⟩).eq hb'
  have h2 := h.card_detOrientation p 0
  have : Finite (DetOrientation P (D p 0)) := Nat.finite_of_card_ne_zero (h2 ▸ two_ne_zero)
  refine ⟨.ofBijective F ((Nat.bijective_iff_injective_and_card F).2
    ⟨hi, (h.card_detOrientation ⊤ 0).trans h2.symm⟩), hF, fun e he => Equiv.ext fun o => ?_⟩
  obtain ⟨b, hb⟩ := o.exists_isGivenBy
  obtain ⟨f, hf⟩ := (e o).exists_isGivenBy
  exact hf.eq ((hF o b f c₀ hb hf.1 hc₀).2 ((he o b f c₀ hb hf.1 hc₀).1 hf))

end IsSlidingFamily

end FurtherProofs.Orbifold.Official
