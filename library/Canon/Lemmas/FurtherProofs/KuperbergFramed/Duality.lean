/-
Framed Heegaard diagrams with the two handlebodies exchanged.
-/
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.Hennings.SignOrder.Exchange
import Canon.Lemmas.Kuperberg.TwistInvariance
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Lemmas.FurtherProofs.KuperbergFramed.HalfTurnFan
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseScalar

/-!
# The exchange of the two handlebodies

In a Heegaard diagram the two handlebodies play the same role. A framed diagram `(α, β)` becomes one
on the exchanged splitting with the circles `(β, α)`, when the frame makes a half turn about its
first vector. Rotations change their sign, twists stay, and Kuperberg's scalar is the one of the
dual Hopf object in the opposite category. So a move of the lower circles follows from the same move
of the upper circles.

## Main results

* `isReadingElement_op_iff`: the scalar of the exchanged diagram for the dual Hopf object.
* `isPresentedIn_exchange`: a frame field presented by a diagram, turned by a half turn, is
  presented by the exchanged diagram.
* `HasLooseFan.exchange`: a fan up to homotopy, for the other side.
* `isLooseElement_op_iff`: the scalar of a framing presented up to homotopy by the exchanged
  diagram.
* `framingHomotopic_turnFrame`: the half turn does not change the framing up to homotopy.
-/

open CategoryTheory MonoidalCategory Kuperberg Set Filter IsPresentedFraming AdditionalLemmas.Hennings
open AdditionalLemmas.SignOrder (pairSign_swap)
open Supplements.TypedSystem (opSystem)
open Opposite (op)
open scoped Manifold ContDiff Real Topology

universe v u

namespace FurtherProofs.KuperbergFramed

section Reading

variable {g : ℕ} {S X : Type*} {α β : Fin g → Circle → S} {θl θu : Fin g → ℝ}
  {ϑl ψl ϑu ψu : Fin g → ℝ → ℝ} {lower upper : Fin g → List X} {n t : X → ℤ}

/-- The lists and labels of the crossings when the two families of circles change places. -/
theorem IsReading.exchange (h : IsReading α β ϑl ψl ϑu ψu lower upper n t) :
    IsReading β α (fun j s => -ϑu j s) ψu (fun i s => -ϑl i s) ψl upper lower n (-t) := by
  obtain ⟨i, j, s, u, h1, h2, h3, h4, h5⟩ := h
  refine ⟨j, i, u, s, fun x => ?_, fun x y hxy => h2 x y ?_, fun j₀ i₀ w z hzw => ?_, h5, h4⟩
  · obtain ⟨h6, h7, h8, h9, h10, h11⟩ := h1 x
    refine ⟨h7, h6, h8.symm, by linarith, by linarith, ?_⟩
    rw [Pi.neg_apply, Int.cast_neg, h11]
    ring
  · rw [(h1 x).2.2.1, (h1 y).2.2.1, hxy]
  · obtain ⟨x, hx⟩ := h3 i₀ j₀ z w hzw.symm
    exact ⟨x, by rw [← (h1 x).2.2.1, hx, hzw]⟩

/-- Every crossing stands only once in the lists of the lower circles. -/
theorem IsReading.nodup (h : IsReading α β ϑl ψl ϑu ψu lower upper n t) :
    (List.ofFn lower).flatten.Nodup := by
  obtain ⟨i, j, s, u, -, -, -, h4, -⟩ := h
  refine List.nodup_flatten.2 ⟨List.forall_mem_ofFn_iff.2 fun i₀ =>
    (h4 i₀).1.imp fun hxy => ne_of_apply_ne s hxy.ne, List.pairwise_ofFn.2 fun i₀ i₁ h01 x hx hx' =>
      h01.ne (((h4 i₀).2 x).1 hx ▸ ((h4 i₁).2 x).1 hx')⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L} {w : End (𝟙_ C)}

attribute [local instance] opHopfObj

/-- The scalar read from the circles for the dual Hopf object. -/
theorem isReadingElement_op_iff :
    IsReadingElement (opSystem P) β α (fun j => -θu j) (fun j s => -ϑu j s) ψu (fun i => -θl i)
      (fun i s => -ϑl i s) ψl (opEnd w) ↔
      IsReadingElement P α β θl ϑl ψl θu ϑu ψu w := by
  have key {c : ℕ} {lower upper : Fin g → List (Fin c)} {n t : Fin c → ℤ} {el mu : Fin g → ℤ}
      (h : (List.ofFn lower).flatten.Nodup) : opEnd w =
        contraction (opSystem P) (List.ofFn fun j => (mu j, upper j))
          (List.ofFn fun i => (el i, lower i)) (fun x => n x + 1) (-t) ↔
      w = contraction P (List.ofFn fun i => (el i, lower i)) (List.ofFn fun j => (mu j, upper j))
        (fun x => n x + 1) t := by
    have h' := AdditionalLemmas.Hennings.contraction_op P (List.ofFn fun i => (el i, lower i))
      (List.ofFn fun j => (mu j, upper j)) (fun x => n x + 1) t
      (by rwa [List.flatMap_def, List.map_ofFn])
    exact (Eq.congr_right h').trans opEnd_inj
  constructor
  · rintro ⟨c, upper, lower, n, t, hr, mu, el, hmu, hel, hw⟩
    have hr' := hr.exchange
    simp only [neg_neg] at hr'
    exact ⟨c, lower, upper, n, -t, hr', el, mu, fun i => (hel i).trans (neg_neg _), hmu,
      (key hr'.nodup).1 (by rwa [neg_neg])⟩
  · rintro ⟨c, lower, upper, n, t, hr, el, mu, hel, hmu, hw⟩
    exact ⟨c, upper, lower, n, -t, hr.exchange, mu, el, hmu,
      fun i => (hel i).trans (neg_neg _).symm, (key hr.nodup).2 hw⟩

end Reading

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}

/-- The half turn does not change a framing up to homotopy. -/
theorem framingHomotopic_turnFrame (hF : Manifold.IsFraming o F) :
    Manifold.FramingHomotopic o F (turnFrame F) :=
  framingHomotopic_twistFrame hF continuous_const

variable {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M}

section Value

variable [T2Space M] {h : M → ℝ} {θl θu : Fin g → ℝ} {ϑl ψl ϑu ψu : Fin g → ℝ → ℝ}

/-- A framed diagram whose handlebodies change places. -/
theorem IsCombed.exchange (hc : IsCombed o F H₁ H₂ α β h θl ϑl ψl θu ϑu ψu) :
    IsCombed o (turnFrame F) H₂ H₁ β α (fun p => -h p) (fun j => -θu j) (fun j s => -ϑu j s) ψu
      (fun i => -θl i) (fun i s => -ϑl i s) ψl where
  isFraming := isFraming_twistFrame hc.isFraming continuous_const
  isHeegaardDiagram := hc.isHeegaardDiagram.symm
  contMDiff := hc.contMDiff.neg
  eq_lower := by simpa using hc.eq_upper
  eq_upper := by simpa using hc.eq_lower
  regular p hp := by
    obtain ⟨i, hi⟩ := hc.regular p (neg_eq_zero.1 hp)
    refine ⟨i, ?_⟩
    rw [frameGradient_turnFrame]
    fin_cases i <;> simpa using hi
  lower j := by
    obtain ⟨ψ₀, hψ₀, hj⟩ := hc.upper j
    exact ⟨ψ₀, hψ₀, isLowerCircle_turnFrame hj⟩
  upper i := by
    obtain ⟨ψ₀, hψ₀, hi⟩ := hc.lower i
    exact ⟨ψ₀, hψ₀, isUpperCircle_turnFrame hi⟩

end Value

/-- The model combing is symmetric. -/
theorem modelCombing_halfTurn (v : EuclideanSpace ℝ (Fin 3)) :
    modelCombing (halfTurn v) = halfTurn (modelCombing v) := by
  rw [halfTurn_apply, halfTurn_apply, modelCombing, modelCombing]
  ext i
  fin_cases i <;> simp <;> ring

omit [IsManifold I ∞ M] in
/-- The first vector of a frame field has the form of the model in both charts. -/
theorem exists_smul_modelCombing_turnFrame {v : EuclideanSpace ℝ (Fin 3)}
    (h : ∃ c : ℝ, 0 < c ∧ F (χ (halfTurn v)) (EuclideanSpace.single 0 1) =
      c • mfderiv (𝓡 3) I χ (halfTurn v) (modelCombing (halfTurn v))) :
    ∃ c : ℝ, 0 < c ∧ turnFrame F ((χ ∘ halfTurn) v) (EuclideanSpace.single 0 1) =
      c • mfderiv (𝓡 3) I (χ ∘ halfTurn) v (modelCombing v) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, ?_⟩
  rw [mfderiv_comp_halfTurn, ← modelCombing_halfTurn, turnFrame_apply, halfTurn_single_zero]
  exact h

/-- The chart around the singular point, for the fans of the two sides. -/
theorem comp_halfTurn_add {M : Type*} (χ : EuclideanSpace ℝ (Fin 3) → M) (r : ℝ) :
    (fun q => χ (!₂[0, r, 0] + q)) ∘ halfTurn =
      fun q => (χ ∘ halfTurn) (!₂[0, -r, 0] + q) := by
  funext q
  refine congrArg χ ?_
  rw [map_add]
  congr 1
  simp [halfTurn_apply]

/-- **A presented frame field, turned by a half turn, is presented by the exchanged diagram.** -/
theorem isPresentedIn_exchange (h : IsPresentedIn o F H₁ H₂ α β χ) :
    IsPresentedIn o (turnFrame F) H₂ H₁ β α (χ ∘ halfTurn) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨Θ, hΘ⟩, ⟨Θ', hΘ'⟩⟩ := h
  refine ⟨h1.comp contMDiff_halfTurn, h2.comp halfTurn.injective, preserves_comp_halfTurn h1 h3,
    fun v => ?_, fun v hv i z => (h5 _ (by rwa [halfTurn.norm_map]) i z).symm,
    fun v hv => exists_smul_modelCombing_turnFrame (h6 _ (by rwa [halfTurn.norm_map])),
    ⟨Θ' ∘ halfTurn, ?_⟩, ⟨Θ ∘ halfTurn, ?_⟩⟩
  · simpa using (h4 (halfTurn v)).symm
  · have := isFan_turnFrame hΘ'
    rwa [neg_neg, comp_halfTurn_add, neg_neg] at this
  · have := isFan_turnFrame hΘ
    rwa [comp_halfTurn_add] at this

variable {h : M → ℝ} {σ δ : ℝ} {γ : Fin g → Circle → M}
  {G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}

omit [IsManifold I ∞ M] in
/-- The form of the first vector on one side of the surface, with the two sides exchanged. -/
theorem IsSidePinned.exchange (hF : IsSidePinned h σ γ χ δ F) :
    IsSidePinned (fun p => -h p) (-σ) γ (χ ∘ halfTurn) δ (turnFrame F) := by
  have hpos : ∀ p, -σ * frameGradient (turnFrame F) (fun q => -h q) p 0 =
      σ * frameGradient F h p 0 := fun p => by
    rw [frameGradient_turnFrame]
    exact neg_mul_neg _ _
  have hball : ∀ v, v ∈ startBall (-σ) ↔ halfTurn v ∈ startBall σ := fun v => by
    have h1 : halfTurn !₂[0, -σ / 2, 0] = !₂[0, σ / 2, 0] := by
      ext i
      fin_cases i <;> simp [neg_div]
    rw [startBall, startBall, Metric.mem_closedBall, Metric.mem_closedBall, ← h1, halfTurn.dist_map]
  refine ⟨fun j => ?_, fun j τ hτ => ?_, fun v hv => exists_smul_modelCombing_turnFrame
    (hF.model _ ((hball v).1 hv)), fun v hv hv2 i hi => ?_, fun p hp hz hp0 => ?_⟩
  · rw [isCombingZero_turnFrame, hpos]
    exact hF.zero j
  · rw [frameVelocity_turnFrame, frameVelocity_turnFrame, halfTurn_apply_zero, halfTurn_apply_zero]
    exact hF.leaves j τ hτ
  · let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (F (χ (halfTurn v))).symm.toLinearMap ∘ₗ (mfderiv (𝓡 3) I χ (halfTurn v)).toLinearMap
    have h1 : inner ℝ (L (EuclideanSpace.single 2 1)) (L (EuclideanSpace.single i 1)) = 0 :=
      hF.vertical _ ((hball v).1 hv) (by simp [hv2]) i hi
    rw [turnFrame_symm_mfderiv χ rfl, turnFrame_symm_mfderiv χ rfl, halfTurn.inner_map_map,
      halfTurn_single_two]
    change inner ℝ (L (-EuclideanSpace.single 2 1)) (L (halfTurn (EuclideanSpace.single i 1))) = 0
    have h2 : halfTurn (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.single i 1 ∨
        halfTurn (EuclideanSpace.single i (1 : ℝ)) = -EuclideanSpace.single i 1 := by
      fin_cases i
      exacts [.inl (halfTurn_single_zero 1), .inr (halfTurn_single_one 1), absurd rfl hi]
    rcases h2 with h2 | h2 <;> simp [h2, h1]
  · rw [isCombingZero_turnFrame] at hz
    rw [hpos] at hp0
    refine (hF.mem p (neg_eq_zero.1 hp) hz hp0).imp_right ?_
    rintro ⟨v, hv, rfl⟩
    exact ⟨halfTurn v, (hball _).2 (by rwa [halfTurn_halfTurn]), congrArg χ (halfTurn_halfTurn v)⟩

/-- A path of framings on one side of the surface, with the two sides exchanged. -/
theorem IsSideHomotopic.exchange (hFG : IsSideHomotopic o h σ γ χ F G) :
    IsSideHomotopic o (fun p => -h p) (-σ) γ (χ ∘ halfTurn) (turnFrame F) (turnFrame G) := by
  obtain ⟨δ, hδ, K, hK, rfl, rfl, hp⟩ := hFG
  exact ⟨δ, hδ, fun t => turnFrame (K t), hK.comp (continuous_fst.prodMk
    (halfTurn.continuous.comp continuous_snd)), rfl, rfl,
    fun t => ⟨isFraming_twistFrame (hp t).1 continuous_const, (hp t).2.exchange⟩⟩

/-- **A fan up to homotopy, with the two sides exchanged.** -/
theorem HasLooseFan.exchange (hF : HasLooseFan o h σ γ χ F) :
    HasLooseFan o (fun p => -h p) (-σ) γ (χ ∘ halfTurn) (turnFrame F) := by
  obtain ⟨G, Θ, hFG, hΘ⟩ := hF
  refine ⟨turnFrame G, Θ ∘ halfTurn, hFG.exchange, ?_⟩
  have := isFan_turnFrame hΘ
  simp only [neg_mul_neg, neg_div]
  rwa [comp_halfTurn_add] at this

/-- A loosely presented framing, with the two sides exchanged. -/
theorem IsLooselyPresented.exchange (hF : IsLooselyPresented o F h α β χ) :
    IsLooselyPresented o (turnFrame F) (fun p => -h p) β α (χ ∘ halfTurn) where
  chart := isSurfaceChart_comp_halfTurn hF.chart
  off v hv i z := (hF.off _ (by rwa [halfTurn.norm_map]) i z).symm
  lower := hF.upper.exchange
  upper := neg_neg (1 : ℝ) ▸ hF.lower.exchange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L} {w : End (𝟙_ C)}

attribute [local instance] opHopfObj

/-- **The scalar of a loosely presented framing, with the two sides exchanged**, for the dual Hopf
object. -/
theorem isLooseElement_op_iff {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ}
    {α β : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M} :
    IsLooseElement (opSystem P) o (turnFrame F) (fun p => -h p) β α (χ ∘ halfTurn)
      (opEnd w) ↔ IsLooseElement P o F h α β χ w := by
  have h1 : {p | 0 ≤ -h p} = {p | h p ≤ 0} := by simp only [neg_nonneg]
  have h2 : {p | -h p ≤ 0} = {p | 0 ≤ h p} := by simp only [neg_nonpos]
  have hs : signScalar (op L) (pairSign o {p | -h p ≤ 0} {p | 0 ≤ -h p} β α) * opEnd w =
      opEnd (signScalar L (pairSign o {p | h p ≤ 0} {p | 0 ≤ h p} α β) * w) := by
    rw [h1, h2, pairSign_swap, signScalar_op P, opEnd_mul]
  constructor
  · rintro ⟨hF, θu, ϑu, ψu, θl, ϑl, ψl, hc, hz⟩
    have hF' := hF.exchange
    have hc' := hc.exchange
    simp only [turnFrame_turnFrame, neg_neg, neg_nonpos, neg_nonneg, Function.comp_assoc] at hF' hc'
    have hχ : χ ∘ halfTurn ∘ halfTurn = χ := funext fun v => congrArg χ (halfTurn_halfTurn v)
    rw [hs] at hz
    refine ⟨hχ ▸ hF', _, _, _, _, _, _, hc', isReadingElement_op_iff.1 ?_⟩
    simpa only [neg_neg] using hz
  · rintro ⟨hF, θl, ϑl, ψl, θu, ϑu, ψu, hc, hz⟩
    refine ⟨hF.exchange, _, _, _, _, _, _, ?_, hs ▸ isReadingElement_op_iff.2 hz⟩
    simpa only [neg_nonpos, neg_nonneg] using hc.exchange

end FurtherProofs.KuperbergFramed
