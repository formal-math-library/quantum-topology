/-
Transported signs of equations over a cylinder which are switched at two times.
-/
import Canon.Lemmas.InstantonFloer.JoinedBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SwitchedBorders
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CoherentLines
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.DiagonalOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineMoved
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.Moved
import Canon.Lemmas.FurtherProofs.SingularSigns.Borders

/-!
# Signs of switched equations

The terms of a family of equations over a cylinder change at two times, and these change places.  At
both ends of the family the equation is glued from two others.  So transport along the family
compares the borders of four equations.

## Main result

* `FurtherProofs.Orbifold.AreLineSigns.eventually_transportSign_iff_of_realises`
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace
open FloerAnalysis.Orientation (Realisation)
open SingularInstanton (Border TransportSign)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction IsOperatorClass Orients append_form_mem continuous_diagonal
  corner exists_scaled isInvertible_movedBy movedBy sign_movedBy_movedBy tendsto_coe_add_atBot
  tendsto_coe_add_atTop)

section Moved

variable {X W E : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {U₀ T₀ : Submodule ℝ X} {Q₀ : Set (X → ℝ)} {R : Realisation U₀ T₀ Q₀ W E} {𝒟 : Set (W →L[ℝ] E)}
  {σ : BorderFunction W E} {a : W ≃ₗᵢ[ℝ] W} {b : E ≃ₗᵢ[ℝ] E} {K : W →L[ℝ] E} {m n : ℕ}
  {ψ ψ' : Fin m → X} {Q Q' : X → Fin n → ℝ} {A : Matrix (Fin n) (Fin m) ℝ} {s : ℤ} {r : ℝ}

/-- **To move a border twice** does not change its sign. -/
private theorem hasSign_movedBy (h𝒟 : IsOperatorClass 𝒟) (hσ : Orients 𝒟 σ)
    (hab : ∀ K ∈ 𝒟, (b : E →L[ℝ] E) ∘L K ∘L (a : W →L[ℝ] W) ∈ 𝒟) (hK : K ∈ 𝒟) (hr : 0 < r)
    (hψ : ∀ j, ∃ (h : ψ' j ∈ T₀) (h' : ψ j ∈ T₀),
      R.tgt ⟨ψ' j, h⟩ = r • b (b (R.tgt ⟨ψ j, h'⟩)))
    (hQ : ∀ u : U₀, ∃ v : U₀, a (a (R.emb u)) = r • R.emb v ∧ Q' u = Q v)
    (h : R.HasSign K σ ⟨m, n, ψ, Q, A⟩ s) :
    R.HasSign ((b : E →L[ℝ] E) ∘L ((b : E →L[ℝ] E) ∘L K ∘L (a : W →L[ℝ] W)) ∘L (a : W →L[ℝ] W)) σ
      ⟨m, n, ψ', Q', A⟩ s := by
  obtain ⟨S, hS, hi, rfl⟩ := h
  change W × (Fin m → ℝ) →L[ℝ] E × (Fin n → ℝ) at S
  have h1 (x : W) (y : Fin m → ℝ) : (S (x, y)).1 = K x + ∑ j, y j • R.tgt ⟨ψ j, hS.mem j⟩ :=
    hS.fst_eq x y
  have h2 (u : U₀) (y : Fin m → ℝ) : (S (R.emb u, y)).2 = Q u + A.mulVec y := hS.snd_eq u y
  have m0 : corner S ∈ 𝒟 := hS.corner_eq.symm ▸ hK
  have m1 : corner (movedBy a b S) ∈ 𝒟 := hab _ m0
  have m2 : corner (movedBy a b (movedBy a b S)) ∈ 𝒟 := hab _ m1
  have i2 := isInvertible_movedBy (a := a) (b := b) (isInvertible_movedBy (a := a) (b := b) hi)
  obtain ⟨S', hS', hs, h'⟩ := exists_scaled i2 (a := fun _ => r) (fun _ => hr) (b := fun _ => r⁻¹)
    fun _ => inv_pos.2 hr
  have h3 (x : W) (y : Fin m → ℝ) : (S' (x, y)).1 =
      b (b (K (a (a x)))) + ∑ j, y j • R.tgt ⟨ψ' j, (hψ j).1⟩ := by
    have h4 : (S' (x, y)).1 = b (b (S (a (a x), (fun _ => r) * y)).1) := congrArg Prod.fst (h' x y)
    rw [h4, h1]
    simp only [map_add, map_sum, map_smul]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
    obtain ⟨_, _, h5⟩ := hψ j
    rw [h5, Pi.mul_apply, mul_comm, mul_smul]
  have h4 (u : U₀) (y : Fin m → ℝ) : (S' (R.emb u, y)).2 = Q' u + A.mulVec y := by
    obtain ⟨v, hv, hQv⟩ := hQ u
    have h5 : (S' (R.emb u, y)).2 = r⁻¹ • (S (a (a (R.emb u)), r • y)).2 :=
      congrArg Prod.snd (h' (R.emb u) y)
    rw [h5, hv, ← Prod.smul_mk, map_smul, Prod.smul_snd, inv_smul_smul₀ hr.ne', h2, hQv]
  have hext : R.IsExtension ((b : E →L[ℝ] E) ∘L ((b : E →L[ℝ] E) ∘L K ∘L (a : W →L[ℝ] W)) ∘L
      (a : W →L[ℝ] W)) ⟨m, n, ψ', Q', A⟩ S' := ⟨fun j => (hψ j).1, h3, h4⟩
  refine ⟨S', hext, hS', ?_⟩
  rw [hσ.eq_mul_sign m2 (hext.corner_eq.symm ▸ hab _ (hab _ hK)) i2 hS', hs, mul_one,
    hσ.eq_mul_sign m0 m2 hi i2, sign_movedBy_movedBy hi (h𝒟.sub_mem m0 m1) (h𝒟.sub_mem m1 m2),
    mul_one]

end Moved

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle Ψ.frame V} {𝓛 : Type*} {γ : Fin (n + 1) → V →L[ℝ] V}
  {B : C(EReal × EReal, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))}
  {β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {σ : 𝓛 → 𝓛 → BorderFunction F.cylinder.jets (Lp V 2 Ψ.frame.cylinder.volume)}
  {X : Type*} [AddCommGroup X] [Module ℝ X] {U₀ T₀ : Submodule ℝ X} {Q₀ : Set (X → ℝ)}
  {R : Realisation U₀ T₀ Q₀ F.cylinder.jets (Lp V 2 Ψ.frame.cylinder.volume)}
  {p : X → ℝ → Completion (SmoothSection F)} {τ : ℝ → X → X} {ε : ℝ} {D : ℝ → ℝ → X → X}

/-- The slices of a function which is moved in time. -/
private theorem sliceEquiv_moveLp (c : ℝ) (f : Lp V 2 Ψ.frame.cylinder.volume) :
    F.sliceEquiv (Ψ.moveLp V c f) =ᵐ[volume] fun t => F.sliceEquiv f (t + c) := by
  have h1 := Ψ.frame.isIdentification_translate c
  have h2 := MetricBundle.coeFn_sliceEquiv_cutLp (h1.isSharedCutoff rfl rfl)
    (F.isIdentification_translate c) (c := c) (θ := fun _ => 1) (fun _ _ => rfl) continuous_const
    (fun _ => abs_one.le) (fun _ => rfl) f
  rw [h1.cutLp_isSharedCutoff rfl rfl] at h2
  exact h2.trans (.of_forall fun _ => one_smul _ _)

open MetricFrame.End (moveJets) in
/-- Diagonal operators which are moved in time by the half of `t` two times. -/
private theorem moveLp_symm_comp_diagonalOperator (a b t : ℝ) :
    ((Ψ.moveLp V (t / 2)).symm : _ →L[ℝ] Lp V 2 Ψ.frame.cylinder.volume) ∘L
      (((Ψ.moveLp V (t / 2)).symm : _ →L[ℝ] Lp V 2 Ψ.frame.cylinder.volume) ∘L
        diagonalOperator γ B a b ∘L
          (moveJets F.isIdentification_translate (t / 2) : _ →L[ℝ] F.cylinder.jets)) ∘L
            (moveJets F.isIdentification_translate (t / 2) : _ →L[ℝ] F.cylinder.jets) =
      diagonalOperator γ B (a - t : ℝ) (b - t : ℝ) := by
  unfold diagonalOperator
  rw [MetricBundle.moveLp_symm_comp_lineOperator, MetricBundle.moveLp_symm_comp_lineOperator]
  have h1 (x c : ℝ) : ((x + -(t / 2) + -(t / 2) : ℝ) : EReal) + c = x + (c - t : ℝ) := by
    norm_cast
    ring
  exact congrArg _ (BoundedContinuousFunction.ext fun x =>
    congrArg B (Prod.ext (h1 x a) (h1 x b)))

namespace AreWeightedPaths

/-- Sections which are moved in time are multiplied by a positive factor. -/
private theorem moveLp_tgt (hp : AreWeightedPaths R p τ ε) {f g : T₀} {c : ℝ}
    (h : p g =ᵐ[volume] fun t => p f (t + c)) :
    Ψ.moveLp V c (R.tgt f) = Real.exp (ε * c) • R.tgt g := by
  refine F.sliceEquiv.injective (Lp.ext ?_)
  rw [map_smul]
  filter_upwards [sliceEquiv_moveLp c (R.tgt f),
    (measurePreserving_add_right volume c).quasiMeasurePreserving.ae (hp.sliceEquiv_tgt f),
    hp.sliceEquiv_tgt g, h, Lp.coeFn_smul (Real.exp (ε * c)) (F.sliceEquiv (R.tgt g))]
    with t h1 h2 h3 h4 h5
  rw [h1, h2, h5, Pi.smul_apply, h3, h4, smul_smul, ← Real.exp_add, mul_add, add_comm]

/-- Sections are moved twice. -/
private theorem move_move (hp : AreWeightedPaths R p τ ε) {f : X} (hf : f ∈ T₀) (c d : ℝ) :
    τ c (τ d f) = τ (c + d) f := by
  have h1 := hp.move_mem c (hp.move_mem d hf)
  have h2 := hp.move_mem (c + d) hf
  refine congrArg Subtype.val (R.tgt_injective (F.sliceEquiv.injective (Lp.ext ?_)) :
    (⟨_, h1⟩ : T₀) = ⟨_, h2⟩)
  filter_upwards [hp.sliceEquiv_tgt ⟨_, h1⟩, hp.sliceEquiv_tgt ⟨_, h2⟩,
    hp.move c (hp.move_mem d hf), hp.move (c + d) hf,
    (measurePreserving_sub_right volume c).quasiMeasurePreserving.ae (hp.move d hf)]
    with t h3 h4 h5 h6 h7
  rw [h3, h4, h5, h6, h7, sub_sub]

open MetricFrame.End (moveLp_moveLp) in
/-- Sections which are moved in time by the half of `t` two times. -/
private theorem tgt_move_add (hp : AreWeightedPaths R p τ ε) {w : X} (hw : w ∈ T₀) (c t : ℝ) :
    R.tgt ⟨τ (c + t) w, hp.move_mem _ hw⟩ = Real.exp (ε * t) • (Ψ.moveLp V (t / 2)).symm
      ((Ψ.moveLp V (t / 2)).symm (R.tgt ⟨τ c w, hp.move_mem _ hw⟩)) := by
  rw [← map_smul, ← map_smul, LinearIsometryEquiv.eq_symm_apply, LinearIsometryEquiv.eq_symm_apply,
    moveLp_moveLp, add_halves]
  refine hp.moveLp_tgt ?_
  filter_upwards [hp.move c hw,
    (measurePreserving_add_right volume t).quasiMeasurePreserving.ae (hp.move (c + t) hw)]
    with x h1 h2
  rw [h1, h2, add_sub_add_right_eq_sub]

open MetricFrame.End (moveJets moveJets_moveJets) in
/-- Good sections which are moved in time by the half of `t` two times. -/
private theorem moveJets_emb (hp : AreWeightedPaths R p τ ε) (u : U₀) (t : ℝ) :
    moveJets F.isIdentification_translate (t / 2) (moveJets F.isIdentification_translate (t / 2)
      (R.emb u)) = Real.exp (ε * t) • R.emb ⟨τ (-t) u, hp.move_mem' _ u.2⟩ := by
  rw [moveJets_moveJets, add_halves]
  refine F.cylinder.injective_jetValue
    (((F.isIdentification_translate t).jetValue_jetEquiv rfl rfl _).trans ?_)
  rw [map_smul, hp.jetValue_emb, hp.jetValue_emb]
  exact hp.moveLp_tgt ((hp.move (-t) (hp.le u.2)).trans
    (.of_forall fun x => congrArg (p u) (sub_neg_eq_add x t)))

open MetricFrame.End (moveJets moveLp_moveLp moveJets_moveJets) in
/-- **Borders which are moved in time** have the same sign. -/
private theorem hasSign_transport (hp : AreWeightedPaths R p τ ε)
    {β₀ β₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {σ : BorderFunction F.cylinder.jets (Lp V 2 Ψ.frame.cylinder.volume)}
    (h𝒟 : IsOperatorClass (F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) β₀ β₁))
    (hσ : Orients (F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) β₀ β₁) σ) {a b : ℝ}
    (hK : diagonalOperator γ B a b ∈ F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) β₀ β₁)
    {f g : Border X X} (hf : ∀ j, f.ψ j ∈ T₀) (hg : ∀ j, g.ψ j ∈ T₀) {c d t : ℝ} {s : ℤ}
    (h : R.HasSign (diagonalOperator γ B a b) σ
      ((f.transport (τ c) (τ (-c))).append (g.transport (τ d) (τ (-d)))) s) :
    R.HasSign (diagonalOperator γ B (a - t : ℝ) (b - t : ℝ)) σ
      ((f.transport (τ (c + t)) (τ (-(c + t)))).append
        (g.transport (τ (d + t)) (τ (-(d + t))))) s := by
  obtain ⟨m, n, ψ, Q, A⟩ := f
  obtain ⟨m', n', ψ', Q', A'⟩ := g
  have h1 := hasSign_movedBy (a := moveJets F.isIdentification_translate (t / 2))
    (b := (Ψ.moveLp V (t / 2)).symm) (r := Real.exp (ε * t))
    (ψ' := Fin.append (fun j => τ (c + t) (ψ j)) fun j => τ (d + t) (ψ' j))
    (Q' := fun u => Fin.append (Q (τ (-(c + t)) u)) (Q' (τ (-(d + t)) u))) h𝒟 hσ
    (fun K hK => MetricBundle.moveLp_symm_comp_mem_lineOperators F.isIdentification_translate hK _)
    hK (Real.exp_pos _) (fun j => ?_) (fun u => ?_) h
  · rwa [moveLp_symm_comp_diagonalOperator] at h1
  · refine j.addCases (fun j => ?_) fun j => ?_
    · simp only [Fin.append_left]
      exact ⟨hp.move_mem _ (hf j), hp.move_mem _ (hf j), hp.tgt_move_add (hf j) c t⟩
    · simp only [Fin.append_right]
      exact ⟨hp.move_mem _ (hg j), hp.move_mem _ (hg j), hp.tgt_move_add (hg j) d t⟩
  · refine ⟨⟨τ (-t) u, hp.move_mem' _ u.2⟩, hp.moveJets_emb u t, ?_⟩
    have h2 (c : ℝ) : τ (-(c + t)) u = τ (-c) (τ (-t) u) := by
      rw [hp.move_move (hp.le u.2), neg_add]
    exact congrArg₂ (fun v w => Fin.append (Q v) (Q' w)) (h2 c) (h2 d)

end AreWeightedPaths

/-- Late places are late times. -/
private theorem eventually_sub {p : ℝ → Prop} (a : ℝ)
    (h : ∀ᶠ i : Ioi (0 : ℝ) in atTop, p (2 * i - 2 * a)) : ∀ᶠ t in atTop, p t := by
  have h1 : ∀ᶠ t : ℝ in atTop, p (2 * t) := by
    rw [← (OrderIso.subRight a).map_atTop, ← map_val_Ioi_atTop (0 : ℝ)]
    exact h.mono fun i hi => by rwa [← mul_sub] at hi
  filter_upwards [(tendsto_id.atTop_div_const two_pos).eventually h1] with t ht
  rwa [id, mul_div_cancel₀ t two_ne_zero] at ht

namespace AreLineSigns

variable [I.Boundaryless]
  (hσ : AreLineSigns γ (.id ℝ V) (.id ℝ V) F.isIdentification_translate β σ) (hs : Ψ.sign = -1)
  (hp : AreWeightedPaths R p τ ε) {x x' y y' : 𝓛} {b c f g : Border X X} {sb sc sf sg : ℤ}

include hσ hs hp

/-- **The signs of two borders which are moved apart** if the path is far behind the switch. -/
theorem eventually_hasSign_append (hx : β x = B (⊤, ⊥)) (hx' : β x' = B (⊥, ⊥))
    (hy : β y = B (⊤, ⊤)) (hb' : IsCompactBorder U₀ T₀ Q₀ p b) (hf' : IsCompactBorder U₀ T₀ Q₀ p f)
    (hb : R.HasSign (diagonalOperator γ B ⊤ 0) (σ y x) b sb)
    (hf : R.HasSign (diagonalOperator γ B 0 ⊥) (σ x x') f sf) :
    ∀ᶠ t : ℝ in atTop, ∀ d : ℝ, R.HasSign (diagonalOperator γ B (t - d : ℝ) (-d : ℝ)) (σ y x')
      ((b.transport (τ d) (τ (-d))).append (f.transport (τ (d - t)) (τ (t - d))))
        ((-1) ^ (b.m * (f.m + f.n)) * (sb * sf)) := by
  obtain ⟨a, h₁⟩ := (hσ.multiplies y x x').exists
  have hG := MetricBundle.isGlueing_lineOperators F.isIdentification_translate hσ.isInvertible a y
    x x'
  have hK (u v : ℝ) : diagonalOperator γ B u v ∈
      F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (β y) (β x') := by
    rw [hy, hx']
    exact diagonalOperator_mem hs (tendsto_coe_add_atTop (EReal.coe_ne_bot u))
      (tendsto_coe_add_atTop (EReal.coe_ne_bot v)) (tendsto_coe_add_atBot (EReal.coe_ne_top u))
      (tendsto_coe_add_atBot (EReal.coe_ne_top v))
  have hP := MetricFrame.End.isExhausting_laterPieces V F.isIdentification_translate a
  have e₀ := Realisation.HasSign.eventually_append hP
    (hp.isPlaced (agreesAt_laterPieces F a) hb') (hp.isPlaced (agreesAt_laterPieces_swap F a) hf')
    hp.surjective_emb hp.surjective_emb (isSplitting_diagonalOperator γ B hs a) (hσ.orients y x')
    h₁ (.of_forall fun i => hK _ 0) (hy ▸ hx ▸ diagonalOperator_top_mem hs)
    (hx ▸ hx' ▸ diagonalOperator_bot_mem hs) hb hf
  refine eventually_sub a ?_
  filter_upwards [e₀] with i h₃ d
  have h₅ := hp.hasSign_transport hG.whole (hσ.orients y x') (t := d) (hK _ 0) hb'.vector_mem
    hf'.vector_mem h₃
  have r₁ : Ψ.sign * (2 * i - 2 * a) + d = d - (2 * i - 2 * a) := by
    rw [hs]
    ring
  rwa [r₁, zero_add, zero_sub, neg_sub, one_mul] at h₅

/-- **The signs of two borders which are moved apart** if the path is far ahead of the switch. -/
theorem eventually_hasSign_append_swap (hx' : β x' = B (⊥, ⊥)) (hy : β y = B (⊤, ⊤))
    (hy' : β y' = B (⊥, ⊤)) (hc' : IsCompactBorder U₀ T₀ Q₀ p c)
    (hg' : IsCompactBorder U₀ T₀ Q₀ p g) (hc : R.HasSign (diagonalOperator γ B ⊥ 0) (σ y' x') c sc)
    (hg : R.HasSign (diagonalOperator γ B 0 ⊤) (σ y y') g sg) (hcm : Even c.m) (hcn : Even c.n) :
    ∀ᶠ t : ℝ in atTop, ∀ d : ℝ, R.HasSign (diagonalOperator γ B (-d : ℝ) (t - d : ℝ)) (σ y x')
      ((c.transport (τ (d - t)) (τ (t - d))).append (g.transport (τ d) (τ (-d)))) (sc * sg) := by
  obtain ⟨a, h₂⟩ := (hσ.multiplies y y' x').exists
  have hG := MetricBundle.isGlueing_lineOperators F.isIdentification_translate hσ.isInvertible a y
    y' x'
  have hK (u v : ℝ) : diagonalOperator γ B u v ∈
      F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (β y) (β x') := by
    rw [hy, hx']
    exact diagonalOperator_mem hs (tendsto_coe_add_atTop (EReal.coe_ne_bot u))
      (tendsto_coe_add_atTop (EReal.coe_ne_bot v)) (tendsto_coe_add_atBot (EReal.coe_ne_top u))
      (tendsto_coe_add_atBot (EReal.coe_ne_top v))
  have kc : diagonalOperator γ B ⊥ 0 ∈
      F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (β y') (β x') :=
    hy' ▸ hx' ▸ diagonalOperator_bot_mem (B := B.comp .prodSwap) hs
  have hP := MetricFrame.End.isExhausting_laterPieces V F.isIdentification_translate a
  obtain ⟨d, hd⟩ := hG.first.exists_hasParity
  obtain ⟨e, he⟩ := hG.second.exists_hasParity
  have e₁ := Realisation.HasSign.eventually_append hP.swap
    (hp.isPlaced (agreesAt_laterPieces_swap F a) hc') (hp.isPlaced (agreesAt_laterPieces F a) hg')
    hp.surjective_emb hp.surjective_emb
    (fun ε hε => (isSplitting_diagonalOperator γ (B.comp .prodSwap) hs a ε hε).mono fun _ h =>
      h.swap) (hσ.orients y x') (hG.multiplies_swap (hσ.orients y x') hd he h₂)
    (.of_forall fun i => hK 0 _) kc (hy ▸ hy' ▸ diagonalOperator_top_mem (B := B.comp .prodSwap) hs)
    hc hg
  have he0 : e = 0 := by
    obtain ⟨S, hS, hi, -⟩ := hc
    rw [← he (hS.corner_eq.symm ▸ kc) hi, ZMod.natCast_eq_zero_iff_even]
    exact hcm.add hcn
  refine eventually_sub a ?_
  filter_upwards [e₁] with i h₃ d
  have h₅ := hp.hasSign_transport hG.whole (hσ.orients y x') (t := d) (hK 0 _) hc'.vector_mem
    hg'.vector_mem h₃
  have r₁ : Ψ.sign * (2 * i - 2 * a) + d = d - (2 * i - 2 * a) := by
    rw [hs]
    ring
  rwa [r₁, zero_add, zero_sub, neg_sub, he0, mul_zero, ZMod.val_zero, pow_zero, one_mul,
    (hcm.mul_right _).neg_one_pow, one_mul, one_mul] at h₅

omit hp in
/-- Transport along switched operators compares the signs of two borders. -/
private theorem transportSign_iff (hD : ∀ a b : ℝ, R.Realises (D a b) (diagonalOperator γ B a b))
    (hx' : β x' = B (⊥, ⊥)) (hy : β y = B (⊤, ⊤)) {u v : ℝ → ℝ} (hu : Continuous u)
    (hv : Continuous v) (hbQ : ∀ i, (fun u => b.Q u i) ∈ Q₀) (hcQ : ∀ i, (fun u => c.Q u i) ∈ Q₀)
    (hb : R.HasSign (diagonalOperator γ B (u 0) (v 0)) (σ y x') b sb)
    (hc : R.HasSign (diagonalOperator γ B (u 1) (v 1)) (σ y x') c sc) {s : ℤ} :
    TransportSign (fun r => D (u r) (v r)) U₀ T₀ Q₀ b c s ↔ s = sb * sc := by
  have hK (u v : ℝ) : diagonalOperator γ B u v ∈
      F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (β y) (β x') := by
    rw [hy, hx']
    exact diagonalOperator_mem hs (tendsto_coe_add_atTop (EReal.coe_ne_bot u))
      (tendsto_coe_add_atTop (EReal.coe_ne_bot v)) (tendsto_coe_add_atBot (EReal.coe_ne_top u))
      (tendsto_coe_add_atBot (EReal.coe_ne_top v))
  obtain ⟨a, -⟩ := (hσ.multiplies y x' x').exists
  refine Realisation.transportSign_iff_of_hasSign
    (L := fun r => diagonalOperator γ B (u r : ℝ) (v r : ℝ)) (fun r _ => hD _ _) ?_
    (MetricBundle.isGlueing_lineOperators F.isIdentification_translate hσ.isInvertible a y x'
      x').whole (hσ.orients y x') (fun r _ => hK _ _) hb hc hbQ hcQ
  exact (continuous_const.add ((continuous_const.clm_comp ((F.sliceTerm.continuous.comp
    ((continuous_diagonal B).comp (hu.prodMk hv))).clm_comp continuous_const)).clm_comp
      continuous_const)).continuousOn

end AreLineSigns

/-- **The sign of switched equations** is the product of the signs of four borders. -/
theorem AreLineSigns.eventually_transportSign_iff_of_realises [I.Boundaryless]
    (hσ : AreLineSigns γ (.id ℝ V) (.id ℝ V) F.isIdentification_translate β σ) (hs : Ψ.sign = -1)
    (hp : AreWeightedPaths R p τ ε) (hD : ∀ a b : ℝ, R.Realises (D a b) (diagonalOperator γ B a b))
    {x x' y y' : 𝓛} (hx : β x = B (⊤, ⊥)) (hx' : β x' = B (⊥, ⊥)) (hy : β y = B (⊤, ⊤))
    (hy' : β y' = B (⊥, ⊤)) {b c f g : Border X X} {sb sc sf sg : ℤ}
    (hb' : IsCompactBorder U₀ T₀ Q₀ p b) (hc' : IsCompactBorder U₀ T₀ Q₀ p c)
    (hf' : IsCompactBorder U₀ T₀ Q₀ p f) (hg' : IsCompactBorder U₀ T₀ Q₀ p g)
    (hb : R.HasSign (diagonalOperator γ B ⊤ 0) (σ y x) b sb)
    (hc : R.HasSign (diagonalOperator γ B ⊥ 0) (σ y' x') c sc)
    (hf : R.HasSign (diagonalOperator γ B 0 ⊥) (σ x x') f sf)
    (hg : R.HasSign (diagonalOperator γ B 0 ⊤) (σ y y') g sg) (hcm : Even c.m) (hcn : Even c.n) :
    ∀ᶠ t : ℝ in atTop, ∀ d e : ℝ, ∀ s, TransportSign
      (fun r => D ((1 - r) * (t - d) - r * (e + t)) (-((1 - r) * d + r * e))) U₀ T₀ Q₀
      ((b.transport (τ d) (τ (-d))).append (f.transport (τ (d - t)) (τ (t - d))))
      ((c.transport (τ e) (τ (-e))).append (g.transport (τ (e + t)) (τ (-(e + t))))) s ↔
        s = (-1) ^ (b.m * (f.m + f.n)) * (sb * sf * (sc * sg)) := by
  filter_upwards [hσ.eventually_hasSign_append hs hp hx hx' hy hb' hf' hb hf,
    hσ.eventually_hasSign_append_swap hs hp hx' hy hy' hc' hg' hc hg hcm hcn] with t h₀ h₁ d e s
  have h2 := h₁ (e + t)
  rw [add_sub_cancel_right, sub_add_cancel_right] at h2
  rw [← mul_assoc]
  refine hσ.transportSign_iff hs hD hx' hy (u := fun r => (1 - r) * (t - d) - r * (e + t))
    (v := fun r => -((1 - r) * d + r * e)) (by fun_prop) (by fun_prop)
    (append_form_mem (fun k => hp.form_mem _ (hb'.form_mem k)) fun k =>
      hp.form_mem _ (hf'.form_mem k))
    (append_form_mem (fun k => hp.form_mem _ (hc'.form_mem k)) fun k =>
      hp.form_mem _ (hg'.form_mem k)) ?_ ?_
  · convert h₀ d using 3 <;> ring
  · convert h2 using 3 <;> ring

/-- **The sign of a switch which is moved** along a constant path is the product of the signs of
three borders. -/
theorem AreLineSigns.eventually_transportSign_iff_of_constant [I.Boundaryless]
    (hσ : AreLineSigns γ (.id ℝ V) (.id ℝ V) F.isIdentification_translate β σ) (hs : Ψ.sign = -1)
    (hp : AreWeightedPaths R p τ ε) (hτ : ∀ u, τ 0 u = u)
    (hD : ∀ a b : ℝ, R.Realises (D a b) (diagonalOperator γ B a b))
    (hB : ∀ a b b', B (a, b) = B (a, b')) {x x' : 𝓛} (hx : β x = B (⊤, ⊤)) (hx' : β x' = B (⊥, ⊥))
    {c f g : Border X X} {sc sf sg : ℤ} (hc' : IsCompactBorder U₀ T₀ Q₀ p c)
    (hf' : IsCompactBorder U₀ T₀ Q₀ p f) (hg' : IsCompactBorder U₀ T₀ Q₀ p g)
    (hc : R.HasSign (diagonalOperator γ B ⊥ 0) (σ x' x') c sc)
    (hf : R.HasSign (diagonalOperator γ B 0 0) (σ x x') f sf)
    (hg : R.HasSign (diagonalOperator γ B 0 0) (σ x x') g sg) (hcm : Even c.m) (hcn : Even c.n) :
    ∀ᶠ t : ℝ in atTop, ∀ s, TransportSign (fun r => D (t * (1 - 2 * r)) 0) U₀ T₀ Q₀
      (f.transport (τ (-t)) (τ t)) (c.append (g.transport (τ t) (τ (-t)))) s ↔
        s = sf * (sc * sg) := by
  have hB' (a b b' : EReal) : diagonalOperator γ B a b = diagonalOperator γ B a b' := by
    unfold diagonalOperator
    exact congrArg _ (BoundedContinuousFunction.ext fun _ => hB _ _ _)
  have h0 : τ 0 = id := funext hτ
  obtain ⟨a, -⟩ := (hσ.multiplies x x' x').exists
  have hK (u v : ℝ) : diagonalOperator γ B u v ∈
      F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (β x) (β x') := by
    rw [hx, hx']
    exact diagonalOperator_mem hs (tendsto_coe_add_atTop (EReal.coe_ne_bot u))
      (tendsto_coe_add_atTop (EReal.coe_ne_bot v)) (tendsto_coe_add_atBot (EReal.coe_ne_top u))
      (tendsto_coe_add_atBot (EReal.coe_ne_top v))
  filter_upwards [hσ.eventually_hasSign_append_swap hs hp hx' hx (hx'.trans (hB _ _ _)) hc' hg' hc
    (hB' 0 0 ⊤ ▸ hg) hcm hcn] with t h s
  have h1 := h t
  let e : Border X X := ⟨0, 0, 0, 0, 0⟩
  have he (d : ℝ) : (e.transport (τ d) (τ (-d))).append (f.transport (τ d) (τ (-d))) =
      f.transport (τ d) (τ (-d)) := Border.append_of_level_zero_left ⟨rfl, rfl⟩ _
  have h2 := hp.hasSign_transport (MetricBundle.isGlueing_lineOperators F.isIdentification_translate
    hσ.isInvertible a x x' x').whole (hσ.orients x x') (a := 0) (b := 0) (c := 0) (d := 0) (t := -t)
    (hK 0 0) (f := e) (fun j => j.elim0) hf'.vector_mem (s := sf) (by
      rw [he, neg_zero, h0]
      exact hf)
  rw [he, zero_add, neg_neg, sub_neg_eq_add, zero_add, hB' _ _ (0 : ℝ)] at h2
  simp only [sub_self, h0] at h1
  refine hσ.transportSign_iff hs hD hx' hx (u := fun r => t * (1 - 2 * r)) (v := fun _ => 0)
    (b := f.transport (τ (-t)) (τ t)) (c := (c.transport id id).append (g.transport (τ t) (τ (-t))))
    (by fun_prop) continuous_const (fun k => hp.form_mem _ (hf'.form_mem k))
    (append_form_mem hc'.form_mem fun k => hp.form_mem _ (hg'.form_mem k)) ?_ ?_
  · convert h2 using 3
    ring
  · convert h1 using 3
    ring

end FurtherProofs.Orbifold
