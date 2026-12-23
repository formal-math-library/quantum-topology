/-
Signs at monopoles from coherent signs of the linearised equations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Datum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.EitherSign
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.GaugeClasses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.LimitHulls

/-!
# Signs at monopoles from coherent signs

Over a four-manifold with ends, coherent signs of the linearised monopole equations with given
limits are signs of classes of operators to which the linearised equations at monopoles belong.  If
a limit changes, these signs multiply with those over the cylinder, up to the sign of the change.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.Signs.AreGivenBy o ρ`: the orientations `o` over the
  cylinder belong to the signs `ρ`.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.AreCoherent.areClassSigns`: **coherent signs**
  orient the linearised equations at all monopoles.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Hulls

variable {ι E F E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {l : Filter ι} {P : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)}
  {𝒟 𝒟' : Set (E →L[ℝ] F)} {𝒟₁ 𝒟₁' : Set (E₁ →L[ℝ] F₁)} {𝒟₂ 𝒟₂' : Set (E₂ →L[ℝ] F₂)}
  {σ σ' : BorderFunction E F} {σ₁ σ₁' : BorderFunction E₁ F₁} {σ₂ σ₂' : BorderFunction E₂ F₂}
  {χ χ' : ℤ}

private theorem isMultiple_congr (h : IsMultiple 1 𝒟 σ σ') (e : 𝒟' = 𝒟) {τ : BorderFunction E F}
    (e' : τ = σ) : IsMultiple 1 𝒟' τ σ' := by
  subst e e'
  exact h

/-- Signs which multiply do so on the hulls. -/
private theorem isGlueing_and_multiplies [CompleteSpace E] [CompleteSpace F] [CompleteSpace E₁]
    [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂] (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂)
    (hχ : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) (eχ : χ = χ') (e : hull 𝒟 = 𝒟') (e₁ : hull 𝒟₁ = 𝒟₁')
    (e₂ : hull 𝒟₂ = 𝒟₂') (hσ : Orients 𝒟' σ') (hσ₁ : Orients 𝒟₁' σ₁') (hσ₂ : Orients 𝒟₂' σ₂')
    (m : IsMultiple 1 𝒟 σ σ') (m₁ : IsMultiple 1 𝒟₁ σ₁ σ₁') (m₂ : IsMultiple 1 𝒟₂ σ₂ σ₂') :
    IsGlueing l P 𝒟' 𝒟₁' 𝒟₂' ∧ Multiplies l P χ' 𝒟' σ' 𝒟₁' σ₁' 𝒟₂' σ₂' := by
  subst eχ e e₁ e₂
  exact ⟨h.hull, h.multiplies_hull hχ hσ hσ₁ hσ₂ m m₁ m₂⟩

end Hulls

/-- Signs of the operators over the cylinder, for all limits. -/
abbrev SliceDatum.LineSigns (N : SliceDatum) : Type _ :=
  N.Label → N.Label → BorderFunction N.spinc.pairs.jets (Lp PairSpace 2 N.metric.cylinder.volume)

/-- The signs `ρ`, which are read backwards here, give the orientations `o` of the linearised
equations at the pairs over the cylinder which tend to monopoles. -/
def SliceDatum.Signs.AreGivenBy {N : SliceDatum} (o : N.Signs) (ρ : N.LineSigns) : Prop :=
  ∀ B C : N.Monopole, ∃ τ,
    Orients (hull (N.lines 1 (one_mul 1) (N.limitTerm B.2.smooth) (N.limitTerm C.2.smooth))) τ ∧
      IsMultiple 1 (N.lines 1 (one_mul 1) (N.limitTerm B.2.smooth) (N.limitTerm C.2.smooth))
        (ρ (.inl C) (.inl B)) τ ∧
      (N.cylinder.nearSigns o univ fun | .inl _ => B | .inr _ => C).IsGivenBy (fun _ =>
        hull (N.lines 1 (one_mul 1) (N.limitTerm B.2.smooth) (N.limitTerm C.2.smooth))) fun _ => τ

namespace SpincBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε} {r : κ → ℕ}
  {p : ∀ k, (N k).CriticalClass → ZMod 2} {a : (∀ k, (N k).Label) → ZMod 2}

section Factors

variable (B : ∀ k, (N k).Monopole) {k : κ} (C : (N k).Monopole)

private theorem update_inl {i i' : DecidableEq κ} :
    @update κ (fun k => (N k).Label) i (fun j => .inl (B j)) k (.inl C) =
      fun j => .inl (@update κ _ i' B k C j) := by
  obtain rfl := Subsingleton.elim i i'
  exact funext fun j => (apply_update (fun _ => Sum.inl) B k C j).symm

/-- The factor at an incoming end. -/
private theorem endSign_eq_changeSign (hk : ε k = -1) :
    endSign ε r (fun k (s : (N k).Label) => s.degree (p k)) a (fun j => .inl (B j)) k (.inl C) =
      W.changeSign r p (fun j => (B j).toClass) k C.toClass := by
  rw [endSign, if_neg (by rw [hk]; norm_num), one_mul]
  rfl

/-- The factor at an outgoing end, where the cylinder stands first. -/
private theorem mul_endSign_eq_changeSign (hk : ε k = 1) :
    (-1) ^ (a (fun j => .inl (B j)) * (SliceDatum.Label.degree (p k) (.inl (B k)) +
        SliceDatum.Label.degree (p k) (.inl C))).val *
      endSign ε r (fun k (s : (N k).Label) => s.degree (p k)) a (fun j => .inl (B j)) k (.inl C) =
        W.changeSign r p (fun j => (B j).toClass) k C.toClass := by
  rw [endSign, if_pos hk, ← mul_assoc, mul_comm (a _), neg_one_pow_mul_self, one_mul]
  rfl

end Factors

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private theorem piecesSwap_eq (k : κ) : W.piecesSwap k = fun r => (W.pieces k r).swap :=
  funext fun r => W.isEndSystem.piecesSwap_eq PairSpace _ _ r

variable [Fintype κ] [DecidableEq κ]
  {σ : (∀ k, (N k).Label) → T.Metric → BorderFunction S.pairs.jets (Lp PairSpace 2 T.volume)}
  (hN : ∀ k, (N k).IsRegular)

section Change

variable {σ₀ : ∀ k, (N k).LineSigns}
  (hσ : W.AreCoherent (endSign ε r (fun k s => s.degree (p k)) a) σ₀ σ)
  (B : ∀ k, (N k).Monopole) {k : κ} (C : (N k).Monopole)
  {τ : BorderFunction (N k).spinc.pairs.jets (Lp PairSpace 2 (N k).metric.cylinder.volume)}
  {𝒟 : Set ((N k).spinc.pairs.jets →L[ℝ] Lp PairSpace 2 (N k).metric.cylinder.volume)}
  (h𝒟 : hull ((N k).lines (ε k) (W.sign_mul_self k) ((N k).limitTerm (B k).2.smooth)
    ((N k).limitTerm C.2.smooth)) = 𝒟) (hτ : Orients 𝒟 τ)
  (hτ' : IsMultiple 1 ((N k).lines (ε k) (W.sign_mul_self k) ((N k).limitTerm (B k).2.smooth)
    ((N k).limitTerm C.2.smooth)) (σ₀ k (.inl (B k)) (.inl C)) τ) {x : ∀ k, (N k).Label}
  (hx : update (fun j => .inl (B j)) k (.inl C) = x) (G : T.Metric)

include hN hσ h𝒟 hτ hτ' hx

/-- Changes of the limits at incoming ends. -/
private theorem incoming_operators (hk : ε k = -1) :
    IsGlueing atTop (W.pieces k) (W.operators x G) (W.operators (fun j => .inl (B j)) G) 𝒟 ∧
      Multiplies atTop (W.pieces k) (W.changeSign r p (fun j => (B j).toClass) k C.toClass)
        (W.operators x G) (σ x G) (W.operators (fun j => .inl (B j)) G)
        (σ (fun j => .inl (B j)) G) 𝒟 τ := by
  subst hx
  exact isGlueing_and_multiplies
    (((W.hasEnds_isMoving hN).1 G).isGlueing (fun j => .inl (B j)) k (.inl C))
    (hσ.multiplies (fun j => .inl (B j)) k (.inl C) G) (endSign_eq_changeSign B C hk)
    (W.hull_operators _ G) (W.hull_operators _ G) h𝒟 ((hσ.orientsMoving _).orients G)
    ((hσ.orientsMoving _).orients G) hτ (.refl _ _) (.refl _ _) hτ'

/-- Changes of the limits at outgoing ends. -/
private theorem outgoing_operators (o : (N k).OrientationData)
    (hp : ∀ a, p k a = ((o.framing a).n + (o.framing a).m : ℕ))
    (ha : ∀ x G, HasParity (W.operators x G) (a x)) (hk : ε k = 1) :
    IsGlueing atTop (W.piecesSwap k) (W.operators x G) 𝒟 (W.operators (fun j => .inl (B j)) G) ∧
      Multiplies atTop (W.piecesSwap k) (W.changeSign r p (fun j => (B j).toClass) k C.toClass)
        (W.operators x G) (σ x G) 𝒟 τ (W.operators (fun j => .inl (B j)) G)
        (σ (fun j => .inl (B j)) G) := by
  subst hx
  have h := ((W.hasEnds_isMoving hN).1 G).isGlueing (fun j => .inl (B j)) k (.inl C)
  rw [piecesSwap_eq]
  exact isGlueing_and_multiplies h.swap
    (h.multiplies_swap ((hσ.orientsMoving _).orients G) (ha _ G)
      ((N k).hasParity_lines (hN k).hasRegularLines o hp (ε k) (W.sign_mul_self k) (.inl (B k))
        (.inl C))
      (hσ.multiplies (fun j => .inl (B j)) k (.inl C) G)) (mul_endSign_eq_changeSign B C hk)
    (W.hull_operators _ G) h𝒟 (W.hull_operators _ G) ((hσ.orientsMoving _).orients G)
    hτ ((hσ.orientsMoving _).orients G) (.refl _ _) hτ' (.refl _ _)

end Change

/-- The cylinder over an outgoing end. -/
private theorem lines_eq_of_one {N : SliceDatum} {ε : ℝ} (hε : ε * ε = 1) (h : ε = 1)
    (β₀ β₁ : N.ZeroTerm) : N.lines ε hε β₀ β₁ = N.lines 1 (one_mul 1) β₀ β₁ := by
  subst h
  rfl

include hN in
/-- **Coherent signs orient the linearised equations** at all monopoles, if gauge transformations
keep them. -/
theorem AreCoherent.areClassSigns {ρ : ∀ k, (N k).LineSigns}
    (hσ : W.AreCoherent (endSign ε r (fun k s => s.degree (p k)) a)
      (fun k => endSigns (ε k) (ρ k)) σ) (o : ∀ k, (N k).OrientationData)
    (hp : ∀ k a, p k a = (((o k).framing a).n + ((o k).framing a).m : ℕ))
    (ha : ∀ x G, HasParity (W.operators x G) (a x)) {o₀ : ∀ k, (N k).Signs}
    (ho : ∀ k, (o₀ k).AreGivenBy (ρ k))
    (hg : AreGaugeSigns (gaugeJets S) gaugeLp W.fieldsNear S.metricOperator
      (fun B => W.operators fun k => .inl (B k)) fun B => σ fun k => .inl (B k)) :
    W.AreClassSigns r p o₀ (fun B => W.operators fun k => .inl (B k))
      fun B => σ fun k => .inl (B k) where
  areGaugeSigns := hg
  mem hP B _ := W.fieldOperator_mem_operators hN hP B
  incoming B k C hk := (ho k C (B k)).elim fun τ h => ⟨_, τ, h.2.2, fun G =>
    incoming_operators hN hσ B C (congrArg hull (SliceDatum.lines_of_neg _ _ hk _ _)) h.1
      (isMultiple_congr h.2.1 (SliceDatum.lines_of_neg _ _ hk _ _) (if_neg (by rw [hk]; norm_num)))
      (update_inl B C) G hk⟩
  outgoing B k C hk := (ho k (B k) C).elim fun τ h => ⟨_, τ, h.2.2, fun G =>
    outgoing_operators hN hσ B C (congrArg hull (lines_eq_of_one _ hk _ _)) h.1
      (isMultiple_congr h.2.1 (lines_eq_of_one _ hk _ _) (if_pos hk)) (update_inl B C) G (o k)
      (hp k) ha hk⟩

end SpincBundle.Ends

end FurtherProofs.MonopoleKnot
