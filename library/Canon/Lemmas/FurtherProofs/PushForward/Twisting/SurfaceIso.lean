/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantisationTheory.SurfaceCorrespondence.ProductSpinors
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.CovariantOperators
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.Letters
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.LineBundles
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.TubePairing
import Canon.Lemmas.FurtherProofs.PushPull.PowerFrames

/-!
# The twistings at the two ends of a surface

A twisting of a compact, simply connected group acting on itself by conjugation is pulled back to
the flat connections of a surface from its incoming and from its outgoing circles.  The two become
isomorphic after multiplication with one twisting of a point.

## Main results

* `FurtherProofs.PushForward.exists_surfaceIso`: the isomorphism.
-/

noncomputable section

open Topology Set KTheory KTheory.ConjugationTwisting AngleCocycle

namespace FurtherProofs.PushForward

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction
  SemigroupAction.toSMul MulAction.toSemigroupAction

variable {G X K P : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [Nontrivial K] [TopologicalSpace P] [MulAction G P]

/-- Local frames of a twisting give local frames of its pull-backs, extended to all points. -/
theorem exists_pullbackSection {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (τ : CompactOperatorBundle G X K P) (f : EquivariantMap G Y X) {U : Set X} {σ : X → P}
    (hσ : ContinuousOn σ U) (hσp : ∀ x ∈ U, τ.proj (σ x) = x) :
    ∃ s : Y → τ.PullbackFrames f, (∀ y, (τ.pullback f).proj (s y) = y) ∧
      ContinuousOn s (f.1 ⁻¹' U) ∧ ∀ y, f.1 y ∈ U → (s y).1.2 = σ (f.1 y) := by
  classical
  have h : ∀ y, ∃ s : τ.PullbackFrames f, (τ.pullback f).proj s = y ∧
      (f.1 y ∈ U → s.1.2 = σ (f.1 y)) := fun y => by
    by_cases hy : f.1 y ∈ U
    · exact ⟨⟨(y, σ (f.1 y)), (hσp _ hy).symm⟩, rfl, fun _ => rfl⟩
    · obtain ⟨V, -, hV, φ, hφ, -⟩ := τ.exists_trivialization (f.1 y)
      let p := φ.symm (⟨_, hV⟩, Frame.one)
      exact ⟨⟨(y, p.1), by
        change f.1 y = τ.proj p.1
        rw [← hφ, φ.apply_symm_apply]⟩, rfl, fun h => absurd h hy⟩
  choose s hs hs' using h
  refine ⟨s, hs, IsInducing.subtypeVal.continuousOn_iff.2 ?_, hs'⟩
  exact (continuousOn_id.prodMk (hσ.comp f.1.continuous.continuousOn fun y hy => hy)).congr
    fun y hy => Prod.ext (hs y) (hs' y hy)

variable [IsTopologicalGroup G] {τ : CompactOperatorBundle G (Conjugation G) K P} {d : ℕ}

/-- **Frames of the powers of a twisting** over products of the members of a cover. -/
theorem exists_powerFrames (T : PowerSystem τ d) {ι : Type} {U : ι → Set (Conjugation G)}
    {σ : ι → Conjugation G → P} (hσ : ∀ i, ContinuousOn (σ i) (U i))
    (hσp : ∀ i, ∀ x ∈ U i, τ.proj (σ i x) = x) (D : FrameOperators G K U)
    (hD : ∀ i j g, ∀ x ∈ U i, g • x ∈ U j → τ.act (σ j (g • x)) (D.move i j g x) = g • σ i x)
    (k : ℕ) :
    ∃ (θ : (Fin k → unitary (K →L[ℂ] K)) →* unitary (K →L[ℂ] K))
      (F : (Fin k → ι) → CirclePower G d k → T.Frames k),
      (∀ (e : Fin k → UnitAddCircle) u, θ (fun i => phase (e i) * u i) = phase (∑ i, e i) * θ u) ∧
      (∀ {Y : Type} [TopologicalSpace Y] (u : Fin k → Y → unitary (K →L[ℂ] K)) (s : Set Y),
        (∀ i, IsStrongOn (u i) s) → IsStrongOn (fun y => θ fun i => u i y) s) ∧
      (∀ π w, (T.twisting k).proj (F π w) = w) ∧
      (∀ π, ContinuousOn (F π) {w | ∀ i, (w i).1 ∈ U (π i)}) ∧
      ∀ π π' (g : Fin k → G) w, (∀ i, (w i).1 ∈ U (π i)) → (∀ i, g i • (w i).1 ∈ U (π' i)) →
        (T.twisting k).act (F π' (g • w)) (θ fun i => D.move (π i) (π' i) (g i) (w i).1) =
          g • F π w := by
  obtain ⟨θ, F, hF, hFp, hFg, hFa, hθp, hθs⟩ := T.exists_productFrame k
  choose s hs hsc hs' using fun i => exists_pullbackSection τ
    (EquivariantMap.fst : EquivariantMap G (Suspended G (Conjugation G) d) (Conjugation G))
    (hσ i) (hσp i)
  refine ⟨θ, fun π w => F fun i => s (π i) (w i), hθp, hθs, fun π w => funext fun i => ?_,
    fun π => hF.comp_continuousOn (continuousOn_pi.2 fun i => (hsc (π i)).comp
      (continuous_apply i).continuousOn fun w hw => hw i), fun π π' g w hw hw' => ?_⟩
  · rw [hFp, hs]
  · rw [← hFa, ← hFg]
    refine congrArg F (funext fun i => Subtype.ext (Prod.ext ?_ ?_))
    · exact (hs _ _).trans (congrArg (g i • ·) (hs (π i) (w i)).symm)
    · change τ.act (s (π' i) (g i • w i)).1.2 _ = g i • (s (π i) (w i)).1.2
      rw [hs' _ _ (hw' i), hs' _ _ (hw i)]
      exact hD _ _ _ _ (hw i) (hw' i)

variable [CompactSpace G] [T2Space G] [SecondCountableTopology G] [SimplyConnectedSpace G]
  [LocallyPathConnectedSpace G] {Y V D : Type} {g p m : ℕ}
  [TopologicalSpace Y] [MulAction (Fin (m + 1) → G) Y] [ContinuousSMul (Fin (m + 1) → G) Y]
  [TopologicalSpace V] [MulAction (Fin (m + 1) → G) V] [ContinuousSMul (Fin (m + 1) → G) V]
  [TopologicalSpace D] [CompactSpace D] [T2Space D] [SimplyConnectedSpace D]
  [LocallyPathConnectedSpace D] [MulAction G D] [ContinuousSMul G D]

/-- **The twistings at the two ends of a surface are isomorphic** after multiplication with one
twisting of a point, over a family of connections. -/
theorem exists_surfaceIso (hK : ¬ FiniteDimensional ℂ K) (T : PowerSystem τ d)
    (hD : HasTrivialLineBundles D) {z₀ : D} (hz₀ : ∀ u : G, u • z₀ = z₀)
    {E : EquivariantMap G D (Conjugation G)}
    (hE : ContinuousMap.Homotopic (X := D) (Y := G) E.1 1)
    (x : EquivariantMap (Fin (m + 1) → G) (Y × V) (SurfaceConnection G g p m))
    (q : C(Y × V, D)) (hq : ∀ (u : Fin (m + 1) → G) y, q (u • y) = u 0 • q y)
    (b : EquivariantMap (Fin (m + 1) → G) Y
      (Along (powerHom G fun _ : Fin p => (0 : Fin (m + 1))) (CirclePower G d p)))
    (hb : ∀ y j, ((b.1 y.1).out j).1.out = (x.1 y).transport (.inr (.inl j)))
    (a : EquivariantMap (Fin (m + 1) → G) (Y × V) (CirclePower G d (m + 1)))
    (ha₀ : ∀ y, (a.1 y 0).1.out = (x.1 y).headHolonomy * (E.1 (q y)).out)
    (ha : ∀ y (k : Fin m), (a.1 y k.succ).1.out = (x.1 y).tailHolonomy k) :
    ∃ (Q₀ : Type) (_ : TopologicalSpace Q₀) (_ : MulAction (Fin (m + 1) → G) Q₀)
      (σ₀ : CompactOperatorBundle (Fin (m + 1) → G)
        (WithTrivialAction (Fin (m + 1) → G) PUnit.{1}) K Q₀)
      (Q' : Type) (_ : TopologicalSpace Q') (_ : MulAction (Fin (m + 1) → G) Q')
      (τ' : CompactOperatorBundle (Fin (m + 1) → G) (CirclePower G d (m + 1)) K Q')
      (_ : CompactOperatorBundle.Pairing (T.twisting (m + 1)) σ₀ τ' EquivariantMap.fst)
      (Q : Type) (_ : TopologicalSpace Q) (_ : MulAction (Fin (m + 1) → G) Q)
      (σ : CompactOperatorBundle (Fin (m + 1) → G) Y K Q)
      (_ : CompactOperatorBundle.Pairing (((T.twisting p).along
        (powerHom G fun _ : Fin p => (0 : Fin (m + 1)))).pullback b) σ₀ σ EquivariantMap.fst),
      Nonempty (CompactOperatorBundle.Pairing σ (trivialTwisting (Fin (m + 1) → G) V ℂ)
        (τ'.pullback a)
        (⟨ContinuousMap.id _, fun _ _ => rfl⟩ :
          EquivariantMap (Fin (m + 1) → G) (Y × V) (Y × V))) := by
  have : CompactSpace (Conjugation G) := inferInstanceAs (CompactSpace G)
  have : SecondCountableTopology (Conjugation G) := inferInstanceAs (SecondCountableTopology G)
  have : SimplyConnectedSpace (Conjugation G) := inferInstanceAs (SimplyConnectedSpace G)
  have : LocallyPathConnectedSpace (Conjugation G) := inferInstanceAs (LocallyPathConnectedSpace G)
  obtain ⟨ι, _, U, sc, D₀, hU, hUcov, hsc, hscp, hmove⟩ := exists_frameOperators τ
  obtain ⟨θ₁, F₁, hθ₁, hθ₁', hF₁, hF₁c, hF₁m⟩ := exists_powerFrames T hsc hscp D₀ hmove p
  obtain ⟨θ₂, F₂, hθ₂, hθ₂', hF₂, hF₂c, hF₂m⟩ := exists_powerFrames T hsc hscp D₀ hmove (m + 1)
  obtain ⟨κ, _, A, π, hA, hAcov, hAU, hβ⟩ := isNullFamily_words (g := g) (p := p) (m := m) E hE
    hU hUcov D₀.isCocycle₂
  have hsc' : SimplyConnectedSpace (SurfaceSlot g p m → G) :=
    QuantisationTheory.SurfaceCorrespondence.simplyConnectedSpace_pi
  have : SimplyConnectedSpace (SurfaceSlot g p m → Conjugation G) := hsc'
  have : SimplyConnectedSpace (LetterSpace G g p m D) := SimplyConnectedSpace.prod
  have hline : HasTrivialLineBundles (G × LetterSpace G g p m D) :=
    hasTrivialLineBundles_group.prod (HasTrivialLineBundles.prod
      (Y := SurfaceSlot g p m → G) hasTrivialLineBundles_pi hD)
  let D₁ := D₀.family θ₁ hθ₁ hθ₁' inWord (fun k j => π k (.inl j)) fun k y hy j => hAU k hy (.inl j)
  let D₂ := D₀.family θ₂ hθ₂ hθ₂' (outWord E) (fun k i => π k (.inr i))
    fun k y hy i => hAU k hy (.inr i)
  obtain ⟨T', 𝒟, R, Ω, hT', hd', h𝒟, hR, hΩ, hcov⟩ := exists_covariantOperators hK hline
    (x₀ := (fun _ => Conjugation.mk 1, z₀))
    (fun u => Prod.ext (funext fun _ => Conjugation.smul_one_mk u) (hz₀ u)) hA hAcov D₁ D₂ (by
      convert hβ using 5 with i j k y
      refine Eq.trans ?_ (Fintype.sum_sum_type _).symm
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Pi.neg_apply, one_smul, neg_smul,
        Finset.sum_neg_distrib, ← sub_eq_add_neg]
      rfl)
  let r : C(Y × V, LetterSpace G g p m D) := ⟨fun y => (letters (x.1 y), q y),
    (continuous_letters.comp x.1.continuous).prodMk q.continuous⟩
  have hr : ∀ (u : Fin (m + 1) → G) y, r (u • y) = u 0 • r y := fun u y =>
    Prod.ext ((congrArg letters (x.2 u y)).trans (letters_smul u _)) (hq u y)
  let δ : Y × V → Fin (m + 1) → G := fun y =>
    Fin.cons 1 fun k => (x.1 y).transport (.inr (.inr k))
  have hδ : ∀ u y, δ (u • y) * u = (fun _ => u 0) * δ y := fun u y => funext fun i => by
    induction i using Fin.cases with
    | zero => exact (one_mul (u 0)).trans (mul_one (u 0)).symm
    | succ k =>
      change (x.1 (u • y)).transport (.inr (.inr k)) * u k.succ =
        u 0 * (x.1 y).transport (.inr (.inr k))
      rw [x.2]
      exact inv_mul_cancel_right _ (u k.succ)
  have hδc : Continuous δ := Continuous.finCons continuous_const (continuous_pi fun k =>
    (continuous_apply _).comp (continuous_fst.comp x.1.continuous))
  let w : Y × V → CirclePower G d (m + 1) := fun y => δ y • a.1 y
  have hwc : Continuous w := hδc.smul a.1.continuous
  have hw : ∀ y i, (w y i).1 = (outWord E i).1 (r y) := fun y i => by
    induction i using Fin.cases with
    | zero =>
      change (1 : G) • (a.1 y 0).1 = Conjugation.mk ((ofLetters (letters (x.1 y))).headHolonomy * _)
      rw [one_smul, headHolonomy_ofLetters]
      exact ha₀ y
    | succ k => exact congrArg (fun h : G => (x.1 y).transport (.inr (.inr k)) * h *
        ((x.1 y).transport (.inr (.inr k)))⁻¹) (ha y k)
  have hwγ : ∀ (γ : Fin (m + 1) → G) y, w (γ • y) = (fun _ => γ 0 : Fin (m + 1) → G) • w y :=
    fun γ y => by
      change δ (γ • y) • a.1 (γ • y) = _
      rw [a.2, smul_smul, hδ, mul_smul]
  have hb' : ∀ y j, ((b.1 y.1).out j).1 = (inWord j).1 (r y) := hb
  refine exists_tubePairing _ (T.twisting (m + 1)) a hT' hd' 𝒟 h𝒟
    (R.comp (Pi.evalMonoidHom _ 0)) (fun v => (hR v).comp (continuous_apply 0))
    (A := fun k => r ⁻¹' A k) (fun k => (hA k).preimage r.continuous) (fun y => hAcov (r y))
    (s := fun k y => ⟨(y.1, Along.mk _ (F₁ (fun j => π k (.inl j)) (b.1 y.1).out)),
      (hF₁ _ _).symm⟩) (fun k => ?_) (fun k y _ => rfl)
    (t := fun k y => (δ y)⁻¹ • F₂ (fun i => π k (.inr i)) (w y)) (fun k => ?_) (fun k y _ => ?_)
    (Ω := fun k y => Ω k (r y)) (fun k => (hΩ k).comp r.continuous.continuousOn fun y hy => hy)
    fun i j γ y hi hj u v hu hv => ?_
  · refine IsInducing.subtypeVal.continuousOn_iff.2 (continuous_fst.continuousOn.prodMk
      ((hF₁c _).comp (b.1.continuous.comp continuous_fst).continuousOn fun y hy j => ?_))
    exact (hb' y j).symm ▸ hAU k hy (.inl j)
  · refine (T.twisting (m + 1)).continuous_smul.comp_continuousOn (hδc.inv.continuousOn.prodMk
      ((hF₂c _).comp hwc.continuousOn fun y hy i => ?_))
    exact (hw y i).symm ▸ hAU k hy (.inr i)
  · rw [(T.twisting (m + 1)).proj_smul, hF₂, inv_smul_smul]
  · have hj' : γ 0 • r y ∈ A j := hr γ y ▸ hj
    obtain ⟨e, he⟩ := hcov i j (γ 0) (r y) hi hj'
    obtain ⟨e₁, h₁⟩ : ∃ e₁, u = phase e₁ * D₁.move i j (γ 0) (r y) := by
      have h := hF₁m (fun k => π i (.inl k)) (fun k => π j (.inl k)) (fun _ => γ 0) (b.1 y.1).out
        (fun k => (hb' y k).symm ▸ hAU i hi (.inl k)) fun k => by
          rw [hb', ← (inWord k).2]
          exact hAU j hj' (.inl k)
      have hbγ : (b.1 (γ • y).1).out = (fun _ => γ 0 : Fin p → G) • (b.1 y.1).out :=
        congrArg Along.out (b.2 γ y.1)
      have hu' : (T.twisting p).act (F₁ (fun k => π j (.inl k)) (b.1 (γ • y).1).out) u =
          (fun _ => γ 0 : Fin p → G) • F₁ (fun k => π i (.inl k)) (b.1 y.1).out :=
        congrArg (fun z => z.1.2) hu
      rw [hbγ] at hu'
      obtain ⟨e₁, h₁⟩ := (T.twisting p).exists_phase_of_act_eq (hu'.trans h.symm)
      refine ⟨e₁, h₁.trans ?_⟩
      simp only [hb']
      rfl
    obtain ⟨e₂, h₂⟩ : ∃ e₂, v = phase e₂ * D₂.move i j (γ 0) (r y) := by
      have h := hF₂m (fun k => π i (.inr k)) (fun k => π j (.inr k)) (fun _ => γ 0) (w y)
        (fun k => (hw y k).symm ▸ hAU i hi (.inr k)) fun k => by
          rw [hw, ← (outWord E k).2]
          exact hAU j hj' (.inr k)
      have hv' : (T.twisting (m + 1)).act (F₂ (fun k => π j (.inr k)) (w (γ • y))) v =
          (fun _ => γ 0 : Fin (m + 1) → G) • F₂ (fun k => π i (.inr k)) (w y) := by
        have := congrArg (δ (γ • y) • ·) hv
        simp only [(T.twisting (m + 1)).smul_act, smul_inv_smul] at this
        rw [this, smul_smul, smul_smul, hδ, mul_inv_cancel_right]
      rw [hwγ] at hv'
      obtain ⟨e₂, h₂⟩ := (T.twisting (m + 1)).exists_phase_of_act_eq (hv'.trans h.symm)
      refine ⟨e₂, h₂.trans ?_⟩
      simp only [hw]
      rfl
    have hp : ∀ e (M : unitary (K →L[ℂ] K)), 𝒟.hom (phase e * M, R (γ 0)) =
        phase e * 𝒟.hom (M, R (γ 0)) := fun e M => by
      have h := 𝒟.map_phase e 0 M (R (γ 0))
      rwa [phase_zero, one_mul, add_zero] at h
    refine ⟨e₁ + e - e₂, ?_⟩
    change Ω j (r (γ • y)) * 𝒟.hom (u, R (γ 0)) = phase _ * (𝒟.hom (v, R (γ 0)) * Ω i (r y))
    rw [h₁, h₂, hp, hp, hr, mul_phase_mul, he, ← mul_assoc, ← phase_add, mul_assoc (phase e₂),
      ← mul_assoc (phase (e₁ + e - e₂)), ← phase_add, sub_add_cancel]

end FurtherProofs.PushForward
