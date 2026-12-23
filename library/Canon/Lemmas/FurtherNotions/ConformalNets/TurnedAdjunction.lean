/-
Adjunctions of defects turned upside down.
-/
import Canon.Lemmas.ConformalNet.Dual.FoldedDefectCoevaluation
import Canon.Lemmas.ConformalNet.Dual.IdentitySectorInvertible
import Canon.Lemmas.ConformalNet.Dual.TriangleTurned
import Canon.Lemmas.ConformalNet.Reverse
import Canon.Lemmas.ConformalNet.TensorConformal
import Canon.Lemmas.ConformalNet.TrivialNet

/-!
# Adjunctions of defects are ambidextrous

Let `F ⊣ G` be an adjunction of defects between conformal nets. Turning its unit and its counit
upside down gives the counit and the unit of an adjunction in the other order, `G ⊣ F`, and they are
dualizable if the old ones are. So an adjoint on one side is one on both, and for a conformal net to
be fully dualizable one adjoint of each of the two defects of its duality suffices.

## Main results

* `FurtherNotions.ConformalNets.satisfiesTriangle_turned`: the second triangle identity turned.
* `FurtherNotions.ConformalNets.exists_turned_adjunction`: the adjunction in the other order.
* `FurtherNotions.ConformalNets.isFullyDualizable_of_adjunctions`: full dualizability.
-/

open VonNeumannAlgebra ConformalNet BiInterval

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {A B : Net}

/-- A sector pulled back above becomes one pulled back below. -/
theorem turned_congrUpper {D D' E : BicolouredNet A B} (α : DefectIso D D')
    (K : Sector D' E) {k : K.space ≃ₗᵢ⋆[ℂ] K.space} (hk : ∀ v, k (k v) = v) :
    (K.congrUpper α).turned hk = (K.turned hk).congrLower α := by
  have h : ((K.congrUpper α).turned hk).lower = ((K.turned hk).congrLower α).lower :=
    funext fun I => funext fun hI => StarAlgHom.ext fun x => congrArg (transpose k)
      (congrArg (K.upper _ hI.isUpper_reverse) (α.natural I.flip x))
  simp only [Sector.congrUpper, Sector.congrLower, Sector.turned] at h ⊢
  congr 1

variable {F : BicolouredNet A B} {G : BicolouredNet B A}

/-- **The triangle identity on `G`, turned upside down**, is the first one of `G ⊣ F`. -/
theorem satisfiesTriangle_turned (hA : A.IsConformal) (hB : B.IsConformal) (hG : G.IsDefect)
    {FG : BicolouredNet A A} {GF : BicolouredNet B B} {φ : BicolouredNet.Fusion F G FG}
    {ψ : BicolouredNet.Fusion G F GF} {η : Sector (BicolouredNet.identity B) GF}
    {ε : Sector FG (BicolouredNet.identity A)} (h : BicolouredNet.SatisfiesTriangle' φ ψ η ε)
    {i : η.space ≃ₗᵢ⋆[ℂ] η.space} (hi : ∀ u, i (i u) = u)
    {j : ε.space ≃ₗᵢ⋆[ℂ] ε.space} (hj : ∀ u, j (j u) = u) :
    BicolouredNet.SatisfiesTriangle ψ φ (ε.turned hj) (η.turned hi) := by
  obtain ⟨X, P, Q, Y, a, b, c, d, α, H, U₁, U₂, V, l, r, hass, hH, h₁, h₂, hV, hla, hrd, hVrl⟩ := h
  obtain ⟨S, hS⟩ := id hH
  obtain ⟨⟨ρl, hρl, hlt⟩, -⟩ := hla.exists_twisted hB hG S
  obtain ⟨⟨ρr, hρr, hrt⟩, -⟩ := hrd.exists_twisted hA hG S
  obtain ⟨h, hh⟩ := exists_conjugation H.space
  obtain ⟨u₁, hu₁⟩ := exists_conjugation U₁.space
  obtain ⟨u₂, hu₂⟩ := exists_conjugation U₂.space
  obtain ⟨v, hv⟩ := exists_conjugation V.space
  have hV' := Sector.IsVerticalFusion.turned (H := U₁) (K := U₂.congrUpper α) hu₁ hV (k := u₂) hu₂
    (l := v) hv
  rw [turned_congrUpper] at hV'
  exact ⟨Y, P, Q, X, d, b, c, a, α, H.turned hh, U₂.turned hu₂, U₁.turned hu₁, V.turned hv, l, r,
    hass, hH.turned hh, h₂.turned hh hj hu₂, h₁.turned hi hh hu₁, hV', hla, hrd,
    Sector.isVerticalFusion_turned_of_twisted hVrl hρr hρl hrt hlt hv⟩

/-- **The adjunction in the other order**, with unit and counit turned upside down. -/
theorem exists_turned_adjunction (hA : A.IsConformal) (hB : B.IsConformal) (hF : F.IsDefect)
    (hG : G.IsDefect) (a : BicolouredNet.Adjunction F G) :
    ∃ a' : BicolouredNet.Adjunction G F, (a.unit.IsDualizable → a'.counit.IsDualizable) ∧
      (a.counit.IsDualizable → a'.unit.IsDualizable) := by
  obtain ⟨i, hi⟩ := exists_conjugation a.unit.space
  obtain ⟨j, hj⟩ := exists_conjugation a.counit.space
  obtain ⟨X, P, Q, Y, x, p, q, y, α, H, U₁, U₂, V, l, r, hass, hH, h₁, h₂, hV, hl, hr, hVlr⟩ :=
    a.triangle
  obtain ⟨S, hS⟩ := id hH
  obtain ⟨⟨ρl, hρl, hlt⟩, -⟩ := hl.exists_twisted hA hF S
  obtain ⟨⟨ρr, hρr, hrt⟩, -⟩ := hr.exists_twisted hB hF S
  exact ⟨⟨a.compGF, a.compFG, a.fusionGF, a.fusionFG, a.counit.turned hj, a.unit.turned hi,
    satisfiesTriangle_turned hA hB hG a.triangle' hi hj,
    BicolouredNet.satisfiesTriangle'_turned hass hH h₁ h₂ hV hl hr hVlr hρl hρr hlt hrt hi hj⟩,
    fun h => h.turned hi, fun h => h.turned hj⟩

/-- **One adjoint of each defect suffices** for a conformal net to be fully dualizable. -/
theorem isFullyDualizable_of_adjunctions {T T' : Net} (hA : A.IsConformal)
    (hT : ∀ I, TopologicalSpace.SeparableSpace (T.alg I).space)
    (hT' : ∀ I, TopologicalSpace.SeparableSpace (T'.alg I).space)
    {τ : Net.TensorProduct A A.reverse T} {τ' : Net.TensorProduct A.reverse A T'}
    {r : BicolouredNet T Net.trivial} {r' : BicolouredNet Net.trivial T}
    {s : BicolouredNet Net.trivial T'} {s' : BicolouredNet T' Net.trivial}
    (hr : Net.IsEvaluation τ r) (hs : Net.IsCoevaluation τ' s) (hr' : r'.IsDefect)
    (hs' : s'.IsDefect) (a : BicolouredNet.Adjunction r r') (b : BicolouredNet.Adjunction s s')
    (ha : a.unit.IsDualizable ∧ a.counit.IsDualizable)
    (hb : b.unit.IsDualizable ∧ b.counit.IsDualizable) : A.IsFullyDualizable := by
  have hTc := τ.isConformal hA hA.reverse hT
  have hTc' := τ'.isConformal hA.reverse hA hT'
  have hrd := hr.isDefect hA
  have hsd := hs.isDefect hA
  obtain ⟨a', ha₁, ha₂⟩ := exists_turned_adjunction hTc Net.isConformal_trivial hrd hr' a
  obtain ⟨b', hb₁, hb₂⟩ := exists_turned_adjunction Net.isConformal_trivial hTc' hsd hs' b
  exact ⟨T, T', τ, τ', r, s, r', s', a, a', b, b', hr, hs, hrd, hsd, hr', hs', ha,
    ⟨ha₂ ha.2, ha₁ ha.1⟩, hb, hb₂ hb.2, hb₁ hb.1⟩

end FurtherNotions.ConformalNets
