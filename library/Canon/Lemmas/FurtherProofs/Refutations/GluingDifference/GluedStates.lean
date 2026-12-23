/-
Glued states where one piece has no residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Cohomological
import Canon.Lemmas.QuantisationTheory.BVBFV.MasterEquationFree
import Canon.Lemmas.QuantisationTheory.BVBFV.StateNaturality.Transported
import Canon.Lemmas.FurtherProofs.Refutations.GluingDifference.GluedValues

/-!
# Glued states where one piece has no residual fields

If the first piece has no residual fields, a glued state is a non-zero constant times the value at
one of a functional which, on boundary fields of the first piece, is a contraction along the seam
of the sums over graphs.

## Main results

* `FurtherProofs.exists_gluedState`: the glued state as a contraction along the seam.
-/

open scoped Manifold ContDiff Classical
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.GluedState
open FieldTheoryResults.BVBFV hiding pairingSign

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs

variable {n : ℕ}

/-- A torsion factor is not zero. -/
theorem ne_zero_of_isTorsionFactor {P : PolarisedManifold n} {g : GaugeFixing P}
    {c : ResidualBases g} {N : ℕ} {κ : LaurentSeries ℂ}
    (h : FieldTheoryResults.BVBFV.IsTorsionFactor c N κ) : κ ≠ 0 := by
  obtain ⟨k, b, t, -, ht, rfl⟩ := h
  exact HahnSeries.single_ne_zero (pow_ne_zero _ (mul_ne_zero
    (mul_ne_zero ((Complex.cpow_ne_zero_iff).2 (Or.inl (Complex.ofReal_ne_zero.2 (by positivity))))
      ((Complex.cpow_ne_zero_iff).2 (Or.inl (by simp))))
    (Complex.ofReal_ne_zero.2 ht.pos.ne')))

variable {P₁ P₂ P : PolarisedManifold n} {ι : Type} [Fintype ι]

section Change

variable {g g' : GaugeFixing P} {u : ResidualBases g} {d : ResidualBases g'}
  {M : Bool → d.gaugeData.Res → u.gaugeData.Res → ℝ} {V : Interaction n P.M ι}
  (hM : IsResidualReduction (ResidualSpace.ofBases u) (ResidualSpace.ofBases d) M)
  {Ψ : List (d.gaugeData.variables ι).Point → StateRing} {κ : LaurentSeries ℂ}
  (h : ∃ L, IsFibreIntegral n P.aPart u.gaugeData.deg d.gaugeData.deg (componentMatrix ι M) L
    ((ResidualSpace.ofBases u).state V) Ψ κ)
include hM h

/-- **The state in other bases** is the state of the transported bases. -/
theorem eq_feynmanState_transported :
    Ψ = feynmanState V (transportedBases d g).gaugeData P.orientation P.boundaryOrientation := by
  have hst : (ResidualSpace.ofBases u).state V =
      feynmanState V u.gaugeData P.orientation P.boundaryOrientation :=
    MasterEquationFree.state_eq_feynmanState V _ fun _ _ => rfl
  rw [isFibreIntegral_ofBases hM (F := (ResidualSpace.ofBases u).state V)
    (hst ▸ feynmanState_mem_formalFunctionals (ResidualSpace.ofBases u).deg_le
      (feynmanStateConverges (ResidualSpace.ofBases u) V)) h, hst,
    comap_transition_feynmanState_transported]

/-- **The state in other bases** has the same values on boundary fields and the same Laplacian
there. -/
theorem transportedBases_values (k : List (Σ c : FieldKind ι, KindForms n P.N P.aPart c)) :
    let S := feynmanState V u.gaugeData P.orientation P.boundaryOrientation
    let S' := feynmanState V (transportedBases d g).gaugeData P.orientation P.boundaryOrientation
    S' (k.map (fieldPoint _)) = S (k.map (fieldPoint _)) ∧
      ∑ i, ∑ t, pairingSign n ((transportedBases d g).gaugeData.deg t) •
          S' (unitPoint _ (false, i, t) :: unitPoint _ (true, i, t) :: k.map (fieldPoint _)) =
        ∑ i, ∑ r, pairingSign n (u.gaugeData.deg r) •
          S (unitPoint _ (false, i, r) :: unitPoint _ (true, i, r) :: k.map (fieldPoint _)) := by
  intro S S'
  have hS : (ResidualSpace.ofBases u).state V = S :=
    MasterEquationFree.state_eq_feynmanState V _ fun _ _ => rfl
  have hS' : Ψ = S' := eq_feynmanState_transported hM h
  rw [hS, hS'] at h
  have hcard : Fintype.card (Bool × ι × d.gaugeData.Res) =
      Fintype.card (Bool × ι × u.gaugeData.Res) := by
    have : Fintype.card d.gaugeData.Res = Fintype.card u.gaugeData.Res :=
      Fintype.card_congr (resEquiv u d)
    simp only [Fintype.card_prod, this]
  refine ⟨fibreIntegral_fields hcard h k, fibreIntegral_laplacian hcard h k
    (feynmanState_mem_formalFunctionals (ResidualSpace.ofBases u).deg_le
      (feynmanStateConverges (ResidualSpace.ofBases u) V)) (fun x y hy => ?_)
    (coordinatePairing_image hM)⟩
  rw [componentMatrix_eq]
  exact componentVector_eq_zero x.1 x.2.1 (fun r hr => hM.1 x.1 x.2.2 r hr) y hy

end Change

/-- **A glued state where the first piece has no residual fields**: a non-zero constant times the
value at one of a functional which is, on boundary fields of the first piece, a contraction along
the seam of the sums over graphs, and so is its Laplacian. -/
theorem exists_gluedState (hn : n ≠ 0) [hd : DecidableEq ι]
    {V : ∀ P : PolarisedManifold n, Interaction n P.M ι} {G : BoundaryGluing P₁ P₂ P}
    {g₁ : GaugeFixing P₁} [Subsingleton (ResidualBases g₁)] {u₁ : ResidualBases g₁}
    [IsEmpty u₁.gaugeData.Res] {g₂ : GaugeFixing P₂} {u₂ : ResidualBases g₂} {g : GaugeFixing P}
    {c : ResidualBases g} {φ : List (c.gaugeData.variables ι).Point → LaurentSeries ℂ}
    (h : IsGluedNormalisedState V G (ResidualSpace.ofBases u₁) (ResidualSpace.ofBases u₂) c φ) :
    ∃ (d : ResidualBases g₂) (κ : LaurentSeries ℂ)
      (Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing)
      (f : List (c.gaugeData.variables ι).Point → LaurentSeries ℂ)
      (w : List (u₁.gaugeData.variables ι).Point →
        List (d.gaugeData.variables ι).Point → StateRing),
      let S₁ := feynmanState (V P₁) u₁.gaugeData P₁.orientation P₁.boundaryOrientation
      let S₂ := feynmanState (V P₂) u₂.gaugeData P₂.orientation P₂.boundaryOrientation
      let S := feynmanState (V P₂) d.gaugeData P₂.orientation P₂.boundaryOrientation
      κ ≠ 0 ∧ φ = κ • f ∧ IsValueAtOne Ψ₀ f ∧
        (∀ a a', IsCompositeSeamContraction G S₁ S a a' (w a a')) ∧
        (∀ k : List (SideField P₁ ι),
          let l := k.map fun a => (fieldPoint _ a.toField : (u₁.gaugeData.variables ι).Point)
          Ψ₀ (k.map fun a => fieldPoint _ (a.outer G).toField) = w l [] ∧
          ∑ i, ∑ t, pairingSign n (c.gaugeData.deg t) • Ψ₀ (unitPoint _ (false, i, t) ::
              unitPoint _ (true, i, t) :: k.map fun a => fieldPoint _ (a.outer G).toField) =
            koszulSign StateRing (-1) ((u₁.gaugeData.variables ι).listDegree l) *
              ∑ i, ∑ r, pairingSign n (d.gaugeData.deg r) •
                w l [unitPoint _ (false, i, r), unitPoint _ (true, i, r)]) ∧
        ∀ k : List (Σ c : FieldKind ι, KindForms n P₂.N P₂.aPart c),
          S (k.map (fieldPoint _)) = S₂ (k.map (fieldPoint _)) ∧
          ∑ i, ∑ t, pairingSign n (d.gaugeData.deg t) •
              S (unitPoint _ (false, i, t) :: unitPoint _ (true, i, t) :: k.map (fieldPoint _)) =
            ∑ i, ∑ r, pairingSign n (u₂.gaugeData.deg r) •
              S₂ (unitPoint _ (false, i, r) :: unitPoint _ (true, i, r) ::
                k.map (fieldPoint _)) := by
  obtain rfl : hd = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  obtain ⟨gf₁, gf₂, c₁, c₂, M₁, M₂, hM₁, hM₂, b₁, b₂, b, Θ, hb₁, hb₂, hb, hΘ, κ₁, κ₂, ε₁, ε₂, κ₀,
    Ψ₁, Ψ₂, F, Ψ₀, f, hκ₁, hκ₂, hΨ₁, hΨ₂, hF, hΨ₀, hf, rfl⟩ := h
  have hne : ∀ {Q : PolarisedManifold n} {gu gd : GaugeFixing Q} {u : ResidualBases gu}
      {d : ResidualBases gd} {M : Bool → d.gaugeData.Res → u.gaugeData.Res → ℝ}
      {Ψ : List (d.gaugeData.variables ι).Point → StateRing} {κ ε : LaurentSeries ℂ},
      IsResidualReduction (ResidualSpace.ofBases u) (ResidualSpace.ofBases d) M →
      (ResidualSpace.ofBases u).IsTorsionFactor ι κ →
      (∃ L, IsFibreIntegral n Q.aPart u.gaugeData.deg d.gaugeData.deg (componentMatrix ι M) L
        ((ResidualSpace.ofBases u).state (V Q)) Ψ ε) → κ * ε ≠ 0 := fun hM hκ hΨ =>
    ne_zero_of_isTorsionFactor
      ((isTorsionFactor_ofBases_iff ι).1 (isTorsionFactor_mul_fibreConstant hM hκ hΨ))
  have hκ₀ : κ₀ ≠ 0 := fibreConstant_ne_zero (identificationMatrix_eq_zero hb₁ hb₂ hΘ) hΨ₀
  have hκ := mul_ne_zero (mul_ne_zero (hne hM₁ hκ₁ hΨ₁) (hne hM₂ hκ₂ hΨ₂)) hκ₀
  have hvalues := transportedBases_values hM₂ hΨ₂
  obtain rfl := eq_feynmanState_transported hM₁ hΨ₁
  obtain rfl := eq_feynmanState_transported hM₂ hΨ₂
  obtain rfl : u₁ = transportedBases c₁ g₁ := Subsingleton.elim _ _
  set d₁ := transportedBases c₁ g₁
  set d₂ := transportedBases c₂ g₂
  have hFd : IsCompositeSeamPairing (c₁ := d₁) (c₂ := d₂) G
      (feynmanState (V P₁) d₁.gaugeData P₁.orientation P₁.boundaryOrientation)
      (feynmanState (V P₂) d₂.gaugeData P₂.orientation P₂.boundaryOrientation) F := by
    obtain ⟨hm, r₁, r₂, hr, hl⟩ := hF
    refine ⟨hm, r₁, r₂, fun x => ?_, fun l => ?_⟩
    · have h := hr x
      rcases x with ⟨⟨_ | _, i, j | j⟩ | ⟨a, I, q⟩, v⟩ <;> exact h
    · obtain ⟨w', hw', h0, hsum⟩ := hl l
      exact ⟨w', fun s hs hsp => by
        have h := hw' s hs hsp
        unfold IsCompositeSeamContraction IsSeamKernelB IsSeamKernelA at h ⊢
        exact h, h0, hsum⟩
  have hM : identificationMatrix c₁ c₂ c ι Θ = identificationMatrix d₁ d₂ c ι Θ := by
    funext x y
    rcases x with ⟨_ | _, i, p, j⟩ <;> rcases y with ⟨_ | _, i', ⟨p', j'⟩ | ⟨p', j'⟩⟩ <;> rfl
  rw [hM] at hΨ₀
  obtain ⟨w, hw, hwv⟩ := exists_gluedValues (c₁ := d₁) (c₂ := d₂) hn hb₁ hb₂ hb hΘ hFd hΨ₀
  exact ⟨d₂, _, Ψ₀, f, w, hκ, rfl, hf, hw, hwv, hvalues⟩

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
