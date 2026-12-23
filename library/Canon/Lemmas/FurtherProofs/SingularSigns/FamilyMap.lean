/-
The map of a family of metrics on the Floer complexes of links with an arc, from signs.
-/
import Canon.InstantonFloer.FamilyCount
import Canon.Lemmas.FurtherProofs.SingularSigns.CobordismMap

/-!
# The map of a family of metrics from signs

The map of a family of metrics on a cobordism counts isolated solutions for all parameters between
framed critical points.  Suppose that the framings of the critical points have signs, and that the
solutions have signs that compare the framings of their two ends.  Then the map is given by the
numbers of solutions, counted with signs.

## Main result

* `SingularInstanton.HasFamilySigns.chainMap_apply`
-/

open scoped Quaternion
open Metric (sphere)

noncomputable section

namespace SingularInstanton

open TranslationFamily

variable {K : ℕ} {I : Finset (Fin K)} {hI : I.Nonempty} {W : (Fin K → ℝ) → ℝ → Set ℍ[ℝ]}
  {G : (Fin K → ℝ) → Gram4} {P : (Fin K → ℝ) → ℝ → Form → Form} {B : (Fin K → ℝ) → PairPath}
  {J : (Fin K → ℝ) → Gram4} {χ : Fin K → ℍ[ℝ] → ℝ} {n₁ n₀ : ℕ}
  {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
  {J₁ : TangentField Γ₁.link} {a₀ : AuxData Γ₀ M₀} {J₀ : TangentField Γ₀.link} {C₁ C₀ : Type}

variable (hI W G P B χ a₁ a₀) in
/-- The pair `O` of a parameter and an orbit is one of isolated solutions from `β₁` to `β₀`. -/
def IsFamilyPoint (β₁ β₀ : Form) (O : parameterSpace I × Set PairPath) : Prop :=
  ∃ A, TranslationFamily.IsIsolated I hI W G P B χ a₁ a₀ O.1 β₁ β₀ A ∧
    O.2 = cobordismGaugeOrbit (W O.1) A

variable (hI W G P B J χ a₁ J₁ a₀ J₀) in
/-- The isolated solutions over a family of metrics have signs: `ε` is the sign of a pair of a
parameter and an orbit, and `n s t` is the sum of the signs of those from `s` to `t`.  For the
I-orientation that the almost complex structure gives the official sign compares the orientations of
the two limits. -/
structure HasFamilySigns (cls₁ : Form → C₁) (cls₀ : Form → C₀)
    (σ₁ σ₀ : Form → Border PairPath PairPath → ℤ) (ε : parameterSpace I × Set PairPath → ℤ)
    (n : C₁ → C₀ → ℤ) : Prop where
  hasSign_iff {β₁ β₀ τ A o₁ o₀ τ₁ τ₀ σ} :
    TranslationFamily.IsIsolated I hI W G P B χ a₁ a₀ τ β₁ β₀ A →
    o₁ ∈ endOrientations a₁ J₁ a₁.basepoint ×ˢ endOrientations a₁ J₁ β₁ →
    o₀ ∈ endOrientations a₀ J₀ a₀.basepoint ×ˢ endOrientations a₀ J₀ β₀ → τ₁ ∈ o₁.1 → τ₀ ∈ o₀.1 →
    (HasSign I hI W G P B χ a₁ J₁ a₀ J₀ (complexOrientation I hI W G P B J a₁ J₁ a₀ J₀ τ₁ τ₀ τ)
      β₁ β₀ o₁ o₀ τ A σ ↔ HasProductSign (W τ) (G τ) (P τ)
        (orthogonalStructure (J τ) (G τ) (lower I hI τ) (upper I hI τ) J₁.toFun J₀.toFun) A
        {border I hI W G P χ τ A} o₁.2 o₀.2 (pointWeight (I.erase (I.min' hI)).card * σ))
  finite (s : C₁) (t : C₀) : {O | ∃ β₁ β₀,
    IsFamilyPoint hI W G P B χ a₁ a₀ β₁ β₀ O ∧ cls₁ β₁ = s ∧ cls₀ β₀ = t}.Finite
  isUnit {β₁ β₀ O} : IsFamilyPoint hI W G P B χ a₁ a₀ β₁ β₀ O → IsUnit (ε O)
  hasTransportSign_iff {β₁ β₀ τ A b₁ b₀ σ} :
    TranslationFamily.IsIsolated I hI W G P B χ a₁ a₀ τ β₁ β₀ A →
    (cylinderData Γ₁.complement a₁.metric).IsFraming (endOperator Γ₁.complement a₁.metric
      a₁.perturbation (unitField a₁.metric J₁.toFun) β₁) b₁ →
    (cylinderData Γ₀.complement a₀.metric).IsFraming (endOperator Γ₀.complement a₀.metric
      a₀.perturbation (unitField a₀.metric J₀.toFun) β₀) b₀ →
    (HasTransportSign (W τ) (G τ) (P τ)
      (orthogonalStructure (J τ) (G τ) (lower I hI τ) (upper I hI τ) J₁.toFun J₀.toFun) (fun T =>
        (border I hI W G P χ τ A).append (b₁.transport (shift (-T)) (shift T))) b₀ A σ ↔
        σ = (border I hI W G P χ τ A).productSign b₁ * (pointWeight (I.erase (I.min' hI)).card *
          (σ₁ β₁ b₁ * σ₀ β₀ b₀ * ε (τ, cobordismGaugeOrbit (W τ) A))))
  eq_sum (s : C₁) (t : C₀) : n s t = ∑ᶠ O ∈ {O | ∃ β₁ β₀,
    IsFamilyPoint hI W G P B χ a₁ a₀ β₁ β₀ O ∧ cls₁ β₁ = s ∧ cls₀ β₀ = t}, ε O

variable {cls₁ : Form → C₁} {cls₀ : Form → C₀} {σ₀₁ σ₀₀ : Border PairPath PairPath → ℤ}
  {σ₁ σ₀ : Form → Border PairPath PairPath → ℤ} {ε : parameterSpace I × Set PairPath → ℤ}
  {n : C₁ → C₀ → ℤ}

/-- **The map of a family of metrics** is given by the numbers of solutions, up to one sign. -/
theorem HasFamilySigns.chainMap_apply [Finite C₀]
    (hn : HasFamilySigns hI W G P B J χ a₁.tame J₁ a₀.tame J₀ cls₁ cls₀ σ₁ σ₀ ε n)
    (h₁ : IsOriented Γ₁.complement a₁.tame.metric M₁ a₁.tame.perturbation
      (unitField a₁.tame.metric J₁.toFun) a₁.tame.basepoint cls₁ σ₀₁ σ₁)
    (h₀ : IsOriented Γ₀.complement a₀.tame.metric M₀ a₀.tame.perturbation
      (unitField a₀.tame.metric J₀.toFun) a₀.tame.basepoint cls₀ σ₀₀ σ₀)
    {e₁ : FloerChain a₁ J₁ ≃+ (C₁ →₀ ℤ)}
    (he₁ : ∀ p : Generator Γ₁.complement a₁.tame.metric M₁ a₁.tame.perturbation
      (unitField a₁.tame.metric J₁.toFun) a₁.tame.basepoint,
        e₁ (QuotientAddGroup.mk (Finsupp.single p 1)) =
          Finsupp.single (cls₁ p.1.1) (p.sign σ₀₁ σ₁))
    {e₀ : FloerChain a₀ J₀ ≃+ (C₀ →₀ ℤ)}
    (he₀ : ∀ p : Generator Γ₀.complement a₀.tame.metric M₀ a₀.tame.perturbation
      (unitField a₀.tame.metric J₀.toFun) a₀.tame.basepoint,
        e₀ (QuotientAddGroup.mk (Finsupp.single p 1)) =
          Finsupp.single (cls₀ p.1.1) (p.sign σ₀₀ σ₀)) {τ₁ τ₀ : Border PairPath PairPath}
    (hτ₁ : (cylinderData Γ₁.complement a₁.tame.metric).IsFraming (endOperator Γ₁.complement
      a₁.tame.metric a₁.tame.perturbation (unitField a₁.tame.metric J₁.toFun) a₁.tame.basepoint) τ₁)
    (hτ₀ : (cylinderData Γ₀.complement a₀.tame.metric).IsFraming (endOperator Γ₀.complement
      a₀.tame.metric a₀.tame.perturbation (unitField a₀.tame.metric J₀.toFun) a₀.tame.basepoint) τ₀)
    (x : FloerChain a₁ J₁) :
    e₀ (chainMap I hI W G P B J χ τ₁ τ₀ x) = (σ₀₁ τ₁ * σ₀₀ τ₀) • Finsupp.liftAddHom
      (fun s => zmultiplesHom (C₀ →₀ ℤ) (Finsupp.equivFunOnFinite.symm (n s))) (e₁ x) := by
  have k₁ : (cylinderData Γ₁.complement a₁.tame.metric).HasFramingSigns (endOperator Γ₁.complement
    a₁.tame.metric a₁.tame.perturbation (unitField a₁.tame.metric J₁.toFun) a₁.tame.basepoint)
      σ₀₁ := ⟨h₁.isUnit_base, h₁.hasRelSign_base⟩
  have k₀ : (cylinderData Γ₀.complement a₀.tame.metric).HasFramingSigns (endOperator Γ₀.complement
    a₀.tame.metric a₀.tame.perturbation (unitField a₀.tame.metric J₀.toFun) a₀.tame.basepoint)
      σ₀₀ := ⟨h₀.isUnit_base, h₀.hasRelSign_base⟩
  have hu (b b' : Border PairPath PairPath) : b.productSign b' ≠ 0 := pow_ne_zero _ (by decide)
  have hw (d : ℕ) : pointWeight d ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide))
  have h : HasPointSigns Γ₁.complement Γ₀.complement a₁.tame.metric a₀.tame.metric M₁ M₀
      a₁.tame.perturbation a₀.tame.perturbation (unitField a₁.tame.metric J₁.toFun)
      (unitField a₀.tame.metric J₀.toFun) (IsFamilyPoint hI W G P B χ a₁.tame a₀.tame)
      (fun β b β' b' (O : parameterSpace I × Set PairPath) σ =>
        O ∈ moduliSpace I hI W G P B a₁.tame a₀.tame β β' ∧ ∃ A o₁ o₀,
          O.2 = cobordismGaugeOrbit (W O.1) A ∧ (τ₁, b) ∈ o₁.1 ×ˢ o₁.2 ∧ (τ₀, b') ∈ o₀.1 ×ˢ o₀.2 ∧
            HasSign I hI W G P B χ a₁.tame J₁ a₀.tame J₀
              (complexOrientation I hI W G P B J a₁.tame J₁ a₀.tame J₀ τ₁ τ₀ O.1)
              β β' o₁ o₀ O.1 A σ)
      cls₁ cls₀ σ₁ σ₀ ε n := by
    have hc {β β' τ A} : TranslationFamily.IsIsolated I hI W G P B χ a₁.tame a₀.tame τ β β' A →
        β ∈ criticalSet Γ₁.complement a₁.tame.metric M₁ a₁.tame.perturbation ∧
          β' ∈ criticalSet Γ₀.complement a₀.tame.metric M₀ a₀.tame.perturbation :=
      fun ⟨⟨⟨_, _, h, _, h', _⟩, _⟩, _⟩ => ⟨h.1, h'.1⟩
    refine ⟨fun ⟨A, h, _⟩ => hc h, hn.finite, hn.isUnit,
      fun _ _ ⟨_, A, _, _, hO, _, _, h⟩ => ⟨A, h.1, hO⟩, fun {β b β' b' O σ} h hb hb' => ?_,
      hn.eq_sum⟩
    obtain ⟨τ, O⟩ := O
    obtain ⟨A, h1, hO⟩ := h
    obtain rfl : O = cobordismGaugeOrbit (W τ) A := hO
    constructor
    · rintro ⟨-, A', o₁, o₀, hO', ⟨ht₁, hbo⟩, ⟨ht₀, hbo'⟩, h2⟩
      have h3 := (hn.hasTransportSign_iff h2.1 hb hb').1
        ((hn.hasSign_iff h2.1 h2.2.2.1.1 h2.2.2.1.2 ht₁ ht₀).1 h2 _ rfl b hbo b' hbo')
      rw [← show cobordismGaugeOrbit (W τ) A = cobordismGaugeOrbit (W τ) A' from hO'] at h3
      exact mul_left_cancel₀ (hw _) (mul_left_cancel₀ (hu _ _) h3)
    · rintro rfl
      obtain ⟨hβ, hβ'⟩ := hc h1
      have q₁ : (cylinderData Γ₁.complement a₁.tame.metric).HasFramingSigns (endOperator
        Γ₁.complement a₁.tame.metric a₁.tame.perturbation (unitField a₁.tame.metric J₁.toFun) β)
          (σ₁ β) := ⟨h₁.isUnit hβ, h₁.hasRelSign hβ⟩
      have q₀ : (cylinderData Γ₀.complement a₀.tame.metric).HasFramingSigns (endOperator
        Γ₀.complement a₀.tame.metric a₀.tame.perturbation (unitField a₀.tame.metric J₀.toFun) β')
          (σ₀ β') := ⟨h₀.isUnit hβ', h₀.hasRelSign hβ'⟩
      obtain ⟨o₁, ho₁, hbo⟩ := q₁.exists_mem_orientations hb
      obtain ⟨o₀, ho₀, hbo'⟩ := q₀.exists_mem_orientations hb'
      obtain ⟨t₁, ht₁, hbt⟩ := k₁.exists_mem_orientations hτ₁
      obtain ⟨t₀, ht₀, hbt'⟩ := k₀.exists_mem_orientations hτ₀
      refine ⟨h1.1.1, A, (t₁, o₁), (t₀, o₀), rfl, ⟨hbt, hbo⟩, ⟨hbt', hbo'⟩, (hn.hasSign_iff
        (o₁ := (t₁, o₁)) (o₀ := (t₀, o₀)) h1 ⟨⟨ht₁, .inr fun _ _ _ => rfl⟩, ho₁, .inl hβ⟩
          ⟨⟨ht₀, .inr fun _ _ _ => rfl⟩, ho₀, .inl hβ'⟩ hbt hbt').2 ?_⟩
      rintro _ rfl u hu u' hu'
      obtain ⟨h2, h3⟩ := q₁.eq_of_mem ho₁ hu hbo
      obtain ⟨h4, h5⟩ := q₀.eq_of_mem ho₀ hu' hbo'
      rw [hn.hasTransportSign_iff h1 h2 h4, h3, h5]
  refine Eq.trans (congrArg (fun N => e₀ (countHom N x)) ?_)
    (h.countHom_apply h₁ h₀ he₁ he₀ hτ₁ hτ₀ x)
  funext p q O σ
  refine propext (and_congr_right fun hp => and_congr_right fun hq => ?_)
  rw [← hp, ← hq]

end SingularInstanton
