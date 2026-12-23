/-
The operator `∂̄ + ∂̄*` of a connection over the cylinder of an end.
-/
import Canon.Lemmas.InstantonFloer.EndFraming
import Canon.Lemmas.InstantonFloer.PerturbationSpace
import Canon.Lemmas.InstantonFloer.SingularDolbeault.Reading
import Canon.Lemmas.FurtherNotions.InstantonSigns.Between
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MovedOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.UnperturbedLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ValueTerms
import Canon.Lemmas.FurtherProofs.SingularCobordism.Cylinder
import Canon.Lemmas.FurtherProofs.SingularForms.Gauge
import Canon.Lemmas.FurtherProofs.SingularForms.UnitField
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismStructure

/-!
# The operator `∂̄_β + ∂̄_β*` over a cylinder

With an almost complex structure that does not depend on the time the operator `∂̄_β + ∂̄_β*` of a
connection `β` of an end is an evolution operator over the cylinder over the orbifold.  Its term of
order zero is made from the term of the linearised equation without a perturbation.

## Main results

* `FurtherProofs.Orbifold.IsSphere.isTermOf_zero`: the slice term of the perturbation zero.
* `FurtherProofs.Orbifold.IsSphere.isLineOnTests_dolbeaultOperator`: **the operator** on smooth
  sections with compact support.
-/

open scoped BoundedContinuousFunction Manifold Matrix Quaternion
open MeasureTheory Set SingularInstanton
open FurtherProofs.InstantonKnot (ImaginaryForm consForm fieldForm formProduct imaginaryPair
  readPair readValue scalarPart)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {N : SliceDatum (𝓡 3)} {v : N.UnitForm} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ β : Form}
  {r : N.Slice → ℍ[ℝ]} {w : Fin 3 → ℍ[ℝ] → ℝ} {J : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ} {ε : ℝ}

/-- Without a perturbation the slice term is zero. -/
theorem IsSphere.isTermOf_zero (h : IsSphere V G A₀ R N.bundle r) :
    IsTermOf V R r G A₀ (fun _ => 0) (0 : SliceTerm N.bundle) := by
  intro B _ x _
  rw [variation_const h.isReading.isOpen h.eq_inter_sphere]
  refine PiLp.ext fun i => ?_
  simp [InstantonKnot.readForm, starTwo]
  rfl

/-- Over a cylinder pairs of a function and a self-dual form are read as one-forms. -/
private theorem readValue_productGram (u : PairPath) (p : ℝ × N.Slice) :
    readValue (fun _ x => productGram (R x)) (Prod.map id r) u p =
      consForm 3 ℍ[ℝ] (readPair R r (u p.1) p.2) := by
  refine PiLp.ext (Fin.cases ?_ fun i => ?_)
  · rfl
  · simp [readValue, readPair, InstantonKnot.readForm, productGram]

private theorem toForm_eq {a : ImaginaryForm 4} {c : ℝ}
    {q : WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])} (h : (imaginaryPair a).1 = c • q) :
    InstantonKnot.toForm a = c • consForm 3 ℍ[ℝ] q :=
  ((consForm 3 ℍ[ℝ]).apply_symm_apply _).symm.trans ((congrArg _ h).trans (map_smul _ _ _))

/-- The complex linear part of a map that keeps only the functions, on pairs with a weight. -/
private theorem ae_imaginaryPair_add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {P I : Lp (ImaginaryForm 4) 2 μ → Lp (ImaginaryForm 4) 2 μ}
    {i : X → (PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) →ₗ[ℝ] PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
    (hP : ∀ f, ∀ᵐ x ∂μ, P f x = functionPart (f x))
    (hI : ∀ f, ∀ᵐ x ∂μ, InstantonKnot.toForm (I f x) = i x (InstantonKnot.toForm (f x)))
    {f g : Lp (ImaginaryForm 4) 2 μ} {ρ : X → ℝ}
    {c a b : X → WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])}
    (hf : ∀ᵐ x ∂μ, (imaginaryPair (f x)).1 = ρ x • a x)
    (hg : ∀ᵐ x ∂μ, (imaginaryPair (g x)).1 = ρ x • b x)
    (h : ∀ᵐ x ∂μ, consForm 3 ℍ[ℝ] (c x) = consForm 3 ℍ[ℝ] (a x) +
      (scalarPart (consForm 3 ℍ[ℝ] (b x) - consForm 3 ℍ[ℝ] (a x)) +
        i x (scalarPart (i x (consForm 3 ℍ[ℝ] (b x) - consForm 3 ℍ[ℝ] (a x)))))) :
    ∀ᵐ x ∂μ, (imaginaryPair ((f + (P (g - f) + I (P (I (g - f))))) x)).1 = ρ x • c x := by
  filter_upwards [hf, hg, h, Lp.coeFn_sub g f,
    ae_toForm_add (i := fun x => i x) hP hI f (g - f)] with x h1 h2 h3 h4 h5
  have h6 : InstantonKnot.toForm ((g - f) x) =
      ρ x • (consForm 3 ℍ[ℝ] (b x) - consForm 3 ℍ[ℝ] (a x)) :=
    (congrArg InstantonKnot.toForm h4).trans ((map_sub InstantonKnot.toForm _ _).trans
      ((congrArg₂ (· - ·) (toForm_eq h2) (toForm_eq h1)).trans (smul_sub _ _ _).symm))
  rw [h6, toForm_eq h1] at h5
  simp only [map_smul, ← smul_add, ← h3] at h5
  exact (congrArg (consForm 3 ℍ[ℝ]).symm h5).trans
    ((map_smul _ _ _).trans (congrArg _ ((consForm 3 ℍ[ℝ]).symm_apply_apply _)))
private theorem sub_eq_add_apply {X : Type*} [AddCommGroup X] {p : X → X} {D C L D' C' L' j : X}
    (hD : D' = D - j) (hC : C' = C - j) (hL : L' = L - j) (h : D = C + p (L - C)) :
    D' = C' + p (L' - C') := by
  rw [hD, hC, hL, h, sub_sub_sub_cancel_right, add_sub_right_comm]

/-- The complex linear part of the map that keeps only the functions. -/
private def averagedFunction (v : N.UnitForm) (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) :
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume :=
  N.valueTerm (.const ℝ N.functionPart) f +
    v.lpStructure (N.valueTerm (.const ℝ N.functionPart) (v.lpStructure f))

/-- The operator `∂̄ + ∂̄*` with a weight. -/
private theorem line_dolbeaultPart_sub (v : N.UnitForm) (γ : N.ZeroTerm) (ε : ℝ) (K) :
    N.line (.const ℝ (v.dolbeaultPart γ - ε • .id ℝ _)) K =
      N.line (.const ℝ (v.complexPart γ - ε • .id ℝ _)) K +
        averagedFunction v (N.line (.const ℝ (γ - ε • .id ℝ _)) K -
          N.line (.const ℝ (v.complexPart γ - ε • .id ℝ _)) K) :=
  sub_eq_add_apply (DFunLike.congr_fun (SliceDatum.line_sub_smul (v.dolbeaultPart γ) ε) K)
    (DFunLike.congr_fun (SliceDatum.line_sub_smul (v.complexPart γ) ε) K)
    (DFunLike.congr_fun (SliceDatum.line_sub_smul γ ε) K)
    (DFunLike.congr_fun (v.line_dolbeaultPart γ) K)

private theorem ae_toForm_lpStructure (v : N.UnitForm)
    (f : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume) : ∀ᵐ p ∂N.frame.cylinder.volume,
      InstantonKnot.toForm (v.lpStructure f p) =
        -formProduct ℍ[ℝ] (fieldForm (v.toFun p.2)) (InstantonKnot.toForm (f p)) := by
  filter_upwards [v.coeFn_valueTerm f] with x h1
  exact (congrArg InstantonKnot.toForm h1).trans ((map_neg InstantonKnot.toForm _).trans
    (congrArg Neg.neg (InstantonKnot.toForm_imaginaryProduct _ _)))

section Pointwise

variable (h : IsSphere V G A₀ R N.bundle r)
  (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x)
  (hJ : ∀ x ∈ V, J x * J x = -1 ∧ IsPositive (J x) ∧
    (J x)ᵀ * productGram (G x) * J x = productGram (G x))
  (hJw : ∀ u : Pair, restrict V (applyMatrix (fun x => -(J x)ᵀ) u) =
    restrict V (complexStructure G w u))
include h hv hJ hJw

/-- The operator in the orthonormal frame. -/
private theorem readPair_dolbeaultOperator {φ : PairPath}
    (hφ : φ ∈ (cylinderData V G).testSections) {p : ℝ × N.Slice} (hp : r p.2 ∈ V) :
    let I' := fun a => -formProduct ℍ[ℝ] (fieldForm (v.toFun p.2)) a
    let c := consForm 3 ℍ[ℝ] (readPair R r
      (transitionOperator V G (fun _ => 0) w (fun _ => β) (fun _ => 1) φ p.1) p.2)
    let d := consForm 3 ℍ[ℝ] (readPair R r
      (transitionOperator V G (fun _ => 0) w (fun _ => β) (fun _ => 0) φ p.1) p.2) - c
    consForm 3 ℍ[ℝ] (readPair R r (dolbeaultOperator (fun _ => V) (fun _ x => productGram (G x))
      (fun _ => J) (fun _ => (0, β)) φ p.1) p.2) = c + (scalarPart d + I' (scalarPart (I' d))) := by
  intro I' c d
  have h1 (s : ℝ → ℝ) : deformedOperator (fun _ => V) (fun _ x => productGram (G x)) 0 (fun _ => J)
      (fun _ => (0, β)) s φ = transitionOperator V G (fun _ => 0) w (fun _ => β) s φ := by
    have h2 (B : Form) : variation V (fun _ => (0 : ℝ)) B = 0 :=
      variation_const h.isReading.isOpen h.eq_inter_sphere 0 B
    have h3 := EndFraming.deformedOperator_eq (V := V) (g := G) (f := fun _ => 0) (A := fun _ => β)
      (h.isReading.isOpen.preimage continuous_snd)
      (fun x hx => mem_sphere_zero_iff_norm.1 (h.eq_inter_sphere.le hx).2)
      (fun x hx => (h.isReading.posDef hx).1) (G := fun x => productGram (G x)) (fun _ _ => rfl)
      (fun x => h.isReading.posDef) hJw (fun x hx => (hJ x hx).1) (fun u _ t x _ k => by
        simp [h2]) s hφ
    refine Eq.trans ?_ h3
    have h4 : (fun (_ : ℝ) B => starTwo G (variation V (fun _ => (0 : ℝ)) B)) = 0 := by
      funext t B k x
      simp [h2, starTwo]
    rw [h4]
  have e : (Prod.map id r ∘ proj) (lift (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) p) = (p.1, r p.2) :=
    congrArg (Prod.map id r) (proj_lift p)
  have h5 (u : PairPath) : readValue (fun _ x => productGram (R x)) (Prod.map id r ∘ proj) u
      (lift (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) p) = consForm 3 ℍ[ℝ] (readPair R r (u p.1) p.2) :=
    (congrArg (readValue _ (Prod.map id r) u) (proj_lift p)).trans (readValue_productGram u p)
  have h6 := readValue_dolbeaultOperator (J := fun _ => J) (y := lift p)
    h.isCobordismReading_cylinder (by rwa [e]) (by rw [e]; exact (hJ _ hp).1)
    (by rw [e]; exact (hJ _ hp).2.1) (by rw [e]; exact (hJ _ hp).2.2) (fun _ => (0, β)) φ
  have h7 : structureForm (fun _ x => productGram (G x)) (fun _ x => productGram (R x)) (fun _ => J)
      (Prod.map id r ∘ proj) (lift (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) p) = v.toFun p.2 := by
    refine (structureForm_eq_readField e rfl rfl fun u k => ?_).trans (hv _ hp).symm
    have h8 := congrFun (congrFun (congrArg Prod.snd (hJw u)) k) (r p.2)
    simpa [SingularInstanton.restrict, hp] using h8
  have h8 : cobordismOperator (fun _ => V) (fun _ x => productGram (G x)) 0 (fun _ => (0, β)) φ =
      deformedOperator (fun _ => V) (fun _ x => productGram (G x)) 0 (fun _ => J)
        (fun _ => (0, β)) (fun _ => 0) φ := by
    funext t
    simp [deformedOperator]
  rw [h7, h8, h1, h1] at h6
  simp only [h5] at h6
  exact h6

/-- The operator over the cylinder, if the linearised equation has the term `γ`. -/
private theorem isLineOnTests_of_parts {γ : N.ZeroTerm} (h₀ : IsLineOnTests V G R r ε
      (transitionOperator V G (fun _ => 0) w (fun _ => β) fun _ => 0) (.const ℝ (γ - ε • .id ℝ _)))
    (h₁ : IsLineOnTests V G R r ε (transitionOperator V G (fun _ => 0) w (fun _ => β) fun _ => 1)
      (.const ℝ (v.complexPart γ - ε • .id ℝ _))) :
    IsLineOnTests V G R r ε (dolbeaultOperator (fun _ => V) (fun _ x => productGram (G x))
      (fun _ => J) fun _ => (0, β)) (.const ℝ (v.dolbeaultPart γ - ε • .id ℝ _)) := by
  refine ⟨fun _ _ _ hx => ⟨indicator_of_notMem hx _, fun _ => indicator_of_notMem hx _⟩,
    fun {φ} hφ u e K hK => ?_⟩
  have e₀ := h₀.ae_eq hφ e hK
  have e₁ := h₁.ae_eq hφ e hK
  rw [line_dolbeaultPart_sub]
  exact ae_imaginaryPair_add (P := fun f => N.valueTerm (.const ℝ N.functionPart) f)
    (I := fun f => v.lpStructure f)
    (i := fun p => -formProduct ℍ[ℝ] (fieldForm (v.toFun p.2)))
    N.coeFn_valueTerm_functionPart (ae_toForm_lpStructure v) e₁ e₀
    (h.ae_mem.mono fun p hp => readPair_dolbeaultOperator h hv hJ hJw hφ hp)

end Pointwise

private theorem left_eq {X : Type*} [AddCommGroup X] [Module ℝ X] (x y : X) :
    x = (1 - (0 : ℝ)) • x + (0 : ℝ) • y := by
  simp

private theorem right_eq {X : Type*} [AddCommGroup X] [Module ℝ X] (x y : X) :
    y = (1 - (1 : ℝ)) • x + (1 : ℝ) • y := by
  simp

section Line

variable [CompactSpace (Cover (𝓡 3) N.Slice)] (h : IsSphere V G A₀ R N.bundle r)
  (hw : ∀ a, SmoothOn (w a) V) (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x)
  (hβ : β ∈ configurationSpace V G A₀)
include hw hv

private theorem isLineOnTests_const {γ δ : N.ZeroTerm} (s : ℝ)
    (hγ : (0 : SliceTerm N.bundle).limitTerm (h.isConnection_toForm hβ) = γ)
    (hδ : δ = (1 - s) • γ + s • v.complexPart γ) : IsLineOnTests V G R r ε
      (transitionOperator V G (fun _ => 0) w (fun _ => β) fun _ => s)
        (.const ℝ (δ - ε • .id ℝ _)) := by
  subst hγ
  subst hδ
  exact h.isLineOnTests_of_isTermOf h.isTermOf_zero hw hv (fun _ => hβ)
    (h.isConnection_toForm hβ).path continuous_const fun _ => rfl

/-- **The operator `∂̄_β + ∂̄_β*`** of a connection over the cylinder. -/
theorem IsSphere.isLineOnTests_dolbeaultOperator (hJ : ∀ x ∈ V, J x * J x = -1 ∧ IsPositive (J x) ∧
      (J x)ᵀ * productGram (G x) * J x = productGram (G x))
    (hJw : ∀ u : Pair, restrict V (applyMatrix (fun x => -(J x)ᵀ) u) =
      restrict V (complexStructure G w u)) {γ : N.ZeroTerm}
    (hγ : (0 : SliceTerm N.bundle).limitTerm (h.isConnection_toForm hβ) = γ) :
    IsLineOnTests V G R r ε (dolbeaultOperator (fun _ => V) (fun _ x => productGram (G x))
      (fun _ => J) fun _ => (0, β)) (.const ℝ (v.dolbeaultPart γ - ε • .id ℝ _)) :=
  isLineOnTests_of_parts h hv hJ hJw
    (isLineOnTests_const h hw hv hβ 0 hγ (left_eq (X := N.ZeroTerm) γ (v.complexPart γ)))
    (isLineOnTests_const h hw hv hβ 1 hγ (right_eq (X := N.ZeroTerm) γ (v.complexPart γ)))

end Line

end FurtherProofs.Orbifold
