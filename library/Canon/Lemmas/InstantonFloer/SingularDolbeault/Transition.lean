/-
Operators over the cylinder of an end between the linearised operator and `∂̄ + ∂̄*`.
-/
import Canon.InstantonFloer.CobordismSign
import Canon.Lemmas.InstantonFloer.SingularDolbeault.Cylinder
import Canon.Lemmas.InstantonFloer.SingularDolbeault.FieldStructure

/-!
# From the linearised operator to `∂̄_β + ∂̄_β*`

Over the cylinder of an end the linearised operator of a connection, its complex linear part and the
operator `∂̄ + ∂̄*` of a translation invariant almost complex structure differ by terms of order
zero.  An operator which changes between them with the time is elliptic.

## Main definitions

* `SingularInstanton.dolbeaultTransition`: such operators.
* `SingularInstanton.dolbeaultEndOperator`: the operator which changes from `∂̄_β + ∂̄_β*` to the
  linearised operator.
* `SingularInstanton.MatchesDolbeault`: framings which stand for the same orientation.

## Main result

* `FurtherProofs.Orbifold.WeightedSpaces.IsReadBy.isLine_dolbeaultTransition`: **their terms** of
  order zero over an orbifold.
-/

open scoped BoundedContinuousFunction Manifold Matrix Quaternion
open MeasureTheory Set SingularInstanton
open InstantonWeb.Dolbeault (fieldStructure fieldStructure_mul_self)

noncomputable section

set_option maxSynthPendingDepth 3

namespace SingularInstanton

/-- The operators over `ℝ × S³` which change with the time between the linearised operator `D_β` of
the connection `β`, its complex linear part and the operator `∂̄_β + ∂̄_β*`, for the almost complex
structure that carries `∂/∂t` to the vector field `v` of length one.  Where `χ` is `1` this is
`∂̄_β + ∂̄_β*`, and where `χ` is `0` it is `D_β` if `s` is `0` and the complex linear part of `D_β`
if `s` is `1`. -/
def dolbeaultTransition (V : Set ℍ[ℝ]) (G : Gram) (f : Form → ℝ) (v : Fin 3 → ℍ[ℝ] → ℝ) (β : Form)
    (s χ : ℝ → ℝ) (u : PairPath) : PairPath := fun t =>
  (1 - χ t) • transitionOperator V G f v (fun _ => β) s u t +
    χ t • dolbeaultOperator (fun _ => V) (fun _ x => productGram (G x))
      (fun _ x => fieldStructure (G x) (v · x)) (fun _ => (0, β)) u t

/-- The operator over `ℝ × S³` which is the linearised operator `D_β` of the connection `β` for
`t ≥ 0` and `∂̄_β + ∂̄_β*` for `t ≤ -1`. -/
def dolbeaultEndOperator (V : Set ℍ[ℝ]) (G : Gram) (f : Form → ℝ) (v : Fin 3 → ℍ[ℝ] → ℝ)
    (β : Form) : PairPath → PairPath :=
  dolbeaultTransition V G f v β (fun _ => 0) endTransition

/-- The framing `b` of `SingularInstanton.endOperator` and the framing `b'` of
`SingularInstanton.dolbeaultEndOperator` stand for the same orientation.  The first operator begins
with the complex linear part of `D_β`, the second one with `∂̄_β + ∂̄_β*`, and these are joined by a
complex linear operator.  So the second operator, moved to a late time `T`, is deformed to the
complex linear operator at the time `-T`, followed by the first operator at the time `T`.  Transport
along this deformation carries `b'` to a complex framing followed by `b`, with the sign `1`. -/
def MatchesDolbeault (V : Set ℍ[ℝ]) (G : Gram) (f : Form → ℝ) (v : Fin 3 → ℍ[ℝ] → ℝ) (β : Form)
    (b b' : Border PairPath PairPath) : Prop :=
  let S := cylinderData V G
  let I : PairPath → PairPath := fun u t => complexStructure G v (u t)
  let D := dolbeaultTransition V G f v β
  (∃ c, S.IsComplexFraming (D (fun _ => 1) endTransition) I I c) ∧
    ∀ c, S.IsComplexFraming (D (fun _ => 1) endTransition) I I c →
      S.IsTransportSign (fun T r => D (gluingCutoff T r) (gluingCutoff T (1 - r)))
        (fun T => b'.transport (shift T) (shift (-T)))
        (fun T => (c.transport (shift (-T)) (shift T)).append
          (b.transport (shift T) (shift (-T)))) 1

end SingularInstanton

namespace FurtherProofs.Orbifold

/-- Functions with values between zero and one are bounded. -/
private theorem exists_bounded {s : ℝ → ℝ} (hs : Continuous s ∧ ∀ t, s t ∈ Icc 0 1) :
    ∃ θ : ℝ →ᵇ ℝ, ⇑θ = s :=
  ⟨.ofNormedAddCommGroup s hs.1 1 fun t => by
    rw [Real.norm_of_nonneg (hs.2 t).1]
    exact (hs.2 t).2, rfl⟩

/-- Terms which change with the time. -/
private theorem exists_between {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (s : ℝ →ᵇ ℝ)
    (x y e : Z) : ∃ b : ℝ →ᵇ Z, ∀ t, b t = (1 - s t) • x + s t • y - e :=
  ⟨(1 - s) • .const ℝ x + s • .const ℝ y - .const ℝ e, fun _ => rfl⟩

/-- Terms between two terms, one of which is its own image. -/
private theorem sub_between {Z : Type*} [AddCommGroup Z] [Module ℝ Z] {a b b' c e x z : Z}
    {s χ : ℝ} {C : Z → Z} (hC : C a = (1 - χ) • C x + χ • C z) (hz : C z = z)
    (ha : a = (1 - χ) • x + χ • z) (hc : c = (1 - s) • a + s • C a)
    (hb : b = (1 - s) • x + s • C x - e) (hb' : b' = z - e) : c - e = (1 - χ) • b + χ • b' := by
  rw [hc, hC, hz, ha, hb, hb']
  module

variable {N : SliceDatum (𝓡 3)} {v : N.UnitForm}

/-- The complex linear part of a term between two terms. -/
private theorem complexPart_between {a x z : N.ZeroTerm} {χ : ℝ} (ha : a = (1 - χ) • x + χ • z) :
    v.complexPart a = (1 - χ) • v.complexPart x + χ • v.complexPart z := by
  subst ha
  ext u
  simp [SliceDatum.UnitForm.complexPart]
  module

variable [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N.Slice)] {V : Set ℍ[ℝ]} {G R : Gram}
  {A₀ β : Form} {f : Form → ℝ} {w : Fin 3 → ℍ[ℝ] → ℝ} {r : N.Slice → ℍ[ℝ]}
  {𝒮 : WeightedSpaces N V G}

/-- **The operators between the linearised operator and `∂̄_β + ∂̄_β*`** over an orbifold. -/
theorem WeightedSpaces.IsReadBy.isLine_dolbeaultTransition (h𝒮 : 𝒮.IsReadBy R r)
    (h : IsSphere V G A₀ R N.bundle r) (hf : IsTermOf V R r G A₀ f N.term)
    (hw : ∀ a, SmoothOn (w a) V) (hw1 : ∀ x ∈ V, (w · x) ⬝ᵥ G x *ᵥ (w · x) = 1)
    (hv : ∀ x, r x ∈ V → v.toFun x = -readField G R r w x) (hβ : β ∈ configurationSpace V G A₀)
    {x z : N.ZeroTerm} (hx : N.term.limitTerm (h.isConnection_toForm hβ) = x)
    (hz : v.dolbeaultPart ((0 : SliceTerm N.bundle).limitTerm (h.isConnection_toForm hβ)) = z)
    {s χ : ℝ → ℝ} (hs : Continuous s ∧ ∀ t, s t ∈ Icc 0 1) (hχ : Continuous χ ∧ ∀ t, χ t ∈ Icc 0 1)
    {b : ℝ → N.ZeroTerm} (hb : ∀ t, b t = (1 - χ t) • x + χ t • z) {c : ℝ →ᵇ N.ZeroTerm}
    (hc : ∀ t, c t = (1 - s t) • b t + s t • v.complexPart (b t)) :
    𝒮.IsLine (dolbeaultTransition V G f w β s χ) c := by
  obtain ⟨s, rfl⟩ := exists_bounded hs
  obtain ⟨χ, rfl⟩ := exists_bounded hχ
  refine h𝒮.isLine h fun {ε _} hA => ?_
  obtain ⟨d, hd⟩ := exists_between s x (v.complexPart x) (ε • .id ℝ _)
  have h1 (t : ℝ) : c t - ε • .id ℝ _ = (1 - χ t) • d t + χ t • (z - ε • .id ℝ _) :=
    sub_between (C := v.complexPart) (complexPart_between (hb t))
      (hz ▸ v.complexPart_dolbeaultPart _) (hb t) (hc t) (hd t) rfl
  subst hx hz
  have h2 : IsLineOnTests V G R r ε (transitionOperator V G f w (fun _ => β) s) d :=
    h.isLineOnTests_transitionOperator hf hw hv (fun _ => hβ) (h.isConnection_toForm hβ).path
      s.continuous hd
  have h3 := h.isLineOnTests_dolbeaultOperator (ε := ε) (J := fun x => fieldStructure (G x) (w · x))
    hw hv hβ (fun y hy => have hG := h.isReading.posDef hy
      ⟨fieldStructure_mul_self hG (hw1 y hy), isPositive_fieldStructure hG (hw1 y hy),
        transpose_mul_fieldStructure hG (hw1 y hy)⟩)
    (fun u => congrArg (SingularInstanton.restrict V) (applyMatrix_fieldStructure G w u)) rfl
  exact (h2.between (D := dolbeaultTransition V G f w β s χ) h3 h1 fun _ _ _ => rfl).isClosure h hA

end FurtherProofs.Orbifold
