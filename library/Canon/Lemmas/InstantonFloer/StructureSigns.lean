/-
The signs of transport over a cobordism for an almost complex structure.
-/
import Canon.InstantonFloer.CobordismSign
import Canon.Lemmas.InstantonFloer.EndFraming
import Canon.Lemmas.InstantonFloer.OrthogonalStructure
import Canon.Lemmas.InstantonFloer.SobolevSections.ComparedSigns

/-!
# Signs of transport for an almost complex structure

The signs of transport over a cobordism depend only on the values of the almost complex structure
off the singular set.  So they are read with every field that is the orthogonal structure there.

## Main results

* `HasTransportSign.congr`: structures that agree off the singular set have the same signs.
* `AlmostComplexStructure.IsOrthogonalPart.hasTransportSign_iff`: the signs of an almost complex
  structure.
-/

open scoped Quaternion Manifold
open Metric (sphere)

noncomputable section

namespace SingularInstanton

section

variable {W : ℝ → Set ℍ[ℝ]} {G J J' : Gram4} {P : ℝ → Form → Form}

/-- Fields of matrices that agree where a pair is not zero have the same value on it. -/
private theorem applyMatrix_congr {M M' : ℍ[ℝ] → Matrix (Fin 4) (Fin 4) ℝ} {w : Pair} {x : ℍ[ℝ]}
    (h : M x = M' x ∨ w.1 x = 0 ∧ ∀ k, w.2 k x = 0) :
    (applyMatrix M w).1 x = (applyMatrix M' w).1 x ∧
      ∀ k, (applyMatrix M w).2 k x = (applyMatrix M' w).2 k x := by
  rcases h with h | ⟨h, h'⟩
  · simp [applyMatrix, h]
  · simp [applyMatrix, h, h']

variable (h : ∀ t, ∀ x ∈ W t, J t x = J' t x)
include h

/-- The structures act in the same way on sections that vanish off the open part. -/
private theorem valueAt_congr {u : PairPath} {p : ℝ × EuclideanSpace ℝ (Fin 4)}
    (hp : toQuaternion p.2 ∉ W p.1 → valueAt u p = 0) :
    valueAt (oneFormStructure J u) p = valueAt (oneFormStructure J' u) p ∧
      valueAt (valueStructure G J u) p = valueAt (valueStructure G J' u) p := by
  have h0 : J p.1 (toQuaternion p.2) = J' p.1 (toQuaternion p.2) ∨
      (u p.1).1 (toQuaternion p.2) = 0 ∧ ∀ k, (u p.1).2 k (toQuaternion p.2) = 0 := by
    by_cases hx : toQuaternion p.2 ∈ W p.1
    · exact .inl (h _ _ hx)
    · have h1 := hp hx
      exact .inr ⟨congrArg Prod.fst h1, fun k => congrFun (congrArg Prod.snd h1) k⟩
  have h1 := applyMatrix_congr (M := fun x => -(J p.1 x).transpose)
    (M' := fun x => -(J' p.1 x).transpose) (h0.imp_left fun h => by rw [h])
  have h2 := applyMatrix_congr
    (M := fun x => symbolMatrix (G p.1 x) * -(J p.1 x).transpose * (symbolMatrix (G p.1 x))⁻¹)
    (M' := fun x => symbolMatrix (G p.1 x) * -(J' p.1 x).transpose * (symbolMatrix (G p.1 x))⁻¹)
    (h0.imp_left fun h => by rw [h])
  exact ⟨Prod.ext h1.1 (funext h1.2), Prod.ext h2.1 (funext h2.2)⟩

/-- The deformed operators agree on sections that vanish off the open part. -/
private theorem deformedOperator_congr {A u : PairPath} (s : ℝ → ℝ)
    (hu : ∀ t, ∀ x ∉ W t, (u t).1 x = 0 ∧ ∀ k, (u t).2 k x = 0) :
    deformedOperator W G P J A s u = deformedOperator W G P J' A s u := by
  have e : oneFormStructure J u = oneFormStructure J' u := by
    funext t
    have h1 (x : ℍ[ℝ]) := applyMatrix_congr (M := fun x => -(J t x).transpose)
      (M' := fun x => -(J' t x).transpose) (w := u t) (x := x)
      ((em (x ∈ W t)).imp (fun hx => by rw [h t x hx]) (hu t x))
    exact Prod.ext (funext fun x => (h1 x).1) (funext fun k => funext fun x => (h1 x).2 k)
  unfold deformedOperator
  rw [e]
  funext t
  congr 2
  have h1 (x : ℍ[ℝ]) := applyMatrix_congr
    (M := fun x => symbolMatrix (G t x) * -(J t x).transpose * (symbolMatrix (G t x))⁻¹)
    (M' := fun x => symbolMatrix (G t x) * -(J' t x).transpose * (symbolMatrix (G t x))⁻¹)
    (w := cobordismOperator W G P A (oneFormStructure J' u) t) (x := x)
    ((em (x ∈ W t)).imp (fun hx => by rw [h t x hx]) fun hx => by
      simp [cobordismOperator, restrict, hx])
  exact Prod.ext (funext fun x => (h1 x).1) (funext fun k => funext fun x => (h1 x).2 k)

/-- **Structures that agree off the singular set** have the same signs of transport. -/
theorem HasTransportSign.congr {b₁ : ℝ → Border PairPath PairPath} {b₀ : Border PairPath PairPath}
    {A : PairPath} {σ : ℤ} (hσ : HasTransportSign W G P J b₁ b₀ A σ) :
    HasTransportSign W G P J' b₁ b₀ A σ := by
  have hE : (cobordismSpaces W G).IsEquivalent (cobordismSpaces W G) :=
    ⟨rfl, ⟨1, fun u p _ => by simp⟩, ⟨1, fun u p _ => by simp⟩⟩
  have hu {u : PairPath} (hu : u ∈ (cobordismSpaces W G).testSections) :
      ∀ t, ∀ x ∉ W t, (u t).1 x = 0 ∧ ∀ k, (u t).2 k x = 0 := by
    obtain ⟨-, -, -, K, -, hK, h0⟩ := hu
    exact fun t x hx => h0 t x fun hp => hx (hK _ hp)
  have hS {F F' : PairPath → PairPath} (hF : ∀ u (p : ℝ × EuclideanSpace ℝ (Fin 4)),
      (toQuaternion p.2 ∉ W p.1 → valueAt u p = 0) → valueAt (F u) p = valueAt (F' u) p)
      (u : SectionClass) (hu : (cobordismSpaces W G).IsSupported u) :
      mapClass F u = mapClass F' u :=
    toClass_congr (hu.mono fun p hp => hF _ p fun hx => (valueAt_ofClass u p).trans (hp hx))
  have key {J₁ J₂ : Gram4} (h : ∀ t, ∀ x ∈ W t, J₁ t x = J₂ t x) {f : Border PairPath PairPath}
      (hf : (cobordismSpaces W G).IsComplexFraming (deformedOperator W G P J₁ A fun _ => 1)
        (oneFormStructure J₁) (valueStructure G J₁) f) :
      (cobordismSpaces W G).IsComplexFraming (deformedOperator W G P J₂ A fun _ => 1)
        (oneFormStructure J₂) (valueStructure G J₂) f :=
    hE.isComplexFraming (fun u h1 => deformedOperator_congr h _ (hu h1))
      (fun _ _ _ => EndFraming.valueAt_deformedOperator)
      (hS fun _ _ hp => (valueAt_congr (G := G) h hp).1)
      (hS fun _ _ hp => (valueAt_congr h hp).2) hf
  exact ⟨hσ.1, hσ.2.1.imp fun f => key h, fun f hf =>
    (hE.isTransportSign_iff (fun _ _ u h1 => deformedOperator_congr h _ (hu h1))
      fun _ _ _ _ _ => EndFraming.valueAt_deformedOperator).1
        (hσ.2.2 f (key (fun t x hx => (h t x hx).symm) hf))⟩

end

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form}
  {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link}
  {J₀ : TangentField Γ₀.link} {S : Set (ℝ × ℍ[ℝ])}

/-- **The signs of an almost complex structure** are those of its orthogonal part. -/
theorem AlmostComplexStructure.IsOrthogonalPart.hasTransportSign_iff {c : CobordismData S a₁ a₀}
    {j : AlmostComplexStructure S J₁ J₀} {J : Gram4} (hJ : j.IsOrthogonalPart c J)
    {b₁ : ℝ → Border PairPath PairPath} {b₀ : Border PairPath PairPath} {A : PairPath} {σ : ℤ} :
    HasTransportSign c.complement c.metric c.perturbation (j.orthogonal c.metric) b₁ b₀ A σ ↔
      HasTransportSign c.complement c.metric c.perturbation J b₁ b₀ A σ := by
  have h (t : ℝ) (x : ℍ[ℝ]) (hx : x ∈ c.complement t) : j.orthogonal c.metric t x = J t x :=
    hJ.orthogonal_eq t x hx.1 hx.2.1
  exact ⟨fun h1 => h1.congr h, fun h1 => h1.congr fun t x hx => (h t x hx).symm⟩

end SingularInstanton
