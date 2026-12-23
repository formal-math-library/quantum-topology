/-
Automorphisms of manifolds with ends keep coherent signs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexBorders

/-!
# Automorphisms keep coherent signs

Let an automorphism, for example a gauge transformation, carry the operators with given limits at
the ends to operators with other limits, and keep the signs over the cylinders.  Then it keeps
coherent signs up to one sign, which is the same for all limits.  The sign is one if it can be read
at some limits, for example at those where the automorphism is a square or complex linear.

## Main definition

* `FurtherProofs.InstantonKnot.IsEndSymmetry`: automorphisms which keep the signs over the
  cylinders.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSymmetry.isMultiple_one`: the signs are kept for all limits if
  they are kept for some.
* `FurtherProofs.InstantonKnot.IsEndSymmetry.isMultiple_one_of_square`: **squares** keep the
  signs.
* `FurtherProofs.InstantonKnot.isMultiple_complexSigns`: complex linear isomorphisms keep complex
  signs.
-/

open Filter Function

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

section Symmetry

variable {ι κ : Type*} {l : Filter ι} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E₀ F₀ : κ → Type*} [∀ k, NormedAddCommGroup (E₀ k)]
  [∀ k, NormedSpace ℝ (E₀ k)] [∀ k, NormedAddCommGroup (F₀ k)] [∀ k, NormedSpace ℝ (F₀ k)]
  {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)} {𝓛 𝓒 : κ → Type*}
  {Y : ∀ k, ι → ι → Pieces (E₀ k) (F₀ k) (E₀ k × E₀ k) (F₀ k × F₀ k)}
  {𝒟 : (∀ k, 𝓛 k) → Set (E →L[ℝ] F)} {𝒟₀ : ∀ k, 𝓛 k → 𝓛 k → Set (E₀ k →L[ℝ] F₀ k)}
  {σ : (∀ k, 𝓛 k) → BorderFunction E F} {σ₀ : ∀ k, 𝓛 k → 𝓛 k → BorderFunction (E₀ k) (F₀ k)}
  {χ : (∀ k, 𝓛 k) → ∀ k, 𝓛 k → ℤ}

/-- The automorphisms `a` and `b` over a manifold with ends, and `a₀ k` and `b₀ k` over the cylinder
over the end `k`, carry operators with the limits `x k` to operators with the limits `g k (x k)`.
They keep the signs over the cylinders. -/
structure IsEndSymmetry (l : Filter ι) (P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k))
    (𝒟 : (∀ k, 𝓛 k) → Set (E →L[ℝ] F)) (𝒟₀ : ∀ k, 𝓛 k → 𝓛 k → Set (E₀ k →L[ℝ] F₀ k))
    (σ₀ : ∀ k, 𝓛 k → 𝓛 k → BorderFunction (E₀ k) (F₀ k)) (χ : (∀ k, 𝓛 k) → ∀ k, 𝓛 k → ℤ)
    (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F) (a₀ : ∀ k, E₀ k ≃L[ℝ] E₀ k) (b₀ : ∀ k, F₀ k ≃L[ℝ] F₀ k)
    (g : ∀ k, 𝓛 k → 𝓛 k) : Prop where
  isCarried (k : κ) :
    ∀ᶠ i in l, (P k i).IsCarried (P k i) a b (a.prodCongr (a₀ k)) (b.prodCongr (b₀ k))
  mem {x : ∀ k, 𝓛 k} {T : E →L[ℝ] F} : T ∈ 𝒟 x →
    b.toContinuousLinearMap ∘L T ∘L a.symm.toContinuousLinearMap ∈ 𝒟 fun k => g k (x k)
  mem_cylinder {k : κ} {s t : 𝓛 k} {T : E₀ k →L[ℝ] F₀ k} : T ∈ 𝒟₀ k s t →
    (b₀ k).toContinuousLinearMap ∘L T ∘L (a₀ k).symm.toContinuousLinearMap ∈
      𝒟₀ k (g k s) (g k t)
  isMultiple (k : κ) (s t : 𝓛 k) : IsMultiple 1 (𝒟₀ k s t) (σ₀ k s t)
    ((σ₀ k (g k s) (g k t)).carried (a₀ k).symm (b₀ k).symm)
  changeSign (x : ∀ k, 𝓛 k) (k : κ) (t : 𝓛 k) : χ (fun k => g k (x k)) k (g k t) = χ x k t

variable {a a' : E ≃L[ℝ] E} {b b' : F ≃L[ℝ] F} {a₀ a₀' : ∀ k, E₀ k ≃L[ℝ] E₀ k}
  {b₀ b₀' : ∀ k, F₀ k ≃L[ℝ] F₀ k} {g : ∀ k, 𝓛 k → 𝓛 k} {g' : ∀ k, 𝓒 k → 𝓒 k}
  {f : ∀ k, 𝓒 k → 𝓛 k} [DecidableEq κ]

theorem HasEnds.comp (h : HasEnds l P Y 𝒟 𝒟₀) (f : ∀ k, 𝓒 k → 𝓛 k) :
    HasEnds l P Y (fun x => 𝒟 fun k => f k (x k)) fun k s t => 𝒟₀ k (f k s) (f k t) where
  isOperatorClass _ := h.isOperatorClass _
  same x k s t := by
    simp only [apply_update f]
    exact h.same _ k (f k s) (f k t)
  different x j k u t hjk := by
    simp only [apply_update f]
    exact h.different (fun k => f k (x k)) (f j u) (f k t) hjk

variable [Finite κ] [l.NeBot] [CompleteSpace E] [CompleteSpace F]
  (h : HasEnds l P Y 𝒟 𝒟₀) (hσ₀ : ∀ k s t, Orients (𝒟₀ k s t) (σ₀ k s t))
  (hχ : ∀ x k t, χ x k t * χ x k t = 1) (hσ : ∀ x, Orients (𝒟 x) (σ x))
  (hm : ∀ x k t, Multiplies l (P k) (χ x k t) (𝒟 (update x k t)) (σ (update x k t)) (𝒟 x) (σ x)
    (𝒟₀ k (x k) t) (σ₀ k (x k) t))

include h hσ₀ hχ hσ hm

/-- The signs are kept up to one sign, which is the same for all limits. -/
theorem IsEndSymmetry.exists_isMultiple (hg : IsEndSymmetry l P 𝒟 𝒟₀ σ₀ χ a b a₀ b₀ g) :
    ∃ c, c * c = 1 ∧ ∀ x, IsMultiple c (𝒟 x) (σ x)
      ((σ fun k => g k (x k)).carried a.symm b.symm) :=
  h.exists_isMultiple_carried hσ₀ hχ hσ hm h.isOperatorClass hσ hm hg.isCarried
    (fun _ _ => hg.mem) (fun _ _ _ _ => hg.mem_cylinder) hg.isMultiple hg.changeSign

/-- **The signs are kept for all limits** if they are kept for some. -/
theorem IsEndSymmetry.isMultiple_one (hg : IsEndSymmetry l P 𝒟 𝒟₀ σ₀ χ a b a₀ b₀ g) {x₀ : ∀ k, 𝓛 k}
    (h₀ : IsMultiple 1 (𝒟 x₀) (σ x₀) ((σ fun k => g k (x₀ k)).carried a.symm b.symm))
    (x : ∀ k, 𝓛 k) :
    IsMultiple 1 (𝒟 x) (σ x) ((σ fun k => g k (x k)).carried a.symm b.symm) := by
  obtain ⟨c, -, h1⟩ := hg.exists_isMultiple h hσ₀ hχ hσ hm
  obtain ⟨p, q, S, hS, i⟩ := (h.isOperatorClass x₀).exists_isInvertible
  have h2 := (h1 x₀ S hS i).symm.trans (h₀ S hS i)
  have h3 : c = 1 := by
    linear_combination σ x₀ S * h2 - (c - 1) * (hσ x₀).mul_self hS i
  exact h3 ▸ h1 x

/-- **Squares keep the signs**: it is enough that the symmetry is a square for some limits. -/
theorem IsEndSymmetry.isMultiple_one_of_square (hg : IsEndSymmetry l P 𝒟 𝒟₀ σ₀ χ a b a₀ b₀ g)
    (hg' : IsEndSymmetry l P (fun x => 𝒟 fun k => f k (x k)) (fun k s t => 𝒟₀ k (f k s) (f k t))
      (fun k s t => σ₀ k (f k s) (f k t)) (fun x k t => χ (fun k => f k (x k)) k (f k t)) a' b' a₀'
        b₀' g') (ha : a'.trans a' = a) (hb : b'.trans b' = b)
    (hf : ∀ k s, f k (g' k (g' k s)) = g k (f k s)) [∀ k, Nonempty (𝓒 k)] (x : ∀ k, 𝓛 k) :
    IsMultiple 1 (𝒟 x) (σ x) ((σ fun k => g k (x k)).carried a.symm b.symm) := by
  have hm' (x : ∀ k, 𝓒 k) (k : κ) (t : 𝓒 k) :
      Multiplies l (P k) (χ (fun k => f k (x k)) k (f k t)) (𝒟 fun j => f j (update x k t j))
        (σ fun j => f j (update x k t j)) (𝒟 fun k => f k (x k)) (σ fun k => f k (x k))
        (𝒟₀ k (f k (x k)) (f k t)) (σ₀ k (f k (x k)) (f k t)) := by
    simp only [apply_update f]
    exact hm (fun k => f k (x k)) k (f k t)
  obtain ⟨c, hc, h1⟩ := hg'.exists_isMultiple (h.comp f) (fun _ _ _ => hσ₀ _ _ _)
    (fun _ _ _ => hχ _ _ _) (fun _ => hσ _) hm'
  let x₀ : ∀ k, 𝓒 k := fun k => Classical.arbitrary (𝓒 k)
  refine hg.isMultiple_one h hσ₀ hχ hσ hm (x₀ := fun k => f k (x₀ k)) (fun p q S hS i => ?_) x
  have h2 := h1 (fun k => g' k (x₀ k)) (carried a' b' S)
    (corner_carried (a := a') (b := b') S ▸ hg'.mem hS) (isInvertible_carried i)
  have h3 := h1 x₀ S hS i
  subst ha hb
  simp only [← hf]
  refine h2.trans ?_
  rw [← hc, mul_assoc]
  exact congrArg (c * ·) h3

end Symmetry

/-- **Complex linear isomorphisms keep complex signs.** -/
theorem isMultiple_complexSigns {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
    [NormedSpace ℝ H] {J : E →L[ℝ] E} {J' : F →L[ℝ] F} {K : G →L[ℝ] G}
    {K' : H →L[ℝ] H} {𝒟 : Set (E →L[ℝ] F)} {a : E ≃L[ℝ] G} {b : F ≃L[ℝ] H} (hJ : J ∘L J = -.id ℝ E)
    (hJ' : J' ∘L J' = -.id ℝ F) (ha : ∀ u, a (J u) = K (a u)) (hb : ∀ v, b (J' v) = K' (b v))
    (h : ∀ T ∈ 𝒟, IsAlmostComplex J J' T) :
    IsMultiple 1 𝒟 (complexSigns J J') ((complexSigns K K').carried a.symm b.symm) := by
  intro p q S hS i
  have h1 := complexSign_comp (prodMap_comp_self hJ Tail.I_comp_I)
    (prodMap_comp_self hJ' Tail.I_comp_I)
    (B := (b.prodCongr (.refl ℝ Tail)).toContinuousLinearMap) (J₂' := K'.prodMap Tail.I)
    ⟨⟨_, rfl⟩, ?_⟩ (C := (a.symm.prodCongr (.refl ℝ Tail)).toContinuousLinearMap)
    (J₂ := K.prodMap Tail.I) ⟨⟨_, rfl⟩, ?_⟩ (isInvertible_padded i)
    (isAlmostComplex_padded hJ hJ' i (h _ hS))
  · rw [one_mul]
    exact h1
  · refine ContinuousLinearMap.ext fun x => Prod.ext (hb x.1) rfl
  · refine ContinuousLinearMap.ext fun x => Prod.ext (a.injective ?_) rfl
    simp [ha]

end FurtherProofs.InstantonKnot
