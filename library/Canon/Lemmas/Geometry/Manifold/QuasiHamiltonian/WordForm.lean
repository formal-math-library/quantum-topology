/-
Fused two-forms along a word of maps to the group.
-/
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Double
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.WordPairing

/-!
# The fused form along a word of maps

Fusing one after the other the maps of a word to a Lie group gives half the pairing along the
word of their right logarithmic derivatives.  The fused double is the word `a, b, a⁻¹, b⁻¹`.  At
a point where the word has value `1`, the fused form of handles and punctures, with the forms of
the conjugacy classes added, is the cup product of the variation cocycles.

## Main results

* `LieGroup.rightMomentDeriv_list_prod`: the derivative of the product of a word.
* `LieGroup.fusionForm_toBilin_prod`: fusion concatenates words.
* `LieGroup.doubleTwoForm_toBilin`: the fused double along its word.
* `LieGroup.momentPairing_handleLetters_append`: the cup product at a point of the level set.
-/

open Set Function QuasiHamiltonian
open scoped Manifold ContDiff

universe u v v' w w'

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G]
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace K M]
  {F' K' : Type w'} {N : Type v'} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace K']
  {J' : ModelWithCorners ℝ F' K'} [TopologicalSpace N] [ChartedSpace K' N]

variable (I G) in
/-- The adjoint representation on the model space. -/
def adjointModelRep : Representation ℝ G E :=
  adjointRepresentation I G

omit [FiniteDimensional ℝ E] in
/-- The adjoint representation on the model space is given by `adjointEquiv`. -/
@[simp] theorem adjointModelRep_apply (g : G) (X : E) :
    adjointModelRep G I g X = adjointEquiv I g X := rfl

variable (I J) in
/-- The right logarithmic derivative `θ̄ ∘ dΦ`. -/
def rightMomentDeriv (Φ : M → G) (x : M) : TangentSpace J x →ₗ[ℝ] E :=
  (adjointEquiv I (Φ x)).toLinearMap ∘ₗ momentDeriv I J Φ x

omit [FiniteDimensional ℝ E] in
/-- The right logarithmic derivative of a product. -/
theorem rightMomentDeriv_mul {Φ Ψ : M → G} {x : M} (hΦ : MDifferentiableAt J I Φ x)
    (hΨ : MDifferentiableAt J I Ψ x) (v : TangentSpace J x) :
    rightMomentDeriv I J (Φ * Ψ) x v =
      rightMomentDeriv I J Φ x v + adjointEquiv I (Φ x) (rightMomentDeriv I J Ψ x v) := by
  show adjointEquiv I (Φ x * Ψ x) (momentDeriv I J (fun y => Φ y * Ψ y) x v) = _
  rw [momentDeriv_mul hΦ hΨ, map_add]
  exact congrArg₂ (fun a b : E => a + b)
    ((adjointRep_mul _ _ _).trans (congrArg (adjointRep I (Φ x)) (adjointRep_apply_inv _ _)))
    (adjointRep_mul _ _ _)

omit [FiniteDimensional ℝ E] in
/-- The right logarithmic derivative of an inverse. -/
theorem rightMomentDeriv_inv {Φ : M → G} {x : M} (hΦ : MDifferentiableAt J I Φ x)
    (v : TangentSpace J x) :
    rightMomentDeriv I J Φ⁻¹ x v = -adjointEquiv I (Φ x)⁻¹ (rightMomentDeriv I J Φ x v) := by
  show adjointEquiv I (Φ x)⁻¹ (momentDeriv I J (fun y => (Φ y)⁻¹) x v) = _
  rw [momentDeriv_inv hΦ, map_neg]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The right logarithmic derivative of a composition. -/
theorem rightMomentDeriv_comp {Φ : N → G} {f : M → N} {x : M}
    (hΦ : MDifferentiableAt J' I Φ (f x)) (hf : MDifferentiableAt J J' f x)
    (v : TangentSpace J x) :
    rightMomentDeriv I J (Φ ∘ f) x v = rightMomentDeriv I J' Φ (f x) (mfderiv J J' f x v) :=
  congrArg (adjointEquiv I (Φ (f x))) (momentDeriv_comp hΦ hf v)

omit [FiniteDimensional ℝ E] in
/-- The product of a word of differentiable maps is differentiable. -/
theorem mdifferentiableAt_list_prod {L : List (M → G)} {x : M}
    (h : ∀ f ∈ L, MDifferentiableAt J I f x) : MDifferentiableAt J I L.prod x := by
  induction L with
  | nil => exact mdifferentiableAt_const (c := (1 : G))
  | cons f L ih =>
    rw [List.prod_cons]
    exact ((contMDiff_mul I ∞).mdifferentiableAt (by simp)).comp x
      ((h f (by simp)).prodMk (ih fun f' hf' => h f' (List.mem_cons_of_mem _ hf')))

omit [FiniteDimensional ℝ E] in
/-- The right logarithmic derivative of the product of a word is the cocycle of the word. -/
theorem rightMomentDeriv_list_prod {L : List (M → G)} {x : M}
    (h : ∀ f ∈ L, MDifferentiableAt J I f x) (v : TangentSpace J x) :
    rightMomentDeriv I J L.prod x v = wordCocycle (adjointModelRep G I)
      (fun f : M → G => f x) (fun f => rightMomentDeriv I J f x v) L := by
  induction L with
  | nil =>
    show adjointEquiv I (1 : G) (momentDeriv I J (fun _ => (1 : G)) x v) = 0
    rw [momentDeriv_const, map_zero]
  | cons f L ih =>
    have hL : ∀ f' ∈ L, MDifferentiableAt J I f' x := fun f' hf' =>
      h f' (List.mem_cons_of_mem _ hf')
    rw [List.prod_cons, rightMomentDeriv_mul (h f (by simp)) (mdifferentiableAt_list_prod hL),
      ih hL]
    rfl

variable (J) in
/-- The pairing along a word of maps to the group of their right logarithmic derivatives. -/
def OrthogonalStructure.momentPairing (m : OrthogonalStructure I G) (L : List (M → G)) (x : M)
    (v w : TangentSpace J x) : ℝ :=
  wordPairing (adjointModelRep G I) m.bilin (fun f : M → G => f x)
    (fun f => rightMomentDeriv I J f x v) (fun f => rightMomentDeriv I J f x w) L

variable {m : OrthogonalStructure I G}

omit [FiniteDimensional ℝ E] in
/-- The pairing along a word composed with a map. -/
theorem momentPairing_map_comp {L : List (N → G)} {f : M → N} {x : M}
    (hL : ∀ Φ ∈ L, MDifferentiableAt J' I Φ (f x)) (hf : MDifferentiableAt J J' f x)
    (v w : TangentSpace J x) : m.momentPairing J (L.map (· ∘ f)) x v w =
      m.momentPairing J' L (f x) (mfderiv J J' f x v) (mfderiv J J' f x w) := by
  refine wordPairing_eq_of_forall₂ _ _ (List.forall₂_map_left_iff.2 (List.forall₂_same.2
    fun Φ hΦ => ⟨rfl, rightMomentDeriv_comp (hL Φ hΦ) hf v, rightMomentDeriv_comp (hL Φ hΦ) hf w⟩))

variable [IsManifold J ∞ M]

/-- Fusing the products of two words gives the pairing along the concatenation. -/
theorem fusionForm_toBilin_prod {σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ}
    {L₁ L₂ : List (M → G)} {x : M} (h₁ : ∀ f ∈ L₁, MDifferentiableAt J I f x)
    (h₂ : ∀ f ∈ L₂, MDifferentiableAt J I f x) {v w : TangentSpace J x} {R : ℝ}
    (hσ : (σ x).toBilin v w =
      2⁻¹ * (m.momentPairing J L₁ x v w + m.momentPairing J L₂ x v w) + R) :
    (m.fusionForm J σ L₁.prod L₂.prod x).toBilin v w =
      2⁻¹ * m.momentPairing J (L₁ ++ L₂) x v w + R := by
  have hB : ∀ (a : G) X Y, m.bilin ((adjointModelRep G I) a X)
      ((adjointModelRep G I) a Y) = m.bilin X Y :=
    m.bilin_adjointEquiv
  have e : ∀ v w : TangentSpace J x, m.bilin (momentDeriv I J L₁.prod x v)
      (adjointEquiv I (L₂.prod x) (momentDeriv I J L₂.prod x w)) =
      m.bilin (wordCocycle (adjointModelRep G I)
          (fun f : M → G => f x) (fun f => rightMomentDeriv I J f x v) L₁)
        ((adjointModelRep G I) (L₁.map fun f : M → G => f x).prod
          (wordCocycle (adjointModelRep G I)
            (fun f : M → G => f x) (fun f => rightMomentDeriv I J f x w) L₂)) := fun v w => by
    rw [← rightMomentDeriv_list_prod h₁, ← rightMomentDeriv_list_prod h₂, ← Pi.list_prod_apply]
    exact (m.bilin_adjointEquiv (L₁.prod x) _ _).symm
  rw [fusionForm_toBilin, hσ, e, e]
  simp only [OrthogonalStructure.momentPairing, wordPairing_append _ _ _ hB]
  ring

/-- The fused double is half the pairing along the word `a, b, a⁻¹, b⁻¹`. -/
theorem doubleTwoForm_toBilin (p : G × G) (v w : TangentSpace (I.prod I) p) :
    (m.doubleTwoForm p).toBilin v w = 2⁻¹ * m.momentPairing (I.prod I)
      (handleLetters (g := 1) (fun _ => (Prod.fst : G × G → G)) fun _ => Prod.snd) p v w := by
  have h₁ : MDifferentiableAt (I.prod I) I (Prod.fst : G × G → G) p := mdifferentiableAt_fst
  have h₂ : MDifferentiableAt (I.prod I) I (Prod.snd : G × G → G) p := mdifferentiableAt_snd
  have h₃ : MDifferentiableAt (I.prod I) I (Prod.fst : G × G → G)⁻¹ p :=
    (contMDiffAt_fst.inv).mdifferentiableAt (n := ∞) (by simp)
  have h₄ : MDifferentiableAt (I.prod I) I (Prod.snd : G × G → G)⁻¹ p :=
    (contMDiffAt_snd.inv).mdifferentiableAt (n := ∞) (by simp)
  have s : ∀ f : G × G → G, m.momentPairing (I.prod I) [f] p v w = 0 := fun f =>
    wordPairing_singleton _ _ _ _ _ f
  have d₀ := fusionForm_toBilin_prod (m := m) (σ := 0) (L₁ := [Prod.fst]) (L₂ := [Prod.snd])
    (x := p) (v := v) (w := w) (R := 0) (by simpa using h₁) (by simpa using h₂)
    (by simp [s])
  rw [List.prod_singleton, List.prod_singleton, add_zero] at d₀
  have d₁ := fusionForm_toBilin_prod (m := m) (L₁ := [(Prod.fst : G × G → G)⁻¹])
    (L₂ := [(Prod.snd : G × G → G)⁻¹]) (x := p) (v := v) (w := w)
    (R := 2⁻¹ * m.momentPairing (I.prod I) ([Prod.fst] ++ [Prod.snd]) p v w)
    (by simpa using h₃) (by simpa using h₄) (d₀.trans (by simp [s]))
  rw [List.prod_singleton, List.prod_singleton] at d₁
  have d₂ := fusionForm_toBilin_prod (m := m) (L₁ := [Prod.fst, Prod.snd])
    (L₂ := [(Prod.fst : G × G → G)⁻¹, (Prod.snd : G × G → G)⁻¹]) (x := p) (v := v) (w := w)
    (R := 0) (by simp [h₁, h₂]) (by simp [h₃, h₄])
    (d₁.trans (by simp only [List.cons_append, List.nil_append]; ring))
  simpa [handleLetters, OrthogonalStructure.doubleTwoForm, Pi.mul_def, Pi.inv_def] using d₂

omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] in
/-- At a point where the word of handles and punctures is the image of a trivial word, the
pairing with the terms of the conjugacy classes is the cup product of the variation cocycles on
the relative fundamental chain. -/
theorem momentPairing_handleLetters_append {Γ : Type*} [Group Γ] {g r : ℕ}
    {a b : Fin g → M → G} {c : Fin r → M → G} {x : M}
    (hda : ∀ i, MDifferentiableAt J I (a i) x) (hdb : ∀ i, MDifferentiableAt J I (b i) x)
    {φ : Γ →* G} {A B : Fin g → Γ} {C : Fin r → Γ} (hA : ∀ i, φ (A i) = a i x)
    (hB : ∀ i, φ (B i) = b i x) (hC : ∀ j, φ (C j) = c j x)
    (h : Goldman.commutatorPrefix A B g * (List.ofFn C).prod = 1)
    {v w : TangentSpace J x} {U W : Γ → E}
    (hU : ∀ γ δ, U (γ * δ) = U γ + adjointEquiv I (φ γ) (U δ))
    (hW : ∀ γ δ, W (γ * δ) = W γ + adjointEquiv I (φ γ) (W δ))
    (hUA : ∀ i, U (A i) = rightMomentDeriv I J (a i) x v)
    (hUB : ∀ i, U (B i) = rightMomentDeriv I J (b i) x v)
    (hUC : ∀ j, U (C j) = rightMomentDeriv I J (c j) x v)
    (hWA : ∀ i, W (A i) = rightMomentDeriv I J (a i) x w)
    (hWB : ∀ i, W (B i) = rightMomentDeriv I J (b i) x w)
    (hWC : ∀ j, W (C j) = rightMomentDeriv I J (c j) x w)
    (ξ η : Fin r → E)
    (hξ : ∀ j, rightMomentDeriv I J (c j) x v = ξ j - adjointEquiv I (c j x) (ξ j))
    (hη : ∀ j, rightMomentDeriv I J (c j) x w = η j - adjointEquiv I (c j x) (η j)) :
    m.momentPairing J (handleLetters a b ++ List.ofFn c) x v w +
        ∑ j, (m.bilin (adjointEquiv I (c j x) (ξ j)) (η j) -
          m.bilin (adjointEquiv I (c j x) (η j)) (ξ j)) =
      2 * (Goldman.handleSum A B (fun γ δ => m.bilin (U γ) (adjointEquiv I (φ γ) (W δ))) +
        wordCup ((adjointModelRep G I).comp φ) m.bilin id U W
          (Goldman.commutatorPrefix A B g :: List.ofFn C) +
        ∑ j, m.bilin (ξ j) (W (C j))) := by
  let ρ : Representation ℝ Γ E := (adjointModelRep G I).comp φ
  let R : (M → G) → Γ → Prop := fun f γ => MDifferentiableAt J I f x ∧ φ γ = f x ∧
    U γ = rightMomentDeriv I J f x v ∧ W γ = rightMomentDeriv I J f x w
  have hR : ∀ f γ, R f γ → R f⁻¹ γ⁻¹ := fun f γ ⟨hd, he, hu, hw⟩ =>
    ⟨((contMDiffAt_id.inv).mdifferentiableAt (n := ∞) (by simp)).comp x hd,
      by rw [map_inv, he]; rfl,
      by rw [Goldman.cocycle_inv (ρ := ρ) hU, rightMomentDeriv_inv hd, ← hu, ← he, ← map_inv]; rfl,
      by rw [Goldman.cocycle_inv (ρ := ρ) hW, rightMomentDeriv_inv hd, ← hw, ← he, ← map_inv]; rfl⟩
  have hl : List.Forall₂ (fun f γ => f x = φ γ ∧ rightMomentDeriv I J f x v = U γ ∧
      rightMomentDeriv I J f x w = W γ) (handleLetters a b ++ List.ofFn c)
      (handleLetters A B ++ List.ofFn C) := by
    refine List.rel_append ((forall₂_handleLetters hR (a := a) (b := b) (a' := A) (b' := B)
      (fun i => ⟨hda i, hA i, hUA i, hWA i⟩) fun i => ⟨hdb i, hB i, hUB i, hWB i⟩).imp
      fun f γ h => ⟨h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩) ?_
    refine List.forall₂_iff_get.2 ⟨by simp, fun i h₁ h₂ => ?_⟩
    simp [hC, hUC, hWC]
  have key := QuasiHamiltonian.wordPairing_handleLetters_append (ρ := ρ) (B := m.bilin) (U := U)
    (W := W) (fun γ X Y => m.bilin_adjointEquiv (φ γ) X Y) m.bilin_comm hU hW A B C h ξ η
    (fun j => by rw [hUC, hξ, ← hC]; rfl) (fun j => by rw [hWC, hη, ← hC]; rfl)
  refine Eq.trans ?_ key
  refine congrArg₂ (fun a b : ℝ => a + b) ?_
    (Finset.sum_congr rfl fun j _ => by rw [← hC]; rfl)
  rw [OrthogonalStructure.momentPairing, wordPairing_eq_of_forall₂ _ _ hl, wordPairing,
    wordPairing, wordCup_comp, wordCup_comp]
  rfl

end LieGroup

end
