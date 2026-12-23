/-
Passing generators on classes along the foams of steps at bricks.
-/
import Canon.Lemmas.FloerLinks.ClassCyclic.Brick

/-!
# Generators along steps

A generator of a class of families passes to a class each of whose families has one partner in it,
one step away at a brick, when the height of `a` there is a coordinate and the round trip is a unit.

## Main results

* `FloerLinks.ClassCyclic.HasGeneratorOn.of_pairs`: for any matrices.
* `FloerLinks.ClassCyclic.HasGeneratorOn.of_step`: for the undecorated foams of a step.
-/

open GlFoam GlFoam.FoamBetween GlFoam.Brick LinkPoly.FoamEvaluation MvPolynomial

noncomputable section

namespace FloerLinks.ClassCyclic

variable {N : ℕ} {a b : Fin N} {𝓐 : FunctionRing N} {H H' : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ}
  {h₀ : HeightFamily H N} {h₁ : HeightFamily H' N}

/-- The partner of a colouring of a class, as a colouring of the other class. -/
def classPartner (π : brickClass a b h₀ → HeightFamily H' N)
    (hclass : ∀ γ x, x ≠ a → x ≠ b → h₁.1 x = (π γ).1 x) (γ : brickClass a b h₀) :
    brickClass a b h₁ :=
  ⟨familyColouring H' (π γ).1, mem_brickClass (hclass γ)⟩

/-- The coordinates of the other class are coordinates along partners. -/
theorem swapCoordinate_classPartner {π : brickClass a b h₀ → HeightFamily H' N}
    (hclass : ∀ γ x, x ≠ a → x ≠ b → h₁.1 x = (π γ).1 x)
    (hoff : ∀ γ q, q ≠ p → (π γ).1 a q = (classFamily γ).1 a q)
    (hp : IsCoordinate 𝓐 a b fun γ => (π γ).1 a p) (e : Fin (web H').numEdges) :
    (fun γ => swapCoordinate a b (brickClass a b h₁) e (classPartner π hclass γ)) ∈
      classAlgebra 𝓐 a b (brickClass a b h₀) := by
  refine swapCoordinate_mem _ (fun q => ?_) e
  have h : ∀ γ, classFamily (classPartner π hclass γ) = π γ := fun γ => classFamily_mk _
  rcases eq_or_ne q p with rfl | hq
  · exact hp.congr fun γ => by rw [h]
  · exact (isCoordinate_height q).congr fun γ => by rw [h, hoff γ q hq]

/-- **One partner each, for any matrices.** -/
theorem HasGeneratorOn.of_pairs [IsClassRing a b 𝓐] (h : HasGeneratorOn 𝓐 a b (brickClass a b h₁))
    {π : brickClass a b h₀ → HeightFamily H' N}
    (hclass : ∀ γ x, x ≠ a → x ≠ b → h₁.1 x = (π γ).1 x)
    (hoff : ∀ γ q, q ≠ p → (π γ).1 a q = (classFamily γ).1 a q)
    (hp : IsCoordinate 𝓐 a b fun γ => (π γ).1 a p)
    {A : Matrix (Fin (web H').numEdges → Finset (Fin N))
      (Fin (web H).numEdges → Finset (Fin N)) (RatFunInt N)}
    {B : Matrix (Fin (web H).numEdges → Finset (Fin N))
      (Fin (web H').numEdges → Finset (Fin N)) (RatFunInt N)}
    (hA : CarriesSpan 𝓐 A) (hB : CarriesSpan 𝓐 B)
    (hAcol : ∀ γ (h' : HeightFamily H' N), (∀ x, x ≠ a → x ≠ b → h₁.1 x = h'.1 x) → h' ≠ π γ →
      A (familyColouring H' h'.1) (familyColouring H (classFamily γ).1) = 0)
    (hBcol : ∀ γ γ' : brickClass a b h₀, classFamily γ' ≠ classFamily γ →
      B (familyColouring H (classFamily γ').1) (familyColouring H' (π γ).1) = 0)
    (hunit : ∀ γ, ∃ z, A (familyColouring H' (π γ).1) (familyColouring H (classFamily γ).1) *
        B (familyColouring H (classFamily γ).1) (familyColouring H' (π γ).1) = z ∧
      z ≠ 0 ∧ z⁻¹ ∈ 𝓐) :
    HasGeneratorOn 𝓐 a b (brickClass a b h₀) := by
  have hz := hunit
  simp only [familyColouring_classFamily] at hz hAcol hBcol
  refine h.transfer (classPartner π hclass) (swapCoordinate_classPartner hclass hoff hp) hA hB
    (fun γ δ hδ hne => ?_) (fun γ γ' hγ' hne => ?_) (fun γ => ?_) fun γ => ?_
  · obtain ⟨h', rfl⟩ := exists_familyColouring_eq hδ.1
    exact hAcol γ h' ((sameClass_familyColouring_iff h₁ h').1 hδ.2)
      fun e => hne (by rw [e]; rfl)
  · have := hBcol γ ⟨γ', hγ'⟩ fun e => hne (by
      rw [← familyColouring_classFamily γ, ← e, familyColouring_classFamily ⟨γ', hγ'⟩])
    exact this
  · obtain ⟨z, hz₁, hz₀, -⟩ := hz γ
    exact hz₁.symm ▸ hz₀
  · obtain ⟨z, hz₁, -, hz₂⟩ := hz γ
    exact hz₁.symm ▸ hz₂

variable {m m' : ℕ}

/-- **One partner each, by a step.**  The pair of `a` and `b` must have Euler characteristic
zero. -/
theorem HasGeneratorOn.of_step [IsClassRing a b 𝓐] (hab : a ≠ b)
    (h : HasGeneratorOn 𝓐 a b (brickClass a b h₁))
    {W : ℕ → FoamBetween (web H') (web H)} {W' : ℕ → FoamBetween (web H) (web H')}
    (hW : IsStepFoams N p m W) (hW' : IsStepFoams N p m' W')
    (hf : (∀ g : HeightFamily H N, IsFillable (Γ := web H) (familyColouring H g.1)) ∨
      ∀ g : HeightFamily H' N, IsFillable (Γ := web H') (familyColouring H' g.1))
    {π : brickClass a b h₀ → HeightFamily H' N}
    (hclass : ∀ γ x, x ≠ a → x ≠ b → h₁.1 x = (π γ).1 x)
    (hs : ∀ γ, IsStep p (π γ).1 (classFamily γ).1 ∨ IsStep p (classFamily γ).1 (π γ).1)
    (hp : IsCoordinate 𝓐 a b fun γ => (π γ).1 a p)
    (huniq : ∀ γ (h' : HeightFamily H' N), (∀ x, x ≠ a → x ≠ b → h₁.1 x = h'.1 x) →
      (IsStep p h'.1 (classFamily γ).1 ∨ IsStep p (classFamily γ).1 h'.1) → h' = π γ)
    (huniq' : ∀ γ γ' : brickClass a b h₀,
      (IsStep p (π γ).1 (classFamily γ').1 ∨ IsStep p (classFamily γ').1 (π γ).1) →
        classFamily γ' = classFamily γ)
    (heuler : ∀ γ, stepEuler p (π γ).1 (classFamily γ).1 a b = 0) :
    HasGeneratorOn 𝓐 a b (brickClass a b h₀) := by
  refine h.of_pairs hclass (fun γ q hq => ?_) hp (carriesSpan_colourMatrix (W 0))
    (carriesSpan_colourMatrix (W' 0))
    (fun γ h' hcl hne => hW.colourMatrix_eq_zero 0 _ _ fun hs' => hne (huniq γ h' hcl hs'))
    (fun γ γ' hne => hW'.colourMatrix_eq_zero 0 _ _ fun hs' => hne (huniq' γ γ' hs'.symm))
    fun γ => ?_
  · exact (hs γ).elim (fun hs => ((hs a).1 q hq).symm) fun hs => (hs a).1 q hq
  · obtain ⟨w, w', hw, hne, hu⟩ := stepRoundTrip 𝓐 hab hW hW' (hs γ)
      (hf.elim (fun hf => Or.inr (hf _)) fun hf => Or.inl (hf _))
    refine ⟨w * w', ?_, hne, ?_⟩
    · rw [(hw 0).1, (hw 0).2, stepPower_zero, mul_one, mul_one]
    · rwa [heuler γ, zpow_zero, one_mul] at hu

end FloerLinks.ClassCyclic
