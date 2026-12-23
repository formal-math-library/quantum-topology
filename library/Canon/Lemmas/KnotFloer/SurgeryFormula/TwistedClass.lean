/-
A twisted surgery triangle restricted to one class of generators.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.TwistedAlgebra

/-!
# One class of a twisted surgery triangle

The generators of the three diagrams of a twisted triangle split by the `Spin^c` classes of the
surgery, and the counts keep the classes.  Along injections of index types onto the generators of
one class the counts of that class are again those of a twisted triangle.

## Main definitions

* `KnotFloer.SurgeryFormula.KeepsClass`: the counts from one class go to that class.
* `KnotFloer.SurgeryFormula.comapCoeff`: the counts between renamed generators.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedTriangle.comap`: the triangle of a class.
-/

noncomputable section

open FloerAnalysis.FlavourLevels

namespace KnotFloer.SurgeryFormula

variable {X Y Z X' Y' Z' : Type*}

/-- *The counts keep a class*: from an image of `ι` they reach only images of `κ`. -/
def KeepsClass (ι : X' → X) (κ : Y' → Y) (c : X → Y → ℤ → ZMod 2) : Prop :=
  ∀ x y n, c (ι x) y n ≠ 0 → y ∈ Set.range κ

/-- The counts between renamed generators. -/
def comapCoeff (ι : X' → X) (κ : Y' → Y) (c : X → Y → ℤ → ZMod 2) : X' → Y' → ℤ → ZMod 2 :=
  fun x y n => c (ι x) (κ y) n

/-- A composite of counts that keep a class is computed in the class. -/
theorem convolve_comapCoeff {ι : X' → X} {κ : Y' → Y} {μ : Z' → Z} (hκ : Function.Injective κ)
    {c : X → Y → ℤ → ZMod 2} (d : Y → Z → ℤ → ZMod 2) (hc : KeepsClass ι κ c) (x : X') (z : Z')
    (n : ℤ) :
    convolve (comapCoeff ι κ c) (comapCoeff κ μ d) x z n = convolve c d (ι x) (μ z) n := by
  unfold convolve comapCoeff
  rw [← finsum_mem_range (f := fun y => ∑ k ∈ Finset.Icc 0 n, c (ι x) y k * d y (μ z) (n - k)) hκ]
  refine (finsum_mem_inter_support_eq' _ _ Set.univ fun y hy => ?_).trans (finsum_mem_univ _)
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  exact hc x y k (left_ne_zero_of_mul hk)

variable {G₁ G₂ Q G₁' G₂' Q' : Type*} {P : Type*} [LinearOrder P] {D : Set ℤ}
  {g : G₁ ⊕ Q ≃ G₂} {c₁ : G₁ → G₁ → ℤ → ZMod 2} {c₂ : G₂ → G₂ → ℤ → ZMod 2}
  {cQ : Q → Q → ℤ → ZMod 2} {f₁ : G₁ → G₂ → ℤ → ZMod 2} {f₂ : G₂ → Q → ℤ → ZMod 2}
  {H : G₁ → Q → ℤ → ZMod 2} {A : G₂ → P}

/-- **The twisted triangle of one class.** -/
theorem IsTwistedTriangle.comap (T : IsTwistedTriangle D g c₁ c₂ cQ f₁ f₂ H A) {ι₁ : G₁' → G₁}
    {ι₂ : G₂' → G₂} {ιQ : Q' → Q} (h₁ : Function.Injective ι₁) (h₂ : Function.Injective ι₂)
    (hQ : Function.Injective ιQ) (g' : G₁' ⊕ Q' ≃ G₂')
    (hg : ∀ p, ι₂ (g' p) = g (Sum.map ι₁ ιQ p)) (k₁ : KeepsClass ι₁ ι₁ c₁)
    (k₂ : KeepsClass ι₂ ι₂ c₂) (kQ : KeepsClass ιQ ιQ cQ) (kf₁ : KeepsClass ι₁ ι₂ f₁)
    (kf₂ : KeepsClass ι₂ ιQ f₂) (kH : KeepsClass ι₁ ιQ H) :
    IsTwistedTriangle D g' (comapCoeff ι₁ ι₁ c₁) (comapCoeff ι₂ ι₂ c₂) (comapCoeff ιQ ιQ cQ)
      (comapCoeff ι₁ ι₂ f₁) (comapCoeff ι₂ ιQ f₂) (comapCoeff ι₁ ιQ H) fun y => A (ι₂ y) where
  neg₁ _ _ := T.neg₁ _ _
  neg₂ _ _ := T.neg₂ _ _
  negQ _ _ := T.negQ _ _
  neg_first _ _ := T.neg_first _ _
  neg_second _ _ := T.neg_second _ _
  neg_null _ _ := T.neg_null _ _
  sq₁ x y n hn := by rw [convolve_comapCoeff h₁ _ k₁]; exact T.sq₁ _ _ n hn
  sq₂ x y n hn := by rw [convolve_comapCoeff h₂ _ k₂]; exact T.sq₂ _ _ n hn
  sqQ x y n hn := by rw [convolve_comapCoeff hQ _ kQ]; exact T.sqQ _ _ n hn
  comm_first x y n hn := by
    rw [convolve_comapCoeff h₁ _ k₁, convolve_comapCoeff h₂ _ kf₁]
    exact T.comm_first _ _ n hn
  comm_second x y n hn := by
    rw [convolve_comapCoeff h₂ _ k₂, convolve_comapCoeff hQ _ kf₂]
    exact T.comm_second _ _ n hn
  null x q n hn := by
    rw [convolve_comapCoeff h₂ _ kf₁, convolve_comapCoeff h₁ _ k₁, convolve_comapCoeff hQ _ kH]
    exact T.null _ _ n hn
  lead_first x := by simpa [comapCoeff, hg] using T.lead_first (ι₁ x)
  lower_first x x' hne h := by
    simp only [comapCoeff, hg, Sum.map_inl] at h ⊢
    exact T.lower_first _ _ (fun e => hne (h₁ e)) h
  first_le x q h := by
    simp only [comapCoeff, hg, Sum.map_inl, Sum.map_inr] at h ⊢
    exact T.first_le _ _ h
  lead_second q := by simpa [comapCoeff, hg] using T.lead_second (ιQ q)
  lower_second q q' hne h := by
    simp only [comapCoeff, hg, Sum.map_inr] at h ⊢
    exact T.lower_second _ _ (fun e => hne (hQ e)) h
  lower_middle q x h := by
    simp only [comapCoeff, hg, Sum.map_inl, Sum.map_inr] at h ⊢
    exact T.lower_middle _ _ h
  middle_le q q' h := by
    simp only [comapCoeff, hg, Sum.map_inr] at h ⊢
    exact T.middle_le _ _ h
  null_le x q h := by
    simp only [comapCoeff, hg, Sum.map_inl, Sum.map_inr] at h ⊢
    exact T.null_le _ _ h

end KnotFloer.SurgeryFormula
