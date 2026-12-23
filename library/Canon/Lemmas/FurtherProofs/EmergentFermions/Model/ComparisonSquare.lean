import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.ComparisonCell

/-!
# Associativity cells of a comparison are natural

Three objects cross the words of lines on the two sides of an associativity cell. Each word is
compared with a single line, up to a scalar. So the cells are natural if their scalars change in the
right way when the involution moves one of the three elements.

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.assoc_natural_iff`: multiples of the
  comparisons of lines are natural exactly if the scalars change in the right way.
* `FurtherProofs.EmergentFermions.FermionDelooping.assocCell_natural`: the cells are natural.
-/

universe w' w v u

open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

section Crossing

variable {M : Type u} [Category.{v} M] [MonoidalCategory M]

theorem crossPair_slides {X Y V A A' B B' : M} (e : X ≅ Y) {s : X ⊗ A' ≅ A ⊗ X}
    {s' : Y ⊗ A' ≅ A ⊗ Y} (t : Y ⊗ B' ≅ B ⊗ V) (h : Slides e.hom e.hom s s') :
    crossPair s (whiskerRightIso e B' ≪≫ t) = whiskerRightIso e (A' ⊗ B') ≪≫ crossPair s' t := by
  simpa using crossPair_conj (Iso.refl X) e t h

theorem crossPair_whiskerRight {X Y Z V A A' B B' : M} (e : X ≅ Y) (s : Y ⊗ A' ≅ A ⊗ Z)
    (t : Z ⊗ B' ≅ B ⊗ V) :
    crossPair (whiskerRightIso e A' ≪≫ s) t = whiskerRightIso e (A' ⊗ B') ≪≫ crossPair s t := by
  ext
  simp

variable [BraidedCategory M]

/-- The squares before an associativity cell, with the three objects in one order. -/
theorem crossPair_assocSource (f : M) {g h A A' A'' B B' C C' : M} (s : g ⊗ A' ≅ A ⊗ g)
    (u : h ⊗ A'' ≅ A' ⊗ h) (u₂ : h ⊗ B' ≅ B ⊗ h) (u₃ : h ⊗ C' ≅ C ⊗ h) :
    crossPair (crossTensor (crossTensor (β_ f A) s) u) (crossPair (crossTensor (β_ (f ⊗ g) B) u₂)
      (whiskerRightIso (α_ f g h) C' ≪≫ crossTensor (β_ f C) (crossTensor (β_ g C) u₃))) =
      whiskerRightIso (α_ f g h) _ ≪≫ crossTensor (β_ f (A ⊗ (B ⊗ C)))
        (crossTensor (crossPair s (β_ g (B ⊗ C))) (crossPair u (crossPair u₂ u₃))) := by
  rw [braiding_tensor_left, crossPair_slides _ _ (Slides.associator _ _ _),
    crossPair_slides _ _ (Slides.associator _ _ _)]
  simp only [crossPair_crossTensor, crossPair_braiding]

/-- The squares after an associativity cell, with the three objects in one order. -/
theorem crossPair_assocTarget (f : M) {g h A A' B B' C C' C'' : M} (u : h ⊗ A' ≅ A ⊗ h)
    (u₂ : h ⊗ B' ≅ B ⊗ h) (s : g ⊗ C' ≅ C ⊗ g) (u₃ : h ⊗ C'' ≅ C' ⊗ h) :
    crossPair (whiskerRightIso (α_ f g h) A' ≪≫ crossTensor (β_ f A) (crossTensor (β_ g A) u))
      (crossPair (crossTensor (β_ f B) (crossTensor (β_ g B) u₂))
        (crossTensor (β_ f C) (crossTensor s u₃))) =
      whiskerRightIso (α_ f g h) _ ≪≫ crossTensor (β_ f (A ⊗ (B ⊗ C)))
        (crossTensor (crossPair (β_ g A) (crossPair (β_ g B) s))
          (crossPair u (crossPair u₂ u₃))) := by
  rw [crossPair_whiskerRight]
  simp only [crossPair_crossTensor, crossPair_braiding]

end Crossing

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}

/-- Two objects cross the product of three lines, the first one crossing two of them by the
braiding. -/
theorem LineCrossing.scales_braiding_three (P : LineCrossing F) {g h : M} {e e' : ZMod 2}
    (hg : F.HasCharge e g) (hh : F.HasCharge e' h)
    {b₁ b₂ b₃ b a₁' a₁ a₂' a₂ a₃' m₃ a₃ t' t u s' m s : ZMod 2} (hb : b₁ + (b₂ + b₃) = b)
    (h₁ : F.Carries b₁ h a₁' a₁) (h₂ : F.Carries b₂ h a₂' a₂) (h₃ : F.Carries b₃ h a₃' m₃)
    (h₃' : F.Carries b₃ g m₃ a₃) (hc : F.Carries (b₂ + b₃) h t' t) (ht' : a₂' + a₃' = t')
    (ht : a₂ + m₃ = t) (hu : a₂ + a₃ = u) (hs' : a₁' + t' = s') (hm : a₁ + t = m)
    (hs : a₁ + u = s) (hd : F.Carries b h s' m) (hd' : F.Carries b₃ g m s) :
    Scales (sign (e * a₂ * b₃) * sign (e * a₁ * b₃) * (pairScalar e' a₂ b₂ b₃ *
        pairScalar e' a₁ b₁ (b₂ + b₃)))
      (F.line a₁' ◁ (F.mul ht').hom ≫ (F.mul hs').hom)
      (F.line a₁ ◁ (F.mul hu).hom ≫ (F.mul hs).hom)
      (crossTensor (crossPair (β_ g (F.line a₁)) (crossPair (β_ g (F.line a₂)) (P.cross b₃ g h₃')))
        (crossPair (P.cross b₁ h h₁) (crossPair (P.cross b₂ h h₂) (P.cross b₃ h h₃))))
      (crossTensor (P.cross b₃ g hd') (P.cross b h hd)) := by
  have hc' : F.Carries b₃ g t u := by
    obtain hg' | ⟨e'', hg', h'⟩ := h₃'
    · exact .inl hg'
    · refine .inr ⟨e'', hg', ?_⟩
      rw [← ht, ← hu, h']
      ring
  have e₁ := ((Scales.id (β_ g (F.line a₁))).pair (P.scales_braiding_cross hg h₃' hc' ht hu)).comp
    (P.scales_braiding_cross hg hc' hd' hm hs)
  have e₂ := ((Scales.id (P.cross b₁ h h₁)).pair (P.scales_pair hh rfl h₂ h₃ hc ht' ht)).comp
    (P.scales_pair hh hb h₁ hc hd hs' hm)
  rw [MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom] at e₁ e₂
  have e₃ := e₁.tensor e₂
  rwa [one_mul, one_mul] at e₃

variable {K : Type w} [Group K] {c : CentralInvolution K} {K' : Type w'} [Group K']
  {c' : CentralInvolution K'}

namespace FermionDelooping

open StepDelooping Bicategory.TensorComparison

variable (P : LineCrossing F)

section Natural

variable {r : ComparisonCochain c} {x y : AssociatorCochain c}
  {A B C A' B' C' : FermionDelooping F c} (f : Hom A A') (g : Hom B B') (k : Hom C C')

theorem comparisonSquare_of_not_isZero (hz : ¬ IsZero (f.obj ⊗ g.obj)) :
    comparisonSquare P r f g = crossTensor (β_ f.obj _)
      (P.cross (r.twist A.elt) g.obj (carries_comparison r f g hz)) :=
  dif_neg hz

/-- Multiples of the comparisons of lines are natural at three 1-morphisms exactly if the scalars
change in the right way. -/
theorem assoc_natural_iff (h : r.Compares x y) (hz : ¬ IsZero ((f.obj ⊗ g.obj) ⊗ k.obj))
    {e₁ e₂ e₃ : ZMod 2} (hA : A'.elt = c.shift e₁ A.elt) (hg : F.HasCharge e₂ g.obj)
    (hB : B'.elt = c.shift e₂ B.elt) (hk : F.HasCharge e₃ k.obj) (hC : C'.elt = c.shift e₃ C.elt)
    {a a' : ℂˣ} :
    ((f.obj ⊗ g.obj) ⊗ k.obj) ◁ (scaleIso a'
        (F.assocIso (h.charge A'.elt B'.elt C'.elt))).hom ≫
        (crossPair (assocSquare P y f g k)
          (crossPair (squareTensor (ρ_ f.obj ≪≫ (λ_ f.obj).symm) (comparisonSquare P r g k))
            (comparisonSquare P r f (tensorStep g k)))).hom =
      (crossPair (squareTensor (comparisonSquare P r f g) (ρ_ k.obj ≪≫ (λ_ k.obj).symm))
        (crossPair (comparisonSquare P r (tensorStep f g) k) (assocSquare P x f g k))).hom ≫
        (scaleIso a (F.assocIso (h.charge A.elt B.elt C.elt))).hom ▷
          (f.obj ⊗ (g.obj ⊗ k.obj)) ↔
    (a' : ℂ) * (sign (e₃ * (r.charge A.elt B.elt + r.twist A.elt * e₂)) *
          pairScalar e₃ (r.charge (A.elt * B.elt) C.elt) (r.twist (A.elt * B.elt))
            (x.twist A.elt B.elt) *
          sign (e₃ * (r.charge A.elt B.elt + r.twist A.elt * e₂) *
            (r.twist (A.elt * B.elt) + x.twist A.elt B.elt))) =
      a * (sign (e₂ * (y.charge A.elt B.elt C.elt + r.charge B.elt C.elt) * r.twist A.elt) *
        (pairScalar e₃ (r.charge B.elt C.elt) (r.twist B.elt) (r.twist A.elt) *
          pairScalar e₃ (y.charge A.elt B.elt C.elt) (y.twist A.elt B.elt)
            (r.twist B.elt + r.twist A.elt))) := by
  have hfg : ¬ IsZero (f.obj ⊗ g.obj) := fun hf => hz (isZero_tensor_left hf _)
  have hfgk : ¬ IsZero (f.obj ⊗ (g.obj ⊗ k.obj)) := fun hf => hz (hf.of_iso (α_ _ _ _))
  have hgk : ¬ IsZero (g.obj ⊗ k.obj) := fun hg => hfgk (isZero_tensor_right _ hg)
  have r₁ : r.charge A'.elt B'.elt = r.charge A.elt B.elt + r.twist A.elt * e₂ := by
    rw [hA, hB, r.charge_shift]
  have r₂ : r.charge (A'.elt * B'.elt) C'.elt =
      r.charge (A.elt * B.elt) C.elt + r.twist (A.elt * B.elt) * e₃ := by
    rw [hA, hB, hC, c.shift_mul_shift, r.charge_shift]
  have r₃ : x.charge A'.elt B'.elt C'.elt =
      x.charge A.elt B.elt C.elt + x.twist A.elt B.elt * e₃ := by
    rw [hA, hB, hC, x.charge_shift]
  have r₄ : y.charge A'.elt B'.elt C'.elt =
      y.charge A.elt B.elt C.elt + y.twist A.elt B.elt * e₃ := by
    rw [hA, hB, hC, y.charge_shift]
  have r₅ : r.charge B'.elt C'.elt = r.charge B.elt C.elt + r.twist B.elt * e₃ := by
    rw [hB, hC, r.charge_shift]
  have r₆ : r.charge A'.elt (B'.elt * C'.elt) = r.charge A.elt (B.elt * C.elt) +
      r.twist A.elt * e₂ + r.twist A.elt * e₃ := by
    rw [hA, hB, hC, c.shift_mul_shift, r.charge_shift]
    ring
  rw [assocSquare_of_not_isZero P x f g k hz, assocSquare_of_not_isZero P y f g k hz,
    comparisonSquare_of_not_isZero P f g hfg, comparisonSquare_of_not_isZero P g k hgk,
    comparisonSquare_of_not_isZero P (tensorStep f g) k hz,
    comparisonSquare_of_not_isZero P f (tensorStep g k) hfgk,
    P.cross_tensor (hg.carries (a := r.charge A.elt (B.elt * C.elt)) rfl) (hk.carries r₆)]
  have T := ((Scales.braiding f.obj _).tensor (P.scales_braiding_three hg hk rfl (hk.carries r₄)
    (hk.carries r₅) (hk.carries r₆) (hg.carries rfl) (hk.carries (by rw [r₅, r₆]; ring)) rfl rfl rfl
    rfl rfl rfl (hk.carries (by rw [r₄, r₅, r₆]; ring)) (hg.carries (by ring)))).whiskerRightIso
      (α_ f.obj g.obj k.obj)
  rw [← crossPair_assocTarget] at T
  have hm : r.charge A'.elt B'.elt + (r.charge (A.elt * B.elt) C.elt + x.charge A.elt B.elt C.elt) =
      y.charge A.elt B.elt C.elt + (r.charge B.elt C.elt +
        (r.charge A.elt (B.elt * C.elt) + r.twist A.elt * e₂)) := by
    rw [r₁]
    linear_combination h.charge A.elt B.elt C.elt
  have U := ((Scales.braiding f.obj _).tensor (P.scales_three_pair hg hk
    ((add_comm _ _).trans (h.twist A.elt B.elt)) (hg.carries r₁) (hk.carries r₂) (hk.carries r₃)
    (hk.carries (by rw [r₄, r₅, r₆]; ring)) (hg.carries (by ring)) rfl rfl
    (h.charge A'.elt B'.elt C'.elt) hm (h.charge A.elt B.elt C.elt))).whiskerRightIso
      (α_ f.obj g.obj k.obj)
  rw [← crossPair_assocSource] at U
  have T' := ((Scales.id _).pair ((Scales.squareTensor_left _ f.obj).pair (Scales.id _))).comp T
  have U' := ((Scales.squareTensor_right _ k.obj).pair (Scales.id _)).comp U
  have hγ {a₁ a₂ a₃ b : ZMod 2} (h₁ : a₁ + (a₂ + a₃) = b) : ((ρ_ (F.line a₁)).hom ⊗ₘ 𝟙 _) ≫
      F.line a₁ ◁ (F.mul (rfl : a₂ + a₃ = _)).hom ≫ (F.mul h₁).hom =
        ((ρ_ (F.line a₁) ⊗ᵢ F.mul rfl) ≪≫ F.mul h₁).hom := by
    simp [MonoidalCategory.tensorHom_def]
  have hδ (a₁ a₂ a₃ : ZMod 2) : (𝟙 (F.line a₁) ⊗ₘ (λ_ (F.line a₂)).hom ⊗ₘ 𝟙 (F.line a₃)) ≫
      F.line a₁ ◁ (F.mul rfl).hom ≫ (F.mul rfl).hom =
        (whiskerLeftIso (F.line a₁) (whiskerRightIso (λ_ (F.line a₂)) (F.line a₃) ≪≫ F.mul rfl) ≪≫
          F.mul rfl).hom := by
    simp
  rw [hγ, hγ] at U'
  rw [hδ, hδ] at T'
  refine (Scales.natural_iff U' T' ?_ ?_).trans ?_
  · simp only [one_mul]
    exact mul_ne_zero (mul_ne_zero (sign_ne_zero _) (sign_ne_zero _))
      (mul_ne_zero (pairScalar_ne_zero _ _ _ _) (pairScalar_ne_zero _ _ _ _))
  · exact fun h₀ => hz (F.isZero_of_tensor_line (h₀.of_iso (whiskerLeftIso _
      ((ρ_ _ ⊗ᵢ F.mul rfl) ≪≫ F.mul rfl).symm)))
  · rw [add_comm (r.twist (A.elt * B.elt)), h.twist, mul_add e₂, add_mul,
      add_comm (e₂ * _ * _), sign_add]
    simp only [one_mul, r₁]

/-- Multiples of the comparisons of lines are natural at three 1-morphisms. -/
theorem assoc_natural (h : r.Compares x y) {S : K → K → K → ℂˣ} (hS : IsAssocScalar x y r S) :
    ((f.obj ⊗ g.obj) ⊗ k.obj) ◁ (scaleIso (S A'.elt B'.elt C'.elt)
        (F.assocIso (h.charge A'.elt B'.elt C'.elt))).hom ≫
        (crossPair (assocSquare P y f g k)
          (crossPair (squareTensor (ρ_ f.obj ≪≫ (λ_ f.obj).symm) (comparisonSquare P r g k))
            (comparisonSquare P r f (tensorStep g k)))).hom =
      (crossPair (squareTensor (comparisonSquare P r f g) (ρ_ k.obj ≪≫ (λ_ k.obj).symm))
        (crossPair (comparisonSquare P r (tensorStep f g) k) (assocSquare P x f g k))).hom ≫
        (scaleIso (S A.elt B.elt C.elt) (F.assocIso (h.charge A.elt B.elt C.elt))).hom ▷
          (f.obj ⊗ (g.obj ⊗ k.obj)) := by
  by_cases hz : IsZero ((f.obj ⊗ g.obj) ⊗ k.obj)
  · exact (isZero_tensor_left hz _).eq_of_src _ _
  obtain hf | ⟨e₁, -, hA⟩ := f.isStep
  · exact absurd (isZero_tensor_left (isZero_tensor_left hf _) _) hz
  obtain hg | ⟨e₂, hg, hB⟩ := g.isStep
  · exact absurd (isZero_tensor_left (isZero_tensor_right _ hg) _) hz
  obtain hk | ⟨e₃, hk, hC⟩ := k.isStep
  · exact absurd (isZero_tensor_right _ hk) hz
  refine (assoc_natural_iff P f g k h hz hA hg hB hk hC).2 ?_
  have h₀ := hS e₁ e₂ e₃ A.elt B.elt C.elt
  rwa [← hA, ← hB, ← hC] at h₀

end Natural

variable {φ : K →* K'} {hφ : φ c.elt = c'.elt} {x : AssociatorCochain c}
  {y : AssociatorCochain c'} {r : ComparisonCochain c}

/-- **The cells are natural.** -/
theorem assocCell_natural (h : r.Compares x (y.pullback φ hφ)) {S : K → K → K → ℂˣ}
    (hS : IsAssocScalar x (y.pullback φ hφ) r S) :
    AssocCellNatural (S := tensorAssociator P x) (S' := tensorAssociator P y)
      (comparison P φ hφ r).hom (assocCell P h S) := by
  intro A B C A' B' C' f g k
  have h₁ : (relabel F φ hφ).mapSquare ((tensorAssociator P x).assocNat f g k) =
      homIso (assocSquare P x f g k) :=
    Iso.ext ((Category.id_comp (obj := M) _).trans (Category.comp_id (obj := M) _))
  rw [h₁]
  exact assoc_natural P f g k h hS

end FermionDelooping

end FurtherProofs.EmergentFermions
