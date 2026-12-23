/-
Adjoint webs and mates of foams.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Congruence

/-!
# Adjoint webs and mates of foams

A web `S` with a web `M` back, a unit from the empty web to `M ++ S` and a counit from `S ++ M`
to the empty web that satisfy the two zigzags, carries a foam between two such webs to a foam
between their adjoints in the other direction, its mate.

* `FoamCat.IsWebAdjoint`, `FoamCat.IsWebAdjoint.comp`: adjoint webs compose.
* `FoamCat.foamMate_mul`: taking mates reverses vertical composition.
* `FoamCat.foamMate_injective`: taking mates loses nothing.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable (k : Type u) [CommRing k] (n : ℕ)

/-- The webs `S` out of `o` and `M` out of `o'` are adjoint by the unit `η` and the counit `ε`. -/
structure IsWebAdjoint (o o' : Option (List ℕ)) (S M : List WebStep) (η ε : FoamCell k) :
    Prop where
  /-- The target of `S`. -/
  act_left : wordAct (webAct n) S o = o'
  /-- The target of `M`. -/
  act_right : wordAct (webAct n) M o' = o
  /-- The unit is a foam. -/
  unit_mem : η ∈ foamCells k n o [] (M ++ S)
  /-- The counit is a foam. -/
  counit_mem : ε ∈ foamCells k n o' (S ++ M) []
  /-- The zigzag on `S`. -/
  zigzag_left : FoamEq k n o S S (whisk k S [] η * whisk k [] S ε) 1
  /-- The zigzag on `M`. -/
  zigzag_right : FoamEq k n o' M M (whisk k [] M η * whisk k M [] ε) 1

variable {k n}

/-- The mate of a foam `σ` from `S₁` to `S₂`: a foam from `M₂` to `M₁`. -/
noncomputable def foamMate (M₁ M₂ : List WebStep) (η₁ ε₂ σ : FoamCell k) : FoamCell k :=
  whisk k [] M₂ η₁ * whisk k M₁ M₂ σ * whisk k M₁ [] ε₂

variable {o o' o'' : Option (List ℕ)} {S S' S₁ S₂ S₃ M M' M₁ M₂ M₃ : List WebStep}
  {η η' η₁ η₂ η₃ ε ε' ε₁ ε₂ ε₃ σ σ' τ : FoamCell k}

/-- Adjoint webs compose, with the nested unit and counit. -/
theorem IsWebAdjoint.comp (h : IsWebAdjoint k n o o' S M η ε)
    (h' : IsWebAdjoint k n o' o'' S' M' η' ε') :
    IsWebAdjoint k n o o'' (S' ++ S) (M ++ M') (η * whisk k M S η')
      (whisk k S' M' ε * ε') where
  act_left := wordAct_append_of_eq h.act_left h'.act_left
  act_right := wordAct_append_of_eq h'.act_right h.act_right
  unit_mem := mul_mem_cells h.unit_mem (whisk_mem M S h'.unit_mem h.act_left (by simp) (by simp))
  counit_mem := mul_mem_cells (y := S' ++ M')
    (whisk_mem S' M' h.counit_mem h'.act_right (by simp) (by simp)) h'.counit_mem
  zigzag_left := by
    have hη := whisk_mem (X := S) (Y := M' ++ S' ++ S) [] S h'.unit_mem h.act_left (by simp)
      (by simp)
    have hx : FoamEq k n o ((S ++ M) ++ S) ([] ++ (M' ++ S' ++ S))
        (whisk k [] S ε * whisk k [] [] (whisk k [] S η'))
        (whisk k (S ++ M) [] (whisk k [] S η') * whisk k [] (M' ++ S' ++ S) ε) :=
      FoamEq.exchange hη h.act_left h.counit_mem
    rw [whisk_whisk, whisk_whisk] at hx
    simp only [List.append_nil, List.nil_append] at hx
    have hx' := hx.whisk S' [] rfl (X := S' ++ (S ++ M ++ S)) (Y := S' ++ (M' ++ S' ++ S))
      (by simp) (by simp)
    rw [map_mul, map_mul] at hx'
    simp only [whisk_whisk, List.append_nil] at hx'
    have hz := h.zigzag_left.whisk S' [] rfl (X := S' ++ S) (Y := S' ++ S) (by simp) (by simp)
    have hz' := h'.zigzag_left.whisk [] S h.act_left (X := S' ++ S) (Y := S' ++ S) (by simp)
      (by simp)
    rw [map_one, map_mul] at hz hz'
    simp only [whisk_whisk, List.append_nil, List.nil_append] at hz hz'
    have m₁ : whisk k (S' ++ S) [] η ∈ foamCells k n o (S' ++ S) (S' ++ (S ++ M ++ S)) :=
      whisk_mem _ _ h.unit_mem rfl (by simp) (by simp)
    have m₄ : whisk k [] (S' ++ S) ε' ∈ foamCells k n o (S' ++ (M' ++ S' ++ S)) (S' ++ S) :=
      whisk_mem _ _ h'.counit_mem (wordAct_append_of_eq h.act_left h'.act_left) (by simp) (by simp)
    have step := (FoamEq.mul_left m₁ hx'.symm).mul_right m₄
    have step' := hz.mul_right (mul_mem_cells
      (whisk_mem (X := S' ++ S) (Y := S' ++ (M' ++ S' ++ S)) S' S h'.unit_mem h.act_left (by simp)
        (by simp)) m₄)
    rw [map_mul, map_mul]
    simp only [whisk_whisk, List.append_nil, List.nil_append, List.append_assoc, mul_assoc]
      at step step' hz' ⊢
    exact step.trans (step'.trans (by simpa using hz'))
  zigzag_right := by
    have hη := whisk_mem (X := M) (Y := M ++ (M' ++ S')) M [] h'.unit_mem rfl (by simp) (by simp)
    have hε := whisk_mem (X := S ++ M ++ M') (Y := M') [] M' h.counit_mem h'.act_right (by simp)
      (by simp)
    have hx : FoamEq k n o'' (([] : List WebStep) ++ (S ++ M ++ M')) ((M' ++ S') ++ M')
        (whisk k [] (S ++ M ++ M') η' * whisk k (M' ++ S') [] (whisk k [] M' ε))
        (whisk k [] [] (whisk k [] M' ε) * whisk k [] M' η') :=
      FoamEq.exchange hε (wordAct_append_of_eq h'.act_right
        (wordAct_append_of_eq h.act_right h.act_left)) h'.unit_mem
    simp only [whisk_whisk, List.append_nil, List.nil_append] at hx
    have hx' := hx.whisk M [] rfl (X := M ++ (S ++ M ++ M')) (Y := M ++ (M' ++ S' ++ M'))
      (by simp) (by simp)
    rw [map_mul, map_mul] at hx'
    simp only [whisk_whisk, List.append_nil] at hx'
    have hz := h.zigzag_right.whisk [] M' h'.act_right (X := M ++ M') (Y := M ++ M') (by simp)
      (by simp)
    have hz' := h'.zigzag_right.whisk M [] rfl (X := M ++ M') (Y := M ++ M') (by simp) (by simp)
    rw [map_one, map_mul] at hz hz'
    simp only [whisk_whisk, List.append_nil, List.nil_append] at hz hz'
    have m₁ : whisk k [] (M ++ M') η ∈ foamCells k n o'' (M ++ M') (M ++ (S ++ M ++ M')) :=
      whisk_mem _ _ h.unit_mem (wordAct_append_of_eq h'.act_right h.act_right) (by simp) (by simp)
    have m₄ : whisk k (M ++ M') [] ε' ∈ foamCells k n o'' (M ++ (M' ++ S' ++ M')) (M ++ M') :=
      whisk_mem _ _ h'.counit_mem rfl (by simp) (by simp)
    have step := (FoamEq.mul_left m₁ hx').mul_right m₄
    have step' := hz.mul_right (mul_mem_cells
      (whisk_mem (X := M ++ M') (Y := M ++ (M' ++ S' ++ M')) M M' h'.unit_mem h'.act_right
        (by simp) (by simp)) m₄)
    rw [map_mul, map_mul]
    simp only [whisk_whisk, List.append_nil, List.nil_append, List.append_assoc, mul_assoc]
      at step step' hz' ⊢
    exact step.trans (step'.trans (by simpa using hz'))

/-- The mate of a foam is a foam between the adjoint webs. -/
theorem foamMate_mem (h₁ : IsWebAdjoint k n o o' S₁ M₁ η₁ ε₁)
    (h₂ : IsWebAdjoint k n o o' S₂ M₂ η₂ ε₂) (hσ : σ ∈ foamCells k n o S₁ S₂) :
    foamMate M₁ M₂ η₁ ε₂ σ ∈ foamCells k n o' M₂ M₁ := by
  refine mul_mem_cells (y := M₁ ++ S₂ ++ M₂) (mul_mem_cells (y := M₁ ++ S₁ ++ M₂) ?_ ?_) ?_
  · exact whisk_mem _ _ h₁.unit_mem h₂.act_right (by simp) (by simp)
  · exact whisk_mem _ _ hσ h₂.act_right rfl rfl
  · exact whisk_mem _ _ h₂.counit_mem rfl (by simp) (by simp)

/-- The mate of the identity is the identity. -/
theorem foamMate_one (h : IsWebAdjoint k n o o' S M η ε) :
    FoamEq k n o' M M (foamMate M M η ε 1) 1 := by
  simpa [foamMate] using h.zigzag_right

/-- Equal foams have equal mates. -/
theorem foamMate_congr (h₁ : IsWebAdjoint k n o o' S₁ M₁ η₁ ε₁)
    (h₂ : IsWebAdjoint k n o o' S₂ M₂ η₂ ε₂) (hσ : FoamEq k n o S₁ S₂ σ σ') :
    FoamEq k n o' M₂ M₁ (foamMate M₁ M₂ η₁ ε₂ σ) (foamMate M₁ M₂ η₁ ε₂ σ') := by
  refine (FoamEq.mul_left ?_ (hσ.whisk M₁ M₂ h₂.act_right (X := M₁ ++ S₁ ++ M₂)
    (Y := M₁ ++ S₂ ++ M₂) rfl rfl)).mul_right (z := M₁) ?_
  · exact whisk_mem _ _ h₁.unit_mem h₂.act_right (by simp) (by simp)
  · exact whisk_mem _ _ h₂.counit_mem rfl (by simp) (by simp)

/-- A mate under the counit of the first web. -/
theorem whisk_foamMate_mul_counit (h₂ : IsWebAdjoint k n o o' S₂ M₂ η₂ ε₂)
    (h₃ : IsWebAdjoint k n o o' S₃ M₃ η₃ ε₃) (hτ : τ ∈ foamCells k n o S₂ S₃) :
    FoamEq k n o' (S₂ ++ M₃) [] (whisk k S₂ [] (foamMate M₂ M₃ η₂ ε₃ τ) * ε₂)
      (whisk k [] M₃ τ * ε₃) := by
  have hC : whisk k [] M₃ τ * ε₃ ∈ foamCells k n o' (S₂ ++ M₃) [] :=
    mul_mem_cells (y := S₃ ++ M₃) (whisk_mem _ _ hτ h₃.act_right (by simp) (by simp))
      h₃.counit_mem
  have hx : FoamEq k n o' ((S₂ ++ M₂) ++ (S₂ ++ M₃)) ([] ++ [])
      (whisk k [] (S₂ ++ M₃) ε₂ * whisk k [] [] (whisk k [] M₃ τ * ε₃))
      (whisk k (S₂ ++ M₂) [] (whisk k [] M₃ τ * ε₃) * whisk k [] [] ε₂) :=
    FoamEq.exchange hC (wordAct_append_of_eq h₃.act_right h₂.act_left) h₂.counit_mem
  have hz := h₂.zigzag_left.whisk [] M₃ h₃.act_right (X := S₂ ++ M₃) (Y := S₂ ++ M₃) (by simp)
    (by simp)
  rw [map_one, map_mul] at hz
  have m₁ : whisk k S₂ M₃ η₂ ∈ foamCells k n o' (S₂ ++ M₃) (S₂ ++ M₂ ++ (S₂ ++ M₃)) :=
    whisk_mem _ _ h₂.unit_mem h₃.act_right (by simp) (by simp)
  simp only [whisk_whisk, whisk_nil, map_mul, List.append_nil, List.nil_append] at hx hz
  have step := FoamEq.mul_left m₁ hx.symm
  have step' := hz.mul_right hC
  simp only [foamMate, map_mul, whisk_whisk, List.append_nil, mul_assoc] at step step' ⊢
  exact step.trans (step'.trans (FoamEq.of_eq (one_mul _)))

/-- Taking mates reverses vertical composition. -/
theorem foamMate_mul (h₁ : IsWebAdjoint k n o o' S₁ M₁ η₁ ε₁)
    (h₂ : IsWebAdjoint k n o o' S₂ M₂ η₂ ε₂) (h₃ : IsWebAdjoint k n o o' S₃ M₃ η₃ ε₃)
    (hσ : σ ∈ foamCells k n o S₁ S₂) (hτ : τ ∈ foamCells k n o S₂ S₃) :
    FoamEq k n o' M₃ M₁ (foamMate M₂ M₃ η₂ ε₃ τ * foamMate M₁ M₂ η₁ ε₂ σ)
      (foamMate M₁ M₃ η₁ ε₃ (σ * τ)) := by
  have hA := foamMate_mem h₂ h₃ hτ
  have hB : η₁ * whisk k M₁ [] σ ∈ foamCells k n o [] (M₁ ++ S₂) :=
    mul_mem_cells (y := M₁ ++ S₁) h₁.unit_mem (whisk_mem _ _ hσ rfl (by simp) (by simp))
  have hx : FoamEq k n o' ([] ++ M₃) ((M₁ ++ S₂) ++ M₂)
      (whisk k [] M₃ (η₁ * whisk k M₁ [] σ) *
        whisk k (M₁ ++ S₂) [] (foamMate M₂ M₃ η₂ ε₃ τ))
      (whisk k [] [] (foamMate M₂ M₃ η₂ ε₃ τ) * whisk k [] M₂ (η₁ * whisk k M₁ [] σ)) :=
    FoamEq.exchange hA h₃.act_right hB
  have m₁ : whisk k [] M₃ (η₁ * whisk k M₁ [] σ) ∈ foamCells k n o' M₃ (M₁ ++ S₂ ++ M₃) :=
    whisk_mem _ _ hB h₃.act_right (by simp) (by simp)
  have m₄ : whisk k M₁ [] ε₂ ∈ foamCells k n o' (M₁ ++ S₂ ++ M₂) M₁ :=
    whisk_mem _ _ h₂.counit_mem rfl (by simp) (by simp)
  have hC := (whisk_foamMate_mul_counit h₂ h₃ hτ).whisk M₁ [] rfl (X := M₁ ++ S₂ ++ M₃) (Y := M₁)
    (by simp) (by simp)
  have step := hx.symm.mul_right m₄
  have step' := FoamEq.mul_left m₁ hC
  simp only [foamMate, map_mul, whisk_whisk, List.append_nil, List.nil_append,
    List.append_assoc, mul_assoc] at step step' ⊢
  exact step.trans step'

/-- The inverse of taking mates. -/
noncomputable def foamUnmate (S₁ S₂ : List WebStep) (η₂ ε₁ ν : FoamCell k) : FoamCell k :=
  whisk k S₁ [] η₂ * whisk k S₁ S₂ ν * whisk k [] S₂ ε₁

/-- The mate determines the foam. -/
theorem foamUnmate_foamMate (h₁ : IsWebAdjoint k n o o' S₁ M₁ η₁ ε₁)
    (h₂ : IsWebAdjoint k n o o' S₂ M₂ η₂ ε₂) (hσ : σ ∈ foamCells k n o S₁ S₂) :
    FoamEq k n o S₁ S₂ (foamUnmate S₁ S₂ η₂ ε₁ (foamMate M₁ M₂ η₁ ε₂ σ)) σ := by
  have hB : η₁ * whisk k M₁ [] σ ∈ foamCells k n o [] (M₁ ++ S₂) :=
    mul_mem_cells (y := M₁ ++ S₁) h₁.unit_mem (whisk_mem _ _ hσ rfl (by simp) (by simp))
  have hx : FoamEq k n o ([] ++ []) ((M₁ ++ S₂) ++ (M₂ ++ S₂))
      (whisk k [] [] (η₁ * whisk k M₁ [] σ) * whisk k (M₁ ++ S₂) [] η₂)
      (whisk k [] [] η₂ * whisk k [] (M₂ ++ S₂) (η₁ * whisk k M₁ [] σ)) :=
    FoamEq.exchange h₂.unit_mem rfl hB
  have hx' := hx.whisk S₁ [] rfl (X := S₁) (Y := S₁ ++ (M₁ ++ S₂ ++ (M₂ ++ S₂))) (by simp)
    (by simp)
  have hy : FoamEq k n o ((S₁ ++ M₁) ++ S₁) ([] ++ S₂)
      (whisk k [] S₁ ε₁ * whisk k [] [] σ)
      (whisk k (S₁ ++ M₁) [] σ * whisk k [] S₂ ε₁) :=
    FoamEq.exchange hσ h₁.act_left h₁.counit_mem
  have hz₂ := h₂.zigzag_left.whisk (S₁ ++ M₁) [] rfl (X := S₁ ++ M₁ ++ S₂)
    (Y := S₁ ++ M₁ ++ S₂) (by simp) (by simp)
  rw [map_one, map_mul] at hz₂
  have mB : whisk k S₁ [] (η₁ * whisk k M₁ [] σ) ∈ foamCells k n o S₁ (S₁ ++ M₁ ++ S₂) :=
    whisk_mem _ _ hB rfl (by simp) (by simp)
  have mη : whisk k S₁ [] η₁ ∈ foamCells k n o S₁ (S₁ ++ M₁ ++ S₁) :=
    whisk_mem _ _ h₁.unit_mem rfl (by simp) (by simp)
  have mε : whisk k [] S₂ ε₁ ∈ foamCells k n o (S₁ ++ M₁ ++ S₂) S₂ :=
    whisk_mem _ _ h₁.counit_mem h₂.act_left (by simp) (by simp)
  have mεε : whisk k (S₁ ++ M₁) S₂ ε₂ ∈
      foamCells k n o (S₁ ++ (M₁ ++ S₂ ++ (M₂ ++ S₂))) (S₁ ++ M₁ ++ S₂) :=
    whisk_mem _ _ h₂.counit_mem h₂.act_left (by simp) (by simp)
  have step₁ := hx'.symm.mul_right (mul_mem_cells mεε mε)
  have step₂ := (FoamEq.mul_left mB hz₂).mul_right mε
  have step₃ := FoamEq.mul_left mη hy.symm
  have step₄ := h₁.zigzag_left.mul_right (z := S₂) hσ
  simp only [foamMate, foamUnmate, map_mul, whisk_whisk, whisk_nil, List.append_nil,
    List.nil_append, List.append_assoc, mul_assoc, one_mul, mul_one] at *
  exact step₁.trans (step₂.trans (step₃.trans step₄))

/-- Foams with equal mates are equal. -/
theorem foamMate_injective (h₁ : IsWebAdjoint k n o o' S₁ M₁ η₁ ε₁)
    (h₂ : IsWebAdjoint k n o o' S₂ M₂ η₂ ε₂) (hσ : σ ∈ foamCells k n o S₁ S₂)
    (hσ' : σ' ∈ foamCells k n o S₁ S₂)
    (h : FoamEq k n o' M₂ M₁ (foamMate M₁ M₂ η₁ ε₂ σ) (foamMate M₁ M₂ η₁ ε₂ σ')) :
    FoamEq k n o S₁ S₂ σ σ' := by
  refine (foamUnmate_foamMate h₁ h₂ hσ).symm.trans
    (((FoamEq.mul_left ?_ (h.whisk S₁ S₂ h₂.act_left (X := S₁ ++ M₂ ++ S₂)
      (Y := S₁ ++ M₁ ++ S₂) rfl rfl)).mul_right (z := S₂) ?_).trans
        (foamUnmate_foamMate h₁ h₂ hσ'))
  · exact whisk_mem _ _ h₂.unit_mem rfl (by simp) (by simp)
  · exact whisk_mem _ _ h₁.counit_mem h₂.act_left (by simp) (by simp)

end FoamCat
