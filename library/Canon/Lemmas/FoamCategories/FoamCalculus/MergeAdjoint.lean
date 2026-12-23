/-
Pairings of foams by the caps of merges.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Passes
import Canon.Lemmas.FoamCategories.Sideways.MergeAdjoint

/-!
# Pairings of foams by the caps of merges

A foam `τ` between merges pairs with a foam `ν` between the adjoint splits when they agree under
the counits; then each determines the other.

* `FoamCat.FoamPairing`: with `mul`, `whisk_upper`, `whisk_lower`, `symm_inverse`, `unique`.
* `FoamCat.mergeCoassoc_pairing`: the reverse seam crossings of merges and of splits pair.
* `FoamCat.swapDown_pairing`, `FoamCat.swapUp_pairing`: so do the exchanges of two merges and of
  two splits.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable (k : Type u) [CommRing k] (n : ℕ)

/-- The foams `τ` from `S₁` to `S₂` and `ν` from `M₂` to `M₁` agree under the counits `ε₁`
and `ε₂`. -/
def FoamPairing (o' : Option (List ℕ)) (S₁ M₂ : List WebStep) (ε₁ ε₂ τ ν : FoamCell k) : Prop :=
  FoamEq k n o' (S₁ ++ M₂) [] (whisk k [] M₂ τ * ε₂) (whisk k S₁ [] ν * ε₁)

variable {k n} {o o' o'' : Option (List ℕ)}
  {S S' S₁ S₂ S₃ M M' M₁ M₂ M₃ : List WebStep}
  {η η' η₁ η₂ η₃ ε ε' ε₁ ε₂ ε₃ τ τ' ν ν' : FoamCell k}

/-- The foam got back from its mate is a foam. -/
theorem foamUnmate_mem (h₁ : IsWebAdjoint k n o o' S₁ M₁ η₁ ε₁)
    (h₂ : IsWebAdjoint k n o o' S₂ M₂ η₂ ε₂) (hν : ν ∈ foamCells k n o' M₂ M₁) :
    foamUnmate S₁ S₂ η₂ ε₁ ν ∈ foamCells k n o S₁ S₂ := by
  refine mul_mem_cells (y := S₁ ++ M₁ ++ S₂) (mul_mem_cells (y := S₁ ++ M₂ ++ S₂) ?_ ?_) ?_
  · exact whisk_mem _ _ h₂.unit_mem rfl (by simp) (by simp)
  · exact whisk_mem _ _ hν h₂.act_left rfl rfl
  · exact whisk_mem _ _ h₁.counit_mem h₂.act_left (by simp) (by simp)

/-- A foam pairs with its mate. -/
theorem foamPairing_foamUnmate (h₁ : IsWebAdjoint k n o o' S₁ M₁ η₁ ε₁)
    (h₂ : IsWebAdjoint k n o o' S₂ M₂ η₂ ε₂) (hν : ν ∈ foamCells k n o' M₂ M₁) :
    FoamPairing k n o' S₁ M₂ ε₁ ε₂ (foamUnmate S₁ S₂ η₂ ε₁ ν) ν := by
  have hC : whisk k S₁ [] ν * ε₁ ∈ foamCells k n o' (S₁ ++ M₂) [] :=
    mul_mem_cells (y := S₁ ++ M₁) (whisk_mem _ _ hν rfl (by simp) (by simp)) h₁.counit_mem
  have hx : FoamEq k n o' ((S₁ ++ M₂) ++ (S₂ ++ M₂)) ([] ++ [])
      (whisk k [] (S₂ ++ M₂) (whisk k S₁ [] ν * ε₁) * whisk k [] [] ε₂)
      (whisk k (S₁ ++ M₂) [] ε₂ * whisk k [] [] (whisk k S₁ [] ν * ε₁)) :=
    FoamEq.exchange h₂.counit_mem (wordAct_append_of_eq h₂.act_right h₂.act_left) hC
  have hz := h₂.zigzag_right.whisk S₁ [] rfl (X := S₁ ++ M₂) (Y := S₁ ++ M₂) (by simp) (by simp)
  rw [map_one, map_mul] at hz
  have m₁ : whisk k S₁ M₂ η₂ ∈ foamCells k n o' (S₁ ++ M₂) (S₁ ++ M₂ ++ (S₂ ++ M₂)) :=
    whisk_mem _ _ h₂.unit_mem h₂.act_right (by simp) (by simp)
  simp only [whisk_whisk, whisk_nil, map_mul, List.append_nil, List.nil_append] at hx hz
  have step := FoamEq.mul_left m₁ hx
  have step' := hz.mul_right hC
  simp only [FoamPairing, foamUnmate, map_mul, whisk_whisk, List.append_nil, List.nil_append,
    mul_assoc, one_mul] at step step' ⊢
  exact step.trans step'

/-- A foam between splits is determined by the foam that pairs with it. -/
theorem FoamPairing.eq_insert (h₁ : IsWebAdjoint k n o o' S₁ M₁ η₁ ε₁)
    (h₂ : IsWebAdjoint k n o o' S₂ M₂ η₂ ε₂) (hν : ν ∈ foamCells k n o' M₂ M₁)
    (h : FoamPairing k n o' S₁ M₂ ε₁ ε₂ τ ν) :
    FoamEq k n o' M₂ M₁ ν
      (whisk k [] M₂ η₁ * whisk k M₁ [] (whisk k [] M₂ τ * ε₂)) := by
  have e := h.whisk M₁ [] rfl (X := M₁ ++ S₁ ++ M₂) (Y := M₁) (by simp) (by simp)
  have m₁ : whisk k [] M₂ η₁ ∈ foamCells k n o' M₂ (M₁ ++ S₁ ++ M₂) :=
    whisk_mem _ _ h₁.unit_mem h₂.act_right (by simp) (by simp)
  have hx : FoamEq k n o' ([] ++ M₂) ((M₁ ++ S₁) ++ M₁)
      (whisk k [] M₂ η₁ * whisk k (M₁ ++ S₁) [] ν)
      (whisk k [] [] ν * whisk k [] M₁ η₁) :=
    FoamEq.exchange hν h₂.act_right h₁.unit_mem
  have m₂ : whisk k M₁ [] ε₁ ∈ foamCells k n o' ((M₁ ++ S₁) ++ M₁) M₁ :=
    whisk_mem _ _ h₁.counit_mem rfl (by simp) (by simp)
  have s₁ := FoamEq.mul_left m₁ e
  have s₂ := hx.mul_right m₂
  have s₃ := FoamEq.mul_left hν h₁.zigzag_right
  simp only [map_mul, whisk_whisk, whisk_nil, List.append_nil, List.nil_append,
    mul_assoc, mul_one] at s₁ s₂ s₃ ⊢
  exact (s₁.trans (s₂.trans s₃)).symm

/-- A foam between merges pairs with only one foam between splits. -/
theorem FoamPairing.unique (h₁ : IsWebAdjoint k n o o' S₁ M₁ η₁ ε₁)
    (h₂ : IsWebAdjoint k n o o' S₂ M₂ η₂ ε₂) (hν : ν ∈ foamCells k n o' M₂ M₁)
    (hν' : ν' ∈ foamCells k n o' M₂ M₁)
    (hττ' : FoamEq k n o S₁ S₂ τ τ') (h : FoamPairing k n o' S₁ M₂ ε₁ ε₂ τ ν)
    (h' : FoamPairing k n o' S₁ M₂ ε₁ ε₂ τ' ν') :
    FoamEq k n o' M₂ M₁ ν ν' := by
  refine (h.eq_insert h₁ h₂ hν).trans (.trans ?_ (h'.eq_insert h₁ h₂ hν').symm)
  refine FoamEq.mul_left (y := M₁ ++ S₁ ++ M₂)
    (whisk_mem _ _ h₁.unit_mem h₂.act_right (by simp) (by simp))
    (((hττ'.whisk [] M₂ h₂.act_right (X := S₁ ++ M₂) (Y := S₂ ++ M₂) (by simp) (by simp)).mul_right
      h₂.counit_mem).whisk M₁ [] rfl (by simp) (by simp))

/-- Pairings compose, in opposite orders. -/
theorem FoamPairing.mul (h₂ : IsWebAdjoint k n o o' S₂ M₂ η₂ ε₂)
    (h₃ : IsWebAdjoint k n o o' S₃ M₃ η₃ ε₃) (hτ : τ ∈ foamCells k n o S₁ S₂)
    (hν' : ν' ∈ foamCells k n o' M₃ M₂) (h : FoamPairing k n o' S₁ M₂ ε₁ ε₂ τ ν)
    (h' : FoamPairing k n o' S₂ M₃ ε₂ ε₃ τ' ν') :
    FoamPairing k n o' S₁ M₃ ε₁ ε₃ (τ * τ') (ν' * ν) := by
  have m₁ : whisk k [] M₃ τ ∈ foamCells k n o' (S₁ ++ M₃) (S₂ ++ M₃) :=
    whisk_mem _ _ hτ h₃.act_right (by simp) (by simp)
  have hx : FoamEq k n o' (S₁ ++ M₃) (S₂ ++ M₂)
      (whisk k [] M₃ τ * whisk k S₂ [] ν') (whisk k S₁ [] ν' * whisk k [] M₂ τ) :=
    FoamEq.exchange hν' h₃.act_right hτ
  have m₂ : whisk k S₁ [] ν' ∈ foamCells k n o' (S₁ ++ M₃) (S₁ ++ M₂) :=
    whisk_mem _ _ hν' rfl (by simp) (by simp)
  have s₁ := FoamEq.mul_left m₁ h'
  have s₂ := hx.mul_right h₂.counit_mem
  have s₃ := FoamEq.mul_left m₂ h
  simp only [FoamPairing, map_mul, mul_assoc] at s₁ s₂ s₃ ⊢
  exact s₁.trans (s₂.trans s₃)

/-- The inverses of a pairing pair. -/
theorem FoamPairing.symm_inverse (h₁ : IsWebAdjoint k n o o' S₁ M₁ η₁ ε₁)
    (h₂ : IsWebAdjoint k n o o' S₂ M₂ η₂ ε₂) (hν : ν ∈ foamCells k n o' M₂ M₁)
    (hτ' : τ' ∈ foamCells k n o S₂ S₁) (hν' : ν' ∈ foamCells k n o' M₁ M₂)
    (hττ : FoamEq k n o S₂ S₂ (τ' * τ) 1) (hνν : FoamEq k n o' M₁ M₁ (ν' * ν) 1)
    (h : FoamPairing k n o' S₁ M₂ ε₁ ε₂ τ ν) :
    FoamPairing k n o' S₂ M₁ ε₂ ε₁ τ' ν' := by
  have m₀ : whisk k S₂ [] ν' ∈ foamCells k n o' (S₂ ++ M₁) (S₂ ++ M₂) :=
    whisk_mem _ _ hν' rfl (by simp) (by simp)
  have e₁ := FoamEq.mul_left m₀ ((hττ.whisk [] M₂ h₂.act_right (X := S₂ ++ M₂) (Y := S₂ ++ M₂)
    (by simp) (by simp)).mul_right h₂.counit_mem)
  have e₂ := FoamEq.mul_left (mul_mem_cells m₀ (whisk_mem (X := S₂ ++ M₂) (Y := S₁ ++ M₂) [] M₂
    hτ' h₂.act_right (by simp) (by simp))) h
  have e₃ := ((FoamEq.exchange hν' h₁.act_right hτ').symm).mul_right (mul_mem_cells
    (whisk_mem (X := S₁ ++ M₂) (Y := S₁ ++ M₁) S₁ [] hν rfl (by simp) (by simp)) h₁.counit_mem)
  have e₄ := (FoamEq.mul_left (whisk_mem (X := S₂ ++ M₁) (Y := S₁ ++ M₁) [] M₁ hτ' h₁.act_right
    (by simp) (by simp)) (hνν.whisk S₁ [] rfl (X := S₁ ++ M₁) (Y := S₁ ++ M₁) (by simp)
      (by simp))).mul_right h₁.counit_mem
  simp only [FoamPairing, map_mul, map_one, mul_assoc, one_mul, mul_one] at e₁ e₂ e₃ e₄ ⊢
  exact (e₁.symm.trans (e₂.trans (e₃.trans e₄))).symm

/-- A pairing under a fixed pair of adjoint webs. -/
theorem FoamPairing.whisk_upper (hS' : IsWebAdjoint k n o' o'' S' M' η' ε')
    (h : FoamPairing k n o' S₁ M₂ ε₁ ε₂ τ ν) :
    FoamPairing k n o'' (S' ++ S₁) (M₂ ++ M') (PresentedBicategory.whisk k S' M' ε₁ * ε')
      (PresentedBicategory.whisk k S' M' ε₂ * ε') (PresentedBicategory.whisk k S' [] τ)
      (PresentedBicategory.whisk k [] M' ν) := by
  have e := (h.whisk S' M' hS'.act_right (X := S' ++ (S₁ ++ M₂) ++ M') (Y := S' ++ M')
    rfl (by simp)).mul_right hS'.counit_mem
  simp only [FoamPairing, map_mul, whisk_whisk, List.append_nil, List.nil_append,
    List.append_assoc, mul_assoc] at e ⊢
  exact e

/-- A pairing above a fixed pair of adjoint webs. -/
theorem FoamPairing.whisk_lower (hS : IsWebAdjoint k n o o' S M η ε)
    (h₁ : IsWebAdjoint k n o' o'' S₁ M₁ η₁ ε₁) (h₂ : IsWebAdjoint k n o' o'' S₂ M₂ η₂ ε₂)
    (hτ : τ ∈ foamCells k n o' S₁ S₂) (hν : ν ∈ foamCells k n o'' M₂ M₁)
    (h : FoamPairing k n o'' S₁ M₂ ε₁ ε₂ τ ν) :
    FoamPairing k n o'' (S₁ ++ S) (M ++ M₂) (PresentedBicategory.whisk k S₁ M₁ ε * ε₁)
      (PresentedBicategory.whisk k S₂ M₂ ε * ε₂) (PresentedBicategory.whisk k [] S τ)
      (PresentedBicategory.whisk k M [] ν) := by
  have hε : PresentedBicategory.whisk k [] M₂ ε ∈ foamCells k n o'' (S ++ M ++ M₂) M₂ :=
    whisk_mem _ _ hS.counit_mem h₂.act_right (by simp) (by simp)
  have hx₁ : FoamEq k n o'' (S₁ ++ (S ++ M ++ M₂)) (S₂ ++ M₂)
      (PresentedBicategory.whisk k [] (S ++ M ++ M₂) τ *
        PresentedBicategory.whisk k S₂ [] (PresentedBicategory.whisk k [] M₂ ε))
      (PresentedBicategory.whisk k S₁ [] (PresentedBicategory.whisk k [] M₂ ε) *
        PresentedBicategory.whisk k [] M₂ τ) :=
    FoamEq.exchange hε (wordAct_append_of_eq h₂.act_right
      (wordAct_append_of_eq hS.act_right hS.act_left)) hτ
  have hx₂ : FoamEq k n o'' ((S ++ M) ++ M₂) ([] ++ M₁)
      (PresentedBicategory.whisk k [] M₂ ε * PresentedBicategory.whisk k [] [] ν)
      (PresentedBicategory.whisk k (S ++ M) [] ν * PresentedBicategory.whisk k [] M₁ ε) :=
    FoamEq.exchange hν h₂.act_right hS.counit_mem
  have s₁ := hx₁.mul_right h₂.counit_mem
  have s₂ := FoamEq.mul_left (whisk_mem (X := S₁ ++ (S ++ M ++ M₂)) (Y := S₁ ++ M₂) S₁ [] hε rfl
    (by simp) (by simp)) h
  have s₃ := (hx₂.whisk S₁ [] rfl (X := S₁ ++ (S ++ M ++ M₂)) (Y := S₁ ++ M₁) (by simp)
    (by simp)).mul_right h₁.counit_mem
  simp only [FoamPairing, map_mul, whisk_whisk, List.append_nil, 
    List.append_assoc, mul_assoc] at s₁ s₂ s₃ ⊢
  exact s₁.trans (s₂.trans s₃)

section Merges

variable (L : List ℕ) (a b c d : ℕ) (R : List ℕ)

/-- The other mate of a reverse seam crossing of splits is got back from it. -/
theorem mergeCoassocAlt_eq_foamUnmate :
    mergeCoassocAlt k L a b c R = foamUnmate (mergeLeft L a b c) (mergeRight L a b c)
      (mergeRightUnit L a b c R k) (mergeLeftCounit L a b c R k)
      (pieceCell k L (.coassoc a b c) R) := by
  simp [mergeCoassocAlt, foamUnmate, placed, mergeRightUnit, mergeLeftCounit, whisk_whisk,
    mul_assoc]

/-- The two mates of a reverse seam crossing of splits are equal. -/
theorem mergeCoassoc_eq_foamUnmate (h : a + b + c ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, b, c] ++ R))) (mergeLeft L a b c) (mergeRight L a b c)
      (mergeCoassoc k L a b c R) (foamUnmate (mergeLeft L a b c) (mergeRight L a b c)
        (mergeRightUnit L a b c R k) (mergeLeftCounit L a b c R k)
        (pieceCell k L (.coassoc a b c) R)) := by
  have hm := foamUnmate_mem (isWebAdjoint_mergeLeft (k := k) L a b c R h)
    (isWebAdjoint_mergeRight L a b c R h) (pieceCell_coassoc_mem L a b c R)
  rw [← mergeCoassocAlt_eq_foamUnmate] at hm ⊢
  refine FoamEq.of_rel_sub ?_ (mergeCoassoc_mem L a b c R h) hm
  simp only [foamRel, Set.mem_union]
  exact .inl (.inl (.inl (.inl (.inr (.inr (.inr (.inr (.inr (.inr
    ⟨L, a, b, c, R, rfl, .inr ⟨rfl, rfl, rfl⟩⟩)))))))))

/-- The reverse seam crossings of merges and of splits pair. -/
theorem mergeCoassoc_pairing (h : a + b + c ≤ n) :
    FoamPairing k n (some (eraseZeros (L ++ [a + b + c] ++ R))) (mergeLeft L a b c)
      (splitRight L a b c) (mergeLeftCounit L a b c R k) (mergeRightCounit L a b c R k)
      (mergeCoassoc k L a b c R) (pieceCell k L (.coassoc a b c) R) :=
  (((mergeCoassoc_eq_foamUnmate L a b c R h).whisk [] (splitRight L a b c)
      (wordAct_splitRight L a b c R) (by simp) (by simp)).mul_right
    (isWebAdjoint_mergeRight L a b c R h).counit_mem).trans
    (foamPairing_foamUnmate (isWebAdjoint_mergeLeft L a b c R h)
      (isWebAdjoint_mergeRight L a b c R h) (pieceCell_coassoc_mem L a b c R))

end Merges

section Exchange

variable (L : List ℕ) (a b : ℕ) (M : List ℕ) (c d : ℕ) (R : List ℕ)

/-- Exchanges of two merges and of the two splits pair. -/
theorem swapDown_pairing (hab : a + b ≤ n) (hcd : c + d ≤ n) :
    FoamPairing k n (some (eraseZeros (L ++ [a + b] ++ M ++ [c + d] ++ R)))
      (mergeWord L a b ++ mergeWord (L ++ [a, b] ++ M) c d)
      (splitWord L a b ++ splitWord (L ++ [a + b] ++ M) c d)
      (whisk k (mergeWord L a b) (splitWord L a b) (pieceCell k (L ++ [a, b] ++ M) (.cap c d) R) *
        pieceCell k L (.cap a b) (M ++ [c + d] ++ R))
      (whisk k (mergeWord (L ++ [a + b] ++ M) c d) (splitWord (L ++ [a + b] ++ M) c d)
          (pieceCell k L (.cap a b) (M ++ [c, d] ++ R)) *
        pieceCell k (L ++ [a + b] ++ M) (.cap c d) R)
      (swapDown k L (.merge a b) M (.merge c d) R)
      (swapDown k L (.split a b) M (.split c d) R) := by
  have hu : (Vertex.merge a b).input.sum ≤ n := by simpa [Vertex.input] using hab
  have hu' : (Vertex.split a b).input.sum ≤ n := by simpa [Vertex.input] using hab
  have hv : (Vertex.merge c d).input.sum ≤ n := by simpa [Vertex.input] using hcd
  have hv' : (Vertex.split c d).input.sum ≤ n := by simpa [Vertex.input] using hcd
  let o : Option (List ℕ) := some (eraseZeros (L ++ [a + b] ++ M ++ [c + d] ++ R))
  let Mu := mergeWord L a b
  let Su := splitWord L a b
  let Mv := mergeWord (L ++ [a + b] ++ M) c d
  let Sv := splitWord (L ++ [a + b] ++ M) c d
  let Mv' := mergeWord (L ++ [a, b] ++ M) c d
  let Sv' := splitWord (L ++ [a, b] ++ M) c d
  have hSu : wordAct (webAct n) Su o = some (eraseZeros (L ++ [a, b] ++ M ++ [c + d] ++ R)) := by
    simpa [o, Su] using wordAct_splitWord (n := n) L a b (M ++ [c + d] ++ R)
  have hSv : wordAct (webAct n) Sv o = some (eraseZeros (L ++ [a + b] ++ M ++ [c, d] ++ R)) :=
    wordAct_splitWord _ c d R
  have hSuv : wordAct (webAct n) (Su ++ Sv) o =
      some (eraseZeros (L ++ [a, b] ++ M ++ [c, d] ++ R)) := by
    rw [wordAct_append, hSv]
    simpa [Su] using wordAct_splitWord (n := n) L a b (M ++ [c, d] ++ R)
  have hDmm : swapDown k L (.merge a b) M (.merge c d) R ∈ foamCells k n
      (some (eraseZeros (L ++ [a, b] ++ M ++ [c, d] ++ R))) (Mu ++ Mv') (Mv ++ Mu) := by
    simpa [Mu, Mv, Mv', Vertex.input, Vertex.output] using swapDown_mem (k := k) L _ M _ R hu hv
  have hDms : swapDown k L (.merge a b) M (.split c d) R ∈ foamCells k n
      (some (eraseZeros (L ++ [a, b] ++ M ++ [c + d] ++ R))) (Mu ++ Sv') (Sv ++ Mu) := by
    simpa [Mu, Sv, Sv', Vertex.input, Vertex.output] using swapDown_mem (k := k) L _ M _ R hu hv'
  have hDss : swapDown k L (.split a b) M (.split c d) R ∈
      foamCells k n o (Su ++ Sv) (Sv' ++ Su) := by
    simpa [o, Su, Sv, Sv', Vertex.input, Vertex.output] using
      swapDown_mem (k := k) L _ M _ R hu' hv'
  have hU : FoamEq k n o (Mu ++ Su ++ Sv) (Mu ++ Su ++ Sv)
      (whisk k Mu [] (swapDown k L (.split a b) M (.split c d) R) *
        whisk k [] Su (swapDown k L (.merge a b) M (.split c d) R) *
        digonSwapUp L M a b (.split c d) R k) 1 := by
    have i₁ := (swapDown_mul_swapUp (k := k) L (.merge a b) M (.split c d) R hu hv').whisk
      (o := o) [] Su hSu (X := Mu ++ Sv' ++ Su) (Y := Mu ++ Sv' ++ Su) (by simp [Mu, Sv',
        Vertex.input]) (by simp [Mu, Sv', Vertex.input])
    have i₂ := (swapDown_mul_swapUp (k := k) L (.split a b) M (.split c d) R hu' hv').whisk
      (o := o) Mu [] rfl (X := Mu ++ Su ++ Sv) (Y := Mu ++ Su ++ Sv) (by simp [Su, Sv,
        Vertex.input]) (by simp [Su, Sv, Vertex.input])
    have m₁ : whisk k Mu [] (swapDown k L (.split a b) M (.split c d) R) ∈
        foamCells k n o (Mu ++ Su ++ Sv) (Mu ++ Sv' ++ Su) :=
      whisk_mem _ _ hDss rfl (by simp) (by simp)
    have m₂ : whisk k Mu [] (swapUp k L (.split a b) M (.split c d) R) ∈
        foamCells k n o (Mu ++ Sv' ++ Su) (Mu ++ Su ++ Sv) :=
      whisk_mem _ _ (swapUp_mem L (.split a b) M (.split c d) R hu' hv') rfl
        (by simp [Su, Sv', Vertex.output]) (by simp [Su, Sv, Vertex.input])
    have s := (FoamEq.mul_left m₁ i₁).mul_right m₂
    simp only [digonSwapUp, map_mul, map_one, mul_assoc, mul_one, Mu, Su] at s i₂ ⊢
    exact s.trans i₂
  have hR := cap_passes_right (k := k) L M a b R (w := .split c d) hab hv'
  have hL := cap_passes_left (k := k) L M c d R (w := .merge a b) hcd hu
  have hC : FoamEq k n o (Mu ++ Su ++ Sv) Sv
      (whisk k [] Sv (pieceCell k L (.cap a b) (M ++ [c, d] ++ R)))
      (whisk k Mu [] (swapDown k L (.split a b) M (.split c d) R) *
        whisk k [] Su (swapDown k L (.merge a b) M (.split c d) R) *
        whisk k Sv [] (pieceCell k L (.cap a b) (M ++ [c + d] ++ R))) := by
    have m₁ : whisk k [] Sv (pieceCell k L (.cap a b) (M ++ [c, d] ++ R)) ∈
        foamCells k n o (Mu ++ Su ++ Sv) Sv :=
      whisk_mem _ _ (pieceCell_cap_mem L a b _ hab) (hSv.trans (by simp)) (by simp [Mu, Su])
        (by simp)
    have m₂ : whisk k Mu [] (swapDown k L (.split a b) M (.split c d) R) *
        whisk k [] Su (swapDown k L (.merge a b) M (.split c d) R) ∈
        foamCells k n o (Mu ++ Su ++ Sv) (Sv ++ (Mu ++ Su)) :=
      mul_mem_cells (y := Mu ++ Sv' ++ Su) (whisk_mem _ _ hDss rfl (by simp) (by simp))
        (whisk_mem _ _ hDms hSu (by simp) (by simp))
    have s₁ := hU.mul_right m₁
    have s₂ := FoamEq.mul_left m₂ hR
    simp only [Vertex.input, Vertex.output, Vertex.word_split, mul_assoc, one_mul, mul_one]
      at s₁ s₂ ⊢
    exact (s₂.trans s₁).symm
  have e₁ := (hC.whisk Mv [] rfl (X := Mv ++ Mu ++ (Su ++ Sv)) (Y := Mv ++ Sv) (by simp)
    (by simp)).mul_right (pieceCell_cap_mem (L ++ [a + b] ++ M) c d R hcd)
  have e₁' := FoamEq.mul_left (whisk_mem (X := Mu ++ Mv' ++ (Su ++ Sv))
    (Y := Mv ++ Mu ++ (Su ++ Sv)) [] (Su ++ Sv) hDmm hSuv (by simp) (by simp)) e₁
  have hx₁ : FoamEq k n o (Mu ++ Mv' ++ (Su ++ Sv)) (Mv ++ Mu ++ (Sv' ++ Su))
      (whisk k [] (Su ++ Sv) (swapDown k L (.merge a b) M (.merge c d) R) *
        whisk k (Mv ++ Mu) [] (swapDown k L (.split a b) M (.split c d) R))
      (whisk k (Mu ++ Mv') [] (swapDown k L (.split a b) M (.split c d) R) *
        whisk k [] (Sv' ++ Su) (swapDown k L (.merge a b) M (.merge c d) R)) :=
    FoamEq.exchange hDss hSuv hDmm
  have hcu : pieceCell k L (.cap a b) (M ++ [c + d] ++ R) ∈ foamCells k n o (Mu ++ Su) [] := by
    simpa [o, Mu, Su] using pieceCell_cap_mem (k := k) (n := n) L a b (M ++ [c + d] ++ R) hab
  have hcv : pieceCell k (L ++ [a + b] ++ M) (.cap c d) R ∈ foamCells k n o (Mv ++ Sv) [] :=
    pieceCell_cap_mem _ c d R hcd
  have hx₂ : FoamEq k n o (Mv ++ Sv ++ (Mu ++ Su)) ([] ++ [])
      (whisk k [] (Mu ++ Su) (pieceCell k (L ++ [a + b] ++ M) (.cap c d) R) *
        whisk k [] [] (pieceCell k L (.cap a b) (M ++ [c + d] ++ R)))
      (whisk k (Mv ++ Sv) [] (pieceCell k L (.cap a b) (M ++ [c + d] ++ R)) *
        whisk k [] [] (pieceCell k (L ++ [a + b] ++ M) (.cap c d) R)) :=
    FoamEq.exchange hcu (by
      rw [wordAct_append, hSu]
      simpa [o, Mu] using wordAct_mergeWord (n := n) L a b (M ++ [c + d] ++ R) hab) hcv
  have e₂ := hx₁.mul_right (mul_mem_cells (y := Mv ++ Sv ++ (Mu ++ Su))
    (whisk_mem Mv Su hDms hSu (by simp) (by simp)) (mul_mem_cells (y := Mu ++ Su)
      (whisk_mem [] (Mu ++ Su) hcv (by
        rw [wordAct_append, hSu]
        simpa [o, Mu] using wordAct_mergeWord (n := n) L a b (M ++ [c + d] ++ R) hab)
        (by simp) (by simp)) hcu))
  have e₃ := FoamEq.mul_left (whisk_mem (X := Mu ++ Mv' ++ (Su ++ Sv))
      (Y := Mu ++ Mv' ++ (Sv' ++ Su)) (Mu ++ Mv') [] hDss rfl (by simp) (by simp))
    ((FoamEq.whisk (o := o) [] Su hL (by simpa [Vertex.input] using hSu)
      (X := Mu ++ Mv' ++ (Sv' ++ Su)) (Y := Mu ++ Su) (by simp [Mu, Mv', Sv', Vertex.input])
      (by simp [Mu])).mul_right hcu)
  have e₄ := FoamEq.mul_left (mul_mem_cells (y := Mv ++ Mu ++ (Sv' ++ Su))
    (mul_mem_cells (y := Mv ++ Mu ++ (Su ++ Sv))
      (whisk_mem (X := Mu ++ Mv' ++ (Su ++ Sv)) [] (Su ++ Sv) hDmm hSuv (by simp) (by simp))
      (whisk_mem (Mv ++ Mu) [] hDss rfl (by simp) (by simp)))
    (whisk_mem (Y := Mv ++ Sv ++ (Mu ++ Su)) Mv Su hDms hSu (by simp) (by simp))) hx₂.symm
  simp only [FoamPairing, digonSwapDown, Vertex.input, Vertex.output, Vertex.word_merge, map_mul,
    whisk_whisk, whisk_nil, List.append_nil, List.nil_append, List.append_assoc, mul_assoc,
    mul_one, o, Mu, Su, Mv, Sv, Mv', Sv'] at e₁' e₂ e₃ e₄ ⊢
  exact e₁'.trans (e₄.trans (e₂.trans e₃.symm))

/-- The inverse exchanges of two merges and of the two splits pair. -/
theorem swapUp_pairing (hab : a + b ≤ n) (hcd : c + d ≤ n) :
    FoamPairing k n (some (eraseZeros (L ++ [a + b] ++ M ++ [c + d] ++ R)))
      (mergeWord (L ++ [a + b] ++ M) c d ++ mergeWord L a b)
      (splitWord (L ++ [a, b] ++ M) c d ++ splitWord L a b)
      (whisk k (mergeWord (L ++ [a + b] ++ M) c d) (splitWord (L ++ [a + b] ++ M) c d)
          (pieceCell k L (.cap a b) (M ++ [c, d] ++ R)) *
        pieceCell k (L ++ [a + b] ++ M) (.cap c d) R)
      (whisk k (mergeWord L a b) (splitWord L a b) (pieceCell k (L ++ [a, b] ++ M) (.cap c d) R) *
        pieceCell k L (.cap a b) (M ++ [c + d] ++ R))
      (swapUp k L (.merge a b) M (.merge c d) R)
      (swapUp k L (.split a b) M (.split c d) R) := by
  have hu : (Vertex.merge a b).input.sum ≤ n := by simpa [Vertex.input] using hab
  have hu' : (Vertex.split a b).input.sum ≤ n := by simpa [Vertex.input] using hab
  have hv : (Vertex.merge c d).input.sum ≤ n := by simpa [Vertex.input] using hcd
  have hv' : (Vertex.split c d).input.sum ≤ n := by simpa [Vertex.input] using hcd
  have h₁ := isWebAdjoint_merge (k := k) (n := n) (L ++ [a, b] ++ M) c d R hcd
  have h₁' := isWebAdjoint_merge (k := k) (n := n) L a b (M ++ [c + d] ++ R) hab
  have h₂ := isWebAdjoint_merge (k := k) (n := n) L a b (M ++ [c, d] ++ R) hab
  have h₂' := isWebAdjoint_merge (k := k) (n := n) (L ++ [a + b] ++ M) c d R hcd
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h₁ h₁' h₂ h₂'
  have m₁ := swapDown_mem (k := k) L _ M _ R hu' hv'
  have m₂ := swapUp_mem (k := k) L _ M _ R hu hv
  have m₃ := swapUp_mem (k := k) L _ M _ R hu' hv'
  have i₁ := swapUp_mul_swapDown (k := k) L _ M _ R hu hv
  have i₂ := swapUp_mul_swapDown (k := k) L _ M _ R hu' hv'
  simp only [Vertex.input, Vertex.output, Vertex.word_merge, Vertex.word_split,
    List.append_assoc, List.cons_append, List.nil_append] at m₁ m₂ m₃ i₁ i₂
  have h := swapDown_pairing (k := k) L a b M c d R hab hcd
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h ⊢
  exact h.symm_inverse (h₁.comp h₁') (h₂.comp h₂') m₁ m₂ m₃ i₁ i₂

end Exchange

end FoamCat
