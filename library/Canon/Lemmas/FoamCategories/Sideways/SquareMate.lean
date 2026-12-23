/-
Mates of squares of webs between adjoint webs.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Adjoint

/-!
# Mates of squares of webs

Let `S₁`, `S₂` be left adjoint to `M₁`, `M₂` and let `g`, `h` join their sources and their
targets. A foam `α` from `S₂ ++ g` to `h ++ S₁` and a foam `m` from `g ++ M₁` to `M₂ ++ h` are
mates when they agree after closing `m` by the counit of `S₂` and `α` by that of `S₁`. In this
form mates compose along both sides of a square by exchanges alone, so a sideways crossing is
found by composing the mates of small squares.

* `FoamCat.IsSquareMate`: mates of squares.
* `FoamCat.IsSquareMate.unique`: a square has only one mate.
* `FoamCat.IsSquareMate.comp`, `FoamCat.IsSquareMate.comp_adjoint`: composition along the webs
  `g`, `h` and along the adjoint webs.
* `FoamCat.isSquareMate_untranspose`, `FoamCat.isSquareMate_transpose`: the composites with the
  unit and the counit are mates.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable (k : Type u) [CommRing k] (n : ℕ)

/-- The foams `α : S₂ ++ g → h ++ S₁` and `m : g ++ M₁ → M₂ ++ h` are mates: they agree after
closing by the counits `ε₂` and `ε₁`. -/
def IsSquareMate (o' : Option (List ℕ)) (S₂ M₁ g h : List WebStep) (ε₁ ε₂ α m : FoamCell k) :
    Prop :=
  FoamEq k n o' (S₂ ++ g ++ M₁) h (whisk k S₂ [] m * whisk k [] h ε₂)
    (whisk k [] M₁ α * whisk k h [] ε₁)

variable {k n} {o₁ o₁' o₁'' o₂ o₂' o₂'' : Option (List ℕ)}
  {S S₁ S₂ S₃ M M₁ M₂ T₁ T₂ N₁ N₂ g g' h h' l : List WebStep}
  {η η₁ η₂ η₁' η₂' ε ε₁ ε₂ ε₃ ε₁' ε₂' α α' β m m' : FoamCell k}

/-- Equal squares have the same mates. -/
theorem IsSquareMate.congr (hm : IsSquareMate k n o₁' S₂ M₁ g h ε₁ ε₂ α m)
    (hS₁ : IsWebAdjoint k n o₁ o₁' S₁ M₁ η₁ ε₁)
    (e : FoamEq k n o₁ (S₂ ++ g) (h ++ S₁) α α') :
    IsSquareMate k n o₁' S₂ M₁ g h ε₁ ε₂ α' m := by
  refine hm.trans ((e.whisk [] M₁ hS₁.act_right (X := S₂ ++ g ++ M₁) (Y := h ++ S₁ ++ M₁)
    (by simp) (by simp)).mul_right ?_)
  exact whisk_mem h [] hS₁.counit_mem rfl (by simp) (by simp)

/-- A foam into `M ++ h` is recovered from its closure by the counit. -/
theorem untranspose_transpose (hS : IsWebAdjoint k n o₂ o₂' S M η ε)
    (hg : wordAct (webAct n) g o₁' = o₂) (hh : wordAct (webAct n) h o₁' = o₂')
    (hm : m ∈ foamCells k n o₁' g (M ++ h)) :
    FoamEq k n o₁' g (M ++ h)
      (whisk k [] g η * whisk k M [] (whisk k S [] m * whisk k [] h ε)) m := by
  have hx : FoamEq k n o₁' ([] ++ g) ((M ++ S) ++ (M ++ h))
      (whisk k [] g η * whisk k (M ++ S) [] m) (whisk k [] [] m * whisk k [] (M ++ h) η) :=
    FoamEq.exchange hm hg hS.unit_mem
  have e₁ := hx.mul_right (z := M ++ h) (p := whisk k M h ε)
    (whisk_mem M h hS.counit_mem hh (by simp) (by simp))
  have hz := hS.zigzag_right.whisk [] h hh (X := M ++ h) (Y := M ++ h) (by simp) (by simp)
  rw [map_one, map_mul] at hz
  have e₂ := FoamEq.mul_left hm hz
  simp only [map_mul, whisk_whisk, whisk_nil, List.append_nil, List.nil_append, mul_assoc,
    mul_one] at e₁ e₂ ⊢
  exact e₁.trans e₂

/-- **Uniqueness of mates.** -/
theorem IsSquareMate.unique (hm : IsSquareMate k n o₁' S₂ M₁ g h ε₁ ε₂ α m)
    (hm' : IsSquareMate k n o₁' S₂ M₁ g h ε₁ ε₂ α m')
    (hS₂ : IsWebAdjoint k n o₂ o₂' S₂ M₂ η₂ ε₂)
    (hg : wordAct (webAct n) (g ++ M₁) o₁' = o₂) (hh : wordAct (webAct n) h o₁' = o₂')
    (m₁ : m ∈ foamCells k n o₁' (g ++ M₁) (M₂ ++ h))
    (m₂ : m' ∈ foamCells k n o₁' (g ++ M₁) (M₂ ++ h)) :
    FoamEq k n o₁' (g ++ M₁) (M₂ ++ h) m m' := by
  refine (untranspose_transpose hS₂ hg hh m₁).symm.trans
    ((FoamEq.mul_left ?_ ((hm.trans hm'.symm).whisk M₂ [] rfl (X := M₂ ++ (S₂ ++ g ++ M₁))
      (Y := M₂ ++ h) (by simp) (by simp))).trans (untranspose_transpose hS₂ hg hh m₂))
  exact whisk_mem [] (g ++ M₁) hS₂.unit_mem hg (by simp) (by simp)

/-- The composite of the unit, the square and the counit is a mate. -/
theorem isSquareMate_untranspose (hS₁ : IsWebAdjoint k n o₁ o₁' S₁ M₁ η₁ ε₁)
    (hS₂ : IsWebAdjoint k n o₂ o₂' S₂ M₂ η₂ ε₂) (hg : wordAct (webAct n) g o₁ = o₂)
    (hα : α ∈ foamCells k n o₁ (S₂ ++ g) (h ++ S₁)) :
    IsSquareMate k n o₁' S₂ M₁ g h ε₁ ε₂ α
      (whisk k [] (g ++ M₁) η₂ * whisk k M₂ M₁ α * whisk k (M₂ ++ h) [] ε₁) := by
  have hgM : wordAct (webAct n) (g ++ M₁) o₁' = o₂ := wordAct_append_of_eq hS₁.act_right hg
  have hC : whisk k [] M₁ α * whisk k h [] ε₁ ∈ foamCells k n o₁' (S₂ ++ g ++ M₁) h :=
    mul_mem_cells (y := h ++ S₁ ++ M₁) (whisk_mem _ _ hα hS₁.act_right (by simp) (by simp))
      (whisk_mem _ _ hS₁.counit_mem rfl (by simp) (by simp))
  have hx : FoamEq k n o₁' ((S₂ ++ M₂) ++ (S₂ ++ g ++ M₁)) ([] ++ h)
      (whisk k [] (S₂ ++ g ++ M₁) ε₂ * whisk k [] [] (whisk k [] M₁ α * whisk k h [] ε₁))
      (whisk k (S₂ ++ M₂) [] (whisk k [] M₁ α * whisk k h [] ε₁) * whisk k [] h ε₂) :=
    FoamEq.exchange hC (by rw [List.append_assoc, wordAct_append, hgM, hS₂.act_left])
      hS₂.counit_mem
  have m₀ : whisk k S₂ (g ++ M₁) η₂ ∈
      foamCells k n o₁' (S₂ ++ g ++ M₁) (S₂ ++ M₂ ++ (S₂ ++ g ++ M₁)) :=
    whisk_mem _ _ hS₂.unit_mem hgM (by simp) (by simp)
  have e₁ := FoamEq.mul_left m₀ hx.symm
  have hz := hS₂.zigzag_left.whisk [] (g ++ M₁) hgM (X := S₂ ++ g ++ M₁) (Y := S₂ ++ g ++ M₁)
    (by simp) (by simp)
  rw [map_one, map_mul] at hz
  have e₂ := hz.mul_right hC
  simp only [IsSquareMate, map_mul, whisk_whisk, List.append_nil, List.nil_append,
    List.append_assoc, mul_assoc, one_mul] at e₁ e₂ ⊢
  exact e₁.trans e₂

/-- The composite of a unit, a foam and a counit on the other side has that foam as its
mate. -/
theorem isSquareMate_transpose (hS₁ : IsWebAdjoint k n o₁ o₁' S₁ M₁ η₁ ε₁)
    (hS₂ : IsWebAdjoint k n o₂ o₂' S₂ M₂ η₂ ε₂) (hg : wordAct (webAct n) g o₁ = o₂)
    (hh : wordAct (webAct n) h o₁' = o₂') (hm : m ∈ foamCells k n o₁' (g ++ M₁) (M₂ ++ h)) :
    IsSquareMate k n o₁' S₂ M₁ g h ε₁ ε₂
      (whisk k (S₂ ++ g) [] η₁ * whisk k S₂ S₁ m * whisk k [] (h ++ S₁) ε₂) m := by
  have hgM : wordAct (webAct n) (g ++ M₁) o₁' = o₂ := wordAct_append_of_eq hS₁.act_right hg
  have hεε : FoamEq k n o₁' ((S₂ ++ M₂) ++ (h ++ S₁ ++ M₁)) ([] ++ h)
      (whisk k [] (h ++ S₁ ++ M₁) ε₂ * whisk k [] [] (whisk k h [] ε₁))
      (whisk k (S₂ ++ M₂) [] (whisk k h [] ε₁) * whisk k [] h ε₂) :=
    FoamEq.exchange (whisk_mem h [] hS₁.counit_mem rfl (by simp) (by simp))
      (by rw [List.append_assoc, wordAct_append, wordAct_append_of_eq hS₁.act_right hS₁.act_left,
        hh]) hS₂.counit_mem
  have hmε : FoamEq k n o₁' ((g ++ M₁) ++ (S₁ ++ M₁)) ((M₂ ++ h) ++ [])
      (whisk k [] (S₁ ++ M₁) m * whisk k (M₂ ++ h) [] ε₁)
      (whisk k (g ++ M₁) [] ε₁ * whisk k [] [] m) :=
    FoamEq.exchange hS₁.counit_mem (wordAct_append_of_eq hS₁.act_right hS₁.act_left) hm
  have a₁ : whisk k (S₂ ++ g) M₁ η₁ ∈
      foamCells k n o₁' (S₂ ++ g ++ M₁) (S₂ ++ ((g ++ M₁) ++ (S₁ ++ M₁))) :=
    whisk_mem _ _ hS₁.unit_mem hS₁.act_right (by simp) (by simp)
  have a₂ : whisk k S₂ (S₁ ++ M₁) m ∈ foamCells k n o₁'
      (S₂ ++ ((g ++ M₁) ++ (S₁ ++ M₁))) ((S₂ ++ M₂) ++ (h ++ S₁ ++ M₁)) :=
    whisk_mem _ _ hm (wordAct_append_of_eq hS₁.act_right hS₁.act_left) (by simp) (by simp)
  have a₃ : whisk k [] h ε₂ ∈ foamCells k n o₁' (S₂ ++ M₂ ++ h) h :=
    whisk_mem _ _ hS₂.counit_mem hh (by simp) (by simp)
  have e₁ := FoamEq.mul_left (mul_mem_cells a₁ a₂) hεε
  have e₂ := (FoamEq.mul_left a₁ (hmε.whisk S₂ [] rfl
    (X := S₂ ++ ((g ++ M₁) ++ (S₁ ++ M₁))) (Y := S₂ ++ M₂ ++ h) (by simp) (by simp))).mul_right a₃
  have hz := hS₁.zigzag_right.whisk (S₂ ++ g) [] rfl (X := S₂ ++ g ++ M₁) (Y := S₂ ++ g ++ M₁)
    (by simp) (by simp)
  rw [map_one, map_mul] at hz
  have a₄ : whisk k S₂ [] m * whisk k [] h ε₂ ∈ foamCells k n o₁' (S₂ ++ g ++ M₁) h :=
    mul_mem_cells (y := S₂ ++ M₂ ++ h) (whisk_mem _ _ hm rfl (by simp) (by simp)) a₃
  have e₃ := hz.mul_right a₄
  simp only [IsSquareMate, map_mul, whisk_whisk, List.append_nil, List.nil_append,
    List.append_assoc, mul_assoc, one_mul] at e₁ e₂ e₃ ⊢
  exact (e₁.trans (e₂.trans e₃)).symm

/-- **Composition along the two other webs.** -/
theorem IsSquareMate.comp (hS₁ : IsWebAdjoint k n o₁ o₁' S₁ M₁ η₁ ε₁)
    (hS₂ : IsWebAdjoint k n o₂ o₂' S₂ M₂ η₂ ε₂) (hg : wordAct (webAct n) g o₁ = o₂)
    (hh : wordAct (webAct n) h o₁' = o₂')
    (hβ : β ∈ foamCells k n o₂ (S₃ ++ g') (h' ++ S₂))
    (m₁ : m ∈ foamCells k n o₁' (g ++ M₁) (M₂ ++ h))
    (hm : IsSquareMate k n o₁' S₂ M₁ g h ε₁ ε₂ α m)
    (hm' : IsSquareMate k n o₂' S₃ M₂ g' h' ε₂ ε₃ β m') :
    IsSquareMate k n o₁' S₃ M₁ (g' ++ g) (h' ++ h) ε₁ ε₃
      (whisk k [] g β * whisk k h' [] α) (whisk k g' [] m * whisk k [] h m') := by
  have hgM : wordAct (webAct n) (g ++ M₁) o₁' = o₂ := wordAct_append_of_eq hS₁.act_right hg
  have a₁ : whisk k (S₃ ++ g') [] m ∈
      foamCells k n o₁' (S₃ ++ (g' ++ g) ++ M₁) ((S₃ ++ g') ++ (M₂ ++ h)) :=
    whisk_mem _ _ m₁ rfl (by simp) (by simp)
  have e₁ := FoamEq.mul_left a₁ (hm'.whisk [] h hh (X := (S₃ ++ g') ++ (M₂ ++ h))
    (Y := h' ++ h) (by simp) (by simp))
  have hx : FoamEq k n o₁' ((S₃ ++ g') ++ (g ++ M₁)) ((h' ++ S₂) ++ (M₂ ++ h))
      (whisk k [] (g ++ M₁) β * whisk k (h' ++ S₂) [] m)
      (whisk k (S₃ ++ g') [] m * whisk k [] (M₂ ++ h) β) :=
    FoamEq.exchange m₁ hgM hβ
  have e₂ := hx.symm.mul_right (z := h' ++ h) (p := whisk k h' h ε₂)
    (whisk_mem h' h hS₂.counit_mem hh (by simp) (by simp))
  have a₂ : whisk k [] (g ++ M₁) β ∈
      foamCells k n o₁' ((S₃ ++ g') ++ (g ++ M₁)) (h' ++ (S₂ ++ g ++ M₁)) :=
    whisk_mem _ _ hβ hgM (by simp) (by simp)
  have e₃ := FoamEq.mul_left a₂ (hm.whisk h' [] rfl (X := h' ++ (S₂ ++ g ++ M₁))
    (Y := h' ++ h) (by simp) (by simp))
  simp only [IsSquareMate, map_mul, whisk_whisk, List.append_nil, List.nil_append,
    List.append_assoc, mul_assoc] at e₁ e₂ e₃ ⊢
  exact e₁.trans (e₂.trans e₃)

/-- **Composition along the adjoint webs.** -/
theorem IsSquareMate.comp_adjoint (hS₁ : IsWebAdjoint k n o₁ o₁' S₁ M₁ η₁ ε₁)
    (hT₁ : IsWebAdjoint k n o₁' o₁'' T₁ N₁ η₁' ε₁')
    (hS₂ : IsWebAdjoint k n o₂ o₂' S₂ M₂ η₂ ε₂)
    (hT₂ : IsWebAdjoint k n o₂' o₂'' T₂ N₂ η₂' ε₂')
    (hh : wordAct (webAct n) h o₁' = o₂') (hl : wordAct (webAct n) l o₁'' = o₂'')
    (hα : α ∈ foamCells k n o₁ (S₂ ++ g) (h ++ S₁))
    (hβ : β ∈ foamCells k n o₁' (T₂ ++ h) (l ++ T₁))
    (m₁ : m ∈ foamCells k n o₁' (g ++ M₁) (M₂ ++ h))
    (m₂ : m' ∈ foamCells k n o₁'' (h ++ N₁) (N₂ ++ l))
    (hm : IsSquareMate k n o₁' S₂ M₁ g h ε₁ ε₂ α m)
    (hm' : IsSquareMate k n o₁'' T₂ N₁ h l ε₁' ε₂' β m') :
    IsSquareMate k n o₁'' (T₂ ++ S₂) (M₁ ++ N₁) g l
      (whisk k T₁ N₁ ε₁ * ε₁') (whisk k T₂ N₂ ε₂ * ε₂')
      (whisk k T₂ [] α * whisk k [] S₁ β) (whisk k [] N₁ m * whisk k M₂ [] m') := by
  have hhN : wordAct (webAct n) (h ++ N₁) o₁'' = o₂' := wordAct_append_of_eq hT₁.act_right hh
  have a₁ : whisk k (T₂ ++ S₂) N₁ m ∈
      foamCells k n o₁'' (T₂ ++ S₂ ++ (g ++ M₁ ++ N₁)) (T₂ ++ ((S₂ ++ M₂) ++ (h ++ N₁))) :=
    whisk_mem _ _ m₁ hT₁.act_right (by simp) (by simp)
  have hx : FoamEq k n o₁'' ((S₂ ++ M₂) ++ (h ++ N₁)) ([] ++ (N₂ ++ l))
      (whisk k [] (h ++ N₁) ε₂ * whisk k [] [] m')
      (whisk k (S₂ ++ M₂) [] m' * whisk k [] (N₂ ++ l) ε₂) :=
    FoamEq.exchange m₂ hhN hS₂.counit_mem
  have e₁ := (FoamEq.mul_left a₁ (hx.symm.whisk T₂ [] rfl
    (X := T₂ ++ ((S₂ ++ M₂) ++ (h ++ N₁))) (Y := T₂ ++ (N₂ ++ l)) (by simp) (by simp))).mul_right
    (z := l) (p := whisk k [] l ε₂') (whisk_mem [] l hT₂.counit_mem hl (by simp) (by simp))
  have e₂ := (hm.whisk T₂ N₁ hT₁.act_right (X := T₂ ++ S₂ ++ (g ++ M₁ ++ N₁))
    (Y := T₂ ++ (h ++ N₁)) (by simp) (by simp)).mul_right (z := l)
    (p := whisk k T₂ [] m' * whisk k [] l ε₂')
    (mul_mem_cells (y := T₂ ++ (N₂ ++ l)) (whisk_mem _ _ m₂ rfl (by simp) (by simp))
      (whisk_mem [] l hT₂.counit_mem hl (by simp) (by simp)))
  have a₃ : whisk k T₂ (M₁ ++ N₁) α * whisk k (T₂ ++ h) N₁ ε₁ ∈
      foamCells k n o₁'' (T₂ ++ S₂ ++ (g ++ M₁ ++ N₁)) (T₂ ++ h ++ N₁) :=
    mul_mem_cells (y := T₂ ++ h ++ (S₁ ++ M₁) ++ N₁)
      (whisk_mem _ _ hα (wordAct_append_of_eq hT₁.act_right hS₁.act_right) (by simp) (by simp))
      (whisk_mem _ _ hS₁.counit_mem hT₁.act_right (by simp) (by simp))
  have e₃ := FoamEq.mul_left a₃ hm'
  have hy : FoamEq k n o₁'' ((T₂ ++ h) ++ (S₁ ++ M₁ ++ N₁)) ((l ++ T₁) ++ N₁)
      (whisk k [] (S₁ ++ M₁ ++ N₁) β * whisk k (l ++ T₁) [] (whisk k [] N₁ ε₁))
      (whisk k (T₂ ++ h) [] (whisk k [] N₁ ε₁) * whisk k [] N₁ β) :=
    FoamEq.exchange (whisk_mem [] N₁ hS₁.counit_mem hT₁.act_right (by simp) (by simp))
      (by rw [List.append_assoc, wordAct_append, wordAct_append_of_eq hT₁.act_right
        hS₁.act_right, hS₁.act_left]) hβ
  have a₄ : whisk k T₂ (M₁ ++ N₁) α ∈
      foamCells k n o₁'' (T₂ ++ S₂ ++ (g ++ M₁ ++ N₁)) ((T₂ ++ h) ++ (S₁ ++ M₁ ++ N₁)) :=
    whisk_mem _ _ hα (wordAct_append_of_eq hT₁.act_right hS₁.act_right) (by simp) (by simp)
  have e₄ := (FoamEq.mul_left a₄ hy.symm).mul_right (z := l) (p := whisk k l [] ε₁')
    (whisk_mem l [] hT₁.counit_mem rfl (by simp) (by simp))
  simp only [IsSquareMate, map_mul, whisk_whisk, whisk_nil, List.append_nil, List.nil_append,
    List.append_assoc, mul_assoc] at e₁ e₂ e₃ e₄ ⊢
  exact e₁.trans (e₂.trans (e₃.trans e₄))

end FoamCat
