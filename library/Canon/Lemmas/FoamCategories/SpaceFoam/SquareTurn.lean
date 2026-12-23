/-
Squares of webs turned by half a turn.
-/
import Canon.Lemmas.FoamCategories.Sideways.SquareMate

/-!
# Squares of webs turned by half a turn

A square of webs between adjoint webs turns by a quarter when it is replaced by its mate. If the
other two sides have adjoints as well, a second quarter is possible, and two quarters make half a
turn. So a foam known after half a turn is known after each quarter.

* `FoamCat.IsSquareMate.units`: mates agree also after opening them by the units.
* `FoamCat.IsSquareMate.unique_square`: a foam is the square of at most one foam.
* `FoamCat.IsSquareMate.double`: two quarters are half a turn.
* `FoamCat.IsSquareMate.of_double`, `FoamCat.IsSquareMate.of_double_right`: half a turn and one
  quarter determine the other quarter.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {o₁ o₁' o₂ o₂' : Option (List ℕ)}
  {S₁ S₂ M₁ M₂ g h : List WebStep} {η₁ η₂ ε₁ ε₂ α α' m : FoamCell k}

/-- Mates of a square agree after opening them by the units. -/
theorem IsSquareMate.units (hS₁ : IsWebAdjoint k n o₁ o₁' S₁ M₁ η₁ ε₁)
    (hS₂ : IsWebAdjoint k n o₂ o₂' S₂ M₂ η₂ ε₂) (hg : wordAct (webAct n) g o₁ = o₂)
    (hh : wordAct (webAct n) h o₁' = o₂') (hα : α ∈ foamCells k n o₁ (S₂ ++ g) (h ++ S₁))
    (m₁ : m ∈ foamCells k n o₁' (g ++ M₁) (M₂ ++ h))
    (hm : IsSquareMate k n o₁' S₂ M₁ g h ε₁ ε₂ α m) :
    FoamEq k n o₁ g (M₂ ++ h ++ S₁) (whisk k g [] η₁ * whisk k [] S₁ m)
      (whisk k [] g η₂ * whisk k M₂ [] α) := by
  have hgM : wordAct (webAct n) (g ++ M₁) o₁' = o₂ := wordAct_append_of_eq hS₁.act_right hg
  have hMS : wordAct (webAct n) (M₁ ++ S₁) o₁ = o₁ := wordAct_append_of_eq hS₁.act_left
    hS₁.act_right
  have a₁ : whisk k [] (g ++ M₁) η₂ ∈ foamCells k n o₁' (g ++ M₁) (M₂ ++ S₂ ++ (g ++ M₁)) :=
    whisk_mem _ _ hS₂.unit_mem hgM (by simp) (by simp)
  have a₂ : whisk k M₂ M₁ α ∈ foamCells k n o₁' (M₂ ++ S₂ ++ (g ++ M₁)) (M₂ ++ h ++ S₁ ++ M₁) :=
    whisk_mem _ _ hα hS₁.act_right (by simp) (by simp)
  have a₃ : whisk k (M₂ ++ h) [] ε₁ ∈ foamCells k n o₁' (M₂ ++ h ++ S₁ ++ M₁) (M₂ ++ h) :=
    whisk_mem _ _ hS₁.counit_mem rfl (by simp) (by simp)
  have e₀ := hm.unique (isSquareMate_untranspose hS₁ hS₂ hg hα) hS₂ hgM hh m₁
    (mul_mem_cells (mul_mem_cells a₁ a₂) a₃)
  have e₁ := FoamEq.mul_left (p := whisk k g [] η₁) (z := M₂ ++ h ++ S₁)
    (whisk_mem (X := g) (Y := g ++ M₁ ++ S₁) g [] hS₁.unit_mem rfl (by simp) (by simp))
    (e₀.whisk [] S₁ hS₁.act_left rfl rfl)
  have hx : FoamEq k n o₁ ([] ++ g) ((M₂ ++ S₂) ++ (g ++ M₁ ++ S₁))
      (whisk k [] g η₂ * whisk k (M₂ ++ S₂) [] (whisk k g [] η₁))
      (whisk k [] [] (whisk k g [] η₁) * whisk k [] (g ++ M₁ ++ S₁) η₂) :=
    FoamEq.exchange (whisk_mem g [] hS₁.unit_mem rfl (by simp) (by simp)) hg hS₂.unit_mem
  have hy : FoamEq k n o₁ ((S₂ ++ g) ++ []) ((h ++ S₁) ++ (M₁ ++ S₁))
      (whisk k [] [] α * whisk k (h ++ S₁) [] η₁)
      (whisk k (S₂ ++ g) [] η₁ * whisk k [] (M₁ ++ S₁) α) :=
    FoamEq.exchange hS₁.unit_mem rfl hα
  have hz := hS₁.zigzag_left.whisk (M₂ ++ h) [] rfl (X := M₂ ++ h ++ S₁) (Y := M₂ ++ h ++ S₁)
    (by simp) (by simp)
  rw [map_one, map_mul] at hz
  have b₁ : whisk k [] g η₂ ∈ foamCells k n o₁ g (M₂ ++ (S₂ ++ g)) :=
    whisk_mem _ _ hS₂.unit_mem hg (by simp) (by simp)
  have b₂ : whisk k M₂ [] α ∈ foamCells k n o₁ (M₂ ++ (S₂ ++ g)) (M₂ ++ h ++ S₁) :=
    whisk_mem _ _ hα rfl (by simp) (by simp)
  have b₃ : whisk k (M₂ ++ h) S₁ ε₁ ∈
      foamCells k n o₁ (M₂ ++ (h ++ S₁ ++ (M₁ ++ S₁))) (M₂ ++ h ++ S₁) :=
    whisk_mem _ _ hS₁.counit_mem hS₁.act_left (by simp) (by simp)
  have b₄ : whisk k M₂ (M₁ ++ S₁) α ∈
      foamCells k n o₁ ((M₂ ++ S₂) ++ (g ++ M₁ ++ S₁)) (M₂ ++ (h ++ S₁ ++ (M₁ ++ S₁))) :=
    whisk_mem _ _ hα hMS (by simp) (by simp)
  have f₁ := hx.symm.mul_right (mul_mem_cells b₄ b₃)
  have f₂ := (FoamEq.mul_left b₁ (hy.symm.whisk M₂ [] rfl (X := M₂ ++ (S₂ ++ g))
    (Y := M₂ ++ (h ++ S₁ ++ (M₁ ++ S₁))) (by simp) (by simp))).mul_right b₃
  have f₃ := FoamEq.mul_left (mul_mem_cells b₁ b₂) hz
  simp only [map_mul, whisk_whisk, whisk_nil, List.append_nil, List.nil_append,
    List.append_assoc, mul_assoc, mul_one] at e₁ f₁ f₂ f₃ ⊢
  exact e₁.trans (f₁.trans (f₂.trans f₃))

/-- A foam from `S₂ ++ g` to `h ++ S₁` is recovered from its closure by the counit of `S₁`. -/
theorem transpose_untranspose (hS : IsWebAdjoint k n o₁ o₁' S₁ M₁ η₁ ε₁)
    (hα : α ∈ foamCells k n o₁ (S₂ ++ g) (h ++ S₁)) :
    FoamEq k n o₁ (S₂ ++ g) (h ++ S₁)
      (whisk k (S₂ ++ g) [] η₁ * whisk k [] S₁ (whisk k [] M₁ α * whisk k h [] ε₁)) α := by
  have hy : FoamEq k n o₁ ((S₂ ++ g) ++ []) ((h ++ S₁) ++ (M₁ ++ S₁))
      (whisk k [] [] α * whisk k (h ++ S₁) [] η₁)
      (whisk k (S₂ ++ g) [] η₁ * whisk k [] (M₁ ++ S₁) α) :=
    FoamEq.exchange hS.unit_mem rfl hα
  have e₁ := hy.symm.mul_right (z := h ++ S₁) (p := whisk k h S₁ ε₁)
    (whisk_mem _ _ hS.counit_mem hS.act_left (by simp) (by simp))
  have hz := hS.zigzag_left.whisk h [] rfl (X := h ++ S₁) (Y := h ++ S₁) (by simp) (by simp)
  rw [map_one, map_mul] at hz
  have e₂ := FoamEq.mul_left hα hz
  simp only [map_mul, whisk_whisk, whisk_nil, List.append_nil, List.nil_append,
    mul_assoc, mul_one] at e₁ e₂ ⊢
  exact e₁.trans e₂

/-- A foam is the square of at most one foam. -/
theorem IsSquareMate.unique_square (hm : IsSquareMate k n o₁' S₂ M₁ g h ε₁ ε₂ α m)
    (hm' : IsSquareMate k n o₁' S₂ M₁ g h ε₁ ε₂ α' m)
    (hS₁ : IsWebAdjoint k n o₁ o₁' S₁ M₁ η₁ ε₁)
    (hα : α ∈ foamCells k n o₁ (S₂ ++ g) (h ++ S₁))
    (hα' : α' ∈ foamCells k n o₁ (S₂ ++ g) (h ++ S₁)) :
    FoamEq k n o₁ (S₂ ++ g) (h ++ S₁) α α' := by
  refine (transpose_untranspose hS₁ hα).symm.trans
    ((FoamEq.mul_left ?_ ((hm.symm.trans hm').whisk [] S₁ hS₁.act_left
      (X := S₂ ++ g ++ M₁ ++ S₁) (Y := h ++ S₁) (by simp) (by simp))).trans
        (transpose_untranspose hS₁ hα'))
  exact whisk_mem (S₂ ++ g) [] hS₁.unit_mem rfl (by simp) (by simp)

variable {G H : List WebStep} {ηg ηh εg εh β β' : FoamCell k}

/-- Turning a square around one pair of adjoint webs and then around the other is half a turn. -/
theorem IsSquareMate.double (hS₁ : IsWebAdjoint k n o₁ o₁' S₁ M₁ η₁ ε₁)
    (hH : IsWebAdjoint k n o₂' o₁' H h ηh εh) (hα : α ∈ foamCells k n o₁ (S₂ ++ g) (h ++ S₁))
    (hm : IsSquareMate k n o₁' S₂ M₁ g h ε₁ ε₂ α m)
    (hm' : IsSquareMate k n o₁ H g S₂ S₁ εg εh β α) :
    IsSquareMate k n o₁' (H ++ S₂) (g ++ M₁) [] [] (whisk k S₁ M₁ εg * ε₁)
      (whisk k H h ε₂ * εh) β m := by
  have e₁ := (hm.whisk H [] rfl (X := H ++ S₂ ++ (g ++ M₁)) (Y := H ++ h) (by simp)
    (by simp)).mul_right (z := []) hH.counit_mem
  have hx : FoamEq k n o₁' ((H ++ h) ++ (S₁ ++ M₁)) ([] ++ [])
      (whisk k [] (S₁ ++ M₁) εh * whisk k [] [] ε₁) (whisk k (H ++ h) [] ε₁ * whisk k [] [] εh) :=
    FoamEq.exchange hS₁.counit_mem (wordAct_append_of_eq hS₁.act_right hS₁.act_left) hH.counit_mem
  have e₂ := FoamEq.mul_left (p := whisk k H M₁ α) (x := H ++ S₂ ++ (g ++ M₁))
    (whisk_mem _ _ hα hS₁.act_right (by simp) (by simp)) hx.symm
  have e₃ := (hm'.whisk [] M₁ hS₁.act_right (X := H ++ S₂ ++ (g ++ M₁)) (Y := S₁ ++ M₁) (by simp)
    (by simp)).mul_right (z := []) hS₁.counit_mem
  simp only [IsSquareMate, map_mul, whisk_whisk, whisk_nil, List.append_nil, List.nil_append,
    List.append_assoc, mul_assoc] at e₁ e₂ e₃ ⊢
  exact e₁.trans (e₂.trans e₃)

/-- Half a turn and the first quarter determine the second quarter. -/
theorem IsSquareMate.of_double (hS₁ : IsWebAdjoint k n o₁ o₁' S₁ M₁ η₁ ε₁)
    (hS₂ : IsWebAdjoint k n o₂ o₂' S₂ M₂ η₂ ε₂) (hG : IsWebAdjoint k n o₂ o₁ G g ηg εg)
    (hH : IsWebAdjoint k n o₂' o₁' H h ηh εh) (hα : α ∈ foamCells k n o₁ (S₂ ++ g) (h ++ S₁))
    (hβ : β ∈ foamCells k n o₂ (H ++ S₂) (S₁ ++ G))
    (hm : IsSquareMate k n o₁' S₂ M₁ g h ε₁ ε₂ α m)
    (hd : IsSquareMate k n o₁' (H ++ S₂) (g ++ M₁) [] [] (whisk k S₁ M₁ εg * ε₁)
      (whisk k H h ε₂ * εh) β m) :
    IsSquareMate k n o₁ H g S₂ S₁ εg εh β α := by
  have ht := isSquareMate_transpose hG hH hS₂.act_left hS₁.act_left hα
  refine ht.congr hG ?_
  have a₁ : whisk k (H ++ S₂) [] ηg ∈ foamCells k n o₂ (H ++ S₂) (H ++ (S₂ ++ g) ++ G) :=
    whisk_mem _ _ hG.unit_mem rfl (by simp) (by simp)
  have a₂ : whisk k H G α ∈ foamCells k n o₂ (H ++ (S₂ ++ g) ++ G) (H ++ h ++ (S₁ ++ G)) :=
    whisk_mem _ _ hα hG.act_left (by simp) (by simp)
  have a₃ : whisk k [] (S₁ ++ G) εh ∈ foamCells k n o₂ (H ++ h ++ (S₁ ++ G)) (S₁ ++ G) :=
    whisk_mem _ _ hH.counit_mem (wordAct_append_of_eq hG.act_left hS₁.act_left) (by simp) (by simp)
  have e := (hm.double hS₁ hH hα ht).unique_square hd (hG.comp hS₁)
    (by simpa using mul_mem_cells (mul_mem_cells a₁ a₂) a₃) (by simpa using hβ)
  simpa using e

/-- Half a turn and the second quarter determine the first quarter. -/
theorem IsSquareMate.of_double_right (hS₁ : IsWebAdjoint k n o₁ o₁' S₁ M₁ η₁ ε₁)
    (hS₂ : IsWebAdjoint k n o₂ o₂' S₂ M₂ η₂ ε₂) (hG : IsWebAdjoint k n o₂ o₁ G g ηg εg)
    (hH : IsWebAdjoint k n o₂' o₁' H h ηh εh) (hα : α ∈ foamCells k n o₁ (S₂ ++ g) (h ++ S₁))
    (hm₀ : m ∈ foamCells k n o₁' (g ++ M₁) (M₂ ++ h))
    (hm : IsSquareMate k n o₁ H g S₂ S₁ εg εh β α)
    (hd : IsSquareMate k n o₁' (H ++ S₂) (g ++ M₁) [] [] (whisk k S₁ M₁ εg * ε₁)
      (whisk k H h ε₂ * εh) β m) :
    IsSquareMate k n o₁' S₂ M₁ g h ε₁ ε₂ α m := by
  have hu := isSquareMate_untranspose hS₁ hS₂ hG.act_right hα
  have hgM : wordAct (webAct n) (g ++ M₁) o₁' = o₂ :=
    wordAct_append_of_eq hS₁.act_right hG.act_right
  have a₁ : whisk k [] (g ++ M₁) η₂ ∈ foamCells k n o₁' (g ++ M₁) (M₂ ++ S₂ ++ (g ++ M₁)) :=
    whisk_mem _ _ hS₂.unit_mem hgM (by simp) (by simp)
  have a₂ : whisk k M₂ M₁ α ∈ foamCells k n o₁' (M₂ ++ S₂ ++ (g ++ M₁)) (M₂ ++ h ++ (S₁ ++ M₁)) :=
    whisk_mem _ _ hα hS₁.act_right (by simp) (by simp)
  have a₃ : whisk k (M₂ ++ h) [] ε₁ ∈ foamCells k n o₁' (M₂ ++ h ++ (S₁ ++ M₁)) (M₂ ++ h) :=
    whisk_mem _ _ hS₁.counit_mem rfl (by simp) (by simp)
  have e := (hu.double hS₁ hH hα hm).unique hd (hS₂.comp hH) (by simpa using hgM) rfl
    (by simpa using mul_mem_cells (mul_mem_cells a₁ a₂) a₃) (by simpa using hm₀)
  simp only [List.nil_append, List.append_nil] at e
  exact ((e.whisk S₂ [] rfl (X := S₂ ++ g ++ M₁) (Y := S₂ ++ M₂ ++ h) (by simp) (by simp)).mul_right
    (whisk_mem [] h hS₂.counit_mem hH.act_right (by simp) (by simp))).symm.trans hu

end FoamCat
