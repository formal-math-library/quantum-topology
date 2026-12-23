/-
Braiding data on words for the parameters of Tuba and Wenzl.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.MatrixModel.Whisker
import Canon.Lemmas.KazhdanWenzl.BCD.Tower

/-!
# Braiding data on words

A braiding datum with the parameters `P` on a finite type `ι` is a crossing `X` on words of
length two, a cup `C` and a cap `D`, with the relations of the skein theory of the parameters
`P` (quadratic relation, twists, snakes, slides of a strand across the cup and across the cap,
Yang–Baxter equation), and a charge `μ` on `ι` that the three tensors balance and that the
closure of a strand by the cup and the cap produces. It makes sense at `q = ± 1`.

* `KazhdanWenzl.BraidDatum`: these data.
* `KazhdanWenzl.BraidDatum.Xinv`: the inverse crossing, with `X_Xinv`, `Xinv_X` and the slides
  of the inverse crossing.
* `KazhdanWenzl.BraidDatum.cupCap`: the cap followed by the cup, with the relations on three
  strands that present the algebra of Birman, Wenzl and Murakami.
-/

namespace KazhdanWenzl

open WordArray

universe u w

/-- The product of the charges of the letters of a word. -/
def wordWeight {k : Type u} [CommRing k] {ι : Type w} (μ : ι → k) (L : List ι) : k :=
  (L.map μ).prod

/-- An array is balanced for a charge when it only connects words of equal charge. -/
def IsBalanced {k : Type u} [CommRing k] {ι : Type w} (μ : ι → k) (f : Arr k ι) : Prop :=
  ∀ K L, wordWeight μ K * f K L = wordWeight μ L * f K L

/-- A braiding datum on `ι` with the parameters `P`: crossing, cup, cap and charge. -/
structure BraidDatum {k : Type u} [Field k] (P : TubaWenzl.Param k) (ι : Type w) [Fintype ι]
    [DecidableEq ι] where
  /-- The crossing. -/
  X : Arr k ι
  /-- The cup. -/
  C : Arr k ι
  /-- The cap. -/
  D : Arr k ι
  /-- The charge. -/
  μ : ι → k
  X_mem : X ∈ space k ι 2 2
  C_mem : C ∈ space k ι 0 2
  D_mem : D ∈ space k ι 2 0
  loop : comp 2 C D = P.d • one k ι 0
  quad : comp 2 X X = one k ι 2 + P.eta • X - (P.eta * (P.r : k)⁻¹) • comp 0 D C
  twist_C : comp 2 C X = (P.r : k)⁻¹ • C
  twist_D : comp 2 X D = (P.r : k)⁻¹ • D
  braid : comp 3 (comp 3 (padR 2 2 X 1) (padL 1 X)) (padR 2 2 X 1) =
    comp 3 (comp 3 (padL 1 X) (padR 2 2 X 1)) (padL 1 X)
  snake₁ : comp 3 (padL 1 C) (padR 2 0 D 1) = one k ι 1
  snake₂ : comp 3 (padR 0 2 C 1) (padL 1 D) = one k ι 1
  slideC₁ : comp 3 (comp 3 (padL 1 C) (padR 2 2 X 1)) (padL 1 X) = padR 0 2 C 1
  slideC₂ : comp 3 (comp 3 (padR 0 2 C 1) (padL 1 X)) (padR 2 2 X 1) = padL 1 C
  slideD₁ : comp 3 (comp 3 (padR 2 2 X 1) (padL 1 X)) (padR 2 0 D 1) = padL 1 D
  slideD₂ : comp 3 (comp 3 (padL 1 X) (padR 2 2 X 1)) (padL 1 D) = padR 2 0 D 1
  charge : ∀ i l, ∑ j, C [] [i, j] * D [l, j] [] = if i = l then μ i else 0
  X_balanced : IsBalanced μ X
  C_balanced : IsBalanced μ C
  D_balanced : IsBalanced μ D

namespace BraidDatum

variable {k : Type u} [Field k] {P : TubaWenzl.Param k} {ι : Type w} [Fintype ι]
  [DecidableEq ι] (B : BraidDatum P ι)

/-- The cap followed by the cup. -/
def cupCap : Arr k ι := comp 0 B.D B.C

/-- The inverse crossing, by the skein relation. -/
def Xinv : Arr k ι := B.X - P.eta • (one k ι 2 - B.cupCap)

/-- The cup followed by the cap is an array from two letters to two. -/
theorem cupCap_mem : B.cupCap ∈ space k ι 2 2 := comp_mem B.D_mem B.C_mem

/-- The inverse crossing is an array from two letters to two. -/
theorem Xinv_mem : B.Xinv ∈ space k ι 2 2 :=
  Submodule.sub_mem _ B.X_mem
    (Submodule.smul_mem _ _ (Submodule.sub_mem _ (one_mem 2) B.cupCap_mem))

/-- The skein relation. -/
theorem skein : B.X - B.Xinv = P.eta • (one k ι 2 - B.cupCap) := by
  rw [Xinv, sub_sub_cancel]

/-- The cup-cap squares to the loop value times itself. -/
theorem cupCap_cupCap : comp 2 B.cupCap B.cupCap = P.d • B.cupCap := by
  rw [cupCap, comp_assoc, ← comp_assoc 2 0 B.C, B.loop, smul_comp, one_comp B.C_mem, comp_smul]

/-- The cup-cap absorbs the crossing up to `r⁻¹`. -/
theorem cupCap_X : comp 2 B.cupCap B.X = (P.r : k)⁻¹ • B.cupCap := by
  rw [cupCap, comp_assoc, B.twist_C, comp_smul]

/-- The crossing is absorbed by the cup-cap up to `r⁻¹`. -/
theorem X_cupCap : comp 2 B.X B.cupCap = (P.r : k)⁻¹ • B.cupCap := by
  rw [cupCap, ← comp_assoc, B.twist_D, smul_comp]

/-- The crossing times its inverse is one. -/
theorem X_Xinv : comp 2 B.X B.Xinv = one k ι 2 := by
  rw [Xinv, comp_sub, comp_smul, comp_sub, comp_one B.X_mem, B.quad, B.X_cupCap, cupCap]
  module

/-- The inverse crossing times the crossing is one. -/
theorem Xinv_X : comp 2 B.Xinv B.X = one k ι 2 := by
  rw [Xinv, sub_comp, smul_comp, sub_comp, one_comp B.X_mem, B.quad, B.cupCap_X, cupCap]
  module

/-- The inverse crossing on the cap gives `r` times the cap. -/
theorem Xinv_D : comp 2 B.Xinv B.D = (P.r : k) • B.D := by
  have h : comp 2 B.Xinv (comp 2 B.X B.D) = B.D := by
    rw [← comp_assoc, B.Xinv_X, one_comp B.D_mem]
  rw [B.twist_D, comp_smul] at h
  exact ((smul_right_inj (inv_ne_zero P.r.ne_zero)).1
    (h.trans (by rw [smul_smul, inv_mul_cancel₀ P.r.ne_zero, one_smul])))

/-- Two arrays on the first two of three strands. -/
theorem comp_left (m p : ℕ) (f g : Arr k ι) :
    comp 3 (padR m 2 f 1) (padR 2 p g 1) = padR m p (comp 2 f g) 1 :=
  comp_padR m 2 p f g 1

/-- Two arrays on the last two of three strands. -/
theorem comp_right (f g : Arr k ι) : comp 3 (padL 1 f) (padL 1 g) = padL 1 (comp 2 f g) :=
  comp_padL 1 2 f g

/-! ### Slides of the inverse crossing -/

/-- The first crossing and its inverse cancel on three letters. -/
theorem padR_X_Xinv : comp 3 (padR 2 2 B.X 1) (padR 2 2 B.Xinv 1) = one k ι 3 := by
  rw [comp_left, B.X_Xinv, padR_one]

/-- The second crossing and its inverse cancel on three letters. -/
theorem padL_X_Xinv : comp 3 (padL 1 B.X) (padL 1 B.Xinv) = one k ι 3 := by
  rw [comp_right, B.X_Xinv, padL_one]

/-- The cup on the right, then a crossing, is the cup on the left, then an inverse crossing. -/
theorem C_right_X : comp 3 (padL 1 B.C) (padR 2 2 B.X 1) =
    comp 3 (padR 0 2 B.C 1) (padL 1 B.Xinv) := by
  rw [← B.slideC₁]
  conv_rhs => rw [comp_assoc, B.padL_X_Xinv]
  exact (comp_one (comp_mem (padL_mem 1 B.C_mem) (padR_mem B.X_mem 1))).symm

/-- The cup on the left, then a crossing, is the cup on the right, then an inverse crossing. -/
theorem C_left_X : comp 3 (padR 0 2 B.C 1) (padL 1 B.X) =
    comp 3 (padL 1 B.C) (padR 2 2 B.Xinv 1) := by
  rw [← B.slideC₂]
  conv_rhs => rw [comp_assoc, B.padR_X_Xinv]
  exact (comp_one (comp_mem (padR_mem B.C_mem 1) (padL_mem 1 B.X_mem))).symm

/-! ### The relations on three strands -/

/-- The first cup-cap on three letters factors through one letter. -/
theorem cupCap_left : padR 2 2 B.cupCap 1 = comp 1 (padR 2 0 B.D 1) (padR 0 2 B.C 1) :=
  (comp_padR 2 0 2 B.D B.C 1).symm

/-- The second cup-cap on three letters factors through one letter. -/
theorem cupCap_right : padL 1 B.cupCap = comp 1 (padL 1 B.D) (padL 1 B.C) :=
  (comp_padL 1 0 B.D B.C).symm

/-- A cup and a cap on the two sides of a crossing: the crossing on the left. -/
theorem C_X_D_left : comp 3 (comp 3 (padL 1 B.C) (padR 2 2 B.X 1)) (padL 1 B.D) =
    (P.r : k) • one k ι 1 := by
  rw [B.C_right_X, comp_assoc, comp_right, B.Xinv_D, padL_smul, comp_smul, B.snake₂]

/-- A cup and a cap on the two sides of a crossing: the crossing on the right. -/
theorem C_X_D_right : comp 3 (comp 3 (padR 0 2 B.C 1) (padL 1 B.X)) (padR 2 0 B.D 1) =
    (P.r : k) • one k ι 1 := by
  rw [B.C_left_X, comp_assoc, comp_left 2 0, B.Xinv_D, padR_smul, comp_smul, B.snake₁]

/-- The first cup-cap, the second and the first make the first. -/
theorem e_e_e : comp 3 (comp 3 (padR 2 2 B.cupCap 1) (padL 1 B.cupCap)) (padR 2 2 B.cupCap 1) =
    padR 2 2 B.cupCap 1 := by
  simp only [cupCap_left, cupCap_right, comp_assoc]
  rw [← comp_assoc 3 1 (padR 0 2 B.C 1), B.snake₂, one_comp (comp_mem (padL_mem 1 B.C_mem)
    (comp_mem (padR_mem B.D_mem 1) (padR_mem B.C_mem 1)))]
  rw [← comp_assoc 3 1 (padL 1 B.C), B.snake₁, one_comp (padR_mem B.C_mem 1)]

/-- The second cup-cap, the first and the second make the second. -/
theorem e_e_e' : comp 3 (comp 3 (padL 1 B.cupCap) (padR 2 2 B.cupCap 1)) (padL 1 B.cupCap) =
    padL 1 B.cupCap := by
  simp only [cupCap_left, cupCap_right, comp_assoc]
  rw [← comp_assoc 3 1 (padL 1 B.C), B.snake₁, one_comp (comp_mem (padR_mem B.C_mem 1)
    (comp_mem (padL_mem 1 B.D_mem) (padL_mem 1 B.C_mem)))]
  rw [← comp_assoc 3 1 (padR 0 2 B.C 1), B.snake₂, one_comp (padL_mem 1 B.C_mem)]

/-- Two neighbouring cup–caps. -/
theorem e_right_left : comp 3 (padL 1 B.cupCap) (padR 2 2 B.cupCap 1) =
    comp 1 (padL 1 B.D) (padR 0 2 B.C 1) := by
  simp only [cupCap_left, cupCap_right, comp_assoc]
  rw [← comp_assoc 3 1 (padL 1 B.C), B.snake₁, one_comp (padR_mem B.C_mem 1)]

/-- Two neighbouring cup–caps, in the other order. -/
theorem e_left_right : comp 3 (padR 2 2 B.cupCap 1) (padL 1 B.cupCap) =
    comp 1 (padR 2 0 B.D 1) (padL 1 B.C) := by
  simp only [cupCap_left, cupCap_right, comp_assoc]
  rw [← comp_assoc 3 1 (padR 0 2 B.C 1), B.snake₂, one_comp (padL_mem 1 B.C_mem)]

/-- Two crossings carry the first cup-cap to the product of both. -/
theorem X_X_e : comp 3 (comp 3 (padR 2 2 B.X 1) (padL 1 B.X)) (padR 2 2 B.cupCap 1) =
    comp 3 (padL 1 B.cupCap) (padR 2 2 B.cupCap 1) := by
  rw [e_right_left, cupCap_left, ← comp_assoc 3 1, B.slideD₁]

/-- Two crossings carry the second cup-cap to the product of both. -/
theorem X_X_e' : comp 3 (comp 3 (padL 1 B.X) (padR 2 2 B.X 1)) (padL 1 B.cupCap) =
    comp 3 (padR 2 2 B.cupCap 1) (padL 1 B.cupCap) := by
  rw [e_left_right, cupCap_right, ← comp_assoc 3 1, B.slideD₂]

/-- The first cup-cap followed by two crossings is the product of both. -/
theorem e_X_X : comp 3 (comp 3 (padR 2 2 B.cupCap 1) (padL 1 B.X)) (padR 2 2 B.X 1) =
    comp 3 (padR 2 2 B.cupCap 1) (padL 1 B.cupCap) := by
  rw [e_left_right, cupCap_left]
  simp only [comp_assoc]
  rw [← comp_assoc 3 3 (padR 0 2 B.C 1), B.slideC₂]

/-- The second cup-cap followed by two crossings is the product of both. -/
theorem e_X_X' : comp 3 (comp 3 (padL 1 B.cupCap) (padR 2 2 B.X 1)) (padL 1 B.X) =
    comp 3 (padL 1 B.cupCap) (padR 2 2 B.cupCap 1) := by
  rw [e_right_left, cupCap_right]
  simp only [comp_assoc]
  rw [← comp_assoc 3 3 (padL 1 B.C), B.slideC₁]

/-- A crossing between two copies of the first cup-cap gives `r` times it. -/
theorem e_X_e : comp 3 (comp 3 (padR 2 2 B.cupCap 1) (padL 1 B.X)) (padR 2 2 B.cupCap 1) =
    (P.r : k) • padR 2 2 B.cupCap 1 := by
  simp only [cupCap_left, comp_assoc]
  rw [← comp_assoc 3 3 (padR 0 2 B.C 1), ← comp_assoc 3 1 (comp 3 _ _), B.C_X_D_right, smul_comp,
    one_comp (padR_mem B.C_mem 1), comp_smul]

/-- A crossing between two copies of the second cup-cap gives `r` times it. -/
theorem e_X_e' : comp 3 (comp 3 (padL 1 B.cupCap) (padR 2 2 B.X 1)) (padL 1 B.cupCap) =
    (P.r : k) • padL 1 B.cupCap := by
  simp only [cupCap_right, comp_assoc]
  rw [← comp_assoc 3 3 (padL 1 B.C), ← comp_assoc 3 1 (comp 3 _ _), B.C_X_D_left, smul_comp,
    one_comp (padL_mem 1 B.C_mem), comp_smul]

end BraidDatum

end KazhdanWenzl
