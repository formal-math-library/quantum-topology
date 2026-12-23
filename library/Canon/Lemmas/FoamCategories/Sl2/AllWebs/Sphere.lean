/-
Closed spheres with dots in the 2-category of all sl2 webs.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Ladders
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.SphereMultiples

/-!
# Spheres with dots

A circle that appears in an empty place of a web, gets `n` dots and disappears again is a closed
sphere with `n` dots. With three dots it is the sphere among the elementary foams, with one dot the
identity, and with an even number of dots it vanishes.

* `FoamCat.Sl2.AllWebs.dottedSphere`: a sphere with dots.
* `FoamCat.Sl2.AllWebs.evaluation_dottedSphere`: its evaluation.
* `FoamCat.Sl2.AllWebs.mk_sphere`: **the sphere with three dots.**
* `FoamCat.Sl2.AllWebs.mk_dottedSphere_one`, `FoamCat.Sl2.AllWebs.mk_dottedSphere_of_even`: **other
  spheres.**
-/

open CategoryTheory PresentedBicategory GlFoam.Brick
open Finsupp (single)
open FurtherTheory.PresentedBaseChange

noncomputable section

namespace FoamCat.Sl2.AllWebs

/-- A sphere with `n` dots over the level `z`, drawn with elementary foams: the level is repeated
twice, a circle appears at the brick `i` of the level in the middle, gets `n` dots and disappears,
and the level is no longer repeated. -/
def dottedSphere (z : Option Level) (i : ℤ) (n : ℕ) (k : Type := ℤ) [CommRing k] : Cell k :=
  foamCell z [] .stretch [] k * foamCell z [] .stretch [0] k *
    foamCell z [] (.membrane 0 0 i 1) [] k *
    foamCell z [0 - single i 1] (.rowDot (0 + single i 1) i false) [] k ^ n *
    foamCell z [] (.membrane (0 - single i 1) (0 + single i 1) i (-1)) [] k *
    foamCell z [] .shrink [0] k * foamCell z [] .shrink [] k

/-- A sphere with dots is a combination of diagrams from the empty word to itself. -/
theorem dottedSphere_mem_cells (z : Option Level) (i : ℤ) (n : ℕ) (k : Type) [CommRing k] :
    dottedSphere z i n k ∈ cells k Row.act Gen.reg Gen.dom Gen.cod z [] [] := by
  have h₅ : ∀ t, [0 - single i 1 - single i (-1), 0 + single i 1 + single i (-1)] = t →
      foamCell z [] (.membrane (0 - single i 1) (0 + single i 1) i (-1)) [] k ∈
        cells k Row.act Gen.reg Gen.dom Gen.cod z [0 - single i 1, 0 + single i 1] t :=
    fun t ht => ht ▸ foamCell_mem_cells [] (.membrane _ _ i (-1)) []
  refine mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells
    (foamCell_mem_cells [] .stretch []) (foamCell_mem_cells [] .stretch [0]))
    (foamCell_mem_cells [] (.membrane 0 0 i 1) []))
    (pow_mem_cells (foamCell_mem_cells [0 - single i 1] (.rowDot (0 + single i 1) i false) []) n))
    (h₅ [0, 0] ?_)) (foamCell_mem_cells [] .shrink [0])) (foamCell_mem_cells [] .shrink [])
  simp [Finsupp.single_neg]

variable {K : Type*} [Field K] (x : Fin 2 → K) {h : Level} {i : ℤ} {b : Pair}

/-- The evaluation of an identity. -/
theorem evaluation_one : evaluation x 1 = LinearMap.id := pathOp_one _

/-- The heights of a colouring are constant where those of its level are. -/
theorem IsColouring.eq_of_eq (hb : IsColouring b) {j : ℤ}
    (h : ∑ q, b q j = ∑ q, b q (j - 1)) (p : Fin 2) : b p j = b p (j - 1) := by
  have := hb p j
  rw [h, sub_self, Follows, Int.sign_zero, or_self] at this
  omega

/-- One pigment of a colouring rises at a brick where the heights are constant. -/
theorem isColouring_raise (hb : IsColouring b) (h₁ : ∀ p, b p (i - 1) = b p i)
    (h₂ : ∀ p, b p (i + 1) = b p i) (p : Fin 2) : IsColouring (raise b i 1 {p}) := by
  intro q j
  rw [sum_raise, sum_raise]
  simp only [raise, Finset.mem_singleton, Finset.card_singleton]
  rcases eq_or_ne j i with rfl | hj
  · have hj : j - 1 ≠ j := by omega
    by_cases hq : q = p <;> simp [hq, hj, h₁, Follows]
  · rcases eq_or_ne (j - 1) i with rfl | hj'
    · rw [sub_add_cancel] at h₂
      by_cases hq : q = p <;> simp [hq, hj, h₂, Follows]
    · simpa [hj, hj'] using hb q j

/-- The raised colouring, lowered again. -/
theorem raise_raise (b : Pair) (i : ℤ) (p : Fin 2) : raise (raise b i 1 {p}) i (-1) {p} = b := by
  funext q j
  simp only [raise]
  split_ifs <;> omega

/-- The raised colouring can be followed by the old one, and the old one by the raised one. -/
theorem isNext_circle (hb : IsColouring b) (h₁ : ∀ p, b p (i - 1) = b p i)
    (h₂ : ∀ p, b p (i + 1) = b p i) (p : Fin 2) :
    IsNext b (raise b i 1 {p}) ∧ IsNext (raise b i 1 {p}) b := by
  have hr := isColouring_raise hb h₁ h₂ p
  have h := isNext_raise (i := i) (ε := -1) (S := {p}) hr
  rw [Units.val_neg, Units.val_one, raise_raise] at h
  exact ⟨h hb, isNext_raise (ε := 1) hb hr⟩

/-- The weights of the membranes with which a circle of the pigment `p` appears and disappears. -/
theorem weight_mul_weight (h₁ : ∀ p, b p (i - 1) = b p i) (h₂ : ∀ p, b p (i + 1) = b p i)
    (p : Fin 2) :
    weight x b b (raise b i 1 {p}) b i * weight x b (raise b i 1 {p}) b b i =
      (if p = 0 then -1 else 1) / (x 0 - x 1) := by
  have hR : ∀ q, ring (b q) (b q) (b q) i = fun _ => b q i := fun q => by
    funext k
    fin_cases k <;> simp [ring, h₁, h₂]
  have hR' : ∀ q, ring (b q) (raise b i 1 {p} q) (b q) i = fun _ => b q i := fun q => by
    funext k
    fin_cases k <;> simp [ring, raise, h₁, h₂]
  simp only [weight, hR, hR']
  fin_cases p
  · by_cases ho : Odd (b 1 i) <;> simp [raise, ringTurn, ringEuler, IsOddBorder, ho] <;>
      split_ifs <;> first | omega | ring
  · simp [raise, ringTurn, ringEuler, IsOddBorder]
    split_ifs <;> first | omega | ring

/-- A sum over the sets of one pigment. -/
theorem sum_card_one {M : Type*} [AddCommMonoid M] (f : Finset (Fin 2) → M) :
    ∑ S : Finset (Fin 2), (if S.card = 1 then f S else 0) = f {0} + f {1} := by
  rw [show (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide)]
  simp

/-- The other pigment cannot be lowered instead. -/
theorem not_isNext_raise (b : Pair) (i : ℤ) {p q : Fin 2} (h : q ≠ p) :
    ¬ IsNext b (raise (raise b i 1 {p}) i (-1) {q}) := fun hn => by
  have := (hn.2 p i).1
  rw [sum_raise, sum_raise] at this
  simp [raise, h.symm, Follows] at this

/-- The value of a membrane labelled `1`. -/
theorem value_membrane (r' r : Row) (i : ℤ) {c : ℤ} (hc : c.natAbs = 1) (a b d : Pair) :
    value x (.membrane r' r i c) [a, b, d] = ∑ p : Fin 2, open Classical in
      if IsNext a (raise b i c {p}) ∧ IsNext (raise b i c {p}) d then
        single [a, raise b i c {p}, d] (weight x a b (raise b i c {p}) d i) else 0 := by
  classical
  have hs : c.sign = c := by rcases Int.natAbs_eq_iff.1 hc with rfl | rfl <;> rfl
  rw [Fin.sum_univ_two, ← sum_card_one fun S => if IsNext a (raise b i c S) ∧
    IsNext (raise b i c S) d then single [a, raise b i c S, d] (weight x a b (raise b i c S) d i)
    else 0]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hs, hc, ← ite_and]

/-- **The evaluation of a sphere with dots**, drawn where the heights are constant. -/
theorem evaluation_dottedSphere (h₁ : h (i - 1) = h i) (h₂ : h (i + 1) = h i) (n : ℕ)
    {s : List Pair} (hs : IsPath fits rowStep (some h) [] s) :
    evaluation x (dottedSphere (some h) i n) (single s 1) =
      single s (((-x 1) ^ n - (-x 0) ^ n) / (x 0 - x 1)) := by
  obtain ⟨⟨b, rfl⟩, d, hb, hfit⟩ := hs
  obtain rfl : b = d := Option.some.inj hb
  obtain ⟨e, hc, -⟩ := id hfit
  obtain rfl := Option.some.inj e
  have k₁ : ∀ p, b p (i - 1) = b p i := fun p => (hc.eq_of_eq h₁.symm p).symm
  have k₂ : ∀ p, b p (i + 1) = b p i := fun p => by
    have := hc.eq_of_eq (j := i + 1) (by rwa [add_sub_cancel_right]) p
    rwa [add_sub_cancel_right] at this
  have p₁ : IsPath fits rowStep (some fun j => ∑ p, b p j) [0] [b, b] :=
    ⟨⟨b, b, [], rfl, rowStep_zero_self hc, b, rfl⟩, b, rfl, hfit⟩
  have p₂ : IsPath fits rowStep (some fun j => ∑ p, b p j) [0, 0] [b, b, b] :=
    ⟨⟨b, b, [b], rfl, rowStep_zero_self hc, p₁.1⟩, b, rfl, hfit⟩
  have p₃ (p : Fin 2) : IsPath fits rowStep (some fun j => ∑ p, b p j)
      [0 - single i 1, 0 + single i 1] [b, raise b i 1 {p}, b] := by
    refine ⟨⟨b, _, [b], rfl, ⟨fun j => ?_, (isNext_circle hc k₁ k₂ p).1⟩, _, b, [], rfl,
      ⟨fun j => ?_, (isNext_circle hc k₁ k₂ p).2⟩, b, rfl⟩, b, rfl, hfit⟩ <;>
    rw [sum_raise] <;> rcases eq_or_ne j i with rfl | hj <;> simp [*]
  have e₁ : evaluation x (foamCell (some fun j => ∑ p, b p j) [] .stretch []) (single [b] 1) =
      single [b, b] 1 :=
    (evaluation_foamCell_of_isPath x (u := []) (v := []) (b := []) (c := [b]) (d := [])
      (p := .stretch) ⟨⟨b, rfl⟩, b, rfl, hfit⟩ rfl rfl fun _ h₁ h₂ => ⟨h₁, h₂, trivial⟩).trans
      (embed_single ..)
  have e₂ : evaluation x (foamCell (some fun j => ∑ p, b p j) [] .stretch [0]) (single [b, b] 1) =
      single [b, b, b] 1 :=
    (evaluation_foamCell_of_isPath x (u := []) (v := [0]) (b := []) (c := [b]) (d := [b])
      (p := .stretch) p₁ rfl rfl fun _ h₁ h₂ => ⟨h₁, h₂, trivial⟩).trans (embed_single ..)
  have e₃ : evaluation x (foamCell (some fun j => ∑ p, b p j) [] (.membrane 0 0 i 1) [])
      (single [b, b, b] 1) = ∑ p : Fin 2, weight x b b (raise b i 1 {p}) b i •
        single [b, raise b i 1 {p}, b] 1 := by
    refine (evaluation_foamCell_of_isPath x (u := []) (v := []) (b := []) (c := [b, b, b])
      (d := []) (p := .membrane 0 0 i 1) p₂ rfl rfl
      fun _ h₁ h₂ => ⟨h₁, h₂, .inl rfl⟩).trans ?_
    rw [value_membrane x 0 0 i rfl, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [if_pos (isNext_circle hc k₁ k₂ p), embed_single,
      Finsupp.smul_single_one]
    rfl
  have e₄ (p : Fin 2) : evaluation x (foamCell (some fun j => ∑ p, b p j) [0 - single i 1]
      (.rowDot (0 + single i 1) i false) [] ^ n) (single [b, raise b i 1 {p}, b] 1) =
      (-x p) ^ n • single [b, raise b i 1 {p}, b] 1 := by
    have h : evaluation x (foamCell (some fun j => ∑ p, b p j) [0 - single i 1]
        (.rowDot (0 + single i 1) i false) []) (single [b, raise b i 1 {p}, b] 1) =
        (-x p) • single [b, raise b i 1 {p}, b] 1 := by
      refine (evaluation_foamCell_of_isPath x (u := [0 - single i 1]) (v := []) (b := [b])
        (c := [raise b i 1 {p}, b]) (d := []) (p := .rowDot (0 + single i 1) i false) (p₃ p) rfl rfl
        fun _ h₁ h₂ => ⟨h₁, h₂, by simp⟩).trans ((embed_single ..).trans ?_)
      have hx : (∑ q, if raise b i 1 {p} q i = b q i then 0 else x q) = x p := by
        fin_cases p <;> simp [raise]
      rw [Finsupp.smul_single_one]
      exact congrArg (fun c => single [b, raise b i 1 {p}, b] (-c)) hx
    induction n with
    | zero => rw [pow_zero, pow_zero, one_smul, evaluation_one, LinearMap.id_apply]
    | succ n ih =>
      rw [pow_succ, evaluation_mul, LinearMap.comp_apply, ih, map_smul, h, smul_smul, pow_succ]
  have e₅ (p : Fin 2) : evaluation x (foamCell (some fun j => ∑ p, b p j) []
      (.membrane (0 - single i 1) (0 + single i 1) i (-1)) []) (single [b, raise b i 1 {p}, b] 1) =
      weight x b (raise b i 1 {p}) b b i • single [b, b, b] 1 := by
    refine (evaluation_foamCell_of_isPath x (u := []) (v := []) (b := [])
      (c := [b, raise b i 1 {p}, b]) (d := [])
      (p := .membrane (0 - single i 1) (0 + single i 1) i (-1)) (p₃ p) rfl rfl
      fun _ h₁ h₂ => ⟨h₁, h₂, Or.inl rfl⟩).trans ?_
    rw [value_membrane x _ _ i rfl, Finset.sum_eq_single p, raise_raise,
      if_pos ⟨(rowStep_zero_self hc).2, (rowStep_zero_self hc).2⟩, embed_single,
      Finsupp.smul_single_one]
    · rfl
    · exact fun q _ hq => if_neg fun h => not_isNext_raise b i hq h.1
    · exact fun h => absurd (Finset.mem_univ p) h
  have e₆ : evaluation x (foamCell (some fun j => ∑ p, b p j) [] .shrink [0])
      (single [b, b, b] 1) = single [b, b] 1 :=
    (evaluation_foamCell_of_isPath x (u := []) (v := [0]) (b := []) (c := [b, b]) (d := [b])
      (p := .shrink) p₂ rfl rfl fun _ h₁ h₂ => ⟨h₁, h₂, trivial⟩).trans (embed_single ..)
  have e₇ : evaluation x (foamCell (some fun j => ∑ p, b p j) [] .shrink [])
      (single [b, b] 1) = single [b] 1 :=
    (evaluation_foamCell_of_isPath x (u := []) (v := []) (b := []) (c := [b, b]) (d := [])
      (p := .shrink) p₁ rfl rfl fun _ h₁ h₂ => ⟨h₁, h₂, trivial⟩).trans (embed_single ..)
  simp only [dottedSphere, evaluation_mul, LinearMap.comp_apply]
  rw [e₁, e₂, e₃]
  simp only [map_sum, map_smul, e₄, e₅, e₆, e₇, smul_smul]
  rw [← Finset.sum_smul, Finsupp.smul_single_one]
  have w₀ := weight_mul_weight x k₁ k₂ 0
  have w₁ := weight_mul_weight x k₁ k₂ 1
  rw [if_pos rfl] at w₀
  rw [if_neg (by decide)] at w₁
  rw [Fin.sum_univ_two]
  congr 1
  linear_combination (-x 0) ^ n * w₀ + (-x 1) ^ n * w₁

/-! ### Spheres as 2-morphisms -/

section Relations

variable {Z : Prop} {k : Type} [CommRing k]

/-- A sphere with dots over the integers, read over `k`. -/
theorem toRing_dottedSphere (z : Option Level) (i : ℤ) (n : ℕ) :
    toRing k (dottedSphere z i n) = dottedSphere z i n k := by
  simp only [dottedSphere, map_mul, map_pow, toRing_foamCell]

/-- A sphere with `n` dots has the degree `2 * n - 2`. -/
theorem dottedSphere_mem_homogeneousPart (h₁ : h (i - 1) = h i) (h₂ : h (i + 1) = h i) (n : ℕ) :
    dottedSphere (some h) i n k ∈ PreCell.homogeneousPart k Gen.degree (2 * n - 2) := by
  have hm : ∀ (r' r : Row) (c : ℤ), c.natAbs = 1 → r (i - 1) = 0 → r (i + 1) = 0 →
      r i + r' i = 0 → r' (i + 1) = 0 →
      foamCell (some h) [] (.membrane r' r i c) [] k ∈
        PreCell.homogeneousPart k Gen.degree (-1) := fun r' r c hc e₁ e₂ e₃ e₄ => by
    refine foamCell_mem_homogeneousPart fun l hl => ?_
    obtain rfl := Option.some.inj hl
    have hR : ring (fun j => h j + r j + r' j) (fun j => h j + r j) h i = fun _ => h i := by
      funext k
      fin_cases k <;> simp [ring, h₁, h₂, e₁, e₂, e₃, e₄, add_assoc]
    simp [Piece.degree, hR, hc]
  have h₀ : ∀ w : List Row, foamCell (some h) [] .stretch w k ∈
      PreCell.homogeneousPart k Gen.degree 0 := fun w => foamCell_mem_homogeneousPart fun _ _ => rfl
  have h₀' : ∀ w : List Row, foamCell (some h) [] .shrink w k ∈
      PreCell.homogeneousPart k Gen.degree 0 := fun w => foamCell_mem_homogeneousPart fun _ _ => rfl
  refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
    (mul_mem_homogeneousPart (mul_mem_homogeneousPart (mul_mem_homogeneousPart
    (mul_mem_homogeneousPart (h₀ _) (h₀ _)) (hm 0 0 1 rfl rfl rfl rfl rfl))
    (pow_mem_homogeneousPart (foamCell_mem_homogeneousPart (d := 2) fun _ _ => rfl) n))
    (hm _ _ (-1) rfl ?_ ?_ ?_ ?_)) (h₀' _)) (h₀' _)) (by ring) <;> simp

/-- Combinations of foams of one degree that evaluate equally differ by a relation. -/
theorem sub_mem_relations {z : Option Level} {u v : List Row} {σ τ : Cell} {d : ℤ}
    (hσ : σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod z u v)
    (hτ : τ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod z u v)
    (dσ : σ ∈ PreCell.homogeneousPart ℤ Gen.degree d)
    (dτ : τ ∈ PreCell.homogeneousPart ℤ Gen.degree d) (h : ∀ s, IsPath fits rowStep z u s →
      evaluation oppositeVars σ (single s 1) = evaluation oppositeVars τ (single s 1)) :
    toRing k σ - toRing k τ ∈ relations Z z u v := by
  refine .inl ⟨σ - τ, sub_mem hσ hτ, ⟨d, sub_mem dσ dτ⟩, fun s hs => ?_, map_sub ..⟩
  have := h s hs
  rw [evaluation] at this ⊢
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  exact this

/-- The variable of the second pigment is the negative of that of the first. -/
theorem oppositeVars_one : oppositeVars 1 = -oppositeVars 0 := rfl

/-- The variables of the two pigments are different. -/
theorem oppositeVars_sub_ne_zero : oppositeVars 0 - oppositeVars 1 ≠ 0 := by
  rw [oppositeVars_one, sub_neg_eq_add, ← two_mul]
  exact mul_ne_zero two_ne_zero RatFunc.X_ne_zero

/-- **The sphere with three dots** among the elementary foams is the one that is drawn with a
circle. -/
theorem mk_sphere (h₁ : h (i - 1) = h i) (h₂ : h (i + 1) = h i) :
    Hom₂.mk (relations Z) (foamCell (some h) [] .sphere [] k) (foamCell_mem_cells [] .sphere []) =
      Hom₂.mk (relations Z) (dottedSphere (some h) i 3 k) (dottedSphere_mem_cells _ i 3 k) := by
  refine Hom₂.mk_eq_mk_iff.2 (mem_ideal_of_mem ?_ (sub_mem (foamCell_mem_cells [] .sphere [])
    (dottedSphere_mem_cells _ i 3 k)))
  rw [← toRing_foamCell, ← toRing_dottedSphere]
  refine sub_mem_relations (d := 4) (foamCell_mem_cells [] .sphere [])
    (dottedSphere_mem_cells _ i 3 ℤ) (foamCell_mem_homogeneousPart fun _ _ => rfl)
    (dottedSphere_mem_homogeneousPart h₁ h₂ 3) fun s hs => ?_
  rw [evaluation_dottedSphere oppositeVars h₁ h₂ 3 hs,
    evaluation_sphere (u := []) (v := []) oppositeVars hs]
  refine congrArg _ (eq_div_of_mul_eq oppositeVars_sub_ne_zero ?_)
  rw [oppositeVars_one]
  ring

/-- Over a sequence of labels the circle can be drawn on the left of all uprights. -/
theorem mk_sphere_labelLevel {m : ℕ} (ℓ : Labels m) :
    Hom₂.mk (relations Z) (foamCell (some (labelLevel ℓ)) [] .sphere [] k)
        (foamCell_mem_cells [] .sphere []) =
      Hom₂.mk (relations Z) (dottedSphere (some (labelLevel ℓ)) (-1) 3 k)
        (dottedSphere_mem_cells _ (-1) 3 k) :=
  mk_sphere rfl rfl

/-- **A sphere with one dot** is the identity. -/
theorem mk_dottedSphere_one (h₁ : h (i - 1) = h i) (h₂ : h (i + 1) = h i) :
    Hom₂.mk (relations Z) (dottedSphere (some h) i 1 k) (dottedSphere_mem_cells _ i 1 k) =
      Hom₂.one (relations Z) (some h) [] := by
  refine Hom₂.mk_eq_mk_iff.2 (mem_ideal_of_mem ?_ (sub_mem (dottedSphere_mem_cells _ i 1 k)
    (one_mem_cells _ _)))
  rw [← toRing_dottedSphere, ← map_one (toRing k)]
  refine sub_mem_relations (d := 0) (dottedSphere_mem_cells _ i 1 ℤ) (one_mem_cells _ _)
    (dottedSphere_mem_homogeneousPart h₁ h₂ 1) one_mem_homogeneousPart fun s hs => ?_
  rw [evaluation_dottedSphere oppositeVars h₁ h₂ 1 hs, evaluation_one, LinearMap.id_apply]
  refine congrArg _ ((div_eq_one_iff_eq oppositeVars_sub_ne_zero).2 ?_)
  ring

/-- **A sphere with an even number of dots** vanishes. -/
theorem mk_dottedSphere_of_even (h₁ : h (i - 1) = h i) (h₂ : h (i + 1) = h i) {n : ℕ}
    (hn : Even n) : Hom₂.mk (relations Z) (dottedSphere (some h) i n k)
      (dottedSphere_mem_cells _ i n k) = 0 := by
  refine Hom₂.mk_eq_zero_iff.2 (mem_ideal_of_mem (.inl ⟨_, dottedSphere_mem_cells _ i n ℤ,
    ⟨_, dottedSphere_mem_homogeneousPart h₁ h₂ n⟩, fun s hs => ?_, toRing_dottedSphere ..⟩)
    (dottedSphere_mem_cells _ i n k))
  rw [evaluation_dottedSphere oppositeVars h₁ h₂ n hs, hn.neg_pow, hn.neg_pow, oppositeVars_one,
    hn.neg_pow, sub_self, zero_div, Finsupp.single_zero]

end Relations

end FoamCat.Sl2.AllWebs
