/-
The local relations of the source in the 2-category of all sl2 webs.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.OneBrick

/-!
# The local relations of all `sl_2` webs and foams

The relations of `FoamCat.Sl2.AllWebs` are those of the universal construction: what evaluates to
zero however it is closed off. The source draws a list of local relations and says that it is
equivalent (Lauda, Queffelec and Rose, pp. 50 and 54). Here each of them is proved for the webs of
this 2-category, wherever there is room beside the edges, in both directions of the edges and over
every ring. They lie in the ideal of the relations, so they hold with any webs and any foams around
them.

For ladders `FoamCat.Sl2.localRelation_iff_listed` shows that the list gives all relations.

All relations are drawn at one brick, with the webs `FoamCat.Sl2.AllWebs.bump`. A product of foams
is read from below. The signs are those of webs that run from right to left, drawn with the left
side of a brick behind its right side, as the uprights of ladders are in `FoamCat.Sl2.relations`;
with the left side in front those of digons on edges and of theta foams are the opposite ones. The
pictures of the source are `digon_one` for `ε = -1` (p. 51) and for `ε = 1` (p. 52), `digon_two` for
`ε = 1` (p. 53) and `thetaFoam` for `ε = 1` (p. 51).

* `FoamCat.Sl2.AllWebs.neckCutting_one`, `FoamCat.Sl2.AllWebs.neckCutting_two`: **neck-cutting.**
* `FoamCat.Sl2.AllWebs.sphere_one`, `FoamCat.Sl2.AllWebs.sphere_two`: **spheres.**
* `FoamCat.Sl2.AllWebs.thetaFoam`: **theta foams.**
* `FoamCat.Sl2.AllWebs.digon_one`, `FoamCat.Sl2.AllWebs.digon_two`: **digons.**
-/

open CategoryTheory PresentedBicategory GlFoam.Brick
open Finsupp (single)
open FurtherTheory.PresentedBaseChange

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {h : Level} {d : Pair} {i c : ℤ} {u e : Fin 2 → ℤ} {ε : ℤˣ}

/-! ### What the pigments do at an edge -/

/-- Two pigments that follow an edge labelled `0`. -/
theorem eq_zero_of_follows (hs : ∀ p, Follows (e p) (∑ q, e q)) (he : ∑ p, e p = 0) : e = 0 :=
  funext fun p => by simpa [he, Follows] using hs p

/-- Two pigments that follow an edge labelled `1`. -/
theorem eq_single_of_follows (hs : ∀ p, Follows (e p) (∑ q, e q)) (he : ∑ p, e p = ε) :
    ∃ p, e = Pi.single p (ε : ℤ) := by
  have h0 := hs 0
  have h1 := hs 1
  rw [he, Follows, sign_units] at h0 h1
  rw [Fin.sum_univ_two] at he
  have hε := ε.ne_zero
  rcases h0 with h0 | h0
  · exact ⟨1, funext fun p => by fin_cases p <;> simp [h0]; omega⟩
  · exact ⟨0, funext fun p => by fin_cases p <;> simp [h0]; omega⟩

/-- Two pigments that follow an edge labelled `2`. -/
theorem eq_const_of_follows (hs : ∀ p, Follows (e p) (∑ q, e q)) (he : ∑ p, e p = 2 * ε) :
    e = fun _ => (ε : ℤ) := by
  have h0 := hs 0
  have h1 := hs 1
  rw [he, Follows, sign_two_mul_units] at h0 h1
  rw [Fin.sum_univ_two] at he
  have hε := ε.ne_zero
  exact funext fun p => by fin_cases p <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega

/-- The heights of a colouring follow those of the level. -/
theorem follows_of_fits (hd : fits (some h) d) :
    (∀ p, Follows (d p i - d p (i - 1)) (∑ q, (d q i - d q (i - 1)))) ∧
      ∑ q, (d q i - d q (i - 1)) = h i - h (i - 1) := by
  rw [Finset.sum_sub_distrib]
  exact ⟨fun p => hd.2.1 p i, by rw [sum_of_fits hd, sum_of_fits hd]⟩

/-! ### Weights of closed surfaces -/

/-- The height of the second pigment counts modulo two. -/
theorem emod_two_mem (n : ℤ) : n % 2 ∈ Finset.Icc (0 : ℤ) 1 := Finset.mem_Icc.2 (by omega)

/-- A power of `-1`, from its parity. -/
theorem neg_one_zpow_eq {n : ℤ} (σ : ℤˣ) (h : Even n ↔ σ = 1) :
    (-1 : RatFunc ℚ) ^ n = ((σ : ℤ) : RatFunc ℚ) := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rw [(h.2 rfl).neg_one_zpow, Units.val_one, Int.cast_one]
  · rw [(Int.not_even_iff_odd.1 fun he => absurd (h.1 he) (by decide)).neg_one_zpow, Units.val_neg,
      Units.val_one, Int.cast_neg, Int.cast_one]

/-- The variables of the two pigments add up to zero. -/
theorem oppositeVars_add {p q : Fin 2} (h : q ≠ p) : oppositeVars p + oppositeVars q = 0 := by
  fin_cases p <;> fin_cases q <;> simp_all [oppositeVars_one]

/-- A dot of one pigment against the difference of the two variables. -/
theorem two_mul_dot_mul (p : Fin 2) (σ : ℤˣ) {n : ℤ} (h : Even n ↔ (if p = 1 then σ else -σ) = 1) :
    2 * (-oppositeVars p * ((-1) ^ n * (oppositeVars 0 - oppositeVars 1)⁻¹)) =
      ((σ : ℤ) : RatFunc ℚ) := by
  have hx : oppositeVars 0 ≠ 0 := RatFunc.X_ne_zero
  rw [neg_one_zpow_eq _ h, oppositeVars_one, sub_neg_eq_add, ← two_mul]
  fin_cases p <;> simp [oppositeVars_one] <;> field_simp

/-- The weights of a sphere labelled `2`. -/
theorem stateWeight_sphere (f : ℤ) (ε : ℤˣ) :
    stateWeight oppositeVars 0 (f % 2) 0 (fun _ => ε) *
      stateWeight oppositeVars 0 (f % 2) (fun _ => ε) 0 = -1 := by
  have key : ∀ f ∈ Finset.Icc (0 : ℤ) 1, ∀ ε : ℤˣ,
      Odd (signExponent 0 f 0 (fun _ => ε) + signExponent 0 f (fun _ => ε) 0) ∧
        diffExponent 0 0 (fun _ => ε) + diffExponent 0 (fun _ => ε) 0 = 0 := by
    decide
  obtain ⟨h₁, h₂⟩ := key _ (emod_two_mem f) ε
  rw [stateWeight_mul _ oppositeVars_sub_ne_zero, h₁.neg_one_zpow, h₂, zpow_zero, mul_one]

/-- The weights of a sphere labelled `1` with a circle of the pigment `p`. -/
theorem stateWeight_sphere_one (f : ℤ) (ε : ℤˣ) (p : Fin 2) :
    stateWeight oppositeVars 0 (f % 2) 0 (Pi.single p (ε : ℤ)) *
      stateWeight oppositeVars 0 (f % 2) (Pi.single p (ε : ℤ)) 0 =
        (if p = 0 then -1 else 1) * (oppositeVars 0 - oppositeVars 1)⁻¹ := by
  have key : ∀ f ∈ Finset.Icc (0 : ℤ) 1, ∀ (ε : ℤˣ) (p : Fin 2),
      (Even (signExponent 0 f 0 (Pi.single p (ε : ℤ)) + signExponent 0 f (Pi.single p (ε : ℤ)) 0) ↔
        (if p = 0 then (-1 : ℤˣ) else 1) = 1) ∧
          diffExponent 0 0 (Pi.single p (ε : ℤ)) + diffExponent 0 (Pi.single p (ε : ℤ)) 0 = -1 := by
    decide
  obtain ⟨h₁, h₂⟩ := key _ (emod_two_mem f) ε p
  rw [stateWeight_mul _ oppositeVars_sub_ne_zero, h₂, zpow_neg_one, neg_one_zpow_eq _ h₁]
  split_ifs <;> simp

/-- The weights of the membranes that close a digon on an edge labelled `1` and open it again. -/
theorem stateWeight_digon_one (f : ℤ) (ε : ℤˣ) (p : Fin 2) :
    stateWeight oppositeVars (Pi.single (1 - p) (ε : ℤ)) (f % 2) (Pi.single p (ε : ℤ)) 0 *
      stateWeight oppositeVars (Pi.single (1 - p) (ε : ℤ)) (f % 2) 0 (Pi.single p (ε : ℤ)) =
        ((ε : ℤ) : RatFunc ℚ) := by
  have key : ∀ f ∈ Finset.Icc (0 : ℤ) 1, ∀ (ε : ℤˣ) (p : Fin 2),
      (Even (signExponent (Pi.single (1 - p) (ε : ℤ)) f (Pi.single p (ε : ℤ)) 0 +
        signExponent (Pi.single (1 - p) (ε : ℤ)) f 0 (Pi.single p (ε : ℤ))) ↔ ε = 1) ∧
          diffExponent (Pi.single (1 - p) (ε : ℤ)) (Pi.single p (ε : ℤ)) 0 +
            diffExponent (Pi.single (1 - p) (ε : ℤ)) 0 (Pi.single p (ε : ℤ)) = 0 := by
    decide
  obtain ⟨h₁, h₂⟩ := key _ (emod_two_mem f) ε p
  rw [stateWeight_mul _ oppositeVars_sub_ne_zero, h₂, zpow_zero, mul_one, neg_one_zpow_eq ε h₁]

/-- The weights of the membranes that cut a neck labelled `1`. -/
theorem stateWeight_neck (f : ℤ) (ε : ℤˣ) (p : Fin 2) :
    2 * (-oppositeVars p * (stateWeight oppositeVars 0 (f % 2) (Pi.single p (ε : ℤ)) 0 *
      stateWeight oppositeVars 0 (f % 2) 0 (Pi.single p (ε : ℤ)))) = 1 := by
  have key : ∀ f ∈ Finset.Icc (0 : ℤ) 1, ∀ (ε : ℤˣ) (p : Fin 2),
      (Even (signExponent 0 f (Pi.single p (ε : ℤ)) 0 + signExponent 0 f 0 (Pi.single p (ε : ℤ))) ↔
        (if p = 1 then (1 : ℤˣ) else -1) = 1) ∧
          diffExponent 0 (Pi.single p (ε : ℤ)) 0 + diffExponent 0 0 (Pi.single p (ε : ℤ)) = -1 := by
    decide
  obtain ⟨h₁, h₂⟩ := key _ (emod_two_mem f) ε p
  rw [stateWeight_mul _ oppositeVars_sub_ne_zero, h₂, zpow_neg_one, two_mul_dot_mul p 1 h₁,
    Units.val_one, Int.cast_one]

/-- The weights of the membranes that close a digon on an edge labelled `2` and open it again. -/
theorem stateWeight_digon_two (f : ℤ) (ε : ℤˣ) (p : Fin 2) :
    2 * (-oppositeVars p *
      (stateWeight oppositeVars (fun _ => -(ε : ℤ)) (f % 2) (Pi.single p (ε : ℤ)) 0 *
        stateWeight oppositeVars (fun _ => -(ε : ℤ)) (f % 2) 0 (Pi.single p (ε : ℤ)))) =
      -((ε : ℤ) : RatFunc ℚ) := by
  have key : ∀ f ∈ Finset.Icc (0 : ℤ) 1, ∀ (ε : ℤˣ) (p : Fin 2),
      (Even (signExponent (fun _ => -(ε : ℤ)) f (Pi.single p (ε : ℤ)) 0 +
        signExponent (fun _ => -(ε : ℤ)) f 0 (Pi.single p (ε : ℤ))) ↔
          (if p = 1 then -ε else - -ε) = 1) ∧
          diffExponent (fun _ => -(ε : ℤ)) (Pi.single p (ε : ℤ)) 0 +
            diffExponent (fun _ => -(ε : ℤ)) 0 (Pi.single p (ε : ℤ)) = -1 := by
    decide
  obtain ⟨h₁, h₂⟩ := key _ (emod_two_mem f) ε p
  rw [stateWeight_mul _ oppositeVars_sub_ne_zero, h₂, zpow_neg_one, two_mul_dot_mul p (-ε) h₁,
    Units.val_neg, Int.cast_neg]

/-- The weights of a theta foam. -/
theorem stateWeight_theta (f : ℤ) (ε : ℤˣ) (p : Fin 2) :
    stateWeight oppositeVars 0 (f % 2) 0 (Pi.single p (ε : ℤ)) *
      stateWeight oppositeVars 0 (f % 2) (Pi.single p (ε : ℤ)) (Pi.single (1 - p) (-ε : ℤ)) *
        stateWeight oppositeVars 0 (f % 2) (Pi.single (1 - p) (-ε : ℤ)) 0 =
      ((if p = 0 then ε else -ε : ℤˣ) : ℤ) * (oppositeVars 0 - oppositeVars 1)⁻¹ := by
  have key : ∀ f ∈ Finset.Icc (0 : ℤ) 1, ∀ (ε : ℤˣ) (p : Fin 2),
      (Even (signExponent 0 f 0 (Pi.single p (ε : ℤ)) +
        signExponent 0 f (Pi.single p (ε : ℤ)) (Pi.single (1 - p) (-ε : ℤ)) +
          signExponent 0 f (Pi.single (1 - p) (-ε : ℤ)) 0) ↔ (if p = 0 then ε else -ε) = 1) ∧
        diffExponent 0 0 (Pi.single p (ε : ℤ)) +
          diffExponent 0 (Pi.single p (ε : ℤ)) (Pi.single (1 - p) (-ε : ℤ)) +
            diffExponent 0 (Pi.single (1 - p) (-ε : ℤ)) 0 = -1 := by
    decide
  obtain ⟨h₁, h₂⟩ := key _ (emod_two_mem f) ε p
  rw [stateWeight_mul _ oppositeVars_sub_ne_zero, stateWeight, mul_mul_mul_comm,
    ← zpow_add₀ (neg_ne_zero.2 one_ne_zero), ← zpow_add₀ oppositeVars_sub_ne_zero, h₂, zpow_neg_one,
    neg_one_zpow_eq _ h₁]

/-! ### Evaluation -/

/-- The evaluation of a sum. -/
theorem evaluation_add_apply (σ τ : Cell) (v : List Pair →₀ RatFunc ℚ) :
    evaluation oppositeVars (σ + τ) v =
      evaluation oppositeVars σ v + evaluation oppositeVars τ v := by
  rw [evaluation, map_add]
  rfl

/-- The evaluation of a multiple. -/
theorem evaluation_zsmul_apply (n : ℤ) (σ : Cell) (v : List Pair →₀ RatFunc ℚ) :
    evaluation oppositeVars (n • σ) v = (n : RatFunc ℚ) • evaluation oppositeVars σ v := by
  rw [evaluation, map_zsmul, Int.cast_smul_eq_zsmul]
  rfl

/-- A power of a foam that multiplies a colouring. -/
theorem evaluation_pow {σ : Cell} {v : List Pair →₀ RatFunc ℚ} {a : RatFunc ℚ}
    (h : evaluation oppositeVars σ v = a • v) (n : ℕ) :
    evaluation oppositeVars (σ ^ n) v = a ^ n • v := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_smul, evaluation_one, LinearMap.id_apply]
  | succ n ih =>
    rw [pow_succ, evaluation_mul, LinearMap.comp_apply, ih, map_smul, h, smul_smul, pow_succ]

/-- Dots below and above a foam leave only the colourings that do not change. -/
theorem evaluation_dots {σ D D' : Cell} {v : Fin 2 → List Pair →₀ RatFunc ℚ}
    {w : Fin 2 → RatFunc ℚ} {p : Fin 2}
    (hσ : evaluation oppositeVars σ (v p) = ∑ q, w q • v q)
    (hD : evaluation oppositeVars D (v p) = -oppositeVars p • v p)
    (hD' : ∀ q, evaluation oppositeVars D' (v q) = -oppositeVars q • v q) :
    evaluation oppositeVars (D * σ + σ * D') (v p) = (2 * (-oppositeVars p * w p)) • v p := by
  rw [evaluation_add_apply, evaluation_mul, evaluation_mul, LinearMap.comp_apply,
    LinearMap.comp_apply, hD, map_smul, hσ, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib,
    Finset.sum_eq_single p]
  · rw [map_smul, hD', smul_smul, smul_smul, ← add_smul]
    congr 1
    ring
  · intro q _ hq
    rw [map_smul, hD', smul_smul, smul_smul, ← add_smul, show -oppositeVars p * w q +
      w q * -oppositeVars q = -w q * (oppositeVars p + oppositeVars q) by ring, oppositeVars_add hq,
      mul_zero, zero_smul]
  · exact fun h => absurd (Finset.mem_univ p) h

/-- The heights of a colouring do not rise where those of the level do not. -/
theorem rise_eq_zero (hd : fits (some h) d) (h₁ : h (i - 1) = h i) :
    (fun p => d p i - d p (i - 1)) = 0 :=
  eq_zero_of_follows (follows_of_fits hd).1 ((follows_of_fits hd).2.trans (by rw [h₁, sub_self]))

/-- A membrane labelled `1` that closes the brick and one that opens it again, if the heights around
it are equal modulo `2`. -/
theorem evaluation_close_open (h₂ : h (i + 1) = h i) (hd : fits (some h) d)
    (hu : (fun p => d p i - d p (i - 1)) = u) (hu' : u = 0 ∨ u = fun _ => -(ε : ℤ)) (p : Fin 2) :
    evaluation oppositeVars (bumpStep (some h) i ε 0 * bumpStep (some h) i 0 ε)
        (single [d, bumpPair d i (Pi.single p (ε : ℤ)), d] 1) =
      ∑ q : Fin 2, (stateWeight oppositeVars u (d 1 i % 2) (Pi.single p (ε : ℤ)) 0 *
        stateWeight oppositeVars u (d 1 i % 2) 0 (Pi.single q (ε : ℤ))) •
          single [d, bumpPair d i (Pi.single q (ε : ℤ)), d] 1 := by
  obtain ⟨s₁, s₂, s₃, s₄⟩ : IsState u (Pi.single p (ε : ℤ)) ∧ IsState u 0 ∧
      (∀ q, IsState u (raisedBy (Pi.single p (ε : ℤ)) (-ε : ℤˣ) {q}) ↔ q = p) ∧
        ∀ q, IsState u (raisedBy 0 ε {q}) := by
    clear * - hu'
    rcases hu' with rfl | rfl <;> revert ε p <;> decide
  have m₁ : raisedBy (Pi.single p (ε : ℤ)) (-ε : ℤˣ) {p} = 0 := by
    clear * -
    revert ε p
    decide
  have m₂ : ∀ q, raisedBy 0 ε {q} = Pi.single q (ε : ℤ) := by
    clear * -
    revert ε
    decide
  rw [evaluation_mul, LinearMap.comp_apply, evaluation_bumpStep_of_forall _ (ε := -ε)
    (by push_cast; ring) h₂ hd hu (by simp) s₁ p s₃, map_smul, m₁,
    evaluation_bumpStep_one _ (ε := ε) (by ring) h₂ hd hu (by simp) s₂, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [if_pos (s₄ q), m₂, smul_smul]

/-- A dot on the left side of a circle. -/
theorem evaluation_dot_circle (h₂ : h (i + 1) = h i) (hd : fits (some h) d)
    (hu : (fun p => d p i - d p (i - 1)) = 0) (p : Fin 2) :
    evaluation oppositeVars (bumpDot (some h) i ε i)
        (single [d, bumpPair d i (Pi.single p (ε : ℤ)), d] 1) =
      -oppositeVars p • single [d, bumpPair d i (Pi.single p (ε : ℤ)), d] 1 := by
  refine evaluation_bumpDot (ε := ε) _ h₂ hd (by simp) ?_ fun q => ?_
  · rw [hu]
    clear * -
    revert ε p
    decide
  · rw [bumpPair_self, bumpPair_of_ne (by omega), add_sub_right_comm, congrFun hu q, Pi.zero_apply,
      zero_add]

/-! ### The relations -/

section Relations

variable {Z : Prop} {k : Type} [CommRing k]

/-- Combinations of foams of one degree that evaluate equally on the colourings are equal. -/
theorem sub_mem_ideal_bump {c' n : ℤ} {σ τ : Cell} (h₂ : h (i + 1) = h i)
    (hσ : σ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) (bump i c) (bump i c'))
    (hτ : τ ∈ cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) (bump i c) (bump i c'))
    (dσ : σ ∈ PreCell.homogeneousPart ℤ Gen.degree n)
    (dτ : τ ∈ PreCell.homogeneousPart ℤ Gen.degree n)
    (H : ∀ (d : Pair) (e : Fin 2 → ℤ), fits (some h) d → (∀ p, Follows (e p) (∑ q, e q)) →
      ∑ p, e p = c → IsState (fun p => d p i - d p (i - 1)) e →
        evaluation oppositeVars σ (single [d, bumpPair d i e, d] 1) =
          evaluation oppositeVars τ (single [d, bumpPair d i e, d] 1)) :
    toRing k σ - toRing k τ ∈
      ideal k Row.act Gen.reg Gen.dom Gen.cod (relations Z) (some h) (bump i c) (bump i c') := by
  refine mem_ideal_of_mem (sub_mem_relations hσ hτ dσ dτ fun s hs => ?_)
    (sub_mem (toRing_mem_cells hσ) (toRing_mem_cells hτ))
  obtain ⟨d, e, hd, he, hst, rfl⟩ := (isPath_bump_iff h₂).1 hs
  exact H d e hd hst.1 he hst

/-- Both heights can change where those of the level do not. -/
theorem isState_zero (ε : ℤˣ) : IsState 0 0 ∧ IsState 0 fun _ => (ε : ℤ) := by
  revert ε
  decide

/-- Two membranes labelled `2` have the degree zero. -/
theorem mul_mem_homogeneousPart_two (h₂ : h (i + 1) = h i) {c₁ c₂ c₃ c₄ : ℤ}
    (h₃ : (c₂ - c₁).natAbs ≠ 1) (h₄ : (c₄ - c₃).natAbs ≠ 1) :
    bumpStep (some h) i c₁ c₂ * bumpStep (some h) i c₃ c₄ ∈
      PreCell.homogeneousPart ℤ Gen.degree 0 :=
  mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (bumpStep_mem_homogeneousPart h₂)
    (bumpStep_mem_homogeneousPart h₂)) (by simp [h₃, h₄])

/-- **A sphere labelled `2`** is the identity with the sign changed (p. 50). -/
theorem sphere_two (h₁ : h (i - 1) = h i) (h₂ : h (i + 1) = h i) :
    bumpStep (some h) i 0 (2 * ε) k * bumpStep (some h) i (2 * ε) 0 k - -1 ∈
      ideal k Row.act Gen.reg Gen.dom Gen.cod (relations Z) (some h) (bump i 0) (bump i 0) := by
  have hε : (2 * (ε : ℤ)).natAbs ≠ 1 := by omega
  have key := sub_mem_ideal_bump (Z := Z) (k := k) h₂
    (mul_mem_cells bumpStep_mem_cells bumpStep_mem_cells) (neg_mem (one_mem_cells _ _))
    (mul_mem_homogeneousPart_two h₂ (c₁ := 0) (c₂ := 2 * ε) (c₃ := 2 * ε) (c₄ := 0) (by simpa)
      (by simpa)) (neg_mem one_mem_homogeneousPart) fun d e hd hs he hst => ?_
  · simpa [toRing_bumpStep] using key
  · obtain rfl := eq_zero_of_follows hs he
    have hu := rise_eq_zero hd h₁
    rw [evaluation_mul, LinearMap.comp_apply, evaluation_bumpStep_two _ (ε := ε) (by ring) h₂ hd hu
      he (isState_zero ε).1 (by simp) (isState_zero ε).2, map_smul, evaluation_bumpStep_two _
      (ε := -ε) (by push_cast; ring) h₂ hd hu (by simp) (isState_zero ε).2 (by simp)
      (isState_zero ε).1, smul_smul, stateWeight_sphere, ← neg_one_zsmul (1 : Cell),
      evaluation_zsmul_apply, evaluation_one, Int.cast_neg, Int.cast_one]
    rfl

/-- **Neck-cutting for facets labelled `2`** (p. 50): a tube is a pair of discs with the sign
changed. -/
theorem neckCutting_two (h₁ : h (i - 1) = h i) (h₂ : h (i + 1) = h i) :
    1 - -(bumpStep (some h) i (2 * ε) 0 k * bumpStep (some h) i 0 (2 * ε) k) ∈
      ideal k Row.act Gen.reg Gen.dom Gen.cod (relations Z) (some h) (bump i (2 * ε))
        (bump i (2 * ε)) := by
  have hε : (2 * (ε : ℤ)).natAbs ≠ 1 := by omega
  have key := sub_mem_ideal_bump (Z := Z) (k := k) h₂ (one_mem_cells _ _)
    (neg_mem (mul_mem_cells bumpStep_mem_cells bumpStep_mem_cells)) one_mem_homogeneousPart
    (neg_mem (mul_mem_homogeneousPart_two h₂ (c₁ := 2 * ε) (c₂ := 0) (c₃ := 0) (c₄ := 2 * ε)
      (by simpa) (by simpa))) fun d e hd hs he hst => ?_
  · simpa [toRing_bumpStep] using key
  · obtain rfl := eq_const_of_follows hs he
    have hu := rise_eq_zero hd h₁
    rw [evaluation_one, ← neg_one_zsmul, evaluation_zsmul_apply, evaluation_mul,
      LinearMap.comp_apply, evaluation_bumpStep_two _ (ε := -ε) (by push_cast; ring) h₂ hd hu
      he (isState_zero ε).2 (by simp) (isState_zero ε).1, map_smul, evaluation_bumpStep_two _
      (ε := ε) (by ring) h₂ hd hu (by simp) (isState_zero ε).1 (by simp)
      (isState_zero ε).2, smul_smul, smul_smul, mul_assoc, mul_comm (stateWeight _ _ _ _ _),
      stateWeight_sphere, Int.cast_neg, Int.cast_one, neg_one_mul, neg_neg, one_smul]
    rfl

/-- **A digon on an edge labelled `1`** whose sides are labelled `1` and `2` (pp. 51 and 52): it is
closed and opened again, with the sign changed if the brick in it is lower than those around it. -/
theorem digon_one (h₁ : h i = h (i - 1) + ε) (h₂ : h (i + 1) = h i) :
    1 - (ε : ℤ) • (bumpStep (some h) i ε 0 k * bumpStep (some h) i 0 ε k) ∈
      ideal k Row.act Gen.reg Gen.dom Gen.cod (relations Z) (some h) (bump i ε) (bump i ε) := by
  have hε : ¬ Even (h i - h (i - 1)) := by
    rw [h₁, add_sub_cancel_left]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> decide
  have key := sub_mem_ideal_bump (Z := Z) (k := k) h₂ (one_mem_cells _ _)
    (zsmul_mem (mul_mem_cells bumpStep_mem_cells bumpStep_mem_cells) ε) one_mem_homogeneousPart
    (zsmul_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (bumpStep_mem_homogeneousPart h₂)
      (bumpStep_mem_homogeneousPart h₂)) (by simp [hε])) _)
    (τ := (ε : ℤ) • (bumpStep (some h) i ε 0 * bumpStep (some h) i 0 ε))
    fun d e hd hs he hst => ?_
  · simpa [toRing_bumpStep] using key
  · obtain ⟨p, rfl⟩ := eq_single_of_follows hs he
    obtain ⟨q, hu⟩ := eq_single_of_follows (ε := ε) (follows_of_fits hd).1
      ((follows_of_fits hd).2.trans (by rw [h₁, add_sub_cancel_left]))
    rw [hu] at hst
    obtain rfl : q = 1 - p := by
      revert hst
      clear * -
      revert ε p q
      decide
    obtain ⟨s₁, s₂, s₃, m₁, m₂⟩ : IsState (Pi.single (1 - p) (ε : ℤ)) 0 ∧
        (∀ q, IsState (Pi.single (1 - p) (ε : ℤ)) (raisedBy (Pi.single p (ε : ℤ)) (-ε : ℤˣ) {q}) ↔
          q = p) ∧ (∀ q, IsState (Pi.single (1 - p) (ε : ℤ)) (raisedBy 0 ε {q}) ↔ q = p) ∧
        raisedBy (Pi.single p (ε : ℤ)) (-ε : ℤˣ) {p} = 0 ∧
          raisedBy 0 ε {p} = Pi.single p (ε : ℤ) := by
      clear * -
      revert ε p
      decide
    rw [evaluation_one, evaluation_zsmul_apply, evaluation_mul, LinearMap.comp_apply,
      evaluation_bumpStep_of_forall _ (ε := -ε) (by push_cast; ring) h₂ hd hu he hst p s₂, map_smul,
      m₁, evaluation_bumpStep_of_forall _ (ε := ε) (by ring) h₂ hd hu (by simp) s₁ p s₃, m₂,
      smul_smul, smul_smul, mul_assoc, stateWeight_digon_one, ← Int.cast_mul,
      Int.units_coe_mul_self, Int.cast_one, one_smul]
    rfl

/-- Membranes labelled `1` that no edge labelled `1` reaches have together the degree `-2`. -/
theorem close_open_mem_homogeneousPart (h₂ : h (i + 1) = h i) (he : Even (h i - h (i - 1))) :
    bumpStep (some h) i ε 0 * bumpStep (some h) i 0 ε ∈
      PreCell.homogeneousPart ℤ Gen.degree (-2) :=
  mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (bumpStep_mem_homogeneousPart h₂)
    (bumpStep_mem_homogeneousPart h₂)) (by simp [he])

/-- **Neck-cutting for facets labelled `1`** (p. 48): a tube is the sum of two pairs of discs, with
a dot below and with a dot above. -/
theorem neckCutting_one (h₁ : h (i - 1) = h i) (h₂ : h (i + 1) = h i) :
    1 - (bumpDot (some h) i ε i k * (bumpStep (some h) i ε 0 k * bumpStep (some h) i 0 ε k) +
      bumpStep (some h) i ε 0 k * bumpStep (some h) i 0 ε k * bumpDot (some h) i ε i k) ∈
        ideal k Row.act Gen.reg Gen.dom Gen.cod (relations Z) (some h) (bump i ε) (bump i ε) := by
  have hB := close_open_mem_homogeneousPart (ε := ε) h₂ (by simp [h₁])
  have cB : bumpStep (some h) i ε 0 * bumpStep (some h) i 0 ε ∈
      cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) (bump i ε) (bump i ε) :=
    mul_mem_cells bumpStep_mem_cells bumpStep_mem_cells
  have key := sub_mem_ideal_bump (Z := Z) (k := k) (n := 0) h₂ (one_mem_cells _ _)
    (add_mem (mul_mem_cells bumpDot_mem_cells cB) (mul_mem_cells cB bumpDot_mem_cells))
    one_mem_homogeneousPart (add_mem
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart bumpDot_mem_homogeneousPart hB)
        (by norm_num))
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart hB bumpDot_mem_homogeneousPart)
        (by norm_num)))
    (τ := bumpDot (some h) i ε i * (bumpStep (some h) i ε 0 * bumpStep (some h) i 0 ε) +
      bumpStep (some h) i ε 0 * bumpStep (some h) i 0 ε * bumpDot (some h) i ε i)
    fun d e hd hs he hst => ?_
  · simpa [toRing_bumpStep, toRing_bumpDot] using key
  · obtain ⟨p, rfl⟩ := eq_single_of_follows hs he
    have hu := rise_eq_zero hd h₁
    refine Eq.symm ((evaluation_dots (evaluation_close_open h₂ hd hu (.inl rfl) p)
      (evaluation_dot_circle h₂ hd hu p) (evaluation_dot_circle h₂ hd hu)).trans ?_)
    rw [stateWeight_neck, one_smul, evaluation_one]
    rfl

/-- **A digon on an edge labelled `2`** whose sides are labelled `1` (p. 53): it is closed and
opened again, with a dot above on its left side and, with the opposite sign, with a dot below on its
right side. The signs change with the direction of the edge. -/
theorem digon_two (h₁ : h (i - 1) = h i + 2 * ε) (h₂ : h (i + 1) = h i) :
    1 - (ε : ℤ) •
      (bumpStep (some h) i ε 0 k * bumpStep (some h) i 0 ε k * bumpDot (some h) i ε i k -
        bumpDot (some h) i ε (i + 1) k *
          (bumpStep (some h) i ε 0 k * bumpStep (some h) i 0 ε k)) ∈
        ideal k Row.act Gen.reg Gen.dom Gen.cod (relations Z) (some h) (bump i ε) (bump i ε) := by
  have hB := close_open_mem_homogeneousPart (ε := ε) h₂ (by simp [h₁])
  have cB : bumpStep (some h) i ε 0 * bumpStep (some h) i 0 ε ∈
      cells ℤ Row.act Gen.reg Gen.dom Gen.cod (some h) (bump i ε) (bump i ε) :=
    mul_mem_cells bumpStep_mem_cells bumpStep_mem_cells
  have key := sub_mem_ideal_bump (Z := Z) (k := k) (n := 0) h₂ (one_mem_cells _ _)
    (zsmul_mem (sub_mem (mul_mem_cells cB bumpDot_mem_cells)
      (mul_mem_cells bumpDot_mem_cells cB)) ε)
    one_mem_homogeneousPart (zsmul_mem (sub_mem
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart hB bumpDot_mem_homogeneousPart)
        (by norm_num))
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart bumpDot_mem_homogeneousPart hB)
        (by norm_num))) _)
    (τ := (ε : ℤ) • (bumpStep (some h) i ε 0 * bumpStep (some h) i 0 ε * bumpDot (some h) i ε i -
      bumpDot (some h) i ε (i + 1) * (bumpStep (some h) i ε 0 * bumpStep (some h) i 0 ε)))
    fun d e hd hs he hst => ?_
  · simpa [toRing_bumpStep, toRing_bumpDot] using key
  · obtain ⟨p, rfl⟩ := eq_single_of_follows hs he
    have hu := eq_const_of_follows (ε := -ε) (follows_of_fits (i := i) hd).1
      ((follows_of_fits hd).2.trans (by rw [h₁]; push_cast; ring))
    rw [Units.val_neg] at hu
    obtain ⟨s₁, s₂, s₃⟩ : (∀ q, IsState (fun _ => -(ε : ℤ)) (Pi.single q (ε : ℤ))) ∧
        (∀ r q : Fin 2, -(ε : ℤ) + (Pi.single r (ε : ℤ) : Fin 2 → ℤ) q =
          (Pi.single (1 - r) ((-ε : ℤˣ) : ℤ) : Fin 2 → ℤ) q) ∧ ∀ r : Fin 2, 1 - r ≠ r := by
      clear * -
      revert ε
      decide
    rw [← hu] at s₁
    have left : ∀ q, evaluation oppositeVars (-bumpDot (some h) i ε i)
        (single [d, bumpPair d i (Pi.single q (ε : ℤ)), d] 1) =
          -oppositeVars q • single [d, bumpPair d i (Pi.single q (ε : ℤ)), d] 1 := fun q => by
      have hl := evaluation_bumpDot (ε := -ε) (r := 1 - q) (c := ε) oppositeVars h₂ hd (by simp)
        (s₁ q) (j := i) fun r => by
          rw [bumpPair_self, bumpPair_of_ne (by omega), add_sub_right_comm, ← s₂]
          exact congrArg (· + _) (congrFun hu r)
      rw [← neg_one_zsmul, evaluation_zsmul_apply, hl,
        neg_eq_of_add_eq_zero_right (oppositeVars_add (s₃ q)), Int.cast_neg, Int.cast_one,
        neg_one_smul, neg_smul, neg_neg]
    have right : evaluation oppositeVars (bumpDot (some h) i ε (i + 1))
        (single [d, bumpPair d i (Pi.single p (ε : ℤ)), d] 1) =
          -oppositeVars p • single [d, bumpPair d i (Pi.single p (ε : ℤ)), d] 1 :=
      evaluation_bumpDot (ε := -ε) _ h₂ hd he (s₁ p) fun r => by
        rw [add_sub_cancel_right, bumpPair_self, bumpPair_of_ne (by omega),
          apply_succ_of_fits hd h₂, sub_add_cancel_left, Units.val_neg, Pi.single_neg, Pi.neg_apply]
    have key := evaluation_dots (evaluation_close_open h₂ hd hu (.inr rfl) p) right left
    rw [stateWeight_digon_two] at key
    rw [evaluation_one, ← neg_sub, smul_neg, ← neg_smul, sub_eq_add_neg, ← mul_neg,
      evaluation_zsmul_apply, key, smul_smul, Int.cast_neg, neg_mul_neg, ← Int.cast_mul,
      Int.units_coe_mul_self, Int.cast_one, one_smul]
    rfl

/-- **A sphere labelled `1`** (p. 48) vanishes without a dot and is the identity with one dot. -/
theorem sphere_one (h₁ : h (i - 1) = h i) (h₂ : h (i + 1) = h i) {n : ℕ} (hn : n ≤ 1) :
    bumpStep (some h) i 0 ε k * bumpDot (some h) i ε i k ^ n * bumpStep (some h) i ε 0 k -
      (n : ℤ) • 1 ∈
        ideal k Row.act Gen.reg Gen.dom Gen.cod (relations Z) (some h) (bump i 0) (bump i 0) := by
  have key := sub_mem_ideal_bump (Z := Z) (k := k) (n := 2 * n - 2) h₂
    (mul_mem_cells (mul_mem_cells bumpStep_mem_cells (pow_mem_cells bumpDot_mem_cells n))
      bumpStep_mem_cells) (zsmul_mem (one_mem_cells _ _) (n : ℤ)) ?_ ?_
    (σ := bumpStep (some h) i 0 ε * bumpDot (some h) i ε i ^ n * bumpStep (some h) i ε 0)
    fun d e hd hs he hst => ?_
  · simpa [toRing_bumpStep, toRing_bumpDot] using key
  · refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (bumpStep_mem_homogeneousPart h₂) (pow_mem_homogeneousPart bumpDot_mem_homogeneousPart n))
      (bumpStep_mem_homogeneousPart h₂)) ?_
    simp [h₁]
    ring
  · rcases n.eq_zero_or_pos with rfl | hn'
    · rw [Nat.cast_zero, zero_smul]
      exact zero_mem _
    · exact mem_homogeneousPart_of_eq (zsmul_mem one_mem_homogeneousPart _) (by omega)
  · obtain rfl := eq_zero_of_follows hs he
    have hu := rise_eq_zero hd h₁
    obtain ⟨s₁, s₂, s₃, s₄, s₅⟩ : IsState 0 0 ∧
        (∀ q, raisedBy 0 ε {q} = Pi.single q (ε : ℤ)) ∧ (∀ q, IsState 0 (Pi.single q (ε : ℤ))) ∧
        (∀ p q, IsState 0 (raisedBy (Pi.single p (ε : ℤ)) (-ε : ℤˣ) {q}) ↔ q = p) ∧
        ∀ p, raisedBy (Pi.single p (ε : ℤ)) (-ε : ℤˣ) {p} = 0 := by
      clear * -
      revert ε
      decide
    have last : ∀ p, evaluation oppositeVars (bumpStep (some h) i ε 0)
        (single [d, bumpPair d i (Pi.single p (ε : ℤ)), d] 1) =
          stateWeight oppositeVars 0 (d 1 i % 2) (Pi.single p (ε : ℤ)) 0 •
            single [d, bumpPair d i 0, d] 1 := fun p => by
      rw [evaluation_bumpStep_of_forall _ (ε := -ε) (by push_cast; ring) h₂ hd hu (by simp) (s₃ p) p
        (s₄ p), s₅]
    simp only [evaluation_mul, LinearMap.comp_apply]
    rw [evaluation_bumpStep_one _ (ε := ε) (by ring) h₂ hd hu (by simp) s₁]
    simp only [s₂, s₃, if_true, map_sum, map_smul, last, smul_smul, ← Finset.sum_smul,
      evaluation_pow (evaluation_dot_circle h₂ hd hu _)]
    rw [evaluation_zsmul_apply, evaluation_one, LinearMap.id_apply]
    congr 1
    have w₀ := stateWeight_sphere_one (d 1 i) ε 0
    have w₁ := stateWeight_sphere_one (d 1 i) ε 1
    have hx : oppositeVars 0 - oppositeVars 1 ≠ 0 := oppositeVars_sub_ne_zero
    rw [Fin.sum_univ_two]
    simp only [if_true, show (1 : Fin 2) ≠ 0 by decide, if_false] at w₀ w₁
    have key : (n : RatFunc ℚ) =
        (-oppositeVars 0) ^ n * (-1 * (oppositeVars 0 - oppositeVars 1)⁻¹) +
          (-oppositeVars 1) ^ n * (1 * (oppositeVars 0 - oppositeVars 1)⁻¹) := by
      interval_cases n
      · simp
      · push_cast
        field_simp
        ring
    rw [Int.cast_natCast]
    linear_combination (-oppositeVars 0) ^ n * w₀ + (-oppositeVars 1) ^ n * w₁ - key

/-- The evaluation of a theta foam with dots. -/
theorem evaluation_thetaFoam (h₁ : h (i - 1) = h i) (h₂ : h (i + 1) = h i) (hd : fits (some h) d)
    (m n : ℕ) :
    evaluation oppositeVars (bumpStep (some h) i 0 ε * bumpDot (some h) i ε i ^ n *
      bumpStep (some h) i ε (-ε) * bumpDot (some h) i (-ε) i ^ m * bumpStep (some h) i (-ε) 0)
        (single [d, bumpPair d i 0, d] 1) =
      ((ε : ℤ) * ((-oppositeVars 0) ^ n * (-oppositeVars 1) ^ m -
        (-oppositeVars 1) ^ n * (-oppositeVars 0) ^ m) * (oppositeVars 0 - oppositeVars 1)⁻¹) •
          single [d, bumpPair d i 0, d] 1 := by
  have hu := rise_eq_zero hd h₁
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆, s₇⟩ : IsState 0 0 ∧
      (∀ q, raisedBy 0 ε {q} = Pi.single q (ε : ℤ)) ∧ (∀ q, IsState 0 (Pi.single q (ε : ℤ))) ∧
      (∀ q, IsState 0 (Pi.single q (-ε : ℤ))) ∧
      (∀ p q : Fin 2, (Pi.single p (ε : ℤ) : Fin 2 → ℤ) q + (-ε : ℤˣ) =
        (Pi.single (1 - p) (-ε : ℤ) : Fin 2 → ℤ) q) ∧
      (∀ p q, IsState 0 (raisedBy (Pi.single p (-ε : ℤ)) ε {q}) ↔ q = p) ∧
      ∀ p, raisedBy (Pi.single p (-ε : ℤ)) ε {p} = 0 := by
    clear * -
    revert ε
    decide
  have dot : ∀ q, evaluation oppositeVars (bumpDot (some h) i (-ε) i)
      (single [d, bumpPair d i (Pi.single q (-ε : ℤ)), d] 1) =
        -oppositeVars q • single [d, bumpPair d i (Pi.single q (-ε : ℤ)), d] 1 :=
    evaluation_dot_circle (ε := -ε) h₂ hd hu
  have middle : ∀ p, evaluation oppositeVars (bumpStep (some h) i ε (-ε))
      (single [d, bumpPair d i (Pi.single p (ε : ℤ)), d] 1) =
        stateWeight oppositeVars 0 (d 1 i % 2) (Pi.single p (ε : ℤ)) (Pi.single (1 - p) (-ε : ℤ)) •
          single [d, bumpPair d i (Pi.single (1 - p) (-ε : ℤ)), d] 1 := fun p =>
    evaluation_bumpStep_two _ (ε := -ε) (by push_cast; ring) h₂ hd hu (by simp) (s₃ p) (s₅ p) (s₄ _)
  have last : ∀ p, evaluation oppositeVars (bumpStep (some h) i (-ε) 0)
      (single [d, bumpPair d i (Pi.single p (-ε : ℤ)), d] 1) =
        stateWeight oppositeVars 0 (d 1 i % 2) (Pi.single p (-ε : ℤ)) 0 •
          single [d, bumpPair d i 0, d] 1 := fun p => by
    rw [evaluation_bumpStep_of_forall _ (ε := ε) (by ring) h₂ hd hu (by simp) (s₄ p) p (s₆ p), s₇]
  simp only [evaluation_mul, LinearMap.comp_apply]
  rw [evaluation_bumpStep_one _ (ε := ε) (by ring) h₂ hd hu (by simp) s₁]
  simp only [s₂, s₃, if_true, map_sum, map_smul, evaluation_pow (evaluation_dot_circle h₂ hd hu _),
    middle, evaluation_pow (dot _), last, smul_smul, ← Finset.sum_smul]
  congr 1
  have w₀ := stateWeight_theta (d 1 i) ε 0
  have w₁ := stateWeight_theta (d 1 i) ε 1
  rw [Fin.sum_univ_two]
  simp only [sub_zero, sub_self, if_true, show (1 : Fin 2) ≠ 0 by decide, if_false, Units.val_neg,
    Int.cast_neg] at w₀ w₁ ⊢
  linear_combination (-oppositeVars 0) ^ n * (-oppositeVars 1) ^ m * w₀ +
    (-oppositeVars 1) ^ n * (-oppositeVars 0) ^ m * w₁

/-- **Theta foams** (p. 51) with `m` dots on the upper and `n` dots on the lower facet labelled `1`:
the value is `1` if only the upper one has a dot and `-1` if only the lower one has, for the one
direction of the seam, and the negative of this for the other one. -/
theorem thetaFoam (h₁ : h (i - 1) = h i) (h₂ : h (i + 1) = h i) {m n : ℕ} (hm : m ≤ 1)
    (hn : n ≤ 1) :
    bumpStep (some h) i 0 ε k * bumpDot (some h) i ε i k ^ n * bumpStep (some h) i ε (-ε) k *
      bumpDot (some h) i (-ε) i k ^ m * bumpStep (some h) i (-ε) 0 k - (ε * (m - n) : ℤ) • 1 ∈
        ideal k Row.act Gen.reg Gen.dom Gen.cod (relations Z) (some h) (bump i 0) (bump i 0) := by
  have hε : (-ε - ε : ℤ).natAbs ≠ 1 := by omega
  have key := sub_mem_ideal_bump (Z := Z) (k := k) (n := 2 * (m + n) - 2) h₂
    (mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells bumpStep_mem_cells
      (pow_mem_cells bumpDot_mem_cells n)) bumpStep_mem_cells)
      (pow_mem_cells bumpDot_mem_cells m)) bumpStep_mem_cells)
    (zsmul_mem (one_mem_cells _ _) (ε * (m - n) : ℤ)) ?_ ?_
    (σ := bumpStep (some h) i 0 ε * bumpDot (some h) i ε i ^ n * bumpStep (some h) i ε (-ε) *
      bumpDot (some h) i (-ε) i ^ m * bumpStep (some h) i (-ε) 0) fun d e hd hs he hst => ?_
  · simpa [toRing_bumpStep, toRing_bumpDot] using key
  · refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (mul_mem_homogeneousPart (mul_mem_homogeneousPart (bumpStep_mem_homogeneousPart h₂)
      (pow_mem_homogeneousPart bumpDot_mem_homogeneousPart n)) (bumpStep_mem_homogeneousPart h₂))
      (pow_mem_homogeneousPart bumpDot_mem_homogeneousPart m)) (bumpStep_mem_homogeneousPart h₂)) ?_
    simp [h₁, hε]
    ring
  · rcases eq_or_ne m n with rfl | hmn
    · rw [sub_self, mul_zero, zero_smul]
      exact zero_mem _
    · exact mem_homogeneousPart_of_eq (zsmul_mem one_mem_homogeneousPart _) (by omega)
  · obtain rfl := eq_zero_of_follows hs he
    rw [evaluation_thetaFoam h₁ h₂ hd, evaluation_zsmul_apply, evaluation_one, LinearMap.id_apply]
    congr 1
    have hx : oppositeVars 0 - oppositeVars 1 ≠ 0 := oppositeVars_sub_ne_zero
    interval_cases m <;> interval_cases n <;> push_cast <;> field_simp <;> ring

end Relations

end FoamCat.Sl2.AllWebs
