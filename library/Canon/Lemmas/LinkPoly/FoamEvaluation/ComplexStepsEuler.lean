/-
The Euler characteristics of the surfaces in a membrane foam.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepsColouring
import Canon.Lemmas.LinkPoly.FoamEvaluation.FanEuler
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsWeb

/-!
# The surfaces of membrane foams

For fans of a membrane foam the outer corners and rims cancel, so what remains of the Euler
characteristic is the membrane and the graph of the pairs of ends in the middle plane.

* `GlFoam.PlaneWeb.bichromePairs`: the ends of the bichrome segments of a web.
* `GlFoam.eulerChar_membraneFans`: unions of fans of a membrane foam.
* `GlFoam.eulerChar_bichrome_membrane`: the bichrome surfaces of a membrane foam.
-/

namespace GlFoam

open Triangulation

namespace PlaneWeb

open Classical in
/-- The pairs of ends of the segments that carry exactly one of the pigments `i` and `j`. -/
noncomputable def bichromePairs {N : ℕ} (Γ : PlaneWeb) (γ : Fin Γ.numEdges → Finset (Fin N))
    (i j : Fin N) : Finset (Sym2 (ℝ × ℝ)) :=
  (Finset.univ.filter fun e => ¬ (i ∈ γ e ↔ j ∈ γ e)).image fun e => s(Γ.tail e, Γ.head e)

/-- Two pigments flow differently exactly between the ends of their bichrome segments. -/
theorem mem_bichromePairs {N : ℕ} {Γ : PlaneWeb} {γ : Fin Γ.numEdges → Finset (Fin N)}
    {i j : Fin N} {p q : ℝ × ℝ} :
    s(p, q) ∈ Γ.bichromePairs γ i j ↔ Γ.pigmentFlow γ i p q ≠ Γ.pigmentFlow γ j p q := by
  classical
  rw [pigmentFlow_ne_iff]
  simp [bichromePairs, and_comm]

open Classical in
/-- The points of a set of segments of a web. -/
theorem pairEnds_image (Γ : PlaneWeb) (S : Finset (Fin Γ.numEdges)) :
    pairEnds (S.image fun e => s(Γ.tail e, Γ.head e)) = S.image Γ.tail ∪ S.image Γ.head := by
  ext x
  simp only [mem_pairEnds, Finset.mem_image, Finset.mem_union]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hx⟩
    exact (Sym2.mem_iff.1 hx).imp (fun h => ⟨e, he, h.symm⟩) fun h => ⟨e, he, h.symm⟩
  · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) <;> exact ⟨_, ⟨e, he, rfl⟩, by simp⟩

/-- The curves of two pigments in a colouring have Euler characteristic zero. -/
theorem pairEuler_bichromePairs {N : ℕ} {Γ : PlaneWeb} {γ : Fin Γ.numEdges → Finset (Fin N)}
    (h : Γ.IsColouring γ) (i j : Fin N) : pairEuler (Γ.bichromePairs γ i j) = 0 := by
  classical
  rw [pairEuler, bichromePairs, pairEnds_image,
    Finset.card_image_of_injective _ fun e e' he => Γ.eq_of_ends he]
  have := eulerOf_bichrome h i j
  rw [eulerOf] at this
  convert this using 1

end PlaneWeb

variable {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ}

open Classical in
/-- The Euler characteristic of a union of fans of a membrane foam: the membrane, if it takes part,
and the graph of the pairs of ends in the middle plane. -/
theorem eulerChar_membraneFans (h : IsSquareStep Γ Γ' P) (S : Finset (Fin Γ.numEdges))
    (S' : Finset (Fin Γ'.numEdges)) (M : Finset Unit) :
    eulerChar (membraneVertex Γ Γ' P)
        ((S.disjSum (S'.disjSum M) ×ˢ Finset.univ).image fun x => membraneFan Γ Γ' x.1 x.2) =
      M.card + pairEuler (S.image (fun e => s(Γ.tail e, Γ.head e)) ∪
        S'.image (fun e => s(Γ'.tail e, Γ'.head e)) ∪
        M.biUnion fun _ => Finset.univ.image fun k => s(P k, P (k + 1))) := by
  set U₀ := S.image fun e => s(Γ.tail e, Γ.head e)
  set U₁ := S'.image fun e => s(Γ'.tail e, Γ'.head e)
  set U := U₀ ∪ U₁ ∪ M.biUnion fun _ => Finset.univ.image fun k => s(P k, P (k + 1))
  let at' : ℝ → (ℝ × ℝ) → (ℝ × ℝ) × ℝ := fun z x => (x, z)
  have hinj : ∀ z, Function.Injective (at' z) := fun z a b e => congrArg Prod.fst e
  rw [eulerChar_fans (membraneVertex Γ Γ' P) (membraneFan Γ Γ') (fanCorner Γ Γ' P)
    (fanCentre Γ Γ' P) _ (fun i _ j => membraneVertex_membraneFan P i j)
    (fun i _ i' _ j j' e => membraneFan_injective e) (fun i _ i' _ e => fanCentre_injective e)
    (fun i _ i' _ j => fanCentre_ne_corner h i i' j) fun i _ => fanCorner_injective h i]
  have hU : pairEnds U = (S.image Γ.tail ∪ S.image Γ.head) ∪ (S'.image Γ'.tail ∪ S'.image Γ'.head) ∪
      M.biUnion fun _ => Finset.univ.image P := by
    simp only [U, U₀, U₁, pairEnds_union, PlaneWeb.pairEnds_image]
    congr 1
    rcases M.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp [pairEnds]
    · obtain rfl : M = {u} := Finset.eq_singleton_iff_unique_mem.2 ⟨hu, fun _ _ => rfl⟩
      simp [pairEnds_sides]
  have hC : (S.disjSum (S'.disjSum M)).biUnion (fun i => Finset.univ.image (fanCorner Γ Γ' P i)) =
      (pairEnds U₀).image (at' 0) ∪ ((pairEnds U).image (at' (1 / 2)) ∪
        (pairEnds U₁).image (at' 1)) := by
    ext ⟨x, z⟩
    rw [hU]
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
      U₀, U₁, PlaneWeb.pairEnds_image, at', Prod.mk.injEq]
    constructor
    · rintro ⟨i, hi, j, hj⟩
      rcases i with e | e | u
      all_goals
        obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      all_goals
        simp [fanCorner] at hj hi
        obtain ⟨rfl, rfl⟩ := hj
        grind
    · rintro (⟨a, ha, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩)
      · rcases ha with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
        exacts [⟨Sum.inl e, by simpa using he, 1, rfl⟩, ⟨Sum.inl e, by simpa using he, 0, rfl⟩]
      · rcases ha with ((⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)) |
          ⟨u, hu, k, rfl⟩
        exacts [⟨Sum.inl e, by simpa using he, 2, rfl⟩, ⟨Sum.inl e, by simpa using he, 3, rfl⟩,
          ⟨Sum.inr (Sum.inl e), by simpa using he, 3, rfl⟩,
          ⟨Sum.inr (Sum.inl e), by simpa using he, 2, rfl⟩,
          ⟨Sum.inr (Sum.inr u), by simpa using hu, k, rfl⟩]
      · rcases ha with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
        exacts [⟨Sum.inr (Sum.inl e), by simpa using he, 0, rfl⟩,
          ⟨Sum.inr (Sum.inl e), by simpa using he, 1, rfl⟩]
  have hR : (S.disjSum (S'.disjSum M)).biUnion (fun i => Finset.univ.image fun j =>
      s(fanCorner Γ Γ' P i j, fanCorner Γ Γ' P i (j + 1))) =
      U₀.image (Sym2.map (at' 0)) ∪ (U₁.image (Sym2.map (at' 1)) ∪
        (U.image (Sym2.map (at' (1 / 2))) ∪
          ((pairEnds U₀).image (fun x => s(at' 0 x, at' (1 / 2) x)) ∪
            (pairEnds U₁).image fun x => s(at' 1 x, at' (1 / 2) x)))) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
      U, U₀, U₁, PlaneWeb.pairEnds_image, at', exists_exists_and_eq_and, Sym2.map_mk,
      or_and_right, exists_or]
    constructor
    · rintro ⟨i, hi, j, rfl⟩
      rcases i with e | e | u
      all_goals
        obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      all_goals
        simp [fanCorner] at hi ⊢
        grind [Sym2.eq_swap]
    · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ |
        ((⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ⟨_, ⟨u, hu, k, rfl⟩, rfl⟩) |
        (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩))
      exacts [⟨Sum.inl e, by simpa using he, 0, Sym2.eq_swap⟩,
        ⟨Sum.inr (Sum.inl e), by simpa using he, 0, rfl⟩,
        ⟨Sum.inl e, by simpa using he, 2, rfl⟩,
        ⟨Sum.inr (Sum.inl e), by simpa using he, 2, Sym2.eq_swap⟩,
        ⟨Sum.inr (Sum.inr u), by simpa using hu, k, rfl⟩,
        ⟨Sum.inl e, by simpa using he, 1, rfl⟩, ⟨Sum.inl e, by simpa using he, 3, Sym2.eq_swap⟩,
        ⟨Sum.inr (Sum.inl e), by simpa using he, 3, Sym2.eq_swap⟩,
        ⟨Sum.inr (Sum.inl e), by simpa using he, 1, rfl⟩]
  rw [hC, hR]
  have hd : ∀ {z z' : ℝ}, z ≠ z' → ∀ (A B : Finset (ℝ × ℝ)),
      Disjoint (A.image (at' z)) (B.image (at' z')) := fun hz A B => by
    simp only [Finset.disjoint_left, Finset.mem_image, at', not_exists, not_and]
    rintro _ ⟨a, -, rfl⟩ b - e
    exact hz (congrArg Prod.snd e).symm
  have hz : ∀ (z : ℝ) (e : Sym2 (ℝ × ℝ)), ∀ x ∈ Sym2.map (at' z) e, x.2 = z := by
    intro z e x hx
    obtain ⟨a, -, rfl⟩ := Sym2.mem_map.1 hx
    rfl
  have hd' : ∀ {z z' : ℝ}, z ≠ z' → ∀ (A B : Finset (Sym2 (ℝ × ℝ))),
      Disjoint (A.image (Sym2.map (at' z))) (B.image (Sym2.map (at' z'))) := fun {z z'} hzz A B => by
    simp only [Finset.disjoint_left, Finset.mem_image, not_exists, not_and]
    rintro _ ⟨a, -, rfl⟩ b - e
    induction a using Sym2.ind with
    | h u v => exact hzz ((hz z s(u, v) (at' z u) (by simp)).symm.trans
      (hz z' b (at' z u) (by rw [e]; simp)))
  have hv : ∀ {z : ℝ}, z ≠ 1 / 2 → ∀ (w : ℝ) (A : Finset (Sym2 (ℝ × ℝ))) (B : Finset (ℝ × ℝ)),
      Disjoint (A.image (Sym2.map (at' w))) (B.image fun x => s(at' z x, at' (1 / 2) x)) :=
      fun {z} hzz w A B => by
    simp only [Finset.disjoint_left, Finset.mem_image, not_exists, not_and]
    rintro _ ⟨a, -, rfl⟩ b - e
    have e₁ := hz w a (at' z b) (by rw [← e]; simp)
    have e₂ := hz w a (at' (1 / 2) b) (by rw [← e]; simp)
    exact hzz (e₁.trans e₂.symm)
  have h₀ : (0 : ℝ) ≠ 1 / 2 := by norm_num
  have h₁ : (1 : ℝ) ≠ 1 / 2 := by norm_num
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.2
      ⟨hd h₀ _ _, hd zero_ne_one _ _⟩),
    Finset.card_union_of_disjoint (hd h₁.symm _ _),
    Finset.card_union_of_disjoint (by
      simp only [Finset.disjoint_union_right]
      exact ⟨hd' zero_ne_one _ _, hd' h₀ _ _, hv h₀ _ _ _, hv h₁ _ _ _⟩),
    Finset.card_union_of_disjoint (by
      simp only [Finset.disjoint_union_right]
      exact ⟨hd' h₁ _ _, hv h₀ _ _ _, hv h₁ _ _ _⟩),
    Finset.card_union_of_disjoint (by
      simp only [Finset.disjoint_union_right]
      exact ⟨hv h₀ _ _ _, hv h₁ _ _ _⟩),
    Finset.card_union_of_disjoint (by
      simp only [Finset.disjoint_left, Finset.mem_image, not_exists, not_and]
      rintro _ ⟨a, -, rfl⟩ b - e
      rcases Sym2.eq_iff.1 e with ⟨e', -⟩ | ⟨e', -⟩ <;> have := congrArg Prod.snd e' <;>
        norm_num [at'] at this)]
  simp only [Finset.card_image_of_injective _ (hinj _),
    Finset.card_image_of_injective _ (Sym2.map.injective (hinj _))]
  rw [Finset.card_image_of_injective (pairEnds U₀) fun a b e => ?_,
    Finset.card_image_of_injective (pairEnds U₁) fun a b e => ?_, Finset.card_disjSum,
    Finset.card_disjSum, show U₀.card = S.card from
      Finset.card_image_of_injective _ fun a b e => Γ.eq_of_ends e,
    show U₁.card = S'.card from Finset.card_image_of_injective _ fun a b e => Γ'.eq_of_ends e,
    pairEuler]
  · push_cast; ring
  all_goals
    rcases Sym2.eq_iff.1 e with ⟨e', -⟩ | ⟨e', -⟩
    · exact hinj _ e'
    · exact congrArg Prod.fst e'

variable {N : ℕ}

open Classical in
/-- **The bichrome surfaces of a membrane foam.**  The membrane counts one if it takes part; the
rest is the graph of the bichrome segments of the two webs and the sides of the quadrilateral. -/
theorem eulerChar_bichrome_membrane (h : IsSquareStep Γ Γ' P)
    (c : Colouring N (membraneFoam h)) {p : Fin N}
    (hp : c.pigments (membraneFan Γ Γ' (Sum.inr (Sum.inr ())) 0) = {p}) (i j : Fin N) :
    eulerChar (membraneVertex Γ Γ' P) (c.bichrome i j) =
      (if ¬ (i = p ↔ j = p) then 1 else 0) +
        pairEuler (Γ.bichromePairs ((FoamBetween.membrane h).bottomPigments c) i j ∪
          Γ'.bichromePairs ((FoamBetween.membrane h).topPigments c) i j ∪
          if ¬ (i = p ↔ j = p) then Finset.univ.image (fun k => s(P k, P (k + 1))) else ∅) := by
  set γ := (FoamBetween.membrane h).bottomPigments c
  set γ' := (FoamBetween.membrane h).topPigments c
  set M : Finset Unit := Finset.univ.filter fun _ => ¬ (i = p ↔ j = p)
  have hset : c.bichrome i j = ((Finset.univ.filter fun e => ¬ (i ∈ γ e ↔ j ∈ γ e)).disjSum
      ((Finset.univ.filter fun e => ¬ (i ∈ γ' e ↔ j ∈ γ' e)).disjSum M) ×ˢ
        Finset.univ).image fun x => membraneFan Γ Γ' x.1 x.2 := by
    ext t
    obtain ⟨f, k, rfl⟩ := membraneFan_surjective t
    have hiff : ∀ I : Finset (MembraneFanIndex Γ Γ'), membraneFan Γ Γ' f k ∈
        (I ×ˢ Finset.univ).image (fun x => membraneFan Γ Γ' x.1 x.2) ↔ f ∈ I := fun I => by
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]
      exact ⟨fun ⟨a, b, ha, e⟩ => (membraneFan_injective e).1 ▸ ha, fun hf => ⟨f, k, hf, rfl⟩⟩
    refine ((c.mem_bichrome i j).trans ?_).trans (hiff _).symm
    rw [pigments_membraneFan]
    rcases f with e | e | u
    · rw [← bottomPigments_membrane]; simp [γ]
    · rw [← topPigments_membrane]; simp [γ']
    · rw [hp]; by_cases hM : (i = p ↔ j = p) <;> simp [M, hM]
  rw [hset]
  refine (eulerChar_membraneFans h _ _ M).trans ?_
  by_cases hM : ¬ (i = p ↔ j = p) <;> simp [M, hM, PlaneWeb.bichromePairs]

end GlFoam
