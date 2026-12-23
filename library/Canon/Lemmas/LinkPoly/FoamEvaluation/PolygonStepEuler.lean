/-
The bichrome surfaces of polygon step foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepsEuler
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepColouring

/-!
# The bichrome surfaces of polygon steps

In a union of whole fans the spokes are as many as the triangles, so its Euler characteristic is
the number of centres and rim points less that of rim edges.  For a polygon step the walls cancel
and there remain the membrane and the graph of the bichrome segments and sides in the middle
plane.  If exactly one of two pigments moves, this is one plus the bichrome sides less the corners
on bichrome segments; otherwise it is zero.

* `GlFoam.IsFanTriangulation.eulerChar_eq`: unions of fans.
* `GlFoam.polygonSides`: the sides of a polygon as pairs of points.
* `GlFoam.eulerChar_polygonFans`: the fans of a polygon step.
* `GlFoam.IsPolygonStep.eulerChar_bichrome`: its bichrome surfaces.
-/

namespace GlFoam

open Triangulation

/-- The Euler characteristic of a union of whole fans. -/
theorem IsFanTriangulation.eulerChar_eq {T : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ}
    {label : Fin T → ℕ} (h : IsFanTriangulation vertex label) (A : Finset (Fin T))
    (hA : ∀ t ∈ A, ∀ u, vertex u 2 = vertex t 2 → vertex u 0 = vertex t 1 → u ∈ A) :
    eulerChar vertex A = ((A.image fun t => vertex t 2).card : ℤ) +
      (A.image fun t => vertex t 0).card -
        (A.image fun t => s(vertex t 0, vertex t 1)).card := by
  classical
  choose succ hs using h.exists_succ
  have hsucc : ∀ t ∈ A, succ t ∈ A := fun t ht => hA t ht _ (hs t).1 (hs t).2.1
  have hV : (A ×ˢ Finset.univ).image (fun s => tail vertex s) =
      (A.image fun t => vertex t 2) ∪ A.image fun t => vertex t 0 := by
    ext v
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_union,
      Prod.exists]
    constructor
    · rintro ⟨t, k, ht, rfl⟩
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      exacts [Or.inr ⟨t, ht, rfl⟩, Or.inr ⟨_, hsucc t ht, (hs t).2.1⟩, Or.inl ⟨t, ht, rfl⟩]
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      exacts [⟨t, 2, ht, rfl⟩, ⟨t, 0, ht, rfl⟩]
  have hE : (A ×ˢ Finset.univ).image (fun s => edge vertex s) =
      (A.image fun t => s(vertex t 0, vertex t 1)) ∪
        A.image fun t => s(vertex t 0, vertex t 2) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_union,
      Prod.exists]
    constructor
    · rintro ⟨t, k, ht, rfl⟩
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      exacts [Or.inl ⟨t, ht, rfl⟩,
        Or.inr ⟨_, hsucc t ht, by simp [edge, tail, head, (hs t).1, (hs t).2.1]⟩,
        Or.inr ⟨t, ht, by simp [edge, tail, head, Sym2.eq_swap]⟩]
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      exacts [⟨t, 0, ht, rfl⟩, ⟨t, 2, ht, by simp [edge, tail, head, Sym2.eq_swap]⟩]
  unfold eulerChar
  rw [hV, hE, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective A (f := fun t => s(vertex t 0, vertex t 2))]
  · push_cast; ring
  · intro t u e
    rcases Sym2.eq_iff.1 e with ⟨e₀, e₂⟩ | ⟨e₀, -⟩
    · exact h.tail_inj e₂ e₀
    · exact absurd e₀.symm (h.apex_ne u t)
  · simp only [Finset.disjoint_left, Finset.mem_image, not_exists, not_and]
    rintro _ ⟨t, -, rfl⟩ u - e
    rcases Sym2.eq_iff.1 e with ⟨-, e'⟩ | ⟨-, e'⟩
    · exact h.apex_ne_head u t e'
    · exact h.apex_ne u t e'
  · simp only [Finset.disjoint_left, Finset.mem_image, not_exists, not_and]
    rintro _ ⟨t, -, rfl⟩ u - e
    exact h.apex_ne t u e.symm

variable {n : ℕ} [NeZero n]

/-- The sides of a polygon as pairs of points. -/
noncomputable def polygonSides (P : Fin n → ℝ × ℝ) : Finset (Sym2 (ℝ × ℝ)) :=
  Finset.univ.image fun k => s(P k, P (k + 1))

/-- A polygon turns only along its sides. -/
theorem polygonTurns_eq_zero {P : Fin n → ℝ × ℝ} {p q : ℝ × ℝ} (h : s(p, q) ∉ polygonSides P) :
    polygonTurns P p q = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj : s(P j, P (j + 1)) ≠ s(p, q) := fun e =>
    h (Finset.mem_image.2 ⟨j, Finset.mem_univ _, e⟩)
  rw [if_neg fun e => hj (by rw [e.1, e.2]), if_neg fun e => hj (by rw [e.1, e.2, Sym2.eq_swap]),
    sub_zero]

/-- A polygon on different points has as many sides as corners. -/
theorem card_polygonSides {P : Fin n → ℝ × ℝ} (hP : Function.Injective P) (hn : 3 ≤ n) :
    (polygonSides P).card = n := by
  rw [polygonSides, Finset.card_image_of_injective _ fun k l e => ?_, Finset.card_univ,
    Fintype.card_fin]
  rcases Sym2.eq_iff.1 e with ⟨e', -⟩ | ⟨e₁, e₂⟩
  · exact hP e'
  · exact absurd (hP (by rwa [← hP e₁])) (fin_succ_ne hn l).2

/-- The first corners and the rims of the fans over pairs of points, between two heights. -/
theorem wallImages {ι : Type} (S : Finset ι) (a b : ι → ℝ × ℝ) (z z' : ℝ) :
    let U := S.image fun e => s(a e, b e)
    ((S ×ˢ Finset.univ).image fun x => collarFan (a x.1) (b x.1) z z' x.2 0) =
        (pairEnds U).image (fun x => (x, z)) ∪ (pairEnds U).image (fun x => (x, z')) ∧
      ((S ×ˢ Finset.univ).image fun x =>
          s(collarFan (a x.1) (b x.1) z z' x.2 0, collarFan (a x.1) (b x.1) z z' x.2 1)) =
        U.image (Sym2.map fun x => (x, z)) ∪ U.image (Sym2.map fun x => (x, z')) ∪
          (pairEnds U).image fun x => s((x, z), (x, z')) := by
  classical
  intro U
  have hmem : ∀ x, x ∈ pairEnds U ↔ ∃ e ∈ S, a e = x ∨ b e = x := fun x => by
    simp [U, mem_pairEnds, eq_comm]
  constructor
  · ext v
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_union,
      Prod.exists, hmem]
    constructor
    · rintro ⟨e, j, he, rfl⟩
      fin_cases j
      exacts [Or.inl ⟨_, _, ⟨e, he, Or.inl rfl⟩, rfl⟩, Or.inl ⟨_, _, ⟨e, he, Or.inr rfl⟩, rfl⟩,
        Or.inr ⟨_, _, ⟨e, he, Or.inr rfl⟩, rfl⟩, Or.inr ⟨_, _, ⟨e, he, Or.inl rfl⟩, rfl⟩]
    · rintro (⟨_, _, ⟨e, he, h | h⟩, rfl⟩ | ⟨_, _, ⟨e, he, h | h⟩, rfl⟩) <;> rw [← h]
      exacts [⟨e, 0, he, rfl⟩, ⟨e, 1, he, rfl⟩, ⟨e, 3, he, rfl⟩, ⟨e, 2, he, rfl⟩]
  · ext v
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_union,
      Prod.exists, hmem, U, exists_exists_and_eq_and, Sym2.map_mk]
    constructor
    · rintro ⟨e, j, he, rfl⟩
      fin_cases j
      exacts [Or.inl (Or.inl ⟨e, he, rfl⟩), Or.inr ⟨_, _, ⟨e, he, Or.inr rfl⟩, rfl⟩,
        Or.inl (Or.inr ⟨e, he, Sym2.eq_swap⟩), Or.inr ⟨_, _, ⟨e, he, Or.inl rfl⟩, Sym2.eq_swap⟩]
    · rintro ((⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | ⟨_, _, ⟨e, he, h | h⟩, rfl⟩) <;> (try rw [← h])
      exacts [⟨e, 0, he, rfl⟩, ⟨e, 2, he, Sym2.eq_swap⟩, ⟨e, 3, he, Sym2.eq_swap⟩,
        ⟨e, 1, he, rfl⟩]

variable {Γ Γ' : PlaneWeb} {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ}

open Classical in
/-- The Euler characteristic of a union of fans of a polygon step: the membrane, if it takes part,
and the graph of the pairs of ends in the middle plane. -/
theorem eulerChar_polygonFans {lab : Fin (polygonSize Γ Γ' n) → ℕ}
    (hfan : IsFanTriangulation (polygonVertex Γ Γ' P C) lab) (S : Finset (Fin Γ.numEdges))
    (S' : Finset (Fin Γ'.numEdges)) (M : Prop) [Decidable M] :
    eulerChar (polygonVertex Γ Γ' P C) ((S ×ˢ Finset.univ).image (polygonLower Γ Γ' n) ∪
        (S' ×ˢ Finset.univ).image (polygonUpper Γ Γ' n) ∪
        if M then Finset.univ.image (polygonMembrane Γ Γ') else ∅) =
      (if M then 1 else 0) + pairEuler (S.image (fun e => s(Γ.tail e, Γ.head e)) ∪
        S'.image (fun e => s(Γ'.tail e, Γ'.head e)) ∪ if M then polygonSides P else ∅) := by
  set U₀ := S.image fun e => s(Γ.tail e, Γ.head e) with hU₀
  set U₁ := S'.image fun e => s(Γ'.tail e, Γ'.head e) with hU₁
  set U₂ := if M then polygonSides P else ∅ with hU₂
  set U := U₀ ∪ U₁ ∪ U₂
  set V := polygonVertex Γ Γ' P C
  set L := (S ×ˢ Finset.univ).image (polygonLower Γ Γ' n) with hL
  set R := (S' ×ˢ Finset.univ).image (polygonUpper Γ Γ' n) with hR
  set Z := if M then Finset.univ.image (polygonMembrane Γ Γ') else ∅ with hZ
  have hclosed : ∀ t ∈ L ∪ R ∪ Z, ∀ u, V u 2 = V t 2 → u ∈ L ∪ R ∪ Z := by
    intro t ht u hu
    rcases polygon_fan_cases hu with ⟨a, x, y, rfl, rfl⟩ | ⟨a, x, y, rfl, rfl⟩ | ⟨x, y, rfl, rfl⟩
    all_goals
      simp only [Finset.mem_union, hL, hR, hZ, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, and_true] at ht ⊢
      have inj := polygonTriangle_inj (Γ := Γ) (Γ' := Γ') (n := n)
    · rcases ht with (⟨p, hp, e⟩ | ⟨p, hp, e⟩) | ht
      · obtain rfl := Sum.inl_injective (inj (a₁ := Sum.inl p) (a₂ := Sum.inl (a, y)) e)
        exact Or.inl (Or.inl ⟨(a, x), hp, rfl⟩)
      · exact absurd (inj (a₁ := Sum.inr (Sum.inl p)) (a₂ := Sum.inl (a, y)) e) (by simp)
      · split_ifs at ht
        · obtain ⟨p, -, e⟩ := Finset.mem_image.1 ht
          exact absurd (inj (a₁ := Sum.inr (Sum.inr p)) (a₂ := Sum.inl (a, y)) e) (by simp)
        · simp at ht
    · rcases ht with (⟨p, hp, e⟩ | ⟨p, hp, e⟩) | ht
      · exact absurd (inj (a₁ := Sum.inl p) (a₂ := Sum.inr (Sum.inl (a, y))) e) (by simp)
      · obtain rfl := Sum.inl_injective (Sum.inr_injective
          (inj (a₁ := Sum.inr (Sum.inl p)) (a₂ := Sum.inr (Sum.inl (a, y))) e))
        exact Or.inl (Or.inr ⟨(a, x), hp, rfl⟩)
      · split_ifs at ht
        · obtain ⟨p, -, e⟩ := Finset.mem_image.1 ht
          exact absurd (inj (a₁ := Sum.inr (Sum.inr p)) (a₂ := Sum.inr (Sum.inl (a, y))) e)
            (by simp)
        · simp at ht
    · rcases ht with (⟨p, hp, e⟩ | ⟨p, hp, e⟩) | ht
      · exact absurd (inj (a₁ := Sum.inl p) (a₂ := Sum.inr (Sum.inr y)) e) (by simp)
      · exact absurd (inj (a₁ := Sum.inr (Sum.inl p)) (a₂ := Sum.inr (Sum.inr y)) e) (by simp)
      · refine Or.inr ?_
        split_ifs at ht ⊢
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        · simp at ht
  rw [hfan.eulerChar_eq _ fun t ht u hu _ => hclosed t ht u hu]
  have hw₀ := wallImages S Γ.head Γ.tail 0 (1 / 2)
  have hw₁ := wallImages S' Γ'.tail Γ'.head 1 (1 / 2)
  have hswap : (S.image fun e => s(Γ.head e, Γ.tail e)) = U₀ := by simp only [hU₀, Sym2.eq_swap]
  simp only [hswap, ← hU₁] at hw₀ hw₁
  have hpts : (L ∪ R ∪ Z).image (fun t => V t 0) = (pairEnds U₀).image (fun x => (x, (0 : ℝ))) ∪
      ((pairEnds U).image (fun x => (x, (1 / 2 : ℝ))) ∪
        (pairEnds U₁).image fun x => (x, (1 : ℝ))) := by
    have hz : Z.image (fun t => V t 0) = (pairEnds U₂).image fun x => (x, (1 / 2 : ℝ)) := by
      rw [hZ, hU₂]
      split_ifs
      · rw [polygonSides, pairEnds_sides, Finset.image_image, Finset.image_image]
        exact Finset.image_congr fun j _ => by simp [V, Function.comp, polygonVertex_membrane]
      · simp [pairEnds]
    rw [Finset.image_union, Finset.image_union, hz, hL, hR, Finset.image_image, Finset.image_image]
    have e₀ : (fun t => V t 0) ∘ polygonLower Γ Γ' n =
        fun x => collarFan (Γ.head x.1) (Γ.tail x.1) 0 (1 / 2) x.2 0 :=
      funext fun ⟨_, _⟩ => by simp only [Function.comp, V, polygonVertex_lower]
    have e₁ : (fun t => V t 0) ∘ polygonUpper Γ Γ' n =
        fun x => collarFan (Γ'.tail x.1) (Γ'.head x.1) 1 (1 / 2) x.2 0 :=
      funext fun ⟨_, _⟩ => by simp only [Function.comp, V, polygonVertex_upper]
    rw [e₀, e₁, hw₀.1, hw₁.1]
    simp only [U, pairEnds_union, Finset.image_union]
    ac_rfl
  have hrims : (L ∪ R ∪ Z).image (fun t => s(V t 0, V t 1)) =
      U₀.image (Sym2.map fun x => (x, (0 : ℝ))) ∪ (U₁.image (Sym2.map fun x => (x, (1 : ℝ))) ∪
        (U.image (Sym2.map fun x => (x, (1 / 2 : ℝ))) ∪
          ((pairEnds U₀).image (fun x => s((x, (0 : ℝ)), (x, (1 / 2 : ℝ)))) ∪
            (pairEnds U₁).image fun x => s((x, (1 : ℝ)), (x, (1 / 2 : ℝ)))))) := by
    have hz : Z.image (fun t => s(V t 0, V t 1)) =
        U₂.image (Sym2.map fun x => (x, (1 / 2 : ℝ))) := by
      rw [hZ, hU₂]
      split_ifs
      · rw [polygonSides, Finset.image_image, Finset.image_image]
        exact Finset.image_congr fun j _ => by simp [V, Function.comp, polygonVertex_membrane]
      · simp
    rw [Finset.image_union, Finset.image_union, hz, hL, hR, Finset.image_image, Finset.image_image]
    have e₀ : (fun t => s(V t 0, V t 1)) ∘ polygonLower Γ Γ' n = fun x =>
        s(collarFan (Γ.head x.1) (Γ.tail x.1) 0 (1 / 2) x.2 0,
          collarFan (Γ.head x.1) (Γ.tail x.1) 0 (1 / 2) x.2 1) :=
      funext fun ⟨_, _⟩ => by simp only [Function.comp, V, polygonVertex_lower]
    have e₁ : (fun t => s(V t 0, V t 1)) ∘ polygonUpper Γ Γ' n = fun x =>
        s(collarFan (Γ'.tail x.1) (Γ'.head x.1) 1 (1 / 2) x.2 0,
          collarFan (Γ'.tail x.1) (Γ'.head x.1) 1 (1 / 2) x.2 1) :=
      funext fun ⟨_, _⟩ => by simp only [Function.comp, V, polygonVertex_upper]
    rw [e₀, e₁, hw₀.2, hw₁.2]
    simp only [U, Finset.image_union]
    ac_rfl
  have hcentres : ((L ∪ R ∪ Z).image fun t => V t 2).card =
      S.card + S'.card + if M then 1 else 0 := by
    let cl : Fin Γ.numEdges → (ℝ × ℝ) × ℝ := fun e =>
      ((1 / 2 : ℝ) • (Γ.head e + Γ.tail e), (0 + 1 / 2) / 2)
    let cu : Fin Γ'.numEdges → (ℝ × ℝ) × ℝ := fun e =>
      ((1 / 2 : ℝ) • (Γ'.tail e + Γ'.head e), (1 + 1 / 2) / 2)
    have hl : L.image (fun t => V t 2) = S.image cl := by
      ext v
      simp [hL, V, polygonLower_vertices, cl]
    have hu : R.image (fun t => V t 2) = S'.image cu := by
      ext v
      simp [hR, V, polygonUpper_vertices, cu]
    have hm : Z.image (fun t => V t 2) = if M then {(C, (1 / 2 : ℝ))} else ∅ := by
      rw [hZ]
      split_ifs
      · ext v
        simp [V, polygonMembrane_vertices, eq_comm]
      · simp
    have hcl : Function.Injective cl := fun a b e => middle_inj Γ (by
      have := congrArg Prod.fst e
      simp only [cl] at this
      rwa [add_comm (Γ.head a), add_comm (Γ.head b)] at this)
    have hcu : Function.Injective cu := fun a b e => middle_inj Γ' (congrArg Prod.fst e)
    rw [Finset.image_union, Finset.image_union, hl, hu, hm, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hcl,
      Finset.card_image_of_injective _ hcu]
    · split_ifs <;> simp
    · simp only [Finset.disjoint_left, Finset.mem_image, not_exists, not_and]
      rintro _ ⟨a, -, rfl⟩ b - e
      have := congrArg Prod.snd e
      norm_num [cl, cu] at this
    · simp only [Finset.disjoint_left, Finset.mem_union, Finset.mem_image]
      rintro _ (⟨a, -, rfl⟩ | ⟨a, -, rfl⟩) <;> split_ifs <;> norm_num [cl, cu]
  rw [hpts, hrims, hcentres]
  have hd : ∀ {z z' : ℝ}, z ≠ z' → ∀ (A B : Finset (ℝ × ℝ)),
      Disjoint (A.image fun x => (x, z)) (B.image fun x => (x, z')) := fun hz A B => by
    simp only [Finset.disjoint_left, Finset.mem_image, not_exists, not_and]
    rintro _ ⟨a, -, rfl⟩ b - e
    exact hz (congrArg Prod.snd e).symm
  have hlev : ∀ (z : ℝ) (e : Sym2 (ℝ × ℝ)), ∀ x ∈ Sym2.map (fun x => (x, z)) e, x.2 = z := by
    intro z e x hx
    obtain ⟨a, -, rfl⟩ := Sym2.mem_map.1 hx
    rfl
  have hd' : ∀ {z z' : ℝ}, z ≠ z' → ∀ (A B : Finset (Sym2 (ℝ × ℝ))),
      Disjoint (A.image (Sym2.map fun x => (x, z))) (B.image (Sym2.map fun x => (x, z'))) :=
      fun {z z'} hzz A B => by
    simp only [Finset.disjoint_left, Finset.mem_image, not_exists, not_and]
    rintro _ ⟨a, -, rfl⟩ b - e
    induction a using Sym2.ind with
    | h u v => exact hzz ((hlev z s(u, v) (u, z) (by simp)).symm.trans
      (hlev z' b (u, z) (by rw [e]; simp)))
  have hv : ∀ {z : ℝ}, z ≠ 1 / 2 → ∀ (w : ℝ) (A : Finset (Sym2 (ℝ × ℝ))) (B : Finset (ℝ × ℝ)),
      Disjoint (A.image (Sym2.map fun x => (x, w)))
        (B.image fun x => s((x, z), (x, (1 / 2 : ℝ)))) := fun {z} hzz w A B => by
    simp only [Finset.disjoint_left, Finset.mem_image, not_exists, not_and]
    rintro _ ⟨a, -, rfl⟩ b - e
    exact hzz ((hlev w a (b, z) (by rw [← e]; simp)).trans
      (hlev w a (b, 1 / 2) (by rw [← e]; simp)).symm)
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
        norm_num at this)]
  have hlift : ∀ z : ℝ, Function.Injective fun x : ℝ × ℝ => (x, z) := fun _ _ _ e =>
    congrArg Prod.fst e
  simp only [Finset.card_image_of_injective _ (hlift _),
    Finset.card_image_of_injective _ (Sym2.map.injective (hlift _))]
  have hup : ∀ z : ℝ, Function.Injective fun x : ℝ × ℝ => s((x, z), (x, (1 / 2 : ℝ))) :=
    fun z a b e => by
      rcases Sym2.eq_iff.1 e with ⟨e', -⟩ | ⟨e', -⟩ <;> exact congrArg Prod.fst e'
  rw [Finset.card_image_of_injective _ (hup 0), Finset.card_image_of_injective _ (hup 1),
    show U₀.card = S.card from Finset.card_image_of_injective _ fun a b e => Γ.eq_of_ends e,
    show U₁.card = S'.card from Finset.card_image_of_injective _ fun a b e => Γ'.eq_of_ends e,
    pairEuler]
  split_ifs <;> push_cast <;> ring

omit [NeZero n] in
open Classical in
/-- The triangles that separate two pigments: whole fans. -/
theorem filter_polygonPigments {N : ℕ} (γ : Fin Γ.numEdges → Finset (Fin N))
    (γ' : Fin Γ'.numEdges → Finset (Fin N)) (S : Finset (Fin N)) (i j : Fin N) :
    (Finset.univ.filter fun t => ¬ (i ∈ polygonPigments γ γ' S n t ↔
        j ∈ polygonPigments γ γ' S n t)) =
      ((Finset.univ.filter fun e => ¬ (i ∈ γ e ↔ j ∈ γ e)) ×ˢ Finset.univ).image
          (polygonLower Γ Γ' n) ∪
        ((Finset.univ.filter fun e => ¬ (i ∈ γ' e ↔ j ∈ γ' e)) ×ˢ Finset.univ).image
          (polygonUpper Γ Γ' n) ∪
        if ¬ (i ∈ S ↔ j ∈ S) then Finset.univ.image (polygonMembrane Γ Γ') else ∅ := by
  have inj := polygonTriangle_inj (Γ := Γ) (Γ' := Γ') (n := n)
  ext t
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
    Finset.mem_univ, true_and, and_true, Prod.exists]
  rcases polygonTriangle_cases Γ Γ' t with ⟨⟨e, k⟩, rfl⟩ | ⟨⟨e, k⟩, rfl⟩ | ⟨k, rfl⟩
  · rw [polygonPigments_lower]
    refine ⟨fun hb => Or.inl (Or.inl ⟨e, k, hb, rfl⟩), ?_⟩
    rintro ((⟨a, b, hb, he⟩ | ⟨a, b, -, he⟩) | hm)
    · obtain ⟨rfl, -⟩ := Prod.ext_iff.1 (Sum.inl_injective
        (inj (a₁ := Sum.inl (a, b)) (a₂ := Sum.inl (e, k)) he))
      exact hb
    · exact absurd (inj (a₁ := Sum.inr (Sum.inl (a, b))) (a₂ := Sum.inl (e, k)) he) (by simp)
    · split_ifs at hm
      · simp at hm
      · obtain ⟨p, -, he⟩ := Finset.mem_image.1 hm
        exact absurd (inj (a₁ := Sum.inr (Sum.inr p)) (a₂ := Sum.inl (e, k)) he) (by simp)
  · rw [polygonPigments_upper]
    refine ⟨fun hb => Or.inl (Or.inr ⟨e, k, hb, rfl⟩), ?_⟩
    rintro ((⟨a, b, -, he⟩ | ⟨a, b, hb, he⟩) | hm)
    · exact absurd (inj (a₁ := Sum.inl (a, b)) (a₂ := Sum.inr (Sum.inl (e, k))) he) (by simp)
    · obtain ⟨rfl, -⟩ := Prod.ext_iff.1 (Sum.inl_injective (Sum.inr_injective
        (inj (a₁ := Sum.inr (Sum.inl (a, b))) (a₂ := Sum.inr (Sum.inl (e, k))) he)))
      exact hb
    · split_ifs at hm
      · simp at hm
      · obtain ⟨p, -, he⟩ := Finset.mem_image.1 hm
        exact absurd (inj (a₁ := Sum.inr (Sum.inr p)) (a₂ := Sum.inr (Sum.inl (e, k))) he)
          (by simp)
  · rw [polygonPigments_membrane]
    refine ⟨fun hb => Or.inr (by rw [if_pos hb]; simp), ?_⟩
    rintro ((⟨a, b, -, he⟩ | ⟨a, b, -, he⟩) | hm)
    · exact absurd (inj (a₁ := Sum.inl (a, b)) (a₂ := Sum.inr (Sum.inr k)) he) (by simp)
    · exact absurd (inj (a₁ := Sum.inr (Sum.inl (a, b))) (a₂ := Sum.inr (Sum.inr k)) he)
        (by simp)
    · by_contra hb
      rw [if_neg (not_not.2 hb)] at hm
      simp at hm

open Classical in
/-- Pairs of Euler characteristic zero with the sides of a cycle. -/
theorem pairEuler_union_sides (hP : Function.Injective P) (hn : 3 ≤ n)
    {E : Finset (Sym2 (ℝ × ℝ))} (hE : pairEuler E = 0) :
    pairEuler (E ∪ polygonSides P) = ((E ∩ polygonSides P).card : ℤ) -
      (Finset.univ.filter fun k => P k ∈ pairEnds E).card := by
  have hV := Finset.card_union_add_card_inter (pairEnds E) (Finset.univ.image P)
  have hE' := Finset.card_union_add_card_inter E (polygonSides P)
  have hk : (pairEnds E ∩ Finset.univ.image P).card =
      (Finset.univ.filter fun k => P k ∈ pairEnds E).card := by
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.filter_image,
      Finset.card_image_of_injective _ hP]
  rw [hk, Finset.card_image_of_injective _ hP, Finset.card_univ, Fintype.card_fin] at hV
  rw [card_polygonSides hP hn] at hE'
  unfold pairEuler at hE ⊢
  rw [pairEnds_union, polygonSides, pairEnds_sides]
  rw [polygonSides] at hE'
  omega

open Classical in
/-- **The triangles that part two pigments in a step round a polygon.** -/
theorem eulerChar_pigmentStep {N : ℕ} {lab : Fin (polygonSize Γ Γ' n) → ℕ}
    (hfan : IsFanTriangulation (polygonVertex Γ Γ' P C) lab) (hP : Function.Injective P)
    (hn : 3 ≤ n) {γ : Fin Γ.numEdges → Finset (Fin N)} {γ' : Fin Γ'.numEdges → Finset (Fin N)}
    {S : Finset (Fin N)} (hγ : Γ.IsColouring γ) (hstep : IsPigmentStep γ γ' S P) (i j : Fin N) :
    eulerChar (polygonVertex Γ Γ' P C) (Finset.univ.filter fun t =>
        ¬ (i ∈ polygonPigments γ γ' S n t ↔ j ∈ polygonPigments γ γ' S n t)) =
      if (i ∈ S ↔ j ∈ S) then 0 else
        1 + ((Γ.bichromePairs γ i j ∩ polygonSides P).card : ℤ) -
          (Finset.univ.filter fun k => P k ∈ pairEnds (Γ.bichromePairs γ i j)).card := by
  rw [filter_polygonPigments γ γ' S i j, eulerChar_polygonFans hfan _ _ _]
  change _ + pairEuler (Γ.bichromePairs γ i j ∪ Γ'.bichromePairs γ' i j ∪ _) = _
  set E := Γ.bichromePairs γ i j with hE
  have hcurve : pairEuler E = 0 := PlaneWeb.pairEuler_bichromePairs hγ i j
  by_cases hM : (i ∈ S ↔ j ∈ S)
  · have hsame : Γ'.bichromePairs γ' i j = E := by
      ext x
      induction x using Sym2.ind with
      | h p q =>
        rw [hE, PlaneWeb.mem_bichromePairs, PlaneWeb.mem_bichromePairs, hstep i, hstep j]
        simp [hM]
    simp [hM, hsame, hcurve]
  · have hsub : Γ'.bichromePairs γ' i j ⊆ E ∪ polygonSides P := by
      intro x hx
      induction x using Sym2.ind with
      | h p q =>
        rw [Finset.mem_union, or_iff_not_imp_right]
        intro hside
        rw [PlaneWeb.mem_bichromePairs, hstep i, hstep j, polygonTurns_eq_zero hside] at hx
        rw [hE, PlaneWeb.mem_bichromePairs]
        simpa using hx
    rw [if_neg hM, if_pos hM, if_pos hM]
    rw [show E ∪ Γ'.bichromePairs γ' i j ∪ polygonSides P = E ∪ polygonSides P by
      rw [Finset.union_right_comm]; exact Finset.union_eq_left.2 hsub]
    rw [pairEuler_union_sides hP hn hcurve]
    ring

namespace IsPolygonStep

variable {m N : ℕ} (h : IsPolygonStep Γ Γ' m P C) (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ)

open Classical in
/-- **The bichrome surfaces of a polygon step.** -/
theorem eulerChar_bichrome (c : Colouring N h.foam) (i j : Fin N) :
    eulerChar (FoamBetween.polygonStep h D).vertex (c.bichrome i j) =
      if (i ∈ c.1 h.membraneFacet ↔ j ∈ c.1 h.membraneFacet) then 0 else
        1 + ((Γ.bichromePairs ((FoamBetween.polygonStep h D).bottomPigments c) i j ∩
            polygonSides P).card : ℤ) -
          (Finset.univ.filter fun k => P k ∈ pairEnds
            (Γ.bichromePairs ((FoamBetween.polygonStep h D).bottomPigments c) i j)).card := by
  show eulerChar (polygonVertex Γ Γ' P C) (c.bichrome i j) = _
  rw [show c.bichrome i j = _ from congrArg (fun π : Fin (polygonSize Γ Γ' n) → Finset (Fin N) =>
      Finset.univ.filter fun t => ¬ (i ∈ π t ↔ j ∈ π t)) (h.pigments_eq D c)]
  exact eulerChar_pigmentStep h.toFlowStep.isFanTriangulation h.toFlowStep.injective
    h.toFlowStep.three_le ((FoamBetween.polygonStep h D).isColouring_bottomPigments c)
    (h.isPigmentStep D c) i j

end IsPolygonStep

end GlFoam
