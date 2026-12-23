import Canon.Lemmas.InfinityCat.CartesianFactor
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase

/-!
# Detecting Cartesian edges by restriction

Let edges into a fixed object of the base be given whose Cartesian lifts detect invertible edges of
a fibre.  Then they also detect Cartesian edges.

## Main results

* `InfinityCat.isCartesianEdge_of_detecting`
-/

universe u

open CategoryTheory SSet Simplicial
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

/-- **Cartesian edges are detected by restriction**, along a family of edges `i` of the base, if
invertible edges of the fibre are: an edge `g` is Cartesian if every `i w` has a Cartesian lift
whose composite with `g` is Cartesian. -/
theorem isCartesianEdge_of_detecting {X S : SSet.{u}} [Quasicategory S] {q : X ⟶ S}
    (hq : InnerFibration q)
    (hl : ∀ (y : X _⦋0⦌) (f : S _⦋1⦌), S.δ 0 f = q.app _ y →
      ∃ e : X _⦋1⦌, X.δ 0 e = y ∧ q.app _ e = f ∧ SSet.IsCartesianEdge q e)
    {I : Type*} (i : I → S _⦋1⦌) {g : X _⦋1⦌}
    (hdet : ∀ c : X _⦋1⦌, X.δ 1 c = X.δ 1 g → q.app _ c = S.σ 0 (q.app _ (X.δ 1 g)) →
      (∀ w, ∃ t : X _⦋2⦌, X.δ 0 t = c ∧ q.app _ (X.δ 2 t) = i w ∧
        SSet.IsCartesianEdge q (X.δ 2 t) ∧ SSet.IsCartesianEdge q (X.δ 1 t)) →
          IsInvertibleEdge (Edge.mk' c))
    (h : ∀ w, ∃ t : X _⦋2⦌, X.δ 0 t = g ∧ q.app _ (X.δ 2 t) = i w ∧
      SSet.IsCartesianEdge q (X.δ 2 t) ∧ SSet.IsCartesianEdge q (X.δ 1 t)) :
    SSet.IsCartesianEdge q g := by
  have := hq
  have : Quasicategory X := quasicategory_of_innerFibration q
  -- the factorisation through a Cartesian edge
  obtain ⟨e, he₀, he, hec⟩ := hl (X.δ 0 g) (q.app _ g) (δ_naturality_apply q 0 g).symm
  obtain ⟨T, hT₀, hT₁, hT⟩ := IsCartesianEdge.exists_two_simplex hec g he₀.symm
    (S.σ 0 (q.app _ g)) ((S.δ_comp_σ_self_apply 0 _).trans he.symm) (S.δ_comp_σ_succ_apply 0 _)
  let C : Edge (X.δ 1 g) (X.δ 0 (X.δ 2 T)) := Edge.mk (X.δ 2 T)
    ((X.δ_comp_δ_apply (i := 1) (j := 1) le_rfl T).trans (congrArg _ hT₁)) rfl
  let E : Edge (X.δ 0 (X.δ 2 T)) (X.δ 0 g) := Edge.mk e
    ((congrArg _ hT₀.symm).trans (X.δ_comp_δ_apply (i := 0) (j := 1) (by decide) T).symm) he₀
  have hCE := (TwoCells.nonempty_compStruct_iff C E (Edge.mk' g)).1
    ⟨Edge.CompStruct.mk T rfl hT₀ hT₁⟩
  have hC : IsInvertibleEdge (Edge.mk' (X.δ 2 T)) := by
    refine hdet _ C.src_eq ?_ fun w => ?_
    · rw [δ_naturality_apply, hT, δ_naturality_apply]
      exact S.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) _
    obtain ⟨t, ht₀, hti, ht₂, ht₁⟩ := h w
    let K : Edge (X.δ 1 (X.δ 2 t)) (X.δ 1 g) := Edge.mk (X.δ 2 t) rfl
      ((X.δ_comp_δ_apply (i := 0) (j := 1) (by decide) t).trans (congrArg _ ht₀))
    let L : Edge (X.δ 1 (X.δ 2 t)) (X.δ 0 g) := Edge.mk (X.δ 1 t)
      (X.δ_comp_δ_apply (i := 1) (j := 1) le_rfl t).symm
      ((X.δ_comp_δ_self_apply (i := 0) t).symm.trans (congrArg _ ht₀))
    have hL := (TwoCells.nonempty_compStruct_iff K (Edge.mk' g) L).1
      ⟨Edge.CompStruct.mk t rfl ht₀ rfl⟩
    obtain ⟨m, hm⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk K.toTruncated ≫
      HomotopyCategory.homMk C.toTruncated)
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff K C m).2 hm.symm
    obtain ⟨v⟩ := (TwoCells.nonempty_compStruct_iff m E L).2 (by
      rw [hm, Category.assoc, hCE, hL])
    refine ⟨s.simplex, s.d₀, (congrArg (q.app _) s.d₂).trans hti, s.d₂.symm ▸ ht₂, ?_⟩
    rw [s.d₁, ← v.d₂]
    exact IsCartesianEdge.first_of_triangle hq v.simplex (v.d₀.symm ▸ hec) (v.d₁.symm ▸ ht₁)
  rw [← hT₁]
  exact IsCartesianEdge.long_of_triangle hq T (hT₀.symm ▸ hec)
    (isCartesianEdge_of_isInvertibleEdge hq (Edge.mk' (X.δ 2 T)) hC)

end InfinityCat
