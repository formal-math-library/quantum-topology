import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial

/-!
# Maps on parts of cylinders

Maps `Δ[1] ⊗ A ⟶ X` and `Δ[1] ⊗ B ⟶ X` that agree on the intersection glue to the union, two maps
give a map on the cylinder of the two ends of a cylinder, and a simplex of the product with the
interval outside the two ends starts at `0` and ends at `1`.

## Main results

* `InfinityCat.exists_cylinder_sup`, `InfinityCat.exists_cylinder_ends`.
* `InfinityCat.endsSub`: the two ends of `Δ[1] ⊗ T`.
* `InfinityCat.contractLast`: the contraction of a simplex to its last vertex.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {T X : SSet.{u}}

/-- Maps on the cylinders of two simplicial subsets that agree on the intersection glue to the
cylinder of the union. -/
theorem exists_cylinder_sup {A B : T.Subcomplex} (f : Δ[1] ⊗ (A : SSet.{u}) ⟶ X)
    (g : Δ[1] ⊗ (B : SSet.{u}) ⟶ X)
    (h : ∀ d (s : (Δ[1] : SSet.{u}).obj d) (x : T.obj d) (ha : x ∈ A.obj d) (hb : x ∈ B.obj d),
      f.app d (s, ⟨x, ha⟩) = g.app d (s, ⟨x, hb⟩)) :
    ∃ k : Δ[1] ⊗ ((A ⊔ B : T.Subcomplex) : SSet.{u}) ⟶ X,
      (∀ d (s : (Δ[1] : SSet.{u}).obj d) (x : T.obj d) (ha : x ∈ A.obj d),
        k.app d (s, ⟨x, Or.inl ha⟩) = f.app d (s, ⟨x, ha⟩)) ∧
      ∀ d (s : (Δ[1] : SSet.{u}).obj d) (x : T.obj d) (hb : x ∈ B.obj d),
        k.app d (s, ⟨x, Or.inr hb⟩) = g.app d (s, ⟨x, hb⟩) := by
  classical
  let val : ∀ d, (Δ[1] ⊗ ((A ⊔ B : T.Subcomplex) : SSet.{u}) : SSet.{u}).obj d → X.obj d :=
    fun d q => if ha : q.2.1 ∈ A.obj d then f.app d (q.1, ⟨q.2.1, ha⟩)
      else g.app d (q.1, ⟨q.2.1, q.2.2.resolve_left ha⟩)
  have h₁ : ∀ d s x (ha : x ∈ A.obj d), val d (s, ⟨x, Or.inl ha⟩) = f.app d (s, ⟨x, ha⟩) :=
    fun d s x ha => dif_pos ha
  have h₂ : ∀ d s x (hb : x ∈ B.obj d), val d (s, ⟨x, Or.inr hb⟩) = g.app d (s, ⟨x, hb⟩) :=
    fun d s x hb => by
      by_cases ha : x ∈ A.obj d
      · exact (dif_pos ha).trans (h d s x ha hb)
      · exact dif_neg ha
  refine ⟨{ app := fun d => ↾(val d), naturality := fun d d' φ => ?_ }, h₁, h₂⟩
  ext ⟨s, ⟨x, ha | hb⟩⟩
  · change val d' ((Δ[1] : SSet.{u}).map φ s, ⟨T.map φ x, Or.inl (A.map φ ha)⟩) =
      X.map φ (val d (s, ⟨x, Or.inl ha⟩))
    rw [h₁, h₁]
    exact NatTrans.naturality_apply f φ
      (show (Δ[1] ⊗ (A : SSet.{u}) : SSet.{u}).obj d from (s, ⟨x, ha⟩))
  · change val d' ((Δ[1] : SSet.{u}).map φ s, ⟨T.map φ x, Or.inr (B.map φ hb)⟩) =
      X.map φ (val d (s, ⟨x, Or.inr hb⟩))
    rw [h₂, h₂]
    exact NatTrans.naturality_apply g φ
      (show (Δ[1] ⊗ (B : SSet.{u}) : SSet.{u}).obj d from (s, ⟨x, hb⟩))

/-- The two ends of the cylinder on `T`. -/
noncomputable def endsSub (T : SSet.{u}) : (Δ[1] ⊗ T : SSet.{u}).Subcomplex :=
  (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).preimage (fst _ _)

/-- A simplex of the ends lies at one of the ends. -/
theorem exists_eq_of_mem_endsSub {d : SimplexCategoryᵒᵖ} {x : (Δ[1] ⊗ T : SSet.{u}).obj d}
    (hx : x ∈ (endsSub T).obj d) : ∃ i, x.1 = endSimplex d i :=
  exists_eq_endSimplex_of_mem_boundary hx

/-- The simplices at an end of the cylinder lie in the ends. -/
theorem endSimplex_mem_endsSub {d : SimplexCategoryᵒᵖ} (i : Fin 2) (x : T.obj d) :
    ((endSimplex d i, x) : (Δ[1] ⊗ T : SSet.{u}).obj d) ∈ (endsSub T).obj d :=
  (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _
    (show stdSimplex.obj₀Equiv.symm i ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) by
      simp [boundary_obj_eq_univ])

/-- A vertex of the cylinder lies in the ends. -/
theorem vertex_mem_endsSub (x : (Δ[1] ⊗ T : SSet.{u}) _⦋0⦌) : x ∈ (endsSub T).obj (op ⦋0⦌) := by
  change x.1 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌)
  simp [boundary_obj_eq_univ]

/-- A simplex outside the ends starts at `0` and ends at `1`. -/
theorem ends_of_notMem_endsSub {n : ℕ} {x : (Δ[1] ⊗ T : SSet.{u}) _⦋n⦌}
    (hx : x ∉ (endsSub T).obj (op ⦋n⦌)) :
    stdSimplex.asOrderHom x.1 0 = 0 ∧ stdSimplex.asOrderHom x.1 (Fin.last n) = 1 := by
  have hs : Function.Surjective (stdSimplex.asOrderHom x.1) := not_not.1 hx
  obtain ⟨a, ha⟩ := hs 0
  obtain ⟨b, hb⟩ := hs 1
  refine ⟨le_antisymm (((stdSimplex.asOrderHom x.1).monotone (Fin.zero_le a)).trans ha.le)
    (Fin.zero_le _), le_antisymm (Fin.le_last _) ?_⟩
  exact hb.symm.le.trans ((stdSimplex.asOrderHom x.1).monotone (Fin.le_last b))

/-- A map on the cylinder of the two ends given by a map at each end. -/
theorem exists_cylinder_ends (g₀ g₁ : Δ[1] ⊗ T ⟶ X) :
    ∃ k : Δ[1] ⊗ (endsSub T : SSet.{u}) ⟶ X,
      (∀ d (s : (Δ[1] : SSet.{u}).obj d) (x : T.obj d)
        (h : ((endSimplex d 0, x) : (Δ[1] ⊗ T : SSet.{u}).obj d) ∈ (endsSub T).obj d),
        k.app d (s, ⟨(endSimplex d 0, x), h⟩) = g₀.app d (s, x)) ∧
      ∀ d (s : (Δ[1] : SSet.{u}).obj d) (x : T.obj d)
        (h : ((endSimplex d 1, x) : (Δ[1] ⊗ T : SSet.{u}).obj d) ∈ (endsSub T).obj d),
        k.app d (s, ⟨(endSimplex d 1, x), h⟩) = g₁.app d (s, x) := by
  classical
  let val : ∀ d, (Δ[1] ⊗ (endsSub T : SSet.{u}) : SSet.{u}).obj d → X.obj d :=
    fun d q => if q.2.1.1 = endSimplex d 0 then g₀.app d (q.1, q.2.1.2)
      else g₁.app d (q.1, q.2.1.2)
  refine ⟨{ app := fun d => ↾(val d), naturality := fun d d' φ => ?_ },
    fun d s x h => if_pos rfl, fun d s x h => if_neg fun e => endSimplex_zero_ne_one _ e.symm⟩
  ext ⟨s, ⟨⟨t, x⟩, hq⟩⟩
  obtain ⟨i, rfl⟩ : ∃ i, t = endSimplex d i := exists_eq_of_mem_endsSub hq
  change (if (Δ[1] : SSet.{u}).map φ (endSimplex d i) = endSimplex d' 0 then _ else _) =
    X.map φ (if endSimplex d i = endSimplex d 0 then _ else _)
  rw [map_endSimplex]
  obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
  · rw [if_pos rfl, if_pos rfl]
    exact NatTrans.naturality_apply g₀ φ (show (Δ[1] ⊗ T : SSet.{u}).obj d from (s, x))
  · rw [if_neg fun e => endSimplex_zero_ne_one _ e.symm,
      if_neg fun e => endSimplex_zero_ne_one _ e.symm]
    exact NatTrans.naturality_apply g₁ φ (show (Δ[1] ⊗ T : SSet.{u}).obj d from (s, x))

/-- The contraction of `Δ[n]` to its last vertex: the identity at the time `0`, constant at the
time `1`. -/
def contractLast (n : ℕ) : Δ[1] ⊗ (Δ[n] : SSet.{u}) ⟶ Δ[n] where
  app d := ↾fun q => stdSimplex.objMk
    ⟨fun l => if stdSimplex.asOrderHom q.1 l = 0 then stdSimplex.asOrderHom q.2 l
      else Fin.last n, fun i j hij => by
        have h₁ := (stdSimplex.asOrderHom q.1).monotone hij
        have h₂ := (stdSimplex.asOrderHom q.2).monotone hij
        dsimp only
        split_ifs with hi hj hj
        · exact h₂
        · exact Fin.le_last _
        · rw [hj] at h₁
          exact absurd (le_antisymm h₁ (Fin.zero_le _)) hi
        · exact le_rfl⟩
  naturality _ _ _ := rfl

/-- The contraction is the identity at the time `0`. -/
theorem contractLast_zero {n : ℕ} (d : SimplexCategoryᵒᵖ) (x : (Δ[n] : SSet.{u}).obj d) :
    (contractLast n).app d (endSimplex d 0, x) = x :=
  stdSimplex.ext _ _ fun l => (if_pos rfl :
    (if stdSimplex.asOrderHom (endSimplex.{u} d 0) l = 0 then stdSimplex.asOrderHom x l
      else Fin.last n) = stdSimplex.asOrderHom x l)

/-- The contraction is constant at the last vertex at the time `1`. -/
theorem contractLast_one {n : ℕ} (d : SimplexCategoryᵒᵖ) (x : (Δ[n] : SSet.{u}).obj d) :
    (contractLast n).app d (endSimplex d 1, x) = (Δ[n] : SSet.{u}).map
      (SimplexCategory.const d.unop ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm (Fin.last n)) :=
  stdSimplex.ext _ _ fun l => (if_neg (by decide : (1 : Fin 2) ≠ 0) :
    (if stdSimplex.asOrderHom (endSimplex.{u} d 1) l = 0 then stdSimplex.asOrderHom x l
      else Fin.last n) = Fin.last n)

/-- The contraction fixes the last vertex at all times. -/
theorem contractLast_last {n : ℕ} (d : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj d) :
    (contractLast n).app d (s, (Δ[n] : SSet.{u}).map
      (SimplexCategory.const d.unop ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm (Fin.last n))) =
    (Δ[n] : SSet.{u}).map
      (SimplexCategory.const d.unop ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm (Fin.last n)) :=
  stdSimplex.ext _ _ fun l =>
    (ite_self (Fin.last n) : (if stdSimplex.asOrderHom s l = 0 then Fin.last n
      else Fin.last n) = Fin.last n)

end InfinityCat
