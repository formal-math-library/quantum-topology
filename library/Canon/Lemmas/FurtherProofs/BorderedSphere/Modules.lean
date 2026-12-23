/-
Type A modules over the algebra of a circle without points.
-/
import Canon.Lemmas.BorderedFloer.ModuleCategory.Invertible
import Canon.Lemmas.BorderedFloer.SphereDiagram

/-!
# Modules over the field with two elements

The algebra of a pointed matched circle without points is the field with two elements, so an A∞
module over it is a chain complex.  Homotopy equivalent complexes are homotopy equivalent modules.

## Main results

* `FurtherProofs.BorderedSphere.isHomotopyEquivalent_of_complexes`: equivalent complexes.
-/

open BorderedFloer BorderedFloer.AInfinityModule BorderedFloer.DiagramModels FurtherNotions

noncomputable section

namespace FurtherProofs.BorderedSphere

variable {Z : PointedMatchedCircle 0} {M M' M'' : AInfinityModule (borderedDGA Z)}

/-- The algebra has two elements. -/
theorem eq_zero_or_eq_one (a : MatchedAlgebra Z) : a = 0 ∨ a = 1 := by
  have key : ∀ b : MatchedAlgebra Z, a.toStrands noStrand = b.toStrands noStrand → a = b :=
    fun b h => MatchedAlgebra.toStrands_injective (funext fun s => by
      rwa [Subsingleton.elim s noStrand])
  have h1 : (1 : MatchedAlgebra Z).toStrands noStrand = 1 := by
    rw [MatchedAlgebra.one_apply, if_pos]
    exact ⟨⟨fun i => i.elim0, fun i => i.elim0⟩, Subsingleton.elim _ _⟩
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (a.toStrands noStrand) with h | h
  · exact .inl (key 0 h)
  · exact .inr (key 1 (h.trans h1.symm))

/-- Families that are additive in each input vanish on lists with a zero. -/
theorem apply_eq_zero_of_mem {A : Type*} [Ring A] {G G' : Type*} {f : List A → G → G' →₀ ZMod 2}
    (hf : ∀ pre a b post, f (pre ++ (a + b) :: post) = f (pre ++ a :: post) + f (pre ++ b :: post))
    {as : List A} (h : 0 ∈ as) : f as = 0 := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem h
  have h' := hf pre 0 0 post
  rw [add_zero] at h'
  exact left_eq_add.1 h'

open Classical in
/-- The operations with inputs are scalars. -/
theorem op_cons (M : AInfinityModule (borderedDGA Z)) (a : MatchedAlgebra Z)
    (as : List (MatchedAlgebra Z)) : M.op (a :: as) = if a :: as = [1] then rowOne else 0 := by
  split_ifs with h
  · rw [h, M.op_one_eq]
  by_cases h0 : (0 : MatchedAlgebra Z) ∈ a :: as
  · exact apply_eq_zero_of_mem M.balanced.add h0
  have h1 : ∀ b ∈ a :: as, b = 1 := fun b hb =>
    (eq_zero_or_eq_one b).resolve_left fun e => h0 (e ▸ hb)
  refine M.op_one_mem _ ?_ (h1 a List.mem_cons_self ▸ List.mem_cons_self)
  rcases as with _ | ⟨b, as⟩
  · exact absurd (by rw [h1 a List.mem_cons_self]) h
  · simp

/-- A map as a family without inputs is balanced. -/
theorem isBalanced_nilFamily_noPoints {G G' : Type*} {p : G → Finset (Fin (2 * 0))}
    {q : G' → Finset (Fin (2 * 0))} (F : G → G' →₀ ZMod 2) :
    IsBalanced (borderedDGA Z) p q (nilFamily F) :=
  isBalanced_nilFamily fun _ _ _ => Subsingleton.elim _ _

/-- Such a family vanishes on the unit. -/
theorem vanishesOnOne_nilFamily {G G' : Type*} (F : G → G' →₀ ZMod 2) :
    VanishesOnOne (nilFamily (A := MatchedAlgebra Z) F) := fun as h =>
  nilFamily_of_ne_nil F as (List.ne_nil_of_mem h)

/-- The composites are those of the maps. -/
theorem composite_nilFamily (F : M.Gen → M'.Gen →₀ ZMod 2) (G : M'.Gen → M''.Gen →₀ ZMod 2) :
    composite (nilFamily F) (nilFamily G) = nilFamily (rowMul F G) := by
  funext as
  rw [composite, splitSum_eq_nil_mul _ _ (nilFamily_of_ne_nil F)]
  cases as
  · rfl
  · exact rowMul_zero _

/-- The boundary is that of the complexes. -/
theorem boundary_nilFamily_noPoints (F : M.Gen → M'.Gen →₀ ZMod 2) :
    boundary M M' (nilFamily F) =
      nilFamily (rowMul F (M'.op []) + rowMul (M.op []) F) := by
  classical
  funext as
  rw [boundary, algebraTerms_eq_zero _ (nilFamily_of_ne_nil F), add_zero,
    splitSum_eq_nil_mul _ _ (nilFamily_of_ne_nil F),
    splitSum_eq_mul_nil _ _ (nilFamily_of_ne_nil F)]
  cases as with
  | nil => rfl
  | cons a as =>
    rw [op_cons, op_cons]
    split_ifs
    · exact (congrArg₂ _ (rowMul_rowOne F) (rowOne_rowMul F)).trans (matrix_add_self F)
    · exact (congrArg₂ _ (rowMul_zero F) (zero_rowMul F)).trans (add_zero 0)

/-- The identity is such a family. -/
theorem identity_eq_nilFamily (M : AInfinityModule (borderedDGA Z)) :
    identity M = nilFamily rowOne := by
  funext as
  cases as <;> rfl

/-- Homotopy equivalent complexes give homotopy equivalent modules. -/
theorem isHomotopyEquivalent_of_rows {F : M.Gen → M'.Gen →₀ ZMod 2}
    {G : M'.Gen → M.Gen →₀ ZMod 2} {h : M.Gen → M.Gen →₀ ZMod 2}
    {h' : M'.Gen → M'.Gen →₀ ZMod 2} (hF : rowMul F (M'.op []) = rowMul (M.op []) F)
    (hG : rowMul G (M.op []) = rowMul (M'.op []) G)
    (hh : rowMul F G = rowOne + (rowMul h (M.op []) + rowMul (M.op []) h))
    (hh' : rowMul G F = rowOne + (rowMul h' (M'.op []) + rowMul (M'.op []) h')) :
    M.IsHomotopyEquivalent M' := by
  have hzero : ∀ {G G' : Type} (as : List (MatchedAlgebra Z)),
      nilFamily (0 : G → G' →₀ ZMod 2) as = 0 := fun as => by cases as <;> rfl
  refine ⟨nilFamily F, nilFamily G,
    ⟨isBalanced_nilFamily_noPoints F, vanishesOnOne_nilFamily F, fun as => ?_⟩,
    ⟨isBalanced_nilFamily_noPoints G, vanishesOnOne_nilFamily G, fun as => ?_⟩,
    ⟨nilFamily h, isBalanced_nilFamily_noPoints h, vanishesOnOne_nilFamily h, fun as => ?_⟩,
    nilFamily h', isBalanced_nilFamily_noPoints h', vanishesOnOne_nilFamily h', fun as => ?_⟩
  · rw [boundary_nilFamily_noPoints, hF, matrix_add_self, hzero]
  · rw [boundary_nilFamily_noPoints, hG, matrix_add_self, hzero]
  · rw [boundary_nilFamily_noPoints, composite_nilFamily, identity_eq_nilFamily, hh]
    cases as
    · exact add_sub_cancel_left _ _
    · exact sub_zero _
  · rw [boundary_nilFamily_noPoints, composite_nilFamily, identity_eq_nilFamily, hh']
    cases as
    · exact add_sub_cancel_left _ _
    · exact sub_zero _

section Rows

variable {G G' G'' H H' H'' : Type*}

/-- The values of a linear map on the generators, renamed along two bijections. -/
def linearRows (e : G ≃ H) (e' : G' ≃ H') (f : (G →₀ ZMod 2) →ₗ[ZMod 2] G' →₀ ZMod 2) (x : H) :
    H' →₀ ZMod 2 :=
  (f (Finsupp.single (e.symm x) 1)).mapDomain e'

/-- Composition of linear maps is the product of their values. -/
theorem rowMul_linearRows (e : G ≃ H) (e' : G' ≃ H') (e'' : G'' ≃ H'')
    (f : (G →₀ ZMod 2) →ₗ[ZMod 2] G' →₀ ZMod 2) (g : (G' →₀ ZMod 2) →ₗ[ZMod 2] G'' →₀ ZMod 2) :
    rowMul (linearRows e e' f) (linearRows e' e'' g) = linearRows e e'' (g ∘ₗ f) := by
  have h : Finsupp.linearCombination (ZMod 2) (linearRows e' e'' g) ∘ₗ
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) e' = Finsupp.lmapDomain (ZMod 2) (ZMod 2) e'' ∘ₗ g := by
    ext1 y
    ext1
    simp [linearRows]
  exact funext fun x => LinearMap.congr_fun h _

/-- The values of a sum. -/
theorem linearRows_add (e : G ≃ H) (e' : G' ≃ H')
    (f g : (G →₀ ZMod 2) →ₗ[ZMod 2] G' →₀ ZMod 2) :
    linearRows e e' (f + g) = linearRows e e' f + linearRows e e' g :=
  funext fun _ => Finsupp.mapDomain_add

/-- The values of the identity. -/
theorem linearRows_id (e : G ≃ H) : linearRows e e LinearMap.id = rowOne :=
  funext fun x => by simp [linearRows, rowOne]

end Rows

/-- **Homotopy equivalent complexes** on the generators give homotopy equivalent modules. -/
theorem isHomotopyEquivalent_of_complexes {G G' : Type*} {d : (G →₀ ZMod 2) →ₗ[ZMod 2] G →₀ ZMod 2}
    {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] G' →₀ ZMod 2} (hd : IsChainHomotopyEquivalent d d')
    (e : G ≃ M.Gen) (e' : G' ≃ M'.Gen)
    (he : ∀ x y, M.op [] (e x) (e y) = d (Finsupp.single x 1) y)
    (he' : ∀ x y, M'.op [] (e' x) (e' y) = d' (Finsupp.single x 1) y) :
    M.IsHomotopyEquivalent M' := by
  obtain ⟨f, g, h, k, hf, hg, hgf, hfg⟩ := hd
  have hop : M.op [] = linearRows e e d := by
    ext x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [he, linearRows, Finsupp.mapDomain_apply e.injective, e.symm_apply_apply]
  have hop' : M'.op [] = linearRows e' e' d' := by
    ext x y
    obtain ⟨x, rfl⟩ := e'.surjective x
    obtain ⟨y, rfl⟩ := e'.surjective y
    rw [he', linearRows, Finsupp.mapDomain_apply e'.injective, e'.symm_apply_apply]
  refine isHomotopyEquivalent_of_rows (F := linearRows e e' f) (G := linearRows e' e g)
    (h := linearRows e e h) (h' := linearRows e' e' k) ?_ ?_ ?_ ?_
  · rw [hop, hop', rowMul_linearRows, rowMul_linearRows, hf]
  · rw [hop, hop', rowMul_linearRows, rowMul_linearRows, hg]
  · rw [hop, rowMul_linearRows, rowMul_linearRows, rowMul_linearRows, hgf, linearRows_add,
      linearRows_add, linearRows_id, add_assoc]
  · rw [hop', rowMul_linearRows, rowMul_linearRows, rowMul_linearRows, hfg, linearRows_add,
      linearRows_add, linearRows_id, add_assoc]

end FurtherProofs.BorderedSphere

end
