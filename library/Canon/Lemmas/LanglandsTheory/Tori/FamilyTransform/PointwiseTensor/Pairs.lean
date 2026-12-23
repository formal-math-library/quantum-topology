import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.LinearTransform.Spans
import Canon.Lemmas.InfinityCat.Segal.PullbackEdges
import Canon.Lemmas.InfinityCat.Thickening

/-!
# Pairs over the base of coCartesian fibrations

For coCartesian fibrations `p : E ⟶ B` and `p' : E' ⟶ B` the pairs of a point of `E` and a point
of `E'` over one point of `B` are the base change of `p × p'` along the diagonal of `B`.  So they
form a coCartesian fibration over `B`, and a pair of coCartesian edges is coCartesian.

## Main results

* `InfinityCat.isPullback_diagonal_of_isPullback`: the square over the diagonal.
* `InfinityCat.IsCoCartesianFibration.comp_of_isPullback`: pairs form a coCartesian fibration.
* `InfinityCat.isCoCartesianEdge_comp_of_isPullback`: pairs of coCartesian edges are coCartesian.
* `InfinityCat.IsCoCartesianEdge.members_of_isPullback`: the converse.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {E E' B P : SSet.{u}} {p : E ⟶ B} {p' : E' ⟶ B} {a : P ⟶ E} {b : P ⟶ E'}

/-- Pairs over one point of the base are the points of the product over the diagonal. -/
theorem isPullback_diagonal_of_isPullback (sq : IsPullback a b p p') :
    IsPullback (CartesianMonoidalCategory.lift a b) (a ≫ p) (p ⊗ₘ p')
      (CartesianMonoidalCategory.lift (𝟙 B) (𝟙 B)) := by
  have hw : CartesianMonoidalCategory.lift a b ≫ (p ⊗ₘ p') =
      (a ≫ p) ≫ CartesianMonoidalCategory.lift (𝟙 B) (𝟙 B) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp
    · simpa using sq.w.symm
  have h₁ : ∀ c : PullbackCone (p ⊗ₘ p') (CartesianMonoidalCategory.lift (𝟙 B) (𝟙 B)),
      (c.fst ≫ fst E E') ≫ p = c.snd ∧ (c.fst ≫ snd E E') ≫ p' = c.snd := fun c => by
    refine ⟨?_, ?_⟩
    · simpa using c.condition =≫ fst B B
    · simpa using c.condition =≫ snd B B
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hw) (PullbackCone.IsLimit.mk _
    (fun c => sq.lift (c.fst ≫ fst E E') (c.fst ≫ snd E E') ((h₁ c).1.trans (h₁ c).2.symm))
    (fun c => ?_) (fun c => ?_) fun c m hm _ => ?_)
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, sq.lift_fst]
    · rw [Category.assoc, lift_snd, sq.lift_snd]
  · rw [sq.lift_fst_assoc, (h₁ c).1]
  · refine sq.hom_ext ?_ ?_
    · rw [sq.lift_fst, ← hm, Category.assoc, lift_fst]
    · rw [sq.lift_snd, ← hm, Category.assoc, lift_snd]

/-- Pairs form a coCartesian fibration over the base. -/
theorem IsCoCartesianFibration.comp_of_isPullback (hp : IsCoCartesianFibration p)
    (hp' : IsCoCartesianFibration p') (sq : IsPullback a b p p') :
    IsCoCartesianFibration (a ≫ p) :=
  (hp.tensorHom hp').of_isPullback (isPullback_diagonal_of_isPullback sq)

/-- A pair of coCartesian edges is coCartesian. -/
theorem isCoCartesianEdge_comp_of_isPullback (sq : IsPullback a b p p') {e : P _⦋1⦌}
    (ha : IsCoCartesianEdge p (a.app _ e)) (hb : IsCoCartesianEdge p' (b.app _ e)) :
    IsCoCartesianEdge (a ≫ p) e :=
  IsCoCartesianEdge.of_isPullback (isPullback_diagonal_of_isPullback sq)
    (IsCoCartesianEdge.tensorHom (e := (CartesianMonoidalCategory.lift a b).app _ e) ha hb)

/-- A simplex onto an interval that is the identity on the first edge. -/
theorem exists_collapse (n : ℕ) : ∃ f : (Δ[n + 2] : SSet.{u}) ⟶ Δ[1],
    (Λ[n + 2, 0].ι ≫ f).app _ (hornInitialEdge n) = SSet.yonedaEquiv (𝟙 Δ[1]) := by
  let h : Fin (n + 3) →o Fin 2 :=
    ⟨fun i => if i = 0 then 0 else 1, fun i j hij => by
      dsimp only
      split_ifs with hi hj
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd (le_antisymm (hij.trans (by rw [‹j = 0›])) (Fin.zero_le i)) hi
      · exact le_rfl⟩
  refine ⟨SSet.stdSimplex.map (SimplexCategory.mkHom h), SSet.stdSimplex.ext _ _ fun l => ?_⟩
  fin_cases l <;> rfl

/-- The first member of a coCartesian edge of a product is coCartesian. -/
theorem IsCoCartesianEdge.fst_of_tensorHom {X Y S R : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ R}
    {e : (X ⊗ Y) _⦋1⦌} (he : IsCoCartesianEdge (p ⊗ₘ q) e) : IsCoCartesianEdge p e.1 := by
  intro n σ₀ τ hσ₀ h
  obtain ⟨f, hf⟩ := exists_collapse.{u} n
  let r : (Δ[n + 2] : SSet.{u}) ⟶ Y := f ≫ SSet.yonedaEquiv.symm e.2
  obtain ⟨σ, hσ, hσp⟩ := he n (CartesianMonoidalCategory.lift σ₀ (Λ[n + 2, 0].ι ≫ r))
    (CartesianMonoidalCategory.lift τ (r ≫ q)) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [hσ₀])
    (Prod.ext h (by
      change (Λ[n + 2, 0].ι ≫ f ≫ SSet.yonedaEquiv.symm e.2).app _ (hornInitialEdge n) = e.2
      rw [← Category.assoc, NatTrans.comp_app_apply, hf, ← SSet.yonedaEquiv_comp,
        Category.id_comp, Equiv.apply_symm_apply]))
  refine ⟨σ ≫ fst X Y, by rw [reassoc_of% hσ, lift_fst], ?_⟩
  rw [Category.assoc, ← tensorHom_fst p q, reassoc_of% hσp, lift_fst]

/-- The second member of a coCartesian edge of a product is coCartesian. -/
theorem IsCoCartesianEdge.snd_of_tensorHom {X Y S R : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ R}
    {e : (X ⊗ Y) _⦋1⦌} (he : IsCoCartesianEdge (p ⊗ₘ q) e) : IsCoCartesianEdge q e.2 := by
  intro n σ₀ τ hσ₀ h
  obtain ⟨f, hf⟩ := exists_collapse.{u} n
  let r : (Δ[n + 2] : SSet.{u}) ⟶ X := f ≫ SSet.yonedaEquiv.symm e.1
  obtain ⟨σ, hσ, hσp⟩ := he n (CartesianMonoidalCategory.lift (Λ[n + 2, 0].ι ≫ r) σ₀)
    (CartesianMonoidalCategory.lift (r ≫ p) τ) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [hσ₀])
    (Prod.ext (by
      change (Λ[n + 2, 0].ι ≫ f ≫ SSet.yonedaEquiv.symm e.1).app _ (hornInitialEdge n) = e.1
      rw [← Category.assoc, NatTrans.comp_app_apply, hf, ← SSet.yonedaEquiv_comp,
        Category.id_comp, Equiv.apply_symm_apply]) h)
  refine ⟨σ ≫ snd X Y, by rw [reassoc_of% hσ, lift_snd], ?_⟩
  rw [Category.assoc, ← tensorHom_snd p q, reassoc_of% hσp, lift_snd]

/-- The members of a coCartesian pair are coCartesian. -/
theorem IsCoCartesianEdge.members_of_isPullback [Quasicategory B] (hp : IsCoCartesianFibration p)
    (hp' : IsCoCartesianFibration p') (sq : IsPullback a b p p') {e : P _⦋1⦌}
    (he : IsCoCartesianEdge (a ≫ p) e) :
    IsCoCartesianEdge p (a.app _ e) ∧ IsCoCartesianEdge p' (b.app _ e) := by
  have : Quasicategory (B ⊗ B) :=
    have := innerFibration_fst B B
    quasicategory_of_innerFibration (fst B B)
  have h := (hp.tensorHom hp').isCoCartesianEdge_app_of_isPullback
    (isPullback_diagonal_of_isPullback sq) he
  exact ⟨h.fst_of_tensorHom, h.snd_of_tensorHom⟩

end InfinityCat
