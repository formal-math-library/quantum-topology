import Canon.Lemmas.HigherCat.BoundaryFillingInvariance
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.SSet.LoopSpacesDiscrete

/-!
# Families of connected spaces that are closed under loops

A family of connected Kan complexes in which the loops of each member are weakly equivalent to a
member consists of weakly contractible spaces: by induction on the dimension every sphere in
every member fills.

## Main results

* `LanglandsSpectral.isWeakEquivalence_toUnit_of_loops_closed`.
-/

noncomputable section

universe u v

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet

namespace LanglandsSpectral

/-- The spheres of the loops at a point fill as soon as those of the homotopy fibre product of
the point with itself do. -/
theorem exists_filler_homSpace {K : SSet.{u}} (v : K _⦋0⦌) {A B : SSet.{u}} (j : A ⟶ B)
    (h : ∀ a : A ⟶ HigherCat.hoPullback (SSet.const (X := Δ[0]) v) (SSet.const (X := Δ[0]) v),
      ∃ b, j ≫ b = a)
    (a : A ⟶ homSpace K v v) : ∃ b, j ≫ b = a := by
  obtain ⟨φ, ψ, hψ⟩ : ∃ (φ : homSpace K v v ⟶
      HigherCat.hoPullback (SSet.const (X := Δ[0]) v) (SSet.const (X := Δ[0]) v))
      (ψ : HigherCat.hoPullback (SSet.const (X := Δ[0]) v) (SSet.const (X := Δ[0]) v) ⟶
        homSpace K v v),
      φ ≫ ψ = 𝟙 _ := by
    refine ⟨HigherCat.hoPullback.mk (stdSimplex.isTerminalObj₀.from _)
      (stdSimplex.isTerminalObj₀.from _) (homSpacePaths K v v) ?_ ?_,
      pullback.lift (HigherCat.hoPullback.path _ _) (stdSimplex.isTerminalObj₀.from _) ?_, ?_⟩
    · exact (SSet.comp_const _ _).trans homSpacePaths_ev_zero.symm
    · exact (SSet.comp_const _ _).trans homSpacePaths_ev_one.symm
    · have key : ∀ i : Fin 2, HigherCat.hoPullback.path (SSet.const (X := Δ[0]) v)
          (SSet.const (X := Δ[0]) v) ≫ HigherCat.pathSpace.ev K i = SSet.const v := by
        intro i
        obtain rfl | rfl : i = 0 ∨ i = 1 := by revert i; decide
        · rw [← HigherCat.hoPullback.condition₀, SSet.comp_const]
        · rw [← HigherCat.hoPullback.condition₁, SSet.comp_const]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst, SSet.comp_const]
        exact key 0
      · simp only [Category.assoc, lift_snd, SSet.comp_const]
        exact key 1
    · exact homSpacePaths_hom_ext (((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
          (HigherCat.hoPullback.mk_path _ _ _ _ _))).trans (Category.id_comp _).symm)
  obtain ⟨b, hb⟩ := h (a ≫ φ)
  exact ⟨b ≫ ψ, by rw [← Category.assoc, hb, Category.assoc, hψ, Category.comp_id]⟩

/-- **A family of connected spaces closed under loops is contractible.** -/
theorem isWeakEquivalence_toUnit_of_loops_closed {ι : Type v} (K : ι → SSet.{u})
    [∀ i, KanComplex (K i)] (hconn : ∀ i, Subsingleton (π₀ (K i)))
    (hloops : ∀ i, ∃ (v : Δ[0] ⟶ K i) (j : ι) (φ : K j ⟶ HigherCat.hoPullback v v),
      HigherCat.IsWeakEquivalence φ) (i : ι) :
    HigherCat.IsWeakEquivalence (toUnit (K i)) := by
  have key : ∀ (n : ℕ) (i : ι) (s : (∂Δ[n] : SSet.{u}) ⟶ K i),
      ∃ d : Δ[n] ⟶ K i, ∂Δ[n].ι ≫ d = s := by
    intro n
    induction n with
    | zero =>
      intro i s
      obtain ⟨v, -⟩ := hloops i
      exact ⟨v, SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun a => by
        exact absurd (fun j => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩) a.2⟩
    | succ n ih =>
      intro i s
      match n, ih with
      | 0, _ =>
        exact exists_filler_one s
          (nonempty_edge_of_π₀_eq (@Subsingleton.elim _ (hconn i) _ _)).some
      | n + 1, ih =>
        obtain ⟨v, j, φ, hφ⟩ := hloops i
        obtain ⟨v, rfl⟩ : ∃ x, SSet.const x = v :=
          ⟨yonedaEquiv v, yonedaEquiv.injective (yonedaEquiv_const _)⟩
        have := HigherCat.kanComplex_stdSimplex_zero.{u}
        have := HigherCat.kanComplex_hoPullback (SSet.const (X := Δ[0]) v)
          (SSet.const (X := Δ[0]) v)
        refine exists_filler_succ (v := v) (fun k => exists_filler_homSpace v _
          ((hφ.exists_comp_eq_iff _).1 (ih j)) k) s fun w => @Subsingleton.elim _ (hconn i) _ _
  exact HigherCat.isWeakEquivalence_of_rlp_monomorphisms
    ((trivialFibrations_toUnit_iff_boundary _).2 fun n s => key n i s)

end LanglandsSpectral

end
