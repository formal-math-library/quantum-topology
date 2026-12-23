import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.EquivalenceLifting
import Canon.Lemmas.InfinityCat.Thickening
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# The product of a coCartesian fibration and a quasicategory

For a coCartesian fibration `p : A ⟶ S` and a quasicategory `N` the projection `A ⊗ N ⟶ S` is a
coCartesian fibration, with the pairs of a coCartesian and an invertible edge among its
coCartesian edges, and its fibres are the products of those of `p` with `N` (Lurie, *Higher topos
theory*, Propositions 2.4.1.3 and 2.4.2.3).

## Main definitions and results

* `InfinityCat.SectionKan.isCoCartesianEdge_fst_comp`,
  `InfinityCat.SectionKan.isCoCartesianFibration_fst_comp`
* `InfinityCat.SectionKan.fibreFstCompIso`: the fibres.
* `InfinityCat.SectionKan.isCoCartesianEdge_of_isEquivalence_lift`: where `(φ, F)` is an
  equivalence to a product, the edges that `F` inverts are coCartesian for `φ`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.SectionKan

variable {A N S : SSet.{u}} {p : A ⟶ S}

/-- A pair of a coCartesian edge and an invertible edge is coCartesian. -/
theorem isCoCartesianEdge_fst_comp [Quasicategory N] {e : (A ⊗ N : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge p e.1) (hN : N.IsInvertibleEdge e.2) :
    IsCoCartesianEdge (fst A N ≫ p) e := by
  have : Quasicategory (Δ[0] : SSet.{u}) :=
    ⟨fun _ _ _ _ _ => ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  have : InnerFibration (stdSimplex.isTerminalObj₀.from N) :=
    ⟨fun _ _ i hi => by
      obtain @⟨m, j, h0, hm⟩ := hi
      refine ⟨fun {f g} sq => ?_⟩
      obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' f h0 hm
      exact ⟨⟨⟨σ, hσ.symm, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩⟩
  refine IsCoCartesianEdge.comp_of_app ?_ he
  refine IsCoCartesianEdge.of_isPullback (p := stdSimplex.isTerminalObj₀.from N)
    (g := stdSimplex.isTerminalObj₀.from A) (t := snd A N) (p' := fst A N) ?_
    (isCoCartesianEdge_of_invStruct _ hN)
  exact (IsPullback.of_is_product' (tensorProductIsBinaryProduct A N)
    stdSimplex.isTerminalObj₀).flip

/-- The projection of the product of a coCartesian fibration with a quasicategory. -/
theorem isCoCartesianFibration_fst_comp [Quasicategory N] (hp : IsCoCartesianFibration p) :
    IsCoCartesianFibration (fst A N ≫ p) := by
  refine ⟨⟨innerFibrations.comp_mem _ _ (innerFibration_fst A N).mem hp.1.mem⟩, fun x f hf => ?_⟩
  obtain ⟨e, he₁, hep, he⟩ := hp.2 x.1 f hf
  obtain ⟨I⟩ : N.IsInvertibleEdge (N.σ 0 x.2) := ⟨(Edge.InvStruct.invStructId x.2).ofEq rfl⟩
  exact ⟨(e, N.σ 0 x.2), Prod.ext he₁ (δ_comp_σ_succ_apply (i := 0) x.2), hep,
    isCoCartesianEdge_fst_comp he ⟨I⟩⟩

/-- The fibre of the projection is the product with the fibre. -/
noncomputable def fibreFstCompIso (p : A ⟶ S) (N : SSet.{u}) (s : S _⦋0⦌) :
    (fibre (fst A N ≫ p) s : SSet.{u}) ≅ (fibre p s : SSet.{u}) ⊗ N where
  hom := lift
    (Subcomplex.lift ((fibre (fst A N ≫ p) s).ι ≫ fst A N)
      (range_le_fibre p s _ ((Category.assoc _ _ _).trans (fibre_ι_comp _ _))))
    ((fibre (fst A N ≫ p) s).ι ≫ snd A N)
  inv := Subcomplex.lift ((fibre p s).ι ▷ N)
    (range_le_fibre _ s _ (by rw [whiskerRight_fst_assoc, fibre_ι_comp, comp_const]))
  hom_inv_id := by
    rw [← cancel_mono (fibre (fst A N ≫ p) s).ι, Category.assoc, Subcomplex.lift_ι,
      lift_whiskerRight, Subcomplex.lift_ι, Category.id_comp]
    exact CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)
  inv_hom_id := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ← cancel_mono (fibre p s).ι]
      simp only [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
      rw [← Category.assoc, Subcomplex.lift_ι, whiskerRight_fst]
    · rw [Category.assoc, lift_snd, ← Category.assoc, Subcomplex.lift_ι, whiskerRight_snd,
        Category.id_comp]

/-- If `(φ, F)` is an equivalence to a product, an edge that `F` inverts is `φ`-coCartesian. -/
theorem isCoCartesianEdge_of_isEquivalence_lift {X P : SSet.{u}} {φ : X ⟶ P} {F : X ⟶ N}
    [InnerFibration φ] [Quasicategory P] [Quasicategory N] (h : IsEquivalence (lift φ F))
    {e : X _⦋1⦌} (he : N.IsInvertibleEdge (F.app _ e)) : IsCoCartesianEdge φ e := by
  intro n σ₀ τ w hd
  have : Quasicategory (Δ[0] : SSet.{u}) :=
    ⟨fun _ _ _ _ _ => ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  have : InnerFibration (stdSimplex.isTerminalObj₀.from N) :=
    ⟨fun _ _ i hi => by
      obtain @⟨m, j, h0, hm⟩ := hi
      refine ⟨fun {f g} sq => ?_⟩
      obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' f h0 hm
      exact ⟨⟨⟨σ, hσ.symm, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩⟩
  obtain ⟨wN, hwN, -⟩ := isCoCartesianEdge_of_invStruct (stdSimplex.isTerminalObj₀.from N) he n
    (σ₀ ≫ F) (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (congrArg (F.app _) hd)
  exact h.exists_lift_over Λ[n + 2, 0]
    (fun v => by rw [horn_obj_eq_univ _ _ (by omega)]; exact Set.mem_univ _)
    σ₀ τ wN w hwN.symm

end InfinityCat.SectionKan
