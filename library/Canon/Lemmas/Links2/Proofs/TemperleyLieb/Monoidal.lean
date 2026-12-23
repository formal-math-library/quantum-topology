import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Category
import Canon.Lemmas.TemperleyLieb.MarkovTrace
import Canon.Lemmas.TemperleyLieb.Monoidal
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Monoidal

/-!
# The monoidal structures and the traces of the two Temperley–Lieb categories

The isomorphism from the Temperley–Lieb category of the proofs to the official one is monoidal with
identities as structure maps, and it carries the closure trace of the proofs to the official Markov
trace. So the negligible morphisms of the two categories are the same.

## Main results

* `toOfficialMonoidal`: the monoidal structure.
* `closureCount_eq`, `closureTrace_eq`: the loops of the closure of a diagram, and the traces.
* `isNegligible_iff`: the negligible morphisms.
-/

noncomputable section

namespace Published2.Links.TemperleyLieb

open CategoryTheory MonoidalCategory Canon

universe u

variable {R : Type u} [CommRing R] {δ : R} {n : ℕ}

/-- The isomorphism of the two Temperley–Lieb categories is monoidal for juxtaposition; its
structure maps are identities. -/
instance toOfficialMonoidal (δ : R) : (toOfficial δ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun {X Y} f Z => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        change TemperleyLiebB.tensorLin (homEquiv δ X.n Y.n f)
            (𝟙 (TemperleyLiebB.TLCat.obj R δ Z.n)) =
          homEquiv δ (X.n + Z.n) (Y.n + Z.n) (TL.tensorHom δ f (𝟙 (TLCat.of δ Z.n)))
        rw [TL.tensorHom_eq, homEquiv_tensorHomBilin, homEquiv_id]
      μIso_hom_natural_right := fun {X Y} Z f => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        change TemperleyLiebB.tensorLin (𝟙 (TemperleyLiebB.TLCat.obj R δ Z.n))
            (homEquiv δ X.n Y.n f) =
          homEquiv δ (Z.n + X.n) (Z.n + Y.n) (TL.tensorHom δ (𝟙 (TLCat.of δ Z.n)) f)
        rw [TL.tensorHom_eq, homEquiv_tensorHomBilin, homEquiv_id]
      associativity := fun X Y Z => by
        have h : (toOfficial δ).map (α_ X Y Z).hom =
            (α_ ((toOfficial δ).obj X) ((toOfficial δ).obj Y) ((toOfficial δ).obj Z)).hom :=
          eqToHom_map (toOfficial δ) (TL.of_congr (add_assoc X.n Y.n Z.n))
        refine (congrArg₂ (· ≫ ·) (id_whiskerRight _ _) (Category.id_comp _)).trans
          ((Category.id_comp _).trans (h.trans ?_))
        refine ((congrArg _ ?_).trans (Category.comp_id _)).symm
        exact (Category.comp_id _).trans (MonoidalCategory.whiskerLeft_id _ _)
      left_unitality := fun X => by
        refine Eq.trans ?_ ((congrArg₂ (· ≫ ·) (id_whiskerRight _ _) (Category.id_comp _)).trans
          (Category.id_comp _)).symm
        exact (eqToHom_map (toOfficial δ) (TL.of_congr (zero_add X.n))).symm
      right_unitality := fun X => by
        refine Eq.trans ?_ ((congrArg₂ (· ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)
          (Category.id_comp _)).trans (Category.id_comp _)).symm
        exact (eqToHom_map (toOfficial δ) (TL.of_congr (add_zero X.n))).symm }

/-- The closure of a planar matching has as many loops as the official closure of its diagram. -/
theorem closureCount_eq (D : PlanarMatching n n) :
    D.closureCount = (matchingEquiv n n D).closureLoops := by
  have h := TemperleyLiebB.trace_colMatrix (C := Bool) (isPairing_partner D)
  rw [← colourMatrix_eq, PlanarMatching.trace_colourMatrix, Fintype.card_bool] at h
  exact Nat.pow_right_injective le_rfl h

/-- The closure trace of the proofs is the official Markov trace. -/
theorem closureTrace_eq (x : TemperleyLieb δ n) :
    TL.closureTrace x.asHom = TemperleyLiebB.markovTrace R δ n (algEquiv δ n x) := by
  refine LinearMap.congr_fun (f := TL.closureTrace)
    (g := (TemperleyLiebB.markovTrace R δ n).comp (algEquiv δ n).toLinearMap)
    ((TL.basis δ n n).ext fun D => ?_) x
  change TL.closureTrace (TL.basis δ n n D) =
    TemperleyLiebB.markovTrace R δ n (algEquiv δ n (TL.basis δ n n D))
  rw [algEquiv_basis, TL.basis_apply, TL.closureTrace_diagram, closureCount_eq]
  exact ((congrArg (TemperleyLiebB.markovTrace R δ n) (congrFun Finsupp.coe_basisSingleOne _)).trans
    ((TemperleyLiebB.markovTrace_single _ _).trans (one_mul _))).symm

/-- A morphism of the Temperley–Lieb category of the proofs is negligible exactly when its image in
the official category is. -/
theorem isNegligible_iff {X Y : TLCat δ} (f : X ⟶ Y) :
    TL.IsNegligible f ↔ TemperleyLiebB.IsNegligible R δ ((toOfficial δ).map f) := by
  obtain ⟨a⟩ := X
  obtain ⟨b⟩ := Y
  refine (homEquiv δ b a).toEquiv.forall_congr fun {g} => ?_
  rw [show TL.closureTrace (g ≫ f) = TemperleyLiebB.markovTrace R δ b (homEquiv δ b b (g ≫ f)) from
    closureTrace_eq (g ≫ f), homEquiv_comp]
  rfl

end Published2.Links.TemperleyLieb
