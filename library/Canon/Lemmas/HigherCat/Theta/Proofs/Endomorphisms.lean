import Canon.Lemmas.AlgebraicTopology.Theta.Proofs.EndSpace
import Canon.Lemmas.HigherCat.Theta.Proofs.Evaluation

/-!
# The `(∞, N)`-categories of Ayala and Francis and N-fold Segal spaces

Ayala and Francis take `(∞, N)`-categories to be Segal sheaves of spaces on Joyal's category `Θ_N`.
Every N-fold Segal space with Kan levels comes from such a sheaf, and the `k`-endomorphisms of
corresponding objects agree, together with the `k`-morphisms under them.

## Main results

* `HigherCat.exists_cospan_singularSpace`: the sheaf of an N-fold Segal space.
* `HigherCat.exists_isSegalSheaf_kEnd`: the `k`-endomorphisms.
-/

universe u

open CategoryTheory Opposite Simplicial CategoryTheory.Theta CobordismProgram.Realization
open FurtherTheorems.TangleHypothesis

namespace HigherCat

variable {N : ℕ} {C : NUpleSimplicialSpace.{u} N}

/-- An N-fold Segal space and the one of a Segal sheaf map to a common one by weak equivalences. -/
theorem exists_cospan_singularSpace (hC : IsNFoldSegal C) (hK : ∀ d, SSet.KanComplex (C.obj d)) :
    ∃ F : (Theta N)ᵒᵖ ⥤ TopCat.{u}, IsSegalSheaf F ∧
      ∃ (D : NUpleSimplicialSpace.{u} N) (φ : C ⟶ D) (ψ : singularSpace F ⟶ D),
        (∀ d, SSet.KanComplex (D.obj d)) ∧ (∀ d, IsWeakEquivalence (φ.app d)) ∧
          ∀ d, IsWeakEquivalence (ψ.app d) := by
  have h {X Y : SSet.{u}} {f : X ⟶ Y} (hf : IsWeakEquivalence f) :
      IsWeakEquivalence (TopCat.toSSet.map (SSet.toTop.map f)) :=
    (isWeakEquivalence_sSetTopAdj_unit X).of_comp_left
      (sSetTopAdj.unit.naturality f ▸ hf.comp (isWeakEquivalence_sSetTopAdj_unit Y))
  refine ⟨_, isSegalSheaf_coherentRan hC hK, cobar C ⋙ SSet.toTop ⋙ TopCat.toSSet,
    cobar.unit C ≫ Functor.whiskerLeft (cobar C) sSetTopAdj.unit,
    Functor.whiskerRight ((ranRestrict (fromMultisimplex N).op).app C) (SSet.toTop ⋙ TopCat.toSSet),
    fun _ => TopCat.kanComplex_toSSet_obj _,
    fun d => (cobar.isWeakEquivalence_unit_app C d).comp (isWeakEquivalence_sSetTopAdj_unit _),
    fun d => h ?_⟩
  exact (cobar.isWeakEquivalence_eval C d).of_comp_right
    ((ranRestrict_eval (fromMultisimplex N).op C d).symm ▸
      isWeakEquivalence_evalAt_thetaNerve hC hK d)

/-- Every object of the N-uple simplicial space of a presheaf is one of the presheaf. -/
theorem surjective_singularObj (F : (Theta N)ᵒᵖ ⥤ TopCat.{u}) :
    Function.Surjective (singularObj F) := fun z => by
  refine ⟨F.map (cellIso N 0 (Nat.zero_le N)).inv.op (TopCat.toSSetObj₀Equiv z), ?_⟩
  have e : F.map (cellIso N 0 (Nat.zero_le N)).inv.op ≫ F.map (cellIso N 0 (Nat.zero_le N)).hom.op =
      𝟙 _ := by rw [← F.map_comp, ← op_comp, Iso.hom_inv_id, op_id, F.map_id]
  exact (congrArg TopCat.toSSetObj₀Equiv.symm (ConcreteCategory.congr_hom e _)).trans
    (TopCat.toSSetObj₀Equiv.symm_apply_apply z)

/-- An object of `C` and one of `F` correspond when they have the same component in `D`. -/
def CorrespondingObjects {D : NUpleSimplicialSpace.{u} N} {F : (Theta N)ᵒᵖ ⥤ TopCat.{u}}
    (φ : C ⟶ D) (ψ : singularSpace F ⟶ D) (x : C.Obj) (y : objects F) : Prop :=
  SSet.π₀.mk (NUpleSimplicialSpace.objMap φ x) =
    SSet.π₀.mk (NUpleSimplicialSpace.objMap ψ (singularObj F y))

/-- **Endomorphisms in the sense of Ayala and Francis.**  Every N-fold Segal space `C` with Kan
levels is weakly equivalent to that of a Segal sheaf `F` on `Θ_N`.  Every object of the one
corresponds to an object of the other, and for all `k ≤ N` the `k`-endomorphisms of corresponding
objects are weakly equivalent, compatibly with the `k`-morphisms under them. -/
theorem exists_isSegalSheaf_kEnd (hC : IsNFoldSegal C) (hK : ∀ d, SSet.KanComplex (C.obj d)) :
    ∃ (F : (Theta N)ᵒᵖ ⥤ TopCat.{u}) (D : NUpleSimplicialSpace.{u} N) (φ : C ⟶ D)
        (ψ : singularSpace F ⟶ D),
      IsSegalSheaf F ∧ (∀ d, IsWeakEquivalence (φ.app d)) ∧ (∀ d, IsWeakEquivalence (ψ.app d)) ∧
      (∀ x, ∃ y, CorrespondingObjects φ ψ x y) ∧ (∀ y, ∃ x, CorrespondingObjects φ ψ x y) ∧
      ∀ x y, CorrespondingObjects φ ψ x y → ∀ (k : ℕ) (h : k ≤ N),
        ∃ e : kEnd k C x ⟶ TopCat.toSSet.obj (endSpace F k h y), IsWeakEquivalence e ∧
          HomotopyClass.mk (e ≫ TopCat.toSSet.map (endSpace.toCell F k h y) ≫
            TopCat.toSSet.map (F.map (cellIso N k h).hom.op) ≫ ψ.app (op (cellIndex N k))) =
              HomotopyClass.mk (kEnd.toCell k C x ≫ φ.app (op (cellIndex N k))) := by
  obtain ⟨F, hF, D, φ, ψ, hD, hφ, hψ⟩ := exists_cospan_singularSpace hC hK
  refine ⟨F, D, φ, ψ, hF, hφ, hψ, fun x => ?_, fun y => ?_,
    fun x y hxy k h => exists_kEnd_endSpace F hK hD hC hφ hψ k h hxy⟩
  · obtain ⟨c, hc⟩ := (hψ (op (zeroIndex N))).bijective_mapπ₀.2
      (SSet.π₀.mk (NUpleSimplicialSpace.objMap φ x))
    obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨y, rfl⟩ := surjective_singularObj F z
    exact ⟨y, hc.symm⟩
  · obtain ⟨c, hc⟩ := (hφ (op (zeroIndex N))).bijective_mapπ₀.2
      (SSet.π₀.mk (NUpleSimplicialSpace.objMap ψ (singularObj F y)))
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    exact ⟨x, hc⟩

end HigherCat
