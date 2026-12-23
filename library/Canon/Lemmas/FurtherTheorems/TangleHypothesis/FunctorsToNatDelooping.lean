import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.NatDelooping

/-!
# Functors into the delooping of the natural numbers

The functors from a diagram with an object to the `n`-fold delooping of the natural numbers do not
form an `∞`-groupoid when `n ≥ 1`: between the constant functor and itself there is the
transformation in direction `n` that is the number one at every object, and it is not invertible.

## Main results

* `FurtherTheorems.TangleHypothesis.not_isEssentiallyConstant_coherentHom`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

namespace FurtherTheorems.TangleHypothesis

/-- The cell of the delooping labelled by the number one, as a map from the walking `n`-cell. -/
def oneCell (n : ℕ) : (NUpleSimplicialSpace.cell.{0} n).obj (fun _ => ⦋1⦌) ⟶ natDelooping n where
  app l := discrete.map (↾fun c => Quot.lift
    (fun f => (cellTuples (𝟭 (Fin n → SimplexCategory))).map f.op fun _ => (1 : ℕ))
    (fun f g ⟨i, hi, c, hc⟩ => (map_eq_zeroTuple f hc _).trans
      (map_eq_zeroTuple g ((hi i le_rfl).symm.trans hc) _).symm) c.down)
  naturality l l' u := by
    ext q ⟨⟨f⟩⟩
    exact Functor.map_comp_apply (cellTuples (𝟭 (Fin n → SimplexCategory))) f.op u _

/-- For `n ≥ 1` the functor category from a diagram with an object to the `n`-fold delooping of the
natural numbers is not an `∞`-groupoid. -/
theorem not_isEssentiallyConstant_coherentHom {n : ℕ} (hn : 0 < n) (F : NUpleSimplicialSpace.{0} n)
    (p : F.Obj) : ¬ IsEssentiallyConstant (coherentHom (𝟭 _) F (natDelooping n)) := by
  intro h
  let K : Fin n → SimplexCategory := fun _ => ⦋1⦌
  let W : ((coherentHom (𝟭 _) F (natDelooping n)).obj (op K)) _⦋0⦌ :=
    coherentNat.ofNatTrans (snd _ _ ≫ oneCell n)
  obtain ⟨Z, hZ⟩ := (h K).bijective_mapπ₀.2 (SSet.π₀.mk W)
  obtain ⟨Z, rfl⟩ := SSet.π₀.mk_surjective Z
  let v : ((F ⊗ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} n).obj K)).obj (op K)) _⦋0⦌ :=
    ⟨(F.map (toZero K).op).app _ p, ULift.up (Quot.mk _ (𝟙 K))⟩
  let ev : (coherentHom (𝟭 _) F (natDelooping n)).obj (op K) ⟶ (natDelooping n).obj (op K) :=
    coherentNat.evalAt (op K) v
  have h1 : ev.app _ W = fun _ => (1 : ℕ) := by
    refine (coherentNat.evalAt_ofNatTrans _ _ _).trans ?_
    exact Functor.map_id_apply (cellTuples (𝟭 (Fin n → SimplexCategory))) (op K) _
  let v₀ : ((F ⊗ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n))).obj
      (op (zeroIndex n))) _⦋0⦌ := ⟨p, ULift.up (Quot.mk _ (𝟙 _))⟩
  have h2 : (coherentHom (𝟭 _) F (natDelooping n)).map (toZero K).op ≫ ev =
      coherentNat.evalAt _ v₀ ≫ (natDelooping n).map (toZero K).op := by
    refine (coherentNat.precomp_evalAt _ _ _).trans (Eq.trans ?_
      (coherentNat.evalAt_map (toZero K).op (hasConstantPaths_discrete _) _))
    rfl
  have h3 : ev.app _ W = ((natDelooping n).map (toZero K).op).app _
      ((coherentNat.evalAt _ v₀).app _ Z) :=
    (congrArg (discreteHomEquiv ev) hZ).symm.trans
      (congrArg (fun g => g.app (op ⦋0⦌) Z) h2)
  exact oneTuple_ne_zeroTuple n (h1.symm.trans (h3.trans
    (map_eq_zeroTuple (toZero K) (i := ⟨0, hn⟩) (c := 0) rfl _)))

end FurtherTheorems.TangleHypothesis
