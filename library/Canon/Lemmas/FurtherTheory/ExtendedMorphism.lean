import Canon.Bordism.Higher.ClosedTopMorphism
import Canon.Lemmas.Bordism.Higher.ClosedTopExamples
import Canon.Lemmas.Bordism.Higher.StabilisationMap
import Canon.Lemmas.FurtherTheory.ClosedMorphismEnds

/-!
# Closed and open 1-morphisms of the framed bordism categories

The product with an open interval, in a new last direction, sends the 1-morphisms of the framed
bordisms of dimension `m + 1`, cut along all `m + 1` directions, to those of dimension `m + 2`.
So every framed bordism between closed manifolds of dimension zero gives a 1-morphism in every
dimension, which is closed exactly when the bordism is.

## Main results

* `FurtherTheory.exists_prodInterval`: the product of a framed 1-morphism with the open interval.
* `FurtherTheory.exists_prodCube`: its product with an open cube.
* `FurtherTheory.nonempty_homeomorph_circle`: the space of the framed circle is the circle.
-/

open CategoryTheory Opposite Simplicial Bundle HigherCat HigherBord

noncomputable section

namespace FurtherTheory

/-- The product of a framed bordism with the open unit interval, at a level that is the given one
in the old directions. -/
theorem exists_prodInterval_aux {n : ℕ} {K : Fin (n + 1) → SimplexCategory}
    {K' : Fin (n + 1 + 1) → SimplexCategory} (hK : ∀ i : Fin (n + 1), K' i.castSucc = K i)
    (p : ((((PBordStrGamma (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) (n + 1)).obj
        (1 : ℕ)).obj (op K))) _⦋0⦌) :
    ∃ q : ((((PBordStrGamma (EuclideanSpace ℝ (Fin (n + 1 + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1 + 1)))) (n + 1 + 1) (n + 1 + 1)).obj
          (1 : ℕ)).obj (op K'))) _⦋0⦌,
      (∀ y, y ∈ GraphInf.support _ _ (q.1.2 0) ↔
        (y.1, (fun i : Fin (n + 1) => y.2.1 i.castSucc), y.2.2) ∈ GraphInf.support _ _ (p.1.2 0) ∧
          0 < y.2.1 (Fin.last _) ∧ y.2.1 (Fin.last _) < 1) ∧
      (∀ s, (q.1.1 0).b 0 s = (p.1.1 0).b 0 s) ∧
      ∀ s, (q.1.1 0).a (Fin.last _) s = (p.1.1 0).a (Fin.last _) s := by
  obtain rfl : K = fun i => K' i.castSucc := funext fun i => (hK i).symm
  refine ⟨StableStrTuple.prodInterval (k := fun i => (K' i).len) p, fun y => ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨h, h'⟩ := (GraphInf.mem_prodInterval_iff _ z).1 hz
      exact ⟨⟨_, h, rfl⟩, h'.1, h'.2.1⟩
    · rintro ⟨⟨z, hz, hzy⟩, h⟩
      refine ⟨PBordFrGamma.IsStabilisation.graphPoint z (y.2.1 (Fin.last _)) 0,
        ⟨z, hz, _, h, 0, rfl⟩, ?_⟩
      change z.1.1 = _ at hzy
      change (z.1.1.1, Fin.snoc (α := fun _ => ℝ) z.1.1.2.1 (y.2.1 (Fin.last _)), z.1.1.2.2) = y
      rw [hzy]
      exact Prod.ext rfl (Prod.ext (Fin.snoc_init_self (α := fun _ => ℝ) y.2.1) rfl)
  · exact fun s => congrArg (fun I => IntSimplex.b I 0 s)
      (prodIntervals_castSucc (k := fun i => (K' i).len) p.1.1 0)
  · exact fun s => congrArg (fun I => IntSimplex.a I (Fin.last _) s)
      (prodIntervals_castSucc (k := fun i => (K' i).len) p.1.1 0)

variable {m : ℕ}

/-- The product of a framed 1-morphism with the open unit interval in a new last direction: it is
closed exactly when the given one is, and its space is the product of the spaces. -/
theorem exists_prodInterval
    (p : PBordStrGamma.Morphism (m + 1) (EuclideanSpace ℝ (Fin (m + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (m + 1)))) m) :
    ∃ q : PBordStrGamma.Morphism (m + 1 + 1) (EuclideanSpace ℝ (Fin (m + 1 + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (m + 1 + 1)))) (m + 1),
      (PBordStrGamma.IsClosedMorphism q ↔ PBordStrGamma.IsClosedMorphism p) ∧
        Nonempty (PBordStrGamma.morphismSpace q ≃ₜ
          PBordStrGamma.morphismSpace p × Set.Ioo (0 : ℝ) 1) := by
  obtain ⟨q, hq, hb, ha⟩ := exists_prodInterval_aux (n := m)
    (K := NUpleSimplicialSpace.loopIndex 1 (zeroIndex m))
    (K' := NUpleSimplicialSpace.loopIndex 1 (zeroIndex (m + 1)))
    (fun i => Fin.cases rfl (fun _ => rfl) i) p
  have hmem : ∀ (y : TotalInf (m + 1) 0) (t : ℝ), y ∈ GraphInf.support _ _ (p.1.2 0) → 0 < t →
      t < 1 → ((y.1, Fin.snoc (α := fun _ => ℝ) y.2.1 t, y.2.2) : TotalInf (m + 1 + 1) 0) ∈
        GraphInf.support _ _ (q.1.2 0) := fun y t hy h0 h1 => by
    refine (hq _).2 ⟨?_, ?_⟩
    · simpa only [Fin.snoc_castSucc] using hy
    · simpa only [Fin.snoc_last] using ⟨h0, h1⟩
  refine ⟨q, ⟨fun h y hy => ?_, fun h y hy => ?_⟩, ⟨?_⟩⟩
  · have := h _ (hmem y (1 / 2) hy (by norm_num) (by norm_num))
    rw [hb, ha] at this
    simpa only [← Fin.castSucc_zero, Fin.snoc_castSucc] using this
  · have := h _ ((hq y).1 hy).1
    rw [hb, ha]
    exact this
  · exact
    { toFun := fun y => (⟨_, ((hq y.1).1 y.2).1⟩, ⟨_, ((hq y.1).1 y.2).2⟩)
      invFun := fun y => ⟨_, hmem y.1.1 y.2.1 y.1.2 y.2.2.1 y.2.2.2⟩
      left_inv := fun y => Subtype.ext (Prod.ext rfl (Prod.ext
        (Fin.snoc_init_self (α := fun _ => ℝ) y.1.2.1) rfl))
      right_inv := fun y => by
        refine Prod.ext (Subtype.ext (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)))
          (Subtype.ext ?_)
        · exact Fin.snoc_castSucc (α := fun _ => ℝ) ..
        · exact Fin.snoc_last (α := fun _ => ℝ) ..
      continuous_toFun := by
        refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
        · exact (continuous_fst.comp continuous_subtype_val).prodMk
            ((continuous_pi fun i => (continuous_apply i.castSucc).comp
              (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
              (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
        · exact (continuous_apply _).comp
            (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
      continuous_invFun := by
        have h1 := continuous_subtype_val.comp (continuous_fst (X := PBordStrGamma.morphismSpace p)
          (Y := Set.Ioo (0 : ℝ) 1))
        have h2 := continuous_subtype_val.comp (continuous_snd (X := PBordStrGamma.morphismSpace p)
          (Y := Set.Ioo (0 : ℝ) 1))
        exact Continuous.subtype_mk ((continuous_fst.comp h1).prodMk
          (((continuous_fst.comp (continuous_snd.comp h1)).finSnoc h2).prodMk
            (continuous_snd.comp (continuous_snd.comp h1)))) _ }

/-- A family of points of a space is a shorter family together with a last point. -/
def snocHomeomorph {Y : Type} [TopologicalSpace Y] : (Fin m → Y) × Y ≃ₜ (Fin (m + 1) → Y) where
  toFun y := Fin.snoc (α := fun _ => Y) y.1 y.2
  invFun f := (Fin.init f, f (Fin.last m))
  left_inv y := Prod.ext (Fin.init_snoc (α := fun _ => Y) ..) (Fin.snoc_last (α := fun _ => Y) ..)
  right_inv f := Fin.snoc_init_self (α := fun _ => Y) f
  continuous_toFun := Continuous.finSnoc (A := fun _ => Y) continuous_fst continuous_snd
  continuous_invFun := by unfold Fin.init; fun_prop

/-- The space of the framed circle between two intervals is the circle. -/
theorem nonempty_homeomorph_circle :
    Nonempty (PBordStrGamma.morphismSpace TopLevel.circle ≃ₜ Circle) := by
  let j : Circle → TotalInf (0 + 1) 0 := fun z =>
    Total.toInf ((circleScale z).1, (circleScale z).2, ExtSimplex.vertex 0)
  have hj : Continuous j :=
    continuous_toInf.comp ((continuous_fst.comp (contDiff_circleScale.continuous.comp
      continuous_subtype_val)).prodMk ((continuous_snd.comp (contDiff_circleScale.continuous.comp
        continuous_subtype_val)).prodMk continuous_const))
  have hrange : Set.range j = GraphInf.support _ _ (TopLevel.circle.1.2 0) := by
    rw [TopLevel.circle, TopLevel.support_ofVertex_vertexOf]
    change _ = Total.toInf '' circleSet
    rw [← range_circleEmbedding, ← Set.range_comp]
    exact ((Manifold.OverHalfSpace.diffeomorph 1 Circle _).symm.surjective.range_comp _).symm
  have hinj : Function.Injective j := fun z w h => by
    have h' := isEmbedding_toInf.injective h
    exact Subtype.ext (injective_circleScale
      (Prod.ext (congrArg (fun x => x.1) h') (congrArg (fun x => x.2.1) h')))
  exact ⟨((hj.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hrange)).symm⟩

/-- The product of a framed bordism between closed manifolds with an open cube of any dimension: a
1-morphism of the framed bordisms cut along all directions, closed exactly when the given one is. -/
theorem exists_prodCube
    (p : PBordStrGamma.Morphism (0 + 1) (EuclideanSpace ℝ (Fin (0 + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (0 + 1))))) (m : ℕ) :
    ∃ q : PBordStrGamma.Morphism (m + 1) (EuclideanSpace ℝ (Fin (m + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (m + 1)))) m,
      (PBordStrGamma.IsClosedMorphism q ↔ PBordStrGamma.IsClosedMorphism p) ∧
        Nonempty (PBordStrGamma.morphismSpace q ≃ₜ
          PBordStrGamma.morphismSpace p × (Fin m → Set.Ioo (0 : ℝ) 1)) := by
  induction m with
  | zero => exact ⟨p, Iff.rfl, ⟨(Homeomorph.prodUnique _ _).symm⟩⟩
  | succ m ih =>
    obtain ⟨q, hq, ⟨e⟩⟩ := ih
    obtain ⟨q', hq', ⟨e'⟩⟩ := exists_prodInterval q
    exact ⟨q', hq'.trans hq, ⟨e'.trans ((e.prodCongr (Homeomorph.refl _)).trans
      ((Homeomorph.prodAssoc _ _ _).trans ((Homeomorph.refl _).prodCongr snocHomeomorph)))⟩⟩

end FurtherTheory

end
