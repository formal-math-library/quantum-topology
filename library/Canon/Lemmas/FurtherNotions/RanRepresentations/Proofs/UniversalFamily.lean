import Canon.Lemmas.FurtherNotions.RanRepresentations.DisjointSubsets
import Canon.Lemmas.FurtherNotions.RanRepresentations.Proofs.UniversalTuple

/-!
# The universal tuple with given disjoint sets of entries

The tuples of points of a curve with clusters of labels that have a given family of finite subsets
as entries of the clusters have a universal one, an enumeration of the disjoint union of these
subsets: the others are its composites with unique surjections of labels over the clusters.  So the
prestacks over the disjoint loci of the powers of the curve have a universal point over each point
of the one over the families of pairwise disjoint finite subsets.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*,
4.1.2.

## Main results

* `FurtherNotions.exists_universal_vertex`: universal elements give universal vertices.
* `FurtherNotions.isDiscreteLeftFibration_toDisjointSpread`,
  `FurtherNotions.exists_isInitial_toDisjointSpread`: the universal point.
-/

universe u v

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite InfinityCat DerivedGeometry
open CartesianMonoidalCategory LanglandsStatement LanglandsSpectral
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace FurtherNotions

variable {k : Type u} [CommRing k]

section Vertices

variable {J : Type*} [Category.{v} J] {F : J → CommAlgCat.{u} k ⥤ Type u}
  {G : CommAlgCat.{u} k ⥤ Type u} {e : ∀ i, F i ⟶ G} {δ : ∀ {i j : J}, (i ⟶ j) → (F j ⟶ F i)}

/-- **Universal elements give universal vertices** of de Rham prestacks. -/
theorem exists_universal_vertex
    (hu : ∀ (R : CommAlgCat.{u} k) (y : G.obj R), ∃ (j : J) (s : (F j).obj R),
      (e j).app R s = y ∧ ∀ (i : J) (x : (F i).obj R), (e i).app R x = y →
        ∃! f : i ⟶ j, (δ f).app R s = x)
    (S : ((functorDeRham k).obj G).points _⦋0⦌) :
    ∃ (j : J) (s : ((functorDeRham k).obj (F j)).points _⦋0⦌),
      (Prestack.Hom.points ((functorDeRham k).map (e j))).app _ s = S ∧
      ∀ (i : J) (t : ((functorDeRham k).obj (F i)).points _⦋0⦌),
        (Prestack.Hom.points ((functorDeRham k).map (e i))).app _ t = S →
        ∃! f : i ⟶ j, (Prestack.Hom.points ((functorDeRham k).map (δ f))).app _ s = t := by
  obtain ⟨⟨n, A⟩, hA⟩ := S
  obtain ⟨⟨R, y⟩, rfl⟩ := nerveEquiv.symm.surjective n
  obtain ⟨j, s, hs, hu⟩ := hu R y
  refine ⟨j, ⟨(nerveEquiv.symm ⟨R, s⟩, A), hA⟩, ?_, fun i t ht => ?_⟩
  · refine Subtype.ext (Prod.ext (ComposableArrows.ext₀ ?_) rfl)
    exact congrArg (Sigma.mk R) hs
  obtain ⟨⟨n', A'⟩, hA'⟩ := t
  obtain ⟨⟨R', x⟩, rfl⟩ := nerveEquiv.symm.surjective n'
  have h₁ := congrArg (fun w : ((functorDeRham k).obj G).points _⦋0⦌ => nerveEquiv w.1.1) ht
  have h₁' : (⟨R', (e i).app R' x⟩ : G.Elements) = ⟨R, y⟩ := h₁
  obtain ⟨rfl, hx⟩ := Sigma.mk.inj h₁'
  obtain rfl : A' = A :=
    congrArg (fun w : ((functorDeRham k).obj G).points _⦋0⦌ => w.1.2) ht
  obtain ⟨f, hf, hu⟩ := hu i x (eq_of_heq hx)
  refine ⟨f, ?_, fun g hg => hu g ?_⟩
  · refine Subtype.ext (Prod.ext (ComposableArrows.ext₀ ?_) rfl)
    exact congrArg (Sigma.mk R') hf
  · have h₂ := congrArg (fun w : ((functorDeRham k).obj (F i)).points _⦋0⦌ => nerveEquiv w.1.1) hg
    exact eq_of_heq (Sigma.mk.inj h₂).2

end Vertices

variable (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) {m : ℕ}

/-- **An enumeration of a family of finite subsets is universal** among the tuples with it as sets
of entries of the clusters. -/
theorem exists_universal_cluster (R : CommAlgCat.{u} k)
    (S : (disjointSubsets X m).toFunctor.obj R) :
    ∃ (I : ClusterSet.{u} m) (s : (disjointMarks X I).toFunctor.obj R),
      (disjointMarks.entries X I).app R s = S ∧
      ∀ (J : ClusterSet.{u} m) (x : (disjointMarks X J).toFunctor.obj R),
        (disjointMarks.entries X J).app R x = S →
          ∃! f : J ⟶ I, (disjointMarks.diagonal X f).app R s = x := by
  have hS : ∀ c, Finite (S.1 c).1 := fun c => (S.1 c).2.1
  have hL : ∀ a b : Σ c, (S.1 c).1, a.1.down = b.1.down → a.2.1 = b.2.1 → a = b := by
    rintro ⟨⟨c⟩, y, hy⟩ ⟨⟨d⟩, z, hz⟩ h h'
    obtain rfl : c = d := h
    obtain rfl : y = z := h'
    rfl
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty ((Σ c, (S.1 c).1) ≃ Fin (n + 1)) := by
    have : Nonempty (Σ c, (S.1 c).1) := ⟨⟨0⟩, ⟨_, (S.1 ⟨0⟩).2.2.choose_spec⟩⟩
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ c, (S.1 c).1)
    cases n with
    | zero => exact (e (Classical.arbitrary _)).elim0
    | succ n => exact ⟨n, ⟨e⟩⟩
  let I : ClusterSet.{u} m := ⟨n, fun i => (e.symm i).1.down, fun c =>
    have ⟨y, hy⟩ := (S.1 ⟨c⟩).2.2
    ⟨e ⟨⟨c⟩, y, hy⟩, congrArg (fun a => a.1.down) (e.symm_apply_apply _)⟩⟩
  refine ⟨I, ⟨fun i => (e.symm i.down).2.1, fun i j h => S.2 _ _ (fun h' => h
    (congrArg ULift.down h')) _ (e.symm i.down).2.2 _ (e.symm j.down).2.2⟩, ?_, fun J x hx => ?_⟩
  · refine Subtype.ext (funext fun c => Subtype.ext (Set.ext fun y => ⟨?_, fun hy => ?_⟩))
    · rintro ⟨i, hi, rfl⟩
      obtain rfl : (e.symm i.down).1 = c := ULift.ext _ _ hi
      exact (e.symm i.down).2.2
    · have h := e.symm_apply_apply ⟨c, y, hy⟩
      exact ⟨⟨e ⟨c, y, hy⟩⟩, (congrArg (fun a => a.1.down) h :), (congrArg (fun a => a.2.1) h :)⟩
  have hx' : ∀ c, x.1 '' {i | J.cluster i.down = c.down} = (S.1 c).1 := fun c =>
    congrArg (fun S => (S.1 c).1) hx
  let a : Fin (J.last + 1) → Σ c, (S.1 c).1 := fun j =>
    ⟨⟨J.cluster j⟩, x.1 ⟨j⟩, (hx' ⟨J.cluster j⟩).le ⟨⟨j⟩, rfl, rfl⟩⟩
  refine ⟨⟨fun j => e (a j), fun i => ?_, funext fun j =>
    congrArg (fun a => a.1.down) (e.symm_apply_apply _)⟩, ?_, fun g hg => ?_⟩
  · obtain ⟨j, hj, hj'⟩ := (hx' (e.symm i).1).ge (e.symm i).2.2
    exact ⟨j.down, (e.eq_symm_apply).1 (hL _ _ hj hj')⟩
  · exact Subtype.ext (funext fun j => congrArg (fun a => a.2.1) (e.symm_apply_apply _))
  · refine Subtype.ext (funext fun j => (e.symm_apply_eq).1 (hL _ _ (congrFun g.2.2 j) ?_))
    exact congrFun (congrArg Subtype.val hg) ⟨j⟩

/-- The tuple of a dg point of a prestack over a prestack over the Ran space. -/
abbrev dgPointBase {T : Prestack k} (t : T ⟶ Prestack.ranSpace X) :
    (Prestack.dgPoints (spreadOver X W t) : SSet.{u + 1}) ⟶ T.points :=
  ((Prestack.dgPoints (spreadOver X W t)).ι ≫ fst _ _) ≫
    Prestack.Hom.points (spreadOver.toBase X W t)

/-- **A change of the base restricts the dg points.** -/
theorem isPullback_dgPointBase {T T' : Prestack k} {t : T ⟶ Prestack.ranSpace X}
    {t' : T' ⟶ Prestack.ranSpace X} (f : T ⟶ T') (h : f ≫ t' = t) :
    IsPullback (dgPointBase X W t) (Prestack.dgPointsMap (spreadOver.map W f h))
      (Prestack.Hom.points f) (dgPointBase X W t') :=
  (Prestack.isPullback_dgPointsMap (spreadOver.map W f h)).paste_horiz
    (spreadOver.isPullback_map W f h).flip

/-- The prestacks over the disjoint loci of the powers have unique lifts from the first vertex over
the one over the families of disjoint subsets. -/
theorem isDiscreteLeftFibration_toDisjointSpread (I : (ULiftHom.{u + 1} (ClusterSet.{u} m))ᵒᵖ) :
    IsDiscreteLeftFibration ((toDisjointSpread X W m).app I) := by
  refine IsDiscreteLeftFibration.of_isPullback ?_ (isPullback_dgPointBase X W _ rfl)
  refine (Prestack.isDiscreteLeftFibration_functorDeRham _).of_comp ?_
  exact (congrArg IsDiscreteLeftFibration (Prestack.Hom.points_proj
    (clusterTuples.toDisjoint X (ULiftHom.objDown I.unop)))).mpr
      (Prestack.isDiscreteLeftFibration_functorDeRham _)

/-- **The universal point** of the prestacks over the disjoint loci of the powers. -/
theorem exists_isInitial_toDisjointSpread
    (y : (Prestack.dgPoints (disjointSpread X W m) : SSet.{u + 1}) _⦋0⦌) :
    ∃ i : (fibrePoints (toDisjointSpread X W m) y).Elements, Nonempty (IsInitial i) := by
  obtain ⟨I, s, hs, hu⟩ := exists_universal_vertex (e := disjointMarks.entries X)
    (δ := disjointMarks.diagonal X) (exists_universal_cluster X)
    ((dgPointBase X W (disjointRan.union X m)).app _ y)
  refine exists_isInitial_fibrePoints (ε := toDisjointSpread X W m) (j := ULiftHom.objUp I)
    (Q := fun J => (clusterTuples X (ULiftHom.objDown J)).points)
    (δ := fun f => Prestack.Hom.points (clusterTuples.diagonal X (ULiftHom.down.map f)))
    (fun J => isPullback_dgPointBase X W _ rfl) (fun f => ?_) hs fun J x hx => ?_
  · exact (isPullback_dgPointBase X W _ _).w.symm
  · obtain ⟨f, hf, hu⟩ := hu (ULiftHom.objDown J) x hx
    exact ⟨⟨f⟩, hf, fun g hg => ULift.ext _ _ (hu g.down hg)⟩

end FurtherNotions

end
