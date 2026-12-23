/-
Continuation maps of diagrams of genus zero.
-/
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws
import Canon.Lemmas.FloerAnalysis.Naturality.CountedMaps
import Canon.Lemmas.FloerAnalysis.Naturality.GenusZeroStrip
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Canon.Lemmas.FloerAnalysis.TRI.FamilyInterpolation
import Canon.Lemmas.HeegaardFloer.PointModel

/-!
# Continuation in genus zero

The symmetric product of a diagram of genus zero is a point.  So it has one path, the constant
family joins it to itself, and its one strip makes the map of complexes the identity.

## Main results

* `FloerTheory.ContinuationEdge.continuationCount_of_eq_zero`: the count on a point.
* `FloerTheory.ContinuationEdge.exists_bijective_isContinuationMap_of_genus_eq_zero`: the map.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.ContinuationEdge

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- On the zero-fold symmetric product every family is a family of almost complex structures. -/
theorem isAlmostComplexFamily_of_eq_zero (hd : d = 0)
    (K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K := by
  subst hd
  have : Subsingleton (TangentBundle 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0)) :=
    ⟨fun v w => by
      obtain ⟨p, v⟩ := v
      obtain ⟨p', w⟩ := w
      obtain rfl : p = p' := Subsingleton.elim _ _
      exact congrArg _ (Subsingleton.elim (α := Fin 0 → ℂ) v w)⟩
  exact ⟨fun _ _ _ _ _ => Subsingleton.elim (α := Fin 0 → ℂ) _ _, contMDiffOn_of_subsingleton⟩

/-- On the zero-fold symmetric product every family is regular. -/
theorem isRegularStripFamily_of_eq_zero (hd : d = 0) (a b : Fin d → Set S)
    (K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    IsRegularStripFamily a b K := by
  subst hd
  exact GenusZeroStrip.isRegularStripFamily a b K

/-- **The count on a point**: the constant strip is the one strip, of multiplicity zero. -/
theorem continuationCount_of_eq_zero (hd : d = 0) (a b : Fin d → Set S) (z : S)
    (K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (x y : SymmetricProductSpace S d) (n : ℤ) :
    continuationCount a b z K x y n = if n = 0 then 1 else 0 := by
  subst hd
  have hW : IsWhitneyDisk (torus a) (torus b) x y (PointModel.disk SymmetricProductSpace.mk) :=
    PointModel.isWhitneyDisk_disk SymmetricProductSpace.mk a b x y
  unfold continuationCount
  split_ifs with hn
  · subst hn
    rw [Set.ncard_eq_one.2 ⟨PointModel.disk SymmetricProductSpace.mk, ?_⟩, Nat.cast_one]
    refine Set.ext fun u => ⟨fun _ => PointModel.disk_eq _ u, ?_⟩
    rintro rfl
    exact ⟨Quot.mk _ ⟨_, hW⟩, PointModel.hasClassMaslovIndex_iff _ a b _,
      PointModel.hasClassMultiplicity_iff _ a b z _, isAlmostComplexFamily_of_eq_zero rfl K, hW,
      rfl, contMDiffOn_of_subsingleton, fun _ _ => Subsingleton.elim (α := Fin 0 → ℂ) _ _⟩
  · refine (congrArg Nat.cast ((congrArg Set.ncard
      (Set.eq_empty_of_forall_notMem fun u hu => ?_)).trans
      (Set.ncard_empty _))).trans Nat.cast_zero
    obtain ⟨φ, -, hm, -⟩ := hu
    exact hn ((hm 0).1 ((PointModel.hasClassMultiplicity_iff _ a b z φ 0).2 rfl)).symm

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o) {f : Flavour}
  {s : Manifold.VectorFieldClass (𝓡 3) Y}

omit [CompactSpace Y] in
/-- **Continuation in genus zero**: between two paths of the data there is a continuation map,
which is the identity. -/
theorem exists_bijective_isContinuationMap_of_genus_eq_zero (h0 : D.genus = 0)
    {J J' : D.StructurePath}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J) :
    ∃ m, IsContinuationMap D univ f s J J' m ∧ Function.Bijective m := by
  classical
  have hd : D.genus + 1 - 1 = 0 := by omega
  have : Subsingleton D.SymProduct := ⟨fun x y => by
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective y
    exact congrArg _ (funext fun k => (Fin.cast hd k).elim0)⟩
  have : Subsingleton (Fin (D.genus + 1 - 1) → ℂ) :=
    ⟨fun a b => funext fun k => (Fin.cast hd k).elim0⟩
  obtain rfl : J = J' := funext fun r => funext fun x => ContinuousLinearMap.ext fun v =>
    Subsingleton.elim (α := Fin (D.genus + 1 - 1) → ℂ) _ _
  have hs : Subsingleton ↥(D.spinGenerators s) :=
    ⟨fun a b => Subtype.ext (Subtype.ext (Subsingleton.elim a.1.1 b.1.1))⟩
  obtain ⟨J₀, hdata, -⟩ := D.exists_isNearlySymmetric
  have hK : continuationChainMap D f s (fun r _ => J r) = LinearMap.id := by
    refine Finsupp.lhom_ext fun q r => Finsupp.ext fun q' => ?_
    obtain ⟨x, i⟩ := q
    obtain ⟨y, k⟩ := q'
    have hfin : FlavourLevels.IsSummable (fun (x y : ↥(D.spinGenerators s)) =>
        continuationCount (range ∘ D.lower) (range ∘ D.upper) D.basepoint (fun r _ => J r)
          x.1.1 y.1.1) f.levels :=
      FlavourLevels.isSummable_of_finite (fun a b => (Set.finite_singleton (0 : ℤ)).subset
        fun n hn => not_not.1 fun hne : n ≠ 0 => hn <| by
          simp only [continuationCount_of_eq_zero hd, if_neg hne]) _
    rw [continuationChainMap_eq_levelMap,
      FlavourLevels.levelMap_single_apply hfin, continuationCount_of_eq_zero hd,
      LinearMap.id_apply, Finsupp.single_apply]
    simp only [Prod.ext_iff, sub_eq_zero, Subsingleton.elim x y, true_and, Subtype.ext_iff]
    split_ifs <;> simp
  exact ⟨LinearMap.id, ⟨1, fun r _ => J r, ⟨isAlmostComplexFamily_of_eq_zero hd _, fun r hr _ =>
      ⟨⟨⟨hdata, isNearlySymmetricPathFor_const hJ hr⟩, mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩⟩,
    isRegularStripFamily_of_eq_zero hd _ _ _, hK ▸ FloerAnalysis.InducesOnHomology.id⟩,
    Function.bijective_id⟩

end FloerTheory.ContinuationEdge

end
