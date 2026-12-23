/-
Lemmas only: at regular paths near the complex structure the auxiliary pairs are unit lens paths.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.Proofs.LensUnits
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.UnitLensPaths
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.AuxPairs
import Canon.Lemmas.FloerAnalysis.SURG.TriangleInstance

/-!
# Unit lens paths of the auxiliary pairs

At regular paths near the complex structure each lens of a pair of the auxiliary quadruple has one
disc.  So for every system of orientations of the pair the path is a unit lens path: every lens
counts a unit (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Section 9.1, with signs).

## Main results

* `FloerTheory.SignedRectangles.eventually_isUnitLensPath`: units at all lenses.
-/

open Set Filter Topology Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily
  FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Isotopy FloerAnalysis.Surgery.TriangleFrame
open FloerAnalysis.Degeneration (Gen Cls Disc exponent exponent_apply)
open FloerAnalysis.Isotopy.LensTable (IsFlip)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerTheory.SignedRectangles

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} (F : TriangleFrame S t) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (hε20 : ε < 1 / 20)
  (hr : ε ≤ F.radius) (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hconn : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
  (Δ : MultiAnalyticData (F.auxQuadruple hε hε' (hε20.trans (by norm_num)) hr hS hconn))

include Δ in
/-- **Every auxiliary pair has units at its lenses.**  Near the complex structure a regular path
is, for every system of orientations of the pair, a unit lens path. -/
theorem eventually_isUnitLensPath [Fact (1 ≤ (3 : ℝ≥0∞))] {a b : Fin 4} (hab : a < b)
    (Λ : Type*) [CommRing Λ] :
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin (t + 1) → ℂ) (SymmetricProductSpace S (t + 1))) in
        𝓝[{K | (Δ.pairData a b hab.ne).IsPath K}]
          complexStructurePath (d := t + 1) (SymmetricProductSpace S (t + 1)),
      PointedDiagram.IsMinusRegular
          ((F.auxQuadruple hε hε' (hε20.trans (by norm_num)) hr hS hconn).pair a b hab.ne)
          3 K →
        ∀ o : CoherentOrientation {K | (Δ.pairData a b hab.ne).IsPath K}
            (torus (range ∘ F.auxFamilies hε hε' a)) (torus (range ∘ F.auxFamilies hε hε' b)),
          IsUnitLensPath F hε hε' (hε20.trans (by norm_num)) hr hS hconn (0 : Λ) a b hab.ne
            fun x y (d : Disc (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) K x y) =>
              o.diskSign (x := x) (y := y) K d.1.1 d.2.1 := by
  classical
  -- the instance of the tables
  let : DecidableEq (Fin t) := fun i j => Classical.propDecidable (i = j)
  have hε8 : ε < 1 / 8 := by linarith
  have hε4 : ε < 1 / 4 := by linarith
  let Q := F.auxQuadruple hε hε' hε8 hr hS hconn
  let D := Q.pair a b hab.ne
  obtain ⟨T, hT⟩ := F.exists_isAuxTable hε hε' hε20 hr hab
  let α := F.auxFamilies hε hε' a
  let β := F.auxFamilies hε hε' b
  have hd := F.isCurveFamily_auxFamilies hε hε' (by linarith) hr a
  have hW : range D.w ⊆ F.auxMarked ε a b := by
    rintro _ ⟨m, rfl⟩
    exact mem_insert _ _
  have hflat : ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y) f,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      ∀ q ∈ F.auxMarked ε a b, f q = f F.base := fun x y φ f hf =>
    F.apply_auxMarked_eq hε hε' hε4 hr φ hf
  filter_upwards [eventually_isUnit_lensSign (D := D) (T := T) (e := Sum.inl) Sum.inl_injective
      hT.quarter hT.quarter_other rfl hW (fun x => hT.choice hd x.2)
      (fun x y φ f hf h0 q hq => (hflat x y φ f hf q hq).trans (h0 ⟨0, one_pos⟩))
      (fun h => Nat.succ_le_succ (Fin.pos h.some))
      (fun n => (hT.region n).symm ▸
        ((F.isBandFamily_auxBand hε hε20 hab).isBand n.1).nonempty_homeomorph_closure_lenses n.2)
      (Δ.pairData a b hab.ne) ℤ, eventually_mem_nhdsWithin] with K hlens hK hreg o
  obtain ⟨hbase, hbase'⟩ := F.auxPoints_base ε a b
  have hnotMem := F.auxPoints_notMem hε hε' hε8 hr
  have hoffw : ∀ k, F.auxPoints ε k ∈ offCurves (range ∘ α) (range ∘ β) :=
    fun k h => h.elim (hnotMem k a) (hnotMem k b)
  have hnonneg : ∀ (x y : D.Generator) (d : Disc α β K x y) f,
      IsDomain (range ∘ α) (range ∘ β) d.1.1 (f : S → ℤ) →
      ∀ q ∈ offCurves (range ∘ α) (range ∘ β), 0 ≤ f q := fun x y d f hf q hq => by
    obtain ⟨v, hv, -⟩ := id d.2.2
    exact GLUA.isClassMultiplicity_nonneg (Δ.pairData a b hab.ne).toNearlySymmetricData hK
      hv hq ((hf q hq _).2 rfl)
  obtain ⟨hu₀, hu₁⟩ := auxValues_apply t (0 : Λ)
  have hodd : ∀ (y x : D.Generator) i s, IsFlip T Sum.inl y.1 x.1 i →
      Odd (Nat.card {d : Disc α β K y x //
        IsDomain (range ∘ α) (range ∘ β) d.1.1 (T.spread (Pi.single (i, s) 1))}) :=
    fun y x i s h => (hlens hreg y x i s h).1.symm.subst (motive := Odd) odd_one
  -- with the value zero at the basepoint the discs with a weight are the discs of lenses
  have hfinite : ∀ x y : D.Generator,
      (support (Weighted.discWeight (auxValues t (0 : Λ)) α β (F.auxPoints ε) K
        (x := x) (y := y))).Finite := fun x y => by
    refine (Set.finite_iUnion fun n : Fin t × Bool => ?_ : Set.Finite
      (⋃ n : Fin t × Bool, {d : Disc α β K x y |
        IsDomain (range ∘ α) (range ∘ β) d.1.1 (T.spread (Pi.single n 1)) ∧
          IsFlip T Sum.inl x.1 y.1 n.1})).subset fun d hne => ?_
    · by_cases hn : IsFlip T Sum.inl x.1 y.1 n.1
      · refine Set.Finite.subset (Set.finite_of_ncard_ne_zero ?_) fun d hd => hd.1
        exact (Nat.card_coe_set_eq _) ▸ (hodd x y n.1 n.2 hn).pos.ne'
      · exact Set.finite_empty.subset fun d hd => hn hd.2
    · obtain ⟨f, hf⟩ := exists_isDomain d.1.1
      have hf0 : f F.base = 0 := by
        have hnn := hnonneg x y d f hf _ (hoffw (auxBaseIndex t))
        have he := exponent_apply (α := α) (β := β) (w := F.auxPoints ε) hoffw
          ((hf _ (hoffw (auxBaseIndex t)) _).2 rfl)
        by_contra h
        refine hne (Finset.prod_eq_zero (Finset.mem_univ (auxBaseIndex t)) ?_)
        rw [hu₀, zero_pow]
        rw [hbase] at hnn he
        omega
      obtain ⟨i, s, heq, hflip⟩ := LensTable.exists_single_of_index_one (D := D) (x := y) (y := x)
        Sum.inl_injective
        hT.quarter hT.quarter_other rfl (fun z => hT.choice hd z.2) d.1.2 hf
        (fun q hq => (hflat x y _ f hf q hq).trans hf0) (hnonneg x y d f hf) rfl
      exact mem_iUnion.2 ⟨(i, s), fun q hq n => heq hq ▸ hf q hq n, hflip⟩
  refine ⟨T, hT,
    { injective := Sum.inl_injective
      quarter := hT.quarter
      quarter_other := hT.quarter_other
      k_eq := rfl
      choice := fun x => hT.choice hd x.2
      flat := fun x y φ f hf q hq => (hflat x y φ f hf q hq).trans (congrArg f hbase.symm)
      base_mem := hbase'
      off := hoffw
      nilpotent := hu₀.symm ▸ IsNilpotent.zero
      value_one := hu₁
      finite := hfinite
      nonneg := hnonneg
      odd := hodd }, fun y x i σ h => ?_⟩
  have hu := (hlens hreg y x i σ h).2 _ (fun _ hP => hP) o
  simp only [Int.cast_id] at hu
  exact hu

end FloerTheory.SignedRectangles

end
