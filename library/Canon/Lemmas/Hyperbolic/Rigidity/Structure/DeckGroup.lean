/-
The deck group of a hyperbolic manifold of finite volume.
-/
import Canon.Lemmas.Hyperbolic.CompleteQuotientStructure
import Canon.Lemmas.Hyperbolic.GeometricNearness.Isometry
import Canon.Lemmas.Hyperbolic.HalfSpaceModelTransitive
import Canon.Lemmas.Hyperbolic.Rigidity.KillingHopf
import Canon.Lemmas.Hyperbolic.Rigidity.DeckIsometries
import Canon.Lemmas.Hyperbolic.Rigidity.QuotientVolume
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Lattice
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.LinearRep
import Canon.Lemmas.Hyperbolic.Rigidity.Structure.VolumeComparison

/-!
# The deck group of a hyperbolic manifold of finite volume

For the hyperbolic structure that an isometric covering of finite volume defines, the sets that
the covering maps injectively have bounded measure. So the deck group is a torsion-free lattice,
and, in dimension at least two, only the identity commutes with it.

* `Hyperbolic.ManifoldStructure.exists_measure_le_of_hasFiniteVolume`.
* `Hyperbolic.ManifoldStructure.isTorsionFreeLattice_deckGroup`.
* `Hyperbolic.ManifoldStructure.apply_eq_of_commute_deck`.
-/

open Set Metric Topology MeasureTheory
open scoped ENNReal

noncomputable section

namespace Hyperbolic.ManifoldStructure

open HalfSpaceModel (euclidPoint)
open HyperboloidCoord.KillingHopf (deckGroup)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  {p : HalfSpaceModel n → M}

omit [T2Space M] [SecondCountableTopology M] in
/-- A deck transformation with a fixed point is the identity. -/
theorem eq_one_of_deck_apply_eq_self (hp : IsIsometricCovering (d := n + 1) p)
    {g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n} (hg : g ∈ deckGroup p) {x : HalfSpaceModel n}
    (hx : g x = x) : g = 1 := by
  have : PreconnectedSpace (HalfSpaceModel n) :=
    HalfSpaceModel.isModel_coord.toHomeomorph.symm.surjective.denseRange.preconnectedSpace
      HalfSpaceModel.isModel_coord.toHomeomorph.symm.continuous
  exact IsometryEquiv.ext fun z => congrFun (hp.isCoveringMap.eq_of_comp_eq g.continuous
    continuous_id (funext fun w => hg w) x hx) z

omit [T2Space M] [SecondCountableTopology M] in
/-- Only finitely many deck transformations move a point by at most a given amount. -/
theorem finite_deck_dist_le [T1Space M] (hp : IsIsometricCovering (d := n + 1) p)
    (x : HalfSpaceModel n) (R : ℝ) : {g | g ∈ deckGroup p ∧ dist (g x) x ≤ R}.Finite := by
  have hcov : IsCoveringMap p := hp.isCoveringMap
  refine Set.Finite.of_finite_image
    ((hcov.finite_fiber_inter_closedBall (p x) x R).subset ?_) (f := fun g => g x) ?_
  · rintro _ ⟨g, ⟨hg, hd⟩, rfl⟩
    exact ⟨hg x, hd⟩
  · intro g hg g' hg' h
    have h1 : (g'⁻¹ * g) x = x := by
      rw [IsometryEquiv.mul_apply, show g x = g' x from h, IsometryEquiv.inv_apply_self]
    exact (inv_mul_eq_one.1 (eq_one_of_deck_apply_eq_self hp
      ((deckGroup p).mul_mem ((deckGroup p).inv_mem hg'.1) hg.1) h1)).symm

variable [MeasurableSpace (HalfSpaceModel n)] [BorelSpace (HalfSpaceModel n)]

/-- A chart read in the covering preserves the Hausdorff measure of the subsets of a measurable
set on which the covering is injective. -/
theorem measure_le_chart_image (hp : IsIsometricCovering (d := n + 1) p)
    {φ : OpenPartialHomeomorph M (Space (n + 1))} (hφ : φ ∈ (ofCovering hp).atlas)
    {B A : Set (HalfSpaceModel n)} (hB : MeasurableSet B) (hinj : InjOn p B) (hAB : A ⊆ B)
    (hA : A ⊆ p ⁻¹' φ.source) :
    (μHE[n + 1] : Measure (HalfSpaceModel n)) A ≤
      (μHE[n + 1] : Measure (HalfSpaceModel n)) ((fun a => φ (p a)) '' A) := by
  set f : HalfSpaceModel n → HalfSpaceModel n := fun a => φ (p a) with hf
  set U := p ⁻¹' φ.source with hU
  have hUo : IsOpen U := φ.open_source.preimage hp.isCoveringMap.continuous
  have hloc : ∀ a : U, ∃ W : Set (HalfSpaceModel n), IsOpen W ∧ (a : HalfSpaceModel n) ∈ W ∧
      W ⊆ U ∧ ∃ g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, ∀ b ∈ W, f b = g b := by
    rintro ⟨a, ha⟩
    obtain ⟨e, he, has, hev⟩ := exists_chart_ofCovering hp a
    obtain ⟨g, hg⟩ := (ofCovering hp).compatible e he φ hφ (p a) ⟨has, ha⟩
    obtain ⟨W, hW, hWo, haW⟩ := _root_.eventually_nhds_iff.1
      ((hp.isCoveringMap.continuous.continuousAt.eventually hg).and
        (hev.and (hUo.mem_nhds ha)))
    refine ⟨W, hWo, haW, fun b hb => (hW b hb).2.2, g, fun b hb => ?_⟩
    show φ (p b) = g b
    rw [(hW b hb).1, (hW b hb).2.1]
    rfl
  choose W hWo haW hWU g hg using hloc
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable W hWo
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  have hTne : T.Nonempty := by
    rcases T.eq_empty_or_nonempty with rfl | h
    · have : a₀ ∈ ⋃ a : U, W a := mem_iUnion.2 ⟨⟨a₀, hA ha₀⟩, haW _⟩
      rw [← hTU] at this
      simp at this
    · exact h
  obtain ⟨e, rfl⟩ := hT.exists_eq_range hTne
  simp only [biUnion_range] at hTU
  set P : ℕ → Set (HalfSpaceModel n) := fun k => B ∩ disjointed (fun j => W (e j)) k with hP
  have hPm : ∀ k, MeasurableSet (P k) := fun k =>
    hB.inter (MeasurableSet.disjointed (fun j => (hWo _).measurableSet) k)
  have hPW : ∀ k, P k ⊆ W (e k) := fun k => inter_subset_right.trans (disjointed_subset _ k)
  have hAP : A = ⋃ k, A ∩ P k := by
    refine (inter_eq_left.2 fun a ha => ?_).symm.trans (inter_iUnion _ _)
    rw [hP, ← inter_iUnion, iUnion_disjointed, hTU]
    exact ⟨hAB ha, mem_iUnion.2 ⟨⟨a, hA ha⟩, haW _⟩⟩
  set μ := (μHE[n + 1] : Measure (HalfSpaceModel n)) with hμ
  have himg : ∀ k, f '' P k = g (e k) '' P k := fun k => image_congr fun b hb => hg _ b (hPW k hb)
  have hfm : ∀ k, MeasurableSet (f '' P k) := fun k => by
    rw [himg]
    exact (g (e k)).toHomeomorph.toMeasurableEquiv.measurableSet_image.2 (hPm k)
  have hfinj : InjOn f (B ∩ U) := fun a ha b hb h =>
    hinj ha.1 hb.1 (φ.injOn ha.2 hb.2 h)
  have hPB : ∀ k, P k ⊆ B ∩ U := fun k => fun b hb => ⟨hb.1, hWU _ (hPW k hb)⟩
  have hdisj : Pairwise fun i j => Disjoint (f '' P i) (f '' P j) := fun i j hij => by
    refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    have : b = a := hfinj (hPB j hb) (hPB i ha) hba
    subst this
    exact disjoint_left.1 (disjoint_disjointed (fun j => W (e j)) hij) ha.2 hb.2
  calc μ A ≤ ∑' k, μ (A ∩ P k) := (measure_mono hAP.subset).trans (measure_iUnion_le _)
    _ = ∑' k, μ (f '' (A ∩ P k)) := by
        refine tsum_congr fun k => ?_
        rw [image_congr (f := f) (g := g (e k)) fun b hb => hg _ b (hPW k hb.2)]
        exact ((g (e k)).isometry.euclideanHausdorffMeasure_image _).symm
    _ ≤ ∑' k, μ.restrict (f '' A) (f '' P k) := ENNReal.tsum_le_tsum fun k => by
        rw [Measure.restrict_apply (hfm k)]
        exact measure_mono ((image_inter_subset f A (P k)).trans_eq (inter_comm _ _))
    _ = μ.restrict (f '' A) (⋃ k, f '' P k) := (measure_iUnion hdisj hfm).symm
    _ ≤ μ (f '' A) := (measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ _)

/-- In a manifold of finite volume the measurable sets that the covering maps injectively have
bounded measure. -/
theorem exists_measure_le_of_hasFiniteVolume (hp : IsIsometricCovering (d := n + 1) p)
    (hv : (ofCovering hp).HasFiniteVolume) :
    ∃ V : ℝ≥0∞, V ≠ ⊤ ∧ ∀ B : Set (HalfSpaceModel n), MeasurableSet B → InjOn p B →
      (μHE[n + 1] : Measure (HalfSpaceModel n)) B ≤ V := by
  obtain ⟨c, hc, hcs, hcu, hct⟩ := hv
  obtain ⟨C, hC, hle⟩ := HalfSpaceModel.exists_hausdorffMeasure_le_density (n := n)
  refine ⟨_, ENNReal.mul_ne_top hC hct.ne, fun B hB hinj => ?_⟩
  set μ := (μHE[n + 1] : Measure (HalfSpaceModel n)) with hμ
  have : Countable c := hc.to_subtype
  calc μ B ≤ μ (⋃ q : c, B ∩ p ⁻¹' q.1.2) := by
        refine measure_mono fun b hb => ?_
        obtain ⟨q, hq, hbq⟩ := mem_iUnion₂.1 (hcu ▸ mem_univ (p b) : p b ∈ ⋃ q ∈ c, q.2)
        exact mem_iUnion.2 ⟨⟨q, hq⟩, hb, hbq⟩
    _ ≤ ∑' q : c, μ (B ∩ p ⁻¹' q.1.2) := measure_iUnion_le _
    _ ≤ ∑' q : c, C * (volume.withDensity fun z : EuclideanSpace ℝ (Fin (n + 1)) =>
        ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹) (Space.coord '' (q.1.1 '' q.1.2)) := by
      refine ENNReal.tsum_le_tsum fun q => ?_
      obtain ⟨hq1, hq2⟩ := hcs q.1 q.2
      refine (measure_le_chart_image hp hq1 hB hinj inter_subset_left fun b hb =>
        hq2 hb.2).trans ((measure_mono ?_).trans (hle (q.1.1 '' q.1.2)))
      rintro _ ⟨b, hb, rfl⟩
      exact ⟨p b, hb.2, rfl⟩
    _ = _ := ENNReal.tsum_mul_left

omit [MeasurableSpace (HalfSpaceModel n)] [BorelSpace (HalfSpaceModel n)] in
/-- **The deck group of a hyperbolic manifold of finite volume is a torsion-free lattice.** -/
theorem isTorsionFreeLattice_deckGroup (hp : IsIsometricCovering (d := n + 1) p)
    (hv : (ofCovering hp).HasFiniteVolume) :
    HalfSpaceModel.IsTorsionFreeLattice (deckGroup p) := by
  let _ : MeasurableSpace (HalfSpaceModel n) := borel _
  have : BorelSpace (HalfSpaceModel n) := ⟨rfl⟩
  refine ⟨fun g hg x hx => eq_one_of_deck_apply_eq_self hp hg hx,
    fun x R => finite_deck_dist_le hp x R, fun δ hδ => ?_⟩
  obtain ⟨o⟩ : Nonempty (HalfSpaceModel n) :=
    ⟨⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩⟩
  set μ := (μHE[n + 1] : Measure (HalfSpaceModel n)) with hμ
  set v := μ (ball o (δ / 2)) with hv'
  have hv0 : v ≠ 0 := (HalfSpaceModel.hausdorffMeasure_ball_pos o (half_pos hδ)).ne'
  obtain ⟨V, hV, hle⟩ := exists_measure_le_of_hasFiniteVolume hp hv
  obtain ⟨N, hN⟩ : ∃ N : ℕ, V < (N : ℝ≥0∞) * v := ENNReal.exists_nat_mul_gt hv0 hV
  refine ⟨N, fun s hthick hsep => ?_⟩
  by_contra! hs
  have key : ∀ x ∈ s, ∀ y ∈ s, ∀ a ∈ ball x (δ / 2), ∀ b ∈ ball y (δ / 2),
      p a = p b → x = y ∧ a = b := fun x hx y hy a ha b hb h => by
    obtain ⟨γ', hγa, hγ'⟩ := hp.exists_deck a b h
    let γ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n := γ'
    have hγ : γ ∈ deckGroup p := hγ'
    have hγb : γ a = b := hγa
    subst hγb
    rw [mem_ball] at ha hb
    have hd : dist ((γ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) x) y < δ := by
      have := dist_triangle ((γ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) x)
        ((γ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) a) y
      rw [IsometryEquiv.dist_eq, dist_comm x a] at this
      linarith
    have hxy : x = y := by_contra fun hne => hd.not_ge (hsep x hx y hy hne γ hγ)
    subst hxy
    have h1 : (γ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) = 1 :=
      by_contra fun hne => hd.not_ge (hthick x hx γ hγ hne)
    exact ⟨rfl, (congrFun (congrArg DFunLike.coe h1) a).symm⟩
  have hinj : InjOn p (⋃ x ∈ s, ball x (δ / 2)) := by
    intro a ha b hb h
    obtain ⟨x, hx, ha⟩ := mem_iUnion₂.1 ha
    obtain ⟨y, hy, hb⟩ := mem_iUnion₂.1 hb
    exact (key x hx y hy a ha b hb h).2
  have hdisj : (s : Set (HalfSpaceModel n)).PairwiseDisjoint fun x => ball x (δ / 2) :=
    fun x hx y hy hne => disjoint_left.2 fun a ha hb => hne (key x hx y hy a ha a hb rfl).1
  have hball : ∀ x, μ (ball x (δ / 2)) = v := fun x => by
    obtain ⟨T, rfl⟩ := MulAction.exists_smul_eq (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) o x
    show μ (ball (T o) (δ / 2)) = v
    rw [← T.image_ball]
    exact T.isometry.euclideanHausdorffMeasure_image _
  have h := hle _ (s.measurableSet_biUnion fun x _ => measurableSet_ball) hinj
  rw [measure_biUnion_finset hdisj fun x _ => measurableSet_ball,
    Finset.sum_congr rfl fun x _ => hball x, Finset.sum_const, nsmul_eq_mul] at h
  refine (hN.trans_le ?_).not_ge h
  gcongr

omit [MeasurableSpace (HalfSpaceModel n)] [BorelSpace (HalfSpaceModel n)] in
/-- In dimension at least two an isometry of hyperbolic space that commutes with the deck group
of a manifold of finite volume is the identity. -/
theorem apply_eq_of_commute_deck {k : ℕ} {p : HalfSpaceModel (k + 1) → M}
    (hp : IsIsometricCovering (d := k + 1 + 1) p) (hv : (ofCovering hp).HasFiniteVolume)
    (T : HalfSpaceModel (k + 1) ≃ᵢ HalfSpaceModel (k + 1))
    (hT : ∀ S ∈ deckGroup p, ∀ x, T (S x) = S (T x)) (x : HalfSpaceModel (k + 1)) :
    T x = x := by
  let _ : MeasurableSpace (HalfSpaceModel (k + 1)) := borel _
  have : BorelSpace (HalfSpaceModel (k + 1)) := ⟨rfl⟩
  set Γ := deckGroup p with hΓ
  have hfree : ∀ S ∈ Γ, ∀ z, S z = z → S = 1 := fun S hS z hz =>
    eq_one_of_deck_apply_eq_self hp hS hz
  have hprop : ∀ (o : HalfSpaceModel (k + 1)) (r : ℝ),
      {S : HalfSpaceModel (k + 1) ≃ᵢ HalfSpaceModel (k + 1) | S ∈ Γ ∧ dist o (S o) ≤ r}.Finite :=
    fun o r => (finite_deck_dist_le hp o r).subset fun S hS =>
      ⟨hS.1, by rw [dist_comm]; exact hS.2⟩
  obtain ⟨o⟩ : Nonempty (HalfSpaceModel (k + 1)) :=
    ⟨⟨EuclideanSpace.single (Fin.last (k + 1)) 1, by simp⟩⟩
  have : Countable Γ := by
    refine ((Set.countable_iUnion fun j : ℕ => (hprop o j).countable).mono
      (s₁ := (Γ : Set (HalfSpaceModel (k + 1) ≃ᵢ HalfSpaceModel (k + 1)))) fun S hS => ?_).to_subtype
    obtain ⟨j, hj⟩ := exists_nat_ge (dist o (S o))
    exact Set.mem_iUnion.2 ⟨j, hS, hj⟩
  have hsep : ∀ z : HalfSpaceModel (k + 1), ∃ W : Set (HalfSpaceModel (k + 1)), IsOpen W ∧ z ∈ W ∧
      ∀ S ∈ Γ, S ≠ 1 → Disjoint (S '' W) W := fun z => by
    obtain ⟨φ, -, -, hev⟩ := exists_chart_ofCovering hp z
    obtain ⟨W, hW, hWo, hzW⟩ := _root_.eventually_nhds_iff.1 hev
    refine ⟨W, hWo, hzW, fun S hS hS1 => disjoint_left.2 ?_⟩
    rintro _ ⟨a, ha, rfl⟩ hb
    refine hS1 (hfree S hS a ?_)
    exact (hW _ hb).symm.trans ((congrArg φ (hS a)).trans (hW _ ha))
  obtain ⟨V, hV, hle⟩ := exists_measure_le_of_hasFiniteVolume hp hv
  set ν := (μHE[k + 1 + 1] : Measure (HalfSpaceModel (k + 1))) with hν
  refine dist_eq_zero.1 (HyperboloidCoord.apply_eq_of_commute_of_finite_covolume
    HalfSpaceModel.isModel_coord.cosh_dist HalfSpaceModel.exists_unit_orthogonal
    HalfSpaceModel.coord_surjective Γ ν
    (fun S _ A _ => S.isometry.euclideanHausdorffMeasure_image A) hsep hprop
    (HalfSpaceModel.hausdorffMeasure_ball_pos o one_pos).ne' (fun z => ?_) hV
    (fun B hB hd => hle B hB fun a ha b hb h => ?_) T T.isometry (fun S hS => hT S hS) x)
  · obtain ⟨R, rfl⟩ := MulAction.exists_smul_eq
      (HalfSpaceModel (k + 1) ≃ᵢ HalfSpaceModel (k + 1)) o z
    show _ ≤ ν (ball (R o) 1)
    rw [← R.image_ball, R.isometry.euclideanHausdorffMeasure_image]
  · obtain ⟨S, hS, hmem⟩ := hp.exists_deck a b h
    by_cases hS1 : (S : HalfSpaceModel (k + 1) ≃ᵢ HalfSpaceModel (k + 1)) = 1
    · exact (congrFun (congrArg DFunLike.coe hS1) a).symm.trans hS
    · exact absurd hb (disjoint_left.1 (hd S hmem hS1) ⟨a, ha, hS⟩)

end Hyperbolic.ManifoldStructure
