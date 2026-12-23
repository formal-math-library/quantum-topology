/-
The total plus homology of a diagram as the sum over the Spin^c classes of its generators.
-/
import Canon.HeegaardFloer.RelativeGrading
import Canon.Lemmas.FloerAnalysis.Diagram.AnalyticAdmissible
import Canon.Lemmas.FloerAnalysis.Fix.PolynomialHomologyMap
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.KnotFloer.SurgeryFormula.BasisMaps
import Canon.Lemmas.KnotFloer.SurgeryFormula.SpinSplit.Basic

/-!
# Splitting by the `Spin^c` classes

When the counts of disks vanish between the parts of a partition of the generators, the homology
of a flavour is the direct sum over the parts.  With the parts the generators of the `Spin^c`
classes, the pieces of one diagram give the total plus homology and the homology of each class.

## Main results

* `KnotFloer.SurgeryFormula.nonempty_levelHomology_partition`: the splitting for levels.
* `KnotFloer.SurgeryFormula.nonempty_levelHomology_equiv`: bijections of generators that keep the
  counts.
* `KnotFloer.SurgeryFormula.isTotalPlusHomology_and_isSpinPlusHomology`: the pieces of one
  admissible diagram give all groups.
* `KnotFloer.SurgeryFormula.isSpinPlusHomology_congr`,
  `KnotFloer.SurgeryFormula.isTotalPlusHomology_congr`: both depend on the module up to
  isomorphism.
-/

noncomputable section

open scoped Manifold ContDiff DirectSum Polynomial

namespace KnotFloer.SurgeryFormula

open HeegaardFloer

section Levels

variable {R : Type*} [CommRing R] {G ι : Type*} [Fintype ι] [DecidableEq ι] {L : Set ℤ}
  {c : G → G → ℤ → R} {S : ι → Set G}

/-- Counts that vanish between the parts of a partition of the generators split the homology of
the levels. -/
theorem nonempty_levelHomology_partition
    (hcomm : Commute (lowerLevel R G L) (levelDifferential c L))
    (hS : ∀ x, ∃! i, x ∈ S i)
    (hc : ∀ i x y n, x ∈ S i → y ∉ S i → c x y n = 0) :
    Nonempty (levelHomology c L ≃ₗ[R[X]]
      ⨁ i, levelHomology (fun x y : S i => c x y) L) := by
  classical
  let f : ∀ i, S i × L → G × L := fun i => Prod.map Subtype.val id
  have hf : ∀ i, Function.Injective (f i) := fun i =>
    Subtype.val_injective.prodMap Function.injective_id
  refine nonempty_homology_partition hcomm f ⟨?_, fun p => ?_⟩ (fun i => ?_) fun i => ?_
  · rintro ⟨i, x, k⟩ ⟨j, y, l⟩ h
    obtain ⟨hxy, rfl⟩ : (x : G) = y ∧ k = l := Prod.ext_iff.1 h
    obtain rfl : i = j := (hS x).unique x.2 (hxy ▸ y.2)
    rw [Subtype.ext hxy]
  · obtain ⟨i, hi, -⟩ := hS p.1
    exact ⟨⟨i, ⟨p.1, hi⟩, p.2⟩, rfl⟩
  · intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, Finsupp.mapDomain_add, ha, hb]
    | single p r =>
      obtain ⟨x, k⟩ := p
      simp only [lowerLevel, Finsupp.linearCombination_single, Finsupp.mapDomain_single, f,
        Prod.map_apply, id_eq]
      rw [Finsupp.mapDomain_smul]
      split_ifs
      · simp [Finsupp.mapDomain_single]
      · simp
  · intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, Finsupp.mapDomain_add, ha, hb]
    | single p r =>
      obtain ⟨x, k⟩ := p
      simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.mapDomain_single]
      rw [Finsupp.mapDomain_smul]
      congr 1
      let T : G × L → (G × L →₀ R) := fun q => Finsupp.single q (c x q.1 ((k : ℤ) - q.2))
      have h1 := AddMonoidHom.map_finsum_of_injective
        (Finsupp.mapDomain.addMonoidHom (M := R) (f i)) (Finsupp.mapDomain_injective (hf i))
        fun q : S i × L => Finsupp.single q (c x q.1 ((k : ℤ) - q.2))
      simp only [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single] at h1
      rw [h1]
      show ∑ᶠ q, T (f i q) = ∑ᶠ q, T q
      rw [← finsum_mem_range (hf i), ← finsum_mem_univ T]
      refine finsum_mem_inter_support_eq' T _ _ fun q hq => iff_of_true ?_ trivial
      by_contra hr
      have hy : q.1 ∉ S i := fun h => hr ⟨⟨⟨q.1, h⟩, q.2⟩, rfl⟩
      exact hq (Finsupp.single_eq_zero.2 (hc i x q.1 _ x.2 hy))

/-- On the levels from zero up, the differential of counts that vanish in negative degrees
commutes with the lowering of the level. -/
private theorem commute_of_levels_nonneg [Finite G] (hL : ∀ k, k ∈ L ↔ 0 ≤ k)
    (hc : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel R G L) (levelDifferential c L) := by
  have hfin : ∀ (x : G) (k : L), (Function.support fun q : G × L =>
      Finsupp.single q (c x q.1 ((k : ℤ) - q.2))).Finite := fun x k => by
    have hi : Function.Injective (Prod.map id Subtype.val : G × L → G × ℤ) :=
      Function.injective_id.prodMap Subtype.val_injective
    refine (((Set.finite_univ : (Set.univ : Set G).Finite).prod
      (Set.finite_Icc (0 : ℤ) k)).preimage hi.injOn).subset
      fun q hq => ⟨trivial, (hL _).1 q.2.2, ?_⟩
    by_contra h
    exact hq (Finsupp.single_eq_zero.2 (hc x q.1 _ (sub_neg.2 (not_le.1 h))))
  have hd : ∀ (x : G) (k : L) (r : R), levelDifferential c L (Finsupp.single (x, k) r) =
      r • ∑ᶠ q : G × L, Finsupp.single q (c x q.1 ((k : ℤ) - q.2)) := fun x k r => by
    simp only [levelDifferential, Finsupp.linearCombination_single]
  have hu : ∀ (y : G) (l : L) (s : R) (h : (l : ℤ) - 1 ∈ L),
      lowerLevel R G L (Finsupp.single (y, l) s) =
        Finsupp.single (y, (⟨(l : ℤ) - 1, h⟩ : L)) s := fun y l s h => by
    simp [lowerLevel, h]
  have hu0 : ∀ (y : G) (l : L) (s : R), (l : ℤ) - 1 ∉ L →
      lowerLevel R G L (Finsupp.single (y, l) s) = 0 := fun y l s h => by
    simp [lowerLevel, h]
  refine LinearMap.ext fun v => ?_
  change lowerLevel R G L (levelDifferential c L v) = levelDifferential c L (lowerLevel R G L v)
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, k⟩ := p
    let A : G × L → (G × L →₀ R) := fun q =>
      lowerLevel R G L (Finsupp.single q (c x q.1 ((k : ℤ) - q.2)))
    have h1 : lowerLevel R G L (∑ᶠ q : G × L, Finsupp.single q (c x q.1 ((k : ℤ) - q.2))) =
        ∑ᶠ q, A q :=
      AddMonoidHom.map_finsum (LinearMap.toAddMonoidHom (lowerLevel R G L)) (hfin x k)
    rw [hd, LinearMap.map_smul, h1]
    by_cases hk : (k : ℤ) - 1 ∈ L
    · rw [hu x k r hk, hd]
      refine congrArg (fun z => r • z) ?_
      let e : G × L → G × L := fun q =>
        (q.1, ⟨(q.2 : ℤ) + 1, (hL _).2 (by have := (hL _).1 q.2.2; omega)⟩)
      have he : Function.Injective e := fun p q h => by
        have h' : (p.2 : ℤ) + 1 = (q.2 : ℤ) + 1 := congrArg (fun z : G × L => (z.2 : ℤ)) h
        have h'' : p.1 = q.1 := (Prod.ext_iff.1 h).1
        exact Prod.ext h'' (Subtype.ext (add_right_cancel h'))
      have h2 : ∑ᶠ q, A (e q) = ∑ᶠ q, A q := by
        rw [← finsum_mem_range he, ← finsum_mem_univ A]
        refine finsum_mem_inter_support_eq' A _ _ fun q hq => iff_of_true ?_ trivial
        by_contra hr
        have hl : (q.2 : ℤ) - 1 ∉ L := fun h =>
          hr ⟨(q.1, ⟨(q.2 : ℤ) - 1, h⟩), Prod.ext rfl (Subtype.ext (sub_add_cancel _ _))⟩
        exact hq (hu0 q.1 q.2 _ hl)
      refine h2.symm.trans (finsum_congr fun q => ?_)
      have hq : ((e q).2 : ℤ) - 1 = q.2 := add_sub_cancel_right _ _
      have hm : ((e q).2 : ℤ) - 1 ∈ L := by
        rw [hq]
        exact q.2.2
      have h3 : ((e q).1, (⟨((e q).2 : ℤ) - 1, hm⟩ : L)) = q := Prod.ext rfl (Subtype.ext hq)
      have h4 : (k : ℤ) - (e q).2 = (k : ℤ) - 1 - q.2 := by
        rw [← hq]
        ring
      refine (hu (e q).1 (e q).2 _ hm).trans ?_
      exact congrArg₂ Finsupp.single h3 (congrArg (c x q.1) h4)
    · have h0 : ∀ q, A q = 0 := fun q => by
        by_cases hl : (q.2 : ℤ) - 1 ∈ L
        · have h5 : (k : ℤ) - q.2 < 0 := by
            have h6 := (hL _).1 hl
            have h7 := mt (hL _).2 hk
            omega
          show lowerLevel R G L (Finsupp.single q (c x q.1 ((k : ℤ) - q.2))) = 0
          rw [hc x q.1 _ h5, Finsupp.single_zero, map_zero]
        · exact hu0 q.1 q.2 _ hl
      have h8 : ∑ᶠ q, A q = 0 := (finsum_congr h0).trans finsum_zero
      rw [hu0 x k r hk, map_zero, h8, smul_zero]

end Levels

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}

/-- A property implied by a generic one is generic. -/
theorem holdsForGenericPath_mono {D : AnalyticDiagram o} {P Q : D.StructurePath → Prop}
    (h : D.HoldsForGenericPath P) (hPQ : ∀ J, P J → Q J) : D.HoldsForGenericPath Q := by
  obtain ⟨U, hUo, hU, G, hG, hd, hP⟩ := h
  exact ⟨U, hUo, hU, G, hG, hd, fun J hJ => hPQ _ (hP J hJ)⟩

/-- The total plus homology is a notion up to isomorphism. -/
theorem isTotalPlusHomology_congr {V W : ModuleCat (ZMod 2)[X]} (h : IsTotalPlusHomology o V)
    (φ : V ≃ₗ[(ZMod 2)[X]] W) : IsTotalPlusHomology o W :=
  let ⟨D, hD, hJ⟩ := h
  ⟨D, hD, holdsForGenericPath_mono hJ fun _ ⟨ψ⟩ => ⟨ψ.trans φ⟩⟩

variable [CompactSpace Y]

/-- The homology of a `Spin^c` structure is a notion up to isomorphism of relatively graded
modules. -/
theorem isSpinPlusHomology_congr {s : Manifold.VectorFieldClass (𝓡 3) Y} {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2)[X] V] [AddCommGroup W] [Module (ZMod 2)[X] W]
    {P : ℤ → AddSubgroup V} {Q : ℤ → AddSubgroup W} (h : IsSpinPlusHomology o s P)
    (hPQ : HasRelativelyGradedEquiv (R := ZMod 2) Q P) : IsSpinPlusHomology o s Q :=
  let ⟨D, hD, hJ⟩ := h
  ⟨D, hD, holdsForGenericPath_mono hJ fun _ ⟨M, hM⟩ =>
    ⟨M, hasRelativelyGradedEquiv_trans hPQ hM⟩⟩

/-- An admissible diagram is weakly admissible for every structure, as `+` asks. -/
theorem isAdmissibleFor_plus {D : AnalyticDiagram o} (hD : D.IsAdmissible)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) : D.IsAdmissibleFor .plus s :=
  ⟨fun h => absurd h (by simp [Flavour.plus]),
    fun _ => FloerAnalysis.AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible hD s⟩

/-- If for a generic path no disk counted joins two classes and the generators of each class `t i`
give the graded module `P i`, then one admissible diagram gives the total plus homology and that
of every class. -/
theorem isTotalPlusHomology_and_isSpinPlusHomology (D : AnalyticDiagram o) (hD : D.IsAdmissible)
    {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → Manifold.VectorFieldClass (𝓡 3) Y)
    (ht : ∀ x, ∃! i, x ∈ D.spinGenerators (t i))
    (V : ι → ModuleCat (ZMod 2)[X]) (P : ∀ i, ℤ → AddSubgroup (V i))
    (h : D.HoldsForGenericPath fun J =>
      (∀ i x y n, x ∈ D.spinGenerators (t i) → y ∉ D.spinGenerators (t i) →
        levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint
          J (x : D.SymProduct) (y : D.SymProduct) n = 0) ∧
      ∀ i, ∃ M : {M : D.Generator → ℤ // D.IsRelativeGrading (D.spinGenerators (t i)) M},
        HasRelativelyGradedEquiv (R := ZMod 2) (P i)
          (D.homologyDegree J .plus (D.spinGenerators (t i)) M)) :
    IsTotalPlusHomology o (ModuleCat.of (ZMod 2)[X] (⨁ i, V i)) ∧
      ∀ i, IsSpinPlusHomology o (t i) (P i) := by
  classical
  refine ⟨⟨D, hD, holdsForGenericPath_mono h fun J ⟨hz, hi⟩ => ?_⟩,
    fun i => ⟨D, isAdmissibleFor_plus hD _, holdsForGenericPath_mono h fun J ⟨_, hi⟩ => hi i⟩⟩
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have : Finite D.Generator := (FloerAnalysis.finite_generators ha hb hab).to_subtype
  let c : ↥(Set.univ : Set D.Generator) → ↥(Set.univ : Set D.Generator) → ℤ → ZMod 2 :=
    fun x y => levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
      D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct)
  have hneg : ∀ x y n, n < 0 → c x y n = 0 := fun x y n hn => if_pos hn
  have hlev : ∀ k : ℤ, k ∈ Flavour.plus.levels ↔ 0 ≤ k := fun k => by
    first
    | exact Iff.rfl
    | simp [Flavour.plus, Flavour.levels]
    | simp [Flavour.plus]
  obtain ⟨Φ⟩ := nonempty_levelHomology_partition (c := c) (L := Flavour.plus.levels)
    (S := fun i => Subtype.val ⁻¹' D.spinGenerators (t i))
    (commute_of_levels_nonneg hlev hneg) (fun x => ht x.1)
    fun i x y n hx hy => hz i x.1 y.1 n hx hy
  have key : ∀ i, Nonempty (levelHomology
      (fun x y : ↥(Subtype.val ⁻¹' D.spinGenerators (t i) : Set ↥(Set.univ : Set D.Generator)) =>
        c x.1 y.1) Flavour.plus.levels ≃ₗ[(ZMod 2)[X]] V i) := fun i => by
    obtain ⟨M, φ, -, -⟩ := hi i
    let E : ↥(Subtype.val ⁻¹' D.spinGenerators (t i) : Set ↥(Set.univ : Set D.Generator)) ≃
        ↥(D.spinGenerators (t i)) :=
      ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, trivial⟩, x.2⟩, fun _ => rfl, fun _ => rfl⟩
    obtain ⟨ψ⟩ := nonempty_levelHomology_equiv E
      (c' := fun x y : ↥(D.spinGenerators (t i)) =>
        levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint
          J (x.1 : D.SymProduct) (y.1 : D.SymProduct)) Flavour.plus.levels fun _ _ _ => rfl
    exact ⟨ψ.trans φ.symm⟩
  exact ⟨Φ.trans (DFinsupp.mapRange.linearEquiv fun i => (key i).some)⟩

end KnotFloer.SurgeryFormula
