import Canon.LanglandsStatement.TorusFibre
import Canon.Lemmas.LanglandsStatement.SatakeTorus.TorusDivisorOrder

/-!
# The fibres of the torus Beilinson–Drinfeld Grassmannian and divisors

For rational points `x` of a smooth connected curve over an algebraically closed field, each
point of the fibre at `x` has exactly one divisor, it is supported on the entries of `x`, and each
divisor supported there comes from exactly one point.  The classes on `X × pt` are those on `X`,
and there they are their orders at the finitely many closed points outside the trivialisation.

## Main results

* `LanglandsStatement.existsUnique_hasDivisor`: the divisor of a point of the fibre.
* `LanglandsStatement.mem_entryDivisors_of_hasDivisor`: it is supported on the entries.
* `LanglandsStatement.existsUnique_of_mem_entryDivisors`: every such divisor occurs once.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace LanglandsStatement

open AlgebraicGeometry.BeilinsonDrinfeld AlgebraicGeometry.SplitTorus

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The inclusion of the curve into its product with the base. -/
abbrev toProd (X : Over (Spec (CommRingCat.of k))) :
    X ⟶ X ⊗ Over.mk (𝟙 (Spec (CommRingCat.of k))) :=
  lift (𝟙 X) (toUnit X)

/-- The projection is inverse to the inclusion. -/
theorem fst_toProd : fst X (Over.mk (𝟙 (Spec (CommRingCat.of k)))) ≫ toProd X = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp [toProd]) ?_
  exact toUnit_unique _ _

variable [IsSeparated X.hom] {I : Type u} [Finite I]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I}

/-- The complement of the entries of a tuple, in the curve. -/
abbrev offEntries (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X I) : X.left.Opens :=
  (toProd X).left ⁻¹ᵁ offGraphs x

/-- The complement misses exactly the entries. -/
theorem not_mem_offEntries {q : X.left} :
    q ∉ offEntries x ↔ ∃ i, (coord x i).left (IsLocalRing.closedPoint k) = q := by
  have hg : ∀ i, graph (coord x i) = coord x i ≫ toProd X := fun i ↦ by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp [graph, toProd]) ?_
    exact toUnit_unique _ _
  have hinj : Function.Injective (toProd X).left :=
    Function.LeftInverse.injective (g := (fst X _).left) fun z ↦
      congrArg (fun f : X ⟶ X ↦ f.left z) (lift_fst (𝟙 X) (toUnit X))
  rw [show q ∈ offEntries x ↔ (toProd X).left q ∈ offGraphs x from Iff.rfl, mem_offGraphs,
    not_forall]
  simp only [not_not, Set.mem_range]
  constructor
  · rintro ⟨i, t, ht⟩
    obtain rfl : t = IsLocalRing.closedPoint k :=
      (inferInstance : Subsingleton (Spec (CommRingCat.of k))).elim _ _
    rw [hg] at ht
    exact ⟨i, hinj ht⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, _, by rw [hg]; rfl⟩

/-- The complement of the entries misses finitely many points. -/
theorem finite_compl_offEntries : (offEntries x : Set X.left)ᶜ.Finite :=
  (Set.finite_range fun i ↦ (coord x i).left (IsLocalRing.closedPoint k)).subset fun _ hq ↦
    not_mem_offEntries.1 hq

omit [IsSeparated X.hom] in
/-- A class on the product with the base is its restriction to the curve. -/
theorem bijective_pullbackOpen_toProd {G : Over (Spec (CommRingCat.of k))} [GrpObj G] :
    Function.Bijective fun c : TrivialisedTorsor.Class G (openInclusion (offGraphs x)) ↦
      c.pullbackOpen (toProd X) (le_rfl : offEntries x ≤ _) := by
  have h : offGraphs x ≤ (fst X (Over.mk (𝟙 (Spec (CommRingCat.of k))))).left ⁻¹ᵁ offEntries x :=
    fun z hz ↦ by
      change (toProd X).left ((fst X _).left z) ∈ offGraphs x
      rw [show (toProd X).left ((fst X _).left z) = z from
        congrArg (fun f : (X ⊗ Over.mk (𝟙 (Spec (CommRingCat.of k)))) ⟶ _ ↦ f.left z) fst_toProd]
      exact hz
  refine Function.bijective_iff_has_inverse.2 ⟨fun c ↦ c.pullbackOpen (fst X _) h,
    fun c ↦ ?_, fun c ↦ ?_⟩
  · dsimp only
    rw [TrivialisedTorsor.Class.pullbackOpen_pullbackOpen]
    exact (TrivialisedTorsor.Class.pullbackOpen_congr _ fst_toProd _).trans
      (TrivialisedTorsor.Class.pullbackOpen_id _ le_rfl)
  · dsimp only
    rw [TrivialisedTorsor.Class.pullbackOpen_pullbackOpen]
    exact (TrivialisedTorsor.Class.pullbackOpen_congr _ (lift_fst _ _) _).trans
      (TrivialisedTorsor.Class.pullbackOpen_id _ le_rfl)

variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom]

omit [Finite I] [IsSeparated X.hom] in
/-- A rational point is determined by its point. -/
theorem point_ext {p q : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    (h : p.left (IsLocalRing.closedPoint k) = q.left (IsLocalRing.closedPoint k)) : p = q :=
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  Over.OverMorphism.ext (ext_of_apply_closedPoint_eq X.hom (Over.w p) (Over.w q) h)

variable [AlgebraicGeometry.IsIntegral X.left]

/-- The complement of the entries is not empty. -/
instance nonempty_offEntries : Nonempty (offEntries x) := by
  refine ⟨⟨genericPoint X.left, ?_⟩⟩
  by_contra h
  obtain ⟨i, hi⟩ := not_mem_offEntries.1 h
  have := isDiscreteValuationRing_point (coord x i)
  rw [hi] at this
  exact IsDiscreteValuationRing.not_isField (X.left.presheaf.stalk (genericPoint X.left))
    (Field.toIsField X.left.functionField)

variable [IsLocallyNoetherian X.left] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]

/-- The order at a rational point of a point of the fibre. -/
def fibreOrder (c : TorusFibre M x) (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) : M →+ ℤ :=
  classOrder (p.left (IsLocalRing.closedPoint k)) (c.pullbackOpen (toProd X) le_rfl)

/-- The divisor is the family of the orders. -/
theorem hasDivisor_iff (c : TorusFibre M x)
    (D : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) →₀ (M →+ ℤ)) :
    c.HasDivisor D ↔ ∀ p, fibreOrder c p = D p :=
  isTorusDivisor_iff (U := offEntries x) _ D

/-- The orders vanish away from the entries. -/
theorem exists_coord_eq_of_fibreOrder_ne_zero {c : TorusFibre M x}
    {p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} (h : fibreOrder c p ≠ 0) :
    ∃ i, coord x i = p := by
  by_contra hp
  refine h (classOrder_eq_zero ?_ _)
  by_contra hq
  obtain ⟨i, hi⟩ := not_mem_offEntries.1 hq
  exact hp ⟨i, point_ext hi⟩

/-- The divisor of a point of the fibre is supported on the entries. -/
theorem mem_entryDivisors_of_hasDivisor (c : TorusFibre M x)
    (D : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) →₀ (M →+ ℤ)) (h : c.HasDivisor D) :
    D ∈ entryDivisors M x := fun p hp ↦
  exists_coord_eq_of_fibreOrder_ne_zero (c := c)
    (by rw [(hasDivisor_iff c D).1 h p]; exact Finsupp.mem_support_iff.1 hp)

/-- **Every point of the fibre has exactly one divisor.** -/
theorem existsUnique_hasDivisor (c : TorusFibre M x) : ∃! D, c.HasDivisor D := by
  classical
  refine ⟨Finsupp.onFinset (Set.finite_range (coord x)).toFinset (fibreOrder c) fun p hp ↦
    (Set.Finite.mem_toFinset _).2 (exists_coord_eq_of_fibreOrder_ne_zero hp),
    (hasDivisor_iff c _).2 fun p ↦ rfl, fun D hD ↦ Finsupp.ext fun p ↦ ?_⟩
  exact ((hasDivisor_iff c D).1 hD p).symm

variable [Module.Finite ℤ M]

/-- **Every divisor supported on the entries comes from exactly one point of the fibre.** -/
theorem existsUnique_of_mem_entryDivisors
    (D : (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) →₀ (M →+ ℤ)) (hD : D ∈ entryDivisors M x) :
    ∃! c : TorusFibre M x, c.HasDivisor D := by
  classical
  have hdvr : ∀ q ∉ offEntries x, IsDiscreteValuationRing (X.left.presheaf.stalk q) := fun q hq ↦ by
    obtain ⟨i, rfl⟩ := not_mem_offEntries.1 hq
    exact isDiscreteValuationRing_point (coord x i)
  have hbij := bijective_classOrder (M := M) (finite_compl_offEntries (x := x))
    (fun q hq ↦ by
      obtain ⟨i, rfl⟩ := not_mem_offEntries.1 hq
      exact isClosed_singleton_point (coord x i)) hdvr
  choose e he using fun q : {q // q ∉ offEntries x} ↦ not_mem_offEntries.1 q.2
  obtain ⟨c', hc'⟩ := hbij.2 fun q ↦ D (coord x (e q))
  obtain ⟨c, rfl⟩ := (bijective_pullbackOpen_toProd (x := x)).2 c'
  have hc : ∀ p, fibreOrder c p = D p := fun p ↦ by
    by_cases hp : p.left (IsLocalRing.closedPoint k) ∈ offEntries x
    · have h0 : D p = 0 := Finsupp.notMem_support_iff.1 fun hs ↦ by
        obtain ⟨i, rfl⟩ := hD p hs
        exact not_mem_offEntries.2 ⟨i, rfl⟩ hp
      exact (classOrder_eq_zero hp _).trans h0.symm
    · exact (congrFun hc' ⟨_, hp⟩).trans (congrArg D (point_ext (he ⟨_, hp⟩)))
  refine ⟨c, (hasDivisor_iff c D).2 hc, fun d hd ↦ bijective_pullbackOpen_toProd.1
    (classOrder_injective hdvr fun q hq _ ↦ ?_)⟩
  obtain ⟨i, rfl⟩ := not_mem_offEntries.1 hq
  exact ((hasDivisor_iff d D).1 hd _).trans (hc _).symm

end LanglandsStatement
