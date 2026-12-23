/-
The annular filtration of the Khovanov complex and the pieces of sutured annular homology.
-/
import Canon.Khovanov.AnnularHomology
import Canon.Lemmas.Diagram.AnnularWeight
import Canon.Lemmas.Homology.HomogeneousClasses
import Canon.Lemmas.Khovanov.AnnularCurrentChain
import Canon.Lemmas.Khovanov.DeformedDegree

/-!
# The annular filtration and the trigraded pieces of sutured annular homology

For a diagram on the annulus no entry of the cube of resolutions raises the annular grading, so
the annular filtration is one by subcomplexes; it is bounded and exhaustive.  The sutured
differential has tridegree `(1, 0, 0)`, so sutured annular homology is the internal direct sum of
its parts of one tridegree and of its parts of one annular degree.

## Main results

* `KhovanovB.kDegree_le_of_cubeIncidence_ne_zero`: the differential does not raise `k`.
* `KhovanovB.vecMul_mem_annularFiltration`, `KhovanovB.monotone_annularFiltration`,
  `KhovanovB.iSup_annularFiltration`, `KhovanovB.exists_bounds_annularFiltration`: the filtration.
* `KhovanovB.isInternal_skhPiece`, `KhovanovB.isInternal_skhWeightPiece`: the decompositions.
* `KhovanovB.exists_linearEquiv_map_skhPiece`: equivalences of homologies respect the pieces.
-/

namespace KhovanovB

open Diagram CircleWeight Cancellation

universe u

variable (A : AnnularPD)

/-- The alternating sums over the meetings with the path are annular weights. -/
theorem isAnnularWeight_arcSign : IsAnnularWeight A A.arcSign := A.circleWeight_arcSign

/-- No non-zero entry of the cube of resolutions raises the annular grading. -/
theorem kDegree_le_of_cubeIncidence_ne_zero {x y : EnhancedState A.toPD}
    (h : cubeIncidence mulCoeff comulCoeff A.toPD x y ≠ 0) : kDegree A y ≤ kDegree A x := by
  have hw := isAnnularWeight_arcSign A
  rw [cubeIncidence_mul_eq] at h
  by_cases hq : y.qDegree = x.qDegree
  · rw [if_pos hq] at h
    have hd := (isLeeCube_planar A.toPD A.arcSign hw.abs_le).degree_mem _ _ h
    simp only [biDeg, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_sub,
      Prod.snd_sub, hw.kDegree_eq, ← qDegree_eq_cube] at hd
    omega
  · exact absurd (if_neg hq) h

/-- A signed sum of edge maps is non-zero only where the cube of resolutions is. -/
theorem cubeIncidence_ne_zero_of_sum_ne_zero {D : PD} {m Δ : Bool → Bool → Bool → ℤ}
    {sgn : D.Crossing → ℤ} {x y : EnhancedState D}
    (h : ∑ c : D.Crossing, sgn c * edgeIncidence m Δ D c x y ≠ 0) :
    cubeIncidence m Δ D x y ≠ 0 := by
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have he := right_ne_zero_of_mul hc
  rw [cubeIncidence, Finset.sum_eq_single c]
  · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) he
  · intro c' _ hc'
    unfold edgeIncidence at he ⊢
    rw [if_neg, mul_zero]
    rintro ⟨hx', hy', -⟩
    split_ifs at he with hx
    all_goals try exact he rfl
    all_goals
      have e := congrFun (hx.2.1.symm.trans hy') c'
      rw [Function.update_of_ne hc', Function.update_self, hx'] at e
      exact Bool.false_ne_true e
  · exact fun hn => absurd (Finset.mem_univ c) hn

section Filtration

variable {R : Type u} [CommRing R]

/-- The filtration consists of the chains supported in annular grading at most `p`. -/
theorem mem_annularFiltration_iff {p : ℤ} {f : EnhancedState A.toPD → R} :
    f ∈ annularFiltration R A p ↔ ∀ x, f x ≠ 0 → kDegree A x ≤ p :=
  mem_span_basisFun_iff

/-- A matrix with entries only where the cube of resolutions has entries preserves the
filtration. -/
theorem vecMul_mem_annularFiltration {M : Matrix (EnhancedState A.toPD) (EnhancedState A.toPD) R}
    (hM : ∀ x y, M x y ≠ 0 → cubeIncidence mulCoeff comulCoeff A.toPD x y ≠ 0) {p : ℤ}
    {f : EnhancedState A.toPD → R} (hf : f ∈ annularFiltration R A p) :
    Matrix.vecMul f M ∈ annularFiltration R A p := by
  refine (mem_annularFiltration_iff A).2 fun y hy => ?_
  exact vecMul_apply_ne_zero (Q := fun y => kDegree A y ≤ p)
    (fun x y hxy hx => (kDegree_le_of_cubeIncidence_ne_zero A (hM x y hxy)).trans hx)
    ((mem_annularFiltration_iff A).1 hf) hy

/-- The filtration increases. -/
theorem monotone_annularFiltration : Monotone (annularFiltration R A) := fun _ _ hpq _ hf =>
  (mem_annularFiltration_iff A).2 fun x hx =>
    ((mem_annularFiltration_iff A).1 hf x hx).trans hpq

variable (R)

/-- The filtration is zero far down and everything far up. -/
theorem exists_bounds_annularFiltration :
    ∃ a b : ℤ, (∀ p < a, annularFiltration R A p = ⊥) ∧
      ∀ p, b ≤ p → annularFiltration R A p = ⊤ := by
  have hfin : (Set.range (kDegree A)).Finite := Set.finite_range _
  obtain ⟨a, ha⟩ := hfin.bddBelow
  obtain ⟨b, hb⟩ := hfin.bddAbove
  refine ⟨a, b, fun p hp => ?_, fun p hp => ?_⟩
  · refine (Submodule.eq_bot_iff _).2 fun f hf => funext fun x => ?_
    by_contra hx
    have h1 := (mem_annularFiltration_iff A).1 hf x hx
    have h2 := ha (Set.mem_range_self x)
    omega
  · exact eq_top_iff.2 fun f _ =>
      (mem_annularFiltration_iff A).2 fun x _ => (hb (Set.mem_range_self x)).trans hp

/-- The filtration is exhaustive. -/
theorem iSup_annularFiltration : (⨆ p, annularFiltration R A p) = ⊤ := by
  obtain ⟨-, b, -, hb⟩ := exists_bounds_annularFiltration A R
  exact eq_top_iff.2 ((hb b le_rfl).ge.trans (le_iSup (annularFiltration R A) b))

/-- The Khovanov differential does not raise the annular grading. -/
theorem differential_mem_annularFiltration {p : ℤ} {f : EnhancedState A.toPD → R}
    (hf : f ∈ annularFiltration R A p) :
    differential R A.toPD f ∈ annularFiltration R A p := by
  rw [differential, Matrix.vecMulLinear_apply]
  refine vecMul_mem_annularFiltration A (fun x y h => ?_) hf
  exact fun h0 => h (by
    rw [Matrix.of_apply]
    exact (congrArg (Int.cast (R := R)) h0).trans Int.cast_zero)

variable (o : A.toPD.Orientation)

/-- The Khovanov differential maps the generators of tridegree `(i, j, k)` to combinations of
those of tridegree `(i + 1, j, k')` with `k' ≤ k`. -/
theorem differential_mem_of_mem_annularPiece {i j k : ℤ} {f : EnhancedState A.toPD → R}
    (hf : f ∈ annularPiece R A o i j k) :
    differential R A.toPD f ∈ ⨆ k' ≤ k, annularPiece R A o (i + 1) j k' := by
  rw [annularPiece, mem_span_basisFun_iff] at hf
  have hk : ∀ y, differential R A.toPD f y ≠ 0 → kDegree A y ≤ k := (mem_annularFiltration_iff A).1
    (differential_mem_annularFiltration A R
      ((mem_annularFiltration_iff A).2 fun x hx => (hf x hx).2.2.le))
  have hij : ∀ y, differential R A.toPD f y ≠ 0 →
      y.homologicalDegree o = i + 1 ∧ y.quantumDegree o = j := fun y hy => by
    refine vecMul_apply_ne_zero
      (Q := fun y : EnhancedState A.toPD => y.homologicalDegree o = i + 1 ∧ y.quantumDegree o = j)
      (fun x y hxy hx => ?_) hf hy
    obtain ⟨h1, h2⟩ := incidence_ne_zero A.toPD.isPlanar (x := x) (y := y) fun h0 => hxy (by
      rw [Matrix.of_apply]
      exact (congrArg (Int.cast (R := R)) h0).trans Int.cast_zero)
    obtain ⟨hi, hj, -⟩ := hx
    subst hi hj
    simp only [EnhancedState.homologicalDegree, EnhancedState.quantumDegree,
      EnhancedState.pDegree, EnhancedState.qDegree, EnhancedState.height] at h1 h2 ⊢
    omega
  rw [← (Pi.basisFun R _).sum_repr (differential R A.toPD f)]
  refine Submodule.sum_mem _ fun y _ => ?_
  rw [Pi.basisFun_repr]
  by_cases hy : differential R A.toPD f y = 0
  · rw [hy, zero_smul]
    exact zero_mem _
  · exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem (kDegree A y)
      (Submodule.mem_iSup_of_mem (hk y hy)
        (Submodule.subset_span ⟨y, ⟨(hij y hy).1, (hij y hy).2, rfl⟩, rfl⟩)))

end Filtration

section Pieces

variable (R : Type u) [CommRing R] (o : A.toPD.Orientation)

/-- The sutured differential squares to zero. -/
theorem annularDifferential_comp_self :
    annularDifferential R A ∘ₗ annularDifferential R A = 0 :=
  (annular_currentRelations R (isAnnularWeight_arcSign A)).d₀_d₀

/-- The tridegree `(i, j, k)` of a generator of an oriented diagram. -/
def orientedTriDegree (x : EnhancedState A.toPD) : ℤ × ℤ × ℤ :=
  (x.homologicalDegree o, x.quantumDegree o, kDegree A x)

/-- The sutured differential has tridegree `(1, 0, 0)`. -/
theorem annularDifferential_supportedIn (t : ℤ × ℤ × ℤ) {f : EnhancedState A.toPD → R}
    (hf : SupportedIn (orientedTriDegree A o) t f) :
    SupportedIn (orientedTriDegree A o) (t + (1, 0, 0)) (annularDifferential R A f) := by
  intro y hy
  refine vecMul_apply_ne_zero (Q := fun y => orientedTriDegree A o y = t + (1, 0, 0))
    (fun x y hxy hx => ?_) hf hy
  rw [Matrix.of_apply] at hxy
  split_ifs at hxy with hk
  · obtain ⟨h1, h2⟩ := incidence_ne_zero A.toPD.isPlanar (x := x) (y := y) fun h0 => hxy (by
      rw [show cubeIncidence mulCoeff comulCoeff A.toPD x y = 0 from h0, Int.cast_zero])
    subst hx
    simp only [orientedTriDegree, Prod.mk_add_mk, Prod.mk.injEq, add_zero]
    simp only [EnhancedState.homologicalDegree, EnhancedState.quantumDegree,
      EnhancedState.pDegree, EnhancedState.qDegree, EnhancedState.height] at h1 h2 ⊢
    omega
  · exact absurd rfl hxy

/-- The sutured differential keeps the annular grading. -/
theorem annularDifferential_supportedIn_kDegree (k : ℤ) {f : EnhancedState A.toPD → R}
    (hf : SupportedIn (kDegree A) k f) :
    SupportedIn (kDegree A) k (annularDifferential R A f) := by
  intro y hy
  refine vecMul_apply_ne_zero (Q := fun y => kDegree A y = k) (fun x y hxy hx => ?_) hf hy
  rw [Matrix.of_apply] at hxy
  split_ifs at hxy with hk
  · rw [hk, hx, add_zero]
  · exact absurd rfl hxy

/-- The part of one tridegree consists of the classes of the cycles of that tridegree. -/
theorem skhPiece_eq_classesIn (i j k : ℤ) :
    skhPiece R A o i j k =
      classesIn (annularDifferential R A) (orientedTriDegree A o) (i, j, k) := by
  unfold skhPiece classesIn annularPiece
  simp only [orientedTriDegree, Prod.mk.injEq]
  rfl

/-- The part of one annular degree consists of the classes of the cycles of that degree. -/
theorem skhWeightPiece_eq_classesIn (k : ℤ) :
    skhWeightPiece R A k = classesIn (annularDifferential R A) (kDegree A) k :=
  rfl

/-- **Sutured annular homology is the direct sum of its parts of one tridegree.** -/
theorem isInternal_skhPiece :
    DirectSum.IsInternal fun t : ℤ × ℤ × ℤ => skhPiece R A o t.1 t.2.1 t.2.2 := by
  simp only [skhPiece_eq_classesIn, Prod.mk.eta]
  exact isInternal_classesIn (σ := fun t => t + (1, 0, 0)) (add_left_injective _)
    fun t f hf => annularDifferential_supportedIn A R o t hf

/-- **Sutured annular homology is the direct sum of its parts of one annular degree.** -/
theorem isInternal_skhWeightPiece : DirectSum.IsInternal (skhWeightPiece R A) :=
  isInternal_classesIn (σ := id) Function.injective_id
    fun k _ hf => annularDifferential_supportedIn_kDegree A R k hf

/-- The part of one annular degree is the sum of the parts of that annular degree. -/
theorem skhWeightPiece_eq_iSup (k : ℤ) :
    skhWeightPiece R A k = ⨆ t : ℤ × ℤ, skhPiece R A o t.1 t.2 k := by
  refine le_antisymm ?_ (iSup_le fun t => ?_)
  · rw [skhWeightPiece_eq_classesIn]
    intro c hc
    obtain ⟨z, hz, rfl⟩ := mem_classesIn_iff.1 hc
    have hσ : Function.Injective fun t : ℤ × ℤ × ℤ => t + (1, 0, 0) := add_left_injective _
    have hd := fun t f hf => annularDifferential_supportedIn A R o t (f := f) hf
    have hker : ∀ t, restrictTo (orientedTriDegree A o) t (z : EnhancedState A.toPD → R) ∈
        LinearMap.ker (annularDifferential R A) := fun t => by
      rw [LinearMap.mem_ker, ← restrictTo_comp_of_mapsTo hσ hd, LinearMap.mem_ker.1 z.2, map_zero]
    have hsum : z = ∑ t ∈ Finset.univ.image (orientedTriDegree A o), ⟨_, hker t⟩ := by
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum, sum_restrictTo]
    change SKh.class R A z ∈ _
    rw [hsum, map_sum]
    refine Submodule.sum_mem _ fun t _ => ?_
    by_cases ht : t.2.2 = k
    · refine Submodule.mem_iSup_of_mem (t.1, t.2.1) ?_
      rw [skhPiece_eq_classesIn]
      exact mem_classesIn_iff.2 ⟨_, by rw [← ht]; exact supportedIn_restrictTo _ t _, rfl⟩
    · have h0 : (⟨_, hker t⟩ : LinearMap.ker (annularDifferential R A)) = 0 := by
        refine Subtype.ext (funext fun x => ?_)
        show restrictTo (orientedTriDegree A o) t (z : EnhancedState A.toPD → R) x = 0
        rw [restrictTo_apply]
        split_ifs with hx
        · by_contra hne
          exact ht (by rw [← hz x hne, ← hx]; rfl)
        · rfl
      rw [h0, map_zero]
      exact zero_mem _
  · rw [skhPiece_eq_classesIn, skhWeightPiece_eq_classesIn]
    intro c hc
    obtain ⟨z, hz, rfl⟩ := mem_classesIn_iff.1 hc
    exact mem_classesIn_iff.2 ⟨z, fun x hx => congrArg (fun t => t.2.2) (hz x hx), rfl⟩

variable {A R o}

/-- An equivalence of the sutured complexes over the tridegrees gives an isomorphism of homologies
that maps each part onto the part of the same tridegree and intertwines the operators. -/
theorem exists_linearEquiv_map_skhPiece {A' : AnnularPD} {o' : A'.toPD.Orientation} {J : Type*}
    {T : J → (EnhancedState A.toPD → R) →ₗ[R] (EnhancedState A.toPD → R)}
    {T' : J → (EnhancedState A'.toPD → R) →ₗ[R] (EnhancedState A'.toPD → R)}
    (h : HomologyEquivOver (annularDifferential R A) (orientedTriDegree A o) T
      (annularDifferential R A') (orientedTriDegree A' o') T') :
    ∃ e : SKh R A ≃ₗ[R] SKh R A',
      (∀ i j k : ℤ, (skhPiece R A o i j k).map e.toLinearMap = skhPiece R A' o' i j k) ∧
      ∀ (l : J) (z : LinearMap.ker (annularDifferential R A))
        (y : LinearMap.ker (annularDifferential R A'))
        (hz : annularDifferential R A (T l z) = 0) (hy : annularDifferential R A' (T' l y) = 0),
        (∀ a, T' l (annularDifferential R A' a) ∈ LinearMap.range (annularDifferential R A')) →
          e (SKh.class R A z) = SKh.class R A' y →
            e (SKh.class R A ⟨T l z, hz⟩) = SKh.class R A' ⟨T' l y, hy⟩ := by
  obtain ⟨Φ, hΦ, hT⟩ := h.exists_linearEquiv_classesIn
  refine ⟨Φ, fun i j k => ?_, hT⟩
  rw [skhPiece_eq_classesIn, skhPiece_eq_classesIn]
  exact hΦ (i, j, k)

/-- An isomorphism that maps the parts of one tridegree onto one another restricts to them. -/
theorem nonempty_skhPiece_linearEquiv {A' : AnnularPD} {o' : A'.toPD.Orientation}
    (e : SKh R A ≃ₗ[R] SKh R A')
    (he : ∀ i j k : ℤ, (skhPiece R A o i j k).map e.toLinearMap = skhPiece R A' o' i j k)
    (i j k : ℤ) : Nonempty (skhPiece R A o i j k ≃ₗ[R] skhPiece R A' o' i j k) :=
  ⟨e.ofSubmodules _ _ (he i j k)⟩

/-- An isomorphism that maps the parts of one tridegree onto one another maps those of one
annular degree onto one another. -/
theorem map_skhWeightPiece_of_map_skhPiece {A' : AnnularPD} {o' : A'.toPD.Orientation}
    (e : SKh R A ≃ₗ[R] SKh R A')
    (he : ∀ i j k : ℤ, (skhPiece R A o i j k).map e.toLinearMap = skhPiece R A' o' i j k)
    (k : ℤ) : (skhWeightPiece R A k).map e.toLinearMap = skhWeightPiece R A' k := by
  rw [skhWeightPiece_eq_iSup A R o k, skhWeightPiece_eq_iSup A' R o' k]
  simp only [Submodule.map_iSup, he]

end Pieces

end KhovanovB
