/-
The double complexes of the weight filtration as bicomplexes of modules.
-/
import Canon.Lemmas.SharedLemmasB.ShortComplexHomology
import Canon.Lemmas.FurtherNotions.WeightFiltration.DoubleComplex
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.TotalComplex

/-!
# Double complexes and the total complex of Mathlib

A double complex of modules in the first quadrant is a bicomplex in the category of modules.  Its
families of total degree `n`, with the total differential, are the total complex of this bicomplex
in Mathlib's sense, and so the two have the same cohomology.

## Main definitions

* `FurtherNotions.WeightFiltration.Bicomplex.bicomplex K`: the double complex `K` as a bicomplex.
* `FurtherNotions.WeightFiltration.Bicomplex.totalComplexIso K`: the families of all degrees are the
  total complex.

## Main results

* `FurtherNotions.WeightFiltration.Bicomplex.nonempty_homology_equiv`: the cohomology of a double
  complex is the homology of the total complex.
-/

open CategoryTheory Limits ComplexShape FurtherNotions.WeightFiltration.DoubleComplex

namespace FurtherNotions.WeightFiltration.Bicomplex

universe u v

/-- The degrees and the signs of the total complex in the first quadrant. -/
@[implicit_reducible] def quadrantShape : TotalComplexShape (up ℕ) (up ℕ) (up ℕ) where
  π x := x.1 + x.2
  ε₁ _ := 1
  ε₂ x := (-1) ^ x.1
  rel₁ := by
    rintro i _ rfl j
    exact Nat.add_right_comm i j 1
  rel₂ := by
    rintro i j _ rfl
    exact Nat.add_assoc i j 1
  ε₂_ε₁ := by
    rintro i _ j _ rfl rfl
    simp [pow_succ]

attribute [local instance] quadrantShape

variable {k : Type u} [CommRing k] (K : DoubleComplex.{u, v} k)

/-- A column of a double complex, as a cochain complex. -/
@[implicit_reducible] def columnComplex (p : ℕ) : CochainComplex (ModuleCat.{v} k) ℕ :=
  .of (fun q => .of k (K.X p q)) (fun q => ModuleCat.ofHom (K.d p q)) fun q => by
    ext x
    exact K.d_d p q x

/-- The differential of a column. -/
theorem columnComplex_d (p q : ℕ) :
    (columnComplex K p).d q (q + 1) = ModuleCat.ofHom (K.d p q) :=
  CochainComplex.of_d (fun q => ModuleCat.of k (K.X p q)) (fun q => ModuleCat.ofHom (K.d p q)) q

/-- A double complex, as a bicomplex in the category of modules. -/
@[implicit_reducible] def bicomplex : HomologicalComplex₂ (ModuleCat.{v} k) (up ℕ) (up ℕ) :=
  CochainComplex.of (columnComplex K)
    (fun p => CochainComplex.ofHom (fun q => ModuleCat.ofHom (K.δ p q)) fun q => by
      rw [columnComplex_d, columnComplex_d]
      ext x
      exact (K.δ_d p q x).symm)
    fun p => by
      ext q x
      exact K.δ_δ p q x

/-- The horizontal differential of the bicomplex. -/
theorem bicomplex_d_f (p q : ℕ) :
    ((bicomplex K).d p (p + 1)).f q = ModuleCat.ofHom (K.δ p q) := by
  simp only [bicomplex, CochainComplex.of_d]

/-- The family with one member. -/
def single (p q : ℕ) : K.X p q →ₗ[k] K.Total :=
  LinearMap.single k (fun p => ∀ q, K.X p q) p ∘ₗ LinearMap.single k (K.X p) q

/-- A family with one member has only this member. -/
theorem single_apply_of_ne {p q p' q' : ℕ} (h : (p, q) ≠ (p', q')) (x : K.X p q) :
    single K p q x p' q' = 0 := by
  by_cases hp : p' = p
  · subst hp
    have hq : q' ≠ q := fun hq => h (by rw [hq])
    simp [single, hq]
  · simp [single, hp]

/-- The member of a family with one member. -/
@[simp] theorem single_apply (p q : ℕ) (x : K.X p q) : single K p q x p q = x := by
  simp [single]

/-- The vertical part of the differential of a family with one member. -/
theorem vertical_single (p q : ℕ) (x : K.X p q) :
    K.vertical (single K p q x) = (-1 : k) ^ p • single K p (q + 1) (K.d p q x) := by
  funext p' q'
  rw [Pi.smul_apply, Pi.smul_apply]
  by_cases h : (p, q + 1) = (p', q')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp
  · rw [single_apply_of_ne K h, smul_zero]
    cases q' with
    | zero => rfl
    | succ q' =>
      rw [vertical_succ, single_apply_of_ne K fun e => h (by cases e; rfl), map_zero, smul_zero]

/-- The horizontal part of the differential of a family with one member. -/
theorem horizontal_single (p q : ℕ) (x : K.X p q) :
    K.horizontal (single K p q x) = single K (p + 1) q (K.δ p q x) := by
  funext p' q'
  by_cases h : (p + 1, q) = (p', q')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp
  · rw [single_apply_of_ne K h]
    cases p' with
    | zero => rfl
    | succ p' =>
      rw [horizontal_succ, single_apply_of_ne K fun e => h (by cases e; rfl), map_zero]

/-- The differential raises the total degree by one. -/
theorem totalD_mem_succ {n : ℕ} {x : K.Total} (hx : x ∈ K.homogeneous n) :
    K.totalD x ∈ K.homogeneous (n + 1) :=
  totalD_mem_homogeneous fun p q h => hx p q fun hn => h (by rw [hn])

/-- The families of the total degrees, as a cochain complex. -/
@[implicit_reducible] def totalComplex : CochainComplex (ModuleCat.{v} k) ℕ :=
  .of (fun n => .of k (K.homogeneous n))
    (fun _ => ModuleCat.ofHom (K.totalD.restrict fun _ => totalD_mem_succ K)) fun n => by
    ext x
    exact congrFun (congrFun (totalD_totalD x.1) _) _

/-- The family with one member, among the families of its total degree. -/
def component {p q n : ℕ} (h : p + q = n) : K.X p q →ₗ[k] K.homogeneous n :=
  (single K p q).codRestrict _ fun x _ _ h' =>
    single_apply_of_ne K (fun e => h' (by cases e; exact h)) x

/-- The total degree. -/
theorem quadrant_π (p q : ℕ) : π (up ℕ) (up ℕ) (up ℕ) (p, q) = p + q := rfl

/-- A member of a family of total degree `n`. -/
def member (n p q : ℕ) : K.homogeneous n →ₗ[k] K.X p q :=
  LinearMap.proj q ∘ₗ LinearMap.proj p ∘ₗ (K.homogeneous n).subtype

/-- The member of a family with one member. -/
theorem component_member {p q n : ℕ} (h : p + q = n) :
    ModuleCat.ofHom (component K h) ≫ ModuleCat.ofHom (member K n p q) = 𝟙 _ := by
  ext x
  exact single_apply K p q x

/-- The other members of a family with one member vanish. -/
theorem component_member_of_ne {p q p' q' n : ℕ} (h : p + q = n) (hne : (p, q) ≠ (p', q')) :
    ModuleCat.ofHom (component K h) ≫ ModuleCat.ofHom (member K n p' q') = 0 := by
  ext x
  exact single_apply_of_ne K hne x

/-- The families of total degree `n` are the sum of the modules of this degree. -/
noncomputable def totalIso (n : ℕ) :
    ((bicomplex K).total (up ℕ)).X n ≅ .of k (K.homogeneous n) where
  hom := (bicomplex K).totalDesc fun p q h =>
    ModuleCat.ofHom (component K ((quadrant_π p q).symm.trans h))
  inv := ∑ i ∈ Finset.antidiagonal n,
    ModuleCat.ofHom (member K n i.1 i.2) ≫ (bicomplex K).ιTotalOrZero (up ℕ) i.1 i.2 n
  hom_inv_id := by
    refine HomologicalComplex₂.total.hom_ext _ fun p q h => ?_
    rw [HomologicalComplex₂.ι_totalDesc_assoc, Category.comp_id, Preadditive.comp_sum,
      Finset.sum_eq_single (p, q)]
    · rw [HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ h, ← Category.assoc, component_member]
      exact Category.id_comp _
    · intro i _ hi
      rw [← Category.assoc, component_member_of_ne K _ (Ne.symm hi), zero_comp]
    · exact fun hn => (hn (Finset.mem_antidiagonal.2 h)).elim
  inv_hom_id := by
    ext x p q
    by_cases h : p + q = n
    · suffices (∑ i ∈ Finset.antidiagonal n, ModuleCat.ofHom (member K n i.1 i.2) ≫
          (bicomplex K).ιTotalOrZero (up ℕ) i.1 i.2 n) ≫ (bicomplex K).totalDesc (fun p q h =>
            ModuleCat.ofHom (component K ((quadrant_π p q).symm.trans h))) ≫
            ModuleCat.ofHom (member K n p q) = ModuleCat.ofHom (member K n p q) from
        congrArg (fun φ => φ.hom x) this
      rw [Preadditive.sum_comp, Finset.sum_eq_single (p, q)]
      · rw [HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ ((quadrant_π p q).trans h),
          Category.assoc, HomologicalComplex₂.ι_totalDesc_assoc, component_member]
        exact Category.comp_id _
      · intro i hi hne
        rw [HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _
            ((quadrant_π i.1 i.2).trans (Finset.mem_antidiagonal.1 hi)),
          Category.assoc, HomologicalComplex₂.ι_totalDesc_assoc, component_member_of_ne K _ hne,
          comp_zero]
      · exact fun hn => (hn (Finset.mem_antidiagonal.2 h)).elim
    · exact ((_ : K.homogeneous n).2 p q h).trans ((x : K.homogeneous n).2 p q h).symm

/-- The isomorphism takes a summand to the families with one member. -/
@[reassoc]
theorem ι_totalIso_hom {p q n : ℕ} (h : π (up ℕ) (up ℕ) (up ℕ) (p, q) = n) :
    (bicomplex K).ιTotal (up ℕ) p q n h ≫ (totalIso K n).hom =
      ModuleCat.ofHom (component K ((quadrant_π p q).symm.trans h)) :=
  (bicomplex K).ι_totalDesc ..

/-- The differential of the complex of the families. -/
theorem totalComplex_d (n : ℕ) :
    (totalComplex K).d n (n + 1) =
      ModuleCat.ofHom (K.totalD.restrict fun _ => totalD_mem_succ K (n := n)) := by
  simp only [totalComplex, CochainComplex.of_d]

/-- The differential of a family with one member, with the signs of the total complex. -/
theorem component_totalD {p q n : ℕ} (h : p + q = n) :
    ModuleCat.ofHom (component K h) ≫ (totalComplex K).d n (n + 1) =
      ModuleCat.ofHom (K.δ p q) ≫
          ModuleCat.ofHom (component K (by rw [← h, Nat.add_right_comm])) +
        ((-1) ^ p : ℤˣ) • ModuleCat.ofHom (K.d p q) ≫
          ModuleCat.ofHom (component K (by rw [← h, Nat.add_assoc])) := by
  rw [totalComplex_d]
  ext x : 3
  refine Subtype.ext
    ((congrArg₂ (· + ·) (vertical_single K p q x) (horizontal_single K p q x)).trans ?_)
  rw [add_comm]
  rcases p.even_or_odd with hp | hp
  · rw [hp.neg_one_pow, hp.neg_one_pow, one_smul, one_smul]
    rfl
  · rw [hp.neg_one_pow, hp.neg_one_pow, Units.neg_smul, neg_smul, one_smul, one_smul]
    rfl

/-- The complex of the families is Mathlib's total complex of the bicomplex. -/
noncomputable def totalComplexIso : (bicomplex K).total (up ℕ) ≅ totalComplex K :=
  HomologicalComplex.Hom.isoOfComponents (totalIso K) (by
    rintro n _ rfl
    refine HomologicalComplex₂.total.hom_ext _ fun p q h => ?_
    rw [HomologicalComplex₂.total_d, Preadditive.add_comp, Preadditive.comp_add,
      HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.ι_D₂_assoc,
      HomologicalComplex₂.d₁_eq _ _ rfl q (n + 1)
        ((quadrant_π (p + 1) q).trans (by rw [← h, quadrant_π, Nat.add_right_comm])),
      HomologicalComplex₂.d₂_eq _ _ p rfl (n + 1)
        ((quadrant_π p (q + 1)).trans (by rw [← h, quadrant_π, Nat.add_assoc]))]
    rw [ι_totalIso_hom_assoc, component_totalD, Linear.units_smul_comp, Linear.units_smul_comp,
      Category.assoc, Category.assoc, ι_totalIso_hom, ι_totalIso_hom, bicomplex_d_f]
    exact congrArg₂ (· + ·) (one_smul ℤˣ _).symm
      (congrArg (fun φ => ((-1) ^ p : ℤˣ) • φ ≫ _) (columnComplex_d K p q).symm))

/-- The kernel of the differential consists of the cocycles. -/
theorem d_eq_zero_iff {n : ℕ} (x : K.homogeneous n) :
    ((totalComplex K).d n (n + 1)).hom x = 0 ↔ x.1 ∈ K.cocycles n := by
  rw [totalComplex_d]
  exact ⟨fun h => ⟨x.2, congrArg Subtype.val h⟩, fun h => Subtype.ext h.2⟩

/-- The range of the differential consists of the coboundaries. -/
theorem mem_range_d_iff {n : ℕ} (x : K.homogeneous n) :
    x ∈ LinearMap.range ((totalComplex K).d ((up ℕ).prev n) n).hom ↔ x.1 ∈ K.coboundaries n := by
  cases n with
  | zero =>
    rw [(totalComplex K).shape _ _ (Nat.succ_ne_zero _)]
    constructor
    · rintro ⟨y, rfl⟩
      exact zero_mem _
    · rintro ⟨y, hy, h⟩
      refine ⟨0, Subtype.ext (h.symm.trans ?_).symm⟩
      rw [show y = 0 from funext fun p => funext fun q => hy p q (Nat.succ_ne_zero _)]
      exact map_zero _
  | succ n =>
    rw [CochainComplex.prev_nat_succ, totalComplex_d]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.1, fun p q h => y.2 p q fun e => h (congrArg (· + 1) e), rfl⟩
    · rintro ⟨y, hy, h⟩
      exact ⟨⟨y, fun p q h' => hy p q fun e => h' (Nat.succ.inj e)⟩, Subtype.ext h⟩

/-- **The cohomology of a double complex is that of Mathlib's total complex.** -/
theorem nonempty_homology_equiv (n : ℕ) :
    Nonempty (((bicomplex K).total (up ℕ)).homology n ≃ₗ[k] K.Cohomology n) := by
  obtain ⟨e⟩ := SharedLemmasB.ShortComplexHomology.nonempty_linearEquiv
    ((totalComplex K).sc' ((up ℕ).prev n) n (n + 1)) (E := K.Cohomology n)
    (((K.coboundaries n).submoduleOf (K.cocycles n)).mkQ ∘ₗ
      { toFun := fun x => ⟨(x.1 : K.homogeneous n).1, (d_eq_zero_iff K x.1).1 x.2⟩
        map_add' := fun x y => rfl
        map_smul' := fun c x => rfl })
    (fun y => by
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
      exact ⟨⟨(⟨z.1, z.2.1⟩ : K.homogeneous n), (d_eq_zero_iff K _).2 z.2⟩, rfl⟩)
    fun x => (Submodule.Quotient.mk_eq_zero _).trans (mem_range_d_iff K x.1).symm
  exact ⟨(HomologicalComplex.homologyMapIso (totalComplexIso K) n ≪≫
    (totalComplex K).homologyIsoSc' _ n (n + 1) rfl
      (CochainComplex.next ℕ n)).toLinearEquiv.trans e⟩

end FurtherNotions.WeightFiltration.Bicomplex
