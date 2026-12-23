import Canon.GroupTheory.Congruence.Filtration
import Canon.Lemmas.Algebra.Lie.FreeElimination
import Canon.Lemmas.Braid.GammaGroup.LowerCentral
import Canon.Lemmas.GroupTheory.MagnusLie

/-!
# The free Lie ring and the lower central series of a free group

The quotient of two successive terms of the lower central series of a free group is the
homogeneous part of the free Lie ring on the generators, commutators going to brackets. The
isomorphism sends an element to the Lie element with which its Magnus expansion leads; that
element is unique because the free Lie ring has no torsion.

The terms of the lower central series are numbered from `0`, as in Mathlib, and the homogeneous
parts from `1`: the term `k` modulo the term `k + 1` is the part of degree `k + 1`.

## Main results

* `FreeGroup.leadingLie`: the Lie element of degree `k + 1` of an element of the term `k`.
* `FreeGroup.lowerCentralQuotEquiv`: the isomorphism with the homogeneous part.
-/

noncomputable section

open scoped commutatorElement

namespace Subgroup

variable (G : Type*) [Group G]

/-- Congruence modulo the terms of the lower central series, numbered from `1`, is a congruence
filtration of a group. -/
def lowerCentralFiltration : CongruenceFiltration G where
  rel k := QuotientGroup.con ((⊤ : Subgroup G).lowerCentralSeries (k - 1))
  rel_zero := eq_top_iff.2 fun x y _ => QuotientGroup.leftRel_apply.mpr (Subgroup.mem_top (x⁻¹ * y))
  rel_antitone a b hab := fun {x y} h => by
    exact QuotientGroup.leftRel_apply.mpr
      (lowerCentralSeries_antitone _ (Nat.sub_le_sub_right hab 1) (QuotientGroup.leftRel_apply.mp h))
  isUnit k x := by
    induction x using Con.induction_on with
    | _ g => exact (Group.isUnit g).map (Con.mk' _)
  rel_mul_comm i j x y hx hy := by
    have hx' : x⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries i := by
      have h := QuotientGroup.leftRel_apply.mp hx
      rwa [mul_one, Nat.add_sub_cancel] at h
    have hy' : y⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries j := by
      have h := QuotientGroup.leftRel_apply.mp hy
      rwa [mul_one, Nat.add_sub_cancel] at h
    have h := top_commutator_lowerCentralSeries_le G j i (commutator_mem_commutator hy' hx')
    refine QuotientGroup.leftRel_apply.mpr ?_
    rw [show i + j + 2 - 1 = j + i + 1 by omega]
    rwa [commutatorElement_def, inv_inv, inv_inv, mul_assoc (y⁻¹ * x⁻¹), ← mul_inv_rev] at h

variable {G}

/-- The congruence of degree `k + 1` to `1` is membership of the term `k`. -/
theorem lowerCentralFiltration_rel_one_iff {k : ℕ} {g : G} :
    (lowerCentralFiltration G).rel (k + 1) g 1 ↔
      g ∈ (⊤ : Subgroup G).lowerCentralSeries k := by
  change QuotientGroup.leftRel _ g 1 ↔ _
  rw [QuotientGroup.leftRel_apply, mul_one, inv_mem_iff, Nat.add_sub_cancel]

end Subgroup

namespace FreeGroup

open FreeLieAlgebra

variable {X : Type*}

/-! ### Uniqueness of the leading Lie element -/

/-- Over a domain of characteristic zero the leading Lie element in a degree is unique. -/
theorem LeadsIn.eq_of_charZero {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {n : ℕ}
    {g : FreeGroup X} {a b : FreeLieAlgebra R X} (ha : LeadsIn R X n g a)
    (hb : LeadsIn R X n g b) : a = b :=
  eq_of_toFreeAlgebra_eq_of_charZero ha.2.1 hb.2.1 (ha.2.2.trans hb.2.2.symm)

/-- An element of the term `k + 1` leads with zero in degree `k + 1`. -/
theorem leadsIn_zero_of_mem_lowerCentralSeries_succ {R : Type*} [CommRing R] {k : ℕ}
    {g : FreeGroup X} (hg : g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1)) :
    LeadsIn R X (k + 1) g 0 := by
  obtain ⟨ℓ, h1, -, -⟩ := exists_leadsIn_of_mem_lowerCentralSeries (R := R) (k + 1) hg
  exact ⟨GradedCompletion.degreeGE_antitone _ (Nat.le_succ _) h1, Submodule.zero_mem _, by
    rw [map_zero, GradedCompletion.mem_degreeGE.mp h1 (k + 1) (Nat.lt_succ_self _)]⟩

/-! ### The map from the free Lie ring to the associated graded Lie ring -/

variable (X) in
/-- The class of an element of the term `k` in the piece of degree `k + 1` of the graded Lie ring
of the lower central series, extended by `0` outside that term. -/
def gradedClass (k : ℕ+) (g : FreeGroup X) :
    (Subgroup.lowerCentralFiltration (FreeGroup X)).AssociatedGraded :=
  open scoped Classical in
  if h : (Subgroup.lowerCentralFiltration (FreeGroup X)).rel k g 1 then
    DirectSum.of (fun k => Additive ((Subgroup.lowerCentralFiltration (FreeGroup X)).gradedPiece k))
      k (Additive.ofMul ⟨(Subgroup.lowerCentralFiltration (FreeGroup X)).unitsMk k g, g, rfl, h⟩)
  else 0

/-- The class of an element of the term, unfolded. -/
theorem gradedClass_eq_of {k : ℕ+} {g : FreeGroup X}
    (h : (Subgroup.lowerCentralFiltration (FreeGroup X)).rel k g 1) :
    gradedClass X k g = DirectSum.of
      (fun k => Additive ((Subgroup.lowerCentralFiltration (FreeGroup X)).gradedPiece k))
      k (Additive.ofMul
        ⟨(Subgroup.lowerCentralFiltration (FreeGroup X)).unitsMk k g, g, rfl, h⟩) := by
  rw [gradedClass, dif_pos h]

/-- Classes add up on products. -/
theorem gradedClass_mul {k : ℕ+} {g h : FreeGroup X}
    (hg : (Subgroup.lowerCentralFiltration (FreeGroup X)).rel k g 1)
    (hh : (Subgroup.lowerCentralFiltration (FreeGroup X)).rel k h 1) :
    gradedClass X k (g * h) = gradedClass X k g + gradedClass X k h := by
  have hgh : (Subgroup.lowerCentralFiltration (FreeGroup X)).rel k (g * h) 1 := by
    simpa only [mul_one] using ((Subgroup.lowerCentralFiltration (FreeGroup X)).rel k).mul hg hh
  rw [gradedClass, gradedClass, gradedClass, dif_pos hg, dif_pos hh, dif_pos hgh, ← map_add,
    ← ofMul_mul]
  congr 2
  exact Subtype.ext (_root_.map_mul _ g h)

/-- The class of a commutator is the bracket of the classes. -/
theorem gradedClass_commutator {i j : ℕ+} {g h : FreeGroup X}
    (hg : (Subgroup.lowerCentralFiltration (FreeGroup X)).rel i g 1)
    (hh : (Subgroup.lowerCentralFiltration (FreeGroup X)).rel j h 1)
    (hgh : (Subgroup.lowerCentralFiltration (FreeGroup X)).rel (i + j : ℕ+) ⁅g, h⁆ 1) :
    gradedClass X (i + j) ⁅g, h⁆ = ⁅gradedClass X i g, gradedClass X j h⁆ := by
  rw [gradedClass, gradedClass, gradedClass, dif_pos hg, dif_pos hh, dif_pos hgh]
  change _ = (Subgroup.lowerCentralFiltration (FreeGroup X)).bracketHom _ _
  rw [CongruenceFiltration.Aux.bracketHom_of_of]
  congr 2
  apply Subtype.ext
  rw [CongruenceFiltration.Aux.coe_gradedBracket _ _ (x := g) (y := h) rfl hg rfl]
  exact map_commutatorElement _ g h

variable (X) in
/-- The map of Lie rings from the free Lie ring to the graded Lie ring of the lower central
series that sends a generator to its class. -/
def gradedClassLie : FreeLieAlgebra ℤ X →ₗ⁅ℤ⁆
    (Subgroup.lowerCentralFiltration (FreeGroup X)).AssociatedGraded :=
  FreeLieAlgebra.lift ℤ fun x => gradedClass X 1 (of x)

/-- The class of an element of the term `k` is the image of its leading Lie element. -/
theorem exists_leadsIn_gradedClassLie_eq (k : ℕ) :
    ∀ g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k, ∃ ℓ,
      LeadsIn ℤ X (k + 1) g ℓ ∧ gradedClassLie X ℓ = gradedClass X ⟨k + 1, k.succ_pos⟩ g := by
  have hrel : ∀ {k : ℕ} {g : FreeGroup X}, g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k →
      (Subgroup.lowerCentralFiltration (FreeGroup X)).rel
        ((⟨k + 1, k.succ_pos⟩ : ℕ+) : ℕ) g 1 :=
    fun h => Subgroup.lowerCentralFiltration_rel_one_iff.mpr h
  have hone : ∀ k : ℕ, gradedClass X ⟨k + 1, k.succ_pos⟩ 1 = 0 := fun k => by
    have h := gradedClass_mul (hrel (one_mem ((⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k)))
      (hrel (one_mem ((⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k)))
    rwa [mul_one, left_eq_add] at h
  -- the elements with this property form a subgroup of each term
  have hcl : ∀ k : ℕ, ∀ T : Set (FreeGroup X),
      T ⊆ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k →
      (∀ g ∈ T, ∃ ℓ, LeadsIn ℤ X (k + 1) g ℓ ∧
        gradedClassLie X ℓ = gradedClass X ⟨k + 1, k.succ_pos⟩ g) →
      ∀ g ∈ Subgroup.closure T, g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k ∧
        ∃ ℓ, LeadsIn ℤ X (k + 1) g ℓ ∧
          gradedClassLie X ℓ = gradedClass X ⟨k + 1, k.succ_pos⟩ g := by
    intro k T hT hP g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact ⟨hT hg, hP g hg⟩
    | one => exact ⟨one_mem _, 0, leadsIn_one _, by rw [map_zero, hone]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨ha, ℓ, hℓ, ea⟩ := ha
      obtain ⟨hb, ℓ', hℓ', eb⟩ := hb
      exact ⟨mul_mem ha hb, ℓ + ℓ', hℓ.mul k.succ_pos hℓ', by
        rw [map_add, ea, eb, gradedClass_mul (hrel ha) (hrel hb)]⟩
    | inv a _ ha =>
      obtain ⟨ha, ℓ, hℓ, ea⟩ := ha
      refine ⟨inv_mem ha, -ℓ, hℓ.inv k.succ_pos, ?_⟩
      have h := gradedClass_mul (hrel ha) (hrel (inv_mem ha))
      rw [mul_inv_cancel, hone, eq_comm, add_eq_zero_iff_neg_eq] at h
      rw [map_neg, ea, h]
  induction k with
  | zero =>
    intro g _
    refine (hcl 0 (Set.range of) (fun _ _ => Subgroup.mem_top _) ?_ g
      (closure_range_of X ▸ Subgroup.mem_top g)).2
    rintro _ ⟨x, rfl⟩
    exact ⟨_, leadsIn_of x, FreeLieAlgebra.lift_of_apply _ _⟩
  | succ k ih =>
    intro g hg
    rw [Subgroup.mem_lowerCentralSeries_succ_iff] at hg
    refine (hcl (k + 1) _ ?_ ?_ g hg).2
    · rintro _ ⟨p, hp, q, hq, rfl⟩
      exact Subgroup.commutator_mem_commutator hp hq
    · rintro _ ⟨p, hp, q, hq, rfl⟩
      obtain ⟨ℓ, hℓ, ep⟩ := ih p hp
      obtain ⟨ℓ', hℓ', eq'⟩ : ∃ ℓ', LeadsIn ℤ X 1 q ℓ' ∧
          gradedClassLie X ℓ' = gradedClass X 1 q := by
        refine (hcl 0 (Set.range of) (fun _ _ => Subgroup.mem_top _) ?_ q
          (closure_range_of X ▸ Subgroup.mem_top q)).2
        rintro _ ⟨x, rfl⟩
        exact ⟨_, leadsIn_of x, FreeLieAlgebra.lift_of_apply _ _⟩
      refine ⟨⁅ℓ, ℓ'⁆, hℓ.commutator hℓ', ?_⟩
      rw [LieHom.map_lie, ep, eq']
      exact (gradedClass_commutator (hrel hp) (hrel (k := 0) (Subgroup.mem_top q))
        (hrel (Subgroup.commutator_mem_commutator hp hq))).symm

/-! ### The isomorphism -/

variable (X) in
/-- The Lie element of degree `k + 1` with which the Magnus expansion of an element of the term
`k` of the lower central series leads, as a homomorphism. -/
def leadingLie (k : ℕ) :
    (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k →*
      Multiplicative (gradedPart ℤ X (k + 1)) :=
  MonoidHom.mk'
    (fun g => Multiplicative.ofAdd
      ⟨_, (exists_leadsIn_of_mem_lowerCentralSeries (R := ℤ) k g.2).choose_spec.2.1⟩)
    (fun g h => by
      rw [← ofAdd_add]
      refine congrArg Multiplicative.ofAdd (Subtype.ext ?_)
      exact LeadsIn.eq_of_charZero
        (exists_leadsIn_of_mem_lowerCentralSeries (R := ℤ) k (g * h).2).choose_spec
        ((exists_leadsIn_of_mem_lowerCentralSeries (R := ℤ) k g.2).choose_spec.mul k.succ_pos
          (exists_leadsIn_of_mem_lowerCentralSeries (R := ℤ) k h.2).choose_spec))

/-- The leading Lie element of an element of the term `k` is any one with which it leads. -/
theorem leadingLie_eq {k : ℕ} {g : (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k}
    {ℓ : FreeLieAlgebra ℤ X} (h : LeadsIn ℤ X (k + 1) g.1 ℓ) :
    ((leadingLie X k g).toAdd : FreeLieAlgebra ℤ X) = ℓ :=
  LeadsIn.eq_of_charZero
    (exists_leadsIn_of_mem_lowerCentralSeries (R := ℤ) k g.2).choose_spec h

/-- An element of the term `k` leads with its leading Lie element. -/
theorem leadsIn_leadingLie {k : ℕ} (g : (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) :
    LeadsIn ℤ X (k + 1) g.1 (leadingLie X k g).toAdd :=
  (exists_leadsIn_of_mem_lowerCentralSeries (R := ℤ) k g.2).choose_spec

/-- The class of a generator is the generator. -/
theorem leadingLie_of (x : X) :
    ((leadingLie X 0 ⟨of x, Subgroup.mem_top _⟩).toAdd : FreeLieAlgebra ℤ X) =
      FreeLieAlgebra.of ℤ x :=
  leadingLie_eq (leadsIn_of x)

/-- The elements of the term `k` with leading Lie element zero are those of the term `k + 1`. -/
theorem leadingLie_ker (k : ℕ) :
    (leadingLie X k).ker =
      ((⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1)).subgroupOf
        ((⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro hg
    obtain ⟨ℓ, hℓ, e⟩ := exists_leadsIn_gradedClassLie_eq k g.1 g.2
    rw [show ℓ = 0 by rw [← leadingLie_eq hℓ, hg]; rfl, map_zero,
      gradedClass_eq_of (k := ⟨k + 1, k.succ_pos⟩)
        (Subgroup.lowerCentralFiltration_rel_one_iff.mpr g.2)] at e
    have h2 := congrArg Subtype.val (Additive.ofMul.injective
      ((DirectSum.of_injective _ (e.symm.trans (map_zero _).symm)).trans ofMul_one.symm))
    have h3 : (Subgroup.lowerCentralFiltration (FreeGroup X)).unitsMk ⟨k + 1, k.succ_pos⟩ g.1 =
        (Subgroup.lowerCentralFiltration (FreeGroup X)).unitsMk ⟨k + 1, k.succ_pos⟩ 1 := by
      rw [_root_.map_one]
      exact h2
    exact Subgroup.lowerCentralFiltration_rel_one_iff.mp
      (CongruenceFiltration.Aux.unitsMk_eq_iff.mp h3)
  · intro hg
    apply Multiplicative.toAdd.injective
    exact Subtype.ext (leadingLie_eq (leadsIn_zero_of_mem_lowerCentralSeries_succ hg))

/-- Every Lie element of degree `k + 1` is the leading Lie element of an element of the term
`k`. -/
theorem leadingLie_surjective (k : ℕ) : Function.Surjective (leadingLie X k) := by
  suffices h : ∀ ℓ ∈ gradedPart ℤ X (k + 1),
      ∃ g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k, LeadsIn ℤ X (k + 1) g ℓ by
    intro a
    obtain ⟨g, hg, hℓ⟩ := h _ a.toAdd.2
    exact ⟨⟨g, hg⟩, Multiplicative.toAdd.injective (Subtype.ext (leadingLie_eq hℓ))⟩
  have hspan : ∀ (k : ℕ) (S : Set (FreeLieAlgebra ℤ X)),
      (∀ ℓ ∈ S, ∃ g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k,
        LeadsIn ℤ X (k + 1) g ℓ) →
      ∀ ℓ ∈ Submodule.span ℤ S, ∃ g ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k,
        LeadsIn ℤ X (k + 1) g ℓ := by
    intro k S hS ℓ hℓ
    rw [Submodule.mem_span_iff_exists_finset_subset] at hℓ
    have hl : ℓ ∈ AddSubgroup.closure S := by
      rw [← Submodule.span_int_eq_addSubgroupClosure]
      obtain ⟨f, t, ht, -, rfl⟩ := hℓ
      exact sum_mem fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span (ht hi))
    clear hℓ
    induction hl using AddSubgroup.closure_induction with
    | mem a ha => exact hS a ha
    | zero => exact ⟨1, one_mem _, leadsIn_one _⟩
    | add a b _ _ ha hb =>
      obtain ⟨g, hg, ha⟩ := ha
      obtain ⟨h, hh, hb⟩ := hb
      exact ⟨g * h, mul_mem hg hh, ha.mul k.succ_pos hb⟩
    | neg a _ ha =>
      obtain ⟨g, hg, ha⟩ := ha
      exact ⟨g⁻¹, inv_mem hg, ha.inv k.succ_pos⟩
  induction k with
  | zero =>
    rw [gradedPart_one]
    refine hspan 0 _ ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨of x, Subgroup.mem_top _, leadsIn_of x⟩
  | succ k ih =>
    rw [gradedPart_succ_eq_leftNormed, leftNormed]
    refine hspan (k + 1) _ ?_
    rintro _ ⟨⟨t, x⟩, ht, rfl⟩
    obtain ⟨g, hg, hℓ⟩ := ih t (gradedPart_succ_eq_leftNormed (R := ℤ) (X := X) k ▸ ht)
    exact ⟨_, Subgroup.commutator_mem_commutator hg (Subgroup.mem_top _),
      hℓ.commutator (leadsIn_of x)⟩

variable (X) in
/-- The quotient of the term `k` of the lower central series of a free group by the term `k + 1`
is the homogeneous part of degree `k + 1` of the free Lie ring. -/
def lowerCentralQuotEquiv (k : ℕ) :
    (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k ⧸
        ((⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1)).subgroupOf
          ((⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) ≃*
      Multiplicative (gradedPart ℤ X (k + 1)) :=
  (QuotientGroup.quotientMulEquivOfEq (leadingLie_ker k).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (leadingLie_surjective k))

/-- The isomorphism sends a class to the leading Lie element. -/
theorem lowerCentralQuotEquiv_mk (k : ℕ)
    (g : (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) :
    lowerCentralQuotEquiv X k (g : _ ⧸ _) = leadingLie X k g :=
  rfl

end FreeGroup

end
