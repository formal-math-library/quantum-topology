import Canon.Lemmas.AlgebraicGeometry.OpenDenseDimension
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.ResidueField

/-!
# The dimension of the closure of a point

In a scheme locally of finite type over a field the closure of a point has the transcendence degree
of the residue field as its dimension.

## Main definitions

* `trdegAt`: the transcendence degree of the residue field of a point over that of its image.
* `pointDim`: the dimension of the closure of a point.

## Main results

* `trdegAt_eq_pointDim`: the dimension of a point is a transcendence degree.
* `pointDim_lt`: proper specialisations have smaller dimension.
* `natCast_le_topologicalKrullDim_iff`: the dimension of a closed subset is that of its points.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Topology

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- The transcendence degree of a homomorphism of fields. -/
noncomputable def homTrdeg {K L : Type u} [Field K] [Field L] (φ : K →+* L) : Cardinal.{u} :=
  letI := φ.toAlgebra
  Algebra.trdeg K L

/-- Transcendence degrees add up along a composition. -/
theorem homTrdeg_comp {K L M : Type u} [Field K] [Field L] [Field M] (φ : K →+* L) (ψ : L →+* M) :
    homTrdeg (ψ.comp φ) = homTrdeg φ + homTrdeg ψ := by
  let _ := φ.toAlgebra
  let _ := ψ.toAlgebra
  let _ := (ψ.comp φ).toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' rfl
  exact (trdeg_add_eq K L).symm

/-- A surjective homomorphism of fields has transcendence degree zero. -/
theorem homTrdeg_eq_zero {K L : Type u} [Field K] [Field L] (φ : K →+* L)
    (h : Function.Surjective φ) : homTrdeg φ = 0 := by
  let _ := φ.toAlgebra
  have : Algebra.IsIntegral K L := ⟨RingHom.isIntegral_of_surjective _ h⟩
  exact trdeg_eq_zero

variable {X Y Z : Scheme.{u}}

/-- The transcendence degree of the residue field of a point over that of its image. -/
noncomputable def trdegAt (f : X ⟶ Y) (x : X) : Cardinal.{u} :=
  homTrdeg (f.residueFieldMap x).hom

/-- Transcendence degrees add up along a composition. -/
theorem trdegAt_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    trdegAt (f ≫ g) x = trdegAt g (f x) + trdegAt f x := by
  rw [trdegAt, Scheme.residueFieldMap_comp]
  exact homTrdeg_comp _ _

/-- Immersions keep residue fields. -/
theorem trdegAt_eq_zero (f : X ⟶ Y) [SurjectiveOnStalks f] (x : X) : trdegAt f x = 0 := by
  refine homTrdeg_eq_zero _ fun b => ?_
  obtain ⟨a, rfl⟩ := X.residue_surjective x b
  obtain ⟨c, rfl⟩ := f.stalkMap_surjective x a
  exact ⟨Y.residue _ c, ConcreteCategory.congr_hom (Scheme.residue_residueFieldMap f x) c⟩

/-- The residue field of a point of the spectrum of `A` is that of the prime ideal. -/
theorem exists_ringEquiv_residueField (A : CommRingCat.{u}) (y : PrimeSpectrum A) :
    ∃ e : (Spec A).residueField y ≃+* y.asIdeal.ResidueField,
      e.toRingHom.comp ((Scheme.ΓSpecIso A).inv ≫ (Spec A).Γevaluation y).hom =
        algebraMap A y.asIdeal.ResidueField :=
  ⟨(Scheme.Spec.residueFieldIso A y).commRingCatIsoToRingEquiv,
    congrArg CommRingCat.Hom.hom (((Iso.comp_inv_eq _).1
      (Scheme.Spec.algebraMap_residueFieldIso_inv A y)).trans
        (by simp only [Category.assoc]; rfl)).symm⟩

variable {k : Type u} [Field k]

/-- Constant functions on the spectrum of a field give all values. -/
theorem surjective_evaluation (x : Spec (CommRingCat.of k)) : Function.Surjective
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of k)).Γevaluation x).hom := by
  change PrimeSpectrum k at x
  obtain ⟨e, he⟩ := exists_ringEquiv_residueField (.of k) x
  have hm : x.asIdeal.IsMaximal := by
    rw [Ideal.eq_bot_of_prime x.asIdeal]
    exact Ideal.bot_isMaximal
  intro b
  obtain ⟨a, ha⟩ := Ideal.algebraMap_residueField_surjective x.asIdeal (e b)
  exact ⟨a, e.injective ((DFunLike.congr_fun he a).trans ha)⟩

/-- The transcendence degree of the residue field of a prime ideal over the ground field is that of
the quotient. -/
theorem homTrdeg_residueField {A : Type u} [CommRing A] (φ : k →+* A) (p : Ideal A) [p.IsPrime] :
    letI := φ.toAlgebra
    homTrdeg ((algebraMap A p.ResidueField).comp φ) = Algebra.trdeg k (A ⧸ p) := by
  let _ := φ.toAlgebra
  let _ : Algebra k p.ResidueField := ((algebraMap A p.ResidueField).comp φ).toAlgebra
  have : IsScalarTower k (A ⧸ p) p.ResidueField := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic (A ⧸ p) p.ResidueField :=
    (IsFractionRing.comap_isAlgebraic_iff (K := p.ResidueField)).2 inferInstance
  have h := trdeg_add_eq k (A ⧸ p) (A := p.ResidueField)
  rw [trdeg_eq_zero (R := A ⧸ p), add_zero] at h
  exact h.symm

/-- The transcendence degree at a point of an affine scheme over a field, computed through any field
isomorphic to the residue field. -/
theorem homTrdeg_comp_evaluation {A : CommRingCat.{u}} (φ : CommRingCat.of k ⟶ A) (y : Spec A)
    {L : Type u} [Field L] (e : (Spec A).residueField y ≃+* L) :
    homTrdeg ((e.toRingHom.comp
      ((Scheme.ΓSpecIso A).inv ≫ (Spec A).Γevaluation y).hom).comp φ.hom) =
        trdegAt (Spec.map φ) y := by
  have h : φ ≫ (Scheme.ΓSpecIso A).inv ≫ (Spec A).Γevaluation y =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of k)).Γevaluation (Spec.map φ y)) ≫
        (Spec.map φ).residueFieldMap y := by
    rw [Category.assoc, Scheme.Γevaluation_naturality, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  rw [RingHom.comp_assoc, homTrdeg_comp, homTrdeg_eq_zero e.toRingHom e.surjective, add_zero,
    ← CommRingCat.hom_comp, h, CommRingCat.hom_comp, homTrdeg_comp,
    homTrdeg_eq_zero _ (surjective_evaluation _), zero_add, trdegAt]

/-- The transcendence degree at a point of an affine scheme over a field is that of the quotient by
the prime ideal. -/
theorem trdegAt_specMap {A : CommRingCat.{u}} (φ : CommRingCat.of k ⟶ A) (y : PrimeSpectrum A) :
    letI := φ.hom.toAlgebra
    trdegAt (Spec.map φ) y = Algebra.trdeg k (A ⧸ y.asIdeal) := by
  obtain ⟨e, he⟩ := exists_ringEquiv_residueField A y
  refine Eq.trans ?_ (homTrdeg_residueField φ.hom y.asIdeal)
  rw [← he]
  exact (homTrdeg_comp_evaluation φ y e).symm

/-- An open embedding keeps the dimension of the closure of a point, in a scheme locally of finite
type over a field. -/
theorem topologicalKrullDim_closure_singleton_of_isOpenEmbedding (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] {T : Type u} [TopologicalSpace T] {g : T → X} (hg : IsOpenEmbedding g)
    (y : T) : topologicalKrullDim (closure {g y}) = topologicalKrullDim (closure {y}) := by
  have h : g '' closure {y} = closure {g y} ∩ Set.range g := by
    rw [hg.isInducing.closure_eq_preimage_closure_image, Set.image_singleton,
      Set.image_preimage_eq_inter_range]
  rw [(hg.isEmbedding.homeomorphImage (closure {y})).isHomeomorph.topologicalKrullDim_eq, h]
  exact le_antisymm (AlgebraicGeometry.topologicalKrullDim_le_inter_of_isOpen f isClosed_closure
    isIrreducible_singleton.closure hg.isOpen_range ⟨g y, subset_closure rfl, y, rfl⟩)
    (IsEmbedding.inclusion Set.inter_subset_left).isInducing.topologicalKrullDim_le

/-- The affine case of `exists_trdegAt_eq`. -/
theorem exists_trdegAt_specMap_eq {A : CommRingCat.{u}} (φ : CommRingCat.of k ⟶ A)
    (hφ : φ.hom.FiniteType) (y : PrimeSpectrum A) :
    ∃ n : ℕ, trdegAt (Spec.map φ) y = n ∧ topologicalKrullDim (closure {y}) = n := by
  let _ := φ.hom.toAlgebra
  have : Algebra.FiniteType k A := hφ
  obtain ⟨n, hn, hn'⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k
    (A := A ⧸ y.asIdeal)
  refine ⟨n, (trdegAt_specMap φ y).trans hn, ?_⟩
  rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.topologicalKrullDim_zeroLocus, hn']

/-- **The dimension of the closure of a point**, in a scheme locally of finite type over a field, is
the transcendence degree of its residue field. -/
theorem exists_trdegAt_eq (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] (x : X) :
    ∃ n : ℕ, trdegAt f x = n ∧ topologicalKrullDim (closure {x}) = n := by
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : X.Opens)) (x := x) trivial
  obtain ⟨y, rfl⟩ := hV.range_fromSpec.ge hxV
  obtain ⟨n, hn, hn'⟩ := exists_trdegAt_specMap_eq (Spec.preimage (hV.fromSpec ≫ f))
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 (by
      rw [Spec.map_preimage]; infer_instance)) y
  rw [Spec.map_preimage] at hn
  rw [trdegAt_comp, trdegAt_eq_zero hV.fromSpec, add_zero] at hn
  exact ⟨n, hn, (topologicalKrullDim_closure_singleton_of_isOpenEmbedding f
    hV.fromSpec.isOpenEmbedding y).trans hn'⟩

/-- The dimension of the closure of a point, as a natural number. -/
noncomputable def pointDim (x : X) : ℕ :=
  ((topologicalKrullDim (closure {x})).unbotD 0).toNat

/-- In a discrete scheme all points have dimension zero. -/
theorem pointDim_eq_zero [DiscreteTopology X] (x : X) : pointDim x = 0 := by
  have h : (topologicalKrullDim (closure {x})).unbotD 0 ≤ 0 :=
    (WithBot.unbotD_le_iff fun _ => le_rfl).2 (topologicalKrullDim_zero_of_discreteTopology _)
  rw [pointDim, nonpos_iff_eq_zero.1 h, ENat.toNat_zero]

/-- The dimension of the closure of a point is a natural number. -/
theorem topologicalKrullDim_closure_singleton (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] (x : X) : topologicalKrullDim (closure {x}) = pointDim x := by
  obtain ⟨n, -, hn⟩ := exists_trdegAt_eq f x
  rw [pointDim, hn]
  rfl

/-- No point has a larger dimension than the scheme. -/
theorem natCast_pointDim_le (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] (x : X) :
    pointDim x ≤ topologicalKrullDim X :=
  (topologicalKrullDim_closure_singleton f x).ge.trans
    IsInducing.subtypeVal.topologicalKrullDim_le

/-- A generic point has the dimension of the scheme. -/
theorem natCast_pointDim_eq (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] {x : X}
    (hx : ∀ y, x ⤳ y) : pointDim x = topologicalKrullDim X := by
  rw [← topologicalKrullDim_closure_singleton f x,
    Set.eq_univ_of_forall fun y => specializes_iff_mem_closure.1 (hx y)]
  exact (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq

/-- The dimension of the closure of a point is the transcendence degree of its residue field. -/
theorem trdegAt_eq_pointDim (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] (x : X) :
    trdegAt f x = pointDim x := by
  obtain ⟨n, hn, hn'⟩ := exists_trdegAt_eq f x
  rw [hn, pointDim, hn']
  rfl

/-- **Dimensions along a morphism**: the dimension of a point is that of its image plus the
transcendence degree of the extension of residue fields. -/
theorem exists_trdegAt_eq_and_pointDim_eq (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f]
    (g : Y ⟶ X) [LocallyOfFiniteType g] (y : Y) :
    ∃ n : ℕ, trdegAt g y = n ∧ pointDim y = pointDim (g y) + n := by
  have h := trdegAt_comp g f y
  rw [trdegAt_eq_pointDim, trdegAt_eq_pointDim] at h
  have hn : trdegAt g y < Cardinal.aleph0 :=
    (h.symm ▸ self_le_add_left _ _ : trdegAt g y ≤ pointDim y).trans_lt (Cardinal.natCast_lt_aleph0)
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 hn
  refine ⟨n, hn, ?_⟩
  rw [hn] at h
  exact_mod_cast h

/-- A closed subset of an irreducible set, other than the set, has smaller dimension. -/
theorem natCast_add_one_le_topologicalKrullDim {T : Type*} [TopologicalSpace T] {S W : Set T}
    (h : S ⊆ W) (hS : IsClosed S) (hW : IsIrreducible W) (hne : S ≠ W) {n : ℕ}
    (hn : n ≤ topologicalKrullDim S) : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim W := by
  obtain ⟨l, hl⟩ := Order.le_krullDim_iff.1 hn
  have : IrreducibleSpace W := Subtype.irreducibleSpace hW
  let m := l.map _ (IrreducibleCloseds.map_strictMono_of_isInducing
    (f := Set.inclusion h) (IsEmbedding.inclusion h).isInducing)
  let top : IrreducibleCloseds W := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ W, isClosed_univ⟩
  have htop : m.last < top := by
    refine lt_of_le_of_ne (fun _ _ => trivial) fun he => hne (h.antisymm fun x hx => ?_)
    have hx' : (⟨x, hx⟩ : W) ∈ (m.last : Set W) := by rw [he]; trivial
    have hsub : (m.last : Set W) ⊆ Subtype.val ⁻¹' S :=
      closure_minimal (by rintro _ ⟨z, -, rfl⟩; exact z.2) (hS.preimage continuous_subtype_val)
    exact hsub hx'
  refine Order.le_krullDim_iff.2 ⟨m.snoc top htop, ?_⟩
  simp [m, hl]

/-- A proper specialisation of a point has smaller dimension. -/
theorem pointDim_lt (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] {x y : X}
    (h : y ⤳ x) (hne : y ≠ x) : pointDim x < pointDim y := by
  have h' := natCast_add_one_le_topologicalKrullDim h.closure_subset isClosed_closure
    isIrreducible_singleton.closure (fun he => hne (h.antisymm (specializes_iff_closure_subset.2
      he.ge)).eq) (topologicalKrullDim_closure_singleton f x).ge
  rw [topologicalKrullDim_closure_singleton f y] at h'
  exact_mod_cast h'

/-- Specialisations do not raise the dimension of a point. -/
theorem pointDim_le (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] {x y : X}
    (h : y ⤳ x) : pointDim x ≤ pointDim y := by
  obtain rfl | hne := eq_or_ne y x
  · exact le_rfl
  · exact (pointDim_lt f h hne).le

/-- **The dimension of a closed subset** is the largest dimension of its points. -/
theorem natCast_le_topologicalKrullDim_iff (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] {Z : Set X} (hZ : IsClosed Z) (d : ℕ) :
    (d : WithBot ℕ∞) ≤ topologicalKrullDim Z ↔ ∃ x ∈ Z, d ≤ pointDim x := by
  refine ⟨fun h => ?_, fun ⟨x, hx, hd⟩ => ?_⟩
  · have := hZ.isClosedEmbedding_subtypeVal.quasiSober
    obtain ⟨l, rfl⟩ := Order.le_krullDim_iff.1 h
    let g (W : IrreducibleCloseds Z) : Z := W.2.genericPoint
    have hg (W : IrreducibleCloseds Z) : IsGenericPoint (g W) (W : Set Z) :=
      W.2.isGenericPoint_genericPoint W.3
    have hl := LTSeries.head_add_length_le_nat (l.map (fun W => pointDim (g W).1)
      fun W W' hW => pointDim_lt f (((hg W').specializes (hW.le (hg W).mem)).map
        continuous_subtype_val) fun he => hW.ne (SetLike.coe_injective
          ((hg W).def.symm.trans ((Subtype.ext he.symm : g W = g W') ▸ (hg W').def))))
    exact ⟨_, (g l.last).2, (Nat.le_add_left _ _).trans hl⟩
  · refine le_trans ?_ ((IsEmbedding.inclusion
      (hZ.closure_subset_iff.2 (Set.singleton_subset_iff.2 hx))).isInducing.topologicalKrullDim_le)
    rw [topologicalKrullDim_closure_singleton f x]
    exact_mod_cast hd

end ComparisonTheorems.GeometricCanonicalBasis
