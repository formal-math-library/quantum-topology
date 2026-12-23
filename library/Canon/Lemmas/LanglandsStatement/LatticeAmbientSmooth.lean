import Canon.LanglandsStatement.Satake.LatticeAmbient
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Scheme
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# The lattice ambient varieties are smooth and proper

Grassmannians are proper, by the Plücker embedding, and smooth, their charts being formally smooth:
a matrix with an invertible minor lifts along nilpotent thickenings. Both properties pass to finite
disjoint unions and to finite products over the base.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

/-- Smoothness is local at the source. -/
theorem AlgebraicGeometry.isZariskiLocalAtSource_smooth : IsZariskiLocalAtSource @Smooth.{u} :=
  @HasRingHomProperty.instIsZariskiLocalAtSource @Smooth.{u} RingHom.Smooth inferInstance

/-- Smooth maps form a multiplicative class. -/
theorem AlgebraicGeometry.isMultiplicative_smooth :
    MorphismProperty.IsMultiplicative @Smooth.{u} where
  id_mem _ := inferInstance

attribute [local instance] AlgebraicGeometry.isZariskiLocalAtSource_smooth
  AlgebraicGeometry.isMultiplicative_smooth

namespace Grassmannian

variable {k : Type u} [CommRing k] {ι : Type u} {d : ℕ}

/-- The entries of the chart matrix generate the coordinate ring of the chart. -/
theorem aeval_chartMatrix_surjective (J : Fin d → ι) :
    Function.Surjective (MvPolynomial.aeval (R := k)
      fun p : Fin d × ι => chartMatrix (k := k) J p.1 p.2) := by
  intro z
  obtain ⟨n, s, hs, rfl⟩ := HomogeneousLocalization.Away.mk_surjective _ (coordinate_mem_grading J) z
  refine ⟨eval (genericMatrix k ι d) s, ?_⟩
  rw [← eval_chartMatrix hs]
  let π : MvPolynomial (Fin d × ι) k →ₐ[k]
      HomogeneousLocalization.Away (grading k ι d) (coordinate (k := k) J) :=
    MvPolynomial.aeval fun p : Fin d × ι => chartMatrix (k := k) J p.1 p.2
  have h : (genericMatrix k ι d).map π = chartMatrix J := by
    ext a i
    simp [π, genericMatrix]
  conv_rhs => rw [← h]
  exact (AlgHom.congr_fun (eval_map (k := k) π (genericMatrix k ι d)) s).symm

/-- The coordinate ring of a chart is of finite type. -/
theorem finiteType_away [Finite ι] (J : Fin d → ι) :
    Algebra.FiniteType k (HomogeneousLocalization.Away (grading k ι d) (coordinate (k := k) J)) :=
  Algebra.FiniteType.of_surjective _ (aeval_chartMatrix_surjective J)

/-- The point of a matrix is natural in algebra maps. -/
theorem comp_liftPoint {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (φ : A →ₐ[k] B) (M : Matrix (Fin d) ι A) {J : Fin d → ι}
    (h : IsUnit (M.submatrix id J).det) (h' : IsUnit ((M.map φ).submatrix id J).det) :
    φ.comp (liftPoint M (isUnit_eval_coordinate (k := k) h)) =
      liftPoint (M.map φ) (isUnit_eval_coordinate h') := by
  ext z
  obtain ⟨n, s, hs, rfl⟩ := HomogeneousLocalization.Away.mk_surjective _ (coordinate_mem_grading J) z
  rw [AlgHom.comp_apply, liftPoint_mk, liftPoint_mk, map_mul, map_pow]
  simp only [eval_map, AlgHom.comp_apply]
  congr 2
  refine (Units.inv_eq_of_mul_eq_one_right ?_).symm
  simp only [IsUnit.unit_spec]
  rw [← map_mul, IsUnit.mul_val_inv, map_one]

/-- The coordinate ring of a chart is formally smooth. -/
theorem formallySmooth_away (J : Fin d → ι) :
    Algebra.FormallySmooth k
      (HomogeneousLocalization.Away (grading k ι d) (coordinate (k := k) J)) := by
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI θ => ?_
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin d) ι B,
      M.map (Ideal.Quotient.mkₐ k I) = (chartMatrix J).map θ :=
    ⟨Matrix.of fun a i => (Ideal.Quotient.mk_surjective (θ (chartMatrix J a i))).choose,
      Matrix.ext fun a i => (Ideal.Quotient.mk_surjective (θ (chartMatrix J a i))).choose_spec⟩
  have h' : IsUnit ((M.map (Ideal.Quotient.mkₐ k I)).submatrix id J).det := by
    rw [hM]; exact isUnit_minor_map_chartMatrix θ
  have h : IsUnit (M.submatrix id J).det := by
    refine (IsNilpotent.isUnit_quotient_mk_iff ⟨2, hI⟩).1 ?_
    rw [← Ideal.Quotient.mkₐ_eq_mk k I, AlgHom.map_det]
    exact h'
  refine ⟨liftPoint M (isUnit_eval_coordinate h), (comp_liftPoint _ M h h').trans ?_⟩
  simp only [hM]
  exact liftPoint_map_chartMatrix θ

/-- The Grassmannian is smooth. -/
theorem smooth_toBase (K ι : Type u) [Field K] [Finite ι] (d : ℕ) : Smooth (toBase K ι d) := by
  refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Smooth.{u}) _
    (iSup_basicOpen_coordinate K ι d)).2 fun J => ?_
  let R := HomogeneousLocalization.Away (grading K ι d) (coordinate (k := K) J)
  have := finiteType_away (k := K) J
  have := formallySmooth_away (k := K) J
  have hs : (algebraMap K R).Smooth := by
    rw [RingHom.smooth_algebraMap]
    exact ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩
  have h : Smooth (Spec.map (CommRingCat.ofHom (algebraMap K R))) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth.{u})).2 hs
  rw [show (Proj.basicOpen (grading K ι d) (coordinate J)).ι =
      (Proj.basicOpenIsoSpec (grading K ι d) _ (coordinate_mem_grading J) one_pos).hom ≫
        Proj.awayι (grading K ι d) _ (coordinate_mem_grading J) one_pos from
    (Iso.hom_inv_id_assoc _ _).symm, Category.assoc, toBase, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp]
  exact MorphismProperty.comp_mem @Smooth.{u} _ _ inferInstance h

/-- The Grassmannian is proper. -/
theorem isProper_toBase (k ι : Type u) [CommRing k] [Finite ι] (d : ℕ) :
    IsProper (toBase k ι d) := by
  obtain ⟨n, g, hg, e⟩ := exists_isClosedImmersion_projectiveSpace k ι d
  rw [← e]
  infer_instance

end Grassmannian

namespace LanglandsStatement

/-- A finite disjoint union of proper maps to an affine scheme is proper. -/
theorem isProper_sigmaDesc {R : CommRingCat.{u}} {n : ℕ} (Y : Fin n → Scheme.{u})
    (f : ∀ i, Y i ⟶ Spec R) (hf : ∀ i, IsProper (f i)) : IsProper (Sigma.desc f) := by
  let X : Fin n → Scheme.{u} := fun _ => Spec R
  have hmap : IsProper (Limits.Sigma.map (g := X) f) := by
    refine IsZariskiLocalAtTarget.of_openCover (P := @IsProper) (sigmaOpenCover X) fun i => ?_
    have hr : (Limits.Sigma.map (g := X) f) ⁻¹ᵁ (Sigma.ι X i).opensRange =
        (Sigma.ι Y i).opensRange := by
      ext y
      obtain ⟨j, y, rfl⟩ : ∃ (j : Fin n) (z : Y j), Sigma.ι Y j z = y :=
        (sigmaOpenCover.{u} Y).exists_eq y
      change (Sigma.ι Y j ≫ Limits.Sigma.map (g := X) f) y ∈ Set.range (Sigma.ι X i) ↔
        Sigma.ι Y j y ∈ Set.range (Sigma.ι Y i)
      rw [Sigma.ι_map, Scheme.Hom.comp_apply]
      constructor
      · rintro ⟨z, hz⟩
        obtain rfl : i = j := by_contra fun ne =>
          (disjoint_opensRange_sigmaι X i j ne).le_bot
            (x := Sigma.ι X i z) ⟨⟨z, rfl⟩, ⟨f j y, hz.symm⟩⟩
        exact ⟨y, rfl⟩
      · rintro ⟨z, hz⟩
        obtain rfl : i = j := by_contra fun ne =>
          (disjoint_opensRange_sigmaι Y i j ne).le_bot
            (x := Sigma.ι Y i z) ⟨⟨z, rfl⟩, ⟨y, hz.symm⟩⟩
        exact ⟨f i y, rfl⟩
    have hpb := IsOpenImmersion.isPullback (f i) (Sigma.ι Y i) (Sigma.ι X i)
      (Limits.Sigma.map (g := X) f) (Sigma.ι_map _ _) hr
    change IsProper (pullback.snd (Limits.Sigma.map (g := X) f) (Sigma.ι X i))
    rw [← hpb.flip.isoPullback_inv_snd]
    have := hf i
    infer_instance
  have hfin : IsProper (Sigma.desc fun i => 𝟙 (X i) : ∐ X ⟶ Spec R) := by
    let X' : ULift.{u} (Fin n) → Scheme.{u} := fun _ => Spec R
    let r : ∐ X' ≅ ∐ X := Sigma.reindex Equiv.ulift X
    have e : (r.hom ≫ Sigma.desc fun i => 𝟙 (X i) : ∐ X' ⟶ Spec R) =
        sigmaSpec (fun _ : ULift.{u} (Fin n) => R) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R (ULift.{u} (Fin n) → R))) := by
      refine Sigma.hom_ext _ _ fun i => ?_
      rw [ι_sigmaSpec_assoc, ← Spec.map_comp]
      refine Eq.trans ?_ (Spec.map_id _).symm
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ Sigma.desc fun i => 𝟙 (X i))
        (Sigma.ι_reindex_hom Equiv.ulift X i)).trans ?_
      exact Sigma.ι_desc (fun i => 𝟙 (X i)) i.down
    have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R (ULift.{u} (Fin n) → R)))) := by
      rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
      infer_instance
    have h : IsFinite (r.hom ≫ Sigma.desc fun i => 𝟙 (X i) : ∐ X' ⟶ Spec R) := by
      rw [e]; exact MorphismProperty.comp_mem @IsFinite _ _ inferInstance inferInstance
    have : IsFinite (Sigma.desc fun i => 𝟙 (X i) : ∐ X ⟶ Spec R) := by
      rw [← r.inv_hom_id_assoc (Sigma.desc fun i => 𝟙 (X i) : ∐ X ⟶ Spec R)]
      exact MorphismProperty.comp_mem @IsFinite.{u} _ _ inferInstance h
    infer_instance
  have e : Sigma.desc f = Limits.Sigma.map (g := X) f ≫ Sigma.desc fun i => 𝟙 (X i) :=
    Sigma.hom_ext _ _ fun i => (Sigma.ι_desc f i).trans
      ((((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Sigma.desc fun i => 𝟙 (X i))
        (Sigma.ι_map (g := X) f i))).trans (Category.assoc _ _ _)).trans
          ((f i ≫= Sigma.ι_desc (fun i => 𝟙 (X i)) i).trans (Category.comp_id _))).symm
  rw [e]
  exact MorphismProperty.comp_mem @IsProper _ _ hmap hfin

/-- A class of maps stable under composition and base change is closed under finite products over
a base. -/
theorem isClosedUnderFiniteProducts_overObj {S : Scheme.{u}} (P : MorphismProperty Scheme.{u})
    [P.IsMultiplicative] [P.IsStableUnderBaseChange] :
    (P.overObj (X := S)).IsClosedUnderFiniteProducts := by
  have : (P.overObj (X := S)).IsClosedUnderBinaryProducts := .mk' fun X hX => by
    obtain ⟨F, hF⟩ := hX
    have hl : P (F.obj ⟨.left⟩).hom := hF _
    have hr : P (F.obj ⟨.right⟩).hom := hF _
    let e : limit F ≅ F.obj ⟨.left⟩ ⨯ F.obj ⟨.right⟩ := HasLimit.isoOfNatIso (diagramIsoPair F)
    let e' := e.hom.left ≫ (Over.prodLeftIsoPullback _ _).hom
    have h : (limit F).hom = e' ≫ pullback.fst _ _ ≫ (F.obj ⟨.left⟩).hom := by
      simp [e']
    show P (limit F).hom
    rw [h]
    have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget S).map e.hom))
    have : IsIso e' := inferInstance
    exact MorphismProperty.RespectsIso.precomp (P := P) e' _
      (P.comp_mem _ _ (MorphismProperty.pullback_fst _ _ hr) hl)
  exact ObjectProperty.IsClosedUnderFiniteProducts.mk'

namespace MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The lattice ambient over a field is smooth. -/
theorem smooth_latticeAmbient (N : ℕ) (K : Type u) [Field K] :
    Smooth (ρ.latticeAmbient N K).hom := by
  have := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of K)) @Smooth.{u}
  exact ObjectProperty.prop_product (P := MorphismProperty.overObj @Smooth.{u}) fun j =>
    IsZariskiLocalAtSource.sigmaDesc (P := @Smooth.{u}) fun d =>
      Grassmannian.smooth_toBase K (ρ.Slots j N) d

/-- The lattice ambient is proper. -/
theorem isProper_latticeAmbient (N : ℕ) (K : Type u) [CommRing K] :
    IsProper (ρ.latticeAmbient N K).hom := by
  have := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of K)) @IsProper
  exact ObjectProperty.prop_product (P := MorphismProperty.overObj @IsProper) fun j =>
    isProper_sigmaDesc _ _ fun d => Grassmannian.isProper_toBase K (ρ.Slots j N) d

/-- The lattice ambient over a field is smooth, as an instance. -/
instance instSmoothLatticeAmbient (N : ℕ) (K : Type u) [Field K] :
    Smooth (ρ.latticeAmbient N K).hom :=
  ρ.smooth_latticeAmbient N K

/-- The lattice ambient is proper, as an instance. -/
instance instIsProperLatticeAmbient (N : ℕ) (K : Type u) [CommRing K] :
    IsProper (ρ.latticeAmbient N K).hom :=
  ρ.isProper_latticeAmbient N K

end MatrixRealisation

end LanglandsStatement
