import Canon.Bridge.Proofs.TensorCat.RibbonFusion
import Canon.HigherFusion.WalkerWang.SMatrix
import Canon.Lemmas.Checks.FusionCoordinates
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Trace
import Canon.Models.LatticeConjectures.CategoryWitness
import Canon.Other.Proofs.Lemmas.Category.Modular.SMatrix

/-!
# Normalised S-matrices

`Canon.normalizedSMatrix` is the matrix of traces of double braidings of the simple objects of a
spherical braided category, divided by a square root of the dimension of the category.
`HigherFusion.WalkerWang.normalizedSMatrix` is computed from the multiplicities, the quantum
dimensions and the topological spins of a braided fusion theory, the coordinates of a unitary
braided fusion category.  We prove that the first matrix, for the ribbon category described by a
braided fusion theory and the positive square root, is the second one.  Every braided fusion theory
describes such a category, so the second matrix is the first one for unitary categories with their
positive dimensions.

## Main results

* `labelEquiv`: labels correspond to classes of simple objects.
* `normalizedSMatrix_eq`: the two matrices agree.
* `exists_normalizedSMatrix_eq`: every braided fusion theory has a category to
  which this applies.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

namespace Published.Links.NormalizedSMatrix

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C}

/-- A braided category with the coordinates of a braided fusion theory is a fusion category. -/
theorem isFusion_of_isCoordinatesOf (hS : B.IsCoordinatesOf θ S) : IsFusion ℂ C := by
  have hr := hS.nonempty_rigidCategory
  obtain ⟨⟨_, _⟩, _, hss, -, hsimple, -, hsurj, hfin, -, -, unit, e, -⟩ := hS
  have hend (i : M) (f : S i ⟶ S i) : ∃ c : ℂ, f = c • 𝟙 (S i) := by
    have := hsimple i
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (hfin i) (id_nonzero (S i)) f
    exact ⟨c, hc.symm⟩
  have hort (i j : M) (h : i ≠ j) (f : S i ⟶ S j) : f = 0 := by
    have : IsEmpty (T.V T.one j i) := ⟨fun x => h (T.vacuum_left j i x).symm⟩
    have h1 : Subsingleton (S i ⟶ S T.one ⊗ S j) := (e T.one j i).repr.toEquiv.subsingleton
    have h2 : f ≫ (λ_ (S j)).inv ≫ unit.inv ▷ S j = 0 := Subsingleton.elim _ _
    have h3 := congrArg (fun g => g ≫ unit.hom ▷ S j ≫ (λ_ (S j)).hom) h2
    simpa [← comp_whiskerRight_assoc] using h3
  refine SemisimpleAbelian.isFusion_of_split_family ℂ S hend hort (fun X => ?_) hr inferInstance
    inferInstance ?_
  · obtain ⟨n, W, b, hW, ⟨hb⟩, he⟩ := hss.isSemisimpleObject X
    choose l f using fun i => hsurj (W i) (hW i)
    refine ⟨n, l, ⟨b.pt, fun i => b.π i ≫ (f i).some.hom, fun i => (f i).some.inv ≫ b.ι i,
      fun i j => ?_⟩, ⟨isBilimitOfTotal _ ?_⟩, he⟩
    · split_ifs with h
      · subst h
        simp
      · simp [bicone_ι_π_ne_assoc b h]
    · simpa using IsBilimit.total hb
  · have h1 := hsimple T.one
    have h0 : 𝟙 (𝟙_ C) ≠ 0 := fun h => id_nonzero (S T.one) (by
      rw [← unit.hom_inv_id, ← Category.id_comp unit.inv, h, zero_comp, comp_zero])
    refine ⟨fun a b hab => smul_left_injective ℂ h0 ?_, fun f => ?_⟩
    · simpa [algebraMap_end_apply] using hab
    · obtain ⟨c, hc⟩ := hend T.one (unit.hom ≫ f ≫ unit.inv)
      refine ⟨c, ?_⟩
      rw [algebraMap_end_apply]
      have h2 := congrArg (fun g => unit.inv ≫ g ≫ unit.hom) hc
      simpa using h2.symm

/-- The class of simple objects of a label, for a category with the coordinates of a braided fusion
theory: this is a bijection between labels and classes. -/
noncomputable def labelEquiv (hS : B.IsCoordinatesOf θ S) : M ≃ Canon.SimpleClass C :=
  Equiv.ofBijective
    (fun a => haveI := LatticeConjectures.Coordinates.simple hS a; Canon.SimpleClass.mk (S a)) (by
    refine ⟨fun a b h => ?_, fun s => ?_⟩
    · have := LatticeConjectures.Coordinates.simple hS a
      have := LatticeConjectures.Coordinates.simple hS b
      exact LatticeConjectures.Coordinates.eq_of_iso hS a b (Canon.SimpleClass.mk_eq_mk_iff.1 h)
    · obtain ⟨X, hX, rfl⟩ := Canon.SimpleClass.mk_surjective s
      obtain ⟨a, ⟨f⟩⟩ := LatticeConjectures.Coordinates.exists_label_iso hS X hX
      have := LatticeConjectures.Coordinates.simple hS a
      exact ⟨a, Canon.SimpleClass.mk_eq_mk_iff.2 ⟨f.symm⟩⟩)

/-- The chosen object of the class of a label is isomorphic to the object of the label. -/
theorem nonempty_rep_labelEquiv_iso (hS : B.IsCoordinatesOf θ S) (a : M) :
    Nonempty ((labelEquiv hS a).rep ≅ S a) :=
  haveI := LatticeConjectures.Coordinates.simple hS a
  Canon.SimpleClass.rep_mk (S a)

/-- The endomorphisms of the unit object of such a category are the scalars. -/
theorem hasScalarEnd_unit_of_isCoordinatesOf (hS : B.IsCoordinatesOf θ S) :
    Canon.HasScalarEnd_o ℂ (𝟙_ C) := by
  obtain ⟨f⟩ := LatticeConjectures.Coordinates.nonempty_vacuum_iso hS
  refine Canon.HasScalarEnd_o.of_finrank ℂ ?_
  rw [← LatticeConjectures.Coordinates.finrank_end hS T.one]
  exact (Linear.homCongr ℂ f.symm f.symm).finrank_eq

/-- Such a category has finitely many classes of simple objects. -/
theorem finite_simpleClass_of_isCoordinatesOf (hS : B.IsCoordinatesOf θ S) :
    Finite (Canon.SimpleClass C) :=
  Finite.of_equiv M (labelEquiv hS)

section Trace

variable [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The trace of the double braiding of the objects of two labels. -/
theorem endScalar_sPairing_eq (hC : IsPremodular ℂ θ) (hS : B.IsCoordinatesOf θ S) (a b : M) :
    endScalar ℂ (sPairing θ (S a) (S b)) =
      ∑ c, (Fintype.card (T.V a b c) : ℂ) * T.qdim c * T.topologicalSpin B c /
        (T.topologicalSpin B a * T.topologicalSpin B b) := by
  have := hC.1
  have hu : Function.Bijective (algebraMap ℂ (End (𝟙_ C))) :=
    IsTensor.unit_end (k := ℂ) (C := C)
  obtain ⟨σ⟩ := LatticeConjectures.Skein.exists_splittings hC hS
  have key (c : M) (ψ : T.V a b c) :
      endScalar ℂ (ribbonTrace θ ((σ.fuse ψ ≫ σ.split a b c ψ) ≫
        (β_ (S a) (S b)).hom ≫ (β_ (S b) (S a)).hom)) =
      T.qdim c * T.topologicalSpin B c / (T.topologicalSpin B a * T.topologicalSpin B b) := by
    have h0 : T.topologicalSpin B a * T.topologicalSpin B b ≠ 0 :=
      mul_ne_zero (B.topologicalSpin_ne_zero a) (B.topologicalSpin_ne_zero b)
    rw [eq_div_iff h0, mul_comm, ← CraneYetter.endScalar_ribbonTrace_smul hu, Category.assoc,
      ← Linear.comp_smul, hS.smul_comp_braiding, Linear.comp_smul,
      CraneYetter.endScalar_ribbonTrace_smul hu, ribbonTrace_comm, σ.split_fuse, if_pos rfl,
      mul_comm]
    exact congrArg (· * _) (LatticeConjectures.Skein.ribbonScalarDim_eq_qdim hC hS c)
  rw [sPairing, ← Category.id_comp ((β_ (S a) (S b)).hom ≫ (β_ (S b) (S a)).hom),
    ← σ.sum_fuse_split a b]
  simp only [Preadditive.sum_comp, CraneYetter.endScalar_ribbonTrace_sum hu, key]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end Trace

section Ribbon

variable [RightRigidCategory C] [Canon.RibbonCategory C] [Canon.HasScalarEnd_o ℂ (𝟙_ C)]
  [Finite (Canon.SimpleClass C)]

/-- The dimension of a ribbon category with the coordinates of a braided fusion theory is the sum
of the squares of the quantum dimensions of the labels. -/
theorem sphericalDim_eq (hS : B.IsCoordinatesOf (otherTwist C) S) :
    Canon.sphericalDim ℂ C = ((∑ s, T.qdim s * T.qdim s : ℝ) : ℂ) := by
  obtain ⟨⟨_, _⟩, -⟩ := id hS
  have hC : IsPremodular ℂ (otherTwist C) :=
    ⟨isFusion_of_isCoordinatesOf hS, isRibbon_otherTwist C⟩
  have hq (X : C) : Canon.qdim ℂ X = ribbonScalarDim ℂ (otherTwist C) X := by
    have h := qdim_eq_ribbonScalarDim ℂ (isRibbon_otherTwist C) X
    rwa [toOtherRibbonCategory_otherTwist] at h
  rw [Canon.sphericalDim, Complex.ofReal_sum]
  refine (Fintype.sum_equiv (labelEquiv hS) _ _ fun a => ?_).symm
  obtain ⟨f⟩ := nonempty_rep_labelEquiv_iso hS a
  rw [Canon.qdim_congr f, hq, LatticeConjectures.Skein.ribbonScalarDim_eq_qdim hC hS, sq,
    Complex.ofReal_mul]

/-- **Normalised S-matrices.**  For a ribbon category whose coordinates are a fusion theory with a
braiding `B`, and for the square root of its dimension with positive real part, the matrix
`Canon.normalizedSMatrix` is the matrix `HigherFusion.WalkerWang.normalizedSMatrix B`, the classes
of simple objects being indexed by the labels. -/
theorem normalizedSMatrix_eq (hS : B.IsCoordinatesOf (otherTwist C) S) {D : ℂ}
    (hD : D ^ 2 = Canon.sphericalDim ℂ C) (hpos : 0 < D.re) (a b : M) :
    Canon.normalizedSMatrix ℂ C D hD (labelEquiv hS a) (labelEquiv hS b) =
      HigherFusion.WalkerWang.normalizedSMatrix B a b := by
  obtain ⟨⟨_, _⟩, -⟩ := id hS
  have hC : IsPremodular ℂ (otherTwist C) :=
    ⟨isFusion_of_isCoordinatesOf hS, isRibbon_otherTwist C⟩
  have hh (X Y : C) : Canon.hopfLinkScalar ℂ X Y = endScalar ℂ (sPairing (otherTwist C) X Y) := by
    have h := otherHopfLinkScalar_eq ℂ (isRibbon_otherTwist C) X Y
    rwa [toOtherRibbonCategory_otherTwist] at h
  have hroot : D = ((Real.sqrt (∑ s, T.qdim s * T.qdim s) : ℝ) : ℂ) := by
    have h0 : (0 : ℝ) ≤ ∑ s, T.qdim s * T.qdim s :=
      Finset.sum_nonneg fun s _ => mul_self_nonneg _
    have h1 : D ^ 2 = ((Real.sqrt (∑ s, T.qdim s * T.qdim s) : ℝ) : ℂ) ^ 2 := by
      rw [hD, sphericalDim_eq hS, ← Complex.ofReal_pow, Real.sq_sqrt h0]
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 h1).resolve_right fun h2 => ?_
    rw [h2, Complex.neg_re, Complex.ofReal_re] at hpos
    exact absurd (Real.sqrt_nonneg _) (not_le.2 (neg_pos.1 hpos))
  obtain ⟨f⟩ := nonempty_rep_labelEquiv_iso hS a
  obtain ⟨g⟩ := nonempty_rep_labelEquiv_iso hS b
  rw [HigherFusion.WalkerWang.normalizedSMatrix, ← endScalar_sPairing_eq hC hS, ← hh,
    ← Canon.hopfLinkScalar_congr f g, ← hroot]
  rfl

end Ribbon

/-- Every fusion theory with a braiding gives the coordinates of a ribbon category, and its matrix
`HigherFusion.WalkerWang.normalizedSMatrix` is the matrix `Canon.normalizedSMatrix` of that
category. -/
theorem exists_normalizedSMatrix_eq {T : FusionTheory M} (B : T.Braiding) :
    letI := B.braidedCategory
    letI := LatticeConjectures.CategoryWitness.rightRigidObj T
    ∃ (_ : Canon.RibbonCategory T.Obj) (_ : Canon.HasScalarEnd_o ℂ (𝟙_ T.Obj))
      (_ : Finite (Canon.SimpleClass T.Obj)) (D : ℂ) (hD : D ^ 2 = Canon.sphericalDim ℂ T.Obj)
      (hS : B.IsCoordinatesOf (otherTwist T.Obj) (FusionTheory.simpleObj T)),
      ∀ a b, Canon.normalizedSMatrix ℂ T.Obj D hD (labelEquiv hS a) (labelEquiv hS b) =
        HigherFusion.WalkerWang.normalizedSMatrix B a b := by
  let _ := B.braidedCategory
  let _ := LatticeConjectures.CategoryWitness.rightRigidObj T
  obtain ⟨hC, hS⟩ := LatticeConjectures.CategoryWitness.isPremodular_isCoordinatesOf_obj B
  let _ : Canon.RibbonCategory T.Obj := toOtherRibbonCategory B.twistNatIso hC.2
  have hS : B.IsCoordinatesOf (otherTwist T.Obj) (FusionTheory.simpleObj T) := hS
  have := hasScalarEnd_unit_of_isCoordinatesOf hS
  have := finite_simpleClass_of_isCoordinatesOf hS
  have h0 : 0 < ∑ s, T.qdim s * T.qdim s :=
    Finset.sum_pos (fun s _ => mul_pos (T.qdim_pos s) (T.qdim_pos s)) ⟨T.one, Finset.mem_univ _⟩
  have hD : ((Real.sqrt (∑ s, T.qdim s * T.qdim s) : ℝ) : ℂ) ^ 2 =
      Canon.sphericalDim ℂ T.Obj := by
    rw [sphericalDim_eq hS, ← Complex.ofReal_pow, Real.sq_sqrt h0.le]
  exact ⟨_, _, _, _, hD, hS, normalizedSMatrix_eq hS hD (Real.sqrt_pos.2 h0)⟩

end Published.Links.NormalizedSMatrix
