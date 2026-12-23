/-
The cotangent bundle of a group with the scaling of its fibres.
-/
import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentBundle
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.UnitLeft
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Tensor
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Nondegenerate
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Symplectic
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Weights

/-!
# The cotangent bundle as a correspondence

The points of `ℂ^×` scale the fibres of `T*G ≅ G × 𝔤*` with weight two.  With this scaling the
cotangent bundle of an algebraic group is a correspondence from the group to itself.

## Main results

* `FurtherTheorems.MooreTachikawa.Correspondence.exists_isCotangent`: the cotangent bundle.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup
open LaurentPolynomial (T)

namespace FurtherTheorems.MooreTachikawa

variable {G : ComplexAlgebraicGroup} {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B]
  [Algebra ℂ B] (e : G.CotangentFunctions ≃ₐ[ℂ] A)

/-- An algebra map out of the functions on `T*G` is determined on base and fibre. -/
theorem algHom_ext {F F' : A →ₐ[ℂ] B} (hb : ∀ f, F (e (baseFunction f)) = F' (e (baseFunction f)))
    (hf : ∀ η, F (e (fibreFunction η)) = F' (e (fibreFunction η))) : F = F' := by
  have := cotangentFunctions_algHom_ext (F := F.comp e.toAlgHom) (F' := F'.comp e.toAlgHom) hb hf
  exact AlgHom.ext fun a ↦ by simpa using DFunLike.congr_fun this (e.symm a)

/-- The coaction of the functions on `ℂ^×` that gives the fibre coordinates the weight two. -/
def fibreScaling : A →ₐ[ℂ] A ⊗[ℂ] LaurentPolynomial ℂ :=
  (Algebra.TensorProduct.productMap
    (Algebra.TensorProduct.includeLeft.comp (e.toAlgHom.comp Algebra.TensorProduct.includeLeft))
    (SymmetricAlgebra.lift ((TensorProduct.mk ℂ A (LaurentPolynomial ℂ)).flip (T 2) ∘ₗ
      e.toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ 1 ∘ₗ SymmetricAlgebra.ι ℂ G.LieAlg))).comp
    e.symm.toAlgHom

/-- The functions on the group have weight zero. -/
@[simp]
theorem fibreScaling_base (f : G.functions) :
    fibreScaling e (e (baseFunction f)) = e (baseFunction f) ⊗ₜ 1 := by
  simp [fibreScaling]

/-- The fibre coordinates have weight two. -/
@[simp]
theorem fibreScaling_fibre (η : G.LieAlg) :
    fibreScaling e (e (fibreFunction η)) = e (fibreFunction η) ⊗ₜ T 2 := by
  simp [fibreScaling, ← Algebra.TensorProduct.one_def]

/-- The coaction scales the canonical bracket with weight two. -/
theorem exists_scaling {P : PoissonAlgebra ℂ A}
    (hbb : ∀ f f', P.bracket (e (baseFunction f)) (e (baseFunction f')) = 0)
    (hfb : ∀ η f, P.bracket (e (fibreFunction η)) (e (baseFunction f)) =
      -e (baseFunction (PointDerivation.leftInvariant η f)))
    (hff : ∀ η η', P.bracket (e (fibreFunction η)) (e (fibreFunction η')) =
      -e (fibreFunction ⁅η, η'⁆)) :
    ∃ s : Scaling P, (∀ t f, s.act t (e (baseFunction f)) = e (baseFunction f)) ∧
      ∀ t η, s.act t (e (fibreFunction η)) = t (T 2) • e (fibreFunction η) := by
  have hbf : ∀ f η, P.bracket (e (baseFunction f)) (e (fibreFunction η)) =
      e (baseFunction (PointDerivation.leftInvariant η f)) := fun f η ↦ by
    rw [P.bracket_swap, hfb, neg_neg]
  let x : G.functions ⊕ G.LieAlg → A :=
    Sum.elim (fun f ↦ e (baseFunction f)) fun η ↦ e (fibreFunction η)
  have hx : Algebra.adjoin ℂ (Set.range x) = ⊤ := by
    rw [Set.Sum.elim_range, show Set.range (fun f ↦ e (baseFunction f)) ∪
        Set.range (fun η ↦ e (fibreFunction η)) = e.toAlgHom '' (Set.range (baseFunction (G := G)) ∪
          Set.range (fibreFunction (G := G))) by
      rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]; rfl,
      Algebra.adjoin_image, adjoin_cotangentFunctions, Algebra.map_top]
    exact (AlgHom.range_eq_top _).2 e.surjective
  let w : G.functions ⊕ G.LieAlg → ℤ := Sum.elim (fun _ ↦ 0) fun _ ↦ 2
  have hb : ∀ f, e (baseFunction f) ∈ Scaling.weightSpace (fibreScaling e) 0 := fibreScaling_base e
  have hf : ∀ η, e (fibreFunction η) ∈ Scaling.weightSpace (fibreScaling e) 2 :=
    fibreScaling_fibre e
  have hP : ∀ i j, P.bracket (x i) (x j) ∈
      Scaling.weightSpace (fibreScaling e) (w i + w j - 2) := by
    rintro (f | η) (f' | η')
    · exact (hbb f f').symm ▸ zero_mem _
    · exact (hbf f η').symm ▸ hb _
    · exact (hfb η f').symm ▸ neg_mem (hb _)
    · exact (hff η η').symm ▸ neg_mem (hf _)
  have hc : ∀ i, x i ∈ Scaling.weightSpace (fibreScaling e) (w i) := Sum.rec hb hf
  refine ⟨.ofWeights hx hc hP, fun t f ↦ ?_, fun t η ↦ Scaling.ofWeights_act hx hc hP t (hf η)⟩
  rw [Scaling.ofWeights_act hx hc hP t (hb f), LaurentPolynomial.T_zero, map_one, one_smul]

/-- The functions on `T*G` are reduced. -/
theorem isReduced_cotangentFunctions (G : ComplexAlgebraicGroup) :
    IsReduced G.CotangentFunctions := by
  have := G.finiteType
  have := smooth_of_finiteType_of_charZero ℂ G.functions
  have : IsReduced (SymmetricAlgebra ℂ G.LieAlg) := isReduced_of_injective
    (SymmetricAlgebra.equivMvPolynomial (Module.finBasis ℂ G.LieAlg))
    (SymmetricAlgebra.equivMvPolynomial (Module.finBasis ℂ G.LieAlg)).injective
  refine ⟨fun x ⟨k, hk⟩ ↦ restrictFibre_ext fun g ↦ ?_⟩
  rw [map_zero]
  exact IsReduced.eq_zero _ ⟨k, by rw [← map_pow, hk, map_zero]⟩

/-- The cotangent bundle of a group is a correspondence from the group to itself. -/
theorem Correspondence.exists_isCotangent (G : ComplexAlgebraicGroup) :
    ∃ C : Correspondence G G, C.IsCotangent := by
  have := G.finiteType
  have := smooth_of_finiteType_of_charZero ℂ G.functions
  obtain ⟨X, ⟨e, he⟩, hX⟩ := HamiltonianAlgebra.exists_isCotangent_of_smooth G
  obtain ⟨s, hsb, hsf⟩ := exists_scaling e he.bracket_base he.bracket_fibre_base he.bracket_fibre
  have : IsReduced X.carrier :=
    have := isReduced_cotangentFunctions G
    isReduced_of_injective e.symm e.symm.injective
  have hhol := GarsideBaxter.MooreTachikawa.isHolonomic_cotangent he
  let l : HamiltonianAction X.poisson G := X.action (.inl ())
  let r : HamiltonianAction X.poisson G := X.action (.inr ())
  refine ⟨{
    carrier := X.carrier
    poisson := X.poisson
    isSymplectic := hhol.isHolomorphicSymplecticVariety
    isHolonomic := hhol
    source := l
    target := r
    act_comm := X.act_comm _ _ Sum.inl_ne_inr
    source_comoment := X.act_comoment _ _ Sum.inl_ne_inr
    target_comoment := X.act_comoment _ _ Sum.inr_ne_inl
    scaling := s
    scale_source := fun t g ↦ ?_
    scale_target := fun t g ↦ ?_
    scale_source_comoment := fun t ξ ↦ ?_
    scale_target_comoment := fun t η ↦ ?_ }, e, ?_⟩
  · refine DFunLike.congr_fun (algHom_ext e (F := (s.act t).comp (l.act g))
      (F' := (l.act g).comp (s.act t)) (fun f ↦ ?_) fun η ↦ ?_)
    · simp only [AlgHom.comp_apply, hsb, show l.act g (e (baseFunction f)) = _ from
        he.act_left_base g f]
    · simp only [AlgHom.comp_apply, hsf, map_smul, show l.act g (e (fibreFunction η)) = _ from
        he.act_left_fibre g η]
  · refine DFunLike.congr_fun (algHom_ext e (F := (s.act t).comp (r.act g))
      (F' := (r.act g).comp (s.act t)) (fun f ↦ ?_) fun η ↦ ?_)
    · simp only [AlgHom.comp_apply, hsb, show r.act g (e (baseFunction f)) = _ from
        he.act_right_base g f]
    · simp only [AlgHom.comp_apply, hsf, map_smul, show r.act g (e (fibreFunction η)) = _ from
        he.act_right_fibre g η]
  · refine e.symm.injective (restrictFibre_ext fun g ↦ ?_)
    have h := DFunLike.congr_fun (algHom_ext e
      (F := (restrictFibre g).comp (e.symm.toAlgHom.comp (s.act t)))
      (F' := (SymmetricAlgebra.lift (t (T 2) • SymmetricAlgebra.ι ℂ G.LieAlg)).comp
        ((restrictFibre g).comp e.symm.toAlgHom)) (fun f ↦ by simp [hsb, restrictFibre])
      fun η ↦ by simp [hsf, restrictFibre]) (l.comoment ξ)
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      show restrictFibre g (e.symm (l.comoment ξ)) = _ from he.comoment_left g ξ] at h
    rw [h, SymmetricAlgebra.lift_ι_apply, LinearMap.smul_apply, map_smul, map_smul,
      show restrictFibre g (e.symm (l.comoment ξ)) = _ from he.comoment_left g ξ]
  · rw [show r.comoment η = _ from he.comoment_right η, map_neg, hsf, smul_neg]
  · exact ⟨he.bracket_base, he.bracket_fibre_base, he.bracket_fibre, he.act_left_base,
      he.act_left_fibre, he.act_right_base, he.act_right_fibre, he.comoment_left,
      he.comoment_right, hsb, hsf⟩

end FurtherTheorems.MooreTachikawa
