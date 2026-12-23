/-
The functors of cups and caps do not depend on the reduced word of the longest element.
-/
import Canon.Lemmas.FloerLinks.Webster.BimoduleTensor
import Canon.Lemmas.KhovanovStudies.WebsterCupWord.Proofs.BoxChange
import Canon.Lemmas.KhovanovStudies.WebsterCupWord.Proofs.CapChange

/-!
# Cups and caps along all reduced words of the longest element

For two reduced words of the longest element the boxes of a cap with the labels `μ`, `μ*` are
isomorphic idempotents in degree `0`. A diagram between them, placed below the maxima of the cap,
gives an isomorphism of the bimodules of the coevaluation, so the two words give the same
functors of cups and caps: Webster fixes a word, and nothing depends on it.

## Main results

* `KhovanovStudies.WebsterCupWord.isDerivedTensor_of_iso`: isomorphic bimodules have the same
  derived tensor products.
* `KhovanovStudies.WebsterCupWord.nonempty_quotientBimodule_iso`: two boxes of one shift give
  isomorphic bimodules.
* `KhovanovStudies.WebsterCupWord.isCup_iff_of_isLongestWord`,
  `KhovanovStudies.WebsterCupWord.isCap_iff_of_isLongestWord`: independence of the word.
-/

noncomputable section

universe u v w

open CategoryTheory MulOpposite
open scoped TensorProduct

namespace KhovanovStudies.WebsterCupWord

section Graded

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- Right multiplication by an element of degree `0`. -/
def mulRightHom (U : A) (hU : U ∈ 𝒜 0) :
    GradedModuleCatB.regular 𝒜 ⟶ GradedModuleCatB.regular 𝒜 :=
  GradedModuleCatB.ofLinearMap
    (M := GradedModuleCatB.regular 𝒜) (N := GradedModuleCatB.regular 𝒜)
    (LinearMap.toSpanSingleton A A U) fun n x hx => by
      let y : A := x
      have := SetLike.mul_mem_graded (show y ∈ 𝒜 n from hx) hU
      rwa [add_zero] at this

/-- Two elements of degree `0` that are inverse modulo two homogeneous submodules, and take each
to the other, make the quotients isomorphic. -/
def quotMulRightIso {N N' : Submodule A (GradedModuleCatB.regular 𝒜)}
    (hN : (GradedModuleCatB.regular 𝒜).IsHomogeneous N)
    (hN' : (GradedModuleCatB.regular 𝒜).IsHomogeneous N') (U U' : A) (hU : U ∈ 𝒜 0)
    (hU' : U' ∈ 𝒜 0) (h : ∀ z ∈ N, (mulRightHom U hU).1 z ∈ N')
    (h' : ∀ z ∈ N', (mulRightHom U' hU').1 z ∈ N) (hinv : (U * U' - 1 : A) ∈ N)
    (hinv' : (U' * U - 1 : A) ∈ N') :
    GradedModuleCatB.quotObj N hN ≅ GradedModuleCatB.quotObj N' hN' where
  hom := GradedModuleCatB.quotObjDesc N hN
    (mulRightHom U hU ≫ GradedModuleCatB.quotObjπ N' hN')
    fun z hz => (Submodule.Quotient.mk_eq_zero N').2 (h z hz)
  inv := GradedModuleCatB.quotObjDesc N' hN'
    (mulRightHom U' hU' ≫ GradedModuleCatB.quotObjπ N hN)
    fun z hz => (Submodule.Quotient.mk_eq_zero N).2 (h' z hz)
  hom_inv_id := GradedModuleCatB.hom_ext_apply fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      refine (Submodule.Quotient.eq N).2 ?_
      let x' : A := x
      have := N.smul_mem x' hinv
      show x' * U * U' - x' ∈ N
      change x' * (U * U' - 1) ∈ N at this
      rwa [mul_sub, mul_one, ← mul_assoc] at this
  inv_hom_id := GradedModuleCatB.hom_ext_apply fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      refine (Submodule.Quotient.eq N').2 ?_
      let x' : A := x
      have := N'.smul_mem x' hinv'
      show x' * U' * U - x' ∈ N'
      change x' * (U' * U - 1) ∈ N' at this
      rwa [mul_sub, mul_one, ← mul_assoc] at this

end Graded

section Bimodule

open FoamCat.Webster

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]

/-- A map of graded modules over `A ⊗ B` is one of bimodules. -/
def bimoduleOfLeftMap (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
    {N N' : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)} (f : N ⟶ N') :
    bimoduleOfLeft ψ hψ N ⟶ bimoduleOfLeft ψ hψ N' :=
  ⟨f.1.toAddMonoidHom, fun _ _ => f.1.map_smul _ _, fun _ _ => f.1.map_smul _ _,
    fun z _ hx => f.2 z _ hx⟩

/-- Isomorphic graded modules over `A ⊗ B` are isomorphic bimodules. -/
def bimoduleOfLeftIso (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
    {N N' : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)} (e : N ≅ N') :
    bimoduleOfLeft ψ hψ N ≅ bimoduleOfLeft ψ hψ N' where
  hom := bimoduleOfLeftMap ψ hψ e.hom
  inv := bimoduleOfLeftMap ψ hψ e.inv
  hom_inv_id := RightGradedModuleCat.GradedBimodule.hom_ext fun x =>
    LinearMap.congr_fun (congrArg Subtype.val e.hom_inv_id) x
  inv_hom_id := RightGradedModuleCat.GradedBimodule.hom_ext fun x =>
    LinearMap.congr_fun (congrArg Subtype.val e.inv_hom_id) x

/-- The same for the reflected bimodules. -/
def bimoduleOfLeftSwapIso (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
    {N N' : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)} (e : N ≅ N') :
    bimoduleOfLeftSwap φ hφ N ≅ bimoduleOfLeftSwap φ hφ N' :=
  bimoduleOfLeftIso φ hφ ((GradedModuleCatB.restrict (𝒜 := Submodule.tensorGrading ℬ 𝒜)
    (Algebra.TensorProduct.comm k B A).toAlgHom.toRingHom.toNonUnitalRingHom
    fun _ _ ha => Submodule.comm_mem_tensorGrading ha).mapIso e)

end Bimodule

open FoamCat.Webster KLR KLR.CupCap QuantumGroup FloerLinks.Webster

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]

/-- **A derived tensor product with a bimodule is one with an isomorphic bimodule.** -/
theorem isDerivedTensor_of_iso {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ}
    {ν ν' : Multiset I}
    {P P' : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}
    {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'} (e : P ≅ P')
    (h : IsDerivedTensor P K) : IsDerivedTensor P' K := by
  obtain ⟨hfin, α, hα⟩ := h
  have hfin' : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) P'.carrier) := by
    let f : RestrictScalars k (TensorProductAlgebra Q ls ν) P.carrier →ₗ[k]
        RestrictScalars k (TensorProductAlgebra Q ls ν) P'.carrier :=
      { toFun := fun x => e.hom.1 x
        map_add' := fun x y => map_add e.hom.1 x y
        map_smul' := fun c x => e.hom.2.1 (algebraMap k _ c) x }
    exact Module.Finite.of_surjective f fun y =>
      ⟨e.inv.1 y, DFunLike.congr_fun (congrArg Subtype.val e.inv_hom_id) y⟩
  let η : termwise (tensorWith P) (isDegreeBounded_tensorWith C Q D P) ≅
      termwise (tensorWith P') (isDegreeBounded_tensorWith C Q D P') :=
    NatIso.ofComponents
      (fun X => ObjectProperty.isoMk _
        ((NatIso.mapHomologicalComplex (tensorWithIso e) (ComplexShape.up ℤ)).app X.obj))
      fun f => ObjectProperty.hom_ext _
        ((NatIso.mapHomologicalComplex (tensorWithIso e) (ComplexShape.up ℤ)).hom.naturality f.hom)
  let η' := Functor.isoWhiskerRight η (scaledQuasiIso C Q D ls' ν').Q
  refine ⟨hfin', α ≫ η'.hom, ?_⟩
  rw [Functor.isLeftDerivedFunctor_iff_isRightKanExtension] at hα ⊢
  exact (Functor.isRightKanExtension_iff_of_iso₂ α (α ≫ η'.hom) η' (Iso.refl K) (by simp)).1 hα

variable [Fintype I] [DecidableEq I] {w w' : List I} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν : Multiset I}

omit [Fintype I] in
/-- The homogeneous parts of the relations of a box, as a left ideal, contain the relations. -/
theorem mem_span_components {e : TensorProductAlgebra Q (capPair lamPlus j)
      (capContent C w lamPlus j)}
    {z : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)}
    (hz : z ∈ Submodule.span (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
      (boxRelationSet lamPlus j D e ν)) :
    (z : GradedModuleCatB.regular (capGrading C Q D w lamPlus j ν)) ∈ Submodule.span
      (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
      {y : (GradedModuleCatB.regular (capGrading C Q D w lamPlus j ν)).carrier |
        ∃ z ∈ boxRelationSet lamPlus j D e ν, ∃ n, y = GradedModule.component
          (GradedModuleCatB.regular (capGrading C Q D w lamPlus j ν)).isInternal n z} := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, hs⟩ := GradedModule.exists_sum_component
      (GradedModuleCatB.regular (capGrading C Q D w lamPlus j ν)).isInternal y
    rw [← hs]
    exact Submodule.sum_mem _ fun n _ => Submodule.subset_span
      (M := (GradedModuleCatB.regular (capGrading C Q D w lamPlus j ν)).carrier) ⟨y, hy, n, rfl⟩
  | zero => exact zero_mem _
  | add _ _ _ _ h h' => exact add_mem h h'
  | smul c _ _ h => exact Submodule.smul_mem _ c h

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- A lift of a diagram of degree `0` between the middle arrangements. -/
theorem exists_middleLift {u : TensorProductAlgebra Q (capPair lamPlus j)
      (capContent C w lamPlus j)}
    (hu : u ∈ unitGrading C Q (lamPlus j.castSucc) (lamPlus j.succ)
      (capContent C w lamPlus j) 0) :
    ∃ a, middle C Q w lamPlus j * a = a ∧ a * middle C Q w lamPlus j = a ∧
      a ∈ StendhalAlgebra.grading (form C D) (symmetrizer C D) Q (capPair lamPlus j)
        (capContent C w lamPlus j) 0 ∧
      TensorProductAlgebra.flip Q (capPair lamPlus j) (TensorProductAlgebra.mk Q _ a) =
        TensorProductAlgebra.mk Q _ (middle C Q w lamPlus j) * u *
          TensorProductAlgebra.mk Q _ (middle C Q w lamPlus j) := by
  classical
  have hu' : u ∈ grading C Q D (capPair lamPlus j) (capContent C w lamPlus j) 0 := by
    have := grading_le_grading_scale (D := D) 0 hu
    rwa [mul_zero] at this
  obtain ⟨v, hv, hvu⟩ := TensorProductAlgebra.flip_mem_grading Q (capPair lamPlus j) (form C D)
    (symmetrizer C D) (form_comm C D) hu'
  have hM : middle C Q w lamPlus j * middle C Q w lamPlus j = middle C Q w lamPlus j := by
    rw [middle, finsum_eq_sum_of_fintype]
    refine (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun s _ => ?_)
    refine (Finset.mul_sum _ _ _).trans ((Finset.sum_eq_single s (fun t _ ht => ?_)
      (fun h => absurd (Finset.mem_univ s) h)).trans (StendhalAlgebra.idem_mul_idem Q _ _))
    exact StendhalAlgebra.idem_mul_idem_of_ne Q _ fun h => ht (Subtype.ext h.symm)
  have hMflip : TensorProductAlgebra.flip Q (capPair lamPlus j)
      (TensorProductAlgebra.mk Q _ (middle C Q w lamPlus j)) =
        TensorProductAlgebra.mk Q _ (middle C Q w lamPlus j) := by
    rw [middle, finsum_eq_sum_of_fintype, map_sum, map_sum]
    exact Finset.sum_congr rfl fun s _ => by
      rw [TensorProductAlgebra.mk_idem, TensorProductAlgebra.flip_idem]
  have hM0 : middle C Q w lamPlus j ∈ StendhalAlgebra.grading (form C D) (symmetrizer C D) Q
      (capPair lamPlus j) (capContent C w lamPlus j) 0 := by
    rw [middle, finsum_eq_sum_of_fintype]
    exact sum_mem fun s _ => StendhalAlgebra.idem_mem_grading Q _ _ _ _
  refine ⟨middle C Q w lamPlus j * v * middle C Q w lamPlus j, ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc, ← mul_assoc, hM]
  · rw [mul_assoc, hM]
  · have := StendhalAlgebra.mul_mem_grading Q _ _ _
      (StendhalAlgebra.mul_mem_grading Q _ _ _ hM0 hv) hM0
    rwa [zero_add, zero_add] at this
  · change TensorProductAlgebra.mk Q _ v = _ at hvu
    rw [map_mul (TensorProductAlgebra.mk Q _), map_mul (TensorProductAlgebra.mk Q _),
      TensorProductAlgebra.flip_mul, TensorProductAlgebra.flip_mul, hMflip, hvu,
      TensorProductAlgebra.flip_flip, ← mul_assoc]

section Middle

variable {x₀ : QuantumGroup.IntegrableModule.RootForm C (lamPlus j.castSucc)} {σ : ℕ}
  {e : TensorProductAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j)}
  (he : IsBoxIdem (mu := lamPlus j.succ) C Q D x₀ σ e)

include he in
omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- Arrangements outside the red ends are not seen between two boxes. -/
theorem mul_middle_mul (p q : TensorProductAlgebra Q (capPair lamPlus j)
      (capContent C w lamPlus j)) :
    e * p * TensorProductAlgebra.mk Q _ (middle C Q w lamPlus j) * q * e = e * p * q * e := by
  classical
  let S : Finset (StendhalTriple (capPair lamPlus j) (capContent C w lamPlus j)) :=
    Finset.univ.filter fun s => IsMiddle s
  have hmid : TensorProductAlgebra.mk Q _ (middle C Q w lamPlus j) =
      ∑ s ∈ S, TensorProductAlgebra.idem Q _ s := by
    rw [middle, finsum_eq_sum_of_fintype, map_sum]
    exact (Finset.sum_congr rfl fun s _ => TensorProductAlgebra.mk_idem Q _ _).trans
      (Finset.sum_subtype _ (fun s => by simp [S]) fun s =>
        TensorProductAlgebra.idem Q (capPair lamPlus j) s).symm
  let φ : TensorProductAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j) →+
      TensorProductAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j) :=
    (AddMonoidHom.mulRight e).comp ((AddMonoidHom.mulRight q).comp
      (AddMonoidHom.mulLeft (e * p)))
  conv_rhs => rw [← mul_one (e * p), ← TensorProductAlgebra.sum_idem Q]
  refine (congrArg φ hmid).trans ((map_sum φ _ _).trans
    ((Finset.sum_subset (Finset.subset_univ S) fun s _ hs => ?_).trans (map_sum φ _ _).symm))
  exact he.sandwich s (fun h => hs (Finset.mem_filter.2 ⟨Finset.mem_univ s, h⟩)) p q

end Middle

/-- **Two boxes of one shift give isomorphic bimodules.** -/
theorem nonempty_quotientBimodule_iso {x₀ : QuantumGroup.IntegrableModule.RootForm C (lamPlus j.castSucc)}
    (hx : QuantumGroup.IntegrableModule.Carrier.shapovalov C (lamPlus j.castSucc) x₀ x₀ = 1)
    {σ : ℕ} {e e' : TensorProductAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j)}
    (he : IsBoxIdem (mu := lamPlus j.succ) C Q D x₀ σ e)
    (he' : IsBoxIdem (mu := lamPlus j.succ) C Q D x₀ σ e') (ν : Multiset I) (s : ℤ) :
    Nonempty (quotientBimodule C Q D (⟨capContent C w lamPlus j,
          fun ν => boxRelationSet lamPlus j D e ν⟩ : RelationData Q lamPlus j) s ν ≅
      quotientBimodule C Q D (⟨capContent C w lamPlus j,
          fun ν => boxRelationSet lamPlus j D e' ν⟩ : RelationData Q lamPlus j) s ν) := by
  classical
  have hQ : IsParameterPolynomials C Q := Fact.out
  have hν : Finsupp.toMultiset (Multiset.toFinsupp ν) = ν := Multiset.toFinsupp_toMultiset ν
  have hg : Finsupp.toMultiset (Multiset.toFinsupp (capContent C w lamPlus j)) =
      capContent C w lamPlus j := Multiset.toFinsupp_toMultiset _
  obtain ⟨u, hu, u', hu', hfix, hfix', huu, huu'⟩ := he.exists_pair hx he'
  obtain ⟨a, hal, har, ha0, haf⟩ := exists_middleLift (D := D) hu
  obtain ⟨a', hal', har', ha0', haf'⟩ := exists_middleLift (D := D) hu'
  set M := TensorProductAlgebra.mk Q _ (middle C Q w lamPlus j) with hM
  let U := changeElt C Q w lamPlus j ν hν hg hQ a
  let U' := changeElt C Q w lamPlus j ν hν hg hQ a'
  have hdeg : ∀ b, b ∈ StendhalAlgebra.grading (form C D) (symmetrizer C D) Q (capPair lamPlus j)
      (capContent C w lamPlus j) 0 →
      changeElt C Q w lamPlus j ν hν hg hQ b ∈ capGrading C Q D w lamPlus j ν 0 := fun b hb =>
    finsum_induction _ (zero_mem _) (fun _ _ => add_mem) fun x =>
      capTensor_mem_grading x (toBelow_hom_mem_grading hν hg hQ x hb)
  -- what is killed at one box goes to what is killed at the other
  have hkill : ∀ {f f' : TensorProductAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j)}
      {v v' : TensorProductAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j)},
      IsBoxIdem (mu := lamPlus j.succ) C Q D x₀ σ f →
      IsBoxIdem (mu := lamPlus j.succ) C Q D x₀ σ f' → f * v * f' = v → f' * v' * f = v' →
      v' * v = f' → ∀ z ∈ killedBy C Q D (lamPlus j.castSucc) (lamPlus j.succ) _ f,
        z * (M * v * M) ∈ killedBy C Q D (lamPlus j.castSucc) (lamPlus j.succ) _ f' := by
    intro f f' v v' hf hf' h1 h2 h3 z hz
    refine (hf'.killed_iff _).2 fun p => ?_
    have h := (hf'.killed_iff _).1 (hf.mul_mem_killedBy hf' h1 h2 h3 hz) p
    calc f' * p * (z * (M * v * M)) * f' = f' * (p * z * M * v) * M * 1 * f' := by
          simp only [mul_assoc, one_mul]
      _ = f' * (p * z * M * v) * 1 * f' := by rw [hM, mul_middle_mul hf']
      _ = f' * (p * z) * M * v * f' := by simp only [mul_assoc, one_mul]
      _ = f' * (p * z) * v * f' := by rw [hM, mul_middle_mul hf']
      _ = 0 := by rw [← h]; simp only [mul_assoc]
  have hone : ∀ {f f' : TensorProductAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j)}
      {v v' : TensorProductAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j)},
      IsBoxIdem (mu := lamPlus j.succ) C Q D x₀ σ f → v * v' = f →
      (M * v * M) * (M * v' * M) - 1 ∈
        killedBy C Q D (lamPlus j.castSucc) (lamPlus j.succ) _ f := by
    intro f f' v v' hf h
    refine (hf.killed_iff _).2 fun p => ?_
    rw [mul_sub, sub_mul, mul_one, sub_eq_zero]
    calc f * p * (M * v * M * (M * v' * M)) * f = f * p * M * (v * M * M * v' * M) * f := by
          simp only [mul_assoc]
      _ = f * (p * v) * M * (M * v' * M) * f := by
        rw [hM, mul_middle_mul hf]; simp only [mul_assoc]
      _ = f * (p * v) * M * (v' * M) * f := by
        rw [hM, mul_middle_mul hf]; simp only [mul_assoc]
      _ = f * (p * v * v') * M * 1 * f := by
        rw [hM, mul_middle_mul hf]; simp only [mul_assoc, one_mul]
      _ = f * (p * v * v') * 1 * f := by rw [hM, mul_middle_mul hf]
      _ = f * p * f := by
        rw [mul_one, mul_assoc p, h, ← mul_assoc, mul_assoc _ f f, hf.mul_self]
  have hcomp : ∀ {f : TensorProductAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j)}
      {b b' : StendhalAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j)},
      b * middle C Q w lamPlus j = b → b' * middle C Q w lamPlus j = b' →
      TensorProductAlgebra.flip Q (capPair lamPlus j) (TensorProductAlgebra.mk Q _ (b * b')) - 1 ∈
        killedBy C Q D (lamPlus j.castSucc) (lamPlus j.succ) _ f →
      changeElt C Q w lamPlus j ν hν hg hQ b' * changeElt C Q w lamPlus j ν hν hg hQ b - 1 ∈
        Submodule.span (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
          TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
          (boxRelationSet lamPlus j D f ν) := by
    intro f b b' hb hb' hker
    let _ : Fintype (CapPlace lamPlus j ν) := by unfold CapPlace; infer_instance
    obtain ⟨vb, hvb⟩ := StendhalAlgebra.mk_surjective Q (capPair lamPlus j) (b * b')
    have hx : ∀ x : CapPlace lamPlus j ν,
        capTensor C Q w 1 x (placed C Q w hν hg hQ x b * placed C Q w hν hg hQ x b') -
          capTensor C Q w 1 x 1 = capTensor C Q w 1 x (insertDiagram x (vb - 1)) := by
      intro x
      have h := capTensor_insertDiagram_mul hν hg hQ 1 x vb 1
      rw [mul_one, mul_one, hvb] at h
      rw [← placed_mul, map_sub, map_one, capTensor_sub, h]
      rfl
    have hunit : (∑ x : CapPlace lamPlus j ν, capTensor C Q w 1 x 1) - 1 ∈
        Submodule.span (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
          TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
          (boxRelationSet lamPlus j D f ν) := by
      rw [← neg_sub]
      refine neg_mem (Submodule.subset_span
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ?_))))))))
      show _ = _
      rw [finsum_eq_sum_of_fintype]
      rfl
    have e1 : changeElt C Q w lamPlus j ν hν hg hQ b' * changeElt C Q w lamPlus j ν hν hg hQ b =
        ∑ x : CapPlace lamPlus j ν, capTensor C Q w 1 x
          (placed C Q w hν hg hQ x b * placed C Q w hν hg hQ x b') := by
      conv_lhs => rw [changeElt.eq_def, finsum_eq_sum_of_fintype, Finset.sum_mul]
      simp only [capTensor_mul_changeElt hν hg hQ hb]
    rw [e1, ← sub_add_sub_cancel _ (∑ x : CapPlace lamPlus j ν, capTensor C Q w 1 x 1),
      ← Finset.sum_sub_distrib]
    refine add_mem (sum_mem fun x _ => ?_) hunit
    rw [hx]
    refine Submodule.subset_span
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, vb - 1, ?_, rfl⟩)))))))
    have h1 : TensorProductAlgebra.flip Q (capPair lamPlus j)
        (1 : TensorProductAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j)) = 1 := by
      show unop (TensorProductAlgebra.flipHom Q (capPair lamPlus j) 1) = 1
      rw [map_one, unop_one]
    rw [map_sub, map_one, hvb, map_sub, map_one, map_sub, h1]
    exact hker
  have hrel : ∀ {f f' : TensorProductAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j)}
      {b : StendhalAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j)},
      b ∈ StendhalAlgebra.grading (form C D) (symmetrizer C D) Q (capPair lamPlus j)
        (capContent C w lamPlus j) 0 →
      middle C Q w lamPlus j * b = b → b * middle C Q w lamPlus j = b →
      (∀ z ∈ killedBy C Q D (lamPlus j.castSucc) (lamPlus j.succ) _ f,
        z * TensorProductAlgebra.flip Q (capPair lamPlus j) (TensorProductAlgebra.mk Q _ b) ∈
          killedBy C Q D (lamPlus j.castSucc) (lamPlus j.succ) _ f') →
      ∀ y ∈ Submodule.span (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
          TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
        (components C Q D (⟨capContent C w lamPlus j, fun ν => boxRelationSet lamPlus j D f ν⟩ :
          RelationData Q lamPlus j) ν),
        ∀ hb0 : changeElt C Q w lamPlus j ν hν hg hQ b ∈ capGrading C Q D w lamPlus j ν 0,
        (mulRightHom _ hb0).1 y ∈ Submodule.span
          (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
          TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
        (components C Q D (⟨capContent C w lamPlus j, fun ν => boxRelationSet lamPlus j D f' ν⟩ :
          RelationData Q lamPlus j) ν) := by
    intro f f' b hb0 hbl hbr hK y hy hU0
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z, hz, n, rfl⟩ := hy
      have hmem := mem_span_components (mul_changeElt_mem hν hg hQ hbl hbr hK hz)
      have hhom : (GradedModuleCatB.regular (capGrading C Q D w lamPlus j ν)).IsHomogeneous
          (Submodule.span _ (components C Q D (⟨capContent C w lamPlus j,
            fun ν => boxRelationSet lamPlus j D f' ν⟩ : RelationData Q lamPlus j) ν)) :=
        GradedModuleCatB.isHomogeneous_span (by
          rintro y ⟨z, -, n, rfl⟩
          exact ⟨n, GradedModule.component_mem _ n z⟩)
      have h := (GradedModuleCatB.isHomogeneous_iff_component_mem _).1 hhom n _ hmem
      exact Eq.subst (motive := fun t => t ∈ Submodule.span
          (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
            TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
          (components C Q D (⟨capContent C w lamPlus j, fun ν => boxRelationSet lamPlus j D f' ν⟩ :
            RelationData Q lamPlus j) ν))
        (GradedModuleCatB.component_hom_apply (mulRightHom _ hU0) n z) h
    | zero => rw [map_zero]; exact zero_mem _
    | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
    | smul c y _ h => rw [map_smul]; exact Submodule.smul_mem _ c h
  refine ⟨(shiftFunctor _ s).mapIso (quotMulRightIso _ _ U U' (hdeg a ha0) (hdeg a' ha0')
    (fun y hy => hrel (f := e) (f' := e') ha0 hal har ?_ y hy _)
    (fun y hy => hrel (f := e') (f' := e) ha0' hal' har' ?_ y hy _)
    (mem_span_components (e := e) (hcomp (f := e) har' har ?_))
    (mem_span_components (e := e') (hcomp (f := e') har har' ?_)))⟩
  · intro z hz
    rw [haf]
    exact hkill he he' hfix hfix' huu' z hz
  · intro z hz
    rw [haf']
    exact hkill he' he hfix' hfix huu z hz
  · rw [map_mul, TensorProductAlgebra.flip_mul, haf, haf']
    exact hone (f' := e') he huu
  · rw [map_mul, TensorProductAlgebra.flip_mul, haf, haf']
    exact hone (f' := e) he' huu'

variable {Φ : Cat C Q D (lamPlus ∘ gapSkip j) ⥤ Cat C Q D lamPlus}
  {Ψ : Cat C Q D lamPlus ⥤ Cat C Q D (lamPlus ∘ gapSkip j)}

/-- The box of another word among the boxes of this one, with isomorphic bimodules. -/
theorem exists_relationData_eq (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w')
    (hdual : lamPlus j.succ = dualWeight C w (lamPlus j.castSucc)) :
    ∃ e e', relationData C Q D lamPlus j w = (⟨capContent C w lamPlus j,
        fun ν => boxRelationSet lamPlus j D e ν⟩ : RelationData Q lamPlus j) ∧
      relationData C Q D lamPlus j w' = (⟨capContent C w lamPlus j,
        fun ν => boxRelationSet lamPlus j D e' ν⟩ : RelationData Q lamPlus j) ∧
      ∀ ν s, Nonempty (quotientBimodule C Q D (⟨capContent C w lamPlus j,
          fun ν => boxRelationSet lamPlus j D e ν⟩ : RelationData Q lamPlus j) s ν ≅
        quotientBimodule C Q D (⟨capContent C w lamPlus j,
          fun ν => boxRelationSet lamPlus j D e' ν⟩ : RelationData Q lamPlus j) s ν) := by
  have hC := CartanDatum.IsLongestWord.isFiniteType C hw
  have hdual' : lamPlus j.succ = dualWeight C w' (lamPlus j.castSucc) :=
    hdual.trans (FoamCat.Webster.dualWeight_eq_of_isLongestWord C hw hw' _)
  let x₀ := IntegrableModule.RootForm.extremalVector C (lamPlus j.castSucc) w.reverse
  have hx : IntegrableModule.Carrier.shapovalov C (lamPlus j.castSucc) x₀ x₀ = 1 :=
    shapovalov_extremalVector_reverse C w (lamPlus j.castSucc) hC hw
  have key : ∀ B : Σ' g : Multiset I, TensorProductAlgebra Q (capPair lamPlus j) g,
      IsBoxIdem (mu := lamPlus j.succ) C Q D x₀ (boxShift C w (lamPlus j.castSucc)) B.2 →
      B.1 = capContent C w lamPlus j → ∃ e', B = ⟨capContent C w lamPlus j, e'⟩ ∧
        IsBoxIdem (mu := lamPlus j.succ) C Q D x₀ (boxShift C w (lamPlus j.castSucc)) e' := by
    rintro ⟨g, e⟩ he rfl
    exact ⟨e, rfl, he⟩
  obtain ⟨e', hB, he'⟩ := key (capBox C Q lamPlus j w') (by
      have h := isBoxIdem_boxData (C := C) (Q := Q) hC hw' D hdual'
      rwa [boxShift_eq_of_isLongestWord C hw' hw,
        show IntegrableModule.RootForm.extremalVector C (lamPlus j.castSucc) w'.reverse = x₀ from
          IntegrableModule.RootForm.extremalVector_eq_of_isLongestWord C _ hC
            (CartanDatum.IsLongestWord.reverse C hw') (CartanDatum.IsLongestWord.reverse C hw)]
        at h)
    (FoamCat.Webster.content_eq_of_isLongestWord C hw' hw _)
  let R : (Σ' g : Multiset I, TensorProductAlgebra Q (capPair lamPlus j) g) →
      RelationData Q lamPlus j :=
    fun B => ⟨B.1, relationSet C Q D lamPlus j B⟩
  refine ⟨(capBox C Q lamPlus j w).2, e', congrArg (PSigma.mk _) (funext (setOf_isCapRelation w)),
    (congrArg (PSigma.mk _) (funext (setOf_isCapRelation w'))).trans (congrArg R hB),
    fun ν s => nonempty_quotientBimodule_iso hx (isBoxIdem_boxData hC hw D hdual) he' ν s⟩

/-- **A cup does not depend on the reduced word of the longest element.** -/
theorem isCup_iff_of_isLongestWord (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w')
    (hdual : lamPlus j.succ = dualWeight C w (lamPlus j.castSucc)) :
    IsCup C D Q w lamPlus j Φ ↔ IsCup C D Q w' lamPlus j Φ := by
  obtain ⟨e₀, e', hR₀, hR, hiso⟩ := exists_relationData_eq (Q := Q) (D := D) hw hw' hdual
  let P : RelationData Q lamPlus j → ℕ → ℕ → ℕ → Prop := fun S σ a t =>
    (∀ ν : Multiset I, ∃ K : ScaledDerivedCategory C Q D (lamPlus ∘ gapSkip j) ν ⥤
        ScaledDerivedCategory C Q D lamPlus (ν + S.1),
      IsDerivedTensor (bimoduleOfLeft (TensorProductAlgebra.flipHom Q lamPlus)
          (unop_flipHom_mem C Q D) (quotientBimodule C Q D S (-(D * σ : ℤ)) ν)) K ∧
        Nonempty (Φ ⋙ Pi.eval _ (ν + S.1) ≅ Pi.eval _ ν ⋙ K ⋙
          shift C Q D lamPlus (ν + S.1) (D * a) (-(t : ℤ)))) ∧
    ∀ μ : Multiset I, ¬S.1 ≤ μ →
      ∀ X : Cat C Q D (lamPlus ∘ gapSkip j), Limits.IsZero ((Φ.obj X) μ)
  have e : ∀ v : List I, IsCup C D Q v lamPlus j Φ = P (relationData C Q D lamPlus j v)
      (boxShift C v (lamPlus j.castSucc)) (KLR.CupCap.twoRho C v (lamPlus j.castSucc))
      (twoRhoCheck C v (lamPlus j.castSucc)) := fun _ => rfl
  rw [e, e, hR₀, hR, boxShift_eq_of_isLongestWord C hw' hw, twoRho_eq_sum_content,
    twoRho_eq_sum_content, twoRhoCheck_eq_card_content, twoRhoCheck_eq_card_content,
    FoamCat.Webster.content_eq_of_isLongestWord C hw' hw]
  constructor <;> rintro ⟨hK, hzero⟩ <;> refine ⟨fun ν => ?_, hzero⟩ <;>
    obtain ⟨K, hKd, hKi⟩ := hK ν <;>
    obtain ⟨γ⟩ := hiso ν (-(D * boxShift C w (lamPlus j.castSucc) : ℤ))
  · exact ⟨K, isDerivedTensor_of_iso (bimoduleOfLeftIso _ _ γ) hKd, hKi⟩
  · exact ⟨K, isDerivedTensor_of_iso (bimoduleOfLeftIso _ _ γ.symm) hKd, hKi⟩

/-- **A cap does not depend on the reduced word of the longest element.** -/
theorem isCap_iff_of_isLongestWord (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w')
    (hdual : lamPlus j.succ = dualWeight C w (lamPlus j.castSucc)) :
    IsCap C D Q w lamPlus j Ψ ↔ IsCap C D Q w' lamPlus j Ψ := by
  obtain ⟨e₀, e', hR₀, hR, hiso⟩ := exists_relationData_eq (Q := Q) (D := D) hw hw' hdual
  let P : RelationData Q lamPlus j → ℕ → Prop := fun S σ =>
    ∀ ν : Multiset I, ∃ K : ScaledDerivedCategory C Q D lamPlus (ν + S.1) ⥤
        ScaledDerivedCategory C Q D (lamPlus ∘ gapSkip j) ν,
      IsDerivedTensor (bimoduleOfLeftSwap (TensorProductAlgebra.flipHom Q (lamPlus ∘ gapSkip j))
          (unop_flipHom_mem C Q D) (quotientBimodule C Q D S (-(D * σ : ℤ)) ν)) K ∧
        Nonempty (Ψ ⋙ Pi.eval _ ν ≅ Pi.eval _ (ν + S.1) ⋙ K)
  have e : ∀ v : List I, IsCap C D Q v lamPlus j Ψ = P (relationData C Q D lamPlus j v)
      (boxShift C v (lamPlus j.castSucc)) := fun _ => rfl
  rw [e, e, hR₀, hR, boxShift_eq_of_isLongestWord C hw' hw]
  constructor <;> intro hK ν <;>
    obtain ⟨K, hKd, hKi⟩ := hK ν <;>
    obtain ⟨γ⟩ := hiso ν (-(D * boxShift C w (lamPlus j.castSucc) : ℤ))
  · exact ⟨K, isDerivedTensor_of_iso (bimoduleOfLeftSwapIso _ _ γ) hKd, hKi⟩
  · exact ⟨K, isDerivedTensor_of_iso (bimoduleOfLeftSwapIso _ _ γ.symm) hKd, hKi⟩

end KhovanovStudies.WebsterCupWord

end
