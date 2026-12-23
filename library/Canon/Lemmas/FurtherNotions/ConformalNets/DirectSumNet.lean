/-
A finite direct sum of conformal nets is conformal.
-/
import Canon.Lemmas.ConformalNet.Summand
import Canon.Lemmas.FurtherNotions.ConformalNets.NetIsomorphism
import Canon.Lemmas.VonNeumann.StandardForm.Existence
import Canon.Lemmas.VonNeumann.StandardForm.Uniqueness

/-!
# Direct sums of conformal nets

A finite direct sum of conformal nets on separable spaces is a conformal net.

## Main results

* `FurtherNotions.ConformalNets.exists_rep_of_summands`: representations on orthogonal summands.
* `FurtherNotions.ConformalNets.exists_centralFamily_of_isDirectSum`: the members of a direct sum are
  summands.
* `FurtherNotions.ConformalNets.isConformal_of_isDirectSum`: a finite direct sum of conformal nets.
-/

open Filter Topology VonNeumannAlgebra ConformalNet TopologicalSpace
open scoped InnerProductSpace

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- Normal representations on finitely many orthogonal summands of a space add up to one. -/
theorem exists_rep_of_summands {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra H} {ι : Type} [Fintype ι] {L : ι → Type}
    [∀ i, NormedAddCommGroup (L i)] [∀ i, InnerProductSpace ℂ (L i)] [∀ i, CompleteSpace (L i)]
    (V : ∀ i, L i →ₗᵢ[ℂ] K) (ho : ∀ i j, i ≠ j → ∀ v w, ⟪V i v, V j w⟫_ℂ = 0)
    (hs : ∀ k, ∃ v : ∀ i, L i, ∑ i, V i (v i) = k)
    (θ : ∀ i, M.toStarSubalgebra →⋆ₐ[ℂ] (L i →L[ℂ] L i)) (hθ : ∀ i, IsNormalMap fun x => θ i x) :
    ∃ Θ : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K), IsNormalMap (fun x => Θ x) ∧
      ∀ i x v, Θ x (V i v) = V i (θ i x v) := by
  classical
  let T : ∀ i, L i →L[ℂ] K := fun i => (V i).toContinuousLinearMap
  have hT : ∀ i v, (T i).adjoint (V i v) = v := fun i v => ext_inner_left ℂ fun w => by
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact (V i).inner_map_map w v
  have hT' : ∀ i j, i ≠ j → ∀ v, (T j).adjoint (V i v) = 0 := fun i j hij v =>
    ext_inner_left ℂ fun w => by
      rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
      exact ho j i hij.symm w v
  have hext : ∀ {A B : K →L[ℂ] K}, (∀ i v, A (V i v) = B (V i v)) → A = B := fun h =>
    ContinuousLinearMap.ext fun k => by
      obtain ⟨v, rfl⟩ := hs k
      simp only [map_sum, h]
  let op : M.toStarSubalgebra → (K →L[ℂ] K) := fun x => ∑ i, T i ∘L θ i x ∘L (T i).adjoint
  have hop : ∀ x i v, op x (V i v) = V i (θ i x v) := fun x i v => by
    show (∑ j, T j ∘L θ j x ∘L (T j).adjoint) (V i v) = _
    rw [sum_apply, Finset.sum_eq_single i]
    · exact congrArg (fun w => V i (θ i x w)) (hT i v)
    · intro j _ hj
      show T j (θ j x ((T j).adjoint (V i v))) = 0
      rw [hT' i j hj.symm, map_zero, map_zero]
    · exact fun h => absurd (Finset.mem_univ i) h
  let Θ : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K) :=
    { toFun := op
      map_one' := hext fun i v => by rw [hop, map_one]; rfl
      map_mul' := fun x y => hext fun i v => by
        rw [hop, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hop, hop]
      map_zero' := hext fun i v => by rw [hop, map_zero]; simp
      map_add' := fun x y => hext fun i v => by
        rw [hop, map_add, add_apply, add_apply, hop, hop, map_add]
      commutes' := fun c => hext fun i v => by
        rw [hop, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, smul_apply, smul_apply, map_smul]
        rfl
      map_star' := fun x => by
        show ∑ i, T i ∘L θ i (star x) ∘L (T i).adjoint =
          star (∑ i, T i ∘L θ i x ∘L (T i).adjoint)
        rw [star_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc] }
  refine ⟨Θ, isNormalMap_of_dense (s := ⋃ i, Set.range (V i)) (fun x => Θ x)
    (norm_starAlgHom_le Θ) ?_ ?_, fun i x v => hop x i v⟩
  · convert dense_univ
    refine Set.eq_univ_of_forall fun k => ?_
    obtain ⟨v, rfl⟩ := hs k
    exact Submodule.sum_mem _ fun i _ => Submodule.subset_span
      (Set.mem_iUnion.2 ⟨i, v i, rfl⟩)
  · intro x hx a ha b hb
    obtain ⟨i, v, rfl⟩ := Set.mem_iUnion.1 ha
    obtain ⟨j, w, rfl⟩ := Set.mem_iUnion.1 hb
    have hv : ∀ y, Θ y (V i v) = V i (θ i y v) := fun y => hop y i v
    simp only [hv]
    by_cases hij : j = i
    · subst hij
      simp only [LinearIsometry.inner_map_map]
      exact ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 ((hθ j).2 x hx) v w
    · simp only [ho j i hij]
      exact tendsto_const_nhds

section Summands

variable {C : Net} {n : ℕ} (P : Fin n → Net.CentralFamily C)
  (ho : ∀ i j, i ≠ j → ∀ I, (P i).proj I * (P j).proj I = 0) (hone : ∀ I, ∑ i, (P i).proj I = 1)
  (hP : ∀ i, (P i).summand.SatisfiesAxioms)

/-- The inclusion of the space of a summand. -/
def summandIncl (i : Fin n) (I : Interval) : ((P i).summandAlg I).space →ₗᵢ[ℂ] (C.alg I).space :=
  (fixedSpace ((P i).proj I).1).subtypeₗᵢ

/-- An element of the net acts on the space of a summand as its restriction. -/
theorem apply_summandIncl (i : Fin n) {I : Interval} (x : (C.alg I).Elements)
    (v : ((P i).summandAlg I).space) :
    x.1 (summandIncl P i I v) = summandIncl P i I (((P i).projection I x).1 v) :=
  rfl

include hone in
/-- Every vector is a sum of vectors in the spaces of the summands. -/
theorem exists_sum_summandIncl {I : Interval} (k : (C.alg I).space) :
    ∃ v : ∀ i, ((P i).summandAlg I).space, ∑ i, summandIncl P i I (v i) = k := by
  refine ⟨fun i => ⟨((P i).proj I).1 k, ?_⟩, ?_⟩
  · rw [mem_fixedSpace, ← mul_apply_eq_comp, ((P i).isStarProjection_coe I).isIdempotentElem.eq]
  · have h := congrArg (fun x : (C.alg I).Elements => x.1 k) (hone I)
    have h' : (∑ i, (P i).proj I : (C.alg I).Elements).1 = ∑ i, ((P i).proj I).1 :=
      map_sum (C.alg I).alg.toStarSubalgebra.subtype _ _
    simp only [h', sum_apply] at h
    exact h

include ho in
/-- The spaces of two summands are orthogonal. -/
theorem inner_summandIncl (i j : Fin n) (hij : i ≠ j) (I : Interval)
    (v : ((P i).summandAlg I).space) (w : ((P j).summandAlg I).space) :
    ⟪summandIncl P i I v, summandIncl P j I w⟫_ℂ = 0 := by
  have hv : ((P i).proj I).1 (summandIncl P i I v) = summandIncl P i I v := (mem_fixedSpace _).1 v.2
  have hw : ((P j).proj I).1 (summandIncl P j I w) = summandIncl P j I w := (mem_fixedSpace _).1 w.2
  rw [← hv, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ((P i).isStarProjection_coe I).isSelfAdjoint.star_eq, ← hw, ← mul_apply_eq_comp,
    show ((P i).proj I).1 * ((P j).proj I).1 = 0 from congrArg Subtype.val (ho i j hij I),
    zero_apply, inner_zero_right]

include ho in
/-- The coefficients of an element of the net are the sums of those of its restrictions. -/
theorem inner_sum_summandIncl {I : Interval} (x : (C.alg I).Elements)
    (v w : ∀ i, ((P i).summandAlg I).space) :
    ⟪∑ i, summandIncl P i I (v i), x.1 (∑ i, summandIncl P i I (w i))⟫_ℂ =
      ∑ i, ⟪v i, ((P i).projection I x).1 (w i)⟫_ℂ := by
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [apply_summandIncl]
  rw [inner_sum, Finset.sum_eq_single i]
  · exact (summandIncl P i I).inner_map_map _ _
  · exact fun j _ hj => inner_summandIncl P ho i j hj.symm I _ _
  · exact fun h => absurd (Finset.mem_univ i) h

include hone in
/-- An element of the net is determined by its restrictions. -/
theorem ext_projection {I : Interval} {x y : (C.alg I).Elements}
    (h : ∀ i, (P i).projection I x = (P i).projection I y) : x = y := by
  refine Subtype.ext (ContinuousLinearMap.ext fun k => ?_)
  obtain ⟨v, rfl⟩ := exists_sum_summandIncl P hone k
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [apply_summandIncl, apply_summandIncl, h]

include ho hone hP in
/-- Continuity of a direct sum. -/
theorem continuous_of_summands {I J : Interval} (f : ℕ → Interval.Emb I J) (g : Interval.Emb I J)
    (hfg : Interval.Emb.TendstoSmooth f g) (ξ η : (C.alg J).space) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x : (C.alg I).Elements, ‖x.1‖ ≤ 1 →
      ‖⟪ξ, (C.map (f k) x).1 η⟫_ℂ - ⟪ξ, (C.map g x).1 η⟫_ℂ‖ ≤ ε := by
  obtain ⟨v, rfl⟩ := exists_sum_summandIncl P hone ξ
  obtain ⟨w, rfl⟩ := exists_sum_summandIncl P hone η
  have hn : (0 : ℝ) < n + 1 := by positivity
  filter_upwards [eventually_all.2 fun i => (hP i).continuous f g hfg (v i) (w i) (ε / (n + 1))
    (by positivity)] with k hk x hx
  rw [inner_sum_summandIncl P ho, inner_sum_summandIncl P ho, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ fun i _ => ?_).trans (b := ∑ _ : Fin n, ε / (n + 1)) ?_
  · have h := hk i ((P i).projection I x)
      (((isNormalMap_cornerMap ((P i).proj_mem_centreAlgebra I)).1 x).trans hx)
    rwa [(P i).summand_map_projection, (P i).summand_map_projection] at h
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
      div_le_iff₀ hn]
    nlinarith

include hone hP in
/-- Strong additivity of a direct sum. -/
theorem isGeneratedBy_of_summands {I J K : Interval} (f : Interval.Emb I K) (g : Interval.Emb J K)
    (hc : f.range ∪ g.range = K.carrier) :
    (C.alg K).alg.IsGeneratedBy
      (Set.range (fun x => (C.map f x).1) ∪ Set.range (fun y => (C.map g y).1)) := by
  have hsub : Set.range (fun x => (C.map f x).1) ∪ Set.range (fun y => (C.map g y).1) ⊆
      (C.alg K).alg := Set.union_subset (Set.range_subset_iff.2 fun x => (C.map f x).2)
    (Set.range_subset_iff.2 fun y => (C.map g y).2)
  refine ⟨hsub, fun Q hQ z hz => ?_⟩
  let N := generated (Set.range (fun x => (C.map f x).1) ∪ Set.range (fun y => (C.map g y).1))
  have hNC : N ≤ (C.alg K).alg := generated_le hsub
  have hpN : ∀ i, ((P i).proj K).1 ∈ N := fun i =>
    subset_generated _ (Or.inl ⟨(P i).proj I, congrArg Subtype.val ((P i).map_proj f)⟩)
  have hp : ∀ i, ((P i).proj K).1 ∈ centreAlgebra N := fun i => (mem_centreAlgebra _).2 ⟨hpN i,
    mem_commutant_iff.2 fun w hw =>
      (congrArg Subtype.val ((P i).commute K ⟨w, hNC hw⟩).eq).symm⟩
  have key : ∀ i, z * ((P i).proj K).1 ∈ N := fun i => by
    have hle : ((P i).summandAlg K).alg ≤ centralCorner (hp i) :=
      ((hP i).strongAdditivity f g hc).2 ?_
    · obtain ⟨w, hw⟩ := (mem_centralCorner_iff (hp i) ((P i).isStarProjection_coe K)).1
        (hle ((P i).projection K ⟨z, hz⟩).2)
      have : z * ((P i).proj K).1 = w.1 * ((P i).proj K).1 := ContinuousLinearMap.ext fun k => by
        have hk : ((P i).proj K).1 k ∈ fixedSpace ((P i).proj K).1 := by
          rw [mem_fixedSpace, ← mul_apply_eq_comp,
            ((P i).isStarProjection_coe K).isIdempotentElem.eq]
        exact congrArg Subtype.val (congrArg (fun T => T ⟨_, hk⟩) hw.symm)
      rw [this]
      exact mul_mem w.2 (hpN i)
    · rintro _ (⟨y, rfl⟩ | ⟨y, rfl⟩)
      · obtain ⟨x, rfl⟩ := (P i).projection_surjective I y
        exact (congrArg (· ∈ centralCorner (hp i)) (congrArg Subtype.val
          ((P i).summand_map_projection f x))).mpr
            (cornerHom_mem (hp i) ⟨_, subset_generated _ (Or.inl ⟨x, rfl⟩)⟩)
      · obtain ⟨x, rfl⟩ := (P i).projection_surjective J y
        exact (congrArg (· ∈ centralCorner (hp i)) (congrArg Subtype.val
          ((P i).summand_map_projection g x))).mpr
            (cornerHom_mem (hp i) ⟨_, subset_generated _ (Or.inr ⟨x, rfl⟩)⟩)
  have hsum : z = ∑ i, z * ((P i).proj K).1 := by
    have h := congrArg Subtype.val (hone K)
    have h' : (∑ i, (P i).proj K : (C.alg K).Elements).1 = ∑ i, ((P i).proj K).1 :=
      map_sum (C.alg K).alg.toStarSubalgebra.subtype _ _
    rw [h'] at h
    rw [← Finset.mul_sum, h]
    exact (mul_one z).symm
  rw [hsum]
  exact generated_le hQ (sum_mem fun i _ => key i)

include ho hone hP in
/-- The split property of a direct sum. -/
theorem split_of_summands {I J K : Interval} (f : Interval.Emb I K) (g : Interval.Emb J K)
    (hf : f.IsPreserving) (hg : g.IsPreserving) (hd : Disjoint f.range g.range) :
    ∃ Φ : NormalStarAlgHom (spatialTensor (C.alg I).alg (C.alg J).alg) (C.alg K).alg,
      (∀ x, Φ (leftFactor _ x) = C.map f x) ∧ ∀ y, Φ (rightFactor _ y) = C.map g y := by
  choose Φ hl hr using fun i => (hP i).split f g hf hg hd
  let q : ∀ i L, NormalStarAlgHom (C.alg L).alg ((P i).summandAlg L).alg := fun i L =>
    ⟨(P i).projection L, isNormalMap_cornerMap ((P i).proj_mem_centreAlgebra L)⟩
  choose t htl htr using fun i => NormalStarAlgHom.exists_tensor (q i I) (q i J)
  obtain ⟨Θ, hΘ, hV⟩ := exists_rep_of_summands (fun i => summandIncl P i K)
    (fun i j hij => inner_summandIncl P ho i j hij K) (exists_sum_summandIncl P hone)
    (fun i => ((Φ i).comp (t i)).rep) fun i => ((Φ i).comp (t i)).isNormalMap_rep
  have hext : ∀ {A B : (C.alg K).space →L[ℂ] (C.alg K).space},
      (∀ i v, A (summandIncl P i K v) = B (summandIncl P i K v)) → A = B := fun h =>
    ContinuousLinearMap.ext fun k => by
      obtain ⟨v, rfl⟩ := exists_sum_summandIncl P hone k
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => h i _
  have h₁ : ∀ x, Θ (leftFactor _ x) = (C.map f x).1 := fun x => hext fun i v => by
    rw [hV, apply_summandIncl, ← (P i).summand_map_projection]
    exact congrArg (fun a => summandIncl P i K (a.1 v))
      ((congrArg (Φ i) (htl i x)).trans (hl i ((P i).projection I x)))
  have h₂ : ∀ y, Θ (rightFactor _ y) = (C.map g y).1 := fun y => hext fun i v => by
    rw [hV, apply_summandIncl, ← (P i).summand_map_projection]
    exact congrArg (fun a => summandIncl P i K (a.1 v))
      ((congrArg (Φ i) (htr i y)).trans (hr i ((P i).projection J y)))
  refine ⟨.ofRep Θ hΘ (IsNormalMap.apply_mem_of_generators le_rfl Θ hΘ (C.alg K).alg ?_),
    fun x => Subtype.ext (h₁ x), fun y => Subtype.ext (h₂ y)⟩
  rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
  · exact ⟨leftFactor _ ⟨x, hx⟩, rfl, (h₁ ⟨x, hx⟩).symm ▸ (C.map f _).2⟩
  · exact ⟨rightFactor _ ⟨y, hy⟩, rfl, (h₂ ⟨y, hy⟩).symm ▸ (C.map g _).2⟩

include ho in
/-- Elements of the summands come together from an element of the net. -/
theorem exists_projection_eq {I : Interval} (y : ∀ i, ((P i).summandAlg I).Elements) :
    ∃ x, ∀ i, (P i).projection I x = y i := by
  refine ⟨∑ j, (P j).extend I (y j), fun i => ?_⟩
  rw [map_sum, Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h]
  · exact (P i).projection_extend (y i)
  · have h0 : (P i).projection I ((P j).proj I) = 0 := by
      rw [← mul_one ((P i).projection I ((P j).proj I)), ← (P i).projection_proj, ← map_mul,
        ho j i hj, map_zero]
    rw [← (P j).projection_extend (y j), (P j).extend_projection, map_mul, h0, mul_zero]

include ho hone hP in
/-- Inner covariance of a direct sum. -/
theorem innerCovariance_of_summands {I : Interval} (f : Interval.Emb I I)
    (hf : f.range = I.carrier) (hfix : ∃ ε > (0 : ℝ), ∀ x : I.carrier,
      (x : ℝ) < I.lo + ε ∨ I.hi - ε < (x : ℝ) → f x = x) :
    ∃ u ∈ unitary (C.alg I).Elements, ∀ x, C.map f x = u * x * star u := by
  choose u hu h using fun i => (hP i).innerCovariance f hf hfix
  obtain ⟨w, hw⟩ := exists_projection_eq P ho u
  refine ⟨w, Unitary.mem_iff.2 ⟨ext_projection P hone fun i => ?_,
    ext_projection P hone fun i => ?_⟩, fun x => ext_projection P hone fun i => ?_⟩
  · rw [map_mul, map_star, hw, map_one]
    exact (hu i).1
  · rw [map_mul, map_star, hw, map_one]
    exact (hu i).2
  · rw [map_mul, map_mul, map_star, hw]
    exact ((P i).summand_map_projection f x).symm.trans (h i _)

include ho hone in
/-- The vacuum sector axiom of a direct sum. -/
theorem extendsToDouble_of_summands {I J D : Interval} [SeparableSpace (C.alg I).space]
    (j : Interval.Emb J I) (s t : Interval.Emb J D) (h : ∀ i, (P i).summand.ExtendsToDouble
      ((P i).summand.alg I) ((P i).summand.map j) s t) :
    C.ExtendsToDouble (C.alg I) (C.map j) s t := by
  obtain ⟨S⟩ := nonempty_standardForm (C.alg I).alg
  choose T Φ hΦ hs ht using h
  have hz := fun i => (P i).proj_mem_centreAlgebra I
  have hp := fun i => (P i).isStarProjection_coe I
  choose U hU _ hUr _ using fun i => (T i).exists_unitary (S.centralCorner (hz i) (hp i))
  let V : ∀ i, (T i).space →ₗᵢ[ℂ] S.space := fun i =>
    (fixedSpace (S.rep ((P i).proj I))).subtypeₗᵢ.comp (U i).toLinearIsometry
  have hVp : ∀ i v, S.rep ((P i).proj I) (V i v) = V i v := fun i v =>
    (mem_fixedSpace _).1 (U i v).2
  have hVo : ∀ i j, i ≠ j → ∀ v w, ⟪V i v, V j w⟫_ℂ = 0 := fun i j hij v w => by
    rw [← hVp i v, ← hVp j w, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, ← map_star,
      ((P i).isStarProjection I).isSelfAdjoint.star_eq, ← mul_apply_eq_comp, ← map_mul,
      ho i j hij, map_zero, zero_apply, inner_zero_right]
  have hVs : ∀ k : S.space, ∃ v : ∀ i, (T i).space, ∑ i, V i (v i) = k := fun k => by
    refine ⟨fun i => (U i).symm
      ⟨S.rep ((P i).proj I) k, S.rep_apply_mem_fixedSpace (hz i) (hp i) k⟩, ?_⟩
    have h₁ : ∀ i, V i ((U i).symm ⟨S.rep ((P i).proj I) k,
        S.rep_apply_mem_fixedSpace (hz i) (hp i) k⟩) = S.rep ((P i).proj I) k := fun i =>
      congrArg Subtype.val ((U i).apply_symm_apply _)
    simp only [h₁]
    rw [← sum_apply, ← map_sum, hone, map_one]
    rfl
  obtain ⟨Θ, hΘ, hV⟩ := exists_rep_of_summands V hVo hVs
    (fun i => (Φ i).comp ((P i).projection D)) fun i =>
      (hΦ i).comp ⟨(P i).projection D, isNormalMap_cornerMap ((P i).proj_mem_centreAlgebra D)⟩
  have hext : ∀ {A B : S.space →L[ℂ] S.space}, (∀ i v, A (V i v) = B (V i v)) → A = B := fun h =>
    ContinuousLinearMap.ext fun k => by
      obtain ⟨v, rfl⟩ := hVs k
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => h i _
  refine ⟨S, Θ, hΘ, fun x => hext fun i v => ?_, fun x => hext fun i v => ?_⟩
  · rw [hV]
    have h₁ : Φ i ((P i).projection D (C.map s x)) = (T i).rep ((P i).projection I (C.map j x)) :=
      (congrArg (Φ i) ((P i).summand_map_projection s x)).symm.trans ((hs i _).trans
        (congrArg (T i).rep ((P i).summand_map_projection j x)))
    refine (congrArg (fun a : (T i).space →L[ℂ] (T i).space => V i (a v)) h₁).trans
      ((congrArg Subtype.val (hU i _ v)).trans ?_)
    exact S.rep_cornerExtend_cornerMap_apply (hz i) (hp i) _ (U i v)
  · rw [hV]
    have h₁ : Φ i ((P i).projection D (C.map t x)) =
        ((T i).right ((P i).projection I (C.map j x))).unop :=
      (congrArg (Φ i) ((P i).summand_map_projection t x)).symm.trans ((ht i _).trans
        (congrArg (fun a => ((T i).right a).unop) ((P i).summand_map_projection j x)))
    refine (congrArg (fun a : (T i).space →L[ℂ] (T i).space => V i (a v)) h₁).trans
      ((congrArg Subtype.val (hUr i _ v)).trans ?_)
    exact S.right_cornerExtend_cornerMap_apply (hz i) (hp i) _ (U i v)

include ho hone hP in
/-- A net whose summands satisfy the axioms satisfies them. -/
theorem satisfiesAxioms_of_summands (hs : ∀ I, SeparableSpace (C.alg I).space) :
    C.SatisfiesAxioms where
  continuous := continuous_of_summands P ho hone hP
  locality {I J K} f g hd x y := ext_projection P hone fun i => by
    rw [map_mul, map_mul]
    have hf := (P i).summand_map_projection f x
    have hg := (P i).summand_map_projection g y
    exact hf ▸ hg ▸ (hP i).locality f g hd _ _
  strongAdditivity := isGeneratedBy_of_summands P hone hP
  split := split_of_summands P ho hone hP
  innerCovariance := innerCovariance_of_summands P ho hone hP
  vacuumSectorLo I _ h h' := extendsToDouble_of_summands P ho hone _ _ _ fun i =>
    (hP i).vacuumSectorLo I h h'
  vacuumSectorHi I _ h h' := extendsToDouble_of_summands P ho hone _ _ _ fun i =>
    (hP i).vacuumSectorHi I h h'

end Summands

/-- **The members of a direct sum are summands**: up to isomorphism they are cut out by orthogonal
central families of sum one. -/
theorem exists_centralFamily_of_isDirectSum {C : Net} {n : ℕ} {A : Fin n → Net}
    (h : C.IsDirectSum A) : ∃ P : Fin n → Net.CentralFamily C,
      (∀ i j, i ≠ j → ∀ I, (P i).proj I * (P j).proj I = 0) ∧ (∀ I, ∑ i, (P i).proj I = 1) ∧
        ∀ i, ∃ ρ : ∀ I, ((P i).summand.alg I).Elements →⋆ₐ[ℂ] ((A i).alg I).Elements,
          (∀ I, Function.Bijective (ρ I)) ∧
            ∀ {I J : Interval} (f : Interval.Emb I J) x,
              ρ J ((P i).summand.map f x) = (A i).map f (ρ I x) := by
  classical
  obtain ⟨π, hπ, hb⟩ := h
  have hext : ∀ {I} {x y : (C.alg I).Elements}, (∀ i, π i I x = π i I y) → x = y := fun h =>
    (hb _).1 (funext h)
  choose p hp using fun (i : Fin n) I => (hb I).2 (Pi.single i 1)
  have hp' : ∀ i j I, π j I (p i I) = if j = i then 1 else 0 := fun i j I =>
    (congrFun (hp i I) j).trans <| by
      by_cases hj : j = i
      · subst hj
        simp
      · rw [Pi.single_eq_of_ne hj, if_neg hj]
  let P : Fin n → Net.CentralFamily C := fun i =>
    { proj := p i
      commute := fun I x => hext fun j => by
        rw [map_mul, map_mul, hp']
        split_ifs <;> simp
      isStarProjection := fun I => ⟨hext fun j => by
        rw [map_mul, hp']
        split_ifs <;> simp, hext fun j => by
        rw [map_star, hp']
        split_ifs <;> simp⟩
      map_proj := fun {I J} f => hext fun j => by
        rw [hπ, hp', hp']
        split_ifs
        exacts [(A j).map_one f, map_zero _] }
  let ρ : ∀ i I, ((P i).summandAlg I).Elements →⋆ₐ[ℂ] ((A i).alg I).Elements := fun i I =>
    { toFun := fun y => π i I ((P i).extend I y)
      map_one' := (congrArg (π i I) (cornerExtend_one _ _)).trans ((hp' i i I).trans (if_pos rfl))
      map_mul' := fun x y => (congrArg (π i I) (cornerExtend_map_mul _ _ x y)).trans (map_mul _ _ _)
      map_zero' := (congrArg (π i I) (map_zero _)).trans (map_zero _)
      map_add' := fun x y => (congrArg (π i I) (map_add _ x y)).trans (map_add _ _ _)
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, map_smul]
        exact congrArg (c • ·) ((congrArg (π i I) (cornerExtend_one _ _)).trans
          ((hp' i i I).trans (if_pos rfl)))
      map_star' := fun x => (congrArg (π i I) (cornerExtend_star _ _ x)).trans (map_star _ _) }
  have hρ : ∀ i I x, ρ i I ((P i).projection I x) = π i I x := fun i I x => by
    show π i I ((P i).extend I ((P i).projection I x)) = _
    rw [(P i).extend_projection, map_mul, hp' i i, if_pos rfl, mul_one]
  refine ⟨P, fun i j hij I => hext fun k => ?_, fun I => hext fun k => ?_, fun i => ⟨ρ i,
    fun I => ⟨fun x y h => ?_, fun a => ?_⟩, fun {I J} f x => ?_⟩⟩
  · rw [map_mul, hp', hp', map_zero]
    split_ifs with h₁ h₂
    exacts [absurd (h₁.symm.trans h₂) hij, mul_zero _, zero_mul _, zero_mul _]
  · rw [map_sum, map_one]
    simp only [hp', P]
    exact Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_univ k)
  · obtain ⟨x, rfl⟩ := (P i).projection_surjective I x
    obtain ⟨y, rfl⟩ := (P i).projection_surjective I y
    have h' : π i I x = π i I y := (hρ i I x).symm.trans (h.trans (hρ i I y))
    have hxy : x * (P i).proj I = y * (P i).proj I := hext fun k => by
      rw [map_mul, map_mul, hp']
      split_ifs with hk
      · rw [hk, h']
      · rw [mul_zero, mul_zero]
    have := congrArg ((P i).projection I) hxy
    rwa [map_mul, map_mul, (P i).projection_proj, mul_one, mul_one] at this
  · obtain ⟨x, hx⟩ := (hb I).2 (Pi.single i a)
    exact ⟨(P i).projection I x, (hρ i I x).trans ((congrFun hx i).trans (by simp))⟩
  · obtain ⟨x, rfl⟩ := (P i).projection_surjective I x
    exact (congrArg (ρ i J) ((P i).summand_map_projection f x)).trans ((hρ i J _).trans
      ((hπ i f x).trans (congrArg ((A i).map f) (hρ i I x).symm)))

/-- **A finite direct sum of conformal nets is conformal.** -/
theorem isConformal_of_isDirectSum {C : Net} {n : ℕ} {A : Fin n → Net} (h : C.IsDirectSum A)
    (hA : ∀ i, (A i).SatisfiesAxioms) (hs : ∀ I, SeparableSpace (C.alg I).space) :
    C.IsConformal := by
  obtain ⟨P, ho, hone, h⟩ := exists_centralFamily_of_isDirectSum h
  choose ρ hb hn using h
  exact { toSatisfiesAxioms := satisfiesAxioms_of_summands P ho hone
            (fun i => satisfiesAxioms_of_bijective (hA i) (ρ i) (hb i) (hn i)) hs
          separable := hs }

end FurtherNotions.ConformalNets
