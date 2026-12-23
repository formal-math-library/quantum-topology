/-
The framed Lagrangians of a space with free fundamental group.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.FramedGenerators
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.FramedOrientingForm

/-!
# The framed Lagrangians of a space with free fundamental group

A common tangent of the framed Lagrangians of a marked Heegaard splitting is a first-order
deformation of the representation.  When the fundamental group of the space is free, deformations
are unobstructed: the intersection is the manifold of tuples of matrices of determinant one, and
the Lagrangians meet cleanly along it.

## Main results

* `FurtherTheory.SkeinFloer.exists_deformation_of_mem_tangentCones`
* `FurtherTheory.SkeinFloer.isCleanAt_framedPair_of_free`
-/

open Matrix CharacterVariety Filter Topology Set TrivSqZeroExt Manifold3
open FarTopology FarTopology.SkeinFloer
open scoped MatrixGroups DualNumber

noncomputable section

namespace FurtherTheory.SkeinFloer

variable {g : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y] {U₀ U₁ : Set Y}
  (h : IsHeegaardSplitting g U₀ U₁) (μ : SplittingMarking g U₀ U₁)

include h in
open scoped Matrix.Norms.Operator in
/-- **A common tangent of the framed Lagrangians is a first-order deformation** of the
representation. -/
theorem exists_deformation_of_mem_tangentCones (η : FundamentalGroup Y μ.base.1 →* SL(2, ℂ))
    {x δ : SurfaceTuple g} (hx : ∀ s, matrixAt x s = (η (μ.spaceGenerator s)).1)
    (h₀ : δ ∈ tangentConeAt ℂ μ.framedPair.fst x) (h₁ : δ ∈ tangentConeAt ℂ μ.framedPair.snd x) :
    ∃ σ : FundamentalGroup Y μ.base.1 →* SL(2, ℂ[ε]), (∀ γ, (σ γ).1.map fst = (η γ).1) ∧
      ∀ s, (σ (μ.spaceGenerator s)).1.map snd = matrixAt δ s := by
  obtain ⟨hxf, hxs⟩ := mem_inter_of_rep h μ η hx
  rw [μ.fst_eq_wordImage] at hxf h₀
  rw [μ.snd_eq_wordImage] at hxs h₁
  have hmt : matrixTuple g x = fun s => (η (μ.spaceGenerator s)).1 := funext hx
  obtain ⟨b, hb⟩ := exists_fderiv_wordGerm_eq μ.lift_fstImage_fstWord hxf h₀
  rw [fderiv_wordGerm μ.lift_fstImage_fstWord hxf] at hb
  -- the tuple over the dual numbers
  let y : Fin g ⊕ Fin g → SL(2, ℂ[ε]) := fun s =>
    ⟨(η (μ.spaceGenerator s)).1.map inl + (matrixAt δ s).map inr, by
      have htan : ((η (μ.spaceGenerator s)).1.adjugate * matrixAt δ s).trace = 0 := by
        rw [← hb, show matrixAt (leftTangent x _) s = Matrix.of (leftTangent x _ s) from rfl,
          leftTangent_apply, ← Matrix.mul_assoc,
          show Matrix.of (x s) = (η (μ.spaceGenerator s)).1 from hx s, adjugate_mul,
          show (η (μ.spaceGenerator s)).1.det = 1 from (η (μ.spaceGenerator s)).2, one_smul,
          Matrix.one_mul, trace_tracelessArray]
      simp [det_deformation, htan]⟩
  have hrel : (FreeGroup.lift μ.spaceGenerator).ker ≤ (FreeGroup.lift y).ker := by
    rw [← μ.normalClosure_handlebodyRelations h]
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨L, hL, rfl⟩
    have hL1 : FreeGroup.lift μ.spaceGenerator (FreeGroup.mk L) = 1 := by
      rw [← MonoidHom.mem_ker, ← μ.normalClosure_handlebodyRelations h]
      exact Subgroup.subset_normalClosure ⟨L, hL, rfl⟩
    have hfd : fderiv ℂ (evalWord L) (matrixTuple g x) (matrixTuple g δ) = 0 := by
      rcases hL with hL | hL
      · exact fderiv_evalWord_eq_zero_of_mem_tangentCone hL hxf h₀
      · exact fderiv_evalWord_eq_zero_of_mem_tangentCone hL hxs h₁
    obtain ⟨D, hD, hDv⟩ := exists_hasStrictFDerivAt_evalWord L (matrixTuple g x)
    rw [hD.hasFDerivAt.fderiv] at hfd
    refine MonoidHom.mem_ker.2 (Subtype.ext ?_)
    rw [← evalWord_coe L y]
    change evalWord L (fun s => (η (μ.spaceGenerator s)).1.map inl + (matrixAt δ s).map inr) = 1
    have hval := hDv (matrixTuple g δ)
    rw [hfd, hmt, evalWord_rep η, hL1, map_one] at hval
    refine hval.trans (?_ : ((1 : Matrix (Fin 2) (Fin 2) ℂ).map inl +
      (0 : Matrix (Fin 2) (Fin 2) ℂ).map inr : Matrix (Fin 2) (Fin 2) ℂ[ε]) = 1)
    ext a c <;> simp [Matrix.one_apply, apply_ite fst, apply_ite snd]
  obtain ⟨σ, hσ⟩ := exists_deformation_of_forall_relation (μ.closure_range_spaceGenerator h)
    (fun s => (y s).1) fun L hL => by
      rw [evalWord_coe L y, MonoidHom.mem_ker.1 (hrel (MonoidHom.mem_ker.2 hL))]
      rfl
  refine ⟨σ, fun γ => ?_, fun s => ?_⟩
  · have hc : (SpecialLinearGroup.map ((fstHom ℂ ℂ ℂ) : ℂ[ε] →+* ℂ)).comp σ = η := by
      refine MonoidHom.eq_of_eqOn_dense (μ.closure_range_spaceGenerator h) ?_
      rintro _ ⟨s, rfl⟩
      refine Subtype.ext ?_
      ext a c
      change fst ((σ (μ.spaceGenerator s)).1 a c) = (η (μ.spaceGenerator s)).1 a c
      rw [hσ]
      simp [y]
    exact congrArg Subtype.val (DFunLike.congr_fun hc γ)
  · rw [hσ]
    ext a c
    simp [y]

omit [T2Space Y] in
open scoped Matrix.Norms.Operator in
/-- The surface of the splitting is parametrised near a representation of the space. -/
theorem exists_chart_framedPair (η : FundamentalGroup Y μ.base.1 →* SL(2, ℂ))
    {x : SurfaceTuple g} (hx : ∀ s, matrixAt x s = (η (μ.spaceGenerator s)).1) :
    ∃ χ : Coord μ.framedPair.halfDim × Coord μ.framedPair.halfDim → SurfaceTuple g,
      AnalyticAt ℂ χ 0 ∧ χ 0 = x ∧ Function.Injective (fderiv ℂ χ 0) ∧
        𝓝[μ.framedPair.ambient] x ≤ map χ (𝓝 0) := by
  set s := μ.spaceGenerator
  obtain ⟨φ, π, hφ0, hπ0, hφ, hπ, hφinj, hφdet, -, hφπ⟩ := exists_cayleyChart fun i => η (s i)
  let M := matrixTuple g
  have hMx : M x = fun i => (η (s i)).1 := funext hx
  have hx' : M.symm (φ 0) = x := by rw [hφ0, ← hMx, M.symm_apply_apply]
  let E : (Coord μ.framedPair.halfDim × Coord μ.framedPair.halfDim) ≃L[ℂ]
      (Fin g ⊕ Fin g → Fin 3 → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      change Module.finrank ℂ ((Fin (g * 3) → ℂ) × (Fin (g * 3) → ℂ)) = _
      simp [Module.finrank_pi_fintype]
      ring)
  have hE : AnalyticAt ℂ (fun a => φ (E a)) 0 :=
    hφ.comp_of_eq (E.toContinuousLinearMap.analyticAt 0) (map_zero E)
  refine ⟨fun a => M.symm (φ (E a)), (M.symm.toContinuousLinearMap.analyticAt _).comp hE,
    by simp [hx'], ?_, fun S hS => ?_⟩
  · have hd : HasFDerivAt (fun a => M.symm (φ (E a)))
        (M.symm.toContinuousLinearMap.comp ((fderiv ℂ φ 0).comp E.toContinuousLinearMap)) 0 :=
      M.symm.hasFDerivAt.comp 0 (((map_zero E).symm ▸ hφ.differentiableAt.hasFDerivAt :
        HasFDerivAt φ (fderiv ℂ φ 0) (E 0)).comp 0 E.hasFDerivAt)
    rw [hd.fderiv]
    exact M.symm.injective.comp (hφinj.comp E.injective)
  · have ht : Tendsto (fun z => E.symm (π (M z))) (𝓝 x) (𝓝 0) := by
      have h1 : ContinuousAt (fun z => E.symm (π (M z))) x :=
        E.symm.continuous.continuousAt.comp
          ((hMx ▸ hπ.continuousAt : ContinuousAt π (M x)).comp M.continuous.continuousAt)
      simpa [ContinuousAt, hMx, hπ0] using h1
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ht.eventually (Filter.mem_map.1 hS)),
      nhdsWithin_le_nhds ((M.continuous.tendsto' x _ hMx).eventually hφπ)] with z hz hzS hzπ
    rw [E.apply_symm_apply, hzπ (hz.1), M.symm_apply_apply] at hzS
    exact hzS

open scoped Matrix.Norms.Operator in
/-- **The derivative of words** at a tuple of matrices of determinant one is the first-order part
of their values at tuples over the dual numbers. -/
theorem fderiv_wordMap_eq_snd {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (v : ι → FreeGroup κ) (Z : κ → SL(2, ℂ[ε])) (i : ι) :
    Matrix.of (fderiv ℂ (wordMap v) (fun j => Matrix.of.symm ((Z j).1.map fst))
      (fun j => Matrix.of.symm ((Z j).1.map snd)) i) = (FreeGroup.lift Z (v i)).1.map snd := by
  let y : κ → Fin 2 → Fin 2 → ℂ := fun j => Matrix.of.symm ((Z j).1.map fst)
  let a : κ → Fin 2 → Fin 2 → ℂ := fun j => Matrix.of.symm ((Z j).1.map snd)
  have hZ : ∀ j, (Z j).1 = (Matrix.of (y j)).map inl + (Matrix.of (a j)).map inr := fun j => by
    ext r c <;> simp [y, a]
  choose D hD hDv using fun i =>
    exists_hasStrictFDerivAt_evalWord (v i).toWord fun j => Matrix.of (y j)
  let M : (κ → Fin 2 → Fin 2 → ℂ) ≃L[ℂ] (κ → Matrix (Fin 2) (Fin 2) ℂ) :=
    (LinearEquiv.piCongrRight fun _ : κ =>
      (Matrix.ofLinearEquiv ℂ : (Fin 2 → Fin 2 → ℂ) ≃ₗ[ℂ] _)).toContinuousLinearEquiv
  let N : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Fin 2 → Fin 2 → ℂ :=
    (Matrix.ofLinearEquiv ℂ).symm.toLinearMap.toContinuousLinearMap
  have hW : HasFDerivAt (wordMap v)
      (ContinuousLinearMap.pi fun i => N.comp ((D i).comp M.toContinuousLinearMap)) y :=
    hasFDerivAt_pi.2 fun i => by
      change HasFDerivAt (fun z => N (evalWord (v i).toWord (M z))) _ y
      exact N.hasFDerivAt.comp y
        (HasFDerivAt.comp (g := evalWord (v i).toWord) y (hD i).hasFDerivAt M.hasFDerivAt)
  have hval := hDv i fun j => Matrix.of (a j)
  rw [← funext hZ, evalWord_coe, FreeGroup.mk_toWord] at hval
  rw [hval, show fderiv ℂ (wordMap v) (fun j => Matrix.of.symm ((Z j).1.map fst)) = _ from
    hW.fderiv]
  ext r c
  simp [N, M, a]
  rfl

variable {κ : Type} [Fintype κ] [DecidableEq κ] (c : FreeGroup κ ≃* FundamentalGroup Y μ.base.1)

/-- The words of the generators of the surface in the free fundamental group of the space. -/
def freeWord (s : Fin g ⊕ Fin g) : FreeGroup κ := c.symm (μ.spaceGenerator s)

omit [Fintype κ] [DecidableEq κ] in
include h in
/-- Words in the generators of the surface undo the words in the free group. -/
theorem exists_inverse_freeWord : ∃ w : κ → FreeGroup (Fin g ⊕ Fin g),
    ∀ j, FreeGroup.lift (freeWord μ c) (w j) = FreeGroup.of j := by
  have hs : Function.Surjective (FreeGroup.lift μ.spaceGenerator) := by
    rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure, μ.closure_range_spaceGenerator h]
  choose w hw using fun j => hs (c (FreeGroup.of j))
  refine ⟨w, fun j => c.injective ?_⟩
  rw [← hw]
  exact DFunLike.congr_fun (show c.toMonoidHom.comp (FreeGroup.lift (freeWord μ c)) =
    FreeGroup.lift μ.spaceGenerator from FreeGroup.ext_hom _ _ fun s => by simp [freeWord]) (w j)

omit [Fintype κ] in
include h in
/-- **The intersection of the framed Lagrangians of a space with free group** consists of the
values of the words. -/
theorem inter_framedPair_eq_wordMap : μ.framedPair.fst ∩ μ.framedPair.snd =
    wordMap (freeWord μ c) '' {y | ∀ j, (Matrix.of (y j)).det = 1} := by
  ext x
  constructor
  · intro hx
    obtain ⟨η, hη⟩ := μ.exists_rep_of_mem_intersection h ⟨x, hx⟩
    refine ⟨fun j => Matrix.of.symm (η (c (FreeGroup.of j))).1, fun j => (η (c (FreeGroup.of j))).2,
      (wordMap_coe _ _).trans (funext fun s => Matrix.of.injective ?_)⟩
    rw [show (FreeGroup.lift fun j => η (c (FreeGroup.of j))) = η.comp c.toMonoidHom from
      FreeGroup.ext_hom _ _ fun j => by simp]
    exact (congrArg (fun γ => (η γ).1) (c.apply_symm_apply _)).trans (hη s).symm
  · rintro ⟨y, hy, rfl⟩
    let Z : κ → SL(2, ℂ) := fun j => ⟨Matrix.of (y j), hy j⟩
    exact mem_inter_of_rep h μ ((FreeGroup.lift Z).comp c.symm.toMonoidHom) fun s =>
      congrArg Matrix.of (congrFun (wordMap_coe (freeWord μ c) Z) s)

/-- The derivative of words at a tuple of determinant one, on the left translates. -/
theorem leftTangent_wordDifferential {ι : Type*} [Fintype ι] (v : ι → FreeGroup κ)
    {y : κ → Fin 2 → Fin 2 → ℂ} (hy : ∀ j, (Matrix.of (y j)).det = 1) (b : κ → Fin 3 → ℂ) :
    leftTangent (wordMap v y) (wordDifferential v y b) =
      fderiv ℂ (wordMap v) y (leftTangent y b) :=
  DFunLike.congr_fun ((hasFDerivAt_wordMap_translate (v := v) hy).unique
    (((translate_zero y).symm ▸ (analyticAt_wordMap v y).differentiableAt.hasFDerivAt :
      HasFDerivAt (wordMap v) (fderiv ℂ (wordMap v) y) (translate y 0)).comp 0
        (hasFDerivAt_translate y))) b

include h in
/-- **The common tangents** of the framed Lagrangians of a space with free group are the
derivatives of the words. -/
theorem exists_eq_leftTangent_of_mem_tangentCones {y : κ → Fin 2 → Fin 2 → ℂ}
    (hy : ∀ j, (Matrix.of (y j)).det = 1) {δ : SurfaceTuple g}
    (h₀ : δ ∈ tangentConeAt ℂ μ.framedPair.fst (wordMap (freeWord μ c) y))
    (h₁ : δ ∈ tangentConeAt ℂ μ.framedPair.snd (wordMap (freeWord μ c) y)) :
    ∃ b, leftTangent (wordMap (freeWord μ c) y) (wordDifferential (freeWord μ c) y b) = δ := by
  let y' : κ → SL(2, ℂ) := fun j => ⟨Matrix.of (y j), hy j⟩
  obtain ⟨σ, hσ, hσδ⟩ := exists_deformation_of_mem_tangentCones h μ
    ((FreeGroup.lift y').comp c.symm.toMonoidHom)
    (fun s => congrArg Matrix.of (congrFun (wordMap_coe (freeWord μ c) y') s)) h₀ h₁
  let Z : κ → SL(2, ℂ[ε]) := fun j => σ (c (FreeGroup.of j))
  let a : κ → Fin 2 → Fin 2 → ℂ := fun j => Matrix.of.symm ((Z j).1.map snd)
  have hZ : ∀ j, (Z j).1.map fst = Matrix.of (y j) := fun j => (hσ _).trans <|
    congrArg Subtype.val (show FreeGroup.lift y' (c.symm (c (FreeGroup.of j))) = y' j by simp)
  have ha : ∀ j, ((Matrix.of (y j)).adjugate * Matrix.of (a j)).trace = 0 := fun j => by
    have hdet := (Z j).2
    rw [show (Z j).1 = (Matrix.of (y j)).map inl + (Matrix.of (a j)).map inr by
      rw [← hZ]
      ext r c <;> simp [a], det_deformation] at hdet
    simpa using congrArg snd hdet
  have hv : FreeGroup.lift Z = σ.comp c.toMonoidHom := FreeGroup.ext_hom _ _ fun j => by simp [Z]
  refine ⟨leftCoord y a, ?_⟩
  rw [leftTangent_wordDifferential _ hy, leftTangent_leftCoord hy ha]
  refine funext fun s => Matrix.of.injective ?_
  have hd := fderiv_wordMap_eq_snd (freeWord μ c) Z s
  rw [show (fun j => Matrix.of.symm ((Z j).1.map fst)) = y from funext fun j => by rw [hZ]; rfl,
    hv] at hd
  exact hd.trans ((congrArg (fun γ => (σ γ).1.map snd) (c.apply_symm_apply _)).trans (hσδ s))

include h in
/-- The derivatives of the words are tangent to both framed Lagrangians. -/
theorem leftTangent_mem_tangentCones {y : κ → Fin 2 → Fin 2 → ℂ}
    (hy : ∀ j, (Matrix.of (y j)).det = 1) (b : κ → Fin 3 → ℂ) :
    leftTangent (wordMap (freeWord μ c) y) (wordDifferential (freeWord μ c) y b) ∈
      tangentConeAt ℂ μ.framedPair.fst (wordMap (freeWord μ c) y) ∩
        tangentConeAt ℂ μ.framedPair.snd (wordMap (freeWord μ c) y) := by
  have hline : HasDerivAt (fun t : ℂ => t • b) b 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const b
  have hd := ((zero_smul ℂ b).symm ▸ hasFDerivAt_wordMap_translate (v := freeWord μ c) hy :
    HasFDerivAt _ _ ((0 : ℂ) • b)).comp_hasDerivAt (0 : ℂ) hline
  have hmem : ∀ᶠ t : ℂ in 𝓝 0, wordMap (freeWord μ c) (translate y (t • b)) ∈
      μ.framedPair.fst ∩ μ.framedPair.snd := by
    rw [inter_framedPair_eq_wordMap h μ c]
    exact (eventually_det_translate (y := fun _ : ℂ => y) hline.continuousAt (zero_smul ℂ b)
      (Eventually.of_forall fun _ => hy)).mono fun t ht => mem_image_of_mem _ ht
  have hx : wordMap (freeWord μ c) (translate y ((0 : ℂ) • b)) = wordMap (freeWord μ c) y := by
    rw [zero_smul, translate_zero]
  exact ⟨hx ▸ mem_tangentConeAt_of_curve hd (hmem.mono fun t ht => ht.1),
    hx ▸ mem_tangentConeAt_of_curve hd (hmem.mono fun t ht => ht.2)⟩

include h c in
/-- **The framed Lagrangians of a space with free group meet cleanly**, in dimension three for
each generator. -/
theorem isCleanAt_framedPair_of_free {x : SurfaceTuple g}
    (hx : x ∈ μ.framedPair.fst ∩ μ.framedPair.snd) :
    IsCleanAt μ.framedPair (Fintype.card κ * 3) x := by
  obtain ⟨η, hη⟩ := μ.exists_rep_of_mem_intersection h ⟨x, hx⟩
  refine ⟨exists_chart_framedPair μ η hη, ?_⟩
  obtain ⟨w, hw⟩ := exists_inverse_freeWord h μ c
  rw [inter_framedPair_eq_wordMap h μ c] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  let E : (Fin (Fintype.card κ * 3) → ℂ) ≃L[ℂ] (κ → Fin 3 → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_pi_fintype])
  have hd : HasFDerivAt (fun b => wordMap (freeWord μ c) (translate y (E b)))
      (((leftTangent (wordMap (freeWord μ c) y)).comp (wordDifferential (freeWord μ c) y)).comp
        E.toContinuousLinearMap) 0 :=
    HasFDerivAt.comp (g := fun b => wordMap (freeWord μ c) (translate y b)) 0
      ((map_zero E).symm ▸ hasFDerivAt_wordMap_translate hy) E.hasFDerivAt
  have hxdet : ∀ s, (Matrix.of (wordMap (freeWord μ c) y s)).det = 1 := det_wordMap hy
  refine ⟨fun b => wordMap (freeWord μ c) (translate y (E b)),
    (analyticAt_wordMap _ _).comp_of_eq (analyticAt_translate analyticAt_const
      (E.toContinuousLinearMap.analyticAt 0) (by simp)) rfl, by simp, ?_, ?_, fun δ hδ => ?_⟩
  · rw [hd.fderiv]
    exact (Function.LeftInverse.injective (leftCoord_leftTangent hxdet)).comp
      ((Function.LeftInverse.injective (wordDifferential_leftInverse hw hy)).comp E.injective)
  · rw [inter_framedPair_eq_wordMap h μ c]
    exact (eventually_det_translate (y := fun _ => y) E.continuous.continuousAt (map_zero E)
      (Eventually.of_forall fun _ => hy)).mono fun b hb => mem_image_of_mem _ hb
  · obtain ⟨b, hb⟩ := exists_eq_leftTangent_of_mem_tangentCones h μ c hy hδ.1 hδ.2
    exact ⟨E.symm b, by rw [hd.fderiv]; simpa using hb⟩

end FurtherTheory.SkeinFloer

end
