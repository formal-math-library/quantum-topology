/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.ScalarClass
import Canon.Lemmas.KTheory.OneClassRestriction
import Canon.Lemmas.KTheory.PointClasses
import Canon.Lemmas.KTheory.UnitClass
import Canon.Lemmas.KTheory.UnitalRestriction

/-!
# Classes over a point of the trivial group, for twistings by the scalars

Over one point, for the trivial group and a twisting with Hilbert space `ℂ`, a class of the twisted
group is given by its rank, so it is that multiple of the class of the section one; exterior
products are linear in each factor, and pull-back keeps the class of the section one.

## Main results

* `KTheory.CompactOperatorBundle.exists_addEquiv_rankAt`: the rank is an isomorphism with `ℤ`.
* `KTheory.CompactOperatorBundle.exists_eq_zsmul_oneClass`: a class is a multiple of the class one.
-/

noncomputable section

namespace KTheory

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

namespace CompactOperatorBundle

section general

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

/-- Pull-back along a proper map keeps the class of the section one. -/
theorem pullbackK0_oneClass {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] (f : EquivariantMap G Y X) (hf : IsProperMap f.1)
    (h : τ.IsSection 1) (h' : (τ.pullback f).IsSection 1) :
    τ.pullbackK0 f hf (τ.oneClass h) = (τ.pullback f).oneClass h' := by
  refine (equivariantK0.map_of _ _ _).trans ?_
  refine equivariantK0.of_eq_of_rank_one rfl rfl (fun i j k l => ?_) rfl rfl
  change τ.pullbackUnit f hf ((⟨1, h⟩ : τ.sectionAlgebra) : Unitization ℂ τ.sectionAlgebra) =
    ((⟨1, h'⟩ : (τ.pullback f).sectionAlgebra) : Unitization ℂ (τ.pullback f).sectionAlgebra)
  simp [pullbackUnit, Unitization.lift_apply]
  rfl

variable {X₁ X₂ H₁ H₂ P₁ P₂ : Type*} [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {f : EquivariantMap G (X₁ × X₂) X}

variable {τ} in
/-- Exterior products are linear in the first factor. -/
theorem Pairing.IsProduct.zsmul_fst {μ : Pairing τ₁ τ₂ τ f} {x : equivariantK0 τ₁.action}
    {y : equivariantK0 τ₂.action} {z : equivariantK0 τ.action} (h : μ.IsProduct x y z) (n : ℤ) :
    μ.IsProduct (n • x) y (n • z) :=
  ⟨h.isHomeomorph, by rw [map_zsmul, h.augmentation_left, smul_zero], h.augmentation_right,
    by rw [map_zsmul, h.augmentation_product, smul_zero],
    (map_zsmul _ n z).trans ((congrArg (fun w => n • w) h.map_eq_cross).trans
      (((equivariantK0.cross μ.commutingMaps).flip y).map_zsmul n x).symm)⟩

variable {τ} in
/-- A multiple of the class one times the class one is that multiple of the class one. -/
theorem Pairing.isProduct_of_eq_zsmul (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1)
    {h₁ : τ₁.IsSection 1} {h₂ : τ₂.IsSection 1} {h : τ.IsSection 1} {n : ℤ}
    {x : equivariantK0 τ₁.action} {y : equivariantK0 τ₂.action} (hx : x = n • τ₁.oneClass h₁)
    (hy : y = τ₂.oneClass h₂) : μ.IsProduct x y (n • τ.oneClass h) := by
  subst hx hy
  exact (μ.isProduct_oneClass h hf h₁ h₂).zsmul_fst n

variable {τ} in
/-- Exterior products are linear in the second factor. -/
theorem Pairing.IsProduct.zsmul_snd {μ : Pairing τ₁ τ₂ τ f} {x : equivariantK0 τ₁.action}
    {y : equivariantK0 τ₂.action} {z : equivariantK0 τ.action} (h : μ.IsProduct x y z) (n : ℤ) :
    μ.IsProduct x (n • y) (n • z) :=
  ⟨h.isHomeomorph, h.augmentation_left, by rw [map_zsmul, h.augmentation_right, smul_zero],
    by rw [map_zsmul, h.augmentation_product, smul_zero],
    (map_zsmul _ n z).trans ((congrArg (fun w => n • w) h.map_eq_cross).trans
      ((equivariantK0.cross μ.commutingMaps x).map_zsmul n y).symm)⟩

variable {τ} in
/-- The product of multiples of the classes one is that multiple of the class one. -/
theorem Pairing.isProduct_zsmul_oneClass (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1)
    {h₁ : τ₁.IsSection 1} {h₂ : τ₂.IsSection 1} {h : τ.IsSection 1} {a b : ℤ}
    {x : equivariantK0 τ₁.action} {y : equivariantK0 τ₂.action} {z : equivariantK0 τ.action}
    (hx : x = a • τ₁.oneClass h₁) (hy : y = b • τ₂.oneClass h₂)
    (hz : z = (a * b) • τ.oneClass h) : μ.IsProduct x y z := by
  subst hx hy hz
  exact mul_smul a b (τ.oneClass h) ▸
    ((μ.isProduct_oneClass h hf h₁ h₂).zsmul_snd b).zsmul_fst a

end general

section scalar

variable {G X P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace P] [MulAction G P]
  (σ : CompactOperatorBundle G X ℂ P)

/-- The rank of a multiple of the class of the section one is the factor. -/
theorem rankAt_zsmul_oneClass {h : σ.IsSection 1} {c : equivariantK0 σ.action} {n : ℤ}
    (hc : c = n • σ.oneClass h) (p : P) : σ.rankAt p c = n := by
  rw [hc, map_zsmul, rankAt_oneClass_eq_one, zsmul_one]

/-- The rank of a pulled-back class at a point is the rank below it. -/
theorem rankAt_pullbackK0_eq {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] (f : EquivariantMap G Y X) (hf : IsProperMap f.1)
    (x : equivariantK0 σ.action) (q : σ.PullbackFrames f) :
    (σ.pullback f).rankAt q (σ.pullbackK0 f hf x) = σ.rankAt q.1.2 x := by
  rw [rankAt, rankAt, pullbackK0, equivariantK0.rankHom_map]
  congr 1
  refine congrArg _ (Unitization.algHom_ext'' fun s => ?_)
  simp [valueAt, pullbackUnit]
  rfl

variable {X₁ X₂ P₁ P₂ : Type*} [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂] [TopologicalSpace P₁]
  [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  {τ₁ : CompactOperatorBundle G X₁ ℂ P₁} {τ₂ : CompactOperatorBundle G X₂ ℂ P₂}
  {f : EquivariantMap G (X₁ × X₂) X}

variable {σ} in
/-- A product of multiples of the classes one is the multiple by their product. -/
theorem Pairing.IsProduct.eq_mul {μ : Pairing τ₁ τ₂ σ f} {h₁ : τ₁.IsSection 1}
    {h₂ : τ₂.IsSection 1} {x : equivariantK0 τ₁.action} {y : equivariantK0 τ₂.action}
    {z : equivariantK0 σ.action} {a b c : ℤ} (h : μ.IsProduct x y z)
    (hx : x = a • τ₁.oneClass h₁) (hy : y = b • τ₂.oneClass h₂) (p : P₁) (q : P₂)
    (hz : ∀ r, σ.rankAt r z = c) : c = a * b := by
  have e := (hz _).symm.trans (h.rankAt_eq p q)
  rw [rankAt_zsmul_oneClass τ₁ hx, rankAt_zsmul_oneClass τ₂ hy] at e
  exact_mod_cast e

variable [Subsingleton X]

/-- Over one point the rank does not depend on the frame. -/
theorem rankAt_eq_rankAt (p q : P) : σ.rankAt p = σ.rankAt q := by
  have h : σ.valueAt p = σ.valueAt q := AlgHom.ext fun x => by
    rw [valueAt_apply, valueAt_apply, σ.apply_eq_of_proj_eq x.snd (Subsingleton.elim _ (σ.proj q))]
  rw [rankAt, rankAt, h]

section thom

variable {X' Y Z V T Q : Type*} [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [Subsingleton Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] [T2Space Z] [Subsingleton Z]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [Subsingleton V] [TopologicalSpace T] [MulAction G T] [ContinuousSMul G T] [TopologicalSpace Q]
  [MulAction G Q] (τ' : CompactOperatorBundle G X' ℂ P) {s : V → ℝ} (S : SpinorModule G V s)

omit [Subsingleton X] [Subsingleton V] in
/-- Over one point every frame has the rank of a tubular push-forward. -/
theorem rankAt_of_isTubularPushforward (ρ : CompactOperatorBundle G T ℂ Q)
    (b : EquivariantMap G Z X') (i : EquivariantMap G (T × V) Z) (hi : Topology.IsOpenEmbedding i.1)
    {c : equivariantK0 ρ.action} {x : equivariantK0 (τ'.pullback b).action}
    (h : ∃ κ, τ'.IsTubularPushforward b i hi κ S c x) (p : Q)
    (r : (trivialProjectiveRep G ℂ).Frames V) (w : τ'.PullbackFrames b) :
    (τ'.pullback b).rankAt w x = ρ.rankAt p c * (trivialTwisting G V ℂ).rankAt r S.thomClass := by
  obtain ⟨u, hu⟩ := exists_rankAt_of_isTubularPushforward τ' b S ρ i hi h p r
  rw [rankAt_eq_rankAt _ w u]
  exact hu

omit [Subsingleton X] in
/-- Over one point every frame has the rank of a Thom image. -/
theorem rankAt_of_isThomImage (a : EquivariantMap G Y X')
    {x : equivariantK0 (τ'.pullback a).action}
    {z : equivariantK0 (τ'.pullback (compFst (V := V) a)).action} (h : τ'.IsThomImage a S x z)
    (p : τ'.PullbackFrames a) (r : (trivialProjectiveRep G ℂ).Frames V)
    (w : τ'.PullbackFrames (compFst (V := V) a)) :
    (τ'.pullback (compFst (V := V) a)).rankAt w z =
      (τ'.pullback a).rankAt p x * (trivialTwisting G V ℂ).rankAt r S.thomClass := by
  obtain ⟨u, hu⟩ := exists_rankAt_of_isThomImage τ' a S h p r
  rw [rankAt_eq_rankAt _ w u]
  exact hu

end thom

omit [Subsingleton X] in
/-- In the trivial group the class of the section one is that of the trivial representation. -/
theorem isSplitRepresentationClass_oneClass_of_subsingleton [Subsingleton G] [Unique X]
    (h : σ.IsSection 1) :
    σ.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) (σ.oneClass h) := by
  obtain ⟨p, -⟩ := σ.surjective_proj default
  have hs : Subsingleton (Fin 1) := inferInstance
  refine ⟨p, 1, σ.oneIdempotent h, LinearMap.id, fun v => continuous_const,
    fun g => ?_, fun i j => ?_, rfl, fun _ _ e => e, ?_, fun g w i => ?_⟩
  · rw [Subsingleton.elim g 1, one_smul, MonoidHom.one_apply, act_one]
  · rw [show i = j from hs.elim i j]
    rfl
  · refine Set.range_id.trans (Set.range_eq_univ.2 fun x => ⟨x, funext fun i => ?_⟩).symm
    refine (Fintype.sum_eq_single i fun j hj => absurd (hs.elim j i) hj).trans ?_
    rfl
  · refine (congrFun (Matrix.one_mulVec w) i).trans ?_
    refine ((Fintype.sum_eq_single i fun j hj => absurd (hs.elim j i) hj).trans ?_).symm
    exact (congrArg (fun c : ℂ => c • ((1 : ℂ →L[ℂ] ℂ) (w i))) (Matrix.one_apply_eq i)).trans
      (one_smul ℂ _)

variable [IsTopologicalGroup G] [CompactSpace G] [Subsingleton G]

/-- **Over one point of the trivial group the rank is an isomorphism of the twisted group with
`ℤ`.** -/
theorem exists_addEquiv_rankAt (p : P) :
    ∃ e : σ.twistedK ≃+ ℤ, ∀ z : σ.twistedK, σ.rankAt p z = (e z : ℂ) := by
  obtain ⟨e, he⟩ := equivariantK0.exists_addEquiv_int G
  have hf : ∀ g b, σ.pointValue (σ.proj p) (σ.sectionsAction.toFun g b) =
      (1 : G →* (ℂ →ₐ[ℂ] ℂ)) g (σ.pointValue (σ.proj p) b) := fun g b => by
    rw [Subsingleton.elim g 1, σ.sectionsAction.map_one]
    rfl
  let F : σ.sectionsAction.k0 →+ equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) :=
    (equivariantK0.map (Unitization.lift (σ.pointValue (σ.proj p)))
      (σ.sectionsAction.lift_unitAction _ hf)).comp σ.sectionsAction.k0.subtype
  have hF : Function.Bijective F :=
    σ.sectionsAction.bijective_map_k0 _ hf (σ.bijective_pointValue _)
  refine ⟨σ.twistedKEquiv.symm.trans ((AddEquiv.ofBijective F hF).trans e), fun z => ?_⟩
  obtain ⟨x, rfl⟩ := σ.twistedKEquiv.surjective z
  refine Eq.trans ?_ ((he (F x)).trans (congrArg (fun n : ℤ => (n : ℂ))
    (congrArg (fun y => e (F y)) (σ.twistedKEquiv.symm_apply_apply x).symm)))
  refine Eq.trans ?_ (equivariantK0.rankHom_map _ _ _ _).symm
  refine DFunLike.congr_fun (congrArg equivariantK0.rankHom ?_) _
  exact Unitization.algHom_ext'' fun s => by
    rw [valueAt_apply, Unitization.fst_inr, zero_add, Unitization.snd_inr]
    let t : σ.Sections := s
    change t p 1 = Unitization.lift (σ.pointValue (σ.proj p)) (t : Unitization ℂ σ.Sections)
    simp [Unitization.lift_apply, σ.lineValue_proj]

/-- Over one point of the trivial group a class of the twisted group is given by its rank. -/
theorem ext_of_rankAt_eq {z w : σ.twistedK} (p : P) (h : σ.rankAt p z = σ.rankAt p w) : z = w := by
  obtain ⟨e, he⟩ := σ.exists_addEquiv_rankAt p
  rw [he, he, Int.cast_inj] at h
  exact e.injective h

/-- Over one point of the trivial group a class of the twisted group is a multiple of the class
one, its rank being the factor. -/
theorem exists_eq_zsmul_oneClass (h : σ.IsSection 1) (p : P) (z : σ.twistedK) :
    ∃ n : ℤ, (z : equivariantK0 σ.action) = n • σ.oneClass h ∧ σ.rankAt p z = n := by
  obtain ⟨e, he⟩ := σ.exists_addEquiv_rankAt p
  let u : σ.twistedK := ⟨σ.oneClass h, of_idempotentOfSection_mem_twistedK _ _ _ _⟩
  have key : z = e z • u := σ.ext_of_rankAt_eq p (by
    rw [AddSubgroup.coe_zsmul, map_zsmul, rankAt_oneClass_eq_one, he, zsmul_one])
  exact ⟨e z, congrArg Subtype.val key, he z⟩

end scalar

end CompactOperatorBundle

end KTheory

end
