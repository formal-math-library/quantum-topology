/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing.DegreeProduct
import Canon.Lemmas.KTheory.FHT.ProductRestrict
import Canon.Lemmas.KTheory.PushForward.PulledProducts

/-!
# Sections of bundles of operators on a line

If the Hilbert space of a twisting is a line, then the values of a section at the frames over a
point agree.  So its values at a continuous family of frames are a section of any twisting with a
line as Hilbert space, and exterior products are kept.

## Main definitions

* `KTheory.CompactOperatorBundle.lineSections`: the values of sections at a family of frames.
* `KTheory.CompactOperatorBundle.lineClass`: the values of classes at such a family.

## Main results

* `KTheory.CompactOperatorBundle.lineClass_degreeProduct`: they respect exterior products.
-/

noncomputable section

namespace KTheory

/-- Maps of algebras agree on the operators of a line. -/
theorem algHom_eq_of_line {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Semiring B] [Algebra ℂ B] (e : H ≃L[ℂ] ℂ) (f g : (H →L[ℂ] H) →ₐ[ℂ] B) (A : H →L[ℂ] H) :
    f A = g A := by
  obtain ⟨c, rfl⟩ : ∃ c, A = algebraMap ℂ (H →L[ℂ] H) c := by
    refine ⟨e (A (e.symm 1)), ContinuousLinearMap.ext fun v => e.injective ?_⟩
    have h : v = e v • e.symm 1 := by
      rw [← map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]
    rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, map_smul]
    conv_lhs => rw [h, map_smul, map_smul]
    exact mul_comm _ _
  rw [AlgHom.commutes, AlgHom.commutes]

/-- Conjugation by a unitary operator of `ℂ` fixes every operator. -/
theorem star_mul_mul_eq_self (u : unitary (ℂ →L[ℂ] ℂ)) (A : ℂ →L[ℂ] ℂ) :
    star (u : ℂ →L[ℂ] ℂ) * A * u = A := by
  have h : ∀ B C : ℂ →L[ℂ] ℂ, B * C = C * B := fun B C => ContinuousLinearMap.ext_ring <| by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ← mul_one (C 1), ← mul_one (B 1), ← smul_eq_mul,
      ← smul_eq_mul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [mul_assoc, h A, ← mul_assoc, Unitary.star_mul_self_of_mem u.2, one_mul]

/-- The algebra of the operators of `ℂ` has one frame. -/
instance : Subsingleton (Frame ℂ) := by
  have h (ψ : Frame ℂ) (T : ℂ →L[ℂ] ℂ) : ψ.1 T = T := by
    obtain ⟨w, hw⟩ := ψ.2
    rw [hw, star_mul_mul_eq_self]
  exact ⟨fun ψ ψ' => Subtype.ext (funext fun T => (h ψ T).trans (h ψ' T).symm)⟩

namespace CompactOperatorBundle

section change

variable {G K L X Y Z H H' H'' P Q R : Type*} [Group G] [TopologicalSpace G] [Group K]
  [TopologicalSpace K] [Group L] [TopologicalSpace L] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y]
  [TopologicalSpace Z] [MulAction L Z] [ContinuousSMul L Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H']
  [NormedAddCommGroup H''] [InnerProductSpace ℂ H''] [CompleteSpace H''] [Nontrivial H'']
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction K Q]
  [TopologicalSpace R] [MulAction L R]
  {τ : CompactOperatorBundle G X H P} {σ : CompactOperatorBundle K Y H' Q}
  {ρ : CompactOperatorBundle L Z H'' R} {ψ : K →* G} {χ : L →* K} {ω : L →* G}

/-- The composite of two maps of sections along changes of group, on classes. -/
theorem restrictMap_comp_sections (hψ : Continuous ψ) (hχ : Continuous χ) (hω : Continuous ω)
    {φ : τ.sectionAlgebra →ₙₐ[ℂ] σ.sectionAlgebra} {φ' : σ.sectionAlgebra →ₙₐ[ℂ] ρ.sectionAlgebra}
    {Φ : τ.sectionAlgebra →ₙₐ[ℂ] ρ.sectionAlgebra}
    (h : ∀ k s, φ (τ.translate (ψ k) s) = σ.translate k (φ s))
    (h' : ∀ k s, φ' (σ.translate (χ k) s) = ρ.translate k (φ' s))
    (hΦ : ∀ k s, Φ (τ.translate (ω k) s) = ρ.translate k (Φ s))
    (e : ψ.comp χ = ω) (E : ∀ s, φ' (φ s) = Φ s) (x : equivariantK0 τ.action) :
    KTheory.restrictMap (sectionUnitMap_action_along φ' h') hχ
      (KTheory.restrictMap (sectionUnitMap_action_along φ h) hψ x) =
    KTheory.restrictMap (sectionUnitMap_action_along Φ hΦ) hω x := by
  obtain rfl : φ'.comp φ = Φ := NonUnitalAlgHom.ext E
  subst e
  exact DFunLike.congr_fun (equivariantK0.hom_ext
    (φ := (KTheory.restrictMap (sectionUnitMap_action_along φ' h') hχ).comp
      (KTheory.restrictMap (sectionUnitMap_action_along φ h) hψ)) fun P => by
      rw [AddMonoidHom.comp_apply, restrictMap_of, restrictMap_of, restrictMap_of]
      exact congrArg equivariantK0.of (EquivariantIdempotent.mk_congr (Matrix.ext fun i j =>
        (lift_comp_eq _ φ _).symm))) x

variable {Q' : Type*} [TopologicalSpace Q'] [MulAction K Q'] {σ' : CompactOperatorBundle K Y H Q'}
  {θ : K →ₜ* G} {f : Y → Along θ X} {F : Q' → Along θ P}

/-- Pull-back is a change of group. -/
theorem IsBundleMap.k0Map_eq_restrictMap (hF : IsBundleMap σ' (τ.along θ) f F) (hf : IsProperMap f)
    (h : ∀ k s, hF.sectionMap hf (τ.translate (θ k) s) = σ'.translate k (hF.sectionMap hf s))
    (x : equivariantK0 τ.action) : hF.k0Map hf x =
      KTheory.restrictMap (φ := θ.toMonoidHom) (sectionUnitMap_action_along _ h)
        (map_continuous θ) x :=
  DFunLike.congr_fun (equivariantK0.hom_ext (φ := hF.k0Map hf) fun P => by
    rw [restrictMap_of, IsBundleMap.k0Map, AddMonoidHom.comp_apply, equivariantK0.restrict_of,
      equivariantK0.map_of]
    rfl) x

end change

section sections

variable {G K X Y H P Q : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction K Q]
  {τ : CompactOperatorBundle G X H P} (σ : CompactOperatorBundle K Y ℂ Q) (e : H ≃L[ℂ] ℂ)
  {F : Y → P} (hF : Continuous F) (hs : IsProperMap fun y => τ.proj (F y))

include hF hs in
/-- The values of a section at a family of frames are a section. -/
theorem isSection_line {a : P → H →L[ℂ] H} (ha : τ.IsSection a) :
    σ.IsSection fun q => e.conjContinuousAlgEquiv (a (F (σ.proj q))) := by
  obtain ⟨hc, -, -, hv⟩ := ha
  refine ⟨e.conjContinuousAlgEquiv.continuous.comp (hc.comp (hF.comp σ.continuous_proj)),
    fun q => isCompactOperator_of_locallyCompactSpace_dom _, fun q u => ?_, fun ε hε => ?_⟩
  · simp only [σ.proj_act]
    exact (star_mul_mul_eq_self u _).symm
  · obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhds_nhds.1
      (e.conjContinuousAlgEquiv.continuous.tendsto' 0 0 (map_zero _)) ε hε
    obtain ⟨C, hC, hout⟩ := hv δ hδ
    refine ⟨_, hs.isCompact_preimage hC, fun q hq => ?_⟩
    rw [← dist_zero_right]
    exact h ((dist_zero_right _).trans_lt (hout _ hq))

/-- The values of the sections of a bundle of operators on a line at a family of frames. -/
def lineSections : τ.sectionAlgebra →ₙₐ[ℂ] σ.sectionAlgebra where
  toFun a := ⟨_, isSection_line σ e hF hs a.2⟩
  map_smul' c _ := Subtype.ext (funext fun _ => map_smul e.conjContinuousAlgEquiv c _)
  map_zero' := Subtype.ext (funext fun _ => map_zero e.conjContinuousAlgEquiv)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add e.conjContinuousAlgEquiv _ _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul e.conjContinuousAlgEquiv _ _)

/-- The values commute with the translations along a homomorphism. -/
theorem lineSections_translate {ψ : K → G} (h : ∀ k y, (ψ k)⁻¹ • F y = F (k⁻¹ • y)) (k : K)
    (a : τ.sectionAlgebra) :
    lineSections σ e hF hs (τ.translate (ψ k) a) = σ.translate k (lineSections σ e hF hs a) :=
  Subtype.ext <| funext fun _ => congrArg (fun p => e.conjContinuousAlgEquiv (a.1 p))
    ((h k _).trans (congrArg F (σ.proj_smul _ _).symm))

end sections

section pairing

variable {G K X₁ X₂ X Y₁ Y₂ Y H₁ H₂ H P₁ P₂ P Q₁ Q₂ Q : Type*} [Group G] [TopologicalSpace G]
  [Group K] [TopologicalSpace K]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y₁] [MulAction K Y₁] [ContinuousSMul K Y₁]
  [TopologicalSpace Y₂] [MulAction K Y₂] [ContinuousSMul K Y₂]
  [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q₁] [MulAction K Q₁]
  [TopologicalSpace Q₂] [MulAction K Q₂] [TopologicalSpace Q] [MulAction K Q]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}
  {σ₁ : CompactOperatorBundle K Y₁ ℂ Q₁} {σ₂ : CompactOperatorBundle K Y₂ ℂ Q₂}
  {σ : CompactOperatorBundle K Y ℂ Q} {f' : EquivariantMap K (Y₁ × Y₂) Y}

/-- Values at products of frames respect products. -/
theorem isPairingMap_lineSections (μ : Pairing τ₁ τ₂ τ f) (μ' : Pairing σ₁ σ₂ σ f')
    (e₁ : H₁ ≃L[ℂ] ℂ) (e₂ : H₂ ≃L[ℂ] ℂ) (e : H ≃L[ℂ] ℂ) {F₁ : Y₁ → P₁} {F₂ : Y₂ → P₂} {F : Y → P}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂) (hF : Continuous F)
    (hs₁ : IsProperMap fun y => τ₁.proj (F₁ y)) (hs₂ : IsProperMap fun y => τ₂.proj (F₂ y))
    (hs : IsProperMap fun y => τ.proj (F y))
    (h : ∀ y z, F (f'.1 (y, z)) = μ.frame (F₁ y) (F₂ z)) :
    Pairing.IsPairingMap μ μ' (lineSections σ₁ e₁ hF₁ hs₁) (lineSections σ₂ e₂ hF₂ hs₂)
      (lineSections σ e hF hs) := by
  have hF' : ∀ p q, F (σ.proj (μ'.frame p q)) = μ.frame (F₁ (σ₁.proj p)) (F₂ (σ₂.proj q)) :=
    fun p q => (congrArg F (μ'.proj_frame p q)).trans (h _ _)
  have hl : ∀ A, e.conjContinuousAlgEquiv (μ.left A) = μ'.left (e₁.conjContinuousAlgEquiv A) :=
    algHom_eq_of_line e₁ (e.conjContinuousAlgEquiv.toAlgEquiv.toAlgHom.comp μ.left)
      (μ'.left.comp e₁.conjContinuousAlgEquiv.toAlgEquiv.toAlgHom)
  have hr : ∀ A, e.conjContinuousAlgEquiv (μ.right A) = μ'.right (e₂.conjContinuousAlgEquiv A) :=
    algHom_eq_of_line e₂ (e.conjContinuousAlgEquiv.toAlgEquiv.toAlgHom.comp μ.right)
      (μ'.right.comp e₂.conjContinuousAlgEquiv.toAlgEquiv.toAlgHom)
  constructor <;> intro u v w huv p q <;>
    simp only [lineSections, NonUnitalAlgHom.coe_mk, hF', huv, map_mul, hl, hr]

end pairing

/-- The value of a map of sections with a unit adjoined at a section. -/
theorem sectionUnitMap_inr {G K X Y H H' P Q : Type*} [Group G] [TopologicalSpace G] [Group K]
    [TopologicalSpace K] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H']
    [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction K Q]
    {τ : CompactOperatorBundle G X H P} {σ : CompactOperatorBundle K Y H' Q}
    (φ : τ.sectionAlgebra →ₙₐ[ℂ] σ.sectionAlgebra) (s : τ.sectionAlgebra) :
    sectionUnitMap φ s = φ s := by
  simp [sectionUnitMap]

/-- Pull-back of sections commutes with the translations. -/
theorem IsBundleMap.sectionMap_translate {G K X Y H P Q : Type*} [Group G] [TopologicalSpace G]
    [Group K] [TopologicalSpace K] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction K Q]
    {τ : CompactOperatorBundle G X H P} {σ : CompactOperatorBundle K Y H Q} {θ : K →ₜ* G}
    {f : Y → Along θ X} {F : Q → Along θ P} (hF : IsBundleMap σ (τ.along θ) f F)
    (hf : IsProperMap f) (k : K) (s : τ.sectionAlgebra) :
    hF.sectionMap hf (τ.translate (θ k) s) = σ.translate k (hF.sectionMap hf s) :=
  Subtype.ext <| funext fun q => by
    change s.1 ((θ k)⁻¹ • (F q).out) = s.1 (F (k⁻¹ • q)).out
    rw [hF.map_smul, Along.out_smul, map_inv]

/-- The map of twistings of a restriction. -/
theorem isBundleMap_along {G K X H P : Type*} [Group G] [TopologicalSpace G]
    [Group K] [TopologicalSpace K] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace P] [MulAction G P]
    (τ : CompactOperatorBundle G X H P) (θ : K →ₜ* G) : IsBundleMap (τ.along θ) (τ.along θ) id id :=
  ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

section classes

variable {G K X Y H P Q : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction K Q]
  (τ : CompactOperatorBundle G X H P)

/-- A family of frames whose base points are a proper map, and that commutes with the actions along
a homomorphism. -/
structure IsFrameFamily (ψ : K →ₜ* G) (F : Y → P) : Prop where
  /-- The family is continuous. -/
  continuous_frame : Continuous F
  /-- The map to the base points is proper. -/
  isProperMap : IsProperMap fun y => τ.proj (F y)
  /-- It commutes with the actions. -/
  map_smul : ∀ k y, F (k • y) = ψ k • F y

/-- The frames of a family over the points of `Y`, over the points of `Y × ℝ^n`. -/
def suspendedFrame (F : Y → P) (n : ℕ) (y : Suspended K Y n) :
    τ.PullbackFrames (EquivariantMap.fst : EquivariantMap G (Suspended G X n) X) :=
  ⟨((τ.proj (F y.1), WithTrivialAction.mk y.2.out), F y.1), rfl⟩

variable {τ} (σ : CompactOperatorBundle K Y ℂ Q) (e : H ≃L[ℂ] ℂ) {ψ : K →ₜ* G} {F : Y → P}
  (hF : τ.IsFrameFamily ψ F)

/-- The values of sections at the frames of a family, for operators on a line. -/
def lineValues (n : ℕ) : (τ.suspension n).sectionAlgebra →ₙₐ[ℂ] (σ.suspension n).sectionAlgebra :=
  lineSections (σ.suspension n) e (F := τ.suspendedFrame F n)
    (Continuous.subtype_mk (((τ.continuous_proj.comp (hF.continuous_frame.comp
      continuous_fst)).prodMk continuous_snd).prodMk (hF.continuous_frame.comp continuous_fst)) _)
    (hF.isProperMap.prodMap isProperMap_id)

/-- They commute with the translations. -/
theorem lineValues_translate (n : ℕ) (k : K) (a : (τ.suspension n).sectionAlgebra) :
    lineValues σ e hF n ((τ.suspension n).translate (ψ.toMonoidHom k) a) =
      (σ.suspension n).translate k (lineValues σ e hF n a) :=
  lineSections_translate (ψ := ψ.toMonoidHom) _ _ _ _ (fun k y => by
    have h : (ψ k)⁻¹ • F y.1 = F (k⁻¹ • y.1) := by rw [hF.map_smul, map_inv]
    exact Subtype.ext (Prod.ext (Prod.ext ((τ.proj_smul _ _).symm.trans (congrArg τ.proj h)) rfl)
      h)) k a

variable [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup K] [CompactSpace K]

/-- The values of classes at the frames of a family, for operators on a line. -/
def lineClass (n : ℕ) : τ.TwistedKDegree n →+ σ.TwistedKDegree n :=
  ((KTheory.restrictMap (sectionUnitMap_action_along _ (lineValues_translate σ e hF n))
    (map_continuous ψ)).comp (AddSubgroup.subtype _)).codRestrict _ fun x =>
      augmentation_restrictMap (map_continuous ψ) _ (lineValues_translate σ e hF n) x.2

/-- At frames over all points it is the identity. -/
theorem lineClass_self {F : Y → Q} (hF : σ.IsFrameFamily (.id K) F) (h : ∀ y, σ.proj (F y) = y)
    (n : ℕ) (x : σ.TwistedKDegree n) : lineClass σ (.refl ℂ ℂ) hF n x = x := by
  have h' : sectionUnitMap (lineValues σ (.refl ℂ ℂ) hF n) = AlgHom.id ℂ _ :=
    Unitization.algHom_ext'' fun s => (sectionUnitMap_inr _ s).trans <| congrArg _ <|
      Subtype.ext <| funext fun r => by
        obtain ⟨u, hu⟩ := (σ.suspension n).exists_act_eq r (σ.suspendedFrame F n r.1.1)
          (Prod.ext (h r.1.1.1).symm rfl)
        exact (congrArg s.1 hu).symm.trans ((s.2.2.2.1 r u).trans (star_mul_mul_eq_self u _))
  exact Subtype.ext <| DFunLike.congr_fun (equivariantK0.hom_ext (φ := KTheory.restrictMap _ _)
    (ψ := AddMonoidHom.id _) fun P => by
      rw [restrictMap_of]
      exact congrArg equivariantK0.of (EquivariantIdempotent.mk_congr (Matrix.ext fun i j =>
        DFunLike.congr_fun h' _)))
        x.val

variable {G₁ K₁ X₁ Y₁ P₁ Q₁ : Type*} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
  [CompactSpace G₁] [Group K₁] [TopologicalSpace K₁] [IsTopologicalGroup K₁] [CompactSpace K₁]
  [TopologicalSpace X₁] [MulAction G₁ X₁] [ContinuousSMul G₁ X₁]
  [TopologicalSpace Y₁] [MulAction K₁ Y₁] [ContinuousSMul K₁ Y₁]
  [TopologicalSpace P₁] [MulAction G₁ P₁] [TopologicalSpace Q₁] [MulAction K₁ Q₁]
  {τ₁ : CompactOperatorBundle G₁ X₁ H P₁} (σ₁ : CompactOperatorBundle K₁ Y₁ ℂ Q₁)
  {φ : G →ₜ* G₁} {χ : K →ₜ* K₁} {ψ₁ : K₁ →ₜ* G₁} {F₁ : Y₁ → P₁}

omit [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup K] [CompactSpace K]
  [IsTopologicalGroup G₁] [CompactSpace G₁] [IsTopologicalGroup K₁] [CompactSpace K₁]
  [ContinuousSMul K₁ Y₁] in
/-- A family of frames for groups that act through others. -/
theorem IsFrameFamily.along (hF₁ : τ₁.IsFrameFamily ψ₁ F₁) (he : φ.comp ψ = ψ₁.comp χ) :
    (τ₁.along φ).IsFrameFamily ψ fun y : Along χ Y₁ => Along.mk φ (F₁ y.out) :=
  ⟨hF₁.continuous_frame, hF₁.isProperMap, fun k y => (hF₁.map_smul (χ k) y.out).trans
    (congrArg (fun g => g k • F₁ y.out) he.symm)⟩

/-- It commutes with restriction. -/
theorem lineClass_alongClass (hF₁ : τ₁.IsFrameFamily ψ₁ F₁) (he : φ.comp ψ = ψ₁.comp χ) (n : ℕ)
    (x : τ₁.TwistedKDegree n) :
    lineClass (σ₁.along χ) e (hF₁.along he) n (τ₁.alongClass φ n x) =
      σ₁.alongClass χ n (lineClass σ₁ e hF₁ n x) := by
  refine Subtype.ext ?_
  have hφ := (τ₁.isBundleMap_along φ).suspension continuous_id n
  have hχ := (σ₁.isBundleMap_along χ).suspension continuous_id n
  refine (congrArg (KTheory.restrictMap _ _) (IsBundleMap.k0Map_eq_restrictMap hφ
    (isProperMap_id.prodMap isProperMap_id) (hφ.sectionMap_translate _) x.val)).trans ?_
  refine Eq.trans ?_ (IsBundleMap.k0Map_eq_restrictMap hχ
    (isProperMap_id.prodMap isProperMap_id) (hχ.sectionMap_translate _) _).symm
  have hω : Continuous (φ.toMonoidHom.comp ψ.toMonoidHom) :=
    (map_continuous φ).comp (map_continuous ψ)
  have hΦ := fun k s => (congrArg (lineValues (σ₁.along χ) e (hF₁.along he) n)
    (hφ.sectionMap_translate (isProperMap_id.prodMap isProperMap_id) (ψ k) s)).trans
      (lineValues_translate _ e (hF₁.along he) n k _)
  exact (restrictMap_comp_sections (map_continuous φ) (map_continuous ψ) hω
    (hφ.sectionMap_translate _) (lineValues_translate (σ₁.along χ) e (hF₁.along he) n) hΦ rfl
      (fun _ => rfl) x.val).trans (restrictMap_comp_sections (map_continuous ψ₁) (map_continuous χ)
        hω (lineValues_translate σ₁ e hF₁ n) (hχ.sectionMap_translate _) hΦ
        (congrArg ContinuousMonoidHom.toMonoidHom he.symm) (fun _ => rfl) x.val).symm

end classes

section product

variable {G G₁ G₂ K K₁ K₂ X₁ X₂ X Y₁ Y₂ Y H₁ H₂ H P₁ P₂ P Q₁ Q₂ Q : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [CompactSpace G₁]
  [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [CompactSpace G₂]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [Group K₁] [TopologicalSpace K₁] [IsTopologicalGroup K₁] [CompactSpace K₁]
  [Group K₂] [TopologicalSpace K₂] [IsTopologicalGroup K₂] [CompactSpace K₂]
  [TopologicalSpace X₁] [MulAction G₁ X₁] [ContinuousSMul G₁ X₁]
  [TopologicalSpace X₂] [MulAction G₂ X₂] [ContinuousSMul G₂ X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y₁] [MulAction K₁ Y₁] [ContinuousSMul K₁ Y₁]
  [TopologicalSpace Y₂] [MulAction K₂ Y₂] [ContinuousSMul K₂ Y₂]
  [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G₁ P₁] [TopologicalSpace P₂] [MulAction G₂ P₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q₁] [MulAction K₁ Q₁]
  [TopologicalSpace Q₂] [MulAction K₂ Q₂] [TopologicalSpace Q] [MulAction K Q]
  {φ₁ : G →ₜ* G₁} {φ₂ : G →ₜ* G₂} {χ₁ : K →ₜ* K₁} {χ₂ : K →ₜ* K₂}
  {τ₁ : CompactOperatorBundle G₁ X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G₂ X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (Along φ₁ X₁ × Along φ₂ X₂) X}
  {σ₁ : CompactOperatorBundle K₁ Y₁ ℂ Q₁} {σ₂ : CompactOperatorBundle K₂ Y₂ ℂ Q₂}
  {σ : CompactOperatorBundle K Y ℂ Q} {f' : EquivariantMap K (Along χ₁ Y₁ × Along χ₂ Y₂) Y}

/-- Values of exterior products are exterior products of values. -/
theorem lineClass_degreeProduct (μ : Pairing (τ₁.along φ₁) (τ₂.along φ₂) τ f)
    (μ' : Pairing (σ₁.along χ₁) (σ₂.along χ₂) σ f') (hf : IsHomeomorph f.1)
    (hf' : IsHomeomorph f'.1)
    (e₁ : H₁ ≃L[ℂ] ℂ) (e₂ : H₂ ≃L[ℂ] ℂ) (e : H ≃L[ℂ] ℂ) {ψ₁ : K₁ →ₜ* G₁} {ψ₂ : K₂ →ₜ* G₂}
    {ψ : K →ₜ* G} (hψ₁ : φ₁.comp ψ = ψ₁.comp χ₁) (hψ₂ : φ₂.comp ψ = ψ₂.comp χ₂) {F₁ : Y₁ → P₁}
    {F₂ : Y₂ → P₂} {F : Y → P} (h₁ : τ₁.IsFrameFamily ψ₁ F₁) (h₂ : τ₂.IsFrameFamily ψ₂ F₂)
    (h : τ.IsFrameFamily ψ F)
    (hF : ∀ y z, F (f'.1 (y, z)) = μ.frame (Along.mk φ₁ (F₁ y.out)) (Along.mk φ₂ (F₂ z.out)))
    (a b : ℕ) (x : τ₁.TwistedKDegree a) (y : τ₂.TwistedKDegree b) :
    lineClass σ e h (a + b) (μ.degreeProduct hf a b x y) =
      μ'.degreeProduct hf' a b (lineClass σ₁ e₁ h₁ a x) (lineClass σ₂ e₂ h₂ b y) := by
  refine ((Pairing.exteriorProduct_eq_iff (μ'.suspended a b) _
    (σ₁.alongClass χ₁ a (lineClass σ₁ e₁ h₁ a x)) (σ₂.alongClass χ₂ b (lineClass σ₂ e₂ h₂ b y))
    _).2 ?_).symm
  rw [← lineClass_alongClass e₁ σ₁ h₁ hψ₁ a x, ← lineClass_alongClass e₂ σ₂ h₂ hψ₂ b y]
  have key := ((Pairing.exteriorProduct_eq_iff (μ.suspended a b) _ (τ₁.alongClass φ₁ a x)
    (τ₂.alongClass φ₂ b y) (μ.degreeProduct hf a b x y)).1 rfl)
  exact key.restrict (μ' := μ'.suspended a b) (map_continuous ψ)
    (isPairingMap_lineSections _ _ e₁ e₂ e _ _ _ _ _ _ fun y z =>
      Subtype.ext (Prod.ext (Prod.ext ((congrArg τ.proj (hF y.1 z.1)).trans (μ.proj_frame _ _)) rfl)
        (hF y.1 z.1)))
    ((hf'.prodMap EuclideanSpace.finAddEquivProd.symm.toHomeomorph.isHomeomorph).comp
      (Homeomorph.prodProdProdComm _ _ _ _).isHomeomorph)
    (lineValues_translate (σ₁.along χ₁) e₁ (h₁.along hψ₁) a)
    (lineValues_translate (σ₂.along χ₂) e₂ (h₂.along hψ₂) b) (lineValues_translate σ e h (a + b))

end product

end CompactOperatorBundle

end KTheory

end
