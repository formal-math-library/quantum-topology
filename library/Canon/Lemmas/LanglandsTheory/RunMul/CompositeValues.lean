import Canon.Lemmas.LanglandsTheory.RunMul.RunComposite
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Unique
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.ZeroModules

/-!
# Values of composites of relative determinants

The composite of two elements of relative determinants of runs composes their maps for lattices that
correspond on the discs.  Where a run modifies nothing the elements of its relative determinant are
scalars, which compose by multiplying, so identities compose to the identity.

## Main definitions

* `LanglandsStatement.RelativeDet.IsScalar`: an element carries `1` to a scalar.

## Main results

* `LanglandsTheory.RunMul.isRunComposite_carries`
* `LanglandsTheory.RunMul.isRunComposite_iff_isScalar`
* `LanglandsTheory.RunMul.exists_identities`
-/

noncomputable section

universe u w

open scoped TensorProduct

namespace LanglandsStatement.RelativeDet

open ExteriorAlgebra (map)

section Extension

variable {R A B N₀ N₁ P₀ P₁ : Type u} [CommRing R] [CommRing A] [Algebra R A] [CommRing B]
  [Algebra R B] [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀]
  [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] [AddCommGroup P₀]
  [Module B P₀] [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁] [Module B P₁] [Module R P₁]
  [IsScalarTower R B P₁] {J : Ideal A} {Γ : Submodule A (N₀ × N₁)} {JB : Ideal B}
  {ΓB : Submodule B (P₀ × P₁)} {π₀ : P₀ →ₗ[R] N₀} {π₁ : P₁ →ₗ[R] N₁}

/-- The canonical isomorphism for a larger disc: for the preimage of a lattice the image of an
element carries `x` to `y` if the element carries the restriction of `x` to that of `y`. -/
theorem IsExtensionOf.exists_carries {e : relativeDetLine R J Γ ≃ₗ[R] relativeDetLine R JB ΓB}
    (h : IsExtensionOf π₀ π₁ e) (L : CommonLattice R J Γ) : ∃ K : CommonLattice R JB ΓB,
      (∀ v, v ∈ K.left ↔ π₀ v ∈ L.left) ∧ (∀ v, v ∈ K.right ↔ π₁ v ∈ L.right) ∧
        ∀ ω x y, Carries ω.1 L (map π₀ x) (map π₁ y) → Carries (e ω).1 K x y := by
  obtain ⟨K, q₀, q₁, -, h₀, h₁, hK⟩ := h.2 L
  exact ⟨K, (isExtendedQuotient_iff.2 ⟨q₀, h₀⟩).mem_iff, (isExtendedQuotient_iff.2 ⟨q₁, h₁⟩).mem_iff,
    fun ω x y => .of_map h₀ h₁ ((comp_determinantMap_iff h₀ h₁).1 (hK ω))⟩

end Extension

section Identity

variable {R A N₀ N₁ : Type u} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup N₀]
  [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁] [Module A N₁] [Module R N₁]
  [IsScalarTower R A N₁] {J : Ideal A} {Γ : Submodule A (N₀ × N₁)}

theorem Carries.smul {ω : Family R J Γ} {L : CommonLattice R J Γ} {x : ExteriorAlgebra R N₀}
    {y : ExteriorAlgebra R N₁} (h : Carries ω L x y) (r : R) : Carries ω L (r • x) (r • y) := by
  obtain ⟨hx, h⟩ := h
  have e : classOf L.left (r • x) = r • classOf L.left x := map_smul _ _ _
  have h' : ω L (r • ⟨_, hx⟩) = r • ω L ⟨_, hx⟩ := map_smul _ _ _
  exact ⟨e ▸ Submodule.smul_mem _ r hx, (congrArg (fun z => (ω L z).1) (Subtype.ext e)).trans
    ((congrArg Subtype.val h').trans ((congrArg (r • ·) h).trans (map_smul _ _ _).symm))⟩

/-- If two lattices are the same their relative determinant has exactly one element of each scalar:
it carries `1` to the scalar for the lattice that is all of both. -/
theorem existsUnique_carries (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (h₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
    (hd : ∀ K M : CommonLattice R J Γ, ∃ T : CommonLattice R J Γ,
      T.pairs ≤ K.pairs ∧ T.pairs ≤ M.pairs) {L : CommonLattice R J Γ} (hl : L.left = ⊤)
    (hr : L.right = ⊤) (r : R) :
    ∃! ω : relativeDetLine R J Γ, Carries ω.1 L 1 (algebraMap R _ r) := by
  have _ : Subsingleton (N₀ ⧸ L.left) := by
    rw [hl]
    infer_instance
  have _ : Subsingleton (N₁ ⧸ L.right) := by
    rw [hr]
    infer_instance
  let φ : determinant R (N₀ ⧸ L.left) →ₗ[R] determinant R (N₁ ⧸ L.right) :=
    r • (map 0).toLinearMap.restrict fun _ _ => mem_determinant_of_subsingleton _
  have hφ h : (φ ⟨classOf L.left 1, h⟩).1 = classOf L.right (algebraMap R _ r) :=
    (congrArg (r • ·) ((congrArg (map 0) (map_one (classOf L.left))).trans (map_one _))).trans
      ((Algebra.algebraMap_eq_smul_one r).symm.trans ((classOf L.right).commutes r).symm)
  have hω (ω : relativeDetLine R J Γ) :
      Carries ω.1 L 1 (algebraMap R _ r) ↔ valueAt L ω = φ := by
    refine ⟨fun ⟨h, e⟩ => LinearMap.ext fun z => ?_, fun e => ?_⟩
    · have ez : z = ExteriorAlgebra.algebraMapInv z.1 • ⟨_, h⟩ := Subtype.ext
        ((algebraMap_algebraMapInv z.1).symm.trans ((Algebra.algebraMap_eq_smul_one _).trans
          (congrArg _ (map_one (classOf L.left)).symm)))
      rw [ez, map_smul, map_smul]
      exact congrArg _ (Subtype.ext (e.trans (hφ h).symm))
    · have h := mem_determinant_of_subsingleton (classOf (R := R) L.left 1)
      exact ⟨h, (congrArg (fun f => (f ⟨_, h⟩).1) e).trans (hφ h)⟩
  simp only [hω]
  exact (bijective_valueAt h₀ h₁ hd L).existsUnique φ

/-- If all pairs agree they are a common lattice. -/
theorem exists_commonLattice_eq_top (h₀ : ∀ v, ∃ p ∈ Γ, p.1 = v) (h₁ : ∀ v, ∃ p ∈ Γ, p.2 = v) :
    ∃ L : CommonLattice R J Γ, L.left = ⊤ ∧ L.right = ⊤ := by
  have e₀ : Γ.map (LinearMap.fst _ _ _) = ⊤ := top_unique fun v _ => h₀ v
  have e₁ : Γ.map (LinearMap.snd _ _ _) = ⊤ := top_unique fun v _ => h₁ v
  refine ⟨⟨Γ, le_rfl, ?_, ?_⟩, e₀, e₁⟩
  · rw [e₀]
    exact ⟨inferInstance, inferInstance, 0, le_top⟩
  · rw [e₁]
    exact ⟨inferInstance, inferInstance, 0, le_top⟩

/-- An element of the relative determinant of two lattices is the scalar `r`: the lattices are the
same and it carries `1` to `r`. -/
def IsScalar (ω : relativeDetLine R J Γ) (r : R) : Prop :=
  ∃ L : CommonLattice R J Γ, L.left = ⊤ ∧ L.right = ⊤ ∧ Carries ω.1 L 1 (algebraMap R _ r)

theorem isScalar_one {ω : relativeDetLine R J Γ} :
    IsScalar ω 1 ↔ ∃ L : CommonLattice R J Γ, L.left = ⊤ ∧ L.right = ⊤ ∧ Carries ω.1 L 1 1 := by
  rw [IsScalar, map_one]

theorem existsUnique_isScalar (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (h₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
    (hd : ∀ K M : CommonLattice R J Γ, ∃ T : CommonLattice R J Γ,
      T.pairs ≤ K.pairs ∧ T.pairs ≤ M.pairs)
    (h : ∃ L : CommonLattice R J Γ, L.left = ⊤ ∧ L.right = ⊤) (r : R) :
    ∃! ω : relativeDetLine R J Γ, IsScalar ω r := by
  obtain ⟨L, hl, hr⟩ := h
  have hL {K : CommonLattice R J Γ} (hK : K.left = ⊤) : K.pairs = Γ :=
    le_antisymm K.2.1 fun p hp => by
      obtain ⟨q, hq, e⟩ := hK.ge (trivial : p.1 ∈ ⊤)
      exact sub_eq_zero.1 (h₀ _ (sub_mem (K.2.1 hq) hp) (sub_eq_zero.2 e)) ▸ hq
  obtain ⟨ω, hω, hu⟩ := existsUnique_carries h₀ h₁ hd hl hr r
  refine ⟨ω, ⟨L, hl, hr, hω⟩, fun ω' ⟨K, hk, _, hK⟩ => hu ω' ?_⟩
  obtain rfl : K = L := Subtype.ext ((hL hk).trans (hL hl).symm)
  exact hK

theorem IsScalar.unique (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (h₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
    (hd : ∀ K M : CommonLattice R J Γ, ∃ T : CommonLattice R J Γ,
      T.pairs ≤ K.pairs ∧ T.pairs ≤ M.pairs) {ω ω' : relativeDetLine R J Γ} {r : R}
    (h : IsScalar ω r) (h' : IsScalar ω' r) : ω = ω' :=
  (existsUnique_isScalar h₀ h₁ hd (h.imp fun _ h => ⟨h.1, h.2.1⟩) r).unique h h'

end Identity

variable {R B A₁ A₂ : Type u} [CommRing R] [CommRing B] [Algebra R B] [CommRing A₁] [Algebra R A₁]
  [CommRing A₂] [Algebra R A₂] {P₀ P₁ P₂ N₀ N₁ M₁ M₂ : Type u} [AddCommGroup P₀] [Module B P₀]
  [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁] [Module B P₁] [Module R P₁]
  [IsScalarTower R B P₁] [AddCommGroup P₂] [Module B P₂] [Module R P₂] [IsScalarTower R B P₂]
  [AddCommGroup N₀] [Module A₁ N₀] [Module R N₀] [IsScalarTower R A₁ N₀] [AddCommGroup N₁]
  [Module A₁ N₁] [Module R N₁] [IsScalarTower R A₁ N₁] [AddCommGroup M₁] [Module A₂ M₁]
  [Module R M₁] [IsScalarTower R A₂ M₁] [AddCommGroup M₂] [Module A₂ M₂] [Module R M₂]
  [IsScalarTower R A₂ M₂] {J J' : Ideal B} {Γ₀₁ : Submodule B (P₀ × P₁)}
  {Γ₁₂ : Submodule B (P₁ × P₂)} {Γ₀₂ : Submodule B (P₀ × P₂)} {J₁ : Ideal A₁}
  {Γ₁ : Submodule A₁ (N₀ × N₁)} {J₂ : Ideal A₂} {Γ₂ : Submodule A₂ (M₁ × M₂)} {π₀ : P₀ →ₗ[R] N₀}
  {π₁ : P₁ →ₗ[R] N₁} {ρ₁ : P₁ →ₗ[R] M₁} {ρ₂ : P₂ →ₗ[R] M₂}

/-- **Values of composites**: for corresponding lattices the composite of elements of the relative
determinants of the parts is the composite of their maps. -/
theorem carries_composite (H : LanglandsTheory.RunMul.IsComposable R J' Γ₀₁ Γ₁₂ Γ₀₂)
    (h₀₁ : ∀ p ∈ Γ₀₁, p.2 = 0 → p = 0) (h₁₂ : ∀ p ∈ Γ₁₂, p.2 = 0 → p = 0) (hJ : ∃ a, J ^ a ≤ J')
    (hcof₀₁ : ∀ L : CommonLattice R J Γ₀₁, ∃ s : RankedDet.Stage R J' Γ₀₁, s.1.1 ≤ L.pairs)
    (hcof₁₂ : ∀ L : CommonLattice R J Γ₁₂, ∃ s : RankedDet.Stage R J' Γ₁₂, s.1.1 ≤ L.pairs)
    (hcof₀₂ : ∀ L : CommonLattice R J Γ₀₂, ∃ s : RankedDet.Stage R J' Γ₀₂, s.1.1 ≤ L.pairs)
    {a₁ : relativeDetLine R J₁ Γ₁} {a₂ : relativeDetLine R J₂ Γ₂} {a₃ : relativeDetLine R J Γ₀₂}
    (h : ∃ (e₁ : relativeDetLine R J₁ Γ₁ ≃ₗ[R] relativeDetLine R J Γ₀₁)
      (e₂ : relativeDetLine R J₂ Γ₂ ≃ₗ[R] relativeDetLine R J Γ₁₂)
      (γ : relativeDetLine R J Γ₀₁ ⊗[R] relativeDetLine R J Γ₁₂ ≃ₗ[R] relativeDetLine R J Γ₀₂),
        IsExtensionOf π₀ π₁ e₁ ∧ IsExtensionOf ρ₁ ρ₂ e₂ ∧ IsComposite γ ∧
          a₃ = γ (e₁ a₁ ⊗ₜ e₂ a₂)) {L₁ : CommonLattice R J₁ Γ₁} {L₂ : CommonLattice R J₂ Γ₂}
    {L₃ : CommonLattice R J Γ₀₂} (h₀ : ∀ v, v ∈ L₃.left ↔ π₀ v ∈ L₁.left)
    (h₁ : ∀ v, π₁ v ∈ L₁.right ↔ ρ₁ v ∈ L₂.left) {x y z}
    (hxy : Carries a₁.1 L₁ (map π₀ x) (map π₁ y)) (hyz : Carries a₂.1 L₂ (map ρ₁ y) (map ρ₂ z)) :
    Carries a₃.1 L₃ x z := by
  obtain ⟨e₁, e₂, γ, he₁, he₂, hγ, rfl⟩ := h
  obtain ⟨K₁, hl₁, hr₁, hK₁⟩ := he₁.exists_carries L₁
  obtain ⟨K₂, hl₂, -, hK₂⟩ := he₂.exists_carries L₂
  obtain ⟨T, hT⟩ := exists_isTriple H.eq_zero₀₂ H.comp
    (Submodule.ext fun v => (hl₁ v).trans (h₀ v).symm : K₁.left = L₃.left)
    (Submodule.ext fun v => (hr₁ v).trans ((h₁ v).trans (hl₂ v).symm) : K₁.right = K₂.left)
  refine hγ.composesAt H.eq_zero₀₁ h₀₁ H.eq_zero₁₂ h₁₂ H.eq_zero₀₂ H.eq_zero₀₂'
    (exists_lattice_le hJ H.directed₀₁ hcof₀₁) (exists_lattice_le hJ H.directed₁₂ hcof₁₂)
    (exists_lattice_le hJ H.directed₀₂ hcof₀₂) (fun L M => ?_) hT _ _ x y z (hK₁ _ _ _ hxy)
    (hK₂ _ _ _ hyz)
  obtain ⟨K, hKL, hKM⟩ := exists_lattice_le hJ H.directed₀₁ hcof₀₁ L M
  obtain ⟨s, hs⟩ := hcof₀₁ K
  obtain ⟨T, K₀₁, K₁₂, K₀₂, hT, hK⟩ := exists_isTriple_le H hJ s
  exact ⟨T, K₀₁, K₁₂, K₀₂, hT, hK.trans (hs.trans hKL), hK.trans (hs.trans hKM)⟩

/-- **Composites of scalars**: composing multiplies. -/
theorem isScalar_composite (H : LanglandsTheory.RunMul.IsComposable R J' Γ₀₁ Γ₁₂ Γ₀₂)
    (h₀₁ : ∀ p ∈ Γ₀₁, p.2 = 0 → p = 0) (h₁₂ : ∀ p ∈ Γ₁₂, p.2 = 0 → p = 0) (hJ : ∃ a, J ^ a ≤ J')
    (hcof₀₁ : ∀ L : CommonLattice R J Γ₀₁, ∃ s : RankedDet.Stage R J' Γ₀₁, s.1.1 ≤ L.pairs)
    (hcof₁₂ : ∀ L : CommonLattice R J Γ₁₂, ∃ s : RankedDet.Stage R J' Γ₁₂, s.1.1 ≤ L.pairs)
    (hcof₀₂ : ∀ L : CommonLattice R J Γ₀₂, ∃ s : RankedDet.Stage R J' Γ₀₂, s.1.1 ≤ L.pairs)
    {a₁ : relativeDetLine R J₁ Γ₁} {a₂ : relativeDetLine R J₂ Γ₂} {a₃ : relativeDetLine R J Γ₀₂}
    (h : ∃ (e₁ : relativeDetLine R J₁ Γ₁ ≃ₗ[R] relativeDetLine R J Γ₀₁)
      (e₂ : relativeDetLine R J₂ Γ₂ ≃ₗ[R] relativeDetLine R J Γ₁₂)
      (γ : relativeDetLine R J Γ₀₁ ⊗[R] relativeDetLine R J Γ₁₂ ≃ₗ[R] relativeDetLine R J Γ₀₂),
        IsExtensionOf π₀ π₁ e₁ ∧ IsExtensionOf ρ₁ ρ₂ e₂ ∧ IsComposite γ ∧
          a₃ = γ (e₁ a₁ ⊗ₜ e₂ a₂)) {r s : R} (h₁ : IsScalar a₁ r) (h₂ : IsScalar a₂ s) :
    IsScalar a₃ (r * s) := by
  obtain ⟨L₁, l₁, r₁, h₁⟩ := h₁
  obtain ⟨L₂, l₂, r₂, h₂⟩ := h₂
  obtain ⟨L₃, l₃, r₃⟩ : ∃ L₃ : CommonLattice R J Γ₀₂, L₃.left = ⊤ ∧ L₃.right = ⊤ := by
    obtain ⟨e₁, e₂, -, he₁, he₂, -, -⟩ := h
    obtain ⟨K₁, hl₁, hr₁, -⟩ := he₁.exists_carries L₁
    obtain ⟨K₂, hl₂, hr₂, -⟩ := he₂.exists_carries L₂
    refine exists_commonLattice_eq_top (fun v => ?_) fun v => ?_
    · obtain ⟨p, hp, rfl⟩ := (hl₁ v).2 (l₁ ▸ trivial)
      obtain ⟨q, hq, e⟩ := (hl₂ p.2).2 (l₂ ▸ trivial)
      exact ⟨_, H.comp p (K₁.2.1 hp) q (K₂.2.1 hq) e.symm, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := (hr₂ v).2 (r₂ ▸ trivial)
      obtain ⟨p, hp, e⟩ := (hr₁ q.1).2 (r₁ ▸ trivial)
      exact ⟨_, H.comp p (K₁.2.1 hp) q (K₂.2.1 hq) e, rfl⟩
  refine ⟨L₃, l₃, r₃, carries_composite H h₀₁ h₁₂ hJ hcof₀₁ hcof₁₂ hcof₀₂ h (L₁ := L₁) (L₂ := L₂)
    (fun v => ?_) (fun v => ?_) (y := algebraMap R _ r) ?_ ?_⟩
  · rw [l₃, l₁]
    exact iff_of_true trivial trivial
  · rw [r₁, l₂]
    exact iff_of_true trivial trivial
  · rwa [map_one, AlgHom.commutes]
  · rw [AlgHom.commutes, AlgHom.commutes, map_mul, ← Algebra.smul_def,
      Algebra.algebraMap_eq_smul_one r]
    exact h₂.smul r

end LanglandsStatement.RelativeDet

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
open LanglandsStatement.ChainPoint LanglandsStatement.RelativeDet HopfAlgebra

namespace LanglandsTheory.RunMul

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

include hH in
/-- **Values of composites**: for lattices that correspond on the discs the composite of two
elements of relative determinants is the composite of their maps. -/
theorem isRunComposite_carries {A : ChainPoint.{u, w} X (hopfGroup k H)}
    {D₁ D₂ D₃ : RootSet A.operation} (h : RootSet.IsSplit D₁ D₂ D₃) {ω₁ ω₂ ω₃}
    (hω : A.IsRunComposite h ω₁ ω₂ ω₃)
    {L₁ : CommonLattice A.algebra (A.graphsUnionIdeal D₁.labels)
      (A.agreeing D₁.agreesOff_before_after)}
    {L₂ : CommonLattice A.algebra (A.graphsUnionIdeal D₂.labels)
      (A.agreeing D₂.agreesOff_before_after)}
    {L₃ : CommonLattice A.algebra (A.graphsUnionIdeal D₃.labels)
      (A.agreeing D₃.agreesOff_before_after)}
    (h₀ : ∀ v, v ∈ L₃.left ↔ A.sectionsRestrict h.labels_left h.around_before_left v ∈ L₁.left)
    (h₁ : ∀ v, A.sectionsRestrict h.labels_left h.around_middle_left v ∈ L₁.right ↔
      A.sectionsRestrict h.labels_right h.around_middle_right v ∈ L₂.left) {x y z}
    (hxy : Carries ω₁.1 L₁
      (ExteriorAlgebra.map (A.sectionsRestrict h.labels_left h.around_before_left) x)
      (ExteriorAlgebra.map (A.sectionsRestrict h.labels_left h.around_middle_left) y))
    (hyz : Carries ω₂.1 L₂
      (ExteriorAlgebra.map (A.sectionsRestrict h.labels_right h.around_middle_right) y)
      (ExteriorAlgebra.map (A.sectionsRestrict h.labels_right h.around_after_right) z)) :
    Carries ω₃.1 L₃ x z :=
  carries_composite (isComposable_agreeing hH A h.agreesOff_before_middle
      h.agreesOff_middle_after D₃.agreesOff_before_after)
    (eq_zero_of_mem_agreeing hH A h.agreesOff_before_middle).2
    (eq_zero_of_mem_agreeing hH A h.agreesOff_middle_after).2
    (GraphUnion.exists_graphsUnionIdeal_pow_le A _)
    (exists_stage_le_lattice hH A h.agreesOff_before_middle)
    (exists_stage_le_lattice hH A h.agreesOff_middle_after)
    (exists_stage_le_lattice hH A D₃.agreesOff_before_after) hω h₀ h₁ hxy hyz

variable {A : ChainPoint.{u, w} X (hopfGroup k H)}

include hH in
/-- Where a run modifies nothing its relative determinant has exactly one element of each scalar. -/
theorem existsUnique_isScalar {D : RootSet A.operation}
    (h₀ : ∀ v, ∃ p ∈ A.agreeing D.agreesOff_before_after, p.1 = v)
    (h₁ : ∀ v, ∃ p ∈ A.agreeing D.agreesOff_before_after, p.2 = v) (r : A.algebra) :
    ∃! ω : A.RunDet D, IsScalar ω r :=
  have h := eq_zero_of_mem_agreeing hH A D.agreesOff_before_after
  RelativeDet.existsUnique_isScalar h.1 h.2
    (exists_lattice_le_agreeing hH A D.agreesOff_before_after)
    (exists_commonLattice_eq_top h₀ h₁) r

include hH in
theorem isScalar_runComposite {D₁ D₂ D₃ : RootSet A.operation} (h : RootSet.IsSplit D₁ D₂ D₃)
    {ω₁ : A.RunDet D₁} {ω₂ : A.RunDet D₂} {ω₃ : A.RunDet D₃} (hω : A.IsRunComposite h ω₁ ω₂ ω₃)
    {r s : A.algebra} (h₁ : IsScalar ω₁ r) (h₂ : IsScalar ω₂ s) : IsScalar ω₃ (r * s) :=
  isScalar_composite (isComposable_agreeing hH A h.agreesOff_before_middle
      h.agreesOff_middle_after D₃.agreesOff_before_after)
    (eq_zero_of_mem_agreeing hH A h.agreesOff_before_middle).2
    (eq_zero_of_mem_agreeing hH A h.agreesOff_middle_after).2
    (GraphUnion.exists_graphsUnionIdeal_pow_le A _)
    (exists_stage_le_lattice hH A h.agreesOff_before_middle)
    (exists_stage_le_lattice hH A h.agreesOff_middle_after)
    (exists_stage_le_lattice hH A D₃.agreesOff_before_after) hω h₁ h₂

include hH in
/-- **Scalars compose by multiplying** where the parts of a run modify nothing. -/
theorem isRunComposite_iff_isScalar {D₁ D₂ D₃ : RootSet A.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) {ω₁ : A.RunDet D₁} {ω₂ : A.RunDet D₂} {ω₃ : A.RunDet D₃}
    {r s : A.algebra} (h₁ : IsScalar ω₁ r) (h₂ : IsScalar ω₂ s) :
    A.IsRunComposite h ω₁ ω₂ ω₃ ↔ IsScalar ω₃ (r * s) := by
  refine ⟨fun hω => isScalar_runComposite hH h hω h₁ h₂, fun h₃ => ?_⟩
  obtain ⟨c, hc⟩ := exists_runCompositeMap hH A h
  have hω := (hc ω₁ ω₂ _).2 rfl
  have e := eq_zero_of_mem_agreeing hH A D₃.agreesOff_before_after
  exact (isScalar_runComposite hH h hω h₁ h₂).unique e.1 e.2
    (exists_lattice_le_agreeing hH A D₃.agreesOff_before_after) h₃ ▸ hω

include hH in
/-- **Identities compose to the identity** in a chain of which no run modifies anything. -/
theorem exists_identities
    (h₀ : ∀ (D : RootSet A.operation) v, ∃ p ∈ A.agreeing D.agreesOff_before_after, p.1 = v)
    (h₁ : ∀ (D : RootSet A.operation) v, ∃ p ∈ A.agreeing D.agreesOff_before_after, p.2 = v) :
    ∃ ι : ∀ D, A.RunDet D, (∀ D, ∃ L, L.left = ⊤ ∧ L.right = ⊤ ∧ Carries (ι D).1 L 1 1) ∧
      ∀ {D₁ D₂ D₃} (h : RootSet.IsSplit D₁ D₂ D₃), A.IsRunComposite h (ι D₁) (ι D₂) (ι D₃) := by
  choose ι hι _ using fun D => existsUnique_isScalar hH (h₀ D) (h₁ D) 1
  exact ⟨ι, fun D => isScalar_one.1 (hι D), fun {D₁ D₂ D₃} h =>
    (isRunComposite_iff_isScalar hH h (hι D₁) (hι D₂)).2 ((one_mul (1 : A.algebra)).symm ▸ hι D₃)⟩

end LanglandsTheory.RunMul

end
