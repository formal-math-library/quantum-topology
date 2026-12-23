import Canon.Lemmas.GeometricCanonicalBasis.ConstructibleComplex
import Canon.Lemmas.GeometricCanonicalBasis.Dimension.Fibers
import Canon.Lemmas.GeometricCanonicalBasis.Support

/-!
# The support condition at points

On a scheme of finite type over a field, the support condition of the middle perversity can be
checked at the points of the scheme. It is stable under extensions, direct summands and inverse
images along immersions, and it can be checked on the members of a cover.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Pretriangulated DerivedCategory

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} {K L : AdicComplex ℓ X} {n : ℤ}

/-- Direct summands of complexes that satisfy the support condition satisfy it. -/
theorem supportLE_of_retract (r : Retract K L) (h : L.SupportLE n) : K.SupportLE n := fun i d hd ↦
  h i d (hd.trans (Topology.IsEmbedding.inclusion (support_subset_of_mono
    (r.map (Plus.homologyFunctor _ i)).i)).isInducing.topologicalKrullDim_le)

variable {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
include f

/-- A complex satisfies the support condition if and only if the points of the support of its `i`-th
cohomology sheaf have dimension at most `n - i`. -/
theorem supportLE_iff_forall_mem : K.SupportLE n ↔ ∀ (i : ℤ),
    ∀ x ∈ AdicSheaf.support ((Plus.homologyFunctor _ i).obj K), (pointDim x : ℤ) ≤ n - i := by
  refine forall_congr' fun i ↦ ⟨fun h x hx ↦ h _ ?_, fun h d hd ↦ ?_⟩
  · exact (natCast_le_topologicalKrullDim_iff f isClosed_support _).2 ⟨x, hx, le_rfl⟩
  · obtain ⟨x, hx, hd⟩ := (natCast_le_topologicalKrullDim_iff f isClosed_support d).1 hd
    exact le_trans (by exact_mod_cast hd) (h x hx)

/-- If a complex satisfies the support condition, its `i`-th cohomology sheaf is zero at the points
of dimension larger than `n - i`. -/
theorem isZero_of_supportLE (h : K.SupportLE n) {i : ℤ} {x : X} (hx : n - i < pointDim x) :
    IsZero ((AdicSheaf.pullback ℓ (X.fromSpecResidueField x)).obj
      ((Plus.homologyFunctor _ i).obj K)) :=
  isZero_pullback_fromSpecResidueField fun hx' ↦
    hx.not_ge ((supportLE_iff_forall_mem f).1 h i x hx')

/-- **The support condition at points**: a constructible complex satisfies the support condition if
and only if its `i`-th cohomology sheaf is zero at the points of dimension larger than `n - i`. -/
theorem supportLE_iff_forall [NoetherianSpace X] (hK : K.IsConstructible) : K.SupportLE n ↔
    ∀ (i : ℤ) (x : X), n - i < pointDim x → IsZero ((AdicSheaf.pullback ℓ
      (X.fromSpecResidueField x)).obj ((Plus.homologyFunctor _ i).obj K)) := by
  refine ⟨fun h i x hx ↦ isZero_of_supportLE f h hx, fun h ↦ (supportLE_iff_forall_mem f).2
    fun i x hx ↦ ?_⟩
  obtain ⟨y, hy, hy'⟩ := (mem_support_iff (hK.2 i)).1 hx
  exact le_trans (by exact_mod_cast pointDim_le f hy) (not_lt.1 fun h' ↦ hy' (h i y h'))

/-- Extensions of complexes that satisfy the support condition satisfy it. -/
theorem supportLE_of_distTriang {T : Triangle (AdicComplex ℓ X)}
    (hT : T ∈ distTriang (AdicComplex ℓ X)) (h₁ : AdicComplex.SupportLE T.obj₁ n)
    (h₃ : AdicComplex.SupportLE T.obj₃ n) : AdicComplex.SupportLE T.obj₂ n := by
  rw [supportLE_iff_forall_mem f] at *
  intro i x hx
  obtain h | h := support_subset_of_exact
    ((Plus.homologyFunctor _ 0).homologySequence_exact₂ T hT i) hx
  exacts [h₁ i x h, h₃ i x h]

/-- The support condition for inverse images. -/
theorem supportLE_pullback (g : Y ⟶ X) [LocallyOfFiniteType g] {d : ℕ}
    (hg : ∀ y, pointDim y ≤ pointDim (g y) + d) (h : K.SupportLE n) :
    AdicComplex.SupportLE ((AdicComplex.pullback ℓ g).obj K) (n + d) := by
  rw [supportLE_iff_forall_mem f] at h
  refine (supportLE_iff_forall_mem (g ≫ f)).2 fun i y hy ↦ ?_
  have h₁ := h i _ (support_pullback_subset g
    ((support_eq_of_iso ((AdicComplex.pullbackHomologyIso ℓ g i).app K)).subset hy))
  have h₂ := hg y
  lia

/-- Restrictions to subschemes preserve the support condition. -/
theorem supportLE_pullback_of_isImmersion (i : Y ⟶ X) [IsImmersion i] (h : K.SupportLE n) :
    AdicComplex.SupportLE ((AdicComplex.pullback ℓ i).obj K) n := by
  simpa using supportLE_pullback f i (d := 0) (fun y ↦ (pointDim_apply_eq f i y).ge) h

/-- If the restriction of a complex to a subscheme satisfies the support condition, the `m`-th
cohomology sheaf of the complex is zero at the points of the subscheme of dimension larger than
`n - m`. -/
theorem isZero_of_supportLE_pullback (i : Y ⟶ X) [IsImmersion i]
    (h : AdicComplex.SupportLE ((AdicComplex.pullback ℓ i).obj K) n) {m : ℤ} {y : Y}
    (hy : n - m < pointDim (i y)) : IsZero ((AdicSheaf.pullback ℓ
      (X.fromSpecResidueField (i y))).obj ((Plus.homologyFunctor _ m).obj K)) := by
  rw [pointDim_apply_eq f] at hy
  exact (isZero_pullback_pullback_iff i y).1 ((isZero_of_supportLE (i ≫ f) h hy).of_iso
    ((AdicSheaf.pullback ℓ _).mapIso ((AdicComplex.pullbackHomologyIso ℓ i m).symm.app K)))

/-- The support condition can be checked on the members of a family of immersions that covers the
scheme. -/
theorem supportLE_of_isImmersion [NoetherianSpace X] (hK : K.IsConstructible) {ι : Type*}
    {Z : ι → Scheme.{u}} (i : ∀ j, Z j ⟶ X) [∀ j, IsImmersion (i j)]
    (hi : ∀ x, ∃ j, x ∈ Set.range (i j))
    (h : ∀ j, AdicComplex.SupportLE ((AdicComplex.pullback ℓ (i j)).obj K) n) : K.SupportLE n :=
  (supportLE_iff_forall f hK).2 fun m x hx ↦ by
    obtain ⟨j, z, rfl⟩ := hi x
    exact isZero_of_supportLE_pullback f (i j) (h j) hx

end ComparisonTheorems.GeometricCanonicalBasis
