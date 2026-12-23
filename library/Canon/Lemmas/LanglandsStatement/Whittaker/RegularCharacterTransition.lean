/-
Lemmas only: characters of Bun_{N,F} with zeros at points with given transitions.
-/
import Canon.Lemmas.ClassicalLanglands.CurveBridge.MapOrder
import Canon.Lemmas.LanglandsStatement.Whittaker.CharacterTransition
import Canon.Lemmas.LanglandsStatement.Whittaker.RegularCharacterUnique

/-!
# Characters of `Bun_{N,F}` at a point with given transitions

On the two charts of a coordinate of the curve a point of `Bun_{N,F}` is given by a point of the
unipotent radical on the overlap. The character of maps `f_α : L_α → ω` is a sum over the simple
roots of functionals of the coordinates of this point. By the duality of functions and differentials
the functional of `α` is zero only if `f_α` is.

## Main results

* `LanglandsStatement.IsCharacterOn.exists_readsCoordinates`: the functionals, for a given trace.
* `LanglandsStatement.IsCharacterOf.exists_hasRootFunctionals`: the functionals.
* `LanglandsStatement.IsCechTrace.eq_zero_of_forall_smul`: traces are not degenerate.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.SplitTorus
open BunUnipotent BunUnipotent.Cospan ClassicalLanglands ClassicalLanglands.CurveBridge
open HopfAlgebra HopfAlgebra.BorelTorus PositiveGradedBialgebra
open ClassicalLanglands.Picard (TwoChartCover)
open scoped TensorProduct

namespace LanglandsStatement

/-- A differential on the overlap of two charts is zero if a trace is zero on its multiples. -/
theorem IsCechTrace.eq_zero_of_forall_smul {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {D : TwoChartCover X.hom}
    {t : Γ(Scheme.canonicalBundle X.hom, D.U₀ ⊓ D.U₁) → k} (ht : IsCechTrace D.U₀ D.U₁ t)
    {w : Γ(Scheme.canonicalBundle X.hom, D.U₀ ⊓ D.U₁)}
    (h : ∀ a : Γ(X.left, D.U₀ ⊓ D.U₁), t (a • w) = 0) : w = 0 := by
  let _ (U : X.left.Opens) : Algebra k Γ(X.left, U) := (constants X.hom U).toAlgebra
  let _ (U : X.left.Opens) : Module k Γ(Scheme.canonicalBundle X.hom, U) :=
    Module.compHom _ (constants X.hom U)
  obtain ⟨v, i₀, i₁, w₀, w₁, P, -, hi₀, hi₁, hw₀, hw₁, hP, -⟩ :=
    DetCohomology.exists_curveDuality D
  refine P.nondegenerate w fun a ↦ ?_
  obtain ⟨p, q, hpq⟩ := (ht.eq_zero_iff _).1 (h a)
  have h₀ := (P.perp₀ (w₀ p)).2 ⟨p, rfl⟩ 1
  have h₁ := (P.perp₁ (w₁ q)).2 ⟨q, rfl⟩ 1
  rw [AlgHom.toLinearMap_apply, map_one] at h₀ h₁
  rw [hP, ← hpq]
  refine (map_sub (P.B 1) _ _).trans ?_
  exact (congrArg₂ (· - ·) ((congrArg _ (hw₀ p).symm).trans h₀)
    ((congrArg _ (hw₁ q).symm).trans h₁)).trans (sub_zero 0)

section

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {P : BorelTorus k H M} {X : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup X}

/-- A functional on the sections of the line of `α` over an affine open as a functional of their
values at a section of the torsor. -/
theorem exists_dual_valueAt {α : M} {U : X.left.Opens} (hU : IsAffineOpen U)
    {σ : affineBase (chartAlg X.hom U) ⟶ F.tot} (hσ : σ ≫ F.proj = chartι hU)
    (hx : ⊤ ≤ (σ ≫ F.proj).left ⁻¹ᵁ U) {τ : Γ(F.associatedBundle (FDComod.character k α), U) → k}
    (hadd : ∀ x y, τ (x + y) = τ x + τ y)
    (hsmul : ∀ (b : k) x,
      τ ((show Γ(X.left, U) from algebraMap k (overSections X.hom U) b) • x) = b * τ x) :
    ∃ l : Module.Dual k (chartAlg X.hom U), ∀ q, l (valueAt σ hx (lineFunction q)) = τ q := by
  have hb := bijective_valueAt_lineFunction (α := α) hU σ hσ hx
  let e := Equiv.ofBijective _ hb
  have h1 (x y) : e (x + y) = e x + e y :=
    (congrArg (valueAt σ hx) (lineFunction_add x y)).trans (map_add _ _ _)
  have h2 (b : k) (x) : e ((show Γ(X.left, U) from algebraMap k (overSections X.hom U) b) • x) =
      b • e x := by
    have h : SquareRoot.toTotal X.hom F.proj.left U (algebraMap k (overSections X.hom U) b) =
        algebraMap k _ b :=
      (congrArg (fun φ ↦ φ.hom (algebraMap k (overSections X.hom U) b))
        (Scheme.Hom.app_eq_appLE F.proj.left (U := U))).trans
          ((overMap F.proj.left rfl (W' := F.proj.left ⁻¹ᵁ U) le_rfl).commutes b)
    refine (congrArg (valueAt σ hx) ((lineFunction_smul _ x).trans (congrArg (· * _) h))).trans ?_
    exact (map_mul _ _ _).trans ((congrArg (· * _) (AlgHom.commutes _ b)).trans
      (Algebra.smul_def b _).symm)
  exact ⟨{ toFun := fun v ↦ τ (e.symm v)
           map_add' := fun v w ↦ by
            rw [← hadd]
            exact congrArg τ (e.symm_apply_eq.2 (by simp only [h1, e.apply_symm_apply]))
           map_smul' := fun b v ↦ by
            refine Eq.trans ?_ (hsmul b _)
            exact congrArg τ (e.symm_apply_eq.2 (by simp only [h2, e.apply_symm_apply])) },
    fun q ↦ congrArg τ (e.symm_apply_apply q)⟩

end

section

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] {P : Pinning k H M}
  {X : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.toBorelTorus.torusGroup X}
  {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R} {c : TwoCharts M X F R₀ R₁ R a₀ a₁}
  {U₀ U₁ : X.left.Opens}

/-- The value of a functional at the class of a point with a given transition. -/
theorem HasClassValue.eq_lid {α : M} {ξ a : H ⧸ P.borel} {A : BunUnipotentPoint P.toBorelTorus X F}
    {τ : Γ(F.associatedBundle (FDComod.character k α), U₀ ⊓ U₁) → k} {s : A.borel.algebra}
    (h : HasClassValue ξ a U₀ U₁ τ A s) (h₀ : ⊤ ≤ c.chart₀.left ⁻¹ᵁ U₀)
    (h₁ : ⊤ ≤ c.chart₁.left ⁻¹ᵁ U₁) (ha : IsSimpleRootCoordinate P α ξ a)
    (hξ : P.toBorelTorus.radicalRestriction ξ = 1) {l : Module.Dual k R}
    (hl : LinearMap.range (lineDifference a₀ a₁ (c.point (Multiplicative.ofAdd α))) ≤
      LinearMap.ker l)
    (hτ : ∀ q, l (valueAt (affineMap a₀ ≫ c.sect₀) (top_le_overlap h₀ h₁) (lineFunction q)) = -τ q)
    {r : AddMonoidAlgebra k M →ₐc[k] H ⧸ P.borel}
    {x₀ : (c.frame A.borel.algebra).piece₀ ⟶ A.borel.torsor.tot}
    {x₁ : (c.frame A.borel.algebra).piece₁ ⟶ A.borel.torsor.tot}
    {g : Points k (H ⧸ P.radical) (R ⊗[k] A.borel.algebra)}
    (hE : (c.frame A.borel.algebra).IsTransition (borelProjection r) P.toBorelTorus.torusInclusion
      P.toBorelTorus.radicalInclusion A.borel.torsor A.toFixed x₀ x₁
        (radicalPoint ((chartFunctor R).obj A.borel.algebra) g)) :
    s = TensorProduct.lid k A.borel.algebra (l.rTensor A.borel.algebra
      (pointHom g (P.toBorelTorus.radicalRestriction a))) := by
  obtain ⟨f₀, f₁, n, q, b, -, hf₁, hf, rfl⟩ := h
  obtain ⟨φ₀, φ₁, e⟩ := exists_coordinate_eq_sum h₀ h₁ ha hξ hE hf₁ hf
  obtain ⟨v, hv⟩ := exists_rTensor_lineDifference_eq (a₀ := a₀) (a₁ := a₁)
    (t := c.point (Multiplicative.ofAdd α)) A.borel.algebra φ₀ φ₁
  rw [e, ← hv, map_sub, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
    LinearMap.range_le_ker_iff.1 hl, LinearMap.rTensor_zero, LinearMap.zero_apply, zero_sub,
    map_neg, map_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hτ, neg_smul, neg_neg]

end

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hG : IsReductive k H) {P : Pinning k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.toBorelTorus.torusGroup X} {D : TwoChartCover X.hom}
  (c : TwoCharts Λ X F (chartAlg X.hom D.U₀) (chartAlg X.hom D.U₁) (chartAlg X.hom (D.U₀ ⊓ D.U₁))
    (chartAlgRes X.hom inf_le_left) (chartAlgRes X.hom inf_le_right))
  (hc₀ : c.chart₀ = chartι D.isAffineOpen₀) (hc₁ : c.chart₁ = chartι D.isAffineOpen₁)
  {f : ∀ α : P.simpleRoots,
    F.associatedBundle (FDComod.character k α.1) ⟶ Scheme.canonicalBundle X.hom}
  {ψ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
    (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}

include hG hc₀ hc₁ in
/-- **The character of maps `f_α : L_α → ω` at a point with given transitions** is a sum of
functionals of the coordinates of the simple roots: those that the trace gives on the images of
`f_α`. -/
theorem IsCharacterOn.exists_readsCoordinates
    {t : Γ(Scheme.canonicalBundle X.hom, D.U₀ ⊓ D.U₁) → k} (ht : IsCechTrace D.U₀ D.U₁ t)
    (hψ : IsCharacterOn P f ψ D.U₀ D.U₁ t) :
    ∃ l : P.simpleRoots → Module.Dual k (chartAlg X.hom (D.U₀ ⊓ D.U₁)),
      (∀ α, LinearMap.range (lineDifference
        (chartAlgRes X.hom (inf_le_left : D.U₀ ⊓ D.U₁ ≤ D.U₀))
        (chartAlgRes X.hom (inf_le_right : D.U₀ ⊓ D.U₁ ≤ D.U₁))
          (c.point (Multiplicative.ofAdd α.1))) ≤ LinearMap.ker (l α)) ∧
      (∀ (α : P.simpleRoots)
        (q : Γ(F.associatedBundle (FDComod.character k α.1), D.U₀ ⊓ D.U₁)) h,
        l α (valueAt (affineMap (chartAlgRes X.hom (inf_le_left : D.U₀ ⊓ D.U₁ ≤ D.U₀)) ≫ c.sect₀) h
          (lineFunction q)) = -t ((f α).app (D.U₀ ⊓ D.U₁) q)) ∧
      ∀ ξ a : P.simpleRoots → H ⧸ P.borel, (∀ α, IsSimpleRootCoordinate P α.1 (ξ α) (a α)) →
        D.ReadsCoordinates c ψ l fun α ↦ P.toBorelTorus.radicalRestriction (a α) := by
  classical
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨ρ, hρ⟩ := P.exists_torusRetraction hinj hA
  obtain ⟨s, hs, hsum⟩ := hψ
  have h₀₁ : IsAffineOpen (D.U₀ ⊓ D.U₁) := D.basicOpen_t ▸ D.isAffineOpen₀.basicOpen D.t
  have hσ := sect₀_res_proj D.isAffineOpen₀ h₀₁ c hc₀
  have hx := top_le_preimage hσ
  choose l hl using fun α : P.simpleRoots ↦ exists_dual_valueAt h₀₁ hσ hx
    (τ := fun q ↦ -t ((f α).app (D.U₀ ⊓ D.U₁) q)) (fun x y ↦ by rw [map_add, ht.map_add, neg_add])
    fun b x ↦ by
      rw [Scheme.Modules.Hom.app_smul, ht.map_smul, mul_neg]
  have hk (α : P.simpleRoots) : LinearMap.range (lineDifference
      (chartAlgRes X.hom (inf_le_left : D.U₀ ⊓ D.U₁ ≤ D.U₀))
      (chartAlgRes X.hom (inf_le_right : D.U₀ ⊓ D.U₁ ≤ D.U₁))
        (c.point (Multiplicative.ofAdd α.1))) ≤ LinearMap.ker (l α) := fun v hv ↦ by
    obtain ⟨q, rfl⟩ := (bijective_valueAt_lineFunction (α := α.1) h₀₁ _ hσ hx).2 v
    obtain ⟨q₀, q₁, rfl⟩ := exists_sub_eq_of_mem_range D.isAffineOpen₀ D.isAffineOpen₁ h₀₁ c hc₀ hc₁
      q hx hv
    refine (hl α _).trans (neg_eq_zero.2 ((ht.eq_zero_iff _).2
      ⟨(f α).app _ q₀, (f α).app _ q₁, ?_⟩))
    rw [← Scheme.Modules.app_sectionRes, ← Scheme.Modules.app_sectionRes, map_sub]
  refine ⟨l, hk, fun α q _ ↦ hl α q, fun ξ a ha {r} hr _ _ _ _ _ _ hE _ _ _ _ ↦ ?_⟩
  obtain rfl : r = ρ := DFunLike.ext _ _ fun f ↦ hinj ((hr f).trans (hρ f).symm)
  refine (hsum _).trans (finsum_congr fun α ↦ ?_)
  obtain ⟨ξ', a', ha', hval⟩ := hs α
  obtain ⟨rfl, rfl⟩ := ha'.unique hG α.2 (ha α)
  exact (hval _).eq_lid (top_le_preimage hc₀) (top_le_preimage hc₁) ha'
    (ha'.radicalRestriction_character hA) (hk α) (hl α) hE

include hG hc₀ hc₁ in
/-- The functionals of the character of maps `f_α : L_α → ω` are zero exactly where `f_α` is. -/
theorem IsCharacterOf.exists_hasRootFunctionals (hψ : IsCharacterOf P f ψ) :
    ∃ l, HasRootFunctionals c ψ l ∧ ∀ α, l α = 0 ↔ f α = 0 := by
  obtain ⟨t, ht, hψ⟩ :=
    hψ.exists_isCharacterOn hG D.isAffineOpen₀ D.isAffineOpen₁ D.sup_eq_top
  obtain ⟨l, hk, hl, h⟩ := hψ.exists_readsCoordinates hG c hc₀ hc₁ ht
  choose ξ a ha hr using fun α : P.simpleRoots ↦ exists_isSimpleRootCoordinate P hG α.2
  have h₀₁ : IsAffineOpen (D.U₀ ⊓ D.U₁) := D.basicOpen_t ▸ D.isAffineOpen₀.basicOpen D.t
  have hσ := sect₀_res_proj D.isAffineOpen₀ h₀₁ c hc₀
  refine ⟨l, ⟨hk, _, fun α ↦ ⟨(ha α).radicalRestriction_mem_grading, fun h ↦ ?_⟩, h ξ a ha⟩,
    fun α ↦ ⟨fun h ↦ ?_, fun h ↦ LinearMap.ext fun v ↦ ?_⟩⟩
  · obtain ⟨v, hv⟩ := (ha α).exists_toForm_eq_one hG α.2
    exact zero_ne_one ((map_zero _).symm.trans ((congrArg _ h.symm).trans hv))
  · have : AlgebraicGeometry.IsIntegral X.left := isIntegral X.hom
    have := D.nonempty_inf
    have hσ' := (Category.assoc (openToChart h₀₁) _ _).trans
      ((congrArg (openToChart h₀₁ ≫ ·) hσ).trans (openToChart_chartι h₀₁))
    obtain ⟨g, hg, -⟩ := existsUnique_translation_section F _ hσ'
    obtain ⟨e, he⟩ : ∃ e : Γ(F.associatedBundle (FDComod.character k α.1), D.U₀ ⊓ D.U₁),
      Scheme.Modules.IsTrivializingSection _ e := ⟨_, isTrivializingSection_frame F hσ' hg α.1⟩
    refine eq_zero_of_app_eq_zero (hasFrames_canonicalBundle X.hom) he
      (ht.eq_zero_of_forall_smul fun b ↦ ?_)
    rw [← Scheme.Modules.Hom.app_smul, ← neg_eq_zero, ← hl α _ (top_le_preimage hσ), h,
      LinearMap.zero_apply]
  · obtain ⟨q, rfl⟩ := (bijective_valueAt_lineFunction (α := α.1) h₀₁ _ hσ (top_le_preimage hσ)).2 v
    refine (hl α q _).trans (neg_eq_zero.2 ((ht.eq_zero_iff _).2 ⟨0, 0, ?_⟩))
    rw [h, map_zero, map_zero, sub_zero]
    rfl

end LanglandsStatement
