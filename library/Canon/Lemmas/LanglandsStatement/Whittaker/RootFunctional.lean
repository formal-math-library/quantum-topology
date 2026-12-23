import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.AssociatedBundle
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Values
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.LanglandsStatement.Whittaker.AffinePoints
import Canon.Lemmas.LanglandsStatement.Whittaker.ExtensionLifts
import Canon.Lemmas.LanglandsStatement.Whittaker.ExtensionMultiple
import Canon.Lemmas.LanglandsStatement.Whittaker.LineValues
import Canon.Lemmas.LanglandsStatement.Whittaker.TransitionValues

/-!
# The multiple of an extension as a functional of the transition

A point of `Bun_{N,F}` is given on two affine charts of the curve by a point `g` of the unipotent
radical on the overlap.  The multiple of a non-split extension of `O` by the line of a simple root
that it gives is a functional of the coordinate of the root at `g`.  As the extension is not split
and the coordinate takes all values, the functional vanishes on the Čech differences alone.

## Main results

* `LanglandsStatement.exists_rootFunctional`: the functional.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra BunUnipotent
open HopfAlgebra.BorelTorus BunUnipotent.Cospan PositiveGradedBialgebra AlgebraicGeometry.SplitTorus
open ClassicalLanglands.CurveBridge
open AlgebraicGeometry.Scheme.Modules (sectionRes structureModule)
open scoped TensorProduct

/-- A functional with a given kernel, when a vector spans a complement. -/
theorem LinearMap.exists_dual_ker_eq {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {D : V →ₗ[K] W} {v : W} (hv : v ∉ LinearMap.range D)
    (h : ∀ z, ∃ c : K, z - c • v ∈ LinearMap.range D) :
    ∃ l : Module.Dual K W, l v = 1 ∧ LinearMap.ker l = LinearMap.range D := by
  obtain ⟨f, hf, hD⟩ := Submodule.exists_le_ker_of_notMem hv
  refine ⟨(f v)⁻¹ • f, inv_mul_cancel₀ hf, le_antisymm (fun z hz ↦ ?_) fun z hz ↦ ?_⟩
  · obtain ⟨c, hc⟩ := h z
    have h0 : f (z - c • v) = 0 := hD hc
    have hz' : f z = 0 := (mul_eq_zero.1 (show (f v)⁻¹ * f z = 0 from hz)).resolve_left
      (inv_ne_zero hf)
    rw [map_sub, map_smul, hz', zero_sub, neg_eq_zero, smul_eq_mul] at h0
    rwa [(mul_eq_zero.1 h0).resolve_right hf, zero_smul, sub_zero] at hc
  · exact (congrArg ((f v)⁻¹ * ·) (hD hz)).trans (mul_zero _)

namespace BunUnipotent

variable {k : Type u} [Field k] {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R} {t : R}

/-- The differences over a parameter algebra. -/
theorem exists_rTensor_lineDifference_eq (A : CommAlgCat.{u} k) (φ₀ : R₀ ⊗[k] A) (φ₁ : R₁ ⊗[k] A) :
    ∃ ψ, (lineDifference a₀ a₁ t).rTensor A ψ =
      (chartMap a₀).app A φ₀ - (t ⊗ₜ 1) * (chartMap a₁).app A φ₁ := by
  refine ⟨(LinearMap.inl k R₀ R₁).rTensor A φ₀ + (LinearMap.inr k R₀ R₁).rTensor A φ₁, ?_⟩
  rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
    ← LinearMap.rTensor_comp, lineDifference, LinearMap.coprod_inl, LinearMap.coprod_inr,
    LinearMap.rTensor_neg, sub_eq_add_neg, LinearMap.neg_apply]
  refine congrArg₂ (· + ·) rfl (congrArg Neg.neg ?_)
  induction φ₁ using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans ((congrArg (_ * ·) (map_zero _)).trans (mul_zero _)).symm
  | tmul x y =>
    exact (congrArg ((t * a₁ x) ⊗ₜ[k] ·) (one_mul y).symm).trans
      (Algebra.TensorProduct.tmul_mul_tmul t (a₁ x) 1 y).symm
  | add x y hx hy => rw [map_add, map_add, mul_add, hx, hy]

end BunUnipotent

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : Pinning k H X} {C : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor P.toBorelTorus.torusGroup C} {U₀ U₁ : C.left.Opens}

/-- The lifts of `1` on two opens give crossed functions with a difference on the intersection. -/
theorem IsExtensionMultiple.exists_isUnitLift {A : BunUnipotentPoint P.toBorelTorus C F}
    {ξ a : H ⧸ P.borel} {α : X} {W : C.left.Modules}
    {i : F.associatedBundle (FDComod.character k α) ⟶ W} {π : W ⟶ structureModule C.left}
    {s : A.borel.algebra} (hs : IsExtensionMultiple A ξ a i π s) {w₀ : Γ(W, U₀)} {w₁ : Γ(W, U₁)}
    {q : Γ(F.associatedBundle (FDComod.character k α), U₀ ⊓ U₁)}
    (h₀ : π.app U₀ w₀ = (show Γ(structureModule C.left, U₀) from (1 : Γ(C.left, U₀))))
    (h₁ : π.app U₁ w₁ = (show Γ(structureModule C.left, U₁) from (1 : Γ(C.left, U₁))))
    (hq : sectionRes W inf_le_left w₀ = sectionRes W inf_le_right w₁ + i.app _ q) :
    ∃ (f₀ : borelFunctions A U₀) (f₁ : borelFunctions A U₁),
      IsUnitLift A ξ a U₀ f₀ ∧ IsUnitLift A ξ a U₁ f₁ ∧
      totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A inf_le_left) f₀ -
          totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A inf_le_right) f₁ =
        scalarFunctions A (U₀ ⊓ U₁) s * pullFixed A (U₀ ⊓ U₁) (lineFunction q) := by
  obtain ⟨f, hf, hadd, hres⟩ := hs
  have hone {U V : C.left.Opens} (h : V ≤ U) {w : Γ(W, U)}
      (hw : π.app U w = (show Γ(structureModule C.left, U) from (1 : Γ(C.left, U)))) :
      π.app V (sectionRes W h w) = (show Γ(structureModule C.left, V) from (1 : Γ(C.left, V))) := by
    rw [Scheme.Modules.app_sectionRes, hw]
    exact map_one (Scheme.Modules.resRing h)
  refine ⟨f U₀ ⟨w₀, h₀⟩, f U₁ ⟨w₁, h₁⟩, hf _ _, hf _ _, ?_⟩
  rw [← hres U₀ (U₀ ⊓ U₁) inf_le_left ⟨w₀, h₀⟩ ⟨_, hone inf_le_left h₀⟩ rfl,
    ← hres U₁ (U₀ ⊓ U₁) inf_le_right ⟨w₁, h₁⟩ ⟨_, hone inf_le_right h₁⟩ rfl,
    hadd _ ⟨_, hone inf_le_right h₁⟩ ⟨_, hone inf_le_left h₀⟩ q hq, add_sub_cancel_left]

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : IsReductive k H) {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel}
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
  (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁) (h₀₁ : IsAffineOpen (U₀ ⊓ U₁))
  (hcov : U₀ ⊔ U₁ = ⊤)
  (c : TwoCharts X C F (chartAlg C.hom U₀) (chartAlg C.hom U₁) (chartAlg C.hom (U₀ ⊓ U₁))
    (chartAlgRes C.hom inf_le_left) (chartAlgRes C.hom inf_le_right))
  (hc₀ : c.chart₀ = chartι h₀) (hc₁ : c.chart₁ = chartι h₁)

include hG hr h₀₁ hcov hc₀ hc₁ in
/-- **The multiples of the extension of a simple root are given by a functional on the overlap.** -/
theorem exists_rootFunctional {α : X} (hα : α ∈ P.simpleRoots) {ξ a : H ⧸ P.borel}
    (ha : IsSimpleRootCoordinate P α ξ a) {W : C.left.Modules}
    {i : F.associatedBundle (FDComod.character k α) ⟶ W} {π : W ⟶ structureModule C.left}
    {hz : i ≫ π = 0} (hS : (ShortComplex.mk i π hz).ShortExact)
    (hsplit : IsEmpty {s : structureModule C.left ⟶ W // s ≫ π = 𝟙 (structureModule C.left)})
    {s : ∀ A : BunUnipotentPoint P.toBorelTorus C F, A.borel.algebra}
    (hs : ∀ A, IsExtensionMultiple A ξ a i π (s A)) :
    ∃ l : Module.Dual k (chartAlg C.hom (U₀ ⊓ U₁)), l ≠ 0 ∧
      LinearMap.ker l = LinearMap.range (lineDifference
        (chartAlgRes C.hom (inf_le_left : U₀ ⊓ U₁ ≤ U₀))
        (chartAlgRes C.hom (inf_le_right : U₀ ⊓ U₁ ≤ U₁)) (c.point (Multiplicative.ofAdd α))) ∧
      ∀ {A : BunUnipotentPoint P.toBorelTorus C F}
        {g : Points k (H ⧸ P.radical) (chartAlg C.hom (U₀ ⊓ U₁) ⊗[k] A.borel.algebra)}
        {x₀ : (c.frame A.borel.algebra).piece₀ ⟶ A.borel.torsor.tot}
        {x₁ : (c.frame A.borel.algebra).piece₁ ⟶ A.borel.torsor.tot}
        (_ : (c.frame A.borel.algebra).IsTransition (borelProjection r)
          P.toBorelTorus.torusInclusion P.toBorelTorus.radicalInclusion A.borel.torsor A.toFixed
            x₀ x₁ (radicalPoint ((chartFunctor (chartAlg C.hom (U₀ ⊓ U₁))).obj A.borel.algebra) g)),
        s A = TensorProduct.lid k A.borel.algebra (l.rTensor A.borel.algebra
          (pointHom g (P.toBorelTorus.radicalRestriction a))) := by
  classical
  obtain ⟨deg, hA, -⟩ := P.toBorelTorus.exists_isPositiveGrading_radical hG
  have hξ := ha.radicalRestriction_character hA
  have hq : (F.associatedBundle (FDComod.character k α)).IsQuasicoherent :=
    SchemeTorsor.isQuasicoherent_associatedBundle F _
  obtain ⟨w₀, w₁, q, hw₀, hw₁, hw, hne⟩ :=
    Scheme.Modules.exists_lift_sub hS hsplit h₀ h₁ hcov
  have ht₀ := top_le_preimage hc₀
  have ht₁ := top_le_preimage hc₁
  let a₀ := chartAlgRes C.hom (inf_le_left : U₀ ⊓ U₁ ≤ U₀)
  let a₁ := chartAlgRes C.hom (inf_le_right : U₀ ⊓ U₁ ≤ U₁)
  let D := lineDifference a₀ a₁ (c.point (Multiplicative.ofAdd α))
  let v := valueAt (affineMap a₀ ≫ c.sect₀) (top_le_overlap ht₀ ht₁) (lineFunction q)
  have hv : v ∉ LinearMap.range D := fun h ↦
    let ⟨q₀, q₁, e⟩ := exists_sub_eq_of_mem_range h₀ h₁ h₀₁ c hc₀ hc₁ q _ h
    hne q₀ q₁ e
  have key {A : BunUnipotentPoint P.toBorelTorus C F}
      {g : Points k (H ⧸ P.radical) (chartAlg C.hom (U₀ ⊓ U₁) ⊗[k] A.borel.algebra)}
      {x₀ : (c.frame A.borel.algebra).piece₀ ⟶ A.borel.torsor.tot}
      {x₁ : (c.frame A.borel.algebra).piece₁ ⟶ A.borel.torsor.tot}
      (hE : (c.frame A.borel.algebra).IsTransition (borelProjection r)
        P.toBorelTorus.torusInclusion P.toBorelTorus.radicalInclusion A.borel.torsor A.toFixed
          x₀ x₁ (radicalPoint ((chartFunctor (chartAlg C.hom (U₀ ⊓ U₁))).obj A.borel.algebra) g)) :=
    let ⟨_, _, _, hf₁, hf⟩ := (hs A).exists_isUnitLift hw₀ hw₁ hw
    exists_coordinate_eq ht₀ ht₁ ha hξ hE hf₁ hf
  have hv' : -v ∉ LinearMap.range D := fun h ↦ hv (neg_mem_iff.1 h)
  obtain ⟨δ, hδ⟩ := ha.exists_toForm_eq_one hG hα
  obtain ⟨l, hlv, hl⟩ := LinearMap.exists_dual_ker_eq hv' fun z ↦ by
    obtain ⟨g, hg⟩ := exists_pointHom_eq (R := chartAlg C.hom (U₀ ⊓ U₁) ⊗[k] k) hA
      ha.radicalRestriction_mem_grading hδ (z ⊗ₜ 1)
    have hinj := P.productHom_injective (P.injective_torus_radical hG)
    have := flat_borelGroup_hom (P := P.toBorelTorus)
    have := locallyOfFinitePresentation_borelGroup_hom (P := P.toBorelTorus)
    obtain ⟨T, u, x₀, x₁, hE⟩ := SchemeTorsor.TwoPieceFrame.exists_isTransition
      (torusInclusion_borelProjection hr) (radicalInclusion_borelProjection hr)
      (c.frame (.of k k)) (radicalPoint _ g)
    have hu : InducesTorusTorsor (fst C (affineBase (.of k k))) T F u :=
      (inducesTorusTorsor_iff hinj hr).2 ⟨hE.proj, hE.equivariant⟩
    obtain ⟨G, w, hw⟩ := BunUnipotentPoint.exists_inducedGroupTorsor hA hinj hr c ⟨.of k k, T⟩ hu
    obtain ⟨φ₀, φ₁, e⟩ := key (A := ⟨⟨.of k k, T⟩, u, hu, G, w, hw⟩) hE
    obtain ⟨ψ, hψ⟩ := exists_rTensor_lineDifference_eq (a₀ := a₀) (a₁ := a₁)
      (t := c.point (Multiplicative.ofAdd α)) (.of k k) φ₀ φ₁
    rw [hg, ← hψ] at e
    have hn : (TensorProduct.rid k (chartAlg C.hom (U₀ ⊓ U₁))).toLinearMap ∘ₗ D.rTensor k =
        D ∘ₗ (TensorProduct.rid k _).toLinearMap := TensorProduct.ext' fun x y ↦ by simp
    refine ⟨s ⟨⟨.of k k, T⟩, u, hu, G, w, hw⟩, TensorProduct.rid k _ ψ, ?_⟩
    refine (LinearMap.congr_fun hn ψ).symm.trans
      ((congrArg (TensorProduct.rid k _) (sub_eq_iff_eq_add.1 e.symm)).trans ?_)
    rw [map_add, smul_neg, sub_neg_eq_add]
    exact congrArg₂ (· + ·) (one_smul k z) rfl
  refine ⟨l, ?_, hl, fun {A g x₀ x₁} hE ↦ ?_⟩
  · rintro rfl
    exact zero_ne_one hlv
  · obtain ⟨φ₀, φ₁, e⟩ := key hE
    obtain ⟨ψ, hψ⟩ := exists_rTensor_lineDifference_eq (a₀ := a₀) (a₁ := a₁)
      (t := c.point (Multiplicative.ofAdd α)) A.borel.algebra φ₀ φ₁
    rw [e, ← hψ, sub_eq_add_neg, ← TensorProduct.neg_tmul, map_add, LinearMap.rTensor_tmul, hlv,
      ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, LinearMap.range_le_ker_iff.1 hl.ge,
      LinearMap.rTensor_zero, LinearMap.zero_apply, zero_add, TensorProduct.lid_tmul, one_smul]

end LanglandsStatement
