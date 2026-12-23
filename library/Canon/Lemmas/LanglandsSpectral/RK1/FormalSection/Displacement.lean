import Canon.Lemmas.LanglandsSpectral.RK1.FormalSection.TransportValues
import Canon.Lemmas.LanglandsSpectral.RK1.FormalSection.FrameTangents
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.FrameCoefficients

/-!
# The transport between infinitely close points of a chart

Two points `g`, `g + ∑ c l g ∘ F l` of an affine open of `A`, the `c l` of pairwise product zero,
differ by the combination of the tangent vectors with coefficients `c`, so the formal section of
derivatives transports with the values `p^* s + ∑ c l p^* (∇_l s)`.  Along a map `f : X ⟶ A` a
vector field of `X` displaces by its coefficients in the frame, so the transport is the pulled
back connection.

See more: Laumon, *Transformation de Fourier généralisée*, §2.

## Main results

* `LanglandsSpectral.TangentFrame.exists_point_mul_combination`: the displacement.
* `LanglandsSpectral.IsConnectionSection.lineValue_transportPoint_displacement`: the values.
* `LanglandsSpectral.IsConnectionSection.lineValue_transportPoint_vectorField`: along a map.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open DerivedGeometry DeRhamCrystal AlgebraicGeometry
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj DualNumber TensorProduct

namespace LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

open SchemeTorsor (lineValue)

variable {k : Type u} [Field k] {A V : Over (Spec (CommRingCat.of k))} [GrpObj A]
  [IsCommMonObj A] {B : Type u} [CommRing B] [Algebra k B] {χ : UnitChart A B}
  {F : InvariantFrame A} {G : TangentFrame χ F.rank}
  (hG : ∀ i, algHomEquivSpec (G.tangent i) ≫ χ.map = (F.tangent i).1)
  {T : Type u} [CommRing T] [Algebra k T]

include hG in
/-- **A point of a chart times a combination of tangent vectors.** -/
theorem TangentFrame.exists_point_mul_combination {B' : Type u} [CommRing B'] [Algebra k B']
    (j : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B')) ⟶ A) [IsOpenImmersion j.left]
    (g : B' →ₐ[k] T) (c : Fin F.rank → T) (hc : ∀ i l, c i * c l = 0)
    (R : Finset (Fin F.rank)) :
    ∃ Φ : B' →ₐ[k] T,
      (∀ b, Φ b = g b + ∑ l ∈ R, c l * g (invariantDerivation j (F.tangent l) b)) ∧
        algHomEquivSpec Φ ≫ j =
          algHomEquivSpec g ≫ j * (G.combination c (fun i => hc i i) R).1 := by
  induction R using Finset.induction_on with
  | empty => exact ⟨g, by simp, by simp [TangentFrame.combination]⟩
  | insert i R hi ih =>
    obtain ⟨Φ, hΦ, hΦj⟩ := ih
    let ψ := scaleEps (k := k) (c i) (hc i i)
    obtain ⟨Φ', hΦ', hΦ'j⟩ := point_mul_tangentPoint (F.tangent i) j Φ ψ
    refine ⟨Φ', fun b => ?_, hΦ'j.trans ?_⟩
    · have e : ψ ε = c i := by simp [ψ]
      rw [hΦ', e, hΦ, hΦ (invariantDerivation j (F.tangent i) b), Finset.sum_insert hi, mul_add,
        Finset.mul_sum, Finset.sum_eq_zero (f := fun l => c i * (c l * _)) fun l _ => by
          rw [← mul_assoc, hc, zero_mul]]
      ring
    · change algHomEquivSpec Φ ≫ j * algHomEquivSpec ψ ≫ (F.tangent i).1 = _
      rw [hΦj, mul_assoc, TangentFrame.combination, TangentFrame.combination,
        Finset.prod_insert hi, Submonoid.coe_mul]
      refine congrArg (_ * ·) ((mul_comm _ _).trans (congrArg (· * _) ?_))
      change _ = algHomEquivSpec _ ≫ (G.point T i).1
      rw [point_eq_dualPoint G hG, ← algHomEquivSpec_comp_assoc]
      congr 2
      exact DualNumber.algHom_ext (by simp [ψ, dualNumberMap])

variable {E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)} {a : FrameDerivative F E.characterLine}
  {e₀ : V ⟶ E.tot} (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V)) {Φ : E.Addition e₀}
  [IsAlgClosed k] [IsAbelianVariety A]
  {S : Φ.FormalSection} (hS : IsConnectionSection G a S)

include hG he₀ hS in
/-- **The values of the transport to a displaced point.** -/
theorem IsConnectionSection.lineValue_transportPoint_displacement {W₀ : A.left.Opens}
    (hW₀ : IsAffineOpen W₀) (g Ψ : Γ(A.left, W₀) →ₐ[k] T) (c : Fin F.rank → T)
    (hc : ∀ i l, c i * c l = 0)
    (hΨ : ∀ r, Ψ r = g r + ∑ l, c l * g ((F.field l).1.1 ⟨W₀, le_top⟩ r))
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ E.tot)
    (hp : p ≫ E.proj ≫ fst A V = algHomEquivSpec g ≫ affineChart hW₀)
    (b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A ⊗ V)
    (hb : b ≫ fst A V = algHomEquivSpec Ψ ≫ affineChart hW₀)
    (hb' : b ≫ snd A V = p ≫ E.proj ≫ snd A V) :
    ∃ h : IsCloseFst T (p ≫ E.proj) b, ∀ {U : (A ⊗ V).left.Opens} {W}
      (hW : W ≤ (p ≫ E.proj).left ⁻¹ᵁ U) (hW') (s : Γ(E.characterLine, U)),
      lineValue (S.transportPoint p b h) (W := W) hW' s =
        lineValue p hW s + ∑ l, specCoefficient W (c l) * lineValue p hW (a.op l U s) := by
  let j : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(A.left, W₀))) ⟶ A :=
    affineChart hW₀
  have : IsOpenImmersion j.left := isOpenImmersion_affineChart hW₀
  obtain ⟨Ψ', hΨ', hΨ'j⟩ := G.exists_point_mul_combination hG j g c hc Finset.univ
  obtain rfl : Ψ' = Ψ := AlgHom.ext fun r => by
    rw [hΨ', hΨ]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun l _ =>
      congrArg (fun x => c l * g x) (F.field_apply l W₀ hW₀ r).symm)
  let t := G.combination c (fun i => hc i i) Finset.univ
  have hbt : b = lift ((p ≫ E.proj ≫ fst A V) * t.1) (p ≫ E.proj ≫ snd A V) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, hb, hp]
      exact hΨ'j
    · rw [lift_snd, hb']
  have h : IsCloseFst T (p ≫ E.proj) b := by
    refine ⟨?_, (Category.assoc _ _ _).trans hb'.symm⟩
    have := (IsClose.refl (p ≫ E.proj ≫ fst A V)).mul (isClose_closeUnit t)
    rw [mul_one] at this
    rw [hbt, lift_fst, Category.assoc]
    exact this.symm
  exact ⟨h, fun {U W} => (hS.lineValue_transportPoint hG he₀ c hc Finset.univ p b hbt h).2⟩

section VectorField

variable {B₀ : Type u} [CommRing B₀] [Algebra k B₀] [Algebra B₀ k] [IsScalarTower k B₀ k] {n : ℕ}
  (bs : Module.Basis (Fin n) k (k ⊗[B₀] Ω[B₀⁄k]))
  (j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ A) [IsOpenImmersion j₀.left]
  (h₀ : chartPoint k B₀ j₀ = 1) {χ₀ : UnitChart A B₀} {G₀ : TangentFrame χ₀ n}
  (hG₀ : ∀ i, algHomEquivSpec (G₀.tangent i) ≫ χ₀.map = ((cotangentFrame bs j₀ h₀).tangent i).1)
  {a₀ : FrameDerivative (cotangentFrame bs j₀ h₀) E.characterLine}
  {S₀ : Φ.FormalSection} (hS₀ : IsConnectionSection (F := cotangentFrame bs j₀ h₀) G₀ a₀ S₀)

include hG₀ he₀ hS₀ in
/-- **Along a map the transport is the pulled back connection.**  A point of an affine open of
`X` displaced by `ε` times a vector field is transported to the values
`p^* s + ε ∑ b l p^* (∇_l s)`, `b` the coefficients of the field. -/
theorem IsConnectionSection.lineValue_transportPoint_vectorField
    {X : Over (Spec (CommRingCat.of k))} (f : X ⟶ A) {U₀ : X.left.Opens} (hU₀ : IsAffineOpen U₀)
    {W₀ : A.left.Opens} (hW₀ : IsAffineOpen W₀) (hf : U₀ ≤ f.left ⁻¹ᵁ W₀)
    (P : vectorFields X U₀) (φ : Γ(X.left, U₀) →ₐ[k] T)
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ E.tot)
    (hp : p ≫ E.proj ≫ fst A V = algHomEquivSpec φ ≫ affineChart hU₀ ≫ f)
    (b : (Spec (.of T[ε])).asOver (Spec (.of k)) ⟶ A ⊗ V)
    (hb : b ≫ fst A V = algHomEquivSpec ((dualNumberMap φ).comp
      (derivationLift (A := Γ(X.left, U₀)) (vectorFieldDerivation P))) ≫ affineChart hU₀ ≫ f)
    (hb' : b ≫ snd A V = constPoint (p ≫ E.proj ≫ snd A V)) :
    ∃ h : IsCloseFst T[ε] ((algHomEquivSpec (TrivSqZeroExt.inlAlgHom k T T) ≫ p) ≫ E.proj) b,
      ∀ {U : (A ⊗ V).left.Opens} {W}
        (hW : W ≤ ((algHomEquivSpec (TrivSqZeroExt.inlAlgHom k T T) ≫ p) ≫ E.proj).left ⁻¹ᵁ U)
        (hW') (s : Γ(E.characterLine, U)),
        lineValue (S₀.transportPoint (algHomEquivSpec (TrivSqZeroExt.inlAlgHom k T T) ≫ p) b h)
            (W := W) hW' s =
          lineValue (algHomEquivSpec (TrivSqZeroExt.inlAlgHom k T T) ≫ p) hW s +
            ∑ l, specCoefficient W (TrivSqZeroExt.inr (φ (frameCoeff bs j₀ h₀ f P l))) *
              lineValue (algHomEquivSpec (TrivSqZeroExt.inlAlgHom k T T) ≫ p) hW (a₀.op l U s) := by
  let π := pullSectionAlgHom f hf
  have hchart : affineChart hU₀ ≫ f = algHomEquivSpec π ≫ affineChart hW₀ :=
    affineChart_comp_eq f hW₀ hU₀ hf
  refine hS₀.lineValue_transportPoint_displacement (F := cotangentFrame bs j₀ h₀) hG₀ he₀ hW₀
    ((TrivSqZeroExt.inlAlgHom k T T).comp (φ.comp π))
    ((dualNumberMap φ).comp ((derivationLift (A := Γ(X.left, U₀)) (vectorFieldDerivation P)).comp
        π))
    (fun l => TrivSqZeroExt.inr (φ (frameCoeff bs j₀ h₀ f P l)))
    (fun i l => TrivSqZeroExt.inr_mul_inr _ _ _) (fun r => ?_) _ ?_ b ?_ ?_
  · have e := (isFrameDifferential_frameCoeff bs j₀ h₀ f P) W₀ U₀ le_rfl hf r
    refine TrivSqZeroExt.ext ?_ ?_
    · simp only [AlgHom.comp_apply, fst_dualNumberMap, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr, zero_mul,
        Finset.sum_const_zero, add_zero]
      simp [derivationLift]
    · have hd : TrivSqZeroExt.snd ((derivationLift (A := Γ(X.left, U₀)) (vectorFieldDerivation P))
          (π r)) = P.1.1 ⟨U₀, le_rfl⟩ (π r) := by
        simp [derivationLift]
        rfl
      simp only [AlgHom.comp_apply, snd_dualNumberMap, hd, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_sum]
      rw [show P.1.1 ⟨U₀, le_rfl⟩ (π r) = _ from e, map_sum]
      simp only [TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.snd_inl, zero_add, map_mul,
        TrivSqZeroExt.inr_mul_inl, TrivSqZeroExt.snd_inr, op_smul_eq_smul, smul_eq_mul,
        restrictSections_self]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  · simp only [Category.assoc, hp]
    rw [hchart, ← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc]
    rfl
  · rw [hb, hchart, ← algHomEquivSpec_comp_assoc]
    rfl
  · simp only [Category.assoc, hb']

end VectorField

end LanglandsSpectral

end
