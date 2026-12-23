import Canon.Lemmas.LanglandsSatake.GLTwoReductive
import Canon.Lemmas.LanglandsStatement.GLTwoRootCoordinateUnique
import Canon.Lemmas.LanglandsStatement.Whittaker.RegularCharacterExtension
import Canon.Lemmas.FurtherNotions.BunUnipotentPoints.Radical
import Canon.Lemmas.FurtherNotions.BunUnipotentPoints.TransitionClass

/-!
# The character of `Bun_{N,F}` for `GL₂` separates its points

For `GL₂` the character of `Bun_{N,F}` that is given by a non-split extension of the structure sheaf
takes each value on exactly one class of points over the field.

## Main results

* `FurtherNotions.BunUnipotent.exists_iso_iff_lineValue`
-/

noncomputable section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory AlgebraicGeometry
open ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus
open BunUnipotent BunUnipotent.Cospan GLTwoBorelTorus HopfPoint PositiveGradedBialgebra
open LanglandsStatement ClassicalLanglands.CurveBridge AlgebraicGeometry.SplitTorus
open scoped TensorProduct

namespace FurtherNotions.BunUnipotent

section Radical

variable {k : Type} [Field k] [IsAlgClosed k] {R : Type} [CommRing R] [Algebra k R]

/-- The root and its coordinate on the upper unitriangular matrices. -/
theorem ofConv_rootChar_and_rootCoord (g : Points k (G k ⧸ (glTwo k).radical) R) :
    g.val.ofConv (Ideal.Quotient.factorₐ k (glTwo k).isUnipotentRadical.1.1 (rootChar k)) = 1 ∧
      g.val.ofConv (Ideal.Quotient.factorₐ k (glTwo k).isUnipotentRadical.1.1 (rootCoord k)) =
        upperEntry g := by
  let φ : G k ⧸ (glTwo k).borel →ₐ[k] R :=
    g.val.ofConv.comp (Ideal.Quotient.factorₐ k (glTwo k).isUnipotentRadical.1.1)
  obtain ⟨-, h00, h11⟩ := (GLTwo.forall_mem_map_span_unipotent_iff 1 0
    (subgroupPoints (glTwo k).radical g).val.ofConv).1 fun a ha => subgroupPoints_vanish _ g ha
  have h₀ : φ (borelEntry k 0 0) = 1 := h00
  have h₁ : φ (borelEntry k 1 1) = 1 := h11
  have h := congrArg φ (borelEntry_one_one_mul k)
  rw [map_mul, h₁, one_mul, map_one] at h
  refine ⟨(map_mul φ _ _).trans ((congrArg₂ (· * ·) h₀ h).trans (one_mul 1)), ?_⟩
  refine (congrArg φ (map_mul _ _ _)).trans ((map_mul φ _ _).trans ?_)
  rw [h, mul_one]
  rfl

end Radical

section Charts

variable {k : Type} [Field k] {R₀ R₁ R : CommAlgCat.{0} k} (a₀ : R₀ ⟶ R) (a₁ : R₁ ⟶ R) (t : R)

/-- The difference of two functions on the charts, times a point. -/
theorem rid_chartMap_sub (x₀ : (chartFunctor R₀).obj (CommAlgCat.of k k))
    (x₁ : (chartFunctor R₁).obj (CommAlgCat.of k k)) :
    Algebra.TensorProduct.rid k k R ((chartMap a₀).app (CommAlgCat.of k k) x₀ -
        chartLeft R (CommAlgCat.of k k) t * (chartMap a₁).app (CommAlgCat.of k k) x₁) =
      lineDifference a₀ a₁ t (Algebra.TensorProduct.rid k k R₀ x₀,
        Algebra.TensorProduct.rid k k R₁ x₁) := by
  have hm : ∀ {R' : CommAlgCat.{0} k} (a : R' ⟶ R) (x : R' ⊗[k] k),
      Algebra.TensorProduct.rid k k R ((chartMap a).app (CommAlgCat.of k k) x) =
        a (Algebra.TensorProduct.rid k k R' x) := fun a x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b v => simp [_root_.BunUnipotent.chartMap]
    | add x y hx hy => simp [map_add, hx, hy]
  rw [lineDifference_apply]
  refine (map_sub _ _ _).trans (congrArg₂ (· - ·) (hm a₀ x₀) ((map_mul _ _ _).trans ?_))
  exact congrArg₂ (· * ·) ((Algebra.TensorProduct.rid_tmul _ _ _).trans (one_smul k t)) (hm a₁ x₁)

end Charts

section Entry

variable {k : Type} [Field k] [IsAlgClosed k] {C : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor (glTwo k).torusGroup C} {U₀ U₁ : C.left.Opens} (h₀ : IsAffineOpen U₀)
  (h₁ : IsAffineOpen U₁) (h₀₁ : IsAffineOpen (U₀ ⊓ U₁))
  (c : TwoCharts (ℤ × ℤ) C F (chartAlg C.hom U₀) (chartAlg C.hom U₁) (chartAlg C.hom (U₀ ⊓ U₁))
    (chartAlgRes C.hom inf_le_left) (chartAlgRes C.hom inf_le_right))
  (hc₀ : c.chart₀ = chartι h₀) (hc₁ : c.chart₁ = chartι h₁)
  {r : AddMonoidAlgebra k (ℤ × ℤ) →ₐc[k] G k ⧸ (glTwo k).borel}

include h₁ hc₁ in
/-- The entry of a transition point and the class of its point, up to differences. -/
theorem chartEntry_add_mem_range
    {T : SchemeTorsor (glTwo k).borelGroup (C ⊗ affineBase (CommAlgCat.of k k))} {v : T.tot ⟶ F.tot}
    {hv : InducesTorusTorsor (fst C _) T F v}
    {E : SchemeTorsor (glTwo k).ambientGroup (C ⊗ affineBase (CommAlgCat.of k k))}
    {w : T.tot ⟶ E.tot} {hw : InducesGroupTorsor (𝟙 _) T E w}
    {g : Points k (G k ⧸ (glTwo k).radical)
      ((chartFunctor (chartAlg C.hom (U₀ ⊓ U₁))).obj (CommAlgCat.of k k))}
    (hy : HasTransition c r ⟨⟨CommAlgCat.of k k, T⟩, v, hv, E, w, hw⟩ g)
    {z : Γ(F.associatedBundle (FDComod.character k ((1, -1) : ℤ × ℤ)), U₀ ⊓ U₁)} {s : k}
    (hs : HasClass (rootChar k) (rootCoord k) U₀ U₁ z ⟨⟨CommAlgCat.of k k, T⟩, v, hv, E, w, hw⟩ s) :
    chartEntry (chartAlg C.hom (U₀ ⊓ U₁)) g + s • overlapValue h₀ h₀₁ c hc₀ z ∈
      LinearMap.range (lineDifference (chartAlgRes C.hom inf_le_left)
        (chartAlgRes C.hom inf_le_right) (c.point (Multiplicative.ofAdd (1, -1)))) := by
  obtain ⟨hξ, ha⟩ := ofConv_rootChar_and_rootCoord g
  obtain ⟨b₀, b₁, hb⟩ := exists_eq_transition h₀ h₁ h₀₁ c hc₀ hc₁ hy (comul_rootChar k)
    (torus_rootChar k) (comul_rootCoord k) (torus_rootCoord k) hξ hs
  have hs : Algebra.TensorProduct.rid k k (chartAlg C.hom (U₀ ⊓ U₁))
      (chartRight (chartAlg C.hom (U₀ ⊓ U₁)) (CommAlgCat.of k k) s *
        chartLeft (chartAlg C.hom (U₀ ⊓ U₁)) (CommAlgCat.of k k) (overlapValue h₀ h₀₁ c hc₀ z)) =
      s • overlapValue h₀ h₀₁ c hc₀ z := by
    refine (congrArg _ (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _)).trans ?_
    rw [one_mul, mul_one]
    exact Algebra.TensorProduct.rid_tmul _ _ _
  exact ⟨_, (rid_chartMap_sub _ _ _ b₀ b₁).symm.trans ((congrArg _ hb).trans ((map_add _ _ _).trans
    (congrArg₂ (· + ·) (congrArg _ ha) hs)))⟩

end Entry

section Classes

variable {k : Type} [Field k] [IsAlgClosed k] {R₀ R₁ R : CommAlgCat.{0} k} (a₀ : R₀ ⟶ R)
  (a₁ : R₁ ⟶ R) (t : Multiplicative (ℤ × ℤ) →* R)

/-- An arrow joins two gluing data over the field if and only if their entries differ by a
difference. -/
theorem exists_carries_iff (g' g : ((glTwo k).radicalCospan a₀ a₁ t).M.obj (CommAlgCat.of k k)) :
    (∃ (f : CommAlgCat.of k k ≅ CommAlgCat.of k k) (q : _),
      ((glTwo k).radicalCospan a₀ a₁ t).Carries g'
        (((glTwo k).radicalCospan a₀ a₁ t).M.map f.hom g) q) ↔
      chartEntry R g - chartEntry R g' ∈
        LinearMap.range (lineDifference a₀ a₁ (t (Multiplicative.ofAdd (1, -1)))) := by
  refine ⟨fun ⟨f, q, hq⟩ => ?_, fun ⟨⟨p₀, p₁⟩, hp⟩ => ?_⟩
  · rw [show f.hom = 𝟙 _ from CommAlgCat.hom_ext (Subsingleton.elim _ _), map_id_apply] at hq
    exact ⟨_, (carries_iff_chartEntry a₀ a₁ t g' g q).1 hq⟩
  · obtain ⟨q₀, rfl⟩ := (chartEntry_bijective R₀).surjective p₀
    obtain ⟨q₁, rfl⟩ := (chartEntry_bijective R₁).surjective p₁
    refine ⟨Iso.refl _, (q₀, q₁), ?_⟩
    rw [Iso.refl_hom, map_id_apply]
    exact (carries_iff_chartEntry a₀ a₁ t g' g _).2 hp

end Classes

/-- Multiples of a vector outside a subspace differ by an element of it only if they are equal. -/
theorem neg_smul_sub_mem_iff {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {N : Submodule k V} {γ x : V} (hγ : γ ∉ N) {s s' : k} (hx : x + s' • γ ∈ N) :
    -(s • γ) - x ∈ N ↔ s' = s := by
  refine (Submodule.add_mem_iff_left _ hx).symm.trans ?_
  rw [← add_assoc, sub_add_cancel, neg_add_eq_sub, ← sub_smul]
  refine ⟨fun h => ?_, fun h => by rw [h, sub_self, zero_smul]; exact N.zero_mem⟩
  by_contra hne
  exact hγ ((Submodule.smul_mem_iff _ (sub_ne_zero.2 hne)).1 h)

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom]

/-- **The character separates the points of `Bun_{N,F}` for `GL₂`**: each value is taken on exactly
one class of points over the field. -/
theorem exists_iso_iff_lineValue {F : SchemeTorsor (rootPinning k).toBorelTorus.torusGroup C}
    {χ : (bunUnipotentStack (rootPinning k).toBorelTorus C F).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
    (hχ : IsRootCharacter (rootPinning k) F χ) (s : k) :
    ∃ A : BunUnipotentPoint (rootPinning k).toBorelTorus C F, A.borel.algebra = CommAlgCat.of k k ∧
      ∀ A' : BunUnipotentPoint (rootPinning k).toBorelTorus C F,
        A'.borel.algebra = CommAlgCat.of k k →
          (Nonempty (A ≅ A') ↔ lineValue χ A' = algebraMap k A'.borel.algebra s) := by
  have : IsIntegral C.left := CurveBridge.isIntegral C.hom
  have hG := LanglandsSatake.isReductive_glTwo k
  have := LanglandsSatake.connectedSpace_glTwo k
  obtain ⟨q, hq, hsum⟩ := hχ.exists_isExtensionMultiple hG
  have hα : ((1, -1) : ℤ × ℤ) ∈ (rootPinning k).simpleRoots := simple_iff.2 rfl
  have hval : ∀ A, lineValue χ A = q ⟨_, hα⟩ A := fun A => (hsum A).trans
    (finsum_eq_single _ _ fun β hβ => (hβ (Subtype.ext (simple_iff.1 β.2))).elim)
  obtain ⟨ξ, a, W, i, π, h, hc, hS, hsplit, hclass⟩ := hq ⟨_, hα⟩
  obtain ⟨rfl, rfl⟩ := eq_rootChar_and_rootCoord k hc.comul_character hc.character_torus
    hc.comul_coordinate hc.coordinate_torus fun b hb => by
      have e : (rootPinning k).rootVector (1, -1) = unitTangent 0 1 := by simp [rootPinning]
      rw [← e]
      exact hc.coordinate_rootVector b hb
  obtain ⟨U₀, U₁, h₀, h₁, hcov, h₀₁, _, c, hc₀, hc₁⟩ := BunUnipotent.exists_curveTwoCharts F
  have : (F.associatedBundle (FDComod.character k ((1, -1) : ℤ × ℤ))).IsQuasicoherent :=
    SchemeTorsor.isQuasicoherent_associatedBundle F _
  obtain ⟨w₀, w₁, z, hw₀, hw₁, hz⟩ := exists_cocycle hS h₀ h₁
  have hγ := overlapValue_notMem_range h₀ h₁ h₀₁ c hc₀ hc₁
    (ne_of_isEmpty_splitting h hsplit hcov hw₀ hw₁ hz)
  obtain ⟨deg, hA, -⟩ := (glTwo k).exists_isPositiveGrading_radical hG
  have hinj := (glTwo k).productHom_injective ((glTwo k).injective_torus_radical hG)
  obtain ⟨r, hr⟩ := (glTwo k).exists_torusRetraction hinj hA
  obtain ⟨g, hg⟩ := (chartEntry_bijective (chartAlg C.hom (U₀ ⊓ U₁))).surjective
    (-(s • overlapValue h₀ h₀₁ c hc₀ z))
  obtain ⟨T, v, hv, E, w, hw, hy⟩ := exists_point_hasTransition c hA hinj hr (CommAlgCat.of k k) g
  refine ⟨⟨⟨CommAlgCat.of k k, T⟩, v, hv, E, w, hw⟩, rfl, ?_⟩
  rintro ⟨⟨B, T'⟩, v', hv', E', w', hw'⟩ (rfl : B = CommAlgCat.of k k)
  obtain ⟨g', hy'⟩ := exists_hasTransition c hA hinj hr
    ⟨⟨CommAlgCat.of k k, T'⟩, v', hv', E', w', hw'⟩
  have hs := chartEntry_add_mem_range h₀ h₁ h₀₁ c hc₀ hc₁ hy'
    (hasClass_of_isExtensionMultiple (hclass _) hw₀ hw₁ hz)
  refine (nonempty_iso_iff_carries c hA hinj hr hy hy').trans
    ((exists_carries_iff _ _ c.point g' g).trans (Iff.trans ?_
      (Eq.congr_left (hval ⟨⟨CommAlgCat.of k k, T'⟩, v', hv', E', w', hw'⟩)).symm))
  rw [hg]
  exact neg_smul_sub_mem_iff hγ hs

end FurtherNotions.BunUnipotent

end
