/-
Weights of line bundles on a variety that is covered by an open part of a vector space.
-/
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass
import Canon.Lemmas.FurtherProofs.TwistedPicard.Descent
import Canon.Lemmas.FurtherProofs.TwistedPicard.UnitWeight
import Canon.Lemmas.StatementNotions.AmpleGenerator.Restriction

/-!
# Weights of line bundles

Let a normal variety be the image of an open part of a vector space, such that multiples of a vector
have the same image.  The inverse image of a line bundle has a generator, and the scalars act on it
with a weight.  If invertible functions of weight zero are constant on the general fibres, then a
line bundle with a generator of weight zero is trivial, so the classes form a cyclic group.

## Main definitions

* `TwistedPicard.HasWeight`: the weight of a section.

## Main results

* `TwistedPicard.exists_hasWeight`: generators have a weight.
* `TwistedPicard.isCyclic_lineClass`: **the line bundles form a cyclic group**.
-/

open CategoryTheory AlgebraicGeometry Scheme.Modules Scheme.ValuedPoints StatementNotions
open StatementNotions.SchemePoints FurtherTheory

noncomputable section

namespace TwistedPicard

variable {σ : Type} {Y : (Spec (.of (MvPolynomial σ ℂ))).Opens}
  {X : Over (Spec (CommRingCat.of ℂ))} {φ : part Y ⟶ X} {A : X.left.Modules}
  {s : Γ((Scheme.Modules.pullback φ.left).obj A, ⊤)}

/-- The quotient of the coefficients of a section with respect to two generators depends on the
image only. -/
theorem exists_ratio (hA : A.IsInvertible) {W W₀ : X.left.Opens} {e : Γ(A, W)}
    (he : IsGenerator A e) {u : Γ((part Y).left, φ.left ⁻¹ᵁ W)}
    (hu : u • pullbackSectionHom φ.left A le_rfl e =
      ((Scheme.Modules.pullback φ.left).obj A).res le_top s) {e₀ : Γ(A, W₀)}
    (he₀ : IsGenerator A e₀) {u₀ : Γ((part Y).left, φ.left ⁻¹ᵁ W₀)}
    (hu₀ : u₀ • pullbackSectionHom φ.left A le_rfl e₀ =
      ((Scheme.Modules.pullback φ.left).obj A).res le_top s) {x : analyticPoints X}
    (hx : x ∈ pointsIn (W ⊓ W₀)) : ∃ t : ℂ, t ≠ 0 ∧ ∀ p, AnalyticPoints.map φ p = x →
      evalOrZero u₀ p = t * evalOrZero u p := by
  obtain ⟨t, ht, hte⟩ := (he₀.res (inf_le_right : W ⊓ W₀ ≤ W₀)).exists_isUnit_smul
    (he.res inf_le_left)
  refine ⟨evalOrZero t x, ?_, fun p hp => ?_⟩
  · rw [evalOrZero_of_mem _ hx]
    exact (ht.map (evalHom x hx)).ne_zero
  subst hp
  have hW : φ.left ⁻¹ᵁ (W ⊓ W₀) ≤ φ.left ⁻¹ᵁ W := φ.left.preimage_mono inf_le_left
  have hW₀ : φ.left ⁻¹ᵁ (W ⊓ W₀) ≤ φ.left ⁻¹ᵁ W₀ := φ.left.preimage_mono inf_le_right
  have h1 := congrArg (pullbackSectionHom φ.left A (le_refl (φ.left ⁻¹ᵁ (W ⊓ W₀)))) hte
  rw [pullbackSection_smul, Scheme.Hom.appLE_eq_app, pullbackSection_res, pullbackSection_res] at h1
  have h2 := congrArg (((Scheme.Modules.pullback φ.left).obj A).res hW) hu
  have h3 := congrArg (((Scheme.Modules.pullback φ.left).obj A).res hW₀) hu₀
  rw [res_smul, res_pullbackSection, res_res] at h2 h3
  rw [← h1, ← h3, smul_smul] at h2
  have h4 : (part Y).left.presheaf.map (homOfLE hW).op u * φ.left.app (W ⊓ W₀) t =
      (part Y).left.presheaf.map (homOfLE hW₀).op u₀ :=
    (he₀.pullbackSection_of_le φ.left hA.isQuasicoherent hW₀ _ le_rfl).1 (by
      dsimp only
      rw [res_self]
      exact h2)
  have hp : p ∈ pointsIn (φ.left ⁻¹ᵁ (W ⊓ W₀)) := AnalyticPoints.map_mem_pointsIn.1 hx
  rw [← evalOrZero_res hW₀ u₀ hp, ← evalOrZero_res hW u hp, ← h4, ← evalOrZero_app φ t hx, mul_comm]
  exact evalOrZero_mul _ _ hp

/-- The coefficient of a generator is invertible. -/
theorem isUnit_coefficient (hA : A.IsInvertible) (hs : IsGenerator _ s) {W : X.left.Opens}
    {e : Γ(A, W)} (he : IsGenerator A e) {u : Γ((part Y).left, φ.left ⁻¹ᵁ W)}
    (hu : u • pullbackSectionHom φ.left A le_rfl e =
      ((Scheme.Modules.pullback φ.left).obj A).res le_top s) : IsUnit u := by
  obtain ⟨a, ha, hae⟩ := (he.pullbackSection φ.left hA.isQuasicoherent).exists_isUnit_smul
    (hs.res le_top)
  rwa [show u = a from (he.pullbackSection φ.left hA.isQuasicoherent _ le_rfl).1 (by
    dsimp only
    rw [res_self, hu, hae])]

/-- The scalars act on a section of the inverse image of a line bundle with the weight `k`. -/
def HasWeight (s : Γ((Scheme.Modules.pullback φ.left).obj A, ⊤)) (k : ℤ) : Prop :=
  ∀ {W : X.left.Opens} {e : Γ(A, W)} {u : Γ((part Y).left, φ.left ⁻¹ᵁ W)}, IsGenerator A e →
    u • pullbackSectionHom φ.left A le_rfl e =
      ((Scheme.Modules.pullback φ.left).obj A).res le_top s → IsWeight u k

variable [Finite σ] [LocallyOfFiniteType X.hom] [IsIntegral X.left]

section Weight

variable (hφ : Function.Surjective (AnalyticPoints.map φ))
  (hc : ∀ (p : analyticPoints (part Y)) v (c : ℂ), c ≠ 0 → IsAt p v →
    ∃ p', IsAt p' (c • v) ∧ AnalyticPoints.map φ p' = AnalyticPoints.map φ p)

include hφ hc

/-- **A generator has a weight.**  It is that of its coefficient for any local generator. -/
theorem exists_hasWeight (hA : A.IsInvertible) (hs : IsGenerator _ s) : ∃ k, HasWeight s k ∧
    ∀ (W : X.left.Opens) (e : Γ(A, W)) (u : Γ((part Y).left, φ.left ⁻¹ᵁ W)) (l : ℤ),
      (W : Set X.left).Nonempty → IsGenerator A e → u • pullbackSectionHom φ.left A le_rfl e =
        ((Scheme.Modules.pullback φ.left).obj A).res le_top s → IsWeight u l → l = k := by
  have h1 {W W₀ : X.left.Opens} {e : Γ(A, W)} {u : Γ((part Y).left, φ.left ⁻¹ᵁ W)} {e₀ : Γ(A, W₀)}
      {u₀ : Γ((part Y).left, φ.left ⁻¹ᵁ W₀)} {k l : ℤ} (hW : (W : Set X.left).Nonempty)
      (hW₀ : (W₀ : Set X.left).Nonempty) (he : IsGenerator A e) (he₀ : IsGenerator A e₀)
      (hu : u • pullbackSectionHom φ.left A le_rfl e =
        ((Scheme.Modules.pullback φ.left).obj A).res le_top s)
      (hu₀ : u₀ • pullbackSectionHom φ.left A le_rfl e₀ =
        ((Scheme.Modules.pullback φ.left).obj A).res le_top s) (hk : IsWeight u k)
      (hl : IsWeight u₀ l) : l = k := by
    obtain ⟨x, hx⟩ := exists_mem_pointsIn (U := W ⊓ W₀)
      (nonempty_preirreducible_inter W.2 W₀.2 hW hW₀)
    obtain ⟨p, rfl⟩ := hφ x
    obtain ⟨v, hv⟩ := exists_isAt p
    obtain ⟨p', hv', hp'⟩ := hc p v 2 two_ne_zero hv
    obtain ⟨t, ht, h⟩ := exists_ratio hA he hu he₀ hu₀ hx
    have hpW : p ∈ pointsIn (φ.left ⁻¹ᵁ W) :=
      AnalyticPoints.map_mem_pointsIn.1 (pointsIn_mono inf_le_left hx)
    have hpW₀ : p ∈ pointsIn (φ.left ⁻¹ᵁ W₀) :=
      AnalyticPoints.map_mem_pointsIn.1 (pointsIn_mono inf_le_right hx)
    rw [← hp'] at hx
    have h2 := hk p p' v 2 two_ne_zero hv hv' hpW
      (AnalyticPoints.map_mem_pointsIn.1 (pointsIn_mono inf_le_left hx))
    have h3 := hl p p' v 2 two_ne_zero hv hv' hpW₀
      (AnalyticPoints.map_mem_pointsIn.1 (pointsIn_mono inf_le_right hx))
    rw [h p rfl, h p' hp', h2, mul_left_comm] at h3
    have h4 : t * evalOrZero u p ≠ 0 := mul_ne_zero ht (by
      rw [evalOrZero_of_mem _ hpW]
      exact ((isUnit_coefficient hA hs he hu).map (evalHom p hpW)).ne_zero)
    have h5 := congrArg norm (mul_right_cancel₀ h4 h3)
    rw [norm_zpow, norm_zpow, Complex.norm_ofNat] at h5
    exact (zpow_right_injective₀ two_pos (by norm_num) h5).symm
  have h2 {W : X.left.Opens} {e : Γ(A, W)} {u : Γ((part Y).left, φ.left ⁻¹ᵁ W)}
      (hW : (W : Set X.left).Nonempty) (he : IsGenerator A e)
      (hu : u • pullbackSectionHom φ.left A le_rfl e =
        ((Scheme.Modules.pullback φ.left).obj A).res le_top s) : ∃ k, IsWeight u k := by
    obtain ⟨x, hx⟩ := exists_mem_pointsIn hW
    obtain ⟨p, rfl⟩ := hφ x
    refine exists_isWeight ⟨_, mem_pointsIn_iff.1 (AnalyticPoints.map_mem_pointsIn.1 hx)⟩
      (fun p v c h0 hp hv => ?_) (isUnit_coefficient hA hs he hu)
    obtain ⟨p', hv', hp'⟩ := hc p v c h0 hv
    exact ⟨p', AnalyticPoints.map_mem_pointsIn.1 (hp' ▸ AnalyticPoints.map_mem_pointsIn.2 hp), hv'⟩
  obtain ⟨W₁, hW₁, e₁, he₁⟩ := hA.exists_isGenerator (genericPoint X.left)
  obtain ⟨u₁, -, hu₁⟩ := (he₁.pullbackSection φ.left hA.isQuasicoherent).exists_isUnit_smul
    (hs.res le_top)
  obtain ⟨k, hk⟩ := h2 ⟨_, hW₁⟩ he₁ hu₁
  refine ⟨k, fun {W e u} he hu p p' v c h0 hv hv' hp hp' => ?_, fun W e u l hW he hu hl =>
    h1 ⟨_, hW₁⟩ hW he₁ he hu₁ hu hk hl⟩
  have hW : (W : Set X.left).Nonempty :=
    ⟨_, mem_pointsIn_iff.1 (AnalyticPoints.map_mem_pointsIn.2 hp)⟩
  obtain ⟨l, hl⟩ := h2 hW he hu
  rw [← h1 ⟨_, hW₁⟩ hW he₁ he hu₁ hu hk hl]
  exact hl p p' v c h0 hv hv' hp hp'

/-- The weight of a tensor product. -/
theorem exists_hasWeight_tensorObj (hA : A.IsInvertible) {B : X.left.Modules} (hB : B.IsInvertible)
    (hs : IsGenerator _ s) {t : Γ((Scheme.Modules.pullback φ.left).obj B, ⊤)}
    (ht : IsGenerator _ t) {k l : ℤ} (hk : HasWeight s k) (hl : HasWeight t l) :
    ∃ r : Γ((Scheme.Modules.pullback φ.left).obj (Scheme.Modules.tensorObj A B), ⊤),
      IsGenerator _ r ∧ HasWeight r (k + l) := by
  have := hA.isVectorBundle.isIso_tensorPullback φ.left hB.isVectorBundle
  have hr := isGenerator_app (inv (tensorPullback φ.left A B)) (hs.tmul ht)
  obtain ⟨m, hm, hm'⟩ := exists_hasWeight hφ hc (hA.tensorObj hB) hr
  obtain ⟨W₁, hW₁, e, he⟩ := hA.exists_isGenerator (genericPoint X.left)
  obtain ⟨W₂, hW₂, f, hf⟩ := hB.exists_isGenerator (genericPoint X.left)
  replace he := he.res (inf_le_left : W₁ ⊓ W₂ ≤ W₁)
  replace hf := hf.res (inf_le_right : W₁ ⊓ W₂ ≤ W₂)
  obtain ⟨u, -, hu⟩ := (he.pullbackSection φ.left hA.isQuasicoherent).exists_isUnit_smul
    (hs.res le_top)
  obtain ⟨u', -, hu'⟩ := (hf.pullbackSection φ.left hB.isQuasicoherent).exists_isUnit_smul
    (ht.res le_top)
  rw [hm' (W₁ ⊓ W₂) _ (u * u') (k + l) ⟨_, hW₁, hW₂⟩ (he.tmul hf) ?_ ((hk he hu).mul (hl hf hu'))]
  · exact ⟨_, hr, hm⟩
  have h (M : X.left.Modules) (x : Γ(M, W₁ ⊓ W₂)) : pullbackSectionHom φ.left M le_rfl x =
      pullbackSec φ.left M (W₁ ⊓ W₂) x := res_self _
  have h1 := tensorPullback_app_tmul φ.left A B (W₁ ⊓ W₂) (A.res inf_le_left e)
    (B.res inf_le_right f)
  rw [← h, ← h, ← h] at h1
  have h2 := congrArg ((inv (tensorPullback φ.left A B)).app (φ.left ⁻¹ᵁ (W₁ ⊓ W₂))) h1
  have h3 := res_tmul (le_top : φ.left ⁻¹ᵁ (W₁ ⊓ W₂) ≤ ⊤) s t
  change Scheme.Modules.res _ _ _ = tmul (Scheme.Modules.res _ _ _) (Scheme.Modules.res _ _ _) at h3
  rw [← hu, ← hu', smul_tmul_left, tmul_smul_right, smul_smul] at h3
  rw [res_app, h3, Hom.app_smul, ← h2]
  exact congrArg _ (congr(Hom.app $(IsIso.hom_inv_id (tensorPullback φ.left A B)) _ _)).symm

/-- A trivial line bundle has a generator of the opposite weight. -/
theorem exists_hasWeight_neg (hA : A.IsInvertible) {e : Γ(A, ⊤)} (he : IsGenerator A e)
    (hs : IsGenerator _ s) {k : ℤ} (hk : HasWeight s k) :
    ∃ t : Γ((Scheme.Modules.pullback φ.left).obj A, ⊤), IsGenerator _ t ∧ HasWeight t (-k) := by
  obtain ⟨u, hu, hue⟩ := (he.pullbackSection φ.left hA.isQuasicoherent).exists_isUnit_smul
    (hs.res le_top)
  have ht := (he.pullbackSection φ.left hA.isQuasicoherent).smul hu.unit⁻¹.isUnit
  obtain ⟨m, hm, hm'⟩ := exists_hasWeight hφ hc hA ht
  rw [← hm' ⊤ e _ (-k) ⟨genericPoint X.left, trivial⟩ he (res_self _).symm
    fun p p' v c h0 hv hv' hp hp' => ?_] at hm
  · exact ⟨_, ht, hm⟩
  have h1 {q : analyticPoints (part Y)} (hq : q ∈ pointsIn (φ.left ⁻¹ᵁ (⊤ : X.left.Opens))) :
      evalOrZero (hu.unit⁻¹ : Γ((part Y).left, φ.left ⁻¹ᵁ (⊤ : X.left.Opens))ˣ).1 q =
        (evalOrZero u q)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← evalOrZero_mul _ _ hq, hu.val_inv_mul, evalOrZero_of_mem _ hq, map_one]
  rw [h1 hp, h1 hp', hk he hue p p' v c h0 hv hv' hp hp', mul_inv, zpow_neg]

end Weight

/-- **The line bundles on a normal variety** that is covered by an open part of a vector space form
a cyclic group, if multiples have the same image and invertible functions of weight zero are
constant on the general fibres. -/
theorem isCyclic_lineClass (hX : ∀ x, IsIntegrallyClosed (X.left.presheaf.stalk x))
    (φ : part Y ⟶ X) (hφ : Function.Surjective (AnalyticPoints.map φ))
    (hc : ∀ (p : analyticPoints (part Y)) v (c : ℂ), c ≠ 0 → IsAt p v →
      ∃ p', IsAt p' (c • v) ∧ AnalyticPoints.map φ p' = AnalyticPoints.map φ p)
    {X₀ : X.left.Opens} (hX₀ : (X₀ : Set X.left).Nonempty)
    (hu : ∀ {W : X.left.Opens}, IsAffineOpen W → ∀ {u : Γ((part Y).left, φ.left ⁻¹ᵁ W)}, IsUnit u →
      (∀ (p p' : analyticPoints (part Y)) v (c : ℂ), c ≠ 0 → IsAt p v → IsAt p' (c • v) →
        p ∈ pointsIn (φ.left ⁻¹ᵁ W) → p' ∈ pointsIn (φ.left ⁻¹ᵁ W) →
          evalOrZero u p' = evalOrZero u p) →
        ∀ p p', AnalyticPoints.map φ p = AnalyticPoints.map φ p' →
          AnalyticPoints.map φ p ∈ pointsIn (W ⊓ X₀) → evalOrZero u p = evalOrZero u p') :
    IsCyclic X.left.LineClass := by
  let M (c : X.left.LineClass) (k : ℤ) : Prop := ∃ (A : X.left.Modules) (hA : A.IsInvertible)
    (s : Γ((Scheme.Modules.pullback φ.left).obj A, ⊤)), IsGenerator _ s ∧ HasWeight s k ∧
      Scheme.LineClass.mk A hA = c
  have hex (c : X.left.LineClass) : ∃ k, M c k := by
    obtain ⟨A, hA, rfl⟩ := Scheme.LineClass.mk_surjective c
    obtain ⟨s, hs⟩ := exists_isGenerator_of_factorial Y.ι (hA.pullback φ.left)
    obtain ⟨k, hk, -⟩ := exists_hasWeight hφ hc hA hs
    exact ⟨k, A, hA, s, hs, hk, rfl⟩
  have hmul {c d : X.left.LineClass} {k l : ℤ} (hk : M c k) (hl : M d l) : M (c * d) (k + l) := by
    obtain ⟨A, hA, s, hs, hsk, rfl⟩ := hk
    obtain ⟨B, hB, t, ht, htl, rfl⟩ := hl
    obtain ⟨r, hr, hrkl⟩ := exists_hasWeight_tensorObj hφ hc hA hB hs ht hsk htl
    exact ⟨_, hA.tensorObj hB, r, hr, hrkl, rfl⟩
  have hneg {k : ℤ} (hk : M 1 k) : M 1 (-k) := by
    obtain ⟨A, hA, s, hs, hsk, h1⟩ := hk
    obtain ⟨i⟩ := Scheme.LineClass.mk_eq_one_iff.1 h1
    let j : structureModule X.left ⟶ A := i.inv
    have : IsIso j := Iso.isIso_inv i
    obtain ⟨t, ht, htk⟩ := exists_hasWeight_neg hφ hc hA (isGenerator_app j (isGenerator_one ⊤))
      hs hsk
    exact ⟨A, hA, t, ht, htk, h1⟩
  -- a line bundle with a generator of weight zero is trivial
  have h0 {c : X.left.LineClass} (h : M c 0) : c = 1 := by
    obtain ⟨A, hA, s, hs, hk, rfl⟩ := h
    obtain ⟨x, hx⟩ := exists_mem_pointsIn hX₀
    have : Nonempty Y.toScheme := ⟨basePoint (hφ x).choose⟩
    have : IsIntegral (part Y).left := show IsIntegral Y.toScheme from
      isIntegral_of_isOpenImmersion Y.ι
    have := locallyOfFiniteType_part Y
    obtain ⟨e, he⟩ := exists_isGenerator φ hX hφ hA hX₀ hs fun hW _ he _ hg =>
      hu hW (isUnit_coefficient hA hs he hg) fun p p' v c h0 hv hv' hp hp' => by
        rw [hk he hg p p' v c h0 hv hv' hp hp', zpow_zero, one_mul]
    exact Scheme.LineClass.mk_eq_one_iff.2 ⟨he.exists_iso_unit.choose⟩
  let H : Subgroup (X.left.LineClass × Multiplicative ℤ) :=
    { carrier := {x | M x.1 x.2.toAdd}
      mul_mem' := hmul
      one_mem' := by
        obtain ⟨k, hk⟩ := hex 1
        have := hmul hk (hneg hk)
        rwa [mul_one, add_neg_cancel] at this
      inv_mem' := fun {x} hx => by
        obtain ⟨l, hl⟩ := hex x.1⁻¹
        have h1 := hmul hx hl
        rw [mul_inv_cancel] at h1
        have h2 := hmul hl (hneg h1)
        rwa [mul_one, neg_add_rev, add_neg_cancel_left] at h2 }
  have h1 : Function.Injective ((MonoidHom.snd _ _).comp H.subtype) := by
    refine (injective_iff_map_eq_one _).2 fun ⟨⟨c, k⟩, hk⟩ h => ?_
    obtain rfl : k = 1 := h
    exact Subtype.ext (Prod.ext (h0 hk) rfl)
  have h2 : Function.Surjective ((MonoidHom.fst _ _).comp H.subtype) := fun c => by
    obtain ⟨k, hk⟩ := hex c
    exact ⟨⟨(c, .ofAdd k), hk⟩, rfl⟩
  have := isCyclic_of_injective _ h1
  exact isCyclic_of_surjective _ h2

end TwistedPicard
