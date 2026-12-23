import Canon.ClassicalLanglands.GraphsComplement
import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve
import Canon.Lemmas.MainEquivalence.Isogeny.IntegralLifting

/-!
# Functions extend over the graphs of points of a surface

On the product of two lines the graph of a point over an algebra is given by a regular sequence of
two functions, so functions extend uniquely over it, whatever the algebra.  Off the graphs of
finitely many points the product is therefore its own normalisation.

## Main definitions

* `LanglandsStatement.SurfaceBundles.IsNormalMap f`: the target is its own normalisation in the
  source.
* `LanglandsStatement.SurfaceBundles.surface`: the product of two projective lines.

## Main results

* `LanglandsStatement.SurfaceBundles.isNormalMap_surface`
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MonoidalCategory
  CartesianMonoidalCategory ClassicalLanglands

universe u v w

namespace LanglandsStatement.SurfaceBundles

variable {X Y Z : Scheme.{u}}

/-- A quasi-compact and quasi-separated map whose target is its own normalisation in the source. -/
structure IsNormalMap (f : X ⟶ Y) : Prop where
  quasiCompact : QuasiCompact f
  quasiSeparated : QuasiSeparated f
  isIso : IsIso f.fromNormalization

theorem IsNormalMap.of_isIso (f : X ⟶ Y) [IsIso f] : IsNormalMap f :=
  ⟨inferInstance, inferInstance, by
    have := f.toNormalization_fromNormalization
    exact IsIso.of_isIso_fac_left this⟩

theorem IsNormalMap.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsNormalMap f) (hg : IsNormalMap g) :
    IsNormalMap (f ≫ g) := by
  obtain ⟨_, _, _⟩ := hf
  obtain ⟨_, _, _⟩ := hg
  refine ⟨inferInstance, inferInstance, ?_⟩
  obtain ⟨l, ⟨h₁, h₂⟩, -⟩ := existsUnique_lift_of_isIso_fromNormalization f
    (f ≫ g).fromNormalization (t := (f ≫ g).toNormalization) (s := g)
    (f ≫ g).toNormalization_fromNormalization
  obtain ⟨m, ⟨h₃, h₄⟩, -⟩ := existsUnique_lift_of_isIso_fromNormalization g
    (f ≫ g).fromNormalization (t := l) (s := 𝟙 Z) (by rw [h₂, Category.comp_id])
  refine ⟨m, Scheme.Hom.normalization.hom_ext (f ≫ g) _ _ (f ≫ g).fromNormalization ?_ ?_
    (Category.id_comp _), h₄⟩
  · rw [Scheme.Hom.toNormalization_fromNormalization_assoc, Category.assoc, h₃, h₁,
      Category.comp_id]
  · rw [Category.assoc, h₄, Category.comp_id]

theorem IsNormalMap.pullback_snd {f : X ⟶ Y} (hf : IsNormalMap f) (g : Z ⟶ Y) [Smooth g] :
    IsNormalMap (pullback.snd f g) := by
  obtain ⟨_, _, _⟩ := hf
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [← f.normalizationPullback_snd g]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The property can be checked on an open cover of the target. -/
theorem IsNormalMap.of_cover {f : X ⟶ Y} (h : ∀ y : Y, ∃ (Z : Scheme.{u}) (g : Z ⟶ Y),
    IsOpenImmersion g ∧ y ∈ Set.range g ∧ IsNormalMap (pullback.snd f g)) : IsNormalMap f := by
  choose Z g hg hy hn using h
  let 𝒰 : Y.OpenCover := .mkOfCovers Y Z g (fun y => ⟨y, hy y⟩) hg
  have h₁ : QuasiCompact f :=
    (IsZariskiLocalAtTarget.iff_of_openCover (P := @QuasiCompact) 𝒰).2
      fun i => (hn i).quasiCompact
  have h₂ : QuasiSeparated f :=
    (IsZariskiLocalAtTarget.iff_of_openCover (P := @QuasiSeparated) 𝒰).2
      fun i => (hn i).quasiSeparated
  refine ⟨h₁, h₂, (IsZariskiLocalAtTarget.iff_of_openCover (P := .isomorphisms _) 𝒰).2 fun i => ?_⟩
  have := hg i
  have := (hn i).isIso
  exact IsIso.of_isIso_fac_left (f.normalizationPullback_snd (g i))

theorem IsNormalMap.opens_inf {U V : Y.Opens} (hU : IsNormalMap U.ι) (hV : IsNormalMap V.ι) :
    IsNormalMap (U ⊓ V).ι := by
  have h := (hV.pullback_snd U.ι).comp hU
  have e : Set.range (U ⊓ V).ι = Set.range (pullback.snd V.ι U.ι ≫ U.ι) := by
    rw [← pullback.condition, Scheme.Pullback.range_fst_comp]
    simp [Set.inter_comm]
  rw [← IsOpenImmersion.isoOfRangeEq_hom_fac (U ⊓ V).ι (pullback.snd V.ι U.ι ≫ U.ι) e]
  exact (IsNormalMap.of_isIso _).comp h

/-- Restriction of functions. -/
abbrev res {U V : Y.Opens} (h : U ≤ V) : Γ(Y, V) →+* Γ(Y, U) := (Y.presheaf.map (homOfLE h).op).hom

theorem res_res {U V W : Y.Opens} (h : U ≤ V) (h' : V ≤ W) (a : Γ(Y, W)) :
    res h (res h' a) = res (h.trans h') a := by
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Y.presheaf.map_comp]
  rfl

/-- Functions extend uniquely from the union of two basic open sets of an affine scheme if their
equations form a regular sequence. -/
theorem bijective_res [IsAffine Y] {s t : Γ(Y, ⊤)} (hs : ∀ a, s * a = 0 → a = 0)
    (ht : ∀ a, t * a = 0 → a = 0) (h : ∀ a b, t * a = s * b → ∃ c, a = s * c) {W : Y.Opens}
    (hW : W = Y.basicOpen s ⊔ Y.basicOpen t) : Function.Bijective (res (le_top : W ≤ ⊤)) := by
  have hL (f : Γ(Y, ⊤)) := (isAffineOpen_top Y).isLocalization_basicOpen f
  have hsW : Y.basicOpen s ≤ W := hW ▸ le_sup_left
  have htW : Y.basicOpen t ≤ W := hW ▸ le_sup_right
  have hpow {f : Γ(Y, ⊤)} (hf : ∀ a, f * a = 0 → a = 0) (n : ℕ) (a) (ha : f ^ n * a = 0) :
      a = 0 := by
    induction n with
    | zero => simpa using ha
    | succ n ih => exact ih (hf _ (by rw [← ha]; ring))
  have hinj {f : Γ(Y, ⊤)} (hf : ∀ a, f * a = 0 → a = 0) (a : Γ(Y, ⊤))
      (ha : res (le_top : Y.basicOpen f ≤ ⊤) a = 0) : a = 0 := by
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := Γ(Y, Y.basicOpen f)) f
      (a := a) (b := 0) (ha.trans (map_zero _).symm)
    exact hpow hf n a (by rw [hn, mul_zero])
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => hinj hs a ?_, fun σ => ?_⟩
  · rw [← res_res hsW le_top, ha, map_zero]
  · obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (R := Γ(Y, ⊤)) s (res hsW σ)
    obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj (R := Γ(Y, ⊤)) t (res htW σ)
    replace ha : res hsW σ * res le_top s ^ n = res le_top a := ha
    replace hb : res htW σ * res le_top t ^ m = res le_top b := hb
    have hst : Y.basicOpen (s * t) = Y.basicOpen s ⊓ Y.basicOpen t := Y.basicOpen_mul s t
    have h₁ : Y.basicOpen (s * t) ≤ Y.basicOpen s := hst ▸ inf_le_left
    have h₂ : Y.basicOpen (s * t) ≤ Y.basicOpen t := hst ▸ inf_le_right
    have hab : t ^ m * a = s ^ n * b := by
      rw [← sub_eq_zero]
      refine hinj (f := s * t) (fun a ha => ht _ (hs _ (by rw [← ha]; ring))) _ ?_
      have ha' := congrArg (res h₁) ha
      have hb' := congrArg (res h₂) hb
      simp only [map_mul, map_pow, res_res] at ha' hb'
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, ← ha', ← hb']
      ring
    have hdvd : ∀ (n : ℕ) (a b), t ^ m * a = s ^ n * b → ∃ c, a = s ^ n * c := by
      intro n
      induction n with
      | zero => exact fun a b _ => ⟨a, by simp⟩
      | succ n ih =>
        intro a b hab
        have key : ∀ (m : ℕ) (a b), t ^ m * a = s * b → ∃ c, a = s * c := by
          intro m
          induction m with
          | zero => exact fun a b e => ⟨b, by simpa using e⟩
          | succ m ih =>
            intro a b e
            obtain ⟨c, hc⟩ := h (t ^ m * a) b (by rw [← e]; ring)
            exact ih _ _ hc
        obtain ⟨c, rfl⟩ := key m a (s ^ n * b) (by rw [hab]; ring)
        obtain ⟨d, rfl⟩ :=
          ih c b (sub_eq_zero.1 (hs _ (by rw [mul_sub, ← sub_eq_zero.2 hab]; ring)))
        exact ⟨d, by ring⟩
    obtain ⟨c, rfl⟩ := hdvd n a b hab
    have hc : b = t ^ m * c := by
      refine (sub_eq_zero.1 (hpow hs n _ ?_))
      rw [mul_sub, ← hab]
      ring
    subst hc
    have hu {f : Γ(Y, ⊤)} : IsUnit (res (le_top : Y.basicOpen f ≤ ⊤) f) :=
      IsLocalization.Away.algebraMap_isUnit (S := Γ(Y, Y.basicOpen f)) f
    refine ⟨c, Y.sheaf.eq_of_locally_eq₂ (homOfLE hsW) (homOfLE htW) hW.le _ _ ?_ ?_⟩
    · change res hsW (res le_top c) = res hsW σ
      rw [res_res]
      refine (hu.pow n).mul_right_cancel ?_
      rw [ha, map_mul, map_pow, mul_comm]
    · change res htW (res le_top c) = res htW σ
      rw [res_res]
      refine (hu.pow m).mul_right_cancel ?_
      rw [hb, map_mul, map_pow, mul_comm]

/-- The union of two basic open sets whose equations form a regular sequence. -/
theorem isNormalMap_ι [IsAffine Y] {s t : Γ(Y, ⊤)} (hs : ∀ a, s * a = 0 → a = 0)
    (ht : ∀ a, t * a = 0 → a = 0) (h : ∀ a b, t * a = s * b → ∃ c, a = s * c) {U : Y.Opens}
    (hU : U = Y.basicOpen s ⊔ Y.basicOpen t) : IsNormalMap U.ι := by
  have hc : IsCompact (U : Set Y) := by
    rw [hU]
    exact ((isAffineOpen_top Y).basicOpen s).isCompact.union
      ((isAffineOpen_top Y).basicOpen t).isCompact
  have := isCompact_iff_compactSpace.1 hc
  have : QuasiCompact U.ι := (quasiCompact_iff_compactSpace _).2 this
  refine ⟨this, inferInstance, isIso_fromNormalization_of_isAffine U.ι ?_⟩
  let := U.ι.appTop.hom.toAlgebra
  have hb : Function.Bijective (algebraMap Γ(Y, ⊤) Γ(U, ⊤)) :=
    bijective_res hs ht h (U.ι_image_top.trans hU)
  exact isIntegrallyClosedIn_iff.2 ⟨hb.1, fun {x} _ => hb.2 x⟩

section Square

variable {C : Type w} [Category.{v} C] [HasPullbacks C] {A B D L M N S T : C} {p : A ⟶ B}
  {l : L ⟶ B} {t : T ⟶ B} {n : N ⟶ B} {c : A ⟶ L} {a : N ⟶ T} {q : M ⟶ A} {π : M ⟶ N}

/-- A section of a fibre product in a chart. -/
theorem isPullback_lift [Mono c] (h : IsPullback q π p n) (hw : (q ≫ c) ≫ l = (π ≫ a) ≫ t)
    {σ : D ⟶ N} {d : D ⟶ S} {g : S ⟶ T} (hD : IsPullback σ d a g) {x : S ⟶ L}
    (hx : x ≫ l = g ≫ t) {τ : D ⟶ M} (e₁ : τ ≫ π = σ) (e₂ : τ ≫ q ≫ c = d ≫ x) :
    IsPullback τ d (pullback.lift (q ≫ c) (π ≫ a) hw) (pullback.lift x g hx) := by
  refine ⟨⟨pullback.hom_ext ?_ ?_⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => hD.lift (s.fst ≫ π) s.snd ?_) (fun s => h.hom_ext ?_ ?_) (fun s => hD.lift_snd _ _ _)
    fun s m h₁ h₂ => hD.hom_ext ?_ ?_⟩⟩
  · simp only [Category.assoc, pullback.lift_fst, e₂]
  · simp only [Category.assoc, pullback.lift_snd, reassoc_of% e₁, hD.w]
  · simpa only [Category.assoc, pullback.lift_snd] using
      congrArg (· ≫ pullback.snd l t) s.condition
  · have := congrArg (· ≫ pullback.fst l t) s.condition
    simp only [Category.assoc, pullback.lift_fst] at this
    rw [← cancel_mono c]
    simp only [Category.assoc, e₂, hD.lift_snd_assoc, this]
  · simp only [Category.assoc, e₁, hD.lift_fst]
  · rw [hD.lift_fst, ← e₁, reassoc_of% h₁]
  · rw [hD.lift_snd, h₂]

end Square

open Polynomial

/-- The affine line over an algebra. -/
theorem isPullback_polynomial {k R : Type u} [CommRing k] [CommRing R] (φ : k →+* R) :
    IsPullback (Spec.map (CommRingCat.ofHom (mapRingHom φ)))
      (Spec.map (CommRingCat.ofHom (C : R →+* R[X])))
      (Spec.map (CommRingCat.ofHom (C : k →+* k[X]))) (Spec.map (CommRingCat.ofHom φ)) := by
  let := φ.toAlgebra
  let := Polynomial.algebra k R
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout k k[X] R R[X])

/-- The affine line over an open part of `T` is an open part of `L × T`. -/
theorem isOpenImmersion_lift {k R : Type u} [CommRing k] [CommRing R] (φ : k →+* R)
    {L T : Scheme.{u}} {l : L ⟶ Spec (CommRingCat.of k)} {t : T ⟶ Spec (CommRingCat.of k)}
    {c : Spec (CommRingCat.of k[X]) ⟶ L} [IsOpenImmersion c]
    (hc : c ≫ l = Spec.map (CommRingCat.ofHom C)) {a : Spec (CommRingCat.of R) ⟶ T}
    [IsOpenImmersion a] (ha : a ≫ t = Spec.map (CommRingCat.ofHom φ)) (hw) :
    IsOpenImmersion (pullback.lift (f := l) (g := t)
      (Spec.map (CommRingCat.ofHom (mapRingHom φ)) ≫ c) (Spec.map (CommRingCat.ofHom C) ≫ a)
      hw) := by
  have e : pullback.lift (f := l) (g := t)
      (Spec.map (CommRingCat.ofHom (mapRingHom φ)) ≫ c) (Spec.map (CommRingCat.ofHom C) ≫ a) hw =
      (isPullback_polynomial φ).isoPullback.hom ≫ pullback.map _ _ l t c a (𝟙 _)
        (by rw [hc, Category.comp_id]) (by rw [ha, Category.comp_id]) := by
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pullback.lift_fst, IsPullback.isoPullback_hom_fst_assoc]
    · simp only [Category.assoc, pullback.lift_snd, IsPullback.isoPullback_hom_snd_assoc]
  rw [e]
  infer_instance

/-- The value of a polynomial in two variables at a point. -/
noncomputable abbrev valueAt {R : Type u} [CommRing R] (a b : R) : R[X][X] →+* R :=
  (evalRingHom b).comp (evalRingHom (C a))

/-- The graph of a point of a product of two lines is a section of an affine plane near each of its
points. -/
theorem exists_chart {k : Type u} [CommRing k] {L₁ L₂ S : Over (Spec (CommRingCat.of k))}
    (x : S ⟶ L₁ ⊗ L₂) (s : S.left) {c₁ : Spec (CommRingCat.of k[X]) ⟶ L₁.left}
    {c₂ : Spec (CommRingCat.of k[X]) ⟶ L₂.left} [IsOpenImmersion c₁] [IsOpenImmersion c₂]
    (h₁ : c₁ ≫ L₁.hom = Spec.map (CommRingCat.ofHom C))
    (h₂ : c₂ ≫ L₂.hom = Spec.map (CommRingCat.ofHom C))
    (hs₁ : (x ≫ fst L₁ L₂).left s ∈ Set.range c₁) (hs₂ : (x ≫ snd L₁ L₂).left s ∈ Set.range c₂) :
    ∃ (R : Type u) (_ : CommRing R) (a b : R)
      (ψ : Spec (CommRingCat.of R[X][X]) ⟶ ((L₁ ⊗ L₂) ⊗ S).left), IsOpenImmersion ψ ∧
        (lift x (𝟙 S)).left s ∈ Set.range ψ ∧
        Set.range (Spec.map (CommRingCat.ofHom (valueAt a b))) =
          ψ ⁻¹' Set.range (lift x (𝟙 S)).left := by
  set x₁ := x ≫ fst L₁ L₂ with hx₁
  set x₂ := x ≫ snd L₁ L₂ with hx₂
  obtain ⟨W, hW, hsW, hWc⟩ := exists_isAffineOpen_mem_and_subset
    (U := x₁.left ⁻¹ᵁ c₁.opensRange ⊓ x₂.left ⁻¹ᵁ c₂.opensRange) (x := s) ⟨hs₁, hs₂⟩
  let R : Type u := Γ(S.left, W)
  let i : Spec (CommRingCat.of R) ⟶ S.left := hW.fromSpec
  have hi : Set.range i = W := hW.range_fromSpec
  let φ : k →+* R := (Spec.preimage (i ≫ S.hom)).hom
  have hφ : i ≫ S.hom = Spec.map (CommRingCat.ofHom φ) := (Spec.map_preimage _).symm
  let y₁ := IsOpenImmersion.lift c₁ (i ≫ x₁.left) (by
    rintro _ ⟨z, rfl⟩
    exact (hWc (hi.le ⟨z, rfl⟩)).1)
  let y₂ := IsOpenImmersion.lift c₂ (i ≫ x₂.left) (by
    rintro _ ⟨z, rfl⟩
    exact (hWc (hi.le ⟨z, rfl⟩)).2)
  have hy₁ : y₁ ≫ c₁ = i ≫ x₁.left := IsOpenImmersion.lift_fac _ _ _
  have hy₂ : y₂ ≫ c₂ = i ≫ x₂.left := IsOpenImmersion.lift_fac _ _ _
  have hv {L : Over (Spec (CommRingCat.of k))} {c : Spec (CommRingCat.of k[X]) ⟶ L.left}
      (h : c ≫ L.hom = Spec.map (CommRingCat.ofHom C)) {x : S ⟶ L}
      {y : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k[X])} (hy : y ≫ c = i ≫ x.left) :
      ∃ a : R, y = Spec.map (CommRingCat.ofHom (eval₂RingHom φ a)) := by
    refine ⟨(Spec.preimage y).hom X, ?_⟩
    have hC : (Spec.preimage y).hom.comp C = φ := by
      refine congrArg CommRingCat.Hom.hom (Spec.map_injective
        (a₁ := CommRingCat.ofHom C ≫ Spec.preimage y) (a₂ := CommRingCat.ofHom φ) ?_)
      rw [Spec.map_comp, Spec.map_preimage, ← h, reassoc_of% hy, Over.w, hφ]
    rw [← Spec.map_preimage y, Spec.preimage_map]
    congr 1
    refine CommRingCat.hom_ext (Polynomial.ringHom_ext (fun r => ?_) ?_)
    · exact (RingHom.congr_fun hC r).trans (by simp)
    · simp
  obtain ⟨a, ha⟩ := hv h₁ hy₁
  obtain ⟨b, hb⟩ := hv h₂ hy₂
  let q₂ := Spec.map (CommRingCat.ofHom (mapRingHom φ))
  let q₁ := Spec.map (CommRingCat.ofHom (mapRingHom ((C : R →+* R[X]).comp φ)))
  let π₂ := Spec.map (CommRingCat.ofHom (C : R →+* R[X]))
  let π₁ := Spec.map (CommRingCat.ofHom (C : R[X] →+* R[X][X]))
  have hw₂ : (q₂ ≫ c₂) ≫ L₂.hom = (π₂ ≫ i) ≫ S.hom := by
    rw [Category.assoc, h₂, Category.assoc, hφ, (isPullback_polynomial φ).w]
  let ψ₂ : Spec (CommRingCat.of R[X]) ⟶ (L₂ ⊗ S).left := pullback.lift (q₂ ≫ c₂) (π₂ ≫ i) hw₂
  have : IsOpenImmersion ψ₂ := isOpenImmersion_lift φ h₂ hφ hw₂
  have hψ₂ : ψ₂ ≫ (L₂ ⊗ S).hom = Spec.map (CommRingCat.ofHom ((C : R →+* R[X]).comp φ)) := by
    change pullback.lift _ _ hw₂ ≫ pullback.fst _ _ ≫ L₂.hom = _
    rw [pullback.lift_fst_assoc, Category.assoc, h₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      mapRingHom_comp_C]
  have hw₁ : (q₁ ≫ c₁) ≫ L₁.hom = (π₁ ≫ ψ₂) ≫ (L₂ ⊗ S).hom := by
    rw [Category.assoc, h₁, Category.assoc, hψ₂, (isPullback_polynomial _).w]
  let ψ₁ : Spec (CommRingCat.of R[X][X]) ⟶ (L₁ ⊗ L₂ ⊗ S).left :=
    pullback.lift (q₁ ≫ c₁) (π₁ ≫ ψ₂) hw₁
  have : IsOpenImmersion ψ₁ := isOpenImmersion_lift _ h₁ hψ₂ hw₁
  have hD₂ : IsPullback (Spec.map (CommRingCat.ofHom (evalRingHom b))) i ψ₂
      (lift x₂ (𝟙 S)).left := by
    refine isPullback_lift (isPullback_polynomial φ) hw₂
      (IsPullback.of_horiz_isIso ⟨by simp⟩ : IsPullback (𝟙 _) i i (𝟙 _))
      ((Over.w x₂).trans (Category.id_comp _).symm) ?_ ?_
    · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← Spec.map_id]
      congr 2
      exact RingHom.ext fun r => eval_C
    · rw [← hy₂, hb, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
      congr 3
      exact Polynomial.ringHom_ext (fun r => by simp) (by simp)
  have hD₁ : IsPullback (Spec.map (CommRingCat.ofHom (valueAt a b))) i ψ₁
      (lift x₁ (lift x₂ (𝟙 S))).left := by
    refine isPullback_lift (isPullback_polynomial _) hw₁ hD₂ ((Over.w x₁).trans (Over.w _).symm)
      ?_ ?_
    · rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      exact RingHom.ext fun r => by simp
    · rw [← hy₁, ha, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
      congr 3
      exact Polynomial.ringHom_ext (fun r => by simp) (by simp)
  have hx : lift x (𝟙 S) = lift x₁ (lift x₂ (𝟙 S)) ≫ (α_ L₁ L₂ S).inv := by
    rw [lift_lift_associator_inv, hx₁, hx₂, lift_comp_fst_snd]
  let m := (α_ L₁ L₂ S).inv.left
  have : IsIso m := inferInstanceAs (IsIso ((Over.forget _).map (α_ L₁ L₂ S).inv))
  have hD : IsPullback (Spec.map (CommRingCat.ofHom (valueAt a b))) i (ψ₁ ≫ m)
      (lift x (𝟙 S)).left :=
    hD₁.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso m) (by simp) (by simp) (by simp)
      ((congrArg CommaMorphism.left hx).symm.trans (Category.id_comp _).symm)
  obtain ⟨z, rfl⟩ : s ∈ Set.range i := hi.ge hsW
  refine ⟨R, inferInstance, a, b, ψ₁ ≫ m, inferInstance,
    ⟨Spec.map (CommRingCat.ofHom (valueAt a b)) z, ?_⟩, ?_⟩
  · rw [← Scheme.Hom.comp_apply, hD.w, Scheme.Hom.comp_apply]
  · rw [← Scheme.Pullback.range_fst, ← hD.isoPullback_hom_fst]
    exact hD.isoPullback.hom.surjective.range_comp (pullback.fst (ψ₁ ≫ m) (lift x (𝟙 S)).left)

/-- Functions extend uniquely over a section of the affine plane. -/
theorem isNormalMap_plane {R : Type u} [CommRing R] (a b : R)
    {U : (Spec (CommRingCat.of R[X][X])).Opens}
    (hU : (U : Set (Spec (CommRingCat.of R[X][X])))ᶜ =
      Set.range (Spec.map (CommRingCat.ofHom (valueAt a b)))) : IsNormalMap U.ι := by
  let B := CommRingCat.of R[X][X]
  let s : R[X][X] := X - C (C a)
  let t : R[X][X] := C (X - C b)
  let e : B ≃+* Γ(Spec B, ⊤) := (Scheme.ΓSpecIso B).symm.commRingCatIsoToRingEquiv
  have hs (p : R[X][X]) (hp : s * p = 0) : p = 0 :=
    ((monic_X_sub_C (C a)).isRegular.left.mul_left_eq_zero_iff).1 hp
  have ht (p : R[X][X]) (hp : t * p = 0) : p = 0 := by
    refine Polynomial.ext fun n => ?_
    have := congrArg (fun q => coeff q n) hp
    simp only [t, coeff_C_mul, coeff_zero] at this
    rw [coeff_zero]
    exact ((monic_X_sub_C b).isRegular.left.mul_left_eq_zero_iff).1 this
  have hst (p q : R[X][X]) (h : t * p = s * q) : ∃ c, p = s * c := by
    refine dvd_iff_isRoot.2 ?_
    have := congrArg (eval (C a)) h
    simp only [s, t, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul] at this
    exact ((monic_X_sub_C b).isRegular.left.mul_left_eq_zero_iff).1 this
  refine isNormalMap_ι (s := e s) (t := e t) (fun p hp => ?_) (fun p hp => ?_) (fun p q h => ?_) ?_
  · obtain ⟨p, rfl⟩ := e.surjective p
    rw [← map_mul, map_eq_zero_iff e e.injective] at hp
    rw [hs p hp, map_zero]
  · obtain ⟨p, rfl⟩ := e.surjective p
    rw [← map_mul, map_eq_zero_iff e e.injective] at hp
    rw [ht p hp, map_zero]
  · obtain ⟨p, rfl⟩ := e.surjective p
    obtain ⟨q, rfl⟩ := e.surjective q
    rw [← map_mul, ← map_mul] at h
    obtain ⟨c, rfl⟩ := hst p q (e.injective h)
    exact ⟨e c, map_mul e _ _⟩
  · have h₁ : (Spec B).basicOpen (e s) = PrimeSpectrum.basicOpen (R := B) s :=
      basicOpen_eq_of_affine (R := B) s
    have h₂ : (Spec B).basicOpen (e t) = PrimeSpectrum.basicOpen (R := B) t :=
      basicOpen_eq_of_affine (R := B) t
    have hv : Function.Surjective (valueAt a b) := fun r => ⟨C (C r), by simp⟩
    have hr : Set.range (Spec.map (CommRingCat.ofHom (valueAt a b))) =
        PrimeSpectrum.zeroLocus (RingHom.ker (valueAt a b) : Set R[X][X]) :=
      range_comap_of_surjective _ _ hv
    rw [h₁, h₂]
    refine Opens.ext (compl_injective ?_)
    rw [hU, hr]
    ext p
    change (∀ f ∈ RingHom.ker (valueAt a b), f ∈ p.asIdeal) ↔ ¬ (s ∉ p.asIdeal ∨ t ∉ p.asIdeal)
    rw [not_or, not_not, not_not]
    refine ⟨fun h => ⟨h s (by simp [s, RingHom.mem_ker]), h t (by simp [t, RingHom.mem_ker])⟩,
      fun ⟨h, h'⟩ f hf => ?_⟩
    obtain ⟨c, hc⟩ := X_sub_C_dvd_sub_C_eval (a := C a) (p := f)
    obtain ⟨d, hd⟩ := X_sub_C_dvd_sub_C_eval (a := b) (p := f.eval (C a))
    have hf' : (f.eval (C a)).eval b = 0 := hf
    rw [hf', map_zero, sub_zero] at hd
    rw [← sub_add_cancel f (C (f.eval (C a))), hc, hd, map_mul]
    exact p.asIdeal.add_mem (p.asIdeal.mul_mem_right _ h) (p.asIdeal.mul_mem_right _ h')

/-- Functions extend uniquely over the graph of a point of a product of two lines. -/
theorem isNormalMap_graph {k : Type u} [CommRing k] {L₁ L₂ S : Over (Spec (CommRingCat.of k))}
    (h₁ : ∀ y : L₁.left, ∃ c : Spec (CommRingCat.of k[X]) ⟶ L₁.left, IsOpenImmersion c ∧
      c ≫ L₁.hom = Spec.map (CommRingCat.ofHom C) ∧ y ∈ Set.range c)
    (h₂ : ∀ y : L₂.left, ∃ c : Spec (CommRingCat.of k[X]) ⟶ L₂.left, IsOpenImmersion c ∧
      c ≫ L₂.hom = Spec.map (CommRingCat.ofHom C) ∧ y ∈ Set.range c)
    (x : S ⟶ L₁ ⊗ L₂) {U : ((L₁ ⊗ L₂) ⊗ S).left.Opens}
    (hU : (U : Set ((L₁ ⊗ L₂) ⊗ S).left)ᶜ = Set.range (lift x (𝟙 S)).left) :
    IsNormalMap U.ι := by
  refine .of_cover fun y => ?_
  by_cases hy : y ∈ U
  · exact ⟨U, U.ι, inferInstance, ⟨⟨y, hy⟩, rfl⟩, .of_isIso _⟩
  obtain ⟨s, rfl⟩ := hU.le hy
  obtain ⟨c₁, _, hc₁, hs₁⟩ := h₁ ((x ≫ fst L₁ L₂).left s)
  obtain ⟨c₂, _, hc₂, hs₂⟩ := h₂ ((x ≫ snd L₁ L₂).left s)
  obtain ⟨R, _, a, b, ψ, hψ, hs, h⟩ := exists_chart x s hc₁ hc₂ hs₁ hs₂
  refine ⟨_, ψ, hψ, hs, ?_⟩
  have e : Set.range (pullback.snd U.ι ψ) = Set.range (ψ ⁻¹ᵁ U).ι := by
    rw [Scheme.Pullback.range_snd, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    rfl
  rw [← IsOpenImmersion.isoOfRangeEq_hom_fac (pullback.snd U.ι ψ) (ψ ⁻¹ᵁ U).ι e]
  refine (IsNormalMap.of_isIso _).comp (isNormalMap_plane a b ?_)
  rw [h, ← hU]
  rfl

/-- Functions extend uniquely over the graphs of finitely many points. -/
theorem isNormalMap_graphsComplement {k : Type u} [CommRing k]
    {L₁ L₂ S : Over (Spec (CommRingCat.of k))} [IsSeparated (L₁ ⊗ L₂).hom]
    (h₁ : ∀ y : L₁.left, ∃ c : Spec (CommRingCat.of k[X]) ⟶ L₁.left, IsOpenImmersion c ∧
      c ≫ L₁.hom = Spec.map (CommRingCat.ofHom C) ∧ y ∈ Set.range c)
    (h₂ : ∀ y : L₂.left, ∃ c : Spec (CommRingCat.of k[X]) ⟶ L₂.left, IsOpenImmersion c ∧
      c ≫ L₂.hom = Spec.map (CommRingCat.ofHom C) ∧ y ∈ Set.range c)
    {ι : Type v} [Fintype ι] (x : ι → (S ⟶ L₁ ⊗ L₂)) :
    IsNormalMap (graphsComplementι x).left := by
  let V (i : ι) : ((L₁ ⊗ L₂) ⊗ S).left.Opens := graphsComplementOpens fun _ : PUnit.{1} => x i
  have e : Finset.univ.inf V = graphsComplementOpens x := by
    refine le_antisymm (fun y hy => (mem_graphsComplementOpens x y).2 fun i => ?_)
      (Finset.le_inf fun i _ => graphsComplementOpens_le_comp (fun _ : PUnit.{1} => i) x)
    exact (mem_graphsComplementOpens _ y).1 (Finset.inf_le (f := V) (Finset.mem_univ i) hy) ⟨⟩
  change IsNormalMap (graphsComplementOpens x).ι
  rw [← e]
  refine Finset.inf_induction (p := fun U : ((L₁ ⊗ L₂) ⊗ S).left.Opens => IsNormalMap U.ι)
    (@IsNormalMap.of_isIso _ _ _ (Scheme.topIso _).isIso_hom) (fun U hU V hV => hU.opens_inf hV)
    fun i _ => isNormalMap_graph h₁ h₂ (x i) (Set.ext fun y => ?_)
  exact (not_congr (mem_graphsComplementOpens _ y)).trans
    (by rw [not_forall]; exact ⟨fun ⟨_, h⟩ => not_not.1 h, fun h => ⟨⟨⟩, not_not.2 h⟩⟩)

/-- The projective line is covered by affine lines. -/
theorem exists_line_mem (k : Type u) [CommRing k] (y : (projectiveLine k).left) :
    ∃ c : Spec (CommRingCat.of k[X]) ⟶ (projectiveLine k).left, IsOpenImmersion c ∧
      c ≫ (projectiveLine k).hom = Spec.map (CommRingCat.ofHom C) ∧ y ∈ Set.range c := by
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1
    ((projectiveLine.iSup_opensRange_chart k).ge (Opens.mem_top y))
  let e := (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toRingEquiv.toCommRingCatIso
  refine ⟨Spec.map e.hom ≫ projectiveLine.chart k i, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, projectiveLine.chart_hom, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (MvPolynomial.uniqueAlgEquiv k (Fin 1)).toAlgHom.comp_algebraMap
  · change y ∈ (Spec.map e.hom ≫ projectiveLine.chart k i).opensRange
    rwa [Scheme.Hom.opensRange_comp_of_isIso]

/-- The product of two projective lines over the rationals. -/
noncomputable abbrev surface : Over (Spec (CommRingCat.of ℚ)) := projectiveLine ℚ ⊗ projectiveLine ℚ

instance : IsSeparated surface.hom :=
  inferInstanceAs (IsSeparated (pullback.fst (projectiveLine ℚ).hom _ ≫ (projectiveLine ℚ).hom))

theorem isNormalMap_surface {R : CommAlgCat ℚ} {ι : Type} [Fintype ι]
    (x : ι → (testScheme R ⟶ surface)) : IsNormalMap (graphsComplementι x).left :=
  isNormalMap_graphsComplement (exists_line_mem ℚ) (exists_line_mem ℚ) x

end LanglandsStatement.SurfaceBundles
