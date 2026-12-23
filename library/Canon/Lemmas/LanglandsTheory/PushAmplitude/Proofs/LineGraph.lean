import Canon.Lemmas.AlgebraicGeometry.ProperInduction
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.LineProduct
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.GraphClosure
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Trading one affine coordinate for a projective line

Let `f` be a proper map of schemes over a ring and let a piece `U` of its source be quasi-finite
over affine space of dimension `r + 1` on the target `Y`.  The closure of the graph of the first
coordinate gives a proper modification of the source, unchanged over `U`, with a proper map to
`Y × ℙ¹` that carries `U` into the chart and makes it quasi-finite over affine space of dimension
`r` on `Y × ℙ¹`.

See more: Stacks Project, Tag 02O2.

## Main results

* `LanglandsTheory.exists_openChart_affineSpace`
* `LanglandsTheory.exists_lineGraph`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MvPolynomial

noncomputable section

namespace LanglandsTheory

variable {A : Type u} [CommRing A]

/-- A map to affine space of dimension `r + 1` over `Y` that is quasi-finite gives a map to
affine space of dimension `r` over the product of `Y` and a scheme with the affine line as an
open chart; it is again quasi-finite, and its base is the first coordinate. -/
theorem exists_openChart_affineSpace {U Y P : Scheme.{u}} (y : Y ⟶ Spec (.of A))
    (p : P ⟶ Spec (.of A)) (c : Spec (.of (MvPolynomial (Fin 1) A)) ⟶ P) [IsOpenImmersion c]
    (hc : c ≫ p = Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin 1) A))))
    {r : ℕ} (ψ : U ⟶ 𝔸(ULift.{u} (Fin (r + 1)); Y)) [LocallyQuasiFinite ψ] :
    ∃ (φ : U ⟶ Spec (.of (MvPolynomial (Fin 1) A)))
      (w : (ψ ≫ 𝔸(ULift.{u} (Fin (r + 1)); Y) ↘ Y) ≫ y = (φ ≫ c) ≫ p)
      (ψ' : U ⟶ 𝔸(ULift.{u} (Fin r); pullback y p)),
      LocallyQuasiFinite ψ' ∧
        ψ' ≫ 𝔸(ULift.{u} (Fin r); pullback y p) ↘ pullback y p =
          pullback.lift (ψ ≫ 𝔸(ULift.{u} (Fin (r + 1)); Y) ↘ Y) (φ ≫ c) w := by
  let base : U ⟶ Y := ψ ≫ 𝔸(ULift.{u} (Fin (r + 1)); Y) ↘ Y
  let x₀ : Γ(U, ⊤) := ψ.appTop (AffineSpace.coord Y ⟨0⟩)
  let a : CommRingCat.of A ⟶ Γ(U, ⊤) := (Scheme.ΓSpecIso (.of A)).inv ≫ (base ≫ y).appTop
  let e : CommRingCat.of (MvPolynomial (Fin 1) A) ⟶ Γ(U, ⊤) :=
    CommRingCat.ofHom (eval₂Hom a.hom fun _ => x₀)
  let φ : U ⟶ Spec (.of (MvPolynomial (Fin 1) A)) := U.toSpecΓ ≫ Spec.map e
  let s := Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin 1) A)))
  have hφ : φ ≫ s = base ≫ y := by
    have he : CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin 1) A)) ≫ e = a :=
      CommRingCat.hom_ext (RingHom.ext fun z => eval₂Hom_C _ _ z)
    refine ext_of_isAffine ((cancel_epi (Scheme.ΓSpecIso (.of A)).inv).1 ?_)
    rw [show φ ≫ s = U.toSpecΓ ≫ Spec.map a by
        simp only [φ, s, Category.assoc, ← Spec.map_comp, he], ΓSpecIso_inv_comp_toSpecΓ_appTop]
  have w : base ≫ y = (φ ≫ c) ≫ p :=
    (hφ.symm.trans (congrArg (φ ≫ ·) hc.symm)).trans (Category.assoc _ _ _).symm
  let V := pullback y s
  let l : U ⟶ V := pullback.lift base φ hφ.symm
  let ι : V ⟶ pullback y p := pullback.map y s y p (𝟙 _) c (𝟙 _) (by simp) (by simp [s, hc])
  have : IsOpenImmersion (AffineSpace.map (ULift.{u} (Fin r)) ι) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (AffineSpace.isPullback_map ι).flip
      inferInstance
  have hl₁ : l ≫ pullback.fst y s = base := pullback.lift_fst _ _ _
  have hl₂ : l ≫ pullback.snd y s = φ := pullback.lift_snd _ _ _
  let t : Γ(V, ⊤) :=
    ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin 1) A))).inv ≫ (pullback.snd y s).appTop) (X 0)
  let m : 𝔸(ULift.{u} (Fin r); V) ⟶ 𝔸(ULift.{u} (Fin (r + 1)); Y) :=
    AffineSpace.homOfVector ((𝔸(ULift.{u} (Fin r); V) ↘ V) ≫ pullback.fst y s) fun i =>
      Fin.cases ((𝔸(ULift.{u} (Fin r); V) ↘ V).appTop t)
        (fun j => AffineSpace.coord V ⟨j⟩) i.down
  let ψ'' : U ⟶ 𝔸(ULift.{u} (Fin r); V) :=
    AffineSpace.homOfVector l fun j => ψ.appTop (AffineSpace.coord Y ⟨j.down.succ⟩)
  have hm : ψ'' ≫ m = ψ := by
    refine AffineSpace.hom_ext ?_ fun i => ?_
    · simp only [m, ψ'', Category.assoc, AffineSpace.homOfVector_over,
        AffineSpace.homOfVector_over_assoc]
      exact hl₁
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord]
      obtain ⟨i⟩ := i
      refine Fin.cases ?_ (fun j => ?_) i
      · have h : ψ'' ≫ (𝔸(ULift.{u} (Fin r); V) ↘ V) ≫ pullback.snd y s = φ :=
          (AffineSpace.homOfVector_over_assoc _ _ _).trans hl₂
        calc ψ''.appTop ((𝔸(ULift.{u} (Fin r); V) ↘ V).appTop t)
            = ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin 1) A))).inv ≫
                (ψ'' ≫ (𝔸(ULift.{u} (Fin r); V) ↘ V) ≫ pullback.snd y s).appTop) (X 0) := rfl
          _ = e (X 0) := by rw [h, ΓSpecIso_inv_comp_toSpecΓ_appTop]
          _ = ψ.appTop (AffineSpace.coord Y ⟨0⟩) := eval₂Hom_X' _ _ _
      · exact AffineSpace.homOfVector_appTop_coord _ _ _
  have : LocallyQuasiFinite (ψ'' ≫ m) := hm.symm ▸ inferInstance
  have : LocallyQuasiFinite ψ'' := .of_comp ψ'' m
  refine ⟨φ, w, ψ'' ≫ AffineSpace.map _ ι, inferInstance, ?_⟩
  rw [Category.assoc, AffineSpace.map_over, AffineSpace.homOfVector_over_assoc]
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) ((pullback.lift_fst _ _ _).trans
      (Category.comp_id _))).trans (hl₁.trans (pullback.lift_fst _ _ _).symm))
  · exact (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c) hl₂).trans
        (pullback.lift_snd _ _ _).symm)))

/-- **Trading a coordinate for a projective line.** -/
theorem exists_lineGraph {X Y : Over (Spec (CommRingCat.of A))} (f : X ⟶ Y) [IsProper f.left]
    {U : Scheme.{u}} (i : U ⟶ X.left) [IsImmersion i] [QuasiCompact i] {r : ℕ}
    (ψ : U ⟶ 𝔸(ULift.{u} (Fin (r + 1)); Y.left)) [LocallyQuasiFinite ψ]
    (hψ : ψ ≫ 𝔸(ULift.{u} (Fin (r + 1)); Y.left) ↘ Y.left = i ≫ f.left) :
    ∃ (X' : Over (Spec (CommRingCat.of A))) (π : X' ⟶ X)
      (h : X' ⟶ Over.mk (pullback.fst Y.hom (projectiveLine A).hom ≫ Y.hom))
      (j : U ⟶ X'.left)
      (ψ' : U ⟶ 𝔸(ULift.{u} (Fin r); pullback Y.hom (projectiveLine A).hom)),
      IsProper π.left ∧ IsProper h.left ∧
        h ≫ productProjection Y (projectiveLine A).hom = π ≫ f ∧
        IsOpenImmersion j ∧ QuasiCompact j ∧ IsPullback j (𝟙 U) π.left i ∧
        Set.range j = π.left ⁻¹' Set.range i ∧
        LocallyQuasiFinite ψ' ∧
        ψ' ≫ 𝔸(ULift.{u} (Fin r); pullback Y.hom (projectiveLine A).hom) ↘
          pullback Y.hom (projectiveLine A).hom = j ≫ h.left ∧
        Set.range (j ≫ h.left ≫ pullback.snd Y.hom (projectiveLine A).hom) ⊆
          Set.range (projectiveLine.chart A 0) := by
  let p := (projectiveLine A).hom
  obtain ⟨φ, w, ψ', hψ', hbase⟩ := exists_openChart_affineSpace Y.hom p (projectiveLine.chart A 0)
    (projectiveLine.chart_hom A 0) ψ
  have hz : i.toImage ≫ i.imageι = i := i.toImage_imageι
  have hg : i.toImage ≫ i.imageι ≫ X.hom = (φ ≫ projectiveLine.chart A 0) ≫ p := by
    rw [← w, hψ, reassoc_of% hz, Category.assoc, Over.w]
  obtain ⟨G, j, cG, hj, -, hcG, hjc, hrange, -⟩ := exists_graphClosure (i.imageι ≫ X.hom) p
    i.toImage (φ ≫ projectiveLine.chart A 0) hg
  let π₀ : G ⟶ i.image := cG ≫ pullback.fst _ _
  let q : pullback (i.imageι ≫ X.hom) p ⟶ pullback Y.hom p :=
    pullback.map _ _ _ _ (i.imageι ≫ f.left) (𝟙 _) (𝟙 _) (by simp) (by simp)
  have hq : IsPullback q (pullback.fst _ _) (pullback.fst Y.hom p) (i.imageι ≫ f.left) := by
    refine IsPullback.of_right (h₁₂ := pullback.snd Y.hom p) ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback Y.hom p).flip
    rw [show q ≫ pullback.snd Y.hom p = pullback.snd _ _ from
        (pullback.lift_snd _ _ _).trans (Category.comp_id _),
      show (i.imageι ≫ f.left) ≫ Y.hom = i.imageι ≫ X.hom by simp]
    exact (IsPullback.of_hasPullback (i.imageι ≫ X.hom) p).flip
  have : IsProper q := MorphismProperty.of_isPullback (P := @IsProper) hq.flip inferInstance
  have hπ₀ : j ≫ π₀ = i.toImage := by rw [reassoc_of% hjc, pullback.lift_fst]
  have hπ : (π₀ ≫ i.imageι) ≫ f.left = (cG ≫ q) ≫ pullback.fst Y.hom p := by
    simp [π₀, q, pullback.lift_fst]
  have hrange' : Set.range j = (π₀ ≫ i.imageι) ⁻¹' Set.range i := by
    rw [hrange]
    ext x
    have hzx (z : U) : i z = i.imageι (i.toImage z) :=
      (Scheme.Hom.comp_apply i.toImage i.imageι z).symm.trans
        (congrArg (fun g : U ⟶ X.left => g z) hz) |>.symm
    refine ⟨fun ⟨z, hz'⟩ => ⟨z, ?_⟩, fun ⟨z, hz'⟩ => ⟨z, i.imageι.injective ?_⟩⟩
    · rw [hzx, hz']
      rfl
    · rw [← hzx, hz']
      rfl
  have hsq : IsPullback j (𝟙 U) (π₀ ≫ i.imageι) i := by
    have h₁ : IsPullback j (𝟙 U) π₀ i.toImage :=
      (IsOpenImmersion.isPullback (𝟙 U) j i.toImage π₀ (by rw [hπ₀, Category.id_comp])
        (SetLike.coe_injective hrange.symm)).flip
    have h₂ : IsPullback i.toImage (𝟙 U) i.imageι i :=
      .of_vert_isIso_mono ⟨by rw [Category.id_comp, hz]⟩
    simpa using h₁.paste_vert h₂
  refine ⟨Over.mk ((π₀ ≫ i.imageι) ≫ X.hom), Over.homMk (π₀ ≫ i.imageι) rfl,
    Over.homMk (cG ≫ q) (by simpa using (congrArg (· ≫ Y.hom) hπ).symm), j, ψ', ?_, ?_, ?_, hj,
    ?_, hsq, hrange', hψ', ?_, ?_⟩
  · exact inferInstanceAs (IsProper ((cG ≫ pullback.fst _ _) ≫ i.imageι))
  · exact inferInstanceAs (IsProper (cG ≫ q))
  · exact Over.OverMorphism.ext hπ.symm
  · exact MorphismProperty.of_isPullback (P := @QuasiCompact) hsq.flip inferInstance
  · rw [hbase]
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, hψ]
      change i ≫ f.left = (j ≫ cG ≫ q) ≫ _
      rw [Category.assoc j (cG ≫ q), ← hπ, Category.assoc π₀, reassoc_of% hπ₀, reassoc_of% hz]
    · rw [pullback.lift_snd]
      change _ = (j ≫ cG ≫ q) ≫ _
      simp only [q, Category.assoc, pullback.lift_snd, Category.comp_id, reassoc_of% hjc]
  · change Set.range (j ≫ (cG ≫ q) ≫ pullback.snd Y.hom p) ⊆ _
    have : j ≫ (cG ≫ q) ≫ pullback.snd Y.hom p = φ ≫ projectiveLine.chart A 0 := by
      simp only [q, Category.assoc, pullback.lift_snd, Category.comp_id, reassoc_of% hjc]
    rw [this]
    rintro _ ⟨z, rfl⟩
    exact ⟨φ z, rfl⟩

end LanglandsTheory

end
