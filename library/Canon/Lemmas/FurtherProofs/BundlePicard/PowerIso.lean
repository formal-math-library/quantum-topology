/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Reductive
import Canon.Lemmas.FurtherProofs.BundlePicard.WordFrame
import Canon.Lemmas.FurtherProofs.BundleProducts.Points
import Canon.Lemmas.FurtherProofs.BundleProducts.WordCharts

/-!
# Line bundles with the same cocycle of words

On a smooth stack two line bundles are isomorphic if they have generators over smooth charts that
change alike at the points of the stack.  The stack of bundles of a simply connected group on a
curve has charts that map to bundles glued by words, and its points are such bundles.  So the
cocycle of words of a line bundle determines it, and a power of the cocycle belongs to a tensor
power.

## Main results

* `AlgebraicGeometry.StackModule.nonempty_iso_of_points`: line bundles with generators over charts.
* `ClassicalLanglands.BunG.exists_eq_gluedMap`: the maps of glued bundles.
* `HopfAlgebra.CellDatum.exists_gluedBundle_hom`: the points of the stack.
* `HopfAlgebra.CellDatum.WordCocycle.IsFrame.nonempty_iso`,
  `HopfAlgebra.CellDatum.WordCocycle.IsFrame.nonempty_tensor_iso`: powers and inverses of powers.
-/

noncomputable section

universe u w

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra TensorProduct StatementNotions
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open AlgebraicGeometry.Scheme.Modules hiding pullback

namespace AlgebraicGeometry.StackModule

open FrameCocycle

variable {k : Type u} [Field k] [IsAlgClosed k] {Y : Type w} [Category.{u} Y]
  {p : Y ⥤ Over (Spec (CommRingCat.of k))} [p.IsStackInGroupoids (Scheme.etaleTopology.over _)]
  {I : Type u} {x : I → Y} {M L : StackModule p}

/-- **Line bundles whose generators over the charts change alike at the points** are isomorphic. -/
theorem nonempty_iso_of_points (hx : IsSmoothCover p x) (hM : M.IsLineBundle)
    (hL : L.IsLineBundle) {e : ∀ i, Γ(M.obj (x i), ⊤)} {e' : ∀ i, Γ(L.obj (x i), ⊤)}
    (he : ∀ i, IsGenerator (M.obj (x i)) (e i)) (he' : ∀ i, IsGenerator (L.obj (x i)) (e' i))
    (h : ∀ z, IsIso (p.obj z).hom → ∀ (i j : I) (f : z ⟶ x i) (g : z ⟶ x j)
      (r : Γ((p.obj z).left, ⊤)), restrictSection M f (e i) = r • restrictSection M g (e j) →
        restrictSection L f (e' i) = r • restrictSection L g (e' j)) : Nonempty (M ≅ L) := by
  obtain ⟨a, m, hm, ha, ha'⟩ := hx.exists_atlas
  have hgen {M : StackModule p} (hM : M.IsLineBundle) {e : ∀ i, Γ(M.obj (x i), ⊤)}
      (he : ∀ i, IsGenerator (M.obj (x i)) (e i)) : ∃ e₀ : Γ(M.obj a, ⊤),
        (∀ i, restrictSection M (m i) e₀ = e i) ∧ ∃ c : FrameCocycle p a, c.IsFrame M e₀ := by
    obtain ⟨e₀, he₀⟩ := exists_restrictSection_eq m hm e
    refine ⟨e₀, he₀, exists_isFrame hM (isGenerator_of_restrictSection hM fun s ↦ ?_)⟩
    obtain ⟨i, t, ht⟩ := hm.exists_mem s
    exact ⟨x i, m i, hm.isOpenImmersion i, ⟨t, ht⟩, he₀ i ▸ he i⟩
  obtain ⟨e₀, he₀, c, hc⟩ := hgen hM he
  obtain ⟨e₁, he₁, c', hc'⟩ := hgen hL he'
  have hcc : c = c' := by
    have hsm : Smooth (p.obj (cover ha a)).hom := by
      rw [← Over.w (p.map (proj ha a))]
      infer_instance
    refine eq_of_unit_eq ha (Units.ext (sub_eq_zero.1 (eq_zero_of_forall_hom fun z f hf hz ↦ ?_)))
    have : Subsingleton (p.obj z).left := (p.obj z).hom.homeomorph.subsingleton
    have key (q : z ⟶ a) : ∃ (i : I) (l : z ⟶ x i), l ≫ m i = q := by
      let s : (p.obj z).left := (inv (p.obj z).hom) (IsLocalRing.closedPoint k)
      obtain ⟨i, t, ht⟩ := hm.exists_mem ((p.map q).left s)
      have := hm.isOpenImmersion i
      obtain ⟨l, hl⟩ := Functor.exists_lift_of_range_subset (p := p) (m i) q (by
        rintro _ ⟨s', rfl⟩
        exact ⟨t, by rw [ht, Subsingleton.elim s s']⟩)
      exact ⟨i, l, hl⟩
    obtain ⟨i, l, hl⟩ := key (f ≫ frame ha a)
    obtain ⟨j, l', hl'⟩ := key (f ≫ proj ha a)
    have h1 := hc.restrict_eq (f ≫ frame ha a) (f ≫ proj ha a)
    have h2 := hc'.restrict_eq (f ≫ frame ha a) (f ≫ proj ha a)
    rw [map_sub, sub_eq_zero, Scheme.value_top, Scheme.value_top, c.map_unit, c'.map_unit]
    refine (isGenerator_restrictSection hL (f ≫ frame ha a) hc'.isGenerator).smul_injective ?_
    rw [← h2]
    rw [← hl, ← hl', restrictSection_comp _ hM, restrictSection_comp _ hM, he₀, he₀] at h1
    rw [← hl, ← hl', restrictSection_comp _ hL, restrictSection_comp _ hL, he₁, he₁]
    exact (h z hz _ _ _ _ _ h1).symm
  obtain ⟨φ, -⟩ := hc.exists_iso ha hM (hcc ▸ hc') hL
  exact ⟨φ⟩

/-- The ratio of inverse images is the same for two line bundles if it is after an isomorphism. -/
theorem restrictSection_eq_smul {B : Scheme.{u}} {p : Y ⥤ Over B} {M L : StackModule p}
    (hM : M.IsLineBundle) (hL : L.IsLineBundle) {z₀ z y y' : Y} (m : z₀ ⟶ z) [IsIso m]
    {f : z ⟶ y} {g : z ⟶ y'} {s : Γ(M.obj y, ⊤)} {t : Γ(M.obj y', ⊤)} {s₀ : Γ(M.obj z₀, ⊤)}
    {s' : Γ(L.obj y, ⊤)} {t' : Γ(L.obj y', ⊤)} {s₀' : Γ(L.obj z₀, ⊤)} (hs₀ : IsGenerator _ s₀)
    {a b : Γ((p.obj z₀).left, ⊤)} (hs : restrictSection M (m ≫ f) s = a • s₀)
    (hs' : restrictSection L (m ≫ f) s' = a • s₀') (ht : restrictSection M (m ≫ g) t = b • s₀)
    (ht' : restrictSection L (m ≫ g) t' = b • s₀') {r : Γ((p.obj z).left, ⊤)}
    (h : restrictSection M f s = r • restrictSection M g t) :
    restrictSection L f s' = r • restrictSection L g t' := by
  have h1 := congrArg (restrictSection M m) h
  rw [restrictSection_smul, ← restrictSection_comp m hM, ← restrictSection_comp m hM, hs, ht,
    smul_smul] at h1
  have hinj (s : Γ(L.obj z, ⊤)) : restrictSection L (inv m) (restrictSection L m s) = s := by
    rw [← restrictSection_comp _ hL, IsIso.inv_hom_id, restrictSection_id hL]
  refine Function.LeftInverse.injective hinj ?_
  rw [restrictSection_smul, ← restrictSection_comp m hL, ← restrictSection_comp m hL, hs', ht',
    smul_smul, hs₀.smul_injective h1]

end AlgebraicGeometry.StackModule

namespace ClassicalLanglands.BunG

/-- Every map of glued bundles is given by points of the group over the charts. -/
theorem exists_eq_gluedMap {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {R R' : Type u} [CommRing R]
    [Algebra k R] [CommRing R'] [Algebra k R'] {g : Points k H (R ⊗[k] C.toTwoChartCurve.A)}
    {g' : Points k H (R' ⊗[k] C.toTwoChartCurve.A)} (m : gluedBundle C g' ⟶ gluedBundle C g) :
    ∃ (f : R →ₐ[k] R') (u₀ : Points k H (R' ⊗[k] C.toTwoChartCurve.A₀))
      (u₁ : Points k H (R' ⊗[k] C.toTwoChartCurve.A₁))
      (h : C.toTwoChartCurve.Carries u₀ u₁ (paramMap H C.toTwoChartCurve.A f g) g'),
        gluedMap C f h = m := by
  obtain ⟨f, φ, rfl⟩ := (gluedModel C g).exists_map (gluedModel C g') m
  have hg := TwoChartTorsor.isTransition_glue (C := C.toTwoChartCurve) g
  have hg' := TwoChartTorsor.isTransition_glue (C := C.toTwoChartCurve) g'
  obtain ⟨u₀, u₁, h₀, h₁, h⟩ := hg.exists_points hg' φ
  have hc : (hg.exists_hom hg' f u₀ u₁ h).choose = φ := TwoChartTorsor.Hom.ext_of_trivialisation
    ((hg.exists_hom hg' f u₀ u₁ h).choose_spec.1.trans h₀.symm)
    ((hg.exists_hom hg' f u₀ u₁ h).choose_spec.2.trans h₁.symm)
  exact ⟨f, u₀, u₁, h, congrArg ((gluedModel C g).map (gluedModel C g')) hc⟩

end ClassicalLanglands.BunG

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FinitePresentation ℂ H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  {D : CellDatum ℂ H ι X Y} {Z : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve Z.hom]
  {C : TwoChartCover Z.hom}

/-- The points of the stack are bundles glued by words. -/
theorem exists_gluedBundle_hom [LieAlgebra.IsKilling ℂ (PointDerivation ℂ H)]
    (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) (E : C.toTwoChartCurve.Disc)
    (z : Bun Z ((Spec (.of H)).asOver (Spec (.of ℂ)))) (hz : IsIso (Bun.toBase.obj z).hom) :
    ∃ (w : List (ι × ℂ ⊗[ℂ] C.toTwoChartCurve.A)) (m : gluedBundle C (D.word w) ⟶ z), IsIso m := by
  have hz' : IsIso z.base.hom := hz
  have hS : IsIso ((Spec (.of ℂ)).asOver (Spec (.of ℂ))).hom := by
    rw [asOver_self_hom]
    exact inferInstanceAs (IsIso (𝟙 (Spec (CommRingCat.of ℂ))))
  let j : (Spec (.of ℂ)).asOver (Spec (.of ℂ)) ⟶ z.base :=
    Over.homMk (((Spec (.of ℂ)).asOver (Spec (.of ℂ))).hom ≫ inv z.base.hom)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.inv_hom_id z.base.hom)).trans
        (Category.comp_id _)))
  have hj : IsIso j := by
    have : IsIso ((Over.forget _).map j) := inferInstanceAs
      (IsIso (((Spec (.of ℂ)).asOver (Spec (.of ℂ))).hom ≫ inv z.base.hom))
    exact isIso_of_reflects_iso j (Over.forget _)
  obtain ⟨T, M, u, hu⟩ := exists_model_hom C z j
  have : IsIso (Bun.toBase.map u) := by rwa [show Bun.toBase.map u = j from hu]
  have : IsIso u := Functor.IsFiberedInGroupoids.isIso_of_isIso_map (p := Bun.toBase) u
  obtain ⟨w, hw⟩ := D.exists_isGluedBy_word E hD T
  obtain ⟨φ⟩ := (hw.nonempty_hom_iff (f := AlgHom.id ℂ ℂ) (TwoChartTorsor.isGluedBy_iff.2
    ⟨_, _, TwoChartTorsor.isTransition_glue (D.word w)⟩)).2 ⟨1, 1, by
      rw [paramMap_id, map_one, map_one, mul_one, one_mul]⟩
  let v : gluedBundle C (D.word w) ⟶ M.obj := M.map (gluedModel C (D.word w)) φ
  have : IsIso (Bun.toBase.map v) := by
    rw [show Bun.toBase.map v = 𝟙 _ from algHomEquivSpec_id]
    exact inferInstanceAs (IsIso (𝟙 ((Spec (.of ℂ)).asOver (Spec (.of ℂ)))))
  have : IsIso v := Functor.IsFiberedInGroupoids.isIso_of_isIso_map (p := Bun.toBase) v
  exact ⟨w, v ≫ u, inferInstance⟩

/-- **The atlas of words** maps to bundles glued by words. -/
theorem exists_isSmoothCover_words [LieAlgebra.IsKilling ℂ (PointDerivation ℂ H)]
    (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) (E : C.toTwoChartCurve.Disc) :
    ∃ (I : Type) (U : I → D.WordChart C), IsSmoothCover Bun.toBase (fun i ↦ (U i).M.obj) ∧
      ∀ i, Nonempty ((U i).M.obj ⟶ gluedBundle C (D.word (U i).w)) := by
  have : Algebra.FiniteType ℂ H := inferInstance
  obtain ⟨I, U, hU⟩ := exists_wordCharts (C := C) isReductive_of_isKilling hD E
  refine ⟨I, U, ⟨fun i ↦ (U i).isSchematicAt, fun i ↦ (HasRingHomProperty.Spec_iff (P := @Smooth)
    (φ := CommRingCat.ofHom (algebraMap ℂ (U i).R))).2
      (RingHom.smooth_algebraMap.2 inferInstance), hU⟩, fun i ↦ ?_⟩
  obtain ⟨φ⟩ := ((TwoChartTorsor.isGluedBy_iff.2 ⟨_, _,
    TwoChartTorsor.isTransition_glue (D.word (U i).w)⟩).nonempty_hom_iff (f := AlgHom.id ℂ (U i).R)
      (U i).isGluedBy).2 ⟨1, 1, by rw [paramMap_id, map_one, map_one, mul_one, one_mul]⟩
  exact ⟨(gluedModel C _).map (U i).M φ⟩

variable {M L : StackModule (Bun.toBase (C := Z) (G := (Spec (.of H)).asOver (Spec (.of ℂ))))}
  [LieAlgebra.IsSimple ℂ (PointDerivation ℂ H)]

/-- Line bundles with generators over the bundles glued by words that change alike at the points of
the stack are isomorphic. -/
theorem nonempty_iso_of_words (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤)
    (E : C.toTwoChartCurve.Disc) (hM : M.IsLineBundle) (hL : L.IsLineBundle)
    {e : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)),
      Γ(M.obj (gluedBundle C (D.word w)), ⊤)}
    {e' : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)),
      Γ(L.obj (gluedBundle C (D.word w)), ⊤)}
    (he : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)),
      IsGenerator _ (e w))
    (he' : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)),
      IsGenerator _ (e' w))
    (h : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (f : R →ₐ[ℂ] ℂ)
      {w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)} {w' : List (ι × ℂ ⊗[ℂ] C.toTwoChartCurve.A)}
      {u₀ : Points ℂ H (ℂ ⊗[ℂ] C.toTwoChartCurve.A₀)}
      {u₁ : Points ℂ H (ℂ ⊗[ℂ] C.toTwoChartCurve.A₁)}
      (h : C.toTwoChartCurve.Carries u₀ u₁ (paramMap H C.toTwoChartCurve.A f (D.word w))
        (D.word w')), ∃ r : Γ((Bun.toBase.obj (gluedBundle C (D.word w'))).left, ⊤),
          restrictSection M (gluedMap C f h) (e w) = r • e w' ∧
            restrictSection L (gluedMap C f h) (e' w) = r • e' w') : Nonempty (M ≅ L) := by
  obtain ⟨I, U, hx, hφ⟩ := exists_isSmoothCover_words (C := C) hD E
  have := isStackInGroupoids_spec (k := ℂ) (H := H) (X := Z)
  let φ (i : I) := (hφ i).some
  refine StackModule.nonempty_iso_of_points hx hM hL
    (fun i ↦ isGenerator_restrictSection hM (φ i) (he (U i).w))
    (fun i ↦ isGenerator_restrictSection hL (φ i) (he' (U i).w)) fun z hz i j f g r hr ↦ ?_
  obtain ⟨w, m, hm⟩ := exists_gluedBundle_hom hD E z hz
  obtain ⟨f', u₀, u₁, hf, hf'⟩ := exists_eq_gluedMap (m ≫ f ≫ φ i)
  obtain ⟨g', v₀, v₁, hg, hg'⟩ := exists_eq_gluedMap (m ≫ g ≫ φ j)
  obtain ⟨a, ha, ha'⟩ := h f' hf
  obtain ⟨b, hb, hb'⟩ := h g' hg
  rw [hf'] at ha ha'
  rw [hg'] at hb hb'
  rw [← restrictSection_comp _ hM, ← restrictSection_comp _ hM] at hr
  rw [← restrictSection_comp _ hL, ← restrictSection_comp _ hL]
  exact StackModule.restrictSection_eq_smul hM hL m (he w) ha ha' hb hb' hr

variable (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤)

include hD in
/-- **A line bundle whose cocycle of words is a power** is a tensor power. -/
theorem WordCocycle.IsFrame.nonempty_iso (hM : M.IsLineBundle) (hL : L.IsLineBundle)
    {τ τ' : D.WordCocycle C.toTwoChartCurve}
    {e : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)),
      Γ(M.obj (gluedBundle C (D.word w)), ⊤)}
    {e' : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)),
      Γ(L.obj (gluedBundle C (D.word w)), ⊤)}
    (h : τ.IsFrame M e) (h' : τ'.IsFrame L e') (E : C.toTwoChartCurve.Disc) {n : ℕ}
    (hn : ∀ {w w' : List (ι × ℂ ⊗[ℂ] C.toTwoChartCurve.A)} {u₀ u₁},
      C.toTwoChartCurve.Carries u₀ u₁ (D.word w) (D.word w') →
      τ.unit w w' u₀ u₁ = τ'.unit w w' u₀ u₁ ^ n) : Nonempty (M ≅ L.tensorPow n) := by
  refine nonempty_iso_of_words hD E hM (hL.tensorPow n) (e' := fun w ↦ L.powSection (e' w) n)
    h.isGenerator (fun w ↦ StackModule.isGenerator_powSection (h'.isGenerator w) n)
    fun {R} [CommRing R] [Algebra ℂ R] f {w w' u₀ u₁} hf ↦ ⟨_, h.restrict_eq f hf, ?_⟩
  have hf' : C.toTwoChartCurve.Carries u₀ u₁ (D.word (mapWord _ f w)) (D.word w') := by
    rwa [← D.map_word]
  rw [StackModule.restrictSection_powSection, h'.restrict_eq f hf, StackModule.powSection_smul,
    hn hf', Units.val_pow_eq_pow_val, map_pow]
  rfl

include hD in
/-- **A line bundle whose cocycle of words is inverse to a power** is inverse to a tensor power. -/
theorem WordCocycle.IsFrame.nonempty_tensor_iso (hM : M.IsLineBundle) (hL : L.IsLineBundle)
    {τ τ' : D.WordCocycle C.toTwoChartCurve}
    {e : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)),
      Γ(M.obj (gluedBundle C (D.word w)), ⊤)}
    {e' : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.toTwoChartCurve.A)),
      Γ(L.obj (gluedBundle C (D.word w)), ⊤)}
    (h : τ.IsFrame M e) (h' : τ'.IsFrame L e') (E : C.toTwoChartCurve.Disc) {n : ℕ}
    (hn : ∀ {w w' : List (ι × ℂ ⊗[ℂ] C.toTwoChartCurve.A)} {u₀ u₁},
      C.toTwoChartCurve.Carries u₀ u₁ (D.word w) (D.word w') →
      τ.unit w w' u₀ u₁ * τ'.unit w w' u₀ u₁ ^ n = 1) :
    Nonempty (M.tensor (L.tensorPow n) ≅ L.tensorPow 0) := by
  refine nonempty_iso_of_words hD E (hM.tensor (hL.tensorPow n)) (hL.tensorPow 0)
    (e := fun w ↦ tmul (e w) (L.powSection (e' w) n)) (e' := fun w ↦ L.powSection (e' w) 0)
    (fun w ↦ (h.isGenerator w).tmul (StackModule.isGenerator_powSection (h'.isGenerator w) n))
    (fun w ↦ StackModule.isGenerator_powSection (h'.isGenerator w) 0)
    fun {R} [CommRing R] [Algebra ℂ R] f {w w' u₀ u₁} hf ↦ ⟨1, ?_, ?_⟩
  · have hf' : C.toTwoChartCurve.Carries u₀ u₁ (D.word (mapWord _ f w)) (D.word w') := by
      rwa [← D.map_word]
    have key : (gluedModel C (D.word w')).function (τ.unit (mapWord _ f w) w' u₀ u₁).val *
        (gluedModel C (D.word w')).function (τ'.unit (mapWord _ f w) w' u₀ u₁).val ^ n = 1 := by
      rw [← map_pow, ← map_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, hn hf', Units.val_one,
        map_one]
    refine (restrictSection_tmul _ _ _).trans ?_
    rw [StackModule.restrictSection_powSection, h.restrict_eq f hf, h'.restrict_eq f hf,
      StackModule.powSection_smul, smul_tmul_left, tmul_smul_right, smul_smul]
    exact congrArg (· • tmul (e w') (L.powSection (e' w') n)) key
  · exact (StackModule.restrictSection_powSection _ _ 0).trans (one_smul _ _).symm

end HopfAlgebra.CellDatum

end
