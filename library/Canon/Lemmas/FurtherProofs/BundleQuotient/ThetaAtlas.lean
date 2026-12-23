import Canon.Lemmas.FurtherProofs.BundleQuotient.Covectors
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameAction
import Canon.Lemmas.FurtherProofs.BundleQuotient.StackFrames
import Canon.Lemmas.FurtherProofs.BundleQuotient.UniversalFrames

/-!
# The atlas of the stack of semistable bundles

The universal bundles with a frame of sections and an invertible determinant are an atlas of the
stack of semistable bundles modulo the invertible matrices in blocks: a family with such a frame
maps to them, two maps of one family differ by a change of the frame, and two charts meet where the
ratio of their determinants is not zero.

## Main results

* `BundleQuotient.Setting.exists_isThetaAtlas`: the charts exist.
* `BundleQuotient.Setting.IsThetaAtlas.exists_liesOver`: families with a frame map to the charts.
* `BundleQuotient.Setting.IsThetaAtlas.isAtlas`: the charts are an atlas.
-/

noncomputable section

universe u

open TensorProduct CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands RightComodule
open ClassicalLanglands.BunG (TwoChartTorsor Model exists_model_hom nonempty_model)
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)

namespace BundleQuotient.Setting

/-- The ratios of the determinants of a family are mapped to those of its inverse images. -/
theorem map_ratio {k H B R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
    {D : Setting C H} [CommRing B] [Algebra k B] [CommRing R] [Algebra k R]
    {U : TwoChartTorsor H C B} {v : Fin D.a → U.P₀.rows D.c × U.P₁.rows D.c}
    {l₁ l₂ : Fin (D.r * D.e) → Fin D.r → k} {r : B}
    (hr : ∀ G₀ G₁, U.IsGram D.σ v G₀ G₁ → r * D.theta l₁ l₁ G₀ = D.theta l₂ l₁ G₀)
    {T : TwoChartTorsor H C R} {b : B →ₐ[k] R} (ψ : TwoChartTorsor.Hom b U T)
    {G₀ G₁} (hG : T.IsGram D.σ (ψ.mapPair ∘ v) G₀ G₁) :
    b r * D.theta l₁ l₁ G₀ = D.theta l₂ l₁ G₀ := by
  obtain ⟨E₀, E₁, hE⟩ := U.exists_isGram D.isSelfPairing v
  rw [(hG.unique (hE.map ψ)).1, theta_map, theta_map, ← map_mul, hr E₀ E₁ hE]

/-- The ratios of determinants are multiplicative and do not depend on the frame. -/
theorem IsThetaFrame.eq_mul {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {C : TwoChartCurve k} {D : Setting C H} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R}
    {l₁ l₂ l₃ : Fin (D.r * D.e) → Fin D.r → k} {w w'} (hw : D.IsThetaFrame l₁ T w)
    (hw' : D.IsThetaFrame l₂ T w') {r₁₂ r₁₃ r₂₃ : R}
    (h₁₂ : ∀ G₀ G₁, T.IsGram D.σ w G₀ G₁ → r₁₂ * D.theta l₁ l₁ G₀ = D.theta l₂ l₁ G₀)
    (h₁₃ : ∀ G₀ G₁, T.IsGram D.σ w G₀ G₁ → r₁₃ * D.theta l₁ l₁ G₀ = D.theta l₃ l₁ G₀)
    (h₂₃ : ∀ G₀ G₁, T.IsGram D.σ w' G₀ G₁ → r₂₃ * D.theta l₂ l₂ G₀ = D.theta l₃ l₂ G₀) :
    r₁₃ = r₁₂ * r₂₃ := by
  obtain ⟨G₀, G₁, hG⟩ := T.exists_isGram D.isSelfPairing w
  obtain ⟨M, hM, h⟩ := hw.isFrame.exists_isUnit_matrix hw'.isFrame
  have hu := ((Matrix.isUnit_iff_isUnit_det M).1 hM).pow (2 * D.r)
  have h₂ := hw'.isUnit_theta _ _ (hG.mul_mul h)
  have h₃ := h₂₃ _ _ (hG.mul_mul h)
  rw [theta_mul_mul] at h₂
  rw [theta_mul_mul, theta_mul_mul, mul_left_comm, hu.mul_right_inj] at h₃
  have h₁ := hw.isUnit_theta _ _ hG
  rw [← (h₁.mul (IsUnit.mul_iff.1 h₂).2).mul_left_inj]
  linear_combination D.theta l₂ l₂ G₀ * h₁₃ _ _ hG - r₂₃ * D.theta l₂ l₂ G₀ * h₁₂ _ _ hG -
    D.theta l₂ l₁ G₀ * h₃ + D.theta_mul_theta hG l₃ l₁ l₂ l₂

/-- Two maps from the universal family to one family differ by an invertible matrix in blocks. -/
theorem IsUniversal.exists_eq_translate {k H B L R : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] {C : TwoChartCurve k} {D : Setting C H} [CommRing B] [Algebra k B]
    [CommRing L] [HopfAlgebra k L] [CommRing R] [Algebra k R] {g : Fin D.a → Fin D.a → L}
    (hg : IsBlockLinear k D.frameBlock g) {l : Fin (D.r * D.e) → Fin D.r → k}
    {U : TwoChartTorsor H C B} {v} (hU : D.IsUniversal l U v) {P : RightComodule k L B}
    {hP : P.IsAlgebraCoaction} (hv : D.IsFrameAction U v g hP) {T : TwoChartTorsor H C R}
    {b b' : B →ₐ[k] R} (ψ : TwoChartTorsor.Hom b U T) (ψ' : TwoChartTorsor.Hom b' U T) :
    ∃ γ : L →ₐ[k] R, b' = hP.translate b γ := by
  have h := hU.isThetaFrame.map ψ
  have h' := hU.isThetaFrame.map ψ'
  obtain ⟨M, hM, hM₀, hMv⟩ := exists_isUnit_matrix h.isFrame h'.isFrame
    (fun i ↦ D.component_eq_self_iff.2 ⟨h.fst_eq_zero i, h.snd_eq_zero i⟩)
    fun i ↦ D.component_eq_self_iff.2 ⟨h'.fst_eq_zero i, h'.snd_eq_zero i⟩
  obtain ⟨γ, hγ, -⟩ := hg.existsUnique R M hM hM₀
  obtain ⟨ψ₂, hψ₂⟩ := hv R b γ T ψ
  refine ⟨γ, hU.algHom_ext ψ' ψ₂ (funext fun j ↦ ?_)⟩
  simp only [Function.comp_apply, hψ₂, hγ]
  exact (hMv j).symm

variable {k H L : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [CommRing L] [HopfAlgebra k L]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {D : Setting C.toTwoChartCurve H} {g : Fin D.a → Fin D.a → L}

/-- **The charts exist.** -/
theorem exists_isThetaAtlas (hD : D.DetectsSemistable) {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) (hg : IsBlockLinear k D.frameBlock g) {ι : Type u}
    (l : ι → Fin (D.r * D.e) → Fin D.r → k) :
    ∃ A : QuotientCharts L (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)) ⋙
      Bun.toBase) ι,
      (∀ i, Algebra.FinitePresentation k (A.B i)) ∧ D.IsThetaAtlas l g A := by
  choose B _ _ U v hB hU using fun i ↦ D.exists_isUniversal hμ (l i)
  choose P hP hv using fun i ↦ (hU i).exists_isFrameAction hg
  choose G₀ G₁ hG using fun i ↦ (U i).exists_isGram D.isSelfPairing (v i)
  let M i := (nonempty_model (U i)).some
  let A : QuotientCharts L
      (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)) ⋙ Bun.toBase) ι :=
    { B := B
      coaction := P
      isAlgebraCoaction := hP
      obj := fun i ↦ ⟨(M i).obj, hasSemistableAdjoint_of_isThetaFrame hD (M i) (hU i).isThetaFrame⟩
      base := fun i ↦ Iso.refl _
      ratio := fun i j ↦ D.theta (l j) (l i) (G₀ i) *
        ↑((hU i).isThetaFrame.isUnit_theta _ _ (hG i)).unit⁻¹ }
  refine ⟨A, hB, ⟨fun i ↦ ⟨U i, v i, M i, Iso.refl _, Category.comp_id _, hU i, hv i, ?_⟩⟩⟩
  intro j E₀ E₁ hE
  rw [← ((hG i).unique hE).1]
  exact Units.inv_mul_cancel_right _ _

variable {ι : Type u} {l : ι → Fin (D.r * D.e) → Fin D.r → k}
  {A : QuotientCharts L (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)) ⋙
    Bun.toBase) ι}

/-- Maps from the universal family give maps to a chart. -/
theorem exists_liesOver_of_hom {i : ι} {U : TwoChartTorsor H C.toTwoChartCurve (A.B i)}
    (M : Model U) (φ : M.obj ≅ (A.obj i).obj) (hφ : Bun.toBase.map φ.hom ≫ (A.base i).hom = 𝟙 _)
    {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C.toTwoChartCurve R} (N : Model T)
    (hN : Bun.HasSemistableAdjoint N.obj) {b : A.B i →ₐ[k] R} (ψ : TwoChartTorsor.Hom b U T) :
    ∃ f : (⟨N.obj, hN⟩ : ObjectProperty.FullSubcategory _) ⟶ A.obj i,
      A.LiesOver (Iso.refl _) f b := by
  refine ⟨ObjectProperty.homMk (M.map N ψ ≫ φ.hom), ?_⟩
  exact (Category.assoc _ _ _).trans ((congrArg (algHomEquivSpec b ≫ ·) hφ).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- A family with a frame maps to a chart; the ratios are those of its determinants. -/
theorem IsThetaAtlas.exists_liesOver (hA : D.IsThetaAtlas l g A) {R : Type u} [CommRing R]
    [Algebra k R] {T : TwoChartTorsor H C.toTwoChartCurve R} (M : Model T)
    (hM : Bun.HasSemistableAdjoint M.obj) {i w} (h : D.IsThetaFrame (l i) T w) :
    ∃ (f : (⟨M.obj, hM⟩ : ObjectProperty.FullSubcategory _) ⟶ A.obj i) (b : A.B i →ₐ[k] R),
      A.LiesOver (Iso.refl _) f b ∧ ∀ j G₀ G₁, T.IsGram D.σ w G₀ G₁ →
        b (A.ratio i j) * D.theta (l i) (l i) G₀ = D.theta (l j) (l i) G₀ := by
  obtain ⟨U, v, M₀, φ, hφ, hU, -, hr⟩ := hA.exists_model i
  obtain ⟨b, ψ, hψ⟩ := (hU.existsUnique R T w h).exists
  obtain rfl : ψ.mapPair ∘ v = w := funext hψ
  exact (exists_liesOver_of_hom M₀ φ hφ M hM ψ).imp fun f hf ↦
    ⟨b, hf, fun j G₀ G₁ hG ↦ map_ratio (hr j) ψ hG⟩

/-- Maps from a family to a chart are maps from the universal family. -/
theorem nonempty_hom_of_liesOver {i : ι} {U : TwoChartTorsor H C.toTwoChartCurve (A.B i)}
    (M : Model U) (φ : M.obj ≅ (A.obj i).obj) (hφ : Bun.toBase.map φ.hom ≫ (A.base i).hom = 𝟙 _)
    {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C.toTwoChartCurve R} (N : Model T)
    {z : ObjectProperty.FullSubcategory (Bun.HasSemistableAdjoint (C := X) (H := H))}
    (u : N.obj ⟶ z.obj)
    {e : (ObjectProperty.ι Bun.HasSemistableAdjoint ⋙ Bun.toBase).obj z ≅
      (Spec (.of R)).asOver (Spec (.of k))} (hu : u.base = e.inv) {f : z ⟶ A.obj i}
    {b : A.B i →ₐ[k] R} (hf : A.LiesOver e f b) : Nonempty (TwoChartTorsor.Hom b U T) := by
  obtain ⟨c, ψ, hψ⟩ := M.exists_map N (u ≫ f.hom ≫ φ.inv)
  have h₁ : φ.inv.base = (A.base i).hom :=
    (Category.comp_id _).symm.trans <| (congrArg (φ.inv.base ≫ ·) hφ.symm).trans <|
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ (A.base i).hom) (congrArg Bun.Hom.base φ.inv_hom_id)).trans <|
          Category.id_comp _
  have h₂ : algHomEquivSpec c = algHomEquivSpec b := by
    refine (congrArg Bun.Hom.base hψ).trans ?_
    change u.base ≫ f.hom.base ≫ φ.inv.base = _
    rw [hu, h₁]
    exact (congrArg (e.inv ≫ ·) hf).trans (e.inv_hom_id_assoc _)
  exact algHomEquivSpec.injective h₂ ▸ ⟨ψ⟩

/-- **The charts are an atlas** modulo the invertible matrices in blocks. -/
theorem IsThetaAtlas.isAtlas (hA : D.IsThetaAtlas l g A) (hD : D.DetectsSemistable)
    (hg : IsBlockLinear k D.frameBlock g)
    (hl : ∀ (K : Type u) [Field K] [Algebra k K] (T : TwoChartTorsor H C.toTwoChartCurve K) l' w,
      D.IsThetaFrame l' T w → ∃ i, D.IsThetaFrame (l i) T w) : A.IsAtlas where
  exists_hom y s := by
    obtain ⟨K, _, _, b, t, rfl⟩ := y.obj.base.exists_geometricPoint s
    have hs := y.property K b t
    obtain ⟨f, rfl⟩ := Spec.map_surjective b
    let : Algebra k K := f.hom.toAlgebra
    obtain ⟨T', M', u', rfl⟩ := exists_model_hom C y.obj (R := K) t
    obtain ⟨l', w, hw⟩ := (hD.pullback_iff M' u').1 hs
    obtain ⟨i, hi⟩ := hl K T' l' w hw
    obtain ⟨R, _, _, T, M, u, s', hu, hs', v, hv⟩ := hi.exists_isOpenImmersion M' u'
    have hM := hasSemistableAdjoint_of_isThetaFrame hD M hv
    obtain ⟨f, -, -, -⟩ := hA.exists_liesOver M hM hv
    exact ⟨i, ⟨M.obj, hM⟩, ObjectProperty.homMk u, f, hu, s'.left (IsLocalRing.closedPoint K),
      congr($(congrArg Over.Hom.left hs') (IsLocalRing.closedPoint K))⟩
  exists_eq_translate {R _ _ z} e {i f f' b b'} hf hf' := by
    obtain ⟨U, v, M, φ, hφ, hU, hv, -⟩ := hA.exists_model i
    obtain ⟨T, N, u, hu⟩ := exists_model_hom C z.obj e.inv
    obtain ⟨ψ⟩ := nonempty_hom_of_liesOver M φ hφ N u hu hf
    obtain ⟨ψ'⟩ := nonempty_hom_of_liesOver M φ hφ N u hu hf'
    exact hU.exists_eq_translate hg hv ψ ψ'
  exists_hom_translate {R _ _ i} b γ := by
    obtain ⟨U, v, M, φ, hφ, hU, hv, -⟩ := hA.exists_model i
    obtain ⟨T, ⟨ψ⟩⟩ := U.exists_hom b
    obtain ⟨ψ', -⟩ := hv R b γ T ψ
    obtain ⟨N⟩ := nonempty_model T
    have hN := hasSemistableAdjoint_of_isThetaFrame hD N (hU.isThetaFrame.map ψ)
    obtain ⟨f, hf⟩ := exists_liesOver_of_hom M φ hφ N hN ψ
    obtain ⟨f', hf'⟩ := exists_liesOver_of_hom M φ hφ N hN ψ'
    exact ⟨_, _, f, f', hf, hf'⟩
  ratio_self i := by
    obtain ⟨U, v, M, φ, hφ, hU, hv, hr⟩ := hA.exists_model i
    obtain ⟨G₀, G₁, hG⟩ := U.exists_isGram D.isSelfPairing v
    exact (hU.isThetaFrame.isUnit_theta _ _ hG).mul_right_cancel
      ((hr i _ _ hG).trans (one_mul _).symm)
  ratio_mul {R _ _ z} e {i j f f' b b'} hf hf' m := by
    obtain ⟨U, v, M, φ, hφ, hU, -, hr⟩ := hA.exists_model i
    obtain ⟨U', v', M', φ', hφ', hU', -, hr'⟩ := hA.exists_model j
    obtain ⟨T, N, u, hu⟩ := exists_model_hom C z.obj e.inv
    obtain ⟨ψ⟩ := nonempty_hom_of_liesOver M φ hφ N u hu hf
    obtain ⟨ψ'⟩ := nonempty_hom_of_liesOver M' φ' hφ' N u hu hf'
    exact (hU.isThetaFrame.map ψ).eq_mul (hU'.isThetaFrame.map ψ')
      (fun _ _ ↦ map_ratio (hr j) ψ) (fun _ _ ↦ map_ratio (hr m) ψ)
      (fun _ _ ↦ map_ratio (hr' m) ψ')
  exists_hom_of_ratio {i j} s hs := by
    obtain ⟨U, v, M, φ, hφ, hU, -, hr⟩ := hA.exists_model i
    let a : A.B i →ₐ[k] Localization.Away (A.ratio i j) := IsScalarTower.toAlgHom k _ _
    obtain ⟨T, ⟨ψ⟩⟩ := U.exists_hom a
    obtain ⟨N⟩ := nonempty_model T
    have hT := hU.isThetaFrame.map ψ
    obtain ⟨G₀, G₁, hG⟩ := T.exists_isGram D.isSelfPairing (ψ.mapPair ∘ v)
    have h₁ : IsUnit (D.theta (l j) (l i) G₀) := by
      rw [← map_ratio (hr j) ψ hG]
      exact (IsLocalization.Away.algebraMap_isUnit _).mul (hT.isUnit_theta _ _ hG)
    have h₂ : IsUnit (D.theta (l j) (l j) G₀) := by
      refine (IsUnit.mul_iff.1 (?_ : IsUnit (D.theta (l i) (l i) G₀ * _))).2
      rw [D.theta_mul_theta hG, D.theta_comm hG]
      exact h₁.mul h₁
    have hN := hasSemistableAdjoint_of_isThetaFrame hD N hT
    obtain ⟨f, hf⟩ := exists_liesOver_of_hom M φ hφ N hN ψ
    obtain ⟨f', -, -, -⟩ := hA.exists_liesOver N hN (hT.of_isUnit hG h₂)
    have hf' : (ObjectProperty.ι Bun.HasSemistableAdjoint ⋙ Bun.toBase).map f ≫ (A.base i).hom =
        algHomEquivSpec a := hf.trans (Category.id_comp _)
    have ha : IsOpenImmersion (algHomEquivSpec a).left :=
      inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom
        (algebraMap (A.B i) (Localization.Away (A.ratio i j))))))
    refine ⟨_, f, f', ?_, ?_⟩
    · have : IsIso (A.base i).inv.left :=
        inferInstanceAs (IsIso ((Over.forget _).map (A.base i).inv))
      rw [(Iso.eq_comp_inv (A.base i)).2 hf']
      exact IsOpenImmersion.comp (algHomEquivSpec a).left (A.base i).inv.left
    · rw [hf']
      exact (PrimeSpectrum.localization_away_comap_range _ (A.ratio i j)).ge hs

end BundleQuotient.Setting
