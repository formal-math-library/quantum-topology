/-
The universal bundle with a frame of sections and an invertible determinant.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Exists
import Canon.Lemmas.Hopf.UnipotentPoints
import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.Locality
import Canon.Lemmas.FurtherProofs.BundleQuotient.Blocks
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameBaseChange
import Canon.Lemmas.FurtherProofs.BundleQuotient.RankLemma

/-!
# The universal bundle with an invertible determinant

The bundles on a curve with a frame of sections in blocks and an invertible determinant are an
affine scheme. Twisted matrices with vanishing minors of size `n + 1` are an affine scheme of finite
type; where the determinant does not vanish the minors of size `n` generate the unit ideal, so there
the bundles with generating sections of this Gram matrix are an affine scheme. Such sections are a
frame, as this holds at every point, and they lie in their blocks over a closed part.

## Main results

* `BundleQuotient.Setting.isFrame_of_isUnit_theta`: generating sections with an invertible
  determinant are a frame.
* `BundleQuotient.Setting.exists_isUniversal`: the universal family.
-/

noncomputable section

universe u

open TensorProduct RightComodule
open ClassicalLanglands.BunG (TwoChartTorsor IsGramFamily)
open ClassicalLanglands.Picard (TwoChartCurve)

namespace BundleQuotient.Setting

variable {k H : Type u} [Field k] {C : TwoChartCurve k} [CommRing H] [HopfAlgebra k H]
  (D : Setting C H)

section Blocks

open HopfAlgebra (AffineTorsor)

variable {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- Over a chart the parameters where generating sections lie in their blocks are the zeros of
finitely many functions. -/
theorem exists_blockIdeal_chart {P : AffineTorsor k H (B ⊗[k] A)} {v : Fin D.a → P.rows D.c}
    (hv : Submodule.span (B ⊗[k] A) (Set.range v) = ⊤) :
    ∃ J : Ideal B, J.FG ∧ ∀ (S : Type u) [CommRing S] [Algebra k S] (ψ : B →ₐ[k] S)
      (P' : AffineTorsor k H (S ⊗[k] A))
      (h : AffineTorsor.Hom (Algebra.TensorProduct.map ψ (AlgHom.id k A)) P P'),
      (∀ j i, D.block i ≠ D.frameBlock j → (h.mapRows (v j) : Fin D.n → P') i = 0) ↔
        ∀ z ∈ J, ψ z = 0 := by
  classical
  let x (j) : P.rows D.c := v j - D.rowComponent P (D.frameBlock j) (v j)
  choose z hz using fun p : Fin D.a × Fin D.a ↦
    P.exists_algebraMap_eq_pairing D.isSelfPairing (x p.1) (v p.2)
  choose J hJ hJz using fun p ↦ Module.exists_vanishingIdeal (A := k) (W := A) (B := B) (z p)
  refine ⟨⨆ p, J p, Submodule.fg_iSup _ hJ, fun S _ _ ψ P' h ↦ ?_⟩
  have hzP (p) : algebraMap _ P' (Algebra.TensorProduct.map ψ (AlgHom.id k A) (z p)) =
      ∑ l, (h.mapRows (x p.1) : Fin D.n → P') l * (h.mapRows (v p.2) : Fin D.n → P') (D.σ l) := by
    rw [← h.map_algebraMap, hz, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ map_mul h.toAlgHom _ _
  have h₁ : (∀ z ∈ ⨆ p, J p, ψ z = 0) ↔
      ∀ p, Algebra.TensorProduct.map ψ (AlgHom.id k A) (z p) = 0 := by
    simp only [← TwoChartCurve.rTensor_eq_map, hJz]
    exact ⟨fun h p z hz ↦ h z (Submodule.mem_iSup_of_mem p hz), fun h z hz ↦
      (iSup_le h : ⨆ p, J p ≤ RingHom.ker ψ) hz⟩
  have h₂ : (∀ j i, D.block i ≠ D.frameBlock j → (h.mapRows (v j) : Fin D.n → P') i = 0) ↔
      ∀ j, (h.mapRows (x j) : Fin D.n → P') = 0 := forall_congr' fun j ↦ by
    rw [← D.rowComponent_eq_self_iff, map_sub, D.mapRows_rowComponent, Submodule.coe_eq_zero,
      sub_eq_zero, eq_comm]
  rw [h₁, h₂]
  have := P'.isTorsor.faithfullyFlat
  refine ⟨fun h0 p ↦ FaithfulSMul.algebraMap_injective _ P' ?_, fun h0 j ↦ ?_⟩
  · rw [hzP, h0, map_zero]
    simp
  · obtain ⟨W, hW⟩ := AffineTorsor.exists_inverse_paired (σ := D.σ) D.isComatrix
      (h.span_mapRows_eq_top D.isComatrix hv)
    have hx : Matrix.vecMul (h.mapRows (x j) : Fin D.n → P')
        (Matrix.of fun l i ↦ (h.mapRows (v i) : Fin D.n → P') (D.σ l)) = 0 := funext fun i ↦ by
      exact (hzP (j, i)).symm.trans (by rw [h0, map_zero]; rfl)
    rw [← Matrix.vecMul_one (h.mapRows (x j) : Fin D.n → P'), ← hW, ← Matrix.vecMul_vecMul, hx,
      Matrix.zero_vecMul]

end Blocks

variable [IsAlgClosed k] [CharZero k]

/-- A power of the determinant is a multiple of the minors on both charts. -/
theorem exists_pow_theta_mem {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    {G₀ : Matrix (Fin D.a) (Fin D.a) (R ⊗[k] C.A₀)} {G₁ : Matrix (Fin D.a) (Fin D.a) (R ⊗[k] C.A₁)}
    (hG : C.IsTwistedMatrix (2 * D.m) G₀ G₁)
    (hn : ∀ f g : Fin (D.n + 1) → Fin D.a, (G₀.submatrix f g).det = 0)
    (l : Fin (D.r * D.e) → Fin D.r → k) :
    ∃ N : ℕ, algebraMap R (R ⊗[k] C.A₀) (D.theta l l G₀ ^ N) ∈ Ideal.span (Set.range
        fun p : (Fin D.n → Fin D.a) × (Fin D.n → Fin D.a) ↦ (G₀.submatrix p.1 p.2).det) ∧
      algebraMap R (R ⊗[k] C.A₁) (D.theta l l G₀ ^ N) ∈ Ideal.span (Set.range
        fun p : (Fin D.n → Fin D.a) × (Fin D.n → Fin D.a) ↦ (G₁.submatrix p.1 p.2).det) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  obtain ⟨s, hs, hsK⟩ := TwoChartCurve.exists_rankLocus hG D.n
  let I : Ideal R := Ideal.span s
  have : Algebra.FiniteType k (R ⧸ I) :=
    .of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  obtain ⟨N, hN⟩ := HopfPoint.isNilpotent_of_forall_algHom_eq_zero (k := k) k
    (c := Ideal.Quotient.mk I (D.theta l l G₀)) fun φ ↦ by
      by_contra hφ
      let ψ := φ.comp (Ideal.Quotient.mkₐ k I)
      have hθ : D.theta l l (G₀.map (Algebra.TensorProduct.map ψ (AlgHom.id k C.A₀))) ≠ 0 := by
        rw [theta_map]
        exact hφ
      obtain ⟨h₀, h₁⟩ := D.span_minors_eq_top (hG.map ψ) (fun f g ↦ by
        rw [Matrix.submatrix_map, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, hn, map_zero]) hθ
      obtain ⟨g, hg, hne⟩ := hsK k ψ h₀ h₁
      exact hne ((congrArg φ (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hg))).trans
        (map_zero φ))
  rw [← map_pow] at hN
  have hI := Ideal.Quotient.eq_zero_iff_mem.1 hN
  have hle {B : Type u} [CommRing B] [Algebra R B] {J : Ideal B}
      (h : ∀ g ∈ s, algebraMap R B g ∈ J) : algebraMap R B (D.theta l l G₀ ^ N) ∈ J :=
    (Ideal.span_le.2 h : I ≤ J.comap (algebraMap R B)) hI
  exact ⟨N, hle fun g hg ↦ (hs g hg).1, hle fun g hg ↦ (hs g hg).2⟩

/-- **Generating sections with an invertible determinant are a frame** over all parameters of finite
type. -/
theorem isFrame_of_isUnit_theta {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    {T : TwoChartTorsor H C R} {w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c}
    (hw : ∀ i, w i ∈ T.sections D.c D.m) (hgen : T.IsGenerating w)
    {G₀ : Matrix (Fin D.a) (Fin D.a) (R ⊗[k] C.A₀)} {G₁ : Matrix (Fin D.a) (Fin D.a) (R ⊗[k] C.A₁)}
    (hG : T.IsGram D.σ w G₀ G₁) {l : Fin (D.r * D.e) → Fin D.r → k}
    (hθ : IsUnit (D.theta l l G₀)) :
    Function.Surjective (T.cech D.c (D.m - 1)) ∧ T.IsFrame D.c D.m w := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  obtain ⟨s, hs, hsK⟩ := TwoChartTorsor.exists_frameLocus D.isComatrix hw
  let I : Ideal R := Ideal.span s
  have : Algebra.FiniteType k (R ⧸ I) :=
    .of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  have hI : Ideal.span (s : Set R) = ⊤ := by
    obtain ⟨N, hN⟩ := HopfPoint.isNilpotent_of_forall_algHom_eq_zero (k := k) k (c := (1 : R ⧸ I))
      fun φ ↦ by
        obtain ⟨T₀, ⟨h₀⟩⟩ := T.exists_hom (φ.comp (Ideal.Quotient.mkₐ k I))
        obtain ⟨h₁, h₂⟩ := D.isFrame_of_theta_ne_zero (l := l)
          (fun i ↦ h₀.mapPair_mem_sections (hw i)) (h₀.isGenerating D.isComatrix hgen) (hG.map h₀)
          (by rw [theta_map]; exact (hθ.map _).ne_zero)
        obtain ⟨g, hg, hne⟩ := hsK k _ T₀ h₀ h₁ h₂
        exact (hne ((congrArg φ (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hg))).trans
          (map_zero φ))).elim
    rw [one_pow] at hN
    exact (Ideal.eq_top_iff_one I).2 (Ideal.Quotient.eq_zero_iff_mem.1 hN)
  have hloc : ∀ r ∈ (s : Set R), ∃ (T' : TwoChartTorsor H C (Localization.Away r))
      (h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R (Localization.Away r)) T T'),
      Function.Surjective (T'.cech D.c (D.m - 1)) ∧ T'.IsFrame D.c D.m (h.mapPair ∘ w) := by
    intro r hr
    obtain ⟨T', ⟨h⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k R (Localization.Away r))
    exact ⟨T', h, hs r hr _ _ T' h (IsLocalization.Away.algebraMap_isUnit r)⟩
  have hT : Function.Surjective (T.cech D.c (D.m - 1)) :=
    LanglandsSpectral.surjective_cech_of_span D.isComatrix hI fun r hr ↦ by
      obtain ⟨T', h, h₁, -⟩ := hloc r hr
      exact ⟨T', h, h₁⟩
  refine ⟨hT, LanglandsSpectral.isFrame_of_span D.isComatrix hI
    (TwoChartTorsor.surjective_cech_mono hT (by omega)) hw fun r hr ↦ ?_⟩
  obtain ⟨T', h, -, h₂⟩ := hloc r hr
  exact ⟨T', h, h₂⟩

/-- **The bundles with an invertible determinant and a frame are an affine scheme.** -/
theorem exists_isUniversal [Algebra.FiniteType k H] {μ : H →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) (l : Fin (D.r * D.e) → Fin D.r → k) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (U : TwoChartTorsor H C B)
      (v : Fin D.a → U.P₀.rows D.c × U.P₁.rows D.c),
      Algebra.FinitePresentation k B ∧ D.IsUniversal l U v := by
  obtain ⟨P, _, _, _, G₀, G₁, hG, hGn, huniv⟩ := C.exists_matrixAlgebra (2 * D.m) D.a (D.n + 1)
  have hext : ∀ (R : Type u) [CommRing R] [Algebra k R] (χ χ' : P →ₐ[k] R),
      G₀.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₀)) =
        G₀.map (Algebra.TensorProduct.map χ' (AlgHom.id k C.A₀)) →
      G₁.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₁)) =
        G₁.map (Algebra.TensorProduct.map χ' (AlgHom.id k C.A₁)) → χ = χ' := by
    intro R _ _ χ χ' e₀ e₁
    refine (huniv R _ _ (hG.map χ') fun f f' ↦ ⟨?_, ?_⟩).unique ⟨e₀, e₁⟩ ⟨rfl, rfl⟩ <;>
      rw [Matrix.submatrix_map, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
    · rw [(hGn f f').1, map_zero]
    · rw [(hGn f f').2, map_zero]
  obtain ⟨N, hN₀, hN₁⟩ := D.exists_pow_theta_mem hG (fun f g ↦ (hGn f g).1) l
  obtain ⟨B, _, _, κ, U, v, _, hκ, hv, hgen, hgram, hB⟩ :=
    ClassicalLanglands.BunG.exists_gramAlgebra_away D.isSelfPairing D.isComatrix hμ D.adjoin_eq_top
      hG hGn (g := D.theta l l G₀ * D.theta l l G₀ ^ N)
      (by rw [map_mul]; exact Ideal.mul_mem_left _ _ hN₀)
      (by rw [map_mul]; exact Ideal.mul_mem_left _ _ hN₁)
  have hU : IsGramFamily D.σ D.m G₀ G₁ _ κ U v := ⟨hκ, hv, hgen, hgram, hB⟩
  -- The sections lie in their blocks over a closed part of the parameters.
  obtain ⟨J₀, hJ₀, h₀⟩ := D.exists_blockIdeal_chart hgen.1
  obtain ⟨J₁, hJ₁, h₁⟩ := D.exists_blockIdeal_chart hgen.2
  let J := J₀ ⊔ J₁
  let mk := Ideal.Quotient.mkₐ k J
  have hfp : Algebra.FinitePresentation k (B ⧸ J) := .quotient (Submodule.FG.sup hJ₀ hJ₁)
  obtain ⟨V, ⟨h⟩⟩ := U.exists_hom mk
  have hmk : ∀ z ∈ J, mk z = 0 := fun z hz ↦ Ideal.Quotient.eq_zero_iff_mem.2 hz
  have hGV := hgram.map_comp h
  have hθ : IsUnit (D.theta l l
      (G₀.map (Algebra.TensorProduct.map (mk.comp κ) (AlgHom.id k C.A₀)))) := by
    rw [theta_map]
    rw [map_mul] at hκ
    exact (isUnit_of_mul_isUnit_left hκ).map mk
  obtain ⟨hV, hv'⟩ := D.isFrame_of_isUnit_theta (fun i ↦ h.mapPair_mem_sections (hv i))
    (h.isGenerating D.isComatrix hgen) hGV hθ
  refine ⟨B ⧸ J, inferInstance, inferInstance, V, fun j ↦ h.mapPair (v j), hfp,
    ⟨hV, hv', ?_, ?_, ?_⟩, fun S _ _ T w hw ↦ ?_⟩
  · exact (h₀ _ mk V.P₀ h.hom₀).2 fun z hz ↦ hmk z (Ideal.mem_sup_left hz)
  · exact (h₁ _ mk V.P₁ h.hom₁).2 fun z hz ↦ hmk z (Ideal.mem_sup_right hz)
  · intro G₀' G₁' hG'
    rwa [← (hGV.unique hG').1]
  · have hwgen := ClassicalLanglands.BunG.TwoChartTorsor.isGenerating_of_isFrame D.isComatrix
      hw.surjective_cech hw.isFrame
    obtain ⟨χ, hχ⟩ := ClassicalLanglands.BunG.exists_isGram_point D.isSelfPairing hw.isFrame.mem
      (huniv S)
    have hu := hw.isUnit_theta _ _ hχ
    rw [theta_map] at hu
    obtain ⟨ψ, ⟨-, e, he⟩, -⟩ := hU.existsUnique S χ T w
      (by rw [map_mul, map_pow]; exact hu.mul (hu.pow N)) hw.isFrame.mem hwgen hχ
    have hψ : J ≤ RingHom.ker ψ := sup_le
      ((h₀ S ψ T.P₀ e.hom₀).1 fun j i hij ↦ by
        rw [← hw.fst_eq_zero j i hij, ← he j]
        rfl)
      ((h₁ S ψ T.P₁ e.hom₁).1 fun j i hij ↦ by
        rw [← hw.snd_eq_zero j i hij, ← he j]
        rfl)
    obtain ⟨e', he'⟩ := h.exists_factor (χ := Ideal.Quotient.liftₐ J ψ hψ)
      (AlgHom.ext fun _ ↦ rfl) e
    have hv'' (j) : e'.mapPair (h.mapPair (v j)) = w j :=
      (TwoChartTorsor.Hom.mapPair_comp _ _ _).symm.trans
        ((TwoChartTorsor.Hom.mapPair_congr he' _).trans (he j))
    refine ⟨_, ⟨e', hv''⟩, fun φ ⟨e₂, he₂⟩ ↦ Ideal.Quotient.algHom_ext k ?_⟩
    exact hU.eq_of_mapPair_eq hext D.isComatrix (e₂.comp h) (e'.comp h) fun j ↦
      (TwoChartTorsor.Hom.mapPair_comp _ _ _).trans ((he₂ j).trans ((hv'' j).symm.trans
        (TwoChartTorsor.Hom.mapPair_comp _ _ _).symm))

end BundleQuotient.Setting
