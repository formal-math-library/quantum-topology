import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.Basic
import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.Families
import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.Locality

/-!
# Existence of the schemes of framed families

The families with generating sections met by a member of a Gram atlas are the points of the
functions on them at which the functions of the members generate the unit ideal; those with frames
are cut out by the functions extending the frame loci of the universal families.

Original citation: Faltings, Stable G-bundles and projective connections.
See more: Wang, The moduli stack of G-bundles, arXiv:1104.4828, Section 4.1, Lemma 4.1.10 (after
Faltings, 1993).

## Main results

* `LanglandsSpectral.exists_frameScheme`: schemes of framed families exist.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (IsSelfPairing)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor

universe u

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ} {C : TwoChartCurve k}
  {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} {m : ℤ} {a : ℕ}

namespace GramAtlas

variable (D : GramAtlas C c σ m a) {t : ∀ i, Finset (D.B i)}
  {N : (i : D.ι) × t i → ℕ} {y : (i : D.ι) × t i → D.functions}
  (hy : ∀ p, D.proj p.1 (y p) = D.κ p.1 (D.g p.1) ^ N p * p.2)
  (hc : FDComod.IsComatrix (k := k) c) {S : Type u} [CommRing S] [Algebra k S]
  {T : TwoChartTorsor H C S} {w : Fin a → T.P₀.rows c × T.P₁.rows c}
  {x : D.functions →ₐ[k] S} (hx : D.IsPoint x T w)

include hy hc hx in
/-- At the point of a framed family the functions extending the frame loci generate the unit
ideal. -/
theorem span_frameLocus_eq_top
    (htK : ∀ (i : D.ι) (K : Type u) [Field K] [Algebra k K] (f₀ : D.B i →ₐ[k] K)
      (T₀ : TwoChartTorsor H C K) (h₀ : Hom f₀ (D.U i) T₀),
      Function.Surjective (T₀.cech c (m - 1)) → T₀.IsFrame c m (h₀.mapPair ∘ D.v i) →
        ∃ g' ∈ t i, f₀ g' ≠ 0)
    (hT : Function.Surjective (T.cech c (m - 1))) (hw : T.IsFrame c m w) :
    Ideal.span (Set.range (x ∘ fun p : (i : D.ι) × t i ↦ D.toFunctions (D.g p.1) * y p)) = ⊤ := by
  by_contra hne
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hne
  let := Ideal.Quotient.field p
  obtain ⟨T', ⟨h⟩⟩ := T.exists_hom (Ideal.Quotient.mkₐ k p)
  have hgen := isGenerating_of_isFrame hc hT hw
  obtain ⟨χ, hG⟩ := D.exists_isGram S T w hw.mem
  have hgen' := h.isGenerating hc hgen
  have hG' := hG.map_comp h
  obtain ⟨i, hi⟩ := D.cover (S ⧸ p) _
    (HopfAlgebra.AffineTorsor.span_det_gram_eq_top hG'.1 hc hgen'.1)
    (HopfAlgebra.AffineTorsor.span_det_gram_eq_top hG'.2 hc hgen'.2)
  obtain ⟨ψ, hψ, -⟩ := D.existsUnique_classifies hc i (fun l ↦ h.mapPair_mem_sections (hw.mem l))
    hgen' hG' (IsUnit.mk0 _ hi)
  have hpt := hx i _ _ T' h ψ hψ
  obtain ⟨g, hg⟩ := hψ
  obtain ⟨g', hg', hne'⟩ := htK i (S ⧸ p) ψ T' g (h.surjective_cech hc hT) (by
    rw [show g.mapPair ∘ D.v i = h.mapPair ∘ w from funext hg]
    exact h.isFrame hc (surjective_cech_mono hT (by omega)) hw)
  have e₁ := DFunLike.congr_fun hpt (D.toFunctions (D.g i))
  have e₂ := DFunLike.congr_fun hpt (y ⟨i, g', hg'⟩)
  rw [AlgHom.comp_apply, hy ⟨i, g', hg'⟩, map_mul, map_pow] at e₂
  have hu : IsUnit (ψ (D.κ i (D.g i))) := (D.isGramFamily i).isUnit.map ψ
  refine ((hu.mul ((hu.pow (N ⟨i, g', hg'⟩)).mul (IsUnit.mk0 _ hne'))).ne_zero) ?_
  rw [e₂, show ψ (D.κ i (D.g i)) = _ from e₁, AlgHom.comp_apply, AlgHom.comp_apply, ← map_mul,
    ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ⟨⟨i, g', hg'⟩, rfl⟩))

include hy hc hx in
/-- Where a function extending a frame locus is invertible the sections form a frame. -/
theorem isFrame_of_isUnit_frameLocus
    (ht : ∀ (i : D.ι), ∀ g' ∈ t i, ∀ (R' : Type u) [CommRing R'] [Algebra k R']
      (f : D.B i →ₐ[k] R') (T' : TwoChartTorsor H C R') (h : Hom f (D.U i) T'), IsUnit (f g') →
        Function.Surjective (T'.cech c (m - 1)) ∧ T'.IsFrame c m (h.mapPair ∘ D.v i))
    (hw : ∀ l, w l ∈ T.sections c m) (hgen : T.IsGenerating w) {χ : D.P →ₐ[k] S}
    (hG : T.IsGram σ w (D.G₀.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₀)))
      (D.G₁.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₁))))
    {L : Type u} [CommRing L] [Algebra k L] {q : S →ₐ[k] L} {T' : TwoChartTorsor H C L}
    (h : Hom q T T') (p : (i : D.ι) × t i)
    (hu : IsUnit (q (x (D.toFunctions (D.g p.1) * y p)))) :
    Function.Surjective (T'.cech c (m - 1)) ∧ T'.IsFrame c m (h.mapPair ∘ w) := by
  rw [map_mul, map_mul, IsUnit.mul_iff] at hu
  have hu₁ : IsUnit (q.comp χ (D.g p.1)) := by
    rw [← hx.comp_toFunctions hG hc hw hgen]
    exact hu.1
  obtain ⟨ψ, hψ, -⟩ := D.existsUnique_classifies hc p.1 (fun l ↦ h.mapPair_mem_sections (hw l))
    (h.isGenerating hc hgen) (hG.map_comp h) hu₁
  have hu₂ : IsUnit (ψ.comp (D.proj p.1) (y p)) := by
    rw [hx p.1 _ q T' h ψ hψ]
    exact hu.2
  rw [AlgHom.comp_apply, hy p, map_mul, IsUnit.mul_iff] at hu₂
  obtain ⟨g, hg⟩ := hψ
  rw [show h.mapPair ∘ w = g.mapPair ∘ D.v p.1 from funext fun l ↦ (hg l).symm]
  exact ht p.1 p.2.1 p.2.2 _ ψ T' g hu₂.2

include hy hc hx in
/-- Where the functions extending the frame loci generate the unit ideal the sections form a
frame. -/
theorem isFrame_of_span_frameLocus
    (ht : ∀ (i : D.ι), ∀ g' ∈ t i, ∀ (R' : Type u) [CommRing R'] [Algebra k R']
      (f : D.B i →ₐ[k] R') (T' : TwoChartTorsor H C R') (h : Hom f (D.U i) T'), IsUnit (f g') →
        Function.Surjective (T'.cech c (m - 1)) ∧ T'.IsFrame c m (h.mapPair ∘ D.v i))
    (hw : ∀ l, w l ∈ T.sections c m) (hgen : T.IsGenerating w)
    (hspan :
      Ideal.span (Set.range (x ∘ fun p : (i : D.ι) × t i ↦ D.toFunctions (D.g p.1) * y p)) = ⊤) :
    Function.Surjective (T.cech c (m - 1)) ∧ T.IsFrame c m w := by
  obtain ⟨χ, hG⟩ := D.exists_isGram S T w hw
  have key : ∀ r ∈ Set.range (x ∘ fun p : (i : D.ι) × t i ↦ D.toFunctions (D.g p.1) * y p),
      ∃ (T' : TwoChartTorsor H C (Localization.Away r))
        (h : Hom (IsScalarTower.toAlgHom k S (Localization.Away r)) T T'),
        Function.Surjective (T'.cech c (m - 1)) ∧ T'.IsFrame c m (h.mapPair ∘ w) := by
    intro r hr
    obtain ⟨T', ⟨h⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k S (Localization.Away r))
    obtain ⟨p, hp⟩ := hr
    refine ⟨T', h, D.isFrame_of_isUnit_frameLocus hy hc hx ht hw hgen hG h p ?_⟩
    rw [show x (D.toFunctions (D.g p.1) * y p) = r from hp]
    exact IsLocalization.Away.algebraMap_isUnit r
  have hT : Function.Surjective (T.cech c (m - 1)) := surjective_cech_of_span hc hspan fun r hr ↦ by
    obtain ⟨T', h, hT', -⟩ := key r hr
    exact ⟨T', h, hT'⟩
  refine ⟨hT, isFrame_of_span hc hspan (surjective_cech_mono hT (by omega)) hw fun r hr ↦ ?_⟩
  obtain ⟨T', h, -, hT'⟩ := key r hr
  exact ⟨T', h, hT'⟩

end GramAtlas

/-- **Schemes of framed families exist.** -/
theorem exists_frameScheme [Algebra.FiniteType k H] (hσ : IsSelfPairing c σ)
    (hc : FDComod.IsComatrix (k := k) c) {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤) (m : ℤ) (a : ℕ) :
    Nonempty (FrameScheme C c m a) := by
  obtain ⟨D⟩ := GramAtlas.exists_gramAtlas (C := C) hσ hc hμ htop m a
  have hN : ∀ i, IsNoetherianRing (D.B i) := fun i ↦
    haveI := D.finitePresentation i
    Algebra.FiniteType.isNoetherianRing k (D.B i)
  choose t ht htK using fun i ↦
    haveI := hN i
    exists_frameLocus (m := m) (T := D.U i) hc (D.isGramFamily i).mem
  choose N y hy using fun p : (i : D.ι) × t i ↦ D.exists_proj_eq hc p.1 p.2.1
  exact ⟨{
    A := D.functions
    ι := (i : D.ι) × t i
    f := fun p ↦ D.toFunctions (D.g p.1) * y p
    finitePresentation := fun p ↦ D.finitePresentation_away hc p.1 p.2.1 (hy p)
    IsPoint := fun x T w ↦ D.IsPoint x T w
    map := fun h hx ↦ hx.map h
    existsUnique_point := fun {S _ _ T w} hT hw ↦ by
      obtain ⟨χ, hG⟩ := D.exists_isGram S T w hw.mem
      have hgen := isGenerating_of_isFrame hc hT hw
      obtain ⟨x, hx⟩ := GramAtlas.exists_isPoint hG hc hw.mem hgen
      exact ⟨x, hx, fun x' hx' ↦ hx'.unique hG hc hw.mem hgen hx⟩
    span_eq_top := fun hT hw hx ↦ D.span_frameLocus_eq_top hy hc hx htK hT hw
    exists_family := fun {S _ _} x hx ↦ by
      obtain ⟨T, w, hw, hgen, hpt, -⟩ := D.exists_family hσ hc hμ htop (x := x) (eq_top_iff.2
        (hx.ge.trans (Ideal.span_le.2 (Set.range_subset_iff.2 fun p ↦ by
          rw [Function.comp_apply, map_mul]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨p.1, rfl⟩)))))
      exact ⟨T, w, (D.isFrame_of_span_frameLocus hy hc hpt ht hw hgen hx).1,
        (D.isFrame_of_span_frameLocus hy hc hpt ht hw hgen hx).2, hpt⟩
    exists_hom := fun {S S' _ _ _ _} g {x T w T' w'} hT hw hx hT' hw' hx' ↦ by
      have hgen := isGenerating_of_isFrame hc hT hw
      obtain ⟨χ, hG⟩ := D.exists_isGram S T w hw.mem
      have hspan : Ideal.span (Set.range fun i ↦ x (D.toFunctions (D.g i))) = ⊤ := by
        rw [← GramAtlas.span_range_gram_eq_top hG hc hgen, ← hx.comp_toFunctions hG hc hw.mem hgen]
        rfl
      obtain ⟨T₀, w₀, -, -, -, huniv⟩ := D.exists_family hσ hc hμ htop (x := x) hspan
      obtain ⟨h₀, hh₀⟩ := huniv S (AlgHom.id k S) T w hw.mem hgen ((AlgHom.id_comp x).symm ▸ hx)
      obtain ⟨h, hh⟩ := huniv S' g T' w' hw'.mem (isGenerating_of_isFrame hc hT' hw') hx'
      obtain ⟨e, he⟩ := GramAtlas.exists_factor_mapPair (c := c) h₀ (AlgHom.comp_id g).symm h
      exact ⟨e, fun l ↦ by rw [← hh₀ l, he, hh l]⟩
    hom_eq := fun hT hw h h' he ↦
      Hom.eq_of_mapPair_eq hc htop (isGenerating_of_isFrame hc hT hw) h h' he }⟩

end LanglandsSpectral

end
