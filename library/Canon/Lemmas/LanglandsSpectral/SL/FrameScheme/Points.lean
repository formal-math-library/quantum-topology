import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.AwayGluing
import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.Lifts

/-!
# Points of the functions on the framed families

A point of the functions is the point of a family with generating sections when every classifying
point of a member over a change of parameters restricts to it.  Such points exist uniquely, and
the function of some member is invertible at them locally on the parameters.

See more: Faltings, *Stable G-bundles and projective connections*, §1.

## Main definitions

* `LanglandsSpectral.GramAtlas.IsPoint`: the point of a family.

## Main results

* `LanglandsSpectral.GramAtlas.span_range_gram_eq_top`: the members cover.
* `LanglandsSpectral.GramAtlas.exists_isPoint`, `LanglandsSpectral.GramAtlas.IsPoint.unique`:
  points exist uniquely.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor

universe u

namespace LanglandsSpectral.GramAtlas

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ} {C : TwoChartCurve k}
  {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} {m : ℤ} {a : ℕ}
  {D : GramAtlas C c σ m a}

/-- A map of families factors through a base change along the first of two maps of parameters,
with the same effect on pairs of sections. -/
theorem exists_factor_mapPair {R R' R'' : Type u} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] [CommRing R''] [Algebra k R''] {f : R →ₐ[k] R'} {χ : R' →ₐ[k] R''}
    {χ' : R →ₐ[k] R''} {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}
    {T'' : TwoChartTorsor H C R''} (h : Hom f T T') (hχ : χ' = χ.comp f) (g : Hom χ' T T'') :
    ∃ e : Hom χ T' T'', ∀ x : T.P₀.rows c × T.P₁.rows c,
      e.mapPair (h.mapPair x) = g.mapPair x := by
  obtain ⟨e, he⟩ := h.exists_factor (χ := χ) hχ g
  exact ⟨e, fun x ↦ (Hom.mapPair_comp _ _ _).symm.trans (Hom.mapPair_congr he x)⟩

variable {S : Type u} [CommRing S] [Algebra k S] {T : TwoChartTorsor H C S}
  {w : Fin a → T.P₀.rows c × T.P₁.rows c}

variable (D) in
/-- The map is the point of the family: classifying points of members over every change of
parameters restrict to it. -/
def IsPoint (x : D.functions →ₐ[k] S) (T : TwoChartTorsor H C S)
    (w : Fin a → T.P₀.rows c × T.P₁.rows c) : Prop :=
  ∀ (i : D.ι) (S' : Type u) [CommRing S'] [Algebra k S'] (f : S →ₐ[k] S')
    (T' : TwoChartTorsor H C S') (h : Hom f T T') (ψ : D.B i →ₐ[k] S'),
    D.Classifies i ψ T' (h.mapPair ∘ w) → ψ.comp (D.proj i) = f.comp x

/-- Points are natural. -/
theorem IsPoint.map {x : D.functions →ₐ[k] S} (hx : D.IsPoint x T w) {S' : Type u} [CommRing S']
    [Algebra k S'] {f : S →ₐ[k] S'} {T' : TwoChartTorsor H C S'} (h : Hom f T T') :
    D.IsPoint (f.comp x) T' (h.mapPair ∘ w) := fun i S'' _ _ f' T'' h' ψ hψ ↦ by
  rw [← AlgHom.comp_assoc]
  refine hx i S'' (f'.comp f) T'' (h'.comp h) ψ ?_
  rwa [show (h'.comp h).mapPair ∘ w = h'.mapPair ∘ (h.mapPair ∘ w) from
    funext fun l ↦ Hom.mapPair_comp _ _ _]

variable {χ : D.P →ₐ[k] S}
  (hG : T.IsGram σ w (D.G₀.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₀)))
    (D.G₁.map (Algebra.TensorProduct.map χ (AlgHom.id k C.A₁))))
  (hc : FDComod.IsComatrix (k := k) c) (hw : ∀ l, w l ∈ T.sections c m)
  (hgen : T.IsGenerating w)

include hG hc hgen in
/-- **The members cover**: their functions generate the unit ideal at every Gram matrix of
generating sections. -/
theorem span_range_gram_eq_top : Ideal.span (Set.range fun i ↦ χ (D.g i)) = ⊤ := by
  by_contra hne
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hne
  let := Ideal.Quotient.field p
  obtain ⟨T', ⟨h⟩⟩ := T.exists_hom (Ideal.Quotient.mkₐ k p)
  have hgen' := h.isGenerating hc hgen
  have hG' := hG.map_comp h
  obtain ⟨i, hi⟩ := D.cover (S ⧸ p) _
    (HopfAlgebra.AffineTorsor.span_det_gram_eq_top hG'.1 hc hgen'.1)
    (HopfAlgebra.AffineTorsor.span_det_gram_eq_top hG'.2 hc hgen'.2)
  exact hi (Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ⟨i, rfl⟩)))

include hG hc hw hgen in
/-- Over the part where a member is invertible the family has a classifying point. -/
theorem exists_classifies_away (i : D.ι) :
    ∃ (V : TwoChartTorsor H C (Localization.Away (χ (D.g i))))
      (h : Hom (IsScalarTower.toAlgHom k S (Localization.Away (χ (D.g i)))) T V)
      (ψ : D.B i →ₐ[k] Localization.Away (χ (D.g i))), D.Classifies i ψ V (h.mapPair ∘ w) := by
  obtain ⟨V, ⟨h⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k S (Localization.Away (χ (D.g i))))
  obtain ⟨ψ, hψ, -⟩ := D.existsUnique_classifies hc i
    (fun l ↦ h.mapPair_mem_sections (hw l)) (h.isGenerating hc hgen) (hG.map_comp h)
    (IsLocalization.Away.algebraMap_isUnit (χ (D.g i)))
  exact ⟨V, h, ψ, hψ⟩

include hG hc hw hgen in
/-- The point lies over the Gram matrices. -/
theorem IsPoint.comp_toFunctions {x : D.functions →ₐ[k] S} (hx : D.IsPoint x T w) :
    x.comp D.toFunctions = χ :=
  ext_away (span_range_gram_eq_top hG hc hgen) fun i ↦ by
    obtain ⟨V, h, ψ, hψ⟩ := exists_classifies_away hG hc hw hgen i
    rw [← AlgHom.comp_assoc, ← hx i _ _ V h ψ hψ, AlgHom.comp_assoc, proj_comp_toFunctions]
    exact hψ.comp_eq (hG.map_comp h)

include hG hc hw hgen in
/-- **Points are unique.** -/
theorem IsPoint.unique {x x' : D.functions →ₐ[k] S} (hx : D.IsPoint x T w)
    (hx' : D.IsPoint x' T w) : x = x' :=
  ext_away (span_range_gram_eq_top hG hc hgen) fun i ↦ by
    obtain ⟨V, h, ψ, hψ⟩ := exists_classifies_away hG hc hw hgen i
    exact (hx i _ _ V h ψ hψ).symm.trans (hx' i _ _ V h ψ hψ)

include hG hc hw hgen in
/-- **Points exist.** -/
theorem exists_isPoint : ∃ x : D.functions →ₐ[k] S, D.IsPoint x T w := by
  choose V hV ψ hψ using exists_classifies_away hG hc hw hgen
  obtain ⟨x, hx⟩ := exists_glue_away (span_range_gram_eq_top hG hc hgen)
    (fun i ↦ (ψ i).comp (D.proj i)) fun i j S' _ _ φ φ' he ↦ by
      obtain ⟨W, ⟨hW⟩⟩ := T.exists_hom
        (φ.comp (IsScalarTower.toAlgHom k S (Localization.Away (χ (D.g i)))))
      obtain ⟨e, he'⟩ := exists_factor_mapPair (c := c) (hV i) rfl hW
      obtain ⟨e', he''⟩ := exists_factor_mapPair (c := c) (hV j) he hW
      have hi : D.Classifies i (φ.comp (ψ i)) W (hW.mapPair ∘ w) := by
        rw [show hW.mapPair ∘ w = e.mapPair ∘ ((hV i).mapPair ∘ w) from
          funext fun l ↦ (he' (w l)).symm]
        exact (hψ i).map e
      have hj : D.Classifies j (φ'.comp (ψ j)) W (hW.mapPair ∘ w) := by
        rw [show hW.mapPair ∘ w = e'.mapPair ∘ ((hV j).mapPair ∘ w) from
          funext fun l ↦ (he'' (w l)).symm]
        exact (hψ j).map e'
      exact AlgHom.ext fun y ↦ apply_eq_of_classifies y hi hj
  refine ⟨x, fun i S' _ _ f T' h ψ' hψ' ↦ ?_⟩
  have hu : IsUnit (f (χ (D.g i))) := by
    rw [← AlgHom.comp_apply, ← hψ'.comp_eq (hG.map_comp h), AlgHom.comp_apply]
    exact (D.isGramFamily i).isUnit.map ψ'
  let f' : Localization.Away (χ (D.g i)) →ₐ[k] S' := IsLocalization.Away.liftAlgHom _ hu
  have hf : f'.comp (IsScalarTower.toAlgHom k S _) = f :=
    liftAlgHom_comp_toAlgHom (χ (D.g i)) hu
  obtain ⟨e, he⟩ := exists_factor_mapPair (c := c) (hV i) hf.symm h
  have hi : D.Classifies i (f'.comp (ψ i)) T' (h.mapPair ∘ w) := by
    rw [show h.mapPair ∘ w = e.mapPair ∘ ((hV i).mapPair ∘ w) from
      funext fun l ↦ (he (w l)).symm]
    exact (hψ i).map e
  rw [hψ'.unique hi hc, ← hf, AlgHom.comp_assoc, AlgHom.comp_assoc, hx i]

end LanglandsSpectral.GramAtlas

end
