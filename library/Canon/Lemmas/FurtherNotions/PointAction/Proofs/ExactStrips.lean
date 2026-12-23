/-
Flat framed links with given numbers of strips, beside other framed links.
-/
import Canon.Lemmas.FurtherNotions.ColouredCylinder.Proofs.ColourSpan
import Canon.Lemmas.FurtherNotions.FlatCrossing.Proofs.StripRing

/-!
# Exact numbers of strips

Let a linear map on the skeins of a thickened punctured surface vanish on the radical, and let given
framed links with coefficients stand beside flat links close to the marked points.  Suppose that a
ring round the strips near a marked point then multiplies the value by the scalar of a colour of the
theory.  All values of the map are combinations of those on the given links beside flat links whose
numbers of strips are exactly these colours.

## Main results

* `FurtherNotions.PointAction.map_sum_mk_union_mem_span_isFlat`: for flat links in a 3-manifold.
* `FurtherNotions.PointAction.map_mem_span_isFlat`: for the skeins of a thickened punctured surface.
-/

open scoped Manifold ContDiff
open Function FurtherNotions.FlatCrossing FurtherNotions.MarkedPoints QuantumRep Set Skein

noncomputable section

namespace FurtherNotions.PointAction

/-- The eigenvalue of a loop round a row of strands is the scalar of their number. -/
theorem loopEigen_eq_peripheralValue (A : ℂˣ) (n : ℕ) :
    Canon.Skein.Encircling.loopEigen A n = peripheralValue (A : ℂ) n := by
  rw [Canon.Skein.Encircling.loopEigen, peripheralValue, Units.val_inv_eq_inv_val]
  ring

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (hE : Module.finrank ℝ E = 3) {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [SecondCountableTopology M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {A : ℂˣ} {p : ℕ}
  (hA : orderOf A = 2 * p) {ι : Type*} [Finite ι] {B a m r : ℝ} (ha : 0 < a) (haB : a < B)
  {e : ι → ℂ × ℝ → M} (he : IsTubes I (annulus ×ˢ Ioo (-B) B) e) (hr : 0 < r) (hm : 0 < m - r)
  (hm1 : m + r < 1) {V : Set M} (hV : IsOpen V) (heV : ∀ i, ∀ q ∈ annulus ×ˢ Ioo (-B) B, e i q ∈ V)
  (hVQ : ∀ K ⊆ V, IsCompact K → ∃ Q ⊆ annulus, IsCompact Q ∧
    ∀ i, ∀ v ∈ annulus, ∀ z ∈ Ioo (-B) B, e i (v, z) ∈ K → v ∈ Q)
  {N : ι → ℕ} {J : FramedLink I M} (hJ : IsFlat annulus e a m r N J) (hJV : (J : Set M) ⊆ V)
include hE hA ha haB he hr hm hm1 hV heV hVQ hJ hJV

/-- **Exact numbers of strips beside other framed links** `L k` with the coefficients `w k`.  Let a
ring round the strips in the tube `i` multiply the value of these links beside a flat link by the
scalar of the colour `n i`.  Then numbers of strips which are colours can be made equal to `n`. -/
theorem map_sum_mk_union_mem_span_isFlat {σ : Type*} {s : Finset σ} (w : σ → ℂ)
    {L : σ → FramedLink I M} (hL : ∀ k ∈ s, Disjoint (L k : Set M) V) {F : Type*} [AddCommGroup F]
    [Module ℂ F] (ρ : SkeinModule o ℂ A →ₗ[ℂ] F) {n : ι → ℕ} (hn : ∀ i, n i ∈ theoryColours p)
    {ζ : ℝ} (hζ : 0 < ζ) (hζa : 3 * ζ ≤ a)
    (hρ : ∀ (N : ι → ℕ) (J s' : FramedLink I M) (i : ι), IsFlat annulus e a m r N J →
      (J : Set M) ⊆ V → IsStripRing e m r ζ i (s' : Set M) → Disjoint (J : Set M) s' →
        ρ (∑ k ∈ s, w k • SkeinModule.mk o ℂ A ((L k).union (J.union s'))) =
          peripheralValue (A : ℂ) (n i) • ρ (∑ k ∈ s, w k • SkeinModule.mk o ℂ A ((L k).union J)))
    (hN : ∀ i, N i ∈ theoryColours p) :
    ρ (∑ k ∈ s, w k • SkeinModule.mk o ℂ A ((L k).union J)) ∈ Submodule.span ℂ
      ((fun J' => ρ (∑ k ∈ s, w k • SkeinModule.mk o ℂ A ((L k).union J'))) ''
        {J' | (J' : Set M) ⊆ V ∧ IsFlat annulus e a m r n J'}) := by
  obtain ⟨U, hVU, Φ, hΦ, -⟩ := exists_besideMap o A w hL
  have hmD : ∀ u ∈ Icc (m - r) (m + r), (u : ℂ) ∈ annulus := fun u => ofReal_mem_annulus hm hm1
  obtain ⟨e', he'T, he'⟩ := he.exists_opens (U := U) (isOpen_annulus.prod isOpen_Ioo)
    ⟨((m : ℝ), 0), hmD m ⟨by linarith, by linarith⟩, by constructor <;> linarith⟩ fun i q hq =>
      hVU (heV i q hq)
  have he'a : ∀ i, ∀ v ∈ annulus, ∀ z ∈ Icc (-a) a, (e' i (v, z) : M) = e i (v, z) :=
    fun i v hv z hz => he' i (v, z) ⟨hv, by linarith [hz.1], hz.2.trans_lt haB⟩
  obtain ⟨J₁, hJ₁, hJ₁f⟩ := hJ.exists_opens hr hmD he'a (hJV.trans hVU)
  have hmap : ∀ J' : FramedLink I U, Subtype.val '' (J' : Set U) = J'.map Subtype.val := fun J' =>
    (FramedLink.coe_map contMDiff_subtype_val Subtype.val_injective
      (o.restrictOpens_preserves U) J').symm
  rw [← hΦ J₁ J hJ₁]
  refine SetLike.le_def.1 (Submodule.span_le.2 ?_) (map_mk_mem_span_isFlat (o.restrictOpens U) hE ha
    haB he'T hr hm hm1 (hV.preimage continuous_subtype_val) (fun i q hq => ?_)
    (fun K hKV hK => ?_) hJ₁f ?_ hζ hζa (ρ ∘ₗ Φ) (S := theoryColours p) hn ?_ ?_
    (fun N₁ J' s' i hJ' hJ'V hs' hd => ?_) hN)
  · rintro _ ⟨J', ⟨hJ'V, hJ'⟩, rfl⟩
    exact Submodule.subset_span ⟨J'.map Subtype.val, ⟨hmap J' ▸ image_subset_iff.2 hJ'V,
      hJ'.of_opens hr hmD he'a (hmap J')⟩, congrArg ρ (hΦ J' _ (hmap J')).symm⟩
  · exact mem_preimage.2 ((he' i q hq).symm ▸ heV i q hq)
  · obtain ⟨Q, hQ, hQc, h⟩ := hVQ (Subtype.val '' K) (image_subset_iff.2 hKV)
      (hK.image continuous_subtype_val)
    exact ⟨Q, hQ, hQc, fun i v hv z hz hK => h i v hv z hz ⟨_, hK, he' i (v, z) ⟨hv, hz⟩⟩⟩
  · exact image_subset_iff.1 (hJ₁ ▸ hJV)
  · intro k hk
    rw [Finset.mem_coe, theoryColours] at hk ⊢
    split_ifs at hk ⊢
    · have := mem_colours.1 hk
      exact mem_colours.2 (by omega)
    · have := mem_evenColours.1 hk
      exact mem_evenColours.2 ⟨by simpa [Nat.even_add] using this.1, by omega⟩
  · intro k hk l hl h
    rw [loopEigen_eq_peripheralValue, loopEigen_eq_peripheralValue] at h
    refine injOn_peripheralValue ?_ hk hl h
    rw [← hA, ← orderOf_units]
    exact IsPrimitiveRoot.orderOf _
  · have hu : Subtype.val '' (J'.union s' : Set U) =
        ((J'.map Subtype.val).union (s'.map Subtype.val) : FramedLink I M) := by
      have hd' := (disjoint_image_iff Subtype.val_injective).2 hd
      rw [hmap, hmap] at hd'
      rw [FramedLink.coe_union hd, image_union, hmap, hmap, FramedLink.coe_union hd']
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hΦ _ _ hu, hΦ _ _ (hmap J'),
      loopEigen_eq_peripheralValue]
    refine hρ N₁ _ _ i (hJ'.of_opens hr hmD he'a (hmap J')) (hmap J' ▸ image_subset_iff.2 hJ'V) ?_
      (hmap J' ▸ hmap s' ▸ (disjoint_image_iff Subtype.val_injective).2 hd)
    obtain ⟨d, hdc, hdi, hdA, hdm, hs'⟩ := hs'
    refine ⟨d, hdc, hdi, hdA, hdm, ?_⟩
    rw [← hmap, hs', image_image]
    refine image_congr ?_
    rintro _ ⟨⟨v, -, hv⟩, hz⟩
    exact he' i _ ⟨hv ▸ hdA v, by linarith [hz.1], by linarith [hz.2]⟩

end General

section Surface

variable {S : BordismB.ClosedOrientedManifold 2} [ConnectedSpace S.carrier] {κ : Type*} [Finite κ]
  [Nonempty κ] {c : κ → S.carrier} {E : κ → ℂ → S.carrier}
  (hEl : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E i)) (hE0 : ∀ i, E i 0 = c i)
  {e : κ → ℂ × ℝ → punctured (range c) × ℝ}
  (heT : IsTubes ((𝓡 2).prod 𝓘(ℝ, ℝ)) (annulus ×ˢ univ) e)
  (he : ∀ i, ∀ v ∈ annulus, ∀ z, Prod.map Subtype.val id (e i (v, z)) = (E i v, z))
include hEl hE0 heT he

/-- **Flat links with given numbers of strips.**  Let a combination of framed links at heights
between `-a` and `a`, away from the marked points, not lie in the radical, and let a linear map `ρ`
vanish there.  If a ring round the strips near the marked point `i` multiplies the value of the
given links beside a flat link by the scalar of the colour `n i`, then all values of `ρ` are
combinations of those on the given links beside flat links with exactly `n i` strips there. -/
theorem map_mem_span_isFlat {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p)
    {a m r : ℝ} (ha : 0 < a) (hr : 0 < r) (hm : 0 < m - r) (hm1 : m + r < 1) {σ : Type*}
    {s : Finset σ} (w : σ → ℂ)
    {L : σ → FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (range c) × ℝ)}
    (hLa : ∀ k ∈ s, ∀ y ∈ L k, |y.2| ≤ a ∧ ∀ i, (y.1 : S.carrier) ∉ E i '' Metric.ball 0 1)
    (hL : ∑ k ∈ s, w k • SkeinModule.mk (ColouredCylinder.puncturedOrientation S (range c)) ℂ A
      (L k) ∉ radical (ColouredCylinder.puncturedOrientation S (range c)) A)
    {F : Type*} [AddCommGroup F] [Module ℂ F]
    (ρ : SkeinModule (ColouredCylinder.puncturedOrientation S (range c)) ℂ A →ₗ[ℂ] F)
    (hρ : radical (ColouredCylinder.puncturedOrientation S (range c)) A ≤ LinearMap.ker ρ)
    {n : κ → ℕ} (hn : ∀ i, n i ∈ theoryColours p) {ζ : ℝ} (hζ : 0 < ζ) (hζa : 3 * ζ ≤ a)
    (hring : ∀ (N : κ → ℕ)
      (J s' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (range c) × ℝ)) (i : κ),
      IsFlat annulus e a m r N J → (∀ y ∈ J, |y.2| ≤ a → ∃ i, ∃ v ∈ annulus, e i (v, y.2) = y) →
      IsStripRing e m r ζ i (s' : Set (punctured (range c) × ℝ)) →
      Disjoint (J : Set (punctured (range c) × ℝ)) s' →
        ρ (∑ k ∈ s, w k • SkeinModule.mk _ ℂ A ((L k).union (J.union s'))) =
          peripheralValue (A : ℂ) (n i) • ρ (∑ k ∈ s, w k • SkeinModule.mk _ ℂ A ((L k).union J)))
    (x : SkeinModule (ColouredCylinder.puncturedOrientation S (range c)) ℂ A) :
    ρ x ∈ Submodule.span ℂ
      ((fun J => ρ (∑ k ∈ s, w k • SkeinModule.mk _ ℂ A ((L k).union J))) ''
        {J | IsFlat annulus e a m r n J ∧
          ∀ y ∈ J, |y.2| ≤ a → ∃ i, ∃ v ∈ annulus, e i (v, y.2) = y}) := by
  set T := Submodule.span ℂ
    ((fun J => ρ (∑ k ∈ s, w k • SkeinModule.mk _ ℂ A ((L k).union J))) ''
      {J | IsFlat annulus e a m r n J ∧
        ∀ y ∈ J, |y.2| ≤ a → ∃ i, ∃ v ∈ annulus, e i (v, y.2) = y})
  refine (?_ : _ ≤ T.comap ρ) ((ColouredCylinder.radical_sup_span_colours_eq_top hEl hE0 heT he hp
    hA ha hr hm hm1 w hLa hL).ge (Submodule.mem_top (x := x)))
  refine sup_le (fun y hy => ?_) (Submodule.span_le.2 ?_)
  · rw [Submodule.mem_comap, LinearMap.mem_ker.1 (hρ hy)]
    exact T.zero_mem
  rintro _ ⟨J, N, hN, hJ, hJe, rfl⟩
  obtain ⟨B, haB, V, hV, hJV, heT', heV, hVQ, hVe⟩ := ColouredCylinder.exists_openTubes heT he hJe
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S.carrier
  refine SetLike.le_def.1 (Submodule.span_mono (image_mono fun J' hJ' => ?_))
    (map_sum_mk_union_mem_span_isFlat (by simp) hA ha haB heT' hr hm hm1 hV heV hVQ hJ hJV w
      (s := s) (L := L) (fun k hk => ?_) ρ hn hζ hζa
      (fun N J s' i hJ hJV => hring N J s' i hJ fun y hy => hVe y (hJV hy)) hN)
  · exact ⟨hJ'.2, fun y hy => hVe y (hJ'.1 hy)⟩
  · refine disjoint_left.2 fun y hy hyV => ?_
    obtain ⟨h1, h2⟩ := hLa k hk y hy
    obtain ⟨i, v, hv, h⟩ := hVe y hyV h1
    exact h2 i ⟨v, mem_ball_zero_iff.2 hv.2,
      (congrArg Prod.fst ((he i v hv y.2).symm.trans (congrArg _ h)))⟩

end Surface

end FurtherNotions.PointAction
