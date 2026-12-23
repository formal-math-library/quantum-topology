/-
Bundles over punctured four-orbifolds which are changed off the new ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.ConformalChange
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Basic

/-!
# Bundles over punctured four-orbifolds are those over the orbifold

A four-orbifold has ends in the place of some of its points.  If its bundle is changed off the ends,
then the points may be put in again: it is a bundle over the orbifold without these points.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.exists_isRelative_of`
-/

open Set
open FurtherProofs.InstantonKnot (formMap)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M M' : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] [TopologicalSpace M'] [OrbifoldSpace I M']
  [T2Space M'] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ ι : Type*} {N : κ → SliceDatum J} {N₀ : ι → SliceDatum J}
  {ε : κ → ℝ} {T : MetricFrame I M 4} {T' T₁' : MetricFrame I M' 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F₁' : QuaternionBundle T₁'}
  {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W : F.Ends N ε}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {C K : Set M}

/-- **Bundles which are the same as a puncture near its ends** are punctures. -/
theorem exists_isRelative_of (p : Puncture W' W j q K) (hC : IsClosed C)
    (hWC : ∀ x, 0 < W.time x → x ∈ C) (h' : F₁'.IsRelative F' (p.outer C)) :
    ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁) (h : F₁.IsRelative F C),
      Nonempty (Puncture (h'.ends W' (p.mem_outer hWC)) (h.ends W hWC) j q K) := by
  obtain ⟨T₁, F₁, U, B, b, L, hL, hLC, h1, h2, hB, hK, hU⟩ := p.isBundleMap.exists_isRelative
    p.source_eq p.isPositive p.factor_pos p.matrix_mul_transpose p.isClosed.isOpen_compl
      (fun y hy => p.eq_of_notMem hy) (p.isClosed_outer hC) h'
  have h : F₁.IsRelative F C := h1.mono fun x hx => by
    rintro ⟨y, hy, rfl⟩
    exact disjoint_left.1 hLC hy (.inl hx)
  have hpos := (h'.isIdentification_frame.isPositive.trans p.isPositive).trans
    h.isIdentification_frame.symm.isPositive
  rw [OpenPartialHomeomorph.refl_trans, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.trans_refl] at hpos
  have hx (y : M') : y ∈ j.source := p.source_eq ▸ mem_univ y
  have hj : Continuous j := continuousOn_univ.1 (p.source_eq ▸ j.continuousOn)
  refine ⟨T₁, F₁, h, ⟨{ p with
    isPositive := hpos
    turn := U
    matrix := B
    shift := b
    isBundleMap := h2
    isIdentification := ((h2.restrOpen (p.isClosed.isOpen_compl.preimage hj)).isIdentification
      fun y hy => hK y hy.2).of_eqOnSource ⟨rfl, fun _ _ => rfl⟩
    eq_of_notMem := hK _
    apply_inl := p.apply_inl
    apply_inr_mem := p.apply_inr_mem
    tendsto := p.tendsto
    exists_rays := p.exists_rays
    matrix_mul_transpose := hB
    exists_factor_eq := p.exists_factor_eq
    exists_static := ?_ }⟩⟩
  -- the connection which does not depend on the radius
  obtain ⟨A, r, hA, hβ⟩ := p.exists_static
  obtain ⟨K', hK', -, hK'C, hF'⟩ := h'.exists_isIdentification
  obtain ⟨K₁, hK₁, -, hK₁L, hF₁⟩ := h1.exists_isIdentification
  obtain ⟨χ, hχ, h0, h1', -⟩ := exists_isSmoothFunction_zero_one_nhds I hK₁
    (isClosed_closure (s := j '' ⋃ i, (W'.endAt (.inr i)).map.target)) (disjoint_left.2
      fun x hx hx' => by
        obtain ⟨y, hy, rfl⟩ := disjoint_compl_right_iff_subset.1 hK₁L hx
        exact disjoint_left.1 hLC hy (.inr ((j.isOpenEmbedding
          p.source_eq).isInducing.closure_eq_preimage_closure_image _ ▸ hx')))
  have hA' : F₁.IsConnection fun x => χ x • A x := by
    refine ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x i => by simp [hA.2]⟩
    by_cases hx : x ∈ K₁
    · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsSet_iff_forall.1 h0 x hx] with y hy
      simp [hy]
    · exact ((hF₁.forms.isSmoothAt_comp_iff hx).2 (hA.1.isSmoothAt x)).smul
        (hχ.isSmoothFunctionAt x)
  refine ⟨_, max r 0, hA', fun i => (hβ i).imp fun β hβ z y hz hy => ?_⟩
  have hyi : y ∈ ⋃ i, (W'.endAt (.inr i)).map.target := mem_iUnion.2 ⟨i, hy ▸
    (W'.endAt (.inr i)).map.map_source (((W'.endAt (.inr i)).mem_source_map z).2
      ((le_max_right _ _).trans_lt (hz.trans_eq (one_mul z.1).symm)))⟩
  have hyC : y ∈ p.outer C := .inr (subset_closure hyi)
  have hyK : j y ∉ K₁ := fun h3 => by
    obtain ⟨y', hy', h4⟩ := disjoint_compl_right_iff_subset.1 hK₁L h3
    exact disjoint_left.1 hLC (j.injOn (hx y') (hx y) h4 ▸ hy') hyC
  have h3 := (p.isBundleMap.comp_isIdentification hF').trans_isIdentification hF₁.symm
  have h4 := h2.restrOpen (s := K'ᶜ ∩ j ⁻¹' K₁ᶜ)
    (hK'.isOpen_compl.inter (hK₁.isOpen_compl.preimage hj))
  have h5 : formMap (p.matrix y) (p.turn y).symm (χ (j y) • A (j y)) + p.shift y =
      formMap (B y) (U y).symm (χ (j y) • A (j y)) + b y :=
    h3.formMap_add_eq (h4.of_eqOnSource ⟨ext fun y => ⟨fun h => ⟨hx y, h.1.1, h.2⟩,
      fun h => ⟨⟨h.2.1, hx y⟩, h.2.2⟩⟩, fun _ _ => rfl⟩) (fun y _ hr => (hU y hr).symm)
        (A := fun x => χ x • A x) ⟨⟨fun h => disjoint_left.1 hK'C h hyC, hx y⟩, hyK⟩
          (hA'.1.isSmoothAt _)
  refine h5.symm.trans ?_
  rw [(eventually_nhdsSet_iff_forall.1 h1' _ (subset_closure ⟨y, hyi, rfl⟩)).self_of_nhds, one_smul]
  exact hβ z y ((le_max_left _ _).trans_lt hz) hy

end FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture
