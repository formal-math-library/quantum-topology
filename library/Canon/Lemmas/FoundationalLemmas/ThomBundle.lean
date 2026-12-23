import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse
import Canon.Lemmas.FoundationalLemmas.IsometryColimitTopology
import Canon.Lemmas.Spectrum.SphereJoin

/-!
# Bundles of orthogonal complements over a compact family of isometries

For a compact family `ξ : K → J(U, U')` of linear isometries the pairs `(k, w)` with `w ∈ W` and
`w ⊥ ξ(k)V` form a closed subspace of `K × W`; its one-point compactification is the Thom space of
the complement bundle. The two splittings `W' - ξV = (W - ξV) ⊕ (W' - W)` and
`W - ξV = ξ(V' - V) ⊕ (W - ξV')` are homeomorphisms of these bundles.

## Main definitions

* `FoundationalLemmas.ThomBundle.Bundle`
* `FoundationalLemmas.ThomBundle.imageSpan`: the span of all the `ξ(k)V`.
* `FoundationalLemmas.ThomBundle.addComplement`, `FoundationalLemmas.ThomBundle.addImage`
-/

universe u u' w

open Topology CoordinateFree
open CoordinateFree.IndexingSet (mapIsometry)

noncomputable section

namespace FoundationalLemmas.ThomBundle

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {U' : Type u'} [NormedAddCommGroup U'] [InnerProductSpace ℝ U']
  {K : Type w} [TopologicalSpace K] (ξ : C(K, LinearIsometrySpace U U'))

/-- The pairs `(k, w)` with `w ∈ W` orthogonal to `ξ(k)V`. -/
abbrev Bundle (V : (IndexingSet.univ : IndexingSet U)) (W :
    (IndexingSet.univ : IndexingSet U')) : Type max u' w :=
  {p : K × W.1 // (p.2 : U') ∈ (mapIsometry (ξ p.1).toLinearIsometry V).1ᗮ}

/-- The image of a vector of a finite-dimensional subspace depends continuously on the isometry. -/
theorem continuous_apply_vector (v : U) : Continuous fun k : K => (ξ k) v := by
  have := (continuous_linearIsometrySpace_apply_norm (U' := U') (ℝ ∙ v)).comp
    (ξ.continuous.prodMk (continuous_const (y := (⟨v, Submodule.mem_span_singleton_self v⟩ :
      (ℝ ∙ v : Submodule ℝ U)))))
  exact this

/-- The bundle is closed in `K × W`. -/
theorem isClosed_bundle (V : (IndexingSet.univ : IndexingSet U)) (W :
    (IndexingSet.univ : IndexingSet U')) :
    IsClosed {p : K × W.1 | (p.2 : U') ∈ (mapIsometry (ξ p.1).toLinearIsometry V).1ᗮ} := by
  have : {p : K × W.1 | (p.2 : U') ∈ (mapIsometry (ξ p.1).toLinearIsometry V).1ᗮ} =
      ⋂ v : V.1, {p : K × W.1 | inner ℝ ((ξ p.1) (v : U)) (p.2 : U') = 0} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Submodule.mem_orthogonal]
    exact ⟨fun h v => h _ ⟨v, v.2, rfl⟩, by rintro h _ ⟨v, hv, rfl⟩; exact h ⟨v, hv⟩⟩
  rw [this]
  exact isClosed_iInter fun v => isClosed_eq
    (((continuous_apply_vector ξ v).comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd)) continuous_const

/-- The bundle over a Hausdorff parameter space is Hausdorff. -/
instance [T2Space K] (V : (IndexingSet.univ : IndexingSet U)) (W :
    (IndexingSet.univ : IndexingSet U')) : T2Space (Bundle ξ V W) := inferInstance

/-- The bundle over a compact Hausdorff parameter space is locally compact. -/
instance [CompactSpace K] [T2Space K] (V : (IndexingSet.univ : IndexingSet U)) (W :
    (IndexingSet.univ : IndexingSet U')) : LocallyCompactSpace (Bundle ξ V W) :=
  have : FiniteDimensional ℝ W.1 := W.2
  (isClosed_bundle ξ V W).locallyCompactSpace

/-- A complement between levels is locally compact. -/
instance (V W : (IndexingSet.univ : IndexingSet U')) : LocallyCompactSpace ↥(W.1 ⊓ V.1ᗮ) :=
  have : FiniteDimensional ℝ W.1 := W.2
  have : FiniteDimensional ℝ ↥(W.1 ⊓ V.1ᗮ) := Submodule.finiteDimensional_of_le inf_le_left
  inferInstance

/-- The span of all the `ξ(k)V`, of finite dimension when `K` is compact. -/
def imageSpan [CompactSpace K] (V : (IndexingSet.univ : IndexingSet U)) :
    (IndexingSet.univ : IndexingSet U') :=
  ⟨⨆ k, (mapIsometry (ξ k).toLinearIsometry V).1,
    have : FiniteDimensional ℝ V.1 := V.2
    finiteDimensional_iSup_map ξ V.1⟩

/-- Each image of a level lies in the span of the images. -/
theorem map_le_imageSpan [CompactSpace K] (V : (IndexingSet.univ : IndexingSet U)) (k : K) :
    (mapIsometry (ξ k).toLinearIsometry V).1 ≤ (imageSpan ξ V).1 :=
  le_iSup (fun k => (mapIsometry (ξ k).toLinearIsometry V).1) k

/-- The span of the images is monotone. -/
theorem imageSpan_mono [CompactSpace K] {V V' : (IndexingSet.univ : IndexingSet U)}
    (h : V.1 ≤ V'.1) :
    (imageSpan ξ V).1 ≤ (imageSpan ξ V').1 :=
  iSup_mono fun _ => Submodule.map_mono h

/-- `((k, u), r) ↦ (k, u + r)`: the splitting `W' - ξV = (W - ξV) ⊕ (W' - W)`. -/
def addComplement {V : (IndexingSet.univ : IndexingSet U)} {W W' :
    (IndexingSet.univ : IndexingSet U')} (hW : ∀ k, (mapIsometry (ξ k).toLinearIsometry V).1 ≤ W.1)
    (h : W.1 ≤ W'.1) : Bundle ξ V W × ↥(W'.1 ⊓ W.1ᗮ) ≃ₜ Bundle ξ V W' :=
  have : FiniteDimensional ℝ W.1 := W.2
  { toFun := fun p => ⟨(p.1.1.1, ⟨(p.1.1.2 : U') + (p.2 : U'), add_mem (h p.1.1.2.2) p.2.2.1⟩),
      add_mem p.1.2 (Submodule.orthogonal_le (hW p.1.1.1) p.2.2.2)⟩
    invFun := fun q => (⟨(q.1.1, W.1.orthogonalProjectionOnto (q.1.2 : U')), by
        intro x hx
        have hq := q.2 x hx
        have hz := W.1.sub_starProjection_mem_orthogonal (q.1.2 : U') x (hW q.1.1 hx)
        rw [inner_sub_right, hq, zero_sub, neg_eq_zero] at hz
        exact hz⟩,
      ⟨(q.1.2 : U') - W.1.starProjection (q.1.2 : U'),
        sub_mem q.1.2.2 (h (W.1.starProjection_apply_mem _)),
        W.1.sub_starProjection_mem_orthogonal _⟩)
    left_inv := fun p => by
      have key : W.1.starProjection ((p.1.1.2 : U') + (p.2 : U')) = (p.1.1.2 : U') := by
        rw [map_add, Submodule.starProjection_eq_self_iff.2 p.1.1.2.2,
          W.1.starProjection_apply_eq_zero_iff.2 p.2.2.2, add_zero]
      refine Prod.ext (Subtype.ext (Prod.ext rfl (Subtype.ext key))) (Subtype.ext ?_)
      change (p.1.1.2 : U') + (p.2 : U') - W.1.starProjection ((p.1.1.2 : U') + (p.2 : U')) = p.2
      rw [key, add_sub_cancel_left]
    right_inv := fun q => Subtype.ext (Prod.ext rfl (Subtype.ext (add_sub_cancel _ _)))
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

/-- Adding a complement keeps the parameter. -/
theorem addComplement_fst {V : (IndexingSet.univ : IndexingSet U)} {W W' :
    (IndexingSet.univ : IndexingSet U')}
    (hW : ∀ k, (mapIsometry (ξ k).toLinearIsometry V).1 ≤ W.1) (h : W.1 ≤ W'.1)
    (p : Bundle ξ V W × ↥(W'.1 ⊓ W.1ᗮ)) : (addComplement ξ hW h p).1.1 = p.1.1.1 :=
  rfl

/-- Adding a complement adds the vectors. -/
theorem addComplement_snd {V : (IndexingSet.univ : IndexingSet U)} {W W' :
    (IndexingSet.univ : IndexingSet U')}
    (hW : ∀ k, (mapIsometry (ξ k).toLinearIsometry V).1 ≤ W.1) (h : W.1 ≤ W'.1)
    (p : Bundle ξ V W × ↥(W'.1 ⊓ W.1ᗮ)) :
    ((addComplement ξ hW h p).1.2 : U') = (p.1.1.2 : U') + (p.2 : U') :=
  rfl

/-- The vector `a ∈ A` with `⟪v, a⟫ = ⟪f v, z⟫` for all `v ∈ A`, in coordinates. -/
theorem exists_continuous_adjoint (A : Submodule ℝ U) [FiniteDimensional ℝ A] {X : Type*}
    [TopologicalSpace X] (k : X → K) (hk : Continuous k) (z : X → U') (hz : Continuous z) :
    ∃ a : X → A, Continuous a ∧
      ∀ x (v : A), inner ℝ (v : U) (a x : U) = inner ℝ ((ξ (k x)) (v : U)) (z x) := by
  let b := stdOrthonormalBasis ℝ A
  refine ⟨fun x => ∑ i, inner ℝ ((ξ (k x)) (b i : U)) (z x) • b i, ?_, fun x v => ?_⟩
  · exact continuous_finsetSum _ fun i _ =>
      ((Continuous.inner (𝕜 := ℝ) ((continuous_apply_vector ξ (b i : U)).comp hk) hz).smul
        (continuous_const (y := b i)))
  · change inner ℝ (v : U) (A.subtypeₗᵢ (∑ i, inner ℝ ((ξ (k x)) (b i : U)) (z x) • b i)) = _
    rw [← A.subtypeₗᵢ.coe_toLinearMap]
    conv_rhs => rw [← b.sum_repr' v]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right, Submodule.coe_sum,
      Submodule.coe_smul, sum_inner, inner_smul_left, LinearIsometry.coe_toLinearMap,
      Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype, Submodule.coe_inner, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (v : U) (b i : U)]
    ring

/-- `(a, (k, u)) ↦ (k, u + ξ(k)a)`: the splitting `W - ξV = ξ(V' - V) ⊕ (W - ξV')`. -/
def addImage {V V' : (IndexingSet.univ : IndexingSet U)} (h : V.1 ≤ V'.1) {W :
    (IndexingSet.univ : IndexingSet U')}
    (hW : ∀ k, (mapIsometry (ξ k).toLinearIsometry V').1 ≤ W.1) :
    ↥(V'.1 ⊓ V.1ᗮ) × Bundle ξ V' W ≃ₜ Bundle ξ V W :=
  have : FiniteDimensional ℝ V'.1 := V'.2
  have : FiniteDimensional ℝ ↥(V'.1 ⊓ V.1ᗮ) := Submodule.finiteDimensional_of_le inf_le_left
  have hex := exists_continuous_adjoint ξ (V'.1 ⊓ V.1ᗮ) (fun q : Bundle ξ V W => q.1.1)
    (continuous_fst.comp continuous_subtype_val) (fun q => (q.1.2 : U'))
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  let α : Bundle ξ V W → ↥(V'.1 ⊓ V.1ᗮ) := hex.choose
  have hα : Continuous α := hex.choose_spec.1
  have hαi : ∀ q (v : ↥(V'.1 ⊓ V.1ᗮ)),
      inner ℝ (v : U) (α q : U) = inner ℝ ((ξ q.1.1) (v : U)) (q.1.2 : U') := hex.choose_spec.2
  have hperp : ∀ q : Bundle ξ V W,
      (q.1.2 : U') - (ξ q.1.1) (α q : U) ∈ (mapIsometry (ξ q.1.1).toLinearIsometry V').1ᗮ := by
    rintro q _ ⟨v, hv, rfl⟩
    have : FiniteDimensional ℝ V.1 := V.2
    change inner ℝ ((ξ q.1.1) v) ((q.1.2 : U') - (ξ q.1.1) (α q : U)) = 0
    have h1 : V.1.starProjection v ∈ V.1 := V.1.starProjection_apply_mem v
    have h2 : v - V.1.starProjection v ∈ V'.1 ⊓ V.1ᗮ :=
      ⟨sub_mem hv (h h1), V.1.sub_starProjection_mem_orthogonal v⟩
    have e1 : inner ℝ ((ξ q.1.1) (V.1.starProjection v)) (q.1.2 : U') = 0 :=
      q.2 _ ⟨_, h1, rfl⟩
    have e2 : inner ℝ (V.1.starProjection v) (α q : U) = 0 := (α q).2.2 _ h1
    have e3 := hαi q ⟨_, h2⟩
    rw [inner_sub_right, LinearIsometry.inner_map_map, sub_eq_zero]
    simp only [map_sub, inner_sub_left, e1, e2, sub_zero] at e3
    exact e3.symm
  have hc : Continuous fun p : ↥(V'.1 ⊓ V.1ᗮ) × Bundle ξ V' W => (ξ p.2.1.1) (p.1 : U) :=
    (continuous_linearIsometrySpace_apply_norm (V'.1 ⊓ V.1ᗮ)).comp
      ((ξ.continuous.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk
        continuous_fst)
  { toFun := fun p => ⟨(p.2.1.1, ⟨(p.2.1.2 : U') + (ξ p.2.1.1) (p.1 : U),
      add_mem p.2.1.2.2 (hW _ ⟨_, p.1.2.1, rfl⟩)⟩), by
        refine add_mem (Submodule.orthogonal_le (Submodule.map_mono h) p.2.2) ?_
        rintro _ ⟨v, hv, rfl⟩
        exact ((ξ p.2.1.1).toLinearIsometry.inner_map_map _ _).trans (p.1.2.2 v hv)⟩
    invFun := fun q => (α q, ⟨(q.1.1, ⟨(q.1.2 : U') - (ξ q.1.1) (α q : U),
      sub_mem q.1.2.2 (hW _ ⟨_, (α q).2.1, rfl⟩)⟩), hperp q⟩)
    left_inv := fun p => by
      set q : Bundle ξ V W := ⟨(p.2.1.1, ⟨(p.2.1.2 : U') + (ξ p.2.1.1) (p.1 : U), _⟩), _⟩
      have key : α q = p.1 := ext_inner_left ℝ fun v => by
        change inner ℝ (v : U) (α q : U) = inner ℝ (v : U) (p.1 : U)
        rw [hαi]
        change inner ℝ ((ξ p.2.1.1) (v : U)) ((p.2.1.2 : U') + (ξ p.2.1.1) (p.1 : U)) = _
        have e : inner ℝ ((ξ p.2.1.1) (v : U)) (p.2.1.2 : U') = 0 := p.2.2 _ ⟨_, v.2.1, rfl⟩
        rw [inner_add_right, e, zero_add, LinearIsometry.inner_map_map]
      refine Prod.ext key (Subtype.ext (Prod.ext rfl (Subtype.ext ?_)))
      change (p.2.1.2 : U') + (ξ p.2.1.1) (p.1 : U) - (ξ p.2.1.1) (α q : U) = p.2.1.2
      rw [key, add_sub_cancel_right]
    right_inv := fun q => Subtype.ext (Prod.ext rfl (Subtype.ext (sub_add_cancel _ _)))
    continuous_toFun := by fun_prop
    continuous_invFun := by
      have hc' : Continuous fun q : Bundle ξ V W => (ξ q.1.1) (α q : U) :=
        (continuous_linearIsometrySpace_apply_norm (V'.1 ⊓ V.1ᗮ)).comp
          ((ξ.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk hα)
      fun_prop }

/-- Adding an image keeps the parameter. -/
theorem addImage_fst {V V' : (IndexingSet.univ : IndexingSet U)} (h : V.1 ≤ V'.1) {W :
    (IndexingSet.univ : IndexingSet U')}
    (hW : ∀ k, (mapIsometry (ξ k).toLinearIsometry V').1 ≤ W.1)
    (p : ↥(V'.1 ⊓ V.1ᗮ) × Bundle ξ V' W) : (addImage ξ h hW p).1.1 = p.2.1.1 :=
  rfl

/-- Adding an image adds the image of the vector. -/
theorem addImage_snd {V V' : (IndexingSet.univ : IndexingSet U)} (h : V.1 ≤ V'.1) {W :
    (IndexingSet.univ : IndexingSet U')}
    (hW : ∀ k, (mapIsometry (ξ k).toLinearIsometry V').1 ≤ W.1)
    (p : ↥(V'.1 ⊓ V.1ᗮ) × Bundle ξ V' W) :
    ((addImage ξ h hW p).1.2 : U') = (p.2.1.2 : U') + (ξ p.2.1.1) (p.1 : U) :=
  rfl

/-- Every `u' + ξ(k)a` with `u' ∈ W' - ξV'` and `a ∈ V' - V` is `u + r` with `u ∈ W - ξV` and
`r ∈ W' - W`. -/
theorem exists_add_eq {V V' : (IndexingSet.univ : IndexingSet U)} (h : V.1 ≤ V'.1) {W W' :
    (IndexingSet.univ : IndexingSet U')}
    (hW : ∀ k, (mapIsometry (ξ k).toLinearIsometry V).1 ≤ W.1) (hle : W.1 ≤ W'.1)
    (hW' : ∀ k, (mapIsometry (ξ k).toLinearIsometry V').1 ≤ W'.1)
    (w : Bundle ξ V' W') (a : ↥(V'.1 ⊓ V.1ᗮ)) :
    ∃ (u : Bundle ξ V W) (r : ↥(W'.1 ⊓ W.1ᗮ)),
      u.1.1 = w.1.1 ∧ (u.1.2 : U') + r = (w.1.2 : U') + (ξ w.1.1) (a : U) := by
  obtain ⟨p, hp⟩ := (addComplement ξ hW hle).surjective (addImage ξ h hW' (a, w))
  exact ⟨p.1, p.2,
    (addComplement_fst ξ hW hle p).symm.trans
      ((congrArg (fun q : Bundle ξ V W' => q.1.1) hp).trans (addImage_fst ξ h hW' (a, w))),
    (addComplement_snd ξ hW hle p).symm.trans
      ((congrArg (fun q : Bundle ξ V W' => (q.1.2 : U')) hp).trans (addImage_snd ξ h hW' (a, w)))⟩

end FoundationalLemmas.ThomBundle
