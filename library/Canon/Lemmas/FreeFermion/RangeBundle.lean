import Canon.Lemmas.FreeFermion.BundleEmbedding
import Canon.KTheory.RealK

/-!
# The bundle of the ranges of a field of idempotents

The ranges of a continuous field of idempotent matrices form a complex vector bundle, embedded in
a trivial one.  An embedded bundle carries the induced topology, so it is the bundle of its field
of projections.

## Main definitions

* `FreeFermion.rangeBundle`: the bundle of the ranges.
* `FreeFermion.rangeEmbedding`: its embedding.
* `FreeFermion.rangeEquiv`, `FreeFermion.rangeSumEquiv`, `FreeFermion.Embedding.rangeEquiv`: the
  comparison maps on fibres.

## Main results

* `FreeFermion.Embedding.isInducing`: an embedded bundle carries the induced topology.
-/

namespace FreeFermion

open Matrix Bundle Topology Filter

variable {X : Type} [TopologicalSpace X] {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m]

omit [DecidableEq n] [Fintype m] [DecidableEq m] in
/-- Products of continuously varying matrices are continuous. -/
theorem continuousOn_matrix_mul {Z k : Type*} [TopologicalSpace Z] {U : Set Z}
    {A : Z → Matrix k n ℂ} {B : Z → Matrix n m ℂ} (hA : ContinuousOn A U) (hB : ContinuousOn B U) :
    ContinuousOn (fun z => A z * B z) U :=
  (continuous_fst.matrix_mul continuous_snd).comp_continuousOn (hA.prodMk hB)

omit [DecidableEq n] in
/-- Images of continuously varying vectors are continuous. -/
theorem continuousOn_matrix_mulVec {Z k : Type*} [TopologicalSpace Z] {U : Set Z}
    {A : Z → Matrix k n ℂ} {v : Z → n → ℂ} (hA : ContinuousOn A U) (hv : ContinuousOn v U) :
    ContinuousOn (fun z => A z *ᵥ v z) U :=
  (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn (hA.prodMk hv)

omit [DecidableEq n] in
/-- The range of an idempotent matrix consists of its fixed vectors. -/
theorem mem_range_mulVecLin_iff {P : Matrix n n ℂ} (hP : P * P = P) {v : n → ℂ} :
    v ∈ LinearMap.range P.mulVecLin ↔ P *ᵥ v = v :=
  ⟨fun ⟨w, hw⟩ => by rw [← hw, mulVecLin_apply, mulVec_mulVec, hP], fun h => ⟨v, h⟩⟩

/-- The fibre of a field of matrices: the range. -/
abbrev RangeFibre (P : X → Matrix n n ℂ) (x : X) : Type := LinearMap.range (P x).mulVecLin

/-- The bundle of the ranges of a continuous field of idempotents. -/
noncomputable def rangeBundle (P : X → Matrix n n ℂ) (hc : Continuous P)
    (hP : ∀ x, P x * P x = P x) : ComplexVectorBundle X where
  E := RangeFibre P
  totalSpace := TopologicalSpace.induced
    (fun p : TotalSpace ℂ (RangeFibre P) => (p.proj, (p.snd : n → ℂ))) inferInstance
  continuous_proj := by
    let : TopologicalSpace (TotalSpace ℂ (RangeFibre P)) := TopologicalSpace.induced
      (fun p : TotalSpace ℂ (RangeFibre P) => (p.proj, (p.snd : n → ℂ))) inferInstance
    exact Continuous.fst (continuous_induced_dom :
      Continuous fun p : TotalSpace ℂ (RangeFibre P) => (p.proj, (p.snd : n → ℂ)))
  locallyTrivial x₀ := by
    let : TopologicalSpace (TotalSpace ℂ (RangeFibre P)) := TopologicalSpace.induced
      (fun p : TotalSpace ℂ (RangeFibre P) => (p.proj, (p.snd : n → ℂ))) inferInstance
    have hd : IsInducing fun p : TotalSpace ℂ (RangeFibre P) => (p.proj, (p.snd : n → ℂ)) :=
      IsInducing.induced _
    set g := fun y => P y * P x₀ + (1 - P y) * (1 - P x₀) with hg
    have hgc : Continuous g := (hc.matrix_mul continuous_const).add
      ((continuous_const.sub hc).matrix_mul continuous_const)
    set U := {y | (g y).det ≠ 0}
    have hgi : ContinuousOn (fun y => (g y)⁻¹) U := fun y hy =>
      (ContinuousAt.comp (g := Inv.inv) (continuousAt_matrix_inv _ (by
        rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hy))
        hgc.continuousAt).continuousWithinAt
    have hgP : ∀ y, g y * P x₀ = P y * P x₀ ∧ P y * g y = P y * P x₀ := fun y => by
      have e1 : (1 - P x₀) * P x₀ = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, hP, sub_self]
      have e2 : P y * (1 - P y) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP, sub_self]
      simp only [hg]
      constructor
      · rw [Matrix.add_mul, Matrix.mul_assoc, hP, Matrix.mul_assoc, e1, Matrix.mul_zero, add_zero]
      · rw [Matrix.mul_add, ← Matrix.mul_assoc, hP, ← Matrix.mul_assoc, e2, Matrix.zero_mul,
          add_zero]
    refine ⟨LinearMap.range (P x₀).mulVecLin, inferInstance, inferInstance, inferInstance, U,
      fun y => LinearMap.codRestrict _
        ((P x₀ * (g y)⁻¹).mulVecLin.comp (Submodule.subtype _)) fun v => ⟨(g y)⁻¹ *ᵥ v.1, ?_⟩,
      fun y => LinearMap.codRestrict _
        ((P y).mulVecLin.comp (Submodule.subtype _)) fun w => ⟨w.1, rfl⟩,
      isOpen_ne.preimage hgc.matrix_det, ?_, fun y hy v => ?_, fun y hy w => ?_, ?_, ?_⟩
    · simp [mulVec_mulVec]
    · show (g x₀).det ≠ 0
      simp [g, Matrix.sub_mul, Matrix.mul_sub, hP]
    · apply Subtype.ext
      have hv := (mem_range_mulVecLin_iff (hP y)).1 v.2
      show P y *ᵥ ((P x₀ * (g y)⁻¹) *ᵥ v.1) = v.1
      rw [mulVec_mulVec, ← Matrix.mul_assoc, ← (hgP y).2, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (Ne.isUnit hy), Matrix.mul_one, hv]
    · apply Subtype.ext
      have hw := (mem_range_mulVecLin_iff (hP x₀)).1 w.2
      show (P x₀ * (g y)⁻¹) *ᵥ (P y *ᵥ w.1) = w.1
      conv_lhs => arg 2; arg 2; rw [← hw]
      rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc (P x₀ * (g y)⁻¹), ← (hgP y).1,
        ← Matrix.mul_assoc, Matrix.mul_assoc (P x₀), Matrix.nonsing_inv_mul _ (Ne.isUnit hy),
        Matrix.mul_one, hP, hw]
    · refine ContinuousOn.prodMk (continuous_fst.comp hd.continuous).continuousOn
        (IsInducing.subtypeVal.continuousOn_iff.2 ?_)
      exact continuousOn_matrix_mulVec (continuousOn_matrix_mul continuousOn_const (hgi.comp
        (continuous_fst.comp hd.continuous).continuousOn fun p hp => hp))
        (continuous_snd.comp hd.continuous).continuousOn
    · refine hd.continuousOn_iff.2 (continuous_fst.prodMk ?_).continuousOn
      exact (hc.comp continuous_fst).matrix_mulVec (continuous_subtype_val.comp continuous_snd)

variable {P : X → Matrix n n ℂ} {hc : Continuous P} {hP : ∀ x, P x * P x = P x}
  {Q : X → Matrix m m ℂ} {hc' : Continuous Q} {hQ : ∀ x, Q x * Q x = Q x}

/-- The topology of the bundle of ranges. -/
theorem rangeBundle_isInducing : IsInducing fun p : TotalSpace ℂ (rangeBundle P hc hP).E =>
    (p.proj, (p.snd.1 : n → ℂ)) :=
  IsInducing.induced _

/-- A vector of the bundle is fixed by its idempotent. -/
theorem rangeBundle_fixed {x : X} (v : (rangeBundle P hc hP).E x) : P x *ᵥ v.1 = v.1 :=
  (mem_range_mulVecLin_iff (hP x)).1 v.2

/-- The embedding of the bundle of ranges. -/
noncomputable def rangeEmbedding (P : X → Matrix n n ℂ) (hc : Continuous P)
    (hP : ∀ x, P x * P x = P x) : Embedding (rangeBundle P hc hP) n where
  map x := Submodule.subtype (LinearMap.range (P x).mulVecLin)
  inj _ := Subtype.val_injective
  continuous := continuous_snd.comp rangeBundle_isInducing.continuous

/-- The projection of the bundle of ranges of a field of projections is the field. -/
theorem rangeEmbedding_proj (herm : ∀ x, (P x).IsHermitian) (x : X) :
    (rangeEmbedding P hc hP).proj x = P x :=
  ((rangeEmbedding P hc hP).isProjTo_proj x).unique ⟨herm x, hP x, fun v =>
    ⟨fun hv => ⟨⟨v, (mem_range_mulVecLin_iff (hP x)).2 hv⟩, rfl⟩,
      fun ⟨w, hw⟩ => hw ▸ rangeBundle_fixed w⟩⟩

/-- Inverse pairs of matrices between two ranges give equivalences of fibres. -/
noncomputable def rangeEquiv {x : X} {A : Matrix m n ℂ} {B : Matrix n m ℂ}
    (hA : Q x * A = A) (hB : P x * B = B) (hl : B * A = P x) (hr : A * B = Q x) :
    (rangeBundle P hc hP).E x ≃ₗ[ℂ] (rangeBundle Q hc' hQ).E x :=
  LinearEquiv.ofLinearMap
    (LinearMap.codRestrict _ (A.mulVecLin.comp (Submodule.subtype _)) fun v =>
      ⟨A *ᵥ v.1, by rw [mulVecLin_apply, mulVec_mulVec, hA]; rfl⟩)
    (LinearMap.codRestrict _ (B.mulVecLin.comp (Submodule.subtype _)) fun v =>
      ⟨B *ᵥ v.1, by rw [mulVecLin_apply, mulVec_mulVec, hB]; rfl⟩)
    (LinearMap.ext fun v => Subtype.ext (by
      show A *ᵥ (B *ᵥ v.1) = v.1
      rw [mulVec_mulVec, hr, rangeBundle_fixed v]))
    (LinearMap.ext fun v => Subtype.ext (by
      show B *ᵥ (A *ᵥ v.1) = v.1
      rw [mulVec_mulVec, hl, rangeBundle_fixed v]))

/-- The ranges of a block sum are the products of the ranges. -/
noncomputable def rangeSumEquiv {hc'' : Continuous fun x => fromBlocks (P x) 0 0 (Q x)}
    {hPQ : ∀ x, fromBlocks (P x) 0 0 (Q x) * fromBlocks (P x) 0 0 (Q x) =
      fromBlocks (P x) 0 0 (Q x)} (x : X) :
    (rangeBundle (fun x => fromBlocks (P x) 0 0 (Q x)) hc'' hPQ).E x ≃ₗ[ℂ]
      ((rangeBundle P hc hP).whitneySum (rangeBundle Q hc' hQ)).E x where
  toFun v :=
    (⟨v.1 ∘ Sum.inl, (mem_range_mulVecLin_iff (hP x)).2 (funext fun i => by
      simpa [fromBlocks_mulVec] using congrFun (rangeBundle_fixed v) (Sum.inl i))⟩,
    ⟨v.1 ∘ Sum.inr, (mem_range_mulVecLin_iff (hQ x)).2 (funext fun i => by
      simpa [fromBlocks_mulVec] using congrFun (rangeBundle_fixed v) (Sum.inr i))⟩)
  invFun w :=
    ⟨Sum.elim w.1.1 w.2.1, (mem_range_mulVecLin_iff (hPQ x)).2 (by
      rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, rangeBundle_fixed w.1,
        rangeBundle_fixed w.2]
      simp)⟩
  left_inv v := Subtype.ext (Sum.elim_comp_inl_inr v.1)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The comparison of the ranges of a block sum is continuous. -/
theorem continuous_rangeSumEquiv {hc'' : Continuous fun x => fromBlocks (P x) 0 0 (Q x)}
    {hPQ : ∀ x, fromBlocks (P x) 0 0 (Q x) * fromBlocks (P x) 0 0 (Q x) =
      fromBlocks (P x) 0 0 (Q x)} :
    Continuous (fun p : TotalSpace ℂ (rangeBundle _ hc'' hPQ).E =>
      (⟨p.proj, rangeSumEquiv (hc := hc) (hP := hP) (hc' := hc') (hQ := hQ) p.proj p.snd⟩ :
        TotalSpace ℂ ((rangeBundle P hc hP).whitneySum (rangeBundle Q hc' hQ)).E)) ∧
    Continuous fun p : TotalSpace ℂ ((rangeBundle P hc hP).whitneySum (rangeBundle Q hc' hQ)).E =>
      (⟨p.proj, (rangeSumEquiv p.proj).symm p.snd⟩ :
        TotalSpace ℂ (rangeBundle _ hc'' hPQ).E) := by
  have hd := KTheory.RealBundle.sum_isInducing (rangeBundle P hc hP) (rangeBundle Q hc' hQ)
  constructor
  · have h := (rangeBundle_isInducing (hc := hc'') (hP := hPQ)).continuous
    refine hd.continuous_iff.2 (Continuous.prodMk ?_ ?_) <;>
      refine rangeBundle_isInducing.continuous_iff.2 ((continuous_fst.comp h).prodMk ?_)
    · exact continuous_pi fun i => (continuous_apply (Sum.inl i)).comp (continuous_snd.comp h)
    · exact continuous_pi fun i => (continuous_apply (Sum.inr i)).comp (continuous_snd.comp h)
  · have h₁ := (rangeBundle_isInducing (hc := hc) (hP := hP)).continuous.comp
      (continuous_fst.comp hd.continuous)
    have h₂ := (rangeBundle_isInducing (hc := hc') (hP := hQ)).continuous.comp
      (continuous_snd.comp hd.continuous)
    refine rangeBundle_isInducing.continuous_iff.2 ((continuous_fst.comp h₁).prodMk
      (continuous_pi fun i => ?_))
    rcases i with i | i
    · exact (continuous_apply i).comp (continuous_snd.comp h₁)
    · exact (continuous_apply i).comp (continuous_snd.comp h₂)

namespace Embedding

variable {ξ : ComplexVectorBundle X}

omit [DecidableEq n] in
/-- An embedded bundle carries the topology induced from the trivial bundle. -/
theorem isInducing (e : Embedding ξ n) :
    IsInducing fun p : TotalSpace ℂ ξ.E => (p.proj, e.map p.proj p.snd) := by
  set f := fun p : TotalSpace ℂ ξ.E => (p.proj, e.map p.proj p.snd) with hf
  refine isInducing_iff_nhds.2 fun p => le_antisymm
    ((ξ.continuous_proj.prodMk e.continuous).tendsto p).le_comap ?_
  obtain ⟨k, U, fr, g, hU, hx, hfg, hgf, hs, -, hfr⟩ := exists_frame ξ p.proj
  set A : X → Matrix n (Fin k) ℂ := fun y => LinearMap.toMatrix' ((e.map y).comp (fr y)) with hAdef
  have hA : ∀ y v, A y *ᵥ v = e.map y (fr y v) := fun y v => by
    rw [← Matrix.toLin'_apply, hAdef, Matrix.toLin'_toMatrix']; rfl
  have hinj : ∀ y ∈ U, ∀ v, A y *ᵥ v = 0 → v = 0 := fun y hy v hv => by
    rw [hA, ← map_zero (e.map y)] at hv
    rw [← hgf _ hy v, e.inj y hv, map_zero]
  have hAc : ContinuousOn A U := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    exact ((continuous_apply i).comp_continuousOn
      (e.continuous.comp_continuousOn (hs (Pi.single j 1)))).congr fun y _ => by
      simp [hAdef, LinearMap.toMatrix'_apply]
  set L : X → Matrix (Fin k) n ℂ := fun y => ((A y)ᴴ * A y)⁻¹ * (A y)ᴴ with hLdef
  have hLc : ContinuousOn L U := by
    refine continuousOn_matrix_mul (fun y hy => ?_)
      ((continuous_id.matrix_conjTranspose).comp_continuousOn hAc)
    exact (continuousAt_matrix_inv _ (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ ((isUnit_iff_isUnit_det _).1
        (isUnit_gram (hinj y hy))).ne_zero)).comp_continuousWithinAt
      (continuousOn_matrix_mul
        ((continuous_id.matrix_conjTranspose).comp_continuousOn hAc) hAc y hy)
  set r : X × (n → ℂ) → TotalSpace ℂ ξ.E := fun q => ⟨q.1, fr q.1 (L q.1 *ᵥ q.2)⟩ with hrdef
  have hr : ContinuousAt r (f p) := by
    refine ((hfr.comp (continuous_fst.continuousOn.prodMk
      (continuousOn_matrix_mulVec (hLc.comp continuous_fst.continuousOn fun q hq => hq)
        continuous_snd.continuousOn)) fun q (hq : q ∈ Prod.fst ⁻¹' U) => ⟨hq, trivial⟩)).continuousAt
      ((hU.preimage continuous_fst).mem_nhds (show f p ∈ Prod.fst ⁻¹' U from hx))
  have hrf : ∀ q : TotalSpace ℂ ξ.E, q.proj ∈ U → r (f q) = q := fun q hq => by
    have e1 : e.map q.proj q.snd = A q.proj *ᵥ g q.proj q.snd := by rw [hA, hfg _ hq]
    show (⟨q.proj, fr q.proj (L q.proj *ᵥ e.map q.proj q.snd)⟩ : TotalSpace ℂ ξ.E) = q
    rw [e1, hLdef, mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      ((isUnit_iff_isUnit_det _).1 (isUnit_gram (hinj _ hq))), one_mulVec, hfg _ hq]
  calc comap f (𝓝 (f p)) ≤ Filter.map r (𝓝 (f p)) := by
        intro s hs
        rw [Filter.mem_map] at hs
        refine ⟨r ⁻¹' s ∩ Prod.fst ⁻¹' U,
          inter_mem hs ((hU.preimage continuous_fst).mem_nhds (show f p ∈ Prod.fst ⁻¹' U from hx)),
          fun q hq => ?_⟩
        rw [← hrf q hq.2]
        exact hq.1
    _ ≤ 𝓝 (r (f p)) := hr
    _ = 𝓝 p := by rw [hrf p hx]

/-- An embedded bundle is fibrewise the bundle of its field of projections. -/
noncomputable def rangeEquiv (e : Embedding ξ n) (x : X) :
    ξ.E x ≃ₗ[ℂ]
      (rangeBundle e.proj e.continuous_proj fun x => (e.isProjTo_proj x).idem).E x :=
  (LinearEquiv.ofInjective (e.map x) (e.inj x)).trans (LinearEquiv.ofEq _ _ (by
    ext v
    rw [mem_range_mulVecLin_iff (e.isProjTo_proj x).idem, (e.isProjTo_proj x).fixed]))

/-- The underlying vector of the comparison with the field of projections. -/
theorem rangeEquiv_coe (e : Embedding ξ n) (x : X) (v : ξ.E x) :
    (e.rangeEquiv x v).1 = e.map x v :=
  rfl

/-- The comparison with the field of projections is a homeomorphism of total spaces. -/
theorem continuous_rangeEquiv (e : Embedding ξ n) :
    Continuous (fun p : TotalSpace ℂ ξ.E =>
      (⟨p.proj, e.rangeEquiv p.proj p.snd⟩ : TotalSpace ℂ
        (rangeBundle e.proj e.continuous_proj fun x => (e.isProjTo_proj x).idem).E)) ∧
    Continuous fun p : TotalSpace ℂ
        (rangeBundle e.proj e.continuous_proj fun x => (e.isProjTo_proj x).idem).E =>
      (⟨p.proj, (e.rangeEquiv p.proj).symm p.snd⟩ : TotalSpace ℂ ξ.E) := by
  refine ⟨rangeBundle_isInducing.continuous_iff.2 e.isInducing.continuous,
    e.isInducing.continuous_iff.2 (rangeBundle_isInducing.continuous.congr fun p => ?_)⟩
  refine Prod.ext rfl ?_
  show p.snd.1 = e.map p.proj ((e.rangeEquiv p.proj).symm p.snd)
  rw [← e.rangeEquiv_coe, LinearEquiv.apply_symm_apply]

/-- Moving an embedding along a fibrewise equivalence which is continuous. -/
noncomputable def congr {η : ComplexVectorBundle X} (e : Embedding ξ n)
    (h : ∀ x, η.E x ≃ₗ[ℂ] ξ.E x)
    (hh : Continuous fun p : TotalSpace ℂ η.E => (⟨p.proj, h p.proj p.snd⟩ : TotalSpace ℂ ξ.E)) :
    Embedding η n where
  map x := (e.map x).comp (h x).toLinearMap
  inj x := (e.inj x).comp (h x).injective
  continuous := e.continuous.comp hh

omit [DecidableEq n] in
/-- A moved embedding has the same field of projections. -/
theorem proj_congr {η : ComplexVectorBundle X} (e : Embedding ξ n)
    (h : ∀ x, η.E x ≃ₗ[ℂ] ξ.E x)
    (hh : Continuous fun p : TotalSpace ℂ η.E => (⟨p.proj, h p.proj p.snd⟩ : TotalSpace ℂ ξ.E))
    (x : X) : (e.congr h hh).proj x = e.proj x :=
  congrArg projTo (LinearMap.range_comp_of_range_eq_top _ (h x).range)

end Embedding

end FreeFermion
