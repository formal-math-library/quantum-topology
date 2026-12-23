/-
Symmetries with support in a common part of two manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.Index
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.SymbolCut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PieceWeak
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ExchangeTurn

/-!
# The signs of symmetries with support in a common part

Two manifolds with bundles have a part in common.  Symmetries of both bundles are the identity off
this part and agree on it, and families of operators vary on this part only and have the same
symbols there.  Then the symmetries turn the orientations of the two families by the same sign,
since the two copies of the common part may be exchanged.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.HasSymbol F σ b D`: the operator `D` has the symbol
  `σ` and the terms `b` of lower order, up to compact operators.
* `FurtherProofs.InstantonKnot.MetricBundle.IsMotion F a β r Y O`: the isomorphisms `a` and `β`
  move jets and values along the map `r` of the manifold.

## Main results

* `FurtherProofs.InstantonKnot.IsLowerPart.isBundlePasting`: manifolds with a common part consist
  of the same pieces.
* `FurtherProofs.InstantonKnot.Orientation.IsTurned.eq_of_isLowerPart`: the signs are the same.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold
open FurtherProofs.PropertyP (neckLeft neckLeft_eq_zero neckLeft_eq_one)
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n}
  {T' : MetricFrame I' N n} {j : OpenPartialHomeomorph M N} {h : M → ℝ} {h' : N → ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T' V}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Two manifolds which have their upper parts in common consist of the same parts, whatever way
these are put together. -/
theorem IsLowerPart.isBundlePasting (hj : IsLowerPart j (fun x => -h x) fun y => -h' y)
    (hF : F.IsIdentification F' j) (hh : ContMDiff I 𝓘(ℝ) ∞ h) (hh' : ContMDiff I' 𝓘(ℝ) ∞ h')
    (hK : IsCompact {x | |h x| ≤ 1 / 2}) (hK' : IsCompact {y | |h' y| ≤ 1 / 2}) :
    IsBundlePasting F F' F F' h h' h h'
      (.ofSet {x | h x < 1} (isOpen_lt hh.continuous continuous_const))
      (.ofSet {y | h' y < 1} (isOpen_lt hh'.continuous continuous_const)) j j.symm where
  isLowerPart₁₃ := ⟨rfl, rfl, fun _ _ => rfl⟩
  isLowerPart₂₄ := ⟨rfl, rfl, fun _ _ => rfl⟩
  isLowerPart₁₄ := hj
  isLowerPart₂₃ := hj.symm
  eq_iff x y hx hy := by
    have hx' : x ∈ j.source := by
      rw [hj.source_eq]
      exact neg_lt.1 (abs_lt.1 hx).1
    have hy' : y ∈ j.target := by
      rw [hj.target_eq]
      exact neg_lt.1 (abs_lt.1 hy).1
    exact ⟨fun e => (congrArg j e).trans (j.right_inv hy'), fun e =>
      (j.left_inv hx').symm.trans (congrArg j.symm e)⟩
  isIdentification₁₃ := F.isIdentification_ofSet _
  isIdentification₂₄ := F'.isIdentification_ofSet _
  isIdentification₁₄ := hF
  isIdentification₂₃ := hF.symm
  contMDiff₁ := hh
  contMDiff₂ := hh'
  contMDiff₃ := hh
  contMDiff₄ := hh'
  isCompact₁ := hK
  isCompact₂ := hK'

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]

/-- The isomorphisms `a` of the jets and `β` of the values move sections along the map `r` of the
manifold, and the fibres by the maps `Y` and `O`. -/
structure MetricBundle.IsMotion (F : MetricBundle T V) (a : F.jets ≃L[ℝ] F.jets)
    (β : Lp W 2 T.volume ≃L[ℝ] Lp W 2 T.volume) (r : M → M) (Y : M → V →L[ℝ] V)
    (O : M → W →L[ℝ] W) : Prop where
  jetValue_eq (J : F.jets) : F.jetValue (a J) =ᵐ[T.volume] fun x => Y x (F.jetValue J (r x))
  apply_eq (f : Lp W 2 T.volume) : β f =ᵐ[T.volume] fun x => O x (f (r x))
  ae_comp {p : M → Prop} : (∀ᵐ x ∂T.volume, p x) → ∀ᵐ x ∂T.volume, p (r x)

/-- The operator `D` has the symbol `σ` and the terms `b` of lower order, up to a compact
operator. -/
def MetricBundle.HasSymbol (F : MetricBundle T V) (σ : M → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W)
    (b D : F.jets →L[ℝ] Lp W 2 T.volume) : Prop :=
  ∃ hσ : MemLp σ ∞ T.volume,
    IsCompactOperator (D - (fieldMulL T.volume σ hσ ∘L F.jetGradient + b))

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I' N] [SigmaCompactSpace N] [T2Space N]

omit [FiniteDimensional ℝ W] in
/-- Operators whose symbols agree on a common part commute with cutting off. -/
private theorem isCompactOperator_cut {i : OpenPartialHomeomorph N M} {δ : ℝ} {χ : N → ℝ}
    {χ' : M → ℝ} {σ : M → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W}
    {σ' : N → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W} {b D : F.jets →L[ℝ] Lp W 2 T.volume}
    {b' D' : F'.jets →L[ℝ] Lp W 2 T'.volume} (hD : F.HasSymbol σ b D) (hD' : F'.HasSymbol σ' b' D')
    (hχ : T'.IsSharedCutoff T i δ χ χ') (hF : F'.IsIdentification F i) {K : Set M}
    (hK : IsCompact K) (h0 : ∀ y ∉ K, ∀ k, frameDeriv T.frame k χ' y = 0)
    (hs : ∀ x, χ x ≠ 0 → σ' x = σ (i x))
    (hb : IsCompactOperator (b' ∘L hχ.cutJets hF - hχ.cutLp W ∘L b)) :
    IsCompactOperator (D' ∘L hχ.cutJets hF - hχ.cutLp W ∘L D) := by
  obtain ⟨hσ, hD⟩ := hD
  obtain ⟨hσ', hD'⟩ := hD'
  refine (congrArg IsCompactOperator (funext fun J => ?_)).mp
    (((hD'.comp_clm (hχ.cutJets hF)).sub (hD.clm_comp (hχ.cutLp W))).add
      (hχ.isCompactOperator_fieldMulL_sub hF hK h0 hσ hσ' hs hb))
  generalize hP : fieldMulL T'.volume σ' hσ' ∘L F'.jetGradient + b' = P
  generalize hQ : fieldMulL T.volume σ hσ ∘L F.jetGradient + b = Q
  show D' (hχ.cutJets hF J) - P (hχ.cutJets hF J) - hχ.cutLp W (D J - Q J) +
    (P (hχ.cutJets hF J) - hχ.cutLp W (Q J)) = D' (hχ.cutJets hF J) - hχ.cutLp W (D J)
  rw [map_sub]
  abel

private theorem isCompact_neck {X : Type*} [TopologicalSpace X] {h : X → ℝ} (hh : Continuous h)
    (hC : IsCompact {x | -1 / 2 ≤ h x}) : IsCompact {x | |h x| ≤ 1 / 2} :=
  hC.of_isClosed_subset (isClosed_le hh.abs continuous_const) fun x (hx : |h x| ≤ 1 / 2) =>
    (by linarith [(abs_le.1 hx).1] : -1 / 2 ≤ h x)

/-- The part of a manifold on which the operators vary is cut off. -/
private theorem isCompactOperator_outer {i : OpenPartialHomeomorph M M} {δ : ℝ}
    {σ₁ σ₂ : M → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W} {b D₁ D₂ : F.jets →L[ℝ] Lp W 2 T.volume}
    (hD₁ : F.HasSymbol σ₁ b D₁) (hD₂ : F.HasSymbol σ₂ b D₂) (hb : F.IsLowerTerm b)
    (hh : Continuous h) (hC : IsCompact {x | -1 / 2 ≤ h x}) (hi : ∀ x ∈ i.source, i x = x)
    (hχ : T.IsSharedCutoff T i δ (neckLeft ∘ h) (neckLeft ∘ h)) (hF : F.IsIdentification F i)
    (hs : ∀ x, h x < 1 / 2 → σ₂ x = σ₁ x) :
    IsCompactOperator (D₂ ∘L hχ.cutJets hF - hχ.cutLp W ∘L D₁) := by
  have h0 (x : M) (hx : (neckLeft ∘ h) x ≠ 0) : h x < 1 / 2 :=
    not_le.1 fun h1 => hx (neckLeft_eq_zero h1)
  have hc : HasCompactSupport fun x => 1 - (neckLeft ∘ h) x :=
    HasCompactSupport.intro hC fun x hx => sub_eq_zero.2 (neckLeft_eq_one (not_le.1 hx).le).symm
  have hK : IsCompact {x | |h x| ≤ 1 / 2} :=
    isCompact_neck hh hC
  refine isCompactOperator_cut hD₁ hD₂ hχ hF hK
    (fun y hy k => frameDeriv_neckLeft_comp hh (not_le.1 hy) k) (fun x hx => ?_)
      (hχ.isCompactOperator_lowerTerm_sub_of_eq hF hi hc hb)
  rw [hs x (h0 x hx), hi x (not_imp_comm.1 hχ.eq_zero hx)]

/-- The common part. -/
private theorem isCompactOperator_inner {i : OpenPartialHomeomorph N M} {δ : ℝ}
    {σ : M → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W} {σ' : N → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W}
    {b D : F.jets →L[ℝ] Lp W 2 T.volume} {b' D' : F'.jets →L[ℝ] Lp W 2 T'.volume}
    (hD : F.HasSymbol σ b D) (hD' : F'.HasSymbol σ' b' D') (hb : F.IsLowerTerm b)
    (hb' : F'.IsLowerTerm b') (hh : Continuous h) (hC : IsCompact {x | -1 / 2 ≤ h x})
    (hC' : IsCompact {y | -1 / 2 ≤ h' y})
    (hχ : T'.IsSharedCutoff T i δ (neckLeft ∘ fun y => -h' y) (neckLeft ∘ fun x => -h x))
    (hF : F'.IsIdentification F i) (hs : ∀ y ∈ i.source, σ' y = σ (i y)) :
    IsCompactOperator (D' ∘L hχ.cutJets hF - hχ.cutLp W ∘L D) := by
  have hK : IsCompact {x | |h x| ≤ 1 / 2} :=
    isCompact_neck hh hC
  refine isCompactOperator_cut hD hD' hχ hF hK (fun y hy k => frameDeriv_neckLeft_comp hh.neg
    ((not_le.1 hy).trans_eq (abs_neg _).symm) k) (fun x hx => hs x (not_imp_comm.1 hχ.eq_zero hx))
      (hχ.isCompactOperator_lowerTerm_sub hF (HasCompactSupport.intro hC' fun y hy => ?_)
        (HasCompactSupport.intro hC fun x hx => ?_) hb hb')
  · have h1 : h' y < -1 / 2 := not_le.1 hy
    exact neckLeft_eq_zero (by linarith : 1 / 2 ≤ -h' y)
  · have h1 : h x < -1 / 2 := not_le.1 hx
    exact neckLeft_eq_zero (by linarith : 1 / 2 ≤ -h x)

section Move

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {δ : ℝ} {r : M → M}
  {O : M → X →L[ℝ] X} {r' : N → N} {O' : N → X →L[ℝ] X}

omit [T2Space M] in
/-- Sections which are moved where they are cut off. -/
private theorem cutLp_eq_of_move {i : OpenPartialHomeomorph M M} (hi : ∀ x ∈ i.source, i x = x)
    (hχ : T.IsSharedCutoff T i δ (neckLeft ∘ h) (neckLeft ∘ h))
    (hr : ∀ x, h x < 1 / 2 → r x = x ∧ O x = .id ℝ X) {f g : Lp X 2 T.volume}
    (hg : g =ᵐ[T.volume] fun x => O x (f (r x))) : hχ.cutLp X g = hχ.cutLp X f := by
  refine Lp.ext ?_
  filter_upwards [hχ.coeFn_cutLp f, hχ.coeFn_cutLp g, hg] with x h1 h2 h3
  rw [h1, h2]
  rcases le_or_gt (1 / 2) (h x) with hx | hx
  · rw [Function.comp_apply, neckLeft_eq_zero hx, zero_smul, zero_smul]
  · by_cases hx' : x ∈ i.source
    · rw [hi x hx', h3, (hr x hx).1, (hr x hx).2, ContinuousLinearMap.id_apply]
    · rw [hχ.eq_zero hx', zero_smul, zero_smul]

omit [T2Space M] in
/-- Sections which are cut off where they are moved. -/
private theorem eq_cutLp_of_move {i : OpenPartialHomeomorph M M}
    (hχ : T.IsSharedCutoff T i δ (neckLeft ∘ h) (neckLeft ∘ h))
    (hr : ∀ x, h x < 1 / 2 → r x = x ∧ O x = .id ℝ X) (hr' : ∀ x, 1 / 2 ≤ h x → 1 / 2 ≤ h (r x))
    (hae : ∀ {p : M → Prop}, (∀ᵐ x ∂T.volume, p x) → ∀ᵐ x ∂T.volume, p (r x))
    {f g : Lp X 2 T.volume} (hg : g =ᵐ[T.volume] fun x => O x (hχ.cutLp X f (r x))) :
    g = hχ.cutLp X f := by
  refine Lp.ext ?_
  filter_upwards [hχ.coeFn_cutLp f, hae (hχ.coeFn_cutLp f), hg] with x h1 h2 h3
  rw [h3]
  rcases le_or_gt (1 / 2) (h x) with hx | hx
  · rw [h1, h2, Function.comp_apply, Function.comp_apply, neckLeft_eq_zero hx,
      neckLeft_eq_zero (hr' x hx), zero_smul, zero_smul, map_zero]
  · rw [(hr x hx).1, (hr x hx).2, ContinuousLinearMap.id_apply]

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [T2Space N] in
/-- Sections over the common part are moved in the same way. -/
private theorem cutLp_eq_of_move_of_move (hj : IsLowerPart j (fun x => -h x) fun y => -h' y)
    (hχ : T'.IsSharedCutoff T j.symm δ (neckLeft ∘ fun y => -h' y) (neckLeft ∘ fun x => -h x))
    (hr : ∀ x, h x < 1 / 2 → r x = x ∧ O x = .id ℝ X)
    (hr' : ∀ y, h' y < 1 / 2 → r' y = y ∧ O' y = .id ℝ X)
    (hjr : ∀ x, 1 / 2 ≤ h x → 1 / 2 ≤ h (r x) ∧ r' (j x) = j (r x) ∧ O' (j x) = O x)
    (hae : ∀ {p : N → Prop}, (∀ᵐ y ∂T'.volume, p y) → ∀ᵐ y ∂T'.volume, p (r' y))
    {f g : Lp X 2 T.volume} {g' : Lp X 2 T'.volume} (hg : g =ᵐ[T.volume] fun x => O x (f (r x)))
    (hg' : g' =ᵐ[T'.volume] fun y => O' y (hχ.cutLp X f (r' y))) : hχ.cutLp X g = g' := by
  refine Lp.ext ?_
  filter_upwards [hχ.coeFn_cutLp g, hae (hχ.coeFn_cutLp f), hg',
    hχ.toIsIdentification.ae_comp hg] with y h1 h2 h3 h4
  rw [h1, h3, h2]
  have hs {x : M} (hx : 1 / 2 ≤ h x) : x ∈ j.source := by
    rw [hj.source_eq]
    exact (by linarith : -h x < 1)
  rcases le_or_gt (1 / 2) (h' y) with hy | hy
  · have hy' : y ∈ j.target := by
      rw [hj.target_eq]
      exact (by linarith : -h' y < 1)
    have h5 : h (j.symm y) = h' y := neg_injective (hj.symm.apply_eq y (by linarith))
    obtain ⟨h6, h7, h8⟩ := hjr (j.symm y) (hy.trans_eq h5.symm)
    rw [j.right_inv hy'] at h7 h8
    have h9 : h' (j (r (j.symm y))) = h (r (j.symm y)) :=
      neg_injective (hj.apply_eq _ (by linarith))
    rw [h4 hy', h7, h8, j.left_inv (hs h6)]
    simp only [Function.comp_apply]
    rw [neckLeft_eq_one (by linarith), neckLeft_eq_one (by rw [h9]; linarith), one_smul, one_smul]
  · rw [(hr' y hy).1, (hr' y hy).2, ContinuousLinearMap.id_apply]
    by_cases hy' : y ∈ j.target
    · have h5 : h (j.symm y) = h' y := by
        rw [hj.target_eq] at hy'
        exact neg_injective (hj.symm.apply_eq y hy')
      obtain ⟨h6, h7⟩ := hr (j.symm y) (h5.trans_lt hy)
      rw [h4 hy', h6, h7, ContinuousLinearMap.id_apply]
    · rw [hχ.eq_zero hy', zero_smul, zero_smul]

end Move

/-- The identity keeps the orientation of one operator. -/
private theorem Orientation.isTurned_refl {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace Z] {D : Z → X →L[ℝ] Y}
    (o : Orientation D) (z z' w : Z) :
    (o.comap (continuous_const (y := w))).IsTurned (o.comap (continuous_const (y := w))) z z'
      (.refl ℝ X) (.refl ℝ Y) 1 where
  apply_eq _ := rfl
  sign_carried _ _ := (one_mul _).symm

variable {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
  {σ : Z → M → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W}
  {σ' : Z → N → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W} {b : F.jets →L[ℝ] Lp W 2 T.volume}
  {b' : F'.jets →L[ℝ] Lp W 2 T'.volume} {D : Z → F.jets →L[ℝ] Lp W 2 T.volume}
  {D' : Z → F'.jets →L[ℝ] Lp W 2 T'.volume} {o : Orientation D} {o' : Orientation D'} {z₀ z₁ : Z}
  {a : F.jets ≃L[ℝ] F.jets} {β : Lp W 2 T.volume ≃L[ℝ] Lp W 2 T.volume} {a' : F'.jets ≃L[ℝ] F'.jets}
  {β' : Lp W 2 T'.volume ≃L[ℝ] Lp W 2 T'.volume} {s s' : ℤ} {r : M → M} {Y : M → V →L[ℝ] V}
  {O : M → W →L[ℝ] W} {r' : N → N} {Y' : N → V →L[ℝ] V} {O' : N → W →L[ℝ] W}

/-- **Symmetries with support in a common part** of two manifolds turn orientations by the same
sign, if the operators vary on this part only and have the same symbols there. -/
theorem Orientation.IsTurned.eq_of_isLowerPart
    (hj : IsLowerPart j (fun x => -h x) fun y => -h' y) (hF : F.IsIdentification F' j)
    (hh : ContMDiff I 𝓘(ℝ) ∞ h) (hh' : ContMDiff I' 𝓘(ℝ) ∞ h')
    (hC : IsCompact {x | -1 / 2 ≤ h x}) (hC' : IsCompact {y | -1 / 2 ≤ h' y})
    (hb : F.IsLowerTerm b) (hb' : F'.IsLowerTerm b') (hD : ∀ z, F.HasSymbol (σ z) b (D z))
    (hD' : ∀ z, F'.HasSymbol (σ' z) b' (D' z)) (hσ : ∀ z, ∀ x ∈ j.source, σ' z (j x) = σ z x)
    (h0 : ∀ z z' x, h x < 1 / 2 → σ z x = σ z' x)
    (h0' : ∀ z z' y, h' y < 1 / 2 → σ' z y = σ' z' y) (hc : Continuous D) (hc' : Continuous D')
    (hf : ∀ z, IsFredholm (D z)) (hf' : ∀ z, IsFredholm (D' z))
    (t : o.IsTurned o z₀ z₁ a β s) (t' : o'.IsTurned o' z₀ z₁ a' β' s')
    (m : F.IsMotion a β r Y O) (m' : F'.IsMotion a' β' r' Y' O')
    (hr : ∀ x, h x < 1 / 2 → r x = x ∧ Y x = .id ℝ V ∧ O x = .id ℝ W)
    (hr' : ∀ y, h' y < 1 / 2 → r' y = y ∧ Y' y = .id ℝ V ∧ O' y = .id ℝ W)
    (hjr : ∀ x, 1 / 2 ≤ h x →
      1 / 2 ≤ h (r x) ∧ r' (j x) = j (r x) ∧ Y' (j x) = Y x ∧ O' (j x) = O x) : s = s' := by
  have := FiniteDimensional.complete ℝ W
  let P := hj.isBundlePasting hF hh hh' (isCompact_neck hh.continuous hC)
    (isCompact_neck hh'.continuous hC')
  have hrr' (y : N) (hy : 1 / 2 ≤ h' y) : 1 / 2 ≤ h' (r' y) := by
    have hy' : y ∈ j.target := by
      rw [hj.target_eq]
      exact (by linarith : -h' y < 1)
    have h5 : h (j.symm y) = h' y := neg_injective (hj.symm.apply_eq y (by linarith))
    obtain ⟨h6, h7, -⟩ := hjr (j.symm y) (hy.trans_eq h5.symm)
    rw [j.right_inv hy'] at h7
    rw [h7, neg_injective (hj.apply_eq _ (by linarith))]
    exact h6
  have h1 := P.jetExchange.mul_eq_mul (P.lpExchange W) (D₁ := D) (D₂ := fun _ => D' z₀)
    (D₃ := fun _ => D z₀) (D₄ := D') hc continuous_const continuous_const hc' hf (fun _ => hf' z₀)
    (fun _ => hf z₀) hf' (fun z => ?_) (fun z => ?_) (fun z => ?_) (fun z => ?_) t
    (o'.isTurned_refl z₀ z₁ z₀) (o.isTurned_refl z₀ z₁ z₀) t' (fun J => ?_) (fun J => ?_)
    (fun J => rfl) (fun J => ?_) (fun f => ?_) (fun f => ?_) (fun f => rfl) (fun f => ?_)
  · rwa [mul_one, one_mul] at h1
  · exact isCompactOperator_outer (hD z) (hD z₀) hb hh.continuous hC (fun _ _ => rfl)
      P.isSharedCutoff₁₃ P.isIdentification₁₃.symm fun x hx => h0 _ _ x hx
  · refine isCompactOperator_inner (hD z) (hD' z) hb hb' hh.continuous hC hC' P.isSharedCutoff₁₄
      P.isIdentification₁₄.symm fun y hy => ?_
    rw [← hσ z _ (j.map_target hy), j.right_inv hy]
  · exact isCompactOperator_inner (hD' z₀) (hD z₀) hb' hb hh'.continuous hC' hC P.isSharedCutoff₂₃
      P.isIdentification₂₃.symm fun x hx => (hσ z₀ x hx).symm
  · exact isCompactOperator_outer (hD' z₀) (hD' z) hb' hh'.continuous hC' (fun _ _ => rfl)
      P.isSharedCutoff₂₄ P.isIdentification₂₄.symm fun y hy => h0' _ _ y hy
  · refine F.injective_jetValue ?_
    have e1 := P.isSharedCutoff₁₃.jetValue_cutJets P.isIdentification₁₃.symm (a J)
    have e2 := P.isSharedCutoff₁₃.jetValue_cutJets P.isIdentification₁₃.symm J
    exact e1.trans ((cutLp_eq_of_move (fun _ _ => rfl) P.isSharedCutoff₁₃
      (fun x hx => ⟨(hr x hx).1, (hr x hx).2.1⟩) (m.jetValue_eq J)).trans e2.symm)
  · refine F'.injective_jetValue ?_
    have e1 := P.isSharedCutoff₁₄.jetValue_cutJets P.isIdentification₁₄.symm (a J)
    have e2 := P.isSharedCutoff₁₄.jetValue_cutJets P.isIdentification₁₄.symm J
    have e3 := m'.jetValue_eq (P.jetExchange.inner₁₄ J)
    refine e1.trans (cutLp_eq_of_move_of_move hj P.isSharedCutoff₁₄
      (fun x hx => ⟨(hr x hx).1, (hr x hx).2.1⟩)
      (fun y hy => ⟨(hr' y hy).1, (hr' y hy).2.1⟩)
      (fun x hx => ⟨(hjr x hx).1, (hjr x hx).2.1, (hjr x hx).2.2.1⟩) m'.ae_comp
      (m.jetValue_eq J) ?_)
    rw [← e2]
    exact e3
  · refine F'.injective_jetValue ?_
    have e1 := P.isSharedCutoff₂₄.jetValue_cutJets P.isIdentification₂₄.symm J
    have e2 := m'.jetValue_eq (P.jetExchange.outer₂₄ J)
    refine e1.trans (eq_cutLp_of_move P.isSharedCutoff₂₄
      (fun y hy => ⟨(hr' y hy).1, (hr' y hy).2.1⟩) hrr' m'.ae_comp
      ?_).symm
    rw [← e1]
    exact e2
  · exact cutLp_eq_of_move (fun _ _ => rfl) P.isSharedCutoff₁₃
      (fun x hx => ⟨(hr x hx).1, (hr x hx).2.2⟩) (m.apply_eq f)
  · exact cutLp_eq_of_move_of_move hj P.isSharedCutoff₁₄
      (fun x hx => ⟨(hr x hx).1, (hr x hx).2.2⟩)
      (fun y hy => ⟨(hr' y hy).1, (hr' y hy).2.2⟩)
      (fun x hx => ⟨(hjr x hx).1, (hjr x hx).2.1, (hjr x hx).2.2.2⟩) m'.ae_comp (m.apply_eq f)
      (m'.apply_eq _)
  · exact (eq_cutLp_of_move P.isSharedCutoff₂₄
      (fun y hy => ⟨(hr' y hy).1, (hr' y hy).2.2⟩) hrr' m'.ae_comp (m'.apply_eq _)).symm

end FurtherProofs.InstantonKnot
