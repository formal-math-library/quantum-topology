/-
Slice terms attached to the ends of a manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.FarOperators

/-!
# Slice terms at the ends of a manifold

A bounded operator on the square integrable sections over the slice of an end acts on the sections
over the manifold far out on this end.  An operator of Dirac type whose part of order zero is given
by such operators, up to a compact operator, has the expected limits at the ends.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.lineTerm`: the operator over the cylinder.
* `FurtherProofs.InstantonKnot.IsEndSystem.endTerm`: the operator over the manifold.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.eventually_add_sum_attach_mem`: slice terms at the ends
  give an operator with these limits.
* `FurtherProofs.InstantonKnot.IsEndSystem.mem_endClass_of_isCompactOperator`: the limits of
  operators whose part of order zero is given by slice terms far out.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- One of the ends is taken away first. -/
theorem core_apply_eq {ι κ E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {E₀ F₀ : κ → Type*} [∀ k, NormedAddCommGroup (E₀ k)]
    [∀ k, NormedSpace ℝ (E₀ k)] [∀ k, NormedAddCommGroup (F₀ k)] [∀ k, NormedSpace ℝ (F₀ k)]
    [Fintype κ] [DecidableEq κ] (P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)) (a : ι) (k : κ)
    (u : E) : core P a u = u - (P k a).tail u - ∑ j ∈ Finset.univ.erase k, (P j a).tail u := by
  rw [core, sub_apply, sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), sub_sub]
  rfl

section Attached

variable {ι κ E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E₀ F₀ : κ → Type*} [∀ k, NormedAddCommGroup (E₀ k)]
  [∀ k, NormedSpace ℝ (E₀ k)] [∀ k, NormedAddCommGroup (F₀ k)] [∀ k, NormedSpace ℝ (F₀ k)]
  {l : Filter ι} {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)}
  {Y : ∀ k, ι → ι → Pieces (E₀ k) (F₀ k) (E₀ k × E₀ k) (F₀ k × F₀ k)} {T : E →L[ℝ] F}
  {K U : ∀ k, E₀ k →L[ℝ] F₀ k}

/-- Far out on its end an attached operator looks like the operator over the cylinder. -/
private theorem eventually_isSplitting_attach [Finite κ] (hP : AreEndCuts l P Y) (k : κ)
    (hU : ∀ᶠ a in l, IsSplitting l (Y k a) (fun _ => U k) ((U k).prodMap (U k))) :
    ∀ᶠ a in l, IsSplitting l (P k) (fun _ => (P k a).attach (U k))
      (((P k a).attach (U k)).prodMap (U k)) ∧ ∀ j ≠ k, IsSplitting l (P j)
        (fun _ => (P k a).attach (U k)) (((P k a).attach (U k)).prodMap 0) := by
  have h1 : ∀ᶠ a in l, ∀ j ≠ k, ∀ᶠ b in l,
      Pieces.IsTwoCuts (P j b) (P k a).swap (P k a).swap (P j b) :=
    eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj => hP.different hj.symm
  obtain ⟨c, hc1, -, hc⟩ := (hP.isExhausting k).exists_one_le 1
  filter_upwards [hU, hP.same k, h1, hc] with a h2 h3 h4 ha
  refine ⟨fun ε hε => ?_, fun j hj ε hε => (h4 j hj).mono fun b hb =>
    (hb.isSplit_attach_swap (U k)).mono hε.le⟩
  have hc2 : 0 < c ^ 2 := by positivity
  filter_upwards [h2 (ε / c ^ 2) (by positivity), h3] with b h5 h6
  exact (h6.isSplit_attach ha ha hc1 (by positivity) h5).mono (mul_div_cancel₀ ε hc2.ne').le

omit [∀ k, NormedAddCommGroup (E₀ k)] [∀ k, NormedSpace ℝ (E₀ k)]
  [∀ k, NormedAddCommGroup (F₀ k)] [∀ k, NormedSpace ℝ (F₀ k)] in
/-- Differences of operators which split. -/
theorem isSplitting_of_eq_sub {Q : ι → Pieces E F (E × E) (F × F)} {X Y Z : E →L[ℝ] F}
    (hX : X = Y - Z) (hY : IsSplitting l Q (fun _ => Y) (Y.prodMap Y))
    (hZ : IsSplitting l Q (fun _ => Z) (Z.prodMap Z)) :
    IsSplitting l Q (fun _ => X) (X.prodMap X) := by
  subst hX
  exact hY.sub hZ

/-- **Operators over the cylinders are attached** to all ends of a manifold. -/
theorem AreEndCuts.eventually_isSplitting_sum [Fintype κ] (hP : AreEndCuts l P Y)
    (hT : ∀ k, IsSplitting l (P k) (fun _ => T) (T.prodMap (K k)))
    (hU : ∀ k, ∀ᶠ a in l, IsSplitting l (Y k a) (fun _ => U k) ((U k).prodMap (U k))) :
    ∀ᶠ a in l, ∀ k, IsSplitting l (P k) (fun _ => T + ∑ j, (P j a).attach (U j))
      ((T + ∑ j, (P j a).attach (U j)).prodMap (K k + U k)) := by
  classical
  filter_upwards [eventually_all.2 fun k => eventually_isSplitting_attach hP k (hU k)] with a ha k
  have h1 (s : Finset κ) (hs : k ∉ s) : IsSplitting l (P k)
      (fun _ => ∑ j ∈ s, (P j a).attach (U j)) ((∑ j ∈ s, (P j a).attach (U j)).prodMap 0) := by
    induction s using Finset.induction_on with
    | empty =>
      have h2 : (0 : E →L[ℝ] F).prodMap (0 : E₀ k →L[ℝ] F₀ k) = 0 :=
        ContinuousLinearMap.ext fun _ => rfl
      refine fun ε hε => .of_forall fun b => ⟨fun u => ?_, fun v => ?_⟩ <;>
      · rw [Finset.sum_empty, h2, zero_apply, zero_apply, map_zero, sub_zero, norm_zero]
        positivity
    | insert j s hj ih =>
      rw [Finset.mem_insert, not_or] at hs
      have h2 := ((ha j).2 k hs.1).add (ih hs.2)
      simp only [Finset.sum_insert hj]
      convert h2 using 1
      exact ContinuousLinearMap.ext fun v => Prod.ext rfl (add_zero _).symm
  have h2 := (hT k).add ((ha k).1.add (h1 (Finset.univ.erase k) (Finset.notMem_erase k _)))
  simp only [Finset.add_sum_erase _ (fun j => (P j a).attach (U j)) (Finset.mem_univ k)] at h2
  convert h2 using 1
  rw [← Finset.add_sum_erase _ (fun j => (P j a).attach (U j)) (Finset.mem_univ k)]
  exact ContinuousLinearMap.ext fun v => Prod.ext rfl (congrArg (K k v.2 + ·) (add_zero _).symm)

/-- Attached operators have these limits if they are compact off the ends. -/
private theorem add_sum_attach_mem [Fintype κ] {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {D : E →L[ℝ] F} {J : E →L[ℝ] Z} {t : κ → Z →L[ℝ] F}
    {K' : ∀ k, E₀ k →L[ℝ] F₀ k} {a : ι} (ht : ∀ k, (P k a).attach (U k) = t k ∘L J)
    (hK : ∀ k u, K' k u = K k u + U k u)
    (hD : ∀ k, IsSplitting l (P k) (fun _ => D + ∑ k, (P k a).attach (U k))
      ((D + ∑ k, (P k a).attach (U k)).prodMap (K k + U k)))
    (hB : ∀ b, ((∑ k, t k) ∘L J) ∘L core P b ∈ approximable E F) :
    D + ∑ k, (P k a).attach (U k) ∈ endClass l P D K' := by
  refine ⟨.of_forall fun b => ?_, fun k => ?_⟩
  · rw [add_sub_cancel_left, Finset.sum_congr rfl fun k _ => ht k,
      ← ContinuousLinearMap.finsetSum_comp]
    exact hB b
  · rw [show K' k = K k + U k from ContinuousLinearMap.ext (hK k)]
    exact hD k

/-- An operator has the limits of the attached operators if the rest is small far out. -/
theorem mem_endClass_of_isSplitting [Fintype κ] {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {D : E →L[ℝ] F} {J : E →L[ℝ] Z} {B : Z →L[ℝ] F} {t : κ → Z →L[ℝ] F}
    {K' : ∀ k, E₀ k →L[ℝ] F₀ k} {a : ι} (hT : ∀ u, T u = D u + B (J u))
    (ht : ∀ k, (P k a).attach (U k) = t k ∘L J) (hK : ∀ k u, K' k u = K k u + U k u)
    (hD : ∀ k, IsSplitting l (P k) (fun _ => D + ∑ k, (P k a).attach (U k))
      ((D + ∑ k, (P k a).attach (U k)).prodMap (K k + U k)))
    (hA : ∀ k, IsSplitting l (P k) (fun _ => (B - ∑ k, t k) ∘L J)
      (((B - ∑ k, t k) ∘L J).prodMap 0))
    (hB : ∀ b, (B ∘L J) ∘L core P b ∈ approximable E F) : T ∈ endClass l P D K' := by
  have h1 : T - D = B ∘L J := ContinuousLinearMap.ext fun u => sub_eq_of_eq_add' (hT u)
  have h2 : T = D + ∑ k, (P k a).attach (U k) + (B - ∑ k, t k) ∘L J := by
    refine ContinuousLinearMap.ext fun u => ?_
    simp only [hT, ht, add_apply, sum_apply, sub_apply, ContinuousLinearMap.comp_apply]
    abel
  refine ⟨.of_forall fun b => h1 ▸ hB b, fun k => ?_⟩
  have h3 : T.prodMap (K' k) = (D + ∑ k, (P k a).attach (U k)).prodMap (K k + U k) +
      ((B - ∑ k, t k) ∘L J).prodMap 0 :=
    ContinuousLinearMap.ext fun v => Prod.ext (DFunLike.congr_fun h2 v.1)
      ((hK k v.2).trans (add_zero _).symm)
  rw [h3]
  nth_rw 1 [h2]
  exact (hD k).add (hA k)

end Attached

section Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁] [MeasurableSpace M₁] [BorelSpace M₁] [BoundarylessManifold I₁ M₁]
  [SigmaCompactSpace M₁] [T2Space M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] [MeasurableSpace M₂] [BorelSpace M₂] [BoundarylessManifold I₂ M₂]
  [SigmaCompactSpace M₂] [T2Space M₂] {n : ℕ} {T : MetricFrame I M n} {T₁ : MetricFrame I₁ M₁ n}
  {T₂ : MetricFrame I₂ M₂ n} {s₁ : M₁ → ℝ} {s₂ : M₂ → ℝ} {r : ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {F : MetricBundle T V} {F₁ : MetricBundle T₁ V} {F₂ : MetricBundle T₂ V}
  {γ : Fin n → V →L[ℝ] W}

/-- The principal part commutes with cutting off up to the gradient of the cut-off. -/
private theorem intertwines_diracOperator_zero {j : OpenPartialHomeomorph M₁ M} {δ : ℝ}
    {χ₁ : M₁ → ℝ} {χ : M → ℝ} (h : T₁.IsSharedCutoff T j δ χ₁ χ) (hF : F₁.IsIdentification F j) :
    h.Intertwines hF (F.diracOperator γ 0) (F₁.diracOperator γ 0) (‖symbolMap γ‖ * δ + 0) := by
  refine (h.intertwines_symbol hF (symbolMap γ)).add ⟨fun J => ?_, fun J => ?_⟩
  · refine (norm_eq_zero.2 ?_).trans_le (zero_mul ‖J‖).ge
    exact (congrArg (0 - ·) (map_zero (h.cutLp W))).trans (sub_zero 0)
  · refine (norm_eq_zero.2 ?_).trans_le (zero_mul ‖J‖).ge
    exact (congrArg (0 - ·) (map_zero (h.symm.cutLp W))).trans (sub_zero 0)

/-- **An operator of order zero over the second half**, attached to the manifold, has the order
zero. -/
theorem LongNeck.attach_comp_jetValue (X : LongNeck T₁ s₁ T₂ s₂ T r)
    (hF₁ : F₁.IsIdentification F X.left) (hF₂ : F₂.IsIdentification F X.right)
    (t : Lp V 2 T₂.volume →L[ℝ] Lp W 2 T₂.volume) :
    (X.pieces W hF₁ hF₂).attach (t ∘L F₂.jetValue) =
      (X.swap.isSharedCutoff.symm.cutLp W ∘L t ∘L X.swap.isSharedCutoff.cutLp V) ∘L F.jetValue := by
  have h1 (K : F.jets) : F₂.jetValue ((X.pieces W hF₁ hF₂).cut K).2 =
      X.swap.isSharedCutoff.cutLp V (F.jetValue K) := X.swap.isSharedCutoff.jetValue_cutJets hF₂ K
  refine ContinuousLinearMap.ext fun K => ?_
  refine (congrArg (fun f => (X.pieces W hF₁ hF₂).glueF (0, t f)) (h1 K)).trans ?_
  exact (congrArg (· + _) (map_zero (X.isSharedCutoff.symm.cutLp W))).trans (zero_add _)

/-- **Operators of order zero over the halves** act on the manifold as an operator of order zero. -/
theorem LongNeck.exists_eq_comp_jetValue (X : LongNeck T₁ s₁ T₂ s₂ T r)
    (hF₁ : F₁.IsIdentification F X.left) (hF₂ : F₂.IsIdentification F X.right)
    (B₁ : Lp V 2 T₁.volume →L[ℝ] Lp W 2 T₁.volume) (B₂ : Lp V 2 T₂.volume →L[ℝ] Lp W 2 T₂.volume) :
    ∃ B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume, (X.pieces W hF₁ hF₂).glueF ∘L
      (B₁ ∘L F₁.jetValue).prodMap (B₂ ∘L F₂.jetValue) ∘L (X.pieces W hF₁ hF₂).cut =
        B ∘L F.jetValue := by
  refine ⟨(X.pieces W hF₁ hF₂).glueF ∘L B₁.prodMap B₂ ∘L
    (X.isSharedCutoff.cutLp V).prod (X.swap.isSharedCutoff.cutLp V),
      ContinuousLinearMap.ext fun K => ?_⟩
  have h1 : F₁.jetValue ((X.pieces W hF₁ hF₂).cut K).1 =
      X.isSharedCutoff.cutLp V (F.jetValue K) := X.isSharedCutoff.jetValue_cutJets hF₁ K
  have h2 : F₂.jetValue ((X.pieces W hF₁ hF₂).cut K).2 =
      X.swap.isSharedCutoff.cutLp V (F.jetValue K) := X.swap.isSharedCutoff.jetValue_cutJets hF₂ K
  exact congrArg₂ (fun f g => (X.pieces W hF₁ hF₂).glueF (B₁ f, B₂ g)) h1 h2

/-- The principal part of an operator splits in a long neck. -/
private theorem isSplit_diracOperator_zero (X : LongNeck T₁ s₁ T₂ s₂ T r)
    (hF₁ : F₁.IsIdentification F X.left) (hF₂ : F₂.IsIdentification F X.right) :
    (X.pieces W hF₁ hF₂).IsSplit (F.diracOperator γ 0)
      ((F₁.diracOperator γ 0).prodMap (F₂.diracOperator γ 0))
        (2 * (‖symbolMap γ‖ * (neckSlope / r) + 0)) :=
  LongNeck.isSplit (intertwines_diracOperator_zero _ hF₁) (intertwines_diracOperator_zero _ hF₂)
    (add_nonneg (mul_nonneg (symbolMap γ).opNorm_nonneg (div_nonneg neckSlope_nonneg X.pos.le))
      le_rfl)

/-- **The principal part of an operator splits** in longer and longer necks. -/
theorem LongNeck.isSplitting_diracOperator_zero {ι : Type*} {l : Filter ι} {M : ι → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) n} {r : ι → ℝ}
    (X : ∀ i, LongNeck T₁ s₁ T₂ s₂ (T i) (r i)) (hr : Tendsto r l atTop)
    {F : ∀ i, MetricBundle (T i) V} (hF₁ : ∀ i, F₁.IsIdentification (F i) (X i).left)
    (hF₂ : ∀ i, F₂.IsIdentification (F i) (X i).right) :
    IsSplitting l (fun i => (X i).pieces W (hF₁ i) (hF₂ i)) (fun i => (F i).diracOperator γ 0)
      ((F₁.diracOperator γ 0).prodMap (F₂.diracOperator γ 0)) := fun ε hε => by
  have h1 : Tendsto (fun i => 2 * (‖symbolMap γ‖ * (neckSlope / r i) + 0)) l (𝓝 0) := by
    simpa using ((hr.const_div_atTop neckSlope).const_mul ‖symbolMap γ‖).const_mul 2
  filter_upwards [h1.eventually_le_const hε] with i hi
  exact (isSplit_diracOperator_zero (X i) _ _).mono hi

end Neck

namespace IsEndSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [T2Space M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {κ : Type*}
  {τ : M → ℝ} {Φ : κ → T.End J} (h : IsEndSystem τ Φ)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {G : MetricBundle T V'} {F' : ∀ k, MetricBundle (Φ k).frame.cylinder V'}
  (hF' : ∀ k c, (F' k).IsIdentification (F' k) (translate (Φ k).Slice c))
  (hG : ∀ k, (F' k).IsIdentification G (Φ k).map)

section Core

/-- The part of a section over one end vanishes on the other ends. -/
private theorem tail_mem {j k : κ} (hjk : j ≠ k) (a : Ioi (0 : ℝ)) (K : G.jets) :
    (h.pieces j W (hF' j) (hG j) a).tail K ∈ G.supportedJets ((Φ k).map.target)ᶜ := by
  have h1 := (LongNeck.IsSelf.mk (X := h.neck j a.2) (fun _ => rfl) fun _ => rfl).glue_sub_mem
    (W := W) (h.isIdentification_neck_left j a.2 G)
      (h.isIdentification_neck_right j a.2 (hF' j) (hG j))
        (0, ((h.pieces j W (hF' j) (hG j) a).cut K).2)
  rw [sub_zero] at h1
  refine MetricBundle.supportedJets_mono (compl_subset_compl.2 fun x hx => ?_) h1
  by_contra h2
  have h3 : 0 < lateTimeOn τ Φ {j} x := (half_pos a.2).trans_le (not_lt.1 h2)
  obtain ⟨_, rfl, p, hp, rfl⟩ := h.lateTimeOn_pos_iff.1 h3
  exact disjoint_left.1 (h.disjoint hjk)
    ((Φ _).map.map_source (((Φ _).mem_source_map p).2 (by linarith))) hx

/-- The rest of a section vanishes far out on the end. -/
private theorem jetValue_sub_tail_eq_zero (k : κ) (a : Ioi (0 : ℝ)) (K : G.jets) :
    ∀ᵐ x ∂T.volume, x ∈ (Φ k).map.target → 3 / 2 * a + 3 < τ x →
      G.jetValue (K - (h.pieces k W (hF' k) (hG k) a).tail K) x = 0 := by
  filter_upwards [(h.neck k a.2).jetValue_sub_glue_cut_snd (W := W)
    (h.isIdentification_neck_left k a.2 G) (h.isIdentification_neck_right k a.2 (hF' k) (hG k)) K]
    with x h1 hx hxR
  refine h1 ?_
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (Φ k).map.source, (Φ k).map p = x :=
    ⟨_, (Φ k).map.map_target hx, (Φ k).map.right_inv hx⟩
  rw [h.apply_map k p hp] at hxR
  show (a : ℝ) / 2 ≤ lateTimeOn τ Φ {k} ((Φ k).map p) - a
  rw [h.lateTimeOn_map (mem_singleton k) hp, lateTime_of_ge (by linarith [a.2.out])]
  linarith

variable [Fintype κ]

/-- Off the ends a section vanishes far out. -/
private theorem jetValue_core_eq_zero (a : Ioi (0 : ℝ)) (K : G.jets) : ∀ᵐ x ∂T.volume,
    3 / 2 * a + 3 < τ x → G.jetValue (core (fun k => h.pieces k W (hF' k) (hG k)) a K) x = 0 := by
  classical
  have h1 (k : κ) : ∀ᵐ x ∂T.volume, x ∈ (Φ k).map.target → 3 / 2 * a + 3 < τ x →
      G.jetValue (core (fun k => h.pieces k W (hF' k) (hG k)) a K) x = 0 := by
    rw [core_apply_eq _ a k, map_sub]
    filter_upwards [h.jetValue_sub_tail_eq_zero (W := W) hF' hG k a K,
      MetricBundle.mem_supportedJets.1 (sum_mem fun j hj =>
        h.tail_mem (W := W) hF' hG (Finset.ne_of_mem_erase hj) a K),
      Lp.coeFn_sub (G.jetValue (K - (h.pieces k W (hF' k) (hG k) a).tail K)) (G.jetValue
        (∑ j ∈ Finset.univ.erase k, (h.pieces j W (hF' j) (hG j) a).tail K))]
      with x h5 h6 h7 hx hxR
    rw [h7, Pi.sub_apply, (h6 (not_not.2 hx)).1, sub_zero, h5 hx hxR]
  filter_upwards [ae_all_iff.2 h1] with x hx hxR
  obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (x := x) (by linarith [a.2.out])
  exact hx k ((Φ k).map.map_source hp) hxR

omit [J.Boundaryless] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [Fintype κ] in
include h in
/-- Terms of order zero are compact on the sections which vanish far out. -/
private theorem comp_mem_approximable_of_far (B : Lp V' 2 T.volume →L[ℝ] Lp W 2 T.volume) {R : ℝ}
    {C : G.jets →L[ℝ] G.jets} (hC : ∀ K, ∀ᵐ x ∂T.volume, R < τ x → G.jetValue (C K) x = 0) :
    (B ∘L G.jetValue) ∘L C ∈ approximable G.jets (Lp W 2 T.volume) := by
  have h1 : ContMDiff I 𝓘(ℝ) ∞ fun x => stepCutoff R (τ x) :=
    (contDiff_stepCutoff R).contMDiff.comp h.contMDiff
  have hc : HasCompactSupport fun x => stepCutoff R (τ x) :=
    .intro (h.isCompact_le (R + 1)) fun x hx => stepCutoff_eq_zero (not_le.1 hx).le
  have hθ := MetricBundle.isBoundedCutoff_of_hasCompactSupport T h1 hc
  have h2 := mem_approximable_comp (mem_approximable_of_isCompactOperator (X := Lp W 2 T.volume)
    (K := B ∘L G.jetValue ∘L G.jetSmul hθ)
      ((G.isCompactOperator_jetValue_jetSmul hθ hc).clm_comp B)) C
  have h3 (K : G.jets) : G.jetValue (C K) = G.jetValue (G.jetSmul hθ (C K)) := by
    refine Lp.ext ?_
    filter_upwards [hC K, MetricBundle.coeFn_jetValue_jetSmul hθ (C K)] with x h3 h4
    rw [h4]
    rcases le_or_gt (τ x) R with hx | hx
    · rw [stepCutoff_eq_one hx, one_smul]
    · rw [h3 hx, smul_zero]
  exact (congrArg (· ∈ approximable G.jets (Lp W 2 T.volume))
    (ContinuousLinearMap.ext fun K => congrArg B (h3 K))).mpr h2

/-- **Terms of order zero** are limits of operators of finite rank off the ends. -/
theorem comp_core_mem (B : Lp V' 2 T.volume →L[ℝ] Lp W 2 T.volume) (a : Ioi (0 : ℝ)) :
    (B ∘L G.jetValue) ∘L core (fun k => h.pieces k W (hF' k) (hG k)) a ∈
      approximable G.jets (Lp W 2 T.volume) :=
  h.comp_mem_approximable_of_far B (h.jetValue_core_eq_zero hF' hG a)

end Core

variable {γ : Fin (n + 1) → V' →L[ℝ] W}

/-- **The principal part splits** on the ends. -/
theorem isSplitting_diracOperator_zero (k : κ) :
    IsSplitting atTop (h.pieces k W (hF' k) (hG k)) (fun _ => G.diracOperator γ 0)
      ((G.diracOperator γ 0).prodMap ((F' k).diracOperator γ 0)) :=
  LongNeck.isSplitting_diracOperator_zero (fun r : Ioi (0 : ℝ) => h.neck k r.2)
    (map_val_Ioi_atTop 0).le _ _

variable {F : ∀ k, MetricBundle (Φ k).frame V} {L : V' →L[ℝ] V} {L' : V →L[ℝ] W}
  {β : ∀ k, Completion (SmoothSection (F k)) →L[ℝ] Completion (SmoothSection (F k))}

set_option maxSynthPendingDepth 3

/-- The operator `β` on the slices of the square integrable sections over a cylinder.  The maps `L`
and `L'` compare the values over the cylinder with those over the slice. -/
def _root_.FurtherProofs.InstantonKnot.MetricBundle.lineTerm {Ψ : T.End J}
    (F : MetricBundle Ψ.frame V) (L : V' →L[ℝ] V) (L' : V →L[ℝ] W)
    (β : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :
    Lp V' 2 Ψ.frame.cylinder.volume →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume :=
  L'.compLpL 2 _ ∘L F.sliceTerm (.const ℝ β) ∘L L.compLpL 2 _

/-- The operator `β` on the slices of an end, far out. -/
def endTerm (F : ∀ k, MetricBundle (Φ k).frame V) (L : V' →L[ℝ] V) (L' : V →L[ℝ] W)
    (a : Ioi (0 : ℝ)) (k : κ)
    (β : Completion (SmoothSection (F k)) →L[ℝ] Completion (SmoothSection (F k))) :
    Lp V' 2 T.volume →L[ℝ] Lp W 2 T.volume :=
  (h.neck k a.2).swap.isSharedCutoff.symm.cutLp W ∘L (F k).lineTerm L L' β ∘L
    (h.neck k a.2).swap.isSharedCutoff.cutLp V'

private theorem attach_comp_jetValue (a : Ioi (0 : ℝ)) (k : κ) :
    (h.pieces k W (hF' k) (hG k) a).attach ((F k).lineTerm L L' (β k) ∘L (F' k).jetValue) =
      h.endTerm F L L' a k (β k) ∘L G.jetValue :=
  (h.neck k a.2).attach_comp_jetValue _ _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
include hF' in
private theorem isSplitting_lineTerm (k : κ) (a : Ioi (0 : ℝ)) :
    IsSplitting atTop (MetricFrame.End.laterPieces W (hF' k) a)
      (fun _ => (F k).lineTerm L L' (β k) ∘L (F' k).jetValue)
      (((F k).lineTerm L L' (β k) ∘L (F' k).jetValue).prodMap
        ((F k).lineTerm L L' (β k) ∘L (F' k).jetValue)) := by
  refine isSplitting_of_eq_sub (Y := (F k).lineOperator (F' k) 0 L L' (.const ℝ (β k)))
    (Z := (F k).lineOperator (F' k) 0 L L' (.const ℝ 0)) ?_
    (MetricBundle.isSplitting_of_mem_lineOperators (hF' k)
      (MetricBundle.const_mem_lineOperators (β k)))
    (MetricBundle.isSplitting_of_mem_lineOperators (hF' k)
      (MetricBundle.const_mem_lineOperators 0))
  refine ContinuousLinearMap.ext fun K => ?_
  refine .trans ?_ (MetricBundle.lineOperator_sub_apply (.const ℝ 0) (.const ℝ (β k)) K).symm
  exact congrArg (fun b => L'.compLpL 2 _ ((F k).sliceTerm b (L.compLpL 2 _ ((F' k).jetValue K))))
    (BoundedContinuousFunction.ext fun _ => (sub_zero (β k)).symm)

variable [Fintype κ] {B : Lp V' 2 T.volume →L[ℝ] Lp W 2 T.volume}

/-- **Slice terms which are attached to the ends** give an operator with these limits. -/
theorem eventually_add_sum_attach_mem : ∀ᶠ a in atTop, G.diracOperator γ 0 + ∑ k,
      (h.pieces k W (hF' k) (hG k) a).attach ((F k).lineTerm L L' (β k) ∘L (F' k).jetValue) ∈
    endClass atTop (fun k => h.pieces k W (hF' k) (hG k)) (G.diracOperator γ 0)
      fun k => (F k).lineOperator (F' k) γ L L' (.const ℝ (β k)) := by
  have h1 (k : κ) := isSplitting_lineTerm (W := W) (L := L) (L' := L') (β := β) hF' k
  filter_upwards [(h.areEndCuts hF' hG).eventually_isSplitting_sum
    (h.isSplitting_diracOperator_zero hF' hG (γ := γ)) fun k => .of_forall (h1 k)] with a ha
  exact add_sum_attach_mem (J := G.jetValue) (t := fun k => h.endTerm F L L' a k (β k))
    (fun k => h.attach_comp_jetValue hF' hG a k) (fun k K => (F' k).diracOperator_eq_add K) ha
      (h.comp_core_mem hF' hG _)

/-- The operator over the manifold has the limits at the ends which are given by the slice terms if
its part of order zero is given by them far out, up to a compact operator. -/
theorem mem_endClass_of_isCompactOperator (hB : ∃ᶠ a in atTop,
      IsCompactOperator ((B - ∑ k, h.endTerm F L L' a k (β k)) ∘L G.jetValue)) :
    G.diracOperator γ B ∈ endClass atTop (fun k => h.pieces k W (hF' k) (hG k))
      (G.diracOperator γ 0) fun k => (F k).lineOperator (F' k) γ L L' (.const ℝ (β k)) := by
  have h1 (k : κ) := isSplitting_lineTerm (W := W) (L := L) (L' := L') (β := β) hF' k
  obtain ⟨a, hB, h2⟩ := (hB.and_eventually ((h.areEndCuts hF' hG).eventually_isSplitting_sum
    (h.isSplitting_diracOperator_zero hF' hG (γ := γ)) fun k => .of_forall (h1 k))).exists
  exact mem_endClass_of_isSplitting (J := G.jetValue) (t := fun k => h.endTerm F L L' a k (β k))
    (fun K => G.diracOperator_eq_add K) (fun k => h.attach_comp_jetValue hF' hG a k)
    (fun k K => (F' k).diracOperator_eq_add K) h2 (fun k =>
      h.isSplitting_of_isSmallFarOut (hF' k) (hG k) (isSmallFarOut_of_mem_approximable _
        (mem_approximable_of_isCompactOperator hB))) (h.comp_core_mem hF' hG B)

end IsEndSystem

end FurtherProofs.InstantonKnot
