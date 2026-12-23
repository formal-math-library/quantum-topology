/-
Redrawing two diagrams side by side, on chains.
-/
import Canon.Lemmas.FurtherProofs.SplitProduct.SideMap
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.ResolutionTrace

/-!
# Redrawings side by side

When two links are redrawn and a link with them as parts is redrawn too, the traces of the whole
carry the join of two classes to the join of their images under the traces of the parts, so the
map of the whole is the split product of those of the parts; if the parts change sides, the
factors are exchanged with the sign of their degrees.

* `FurtherProofs.SplitProduct.renumberSign_joint`: the sign of renumbering two blocks.
* `FurtherProofs.SplitProduct.exists_split_redrawn`: traces of wholes split into those of parts.
* `FurtherProofs.SplitProduct.homologyMap_splitMul_redrawn`: **redrawing respects the product.**
* `FurtherProofs.SplitProduct.homologyMap_splitMul_redrawn_swap`: **and exchanges the factors.**
-/

open Set GlFoam FoamCat
open FloerLinks.TraceMatching

noncomputable section

namespace FurtherProofs.SplitProduct

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

/-! ### Signs -/

variable {X Y Z X' Y' Z' : DrawnDiagram}

theorem Beside.cross_inl_lt_inl (B : Beside X Y Z) {a a' : Fin X.numCrossings} :
    B.cross (.inl a) < B.cross (.inl a') ↔ a < a' := by
  rw [Fin.lt_def, Fin.lt_def, B.cross_val, B.cross_val]
  exact Iff.rfl

theorem Beside.cross_inr_lt_inr (B : Beside X Y Z) {b b' : Fin Y.numCrossings} :
    B.cross (.inr b) < B.cross (.inr b') ↔ b < b' := by
  rw [Fin.lt_def, Fin.lt_def, B.cross_val, B.cross_val]
  exact Nat.add_lt_add_iff_left

theorem Beside.cross_inl_lt_inr (B : Beside X Y Z) (a : Fin X.numCrossings)
    (b : Fin Y.numCrossings) : B.cross (.inl a) < B.cross (.inr b) := by
  rw [Fin.lt_def, B.cross_val, B.cross_val]
  exact a.2.trans_le (Nat.le_add_right _ _)

/-- **The sign of renumbering two blocks**: those of the blocks, and the pairs across. -/
theorem renumberSign_joint (B : Beside X Y Z) (σ : Fin X.numCrossings ≃ Fin X'.numCrossings)
    (σ' : Fin Y.numCrossings ≃ Fin Y'.numCrossings)
    (τ : Fin Z.numCrossings ≃ Fin Z'.numCrossings)
    (hl : ∀ a a', τ (B.cross (.inl a)) < τ (B.cross (.inl a')) ↔ σ a < σ a')
    (hr : ∀ b b', τ (B.cross (.inr b)) < τ (B.cross (.inr b')) ↔ σ' b < σ' b')
    (r : X.State) (r' : Y.State) :
    renumberSign τ (B.joint (r, r')) = renumberSign σ r * renumberSign σ' r' *
      (((∑ a, ∑ b, if τ (B.cross (.inr b)) < τ (B.cross (.inl a)) then
        (((r a : ℕ) * (r' b : ℕ) : ℕ) : ℤ) else 0).negOnePow : ℤˣ) : ℤ) := by
  classical
  have hsum : ∀ φ : Fin X.numCrossings ⊕ Fin Y.numCrossings →
      Fin X.numCrossings ⊕ Fin Y.numCrossings → ℤ,
      ∑ z : _ × _, φ z.1 z.2 = ∑ a, ∑ a', φ (.inl a) (.inl a') + ∑ b, ∑ b', φ (.inr b) (.inr b') +
        (∑ a, ∑ b, φ (.inl a) (.inr b) + ∑ b, ∑ a, φ (.inr b) (.inl a)) := fun φ => by
    simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Finset.sum_add_distrib]
    ring
  simp only [renumberSign, ← Units.val_mul, ← Int.negOnePow_add, Finset.sum_filter]
  rw [← (B.cross.prodCongr B.cross).sum_comp]
  refine congrArg (fun z : ℤ => ((z.negOnePow : ℤˣ) : ℤ)) ((Eq.trans ?_ (hsum fun x y =>
    if B.cross x < B.cross y ∧ τ (B.cross y) < τ (B.cross x) then
      (((B.joint (r, r') (B.cross x) : ℕ) * (B.joint (r, r') (B.cross y) : ℕ) : ℕ) : ℤ)
    else 0)).trans ?_)
  · rfl
  simp only [B.joint_val, Sum.elim_inl, Sum.elim_inr,
    B.cross_inl_lt_inl, B.cross_inr_lt_inr, B.cross_inl_lt_inr, hl, hr, true_and,
    fun a b => (B.cross_inl_lt_inr a b).not_gt, false_and, if_false, Finset.sum_const_zero,
    add_zero, Fintype.sum_prod_type]

/-- The crossings of the first block stay before those of the second. -/
theorem renumberSign_joint_keep (B : Beside X Y Z) (B' : Beside X' Y' Z')
    (σ : Fin X.numCrossings ≃ Fin X'.numCrossings)
    (σ' : Fin Y.numCrossings ≃ Fin Y'.numCrossings)
    (τ : Fin Z.numCrossings ≃ Fin Z'.numCrossings)
    (hl : ∀ a, τ (B.cross (.inl a)) = B'.cross (.inl (σ a)))
    (hr : ∀ b, τ (B.cross (.inr b)) = B'.cross (.inr (σ' b))) (r : X.State) (r' : Y.State) :
    renumberSign τ (B.joint (r, r')) = renumberSign σ r * renumberSign σ' r' := by
  rw [renumberSign_joint B σ σ' τ (fun a a' => by rw [hl, hl, B'.cross_inl_lt_inl])
    (fun b b' => by rw [hr, hr, B'.cross_inr_lt_inr]) r r',
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => if_neg ?_]
  · simp
  · rw [hl, hr]
    exact (B'.cross_inl_lt_inr _ _).not_gt

/-- The degree of a state has the parity of the sum of the choices. -/
theorem even_sum_sub_stateDegree {D : DrawnDiagram} (r : D.State) :
    Even (∑ c, ((r c : ℕ) : ℤ) - D.stateDegree r) := by
  rw [DrawnDiagram.stateDegree, even_iff_two_dvd, sub_neg_eq_add, ← Finset.sum_add_distrib]
  refine Finset.dvd_sum fun c _ => ?_
  unfold DrawnDiagram.crossingSign
  split <;> omega

/-- The blocks change places. -/
theorem renumberSign_joint_swap (B : Beside X Y Z) (B' : Beside Y' X' Z')
    (σ : Fin X.numCrossings ≃ Fin X'.numCrossings)
    (σ' : Fin Y.numCrossings ≃ Fin Y'.numCrossings)
    (τ : Fin Z.numCrossings ≃ Fin Z'.numCrossings)
    (hl : ∀ a, τ (B.cross (.inl a)) = B'.cross (.inr (σ a)))
    (hr : ∀ b, τ (B.cross (.inr b)) = B'.cross (.inl (σ' b))) (r : X.State) (r' : Y.State) :
    renumberSign τ (B.joint (r, r')) = renumberSign σ r * renumberSign σ' r' *
      (((X.stateDegree r * Y.stateDegree r').negOnePow : ℤˣ) : ℤ) := by
  rw [renumberSign_joint B σ σ' τ (fun a a' => by rw [hl, hl, B'.cross_inr_lt_inr])
    (fun b b' => by rw [hr, hr, B'.cross_inl_lt_inl]) r r']
  simp only [hl, hr, B'.cross_inl_lt_inr, if_true, Nat.cast_mul, ← Finset.sum_mul_sum]
  congr 2
  refine (Int.negOnePow_eq_iff _ _).2 ?_
  rw [show ∀ p q m n : ℤ, p * q - m * n = (p - m) * q + m * (q - n) from fun _ _ _ _ => by ring]
  exact ((even_sum_sub_stateDegree r).mul_right _).add ((even_sum_sub_stateDegree r').mul_left _)

/-! ### Traces -/

/-- The two parts of a redrawn whole are redrawn parts. -/
theorem exists_split_redrawn {D D₁ E D' D₁' E' : DrawnDiagram} {P : Factor D E}
    {Q : Factor D₁ E} {P' : Factor D' E'} {Q' : Factor D₁' E'} {ρ ρ₁ Ω : PlaneIsotopy}
    {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}
    {σ₁ : Fin D₁.numCrossings ≃ Fin D₁'.numCrossings} {F : GradedChainMap N D D' 0}
    {F₁ : GradedChainMap N D₁ D₁' 0} {τ : Fin E.numCrossings ≃ Fin E'.numCrossings}
    {G : GradedChainMap N E E' 0} (R : IsRedrawn P P' ρ Ω σ F τ G)
    (R₁ : IsRedrawn Q Q' ρ₁ Ω σ₁ F₁ τ G) {r : D.State} {r₁ : D₁.State} {t : E.State}
    {u : D'.State} {u₁ : D₁'.State} {v : E'.State}
    (V : WebParts (D.resolution r) (D₁.resolution r₁) (E.resolution t))
    (V' : WebParts (D'.resolution u) (D₁'.resolution u₁) (E'.resolution v))
    {W : FoamBetween (E.resolution t) (E'.resolution v)} (hW : IsTraceFoam Ω W)
    {A₀ : FoamBetween (D.resolution r) (D'.resolution u)} (hA₀ : IsTraceFoam ρ A₀)
    {B₀ : FoamBetween (D₁.resolution r₁) (D₁'.resolution u₁)} (hB₀ : IsTraceFoam ρ₁ B₀) :
    ∃ (A : FoamBetween (D.resolution r) (D'.resolution u))
      (B : FoamBetween (D₁.resolution r₁) (D₁'.resolution u₁))
      (U : Union W.toFoam A.toFoam B.toFoam), U.IsPlaced ∧ U.Multiplies ∧
        StateSpace.foamMap N ℤ A = StateSpace.foamMap N ℤ A₀ ∧
        StateSpace.foamMap N ℤ B = StateSpace.foamMap N ℤ B₀ := by
  have hcl : ∀ Γ : PlaneWeb, IsClosed (webSupport Γ) := fun Γ =>
    isClosed_iUnion_of_finite fun e => by
      rw [segment_eq_image_lineMap]
      exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  have him := image_webSupport hW
  rw [V.support_eq, V'.support_eq] at him
  obtain ⟨A, B, U, hU, hUm, hA, hB⟩ := exists_split_trace hW V V'
    (R.image_subset (hcl _) ((image_mono subset_union_left).trans him.subset) V'.disjoint)
    (R₁.image_subset (hcl _) ((image_mono subset_union_right).trans
      (him.trans (union_comm _ _)).subset) V'.disjoint.symm)
  exact ⟨A, B, U, hU, hUm, (R.foamMap_eq hA₀ hA).symm, (R₁.foamMap_eq hB₀ hB).symm⟩

set_option maxHeartbeats 800000 in
/-- **Maps side by side that change sides** exchange the arguments of the join. -/
theorem foamMap_joinMap_swap {Γ Δ Θ Γ' Δ' Θ' : PlaneWeb} (V : WebUnion Γ Δ Θ)
    (hΓ : HasIntegralSplitting N Γ) (hΔ : HasIntegralSplitting N Δ) (V' : WebUnion Δ' Γ' Θ')
    (hΓ' : HasIntegralSplitting N Γ') (hΔ' : HasIntegralSplitting N Δ')
    {M : FoamBetween Θ Θ'} {A : FoamBetween Γ Γ'} {B : FoamBetween Δ Δ'}
    {U : Union M.toFoam A.toFoam B.toFoam} (hU : U.IsPlaced) (hUm : U.Multiplies)
    (x : StateSpace N ℤ Γ) (y : StateSpace N ℤ Δ) :
    StateSpace.foamMap N ℤ M (joinMap V hΓ hΔ x y) =
      joinMap V' hΔ' hΓ' (StateSpace.foamMap N ℤ B y) (StateSpace.foamMap N ℤ A x) := by
  suffices h : (joinMap V hΓ hΔ).compr₂ (StateSpace.foamMap N ℤ M) =
      (joinMap V' hΔ' hΓ').flip.compl₁₂ (StateSpace.foamMap N ℤ A) (StateSpace.foamMap N ℤ B)
    from LinearMap.congr_fun (LinearMap.congr_fun h x) y
  refine StateSpace.linearMap_ext fun F₀ => StateSpace.linearMap_ext fun G₀ => ?_
  obtain ⟨F, hF, hFc, hFe⟩ := exists_confined_into (by norm_num) V.neg_left N ℤ F₀
  obtain ⟨G, hG, hGc, hGe⟩ := exists_confined_into (by norm_num) V.pos_right N ℤ G₀
  have hu : ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      F.toFoam.HasUpperCollar Γ ε ∧ G.toFoam.HasUpperCollar Δ ε :=
    ⟨1 / 12, by norm_num, hFc, hGc⟩
  let U₀ := intoUnionParts V hF hG hu
  show StateSpace.foamMap N ℤ M (joinMap V hΓ hΔ (StateSpace.foamClass N ℤ F₀)
      (StateSpace.foamClass N ℤ G₀)) =
    joinMap V' hΔ' hΓ' (StateSpace.foamMap N ℤ B (StateSpace.foamClass N ℤ G₀))
      (StateSpace.foamMap N ℤ A (StateSpace.foamClass N ℤ F₀))
  rw [← hFe, ← hGe, StateSpace.foamMap_foamClass, StateSpace.foamMap_foamClass,
    ← foamClass_eq_joinMap V hΓ hΔ (W := intoUnion V F G hF hG hu) (U := U₀) ⟨rfl, rfl⟩
      (multiplies_intoUnionParts _ _ _ _),
    StateSpace.foamMap_foamClass]
  have hp := Union.isPlaced_stack U₀ U ⟨rfl, rfl⟩ hU V.apartWebs
  exact foamClass_eq_joinMap V' hΔ' hΓ' (U := (U₀.stack U ⟨rfl, rfl⟩ hU V.apartWebs).symm)
    ⟨hp.2, hp.1⟩
    (Union.multiplies_stack ⟨rfl, rfl⟩ hU V.apartWebs (multiplies_intoUnionParts _ _ _ _) hUm).symm

/-! ### Components -/

variable {ρ ρ' Ω : PlaneIsotopy} {σ : Fin X.numCrossings ≃ Fin X'.numCrossings}
  {σ' : Fin Y.numCrossings ≃ Fin Y'.numCrossings} {τ : Fin Z.numCrossings ≃ Fin Z'.numCrossings}
  {F : GradedChainMap N X X' 0} {F' : GradedChainMap N Y Y' 0} {G : GradedChainMap N Z Z' 0}

set_option maxHeartbeats 800000 in
theorem component_joint (B : Beside X Y Z) (B' : Beside X' Y' Z')
    (R : IsRedrawn B.leftFactor B'.leftFactor ρ Ω σ F τ G)
    (R' : IsRedrawn B.rightFactor B'.rightFactor ρ' Ω σ' F' τ G)
    (r : X.State) (r' : Y.State) (u : X'.State) (u' : Y'.State)
    (a : StateSpace N ℤ (X.resolution r)) (b : StateSpace N ℤ (Y.resolution r')) :
    G.component (B.joint (r, r')) (B'.joint (u, u')) (B.joinAt N r r' a b) =
      B'.joinAt N u u' (F.component r u a) (F'.component r' u' b) := by
  have hl : ∀ c, τ (B.cross (.inl c)) = B'.cross (.inl (σ c)) := R.renumbering
  have hr : ∀ c, τ (B.cross (.inr c)) = B'.cross (.inr (σ' c)) := R'.renumbering
  by_cases hu : ∀ c, (r c : ℕ) = u (σ c)
  swap
  · push Not at hu
    obtain ⟨c, hc⟩ := hu
    rw [R.wholeTraces.component_eq_zero _ _ ⟨B.cross (.inl c), by
      rw [hl]; simpa [Beside.joint_val] using hc⟩, R.traces.component_eq_zero _ _ ⟨c, hc⟩]
    simp
  by_cases hu' : ∀ c, (r' c : ℕ) = u' (σ' c)
  swap
  · push Not at hu'
    obtain ⟨c, hc⟩ := hu'
    rw [R.wholeTraces.component_eq_zero _ _ ⟨B.cross (.inr c), by
      rw [hr]; simpa [Beside.joint_val] using hc⟩, R'.traces.component_eq_zero _ _ ⟨c, hc⟩]
    simp
  obtain ⟨W, hW, eW⟩ := R.wholeTraces.component_eq (B.joint (r, r')) (B'.joint (u, u')) fun c => by
    obtain ⟨c | c, rfl⟩ := B.cross.surjective c
    · rw [hl]; simpa [Beside.joint_val] using hu c
    · rw [hr]; simpa [Beside.joint_val] using hu' c
  obtain ⟨A₀, hA₀, eA⟩ := R.traces.component_eq r u hu
  obtain ⟨B₀, hB₀, eB⟩ := R'.traces.component_eq r' u' hu'
  obtain ⟨A, A', U, hU, hUm, e, e'⟩ := exists_split_redrawn R R' (B.webUnion r r').parts
    (B'.webUnion u u').parts hW hA₀ hB₀
  rw [eW, eA, eB, renumberSign_joint_keep B B' σ σ' τ hl hr, ← e, ← e', LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, zsmul_left, zsmul_right, smul_smul]
  exact congrArg (_ • ·) (foamMap_joinMap _ _ _ _ _ _ hU hUm a b)

set_option maxHeartbeats 800000 in
theorem component_joint_swap (B : Beside X Y Z) (B' : Beside Y' X' Z')
    (R : IsRedrawn B.leftFactor B'.rightFactor ρ Ω σ F τ G)
    (R' : IsRedrawn B.rightFactor B'.leftFactor ρ' Ω σ' F' τ G)
    (r : X.State) (r' : Y.State) (u : X'.State) (u' : Y'.State)
    (a : StateSpace N ℤ (X.resolution r)) (b : StateSpace N ℤ (Y.resolution r')) :
    G.component (B.joint (r, r')) (B'.joint (u', u)) (B.joinAt N r r' a b) =
      (((X.stateDegree r * Y.stateDegree r').negOnePow : ℤˣ) : ℤ) •
        B'.joinAt N u' u (F'.component r' u' b) (F.component r u a) := by
  have hl : ∀ c, τ (B.cross (.inl c)) = B'.cross (.inr (σ c)) := R.renumbering
  have hr : ∀ c, τ (B.cross (.inr c)) = B'.cross (.inl (σ' c)) := R'.renumbering
  by_cases hu : ∀ c, (r c : ℕ) = u (σ c)
  swap
  · push Not at hu
    obtain ⟨c, hc⟩ := hu
    rw [R.wholeTraces.component_eq_zero _ _ ⟨B.cross (.inl c), by
      rw [hl]; simpa [Beside.joint_val] using hc⟩, R.traces.component_eq_zero _ _ ⟨c, hc⟩]
    simp
  by_cases hu' : ∀ c, (r' c : ℕ) = u' (σ' c)
  swap
  · push Not at hu'
    obtain ⟨c, hc⟩ := hu'
    rw [R.wholeTraces.component_eq_zero _ _ ⟨B.cross (.inr c), by
      rw [hr]; simpa [Beside.joint_val] using hc⟩, R'.traces.component_eq_zero _ _ ⟨c, hc⟩]
    simp
  obtain ⟨W, hW, eW⟩ := R.wholeTraces.component_eq (B.joint (r, r')) (B'.joint (u', u)) fun c => by
    obtain ⟨c | c, rfl⟩ := B.cross.surjective c
    · rw [hl]; simpa [Beside.joint_val] using hu c
    · rw [hr]; simpa [Beside.joint_val] using hu' c
  obtain ⟨A₀, hA₀, eA⟩ := R.traces.component_eq r u hu
  obtain ⟨B₀, hB₀, eB⟩ := R'.traces.component_eq r' u' hu'
  obtain ⟨A, A', U, hU, hUm, e, e'⟩ := exists_split_redrawn R R' (B.webUnion r r').parts
    (B'.webUnion u' u).parts.symm hW hA₀ hB₀
  rw [eW, eA, eB, renumberSign_joint_swap B B' σ σ' τ hl hr, ← e, ← e', LinearMap.smul_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, zsmul_left, zsmul_right, smul_smul, smul_smul]
  refine (congrArg (_ • ·) (foamMap_joinMap_swap _ _ _ (B'.webUnion u' u)
    (X'.hasIntegralSplitting_resolution N u) (Y'.hasIntegralSplitting_resolution N u') hU hUm
    a b)).trans ?_
  congr 1
  ring

/-! ### Homology -/

/-- The join does not depend on the numbering of the segments of the whole. -/
theorem joinMap_eq {Γ Δ Θ : PlaneWeb} (V V' : WebUnion Γ Δ Θ) (hΓ : HasIntegralSplitting N Γ)
    (hΔ : HasIntegralSplitting N Δ) : joinMap V hΓ hΔ = joinMap V' hΓ hΔ :=
  ext_confined V.neg_left V.pos_right fun F G hF hG hFc hGc =>
    have hu : ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
        F.toFoam.HasUpperCollar Γ ε ∧ G.toFoam.HasUpperCollar Δ ε :=
      ⟨1 / 12, by norm_num, hFc, hGc⟩
    (foamClass_eq_joinMap V hΓ hΔ (W := intoUnion V F G hF hG hu)
      (U := intoUnionParts V hF hG hu) ⟨rfl, rfl⟩ (multiplies_intoUnionParts _ _ _ _)).symm.trans
    (foamClass_eq_joinMap V' hΓ hΔ (W := intoUnion V F G hF hG hu)
      (U := intoUnionParts V hF hG hu) ⟨rfl, rfl⟩ (multiplies_intoUnionParts _ _ _ _))

/-- **Redrawing respects the split product.** -/
theorem homologyMap_splitMul_redrawn (k : Type) [CommRing k] (hs : IsSideBySide X Y Z)
    (hs' : IsSideBySide X' Y' Z') (B : Beside X Y Z) (B' : Beside X' Y' Z')
    (R : IsRedrawn B.leftFactor B'.leftFactor ρ Ω σ F τ G)
    (R' : IsRedrawn B.rightFactor B'.rightFactor ρ' Ω σ' F' τ G)
    (x : KhR N k X) (y : KhR N k Y) :
    G.homologyMap k (splitMul N k hs x y) =
      splitMul N k hs' (F.homologyMap k x) (F'.homologyMap k y) := by
  refine homologyMap_splitMul_both N k hs B.uncolouredL B.uncolouredR B.uncoloured hs'
    B'.uncolouredL B'.uncolouredR B'.uncoloured F F' (add_zero 0) G ?_ x y
  intro r r' t u u' v P Q W ht hv hW V
  obtain rfl := (B.isJointState_iff _ _ _).1 ht
  obtain rfl := (B'.isJointState_iff _ _ _).1 hv
  rw [foamClass_isFoamUnion (B.webUnion r r') (X.hasIntegralSplitting_resolution N r)
    (Y.hasIntegralSplitting_resolution N r') hW, joinMap_eq V (B'.webUnion u u')]
  exact component_joint B B' R R' r r' u u' _ _

/-- **Redrawing with the sides changed exchanges the factors**, with the sign of their degrees. -/
theorem homologyMap_splitMul_redrawn_swap (k : Type) [CommRing k] (hs : IsSideBySide X Y Z)
    (hs' : IsSideBySide Y' X' Z') (B : Beside X Y Z) (B' : Beside Y' X' Z')
    (R : IsRedrawn B.leftFactor B'.rightFactor ρ Ω σ F τ G)
    (R' : IsRedrawn B.rightFactor B'.leftFactor ρ' Ω σ' F' τ G)
    {p q : ℤ × ℤ} {x : KhR N k X} (hx : x ∈ KhR.part N k X p) {y : KhR N k Y}
    (hy : y ∈ KhR.part N k Y q) :
    G.homologyMap k (splitMul N k hs x y) = ((p.1 * q.1).negOnePow : ℤ) •
      splitMul N k hs' (F'.homologyMap k y) (F.homologyMap k x) := by
  refine homologyMap_splitMul_swap N k hs B.uncolouredL B.uncolouredR B.uncoloured hs'
    B'.uncolouredR B'.uncolouredL B'.uncoloured F F' (add_zero 0) G ?_ hx hy
  intro r r' t u u' v P Q W ht hv hW V
  obtain rfl := (B.isJointState_iff _ _ _).1 ht
  obtain rfl := (B'.isJointState_iff _ _ _).1 hv
  rw [foamClass_isFoamUnion (B.webUnion r r') (X.hasIntegralSplitting_resolution N r)
    (Y.hasIntegralSplitting_resolution N r') hW, joinMap_eq V (B'.webUnion u' u)]
  exact component_joint_swap B B' R R' r r' u u' _ _

end FurtherProofs.SplitProduct
