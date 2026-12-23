/-
Closed strings of the toric code and reversed edges.
-/
import Canon.Lemmas.FurtherNotions.BoundaryStrings.EdgeFlips
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.OpenStringValues

/-!
# Reversed edges in the toric code

In the toric code a closed string round a two-cell with the label `-1` reverses the labels of the
edges of the two-cell. It is zero on the configurations with a defect at a vertex of the two-cell.
So the product of the operators `σ^x` of some edges commutes with the term of a two-cell if an even
number of these edges meets each vertex of the two-cell.

## Main definitions

* `FurtherNotions.BoundaryStrings.loopSign`: the labels of a string round a two-cell.

## Main results

* `FurtherNotions.BoundaryStrings.loopOp_toric_apply`: the values of a closed string.
* `FurtherNotions.BoundaryStrings.commute_edgeFlip_vertexProj` and
  `FurtherNotions.BoundaryStrings.commute_edgeFlip_plaquetteOp`: reversed edges and the terms of the
  Hamiltonian.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.RegularModel SignModel
  FurtherNotions.WalkerWang

open scoped ComplexOrder

namespace FurtherNotions.BoundaryStrings

variable {D V E F P : Type} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}

open scoped Classical in
/-- The labels of a string with label `s` round the two-cell `p`. -/
noncomputable def loopSign (L : PlaquetteCurves Γ P) (p : P) (s : ℤˣ) (e : E) : ℤˣ :=
  if ∃ x ∈ L.loop p, x.2.1 = false ∧ Γ.edge x.1 = e then s else 1

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

section System

variable (b : {dir : E → D // Γ.IsBranching dir}) (S : Γ.PlaquetteSystem P) (p : P) (s : ℤˣ)

/-- The entries of a closed string of the toric code are not negative. -/
theorem walkerWangLoopOp_toric_nonneg (c' c : (x : E ⊕ V) → (signTheory false).SiteBasis Γ x) :
    0 ≤ (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      ((signTheory false).walkerWangLoopOp (signBraiding false) Γ b S p s) c' c := by
  rw [walkerWangLoopOp, StarAlgEquiv.symm_apply_apply, Matrix.of_apply]
  split_ifs
  · refine Finset.sum_nonneg fun X' _ => Finset.sum_nonneg fun X _ =>
      Finset.sum_nonneg fun ψ _ => ?_
    split_ifs
    · refine list_prod_apply_nonneg (fun K hK => ?_) _ _
      rw [List.mem_reverse, List.mem_map] at hK
      obtain ⟨d | ⟨d, top, back⟩, -, rfl⟩ := hK
      · intro Y X
        rw [FusionTheory.stepMatrix, Matrix.of_apply]
        split_ifs
        exacts [slideMatrix_toric_nonneg s d _ _, le_rfl, le_rfl]
      · intro Y X
        rw [FusionTheory.stepMatrix, Matrix.of_apply]
        split_ifs
        exacts [crossMatrix_toric_nonneg s d top back _ _, le_rfl]
    · exact le_rfl
  · exact le_rfl

/-- A closed string with label `s` multiplies the labels of its edges by `s`. -/
theorem dartLabel_eq_mul_of_walkerWangLoopOp_ne_zero {w : Bool}
    {c' c : (x : E ⊕ V) → (signTheory w).SiteBasis Γ x}
    (h : (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
      ((signTheory w).walkerWangLoopOp (signBraiding w) Γ b S p s) c' c ≠ 0) (e : E) :
    (signTheory w).dartLabel Γ c' (b.1 e) =
      loopSign (ofSystem S) p s e * (signTheory w).dartLabel Γ c (b.1 e) := by
  have hΓ := S.trivalent
  unfold loopSign
  split_ifs with he
  · obtain ⟨x, hx, hx0, rfl⟩ := he
    obtain ⟨i, hi, rfl⟩ := S.exists_entryPoint_eq hx hx0
    rw [walkerWangLoopOp_eq_tensorNetwork hΓ, tensorNetwork, StarAlgEquiv.symm_apply_apply,
      Matrix.of_apply] at h
    obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rcases loopTensor_ne_zero (Finset.prod_ne_zero_iff.1 hg (Γ.vert (S.entryPoint p i).1)
      (Finset.mem_univ _)) with ⟨hv, -⟩ | ⟨k, hk, hkv, y', y, j', j, h1, h2, -, h4⟩
    · exact absurd (vert_entryPoint_mem p i) hv
    · obtain rfl : k = i :=
        (existsUnique_visit hΓ (vert_entryPoint_mem p i)).unique ⟨hk, hkv⟩ ⟨hi, rfl⟩
      obtain ⟨⟨e1, e2, e3⟩, -⟩ := labels_of_visitMatrix_ne_zero hΓ hx hx0 h4
      have h1' : stateLabel Γ b.1 y' (S.entryPoint p k).1 =
        (signTheory w).dartLabel Γ c' (b.1 (Γ.edge (S.entryPoint p k).1)) :=
        congrFun (congrArg Prod.fst h1) ⟨_, rfl⟩
      have h2' : stateLabel Γ b.1 y (S.entryPoint p k).1 =
        (signTheory w).dartLabel Γ c (b.1 (Γ.edge (S.entryPoint p k).1)) :=
        congrFun (congrArg Prod.fst h2) ⟨_, rfl⟩
      rw [← h1', ← h2', e2, e3, junctionNew_eq_mul, e1]
  · rw [one_mul]
    rw [walkerWangLoopOp, StarAlgEquiv.symm_apply_apply, Matrix.of_apply] at h
    split_ifs at h with h'
    · exact h'.1 e fun x hx hx0 hxe => he ⟨x, hx, hx0, hxe⟩
    · exact absurd rfl h

end System

/-- **The values of a closed string of the toric code**: it is zero on the configurations with a
defect at a vertex of the two-cell, and multiplies the labels of the edges of the others. -/
theorem loopOp_toric_apply {L : PlaquetteCurves Γ P} (once : ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p,
      x.2.1 = false → y.2.1 = false → Γ.edge x.1 = Γ.edge y.1 → x = y)
    {b : {dir : E → D // Γ.IsBranching dir}} (p : P) (s : ℤˣ)
    (x : EuclideanSpace ℂ ((x : E ⊕ V) → (signTheory false).SiteBasis Γ x)) (l : E → ℤˣ) :
    L.loopOp (signTheory false) (signBraiding false) b p s x (signConfig false l) =
      if ∀ v ∈ L.plaquetteVertices p, ∏ d with Γ.vert d = v, l (Γ.edge d) = 1 then
        x (signConfig false (loopSign L p s * l)) else 0 := by
  obtain ⟨S, rfl⟩ : ∃ S : Γ.PlaquetteSystem P, ofSystem S = L :=
    ⟨{ L with
      once := fun p m n h₁ h₂ h₃ => once p _ (L.mem_loop_iff_iterate.2 ⟨m, rfl⟩) _
        (L.mem_loop_iff_iterate.2 ⟨n, rfl⟩) h₁ h₂ h₃ }, rfl⟩
  have hΓ := S.trivalent
  set W := (ofSystem S).loopOp (signTheory false) (signBraiding false) b p s with hW
  have hW' : W = (signTheory false).walkerWangLoopOp (signBraiding false) Γ b S p s :=
    loopOp_ofSystem S _ _ b p s
  set A := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm W with hA
  -- a row has at most one entry, in the configuration with the labels multiplied
  have hne c (hc : A (signConfig false l) c ≠ 0) :
      c = signConfig false (loopSign (ofSystem S) p s * l) := by
    rw [hA, hW'] at hc
    refine config_ext (b := b) fun e => ?_
    have h := dartLabel_eq_mul_of_walkerWangLoopOp_ne_zero b S p s hc e
    have h' : ∀ l' : E → ℤˣ, (signTheory false).dartLabel Γ (signConfig false l') (b.1 e) = l' e :=
      fun l' => congrArg l' (b.2.1 e)
    have hs : loopSign (ofSystem S) p s e * loopSign (ofSystem S) p s e = 1 :=
      Int.units_mul_self _
    rw [h'] at h ⊢
    rw [Pi.mul_apply, h, ← mul_assoc, hs, one_mul]
  -- the square of a row is the string with the unit label
  have hone : A * A.conjTranspose = Matrix.diagonal fun c =>
      if ∀ v ∈ (ofSystem S).plaquetteVertices p, (signTheory false).IsAdmissibleAt Γ b.1 c v then
        (1 : ℂ) else 0 := by
    have h1 : W * star W = (ofSystem S).loopOp (signTheory false) (signBraiding false) b p 1 := by
      rw [hW, star_loopOp, loopOp_mul_loopOp, Finset.sum_eq_single 1]
      · have hc : Fintype.card ((signTheory false).V s ((signTheory false).dual s) 1) = 1 :=
          Fintype.card_eq_one_iff.2 ⟨⟨mul_inv_cancel s⟩, fun _ => rfl⟩
        rw [hc, Nat.cast_one, one_smul]
      · intro u _ hu
        have hc : IsEmpty ((signTheory false).V s ((signTheory false).dual s) u) :=
          ⟨fun h => hu (h.down.symm.trans (mul_inv_cancel s))⟩
        rw [Fintype.card_eq_zero, Nat.cast_zero]
        exact ContinuousLinearMap.ext fun _ => zero_smul ℂ _
      · simp
    have h2 : A.conjTranspose = (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (star W) :=
      ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm.map_star' W).symm
    rw [h2, hA, ← map_mul, h1, loopOp_ofSystem]
    exact (congrArg _ (walkerWangLoopOp_one (signBraiding false) hΓ p)).trans
      ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm_apply_apply _)
  have hrow := congrFun (congrFun hone (signConfig false l)) (signConfig false l)
  set c' := signConfig (Γ := Γ) (V := V) false (loopSign (ofSystem S) p s * l)
  have h0 c (z : ℂ) (hc : c ≠ c') : A (signConfig false l) c * z = 0 := by
    rw [by_contra fun h => hc (hne c h), zero_mul]
  rw [Matrix.diagonal_apply_eq, Matrix.mul_apply, Finset.sum_eq_single c' (fun c _ => h0 c _)
    (by simp), Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj'] at hrow
  have hpos : 0 ≤ A (signConfig false l) c' := by
    rw [hA, hW']
    exact walkerWangLoopOp_toric_nonneg b S p s _ _
  have hval : W x (signConfig false l) = A (signConfig false l) c' * x c' := by
    have h := (Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply W
    rw [← h, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_single c' (fun c _ => h0 c _) (by simp)
  simp only [isAdmissibleAt_signConfig_iff false hΓ] at hrow
  rw [hval, Complex.eq_coe_norm_of_nonneg hpos]
  split_ifs at hrow ⊢ with hl
  · rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast hrow),
      Complex.ofReal_one, one_mul]
  · rw [pow_eq_zero_iff two_ne_zero] at hrow
    rw [hrow, zero_mul]

/-- Reversed edges commute with the term of a vertex that an even number of them meets. -/
theorem commute_edgeFlip_vertexProj (w : Bool) (hΓ : Γ.IsTrivalent)
    (b : {dir : E → D // Γ.IsBranching dir}) {ε : E → ℤˣ} {v : V}
    (hε : ∏ d with Γ.vert d = v, ε (Γ.edge d) = 1) :
    Commute (edgeFlip w ε) ((signTheory w).vertexProj Γ b v) := by
  refine ContinuousLinearMap.ext fun x => ext_signConfig w fun l => ?_
  change edgeFlip w ε ((signTheory w).vertexProj Γ b v x) _ =
    (signTheory w).vertexProj Γ b v (edgeFlip w ε x) _
  simp only [edgeFlip_apply_signConfig, vertexProj_apply_signConfig w hΓ, Pi.mul_apply,
    Finset.prod_mul_distrib, hε, one_mul]

/-- **Reversed edges of the toric code commute with the term of a two-cell** if an even number of
them meets each vertex of the two-cell. -/
theorem commute_edgeFlip_plaquetteOp {L : PlaquetteCurves Γ P} (once : ∀ p, ∀ x ∈ L.loop p,
      ∀ y ∈ L.loop p, x.2.1 = false → y.2.1 = false → Γ.edge x.1 = Γ.edge y.1 → x = y)
    (b : {dir : E → D // Γ.IsBranching dir}) (p : P) {ε : E → ℤˣ}
    (hε : ∀ v ∈ L.plaquetteVertices p, ∏ d with Γ.vert d = v, ε (Γ.edge d) = 1) :
    Commute (edgeFlip false ε) (L.plaquetteOp (signTheory false) (signBraiding false) b p) := by
  refine commute_smul_right (Commute.sum_right _ _ _ fun s _ => commute_smul_right ?_ _) _
  refine ContinuousLinearMap.ext fun x => ext_signConfig false fun l => ?_
  change edgeFlip false ε (L.loopOp (signTheory false) (signBraiding false) b p s x) _ =
    L.loopOp (signTheory false) (signBraiding false) b p s (edgeFlip false ε x) _
  simp only [edgeFlip_apply_signConfig, loopOp_toric_apply once, Pi.mul_apply,
    Finset.prod_mul_distrib]
  refine if_congr (forall₂_congr fun v hv => by rw [hε v hv, one_mul]) ?_ rfl
  rw [mul_left_comm]

end FurtherNotions.BoundaryStrings
