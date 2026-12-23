import Canon.Lemmas.Bordism.FundamentalCycleExists
import Canon.Lemmas.Manifold3.EightResolution.Crossing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.ExtendedThreeManifold
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.EightResolution.Rank

/-!
# The signature of the filling

The dual classes of the eight spheres of the resolution have the intersection matrix of `E₈`, up
to sign, which is definite; so they span the second relative cohomology of the filling and its
signature is `8` or `-8`.

* `FurtherProofs.DInvariant.Manifold3.EightResolution.Resolution.exists_isSignature`
-/

open CategoryTheory Simplicial Opposite Set Topology Module AlgebraicTopology

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Manifold3

open FurtherProofs.DInvariant

namespace EightResolution

open _root_.Manifold3.EightResolution

/-- The eight nodes of `E₈`. -/
def eightNode : Fin 8 → Node :=
  ![none, some (0, 0), some (1, 0), some (1, 1), some (2, 0), some (2, 1), some (2, 2), some (2, 3)]

/-- The parent of a node of `E₈`; the centre is its own parent. -/
def eightParent : Fin 8 → Fin 8 := ![0, 0, 0, 2, 0, 4, 5, 6]

/-- The nodes are nodes of the last stage. -/
theorem isNode_eightNode (n : Fin 8) : IsNode bound (eightNode n) := by
  fin_cases n <;> simp [eightNode, IsNode, bound]

/-- The list of the nodes has no repetition. -/
theorem injective_eightNode : Function.Injective eightNode := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [eightNode] at h ⊢

/-- A node other than the centre is a sphere of an arm, plumbed to its parent. -/
theorem exists_eightNode_eq (n : Fin 8) (hn : n ≠ 0) :
    ∃ i k, eightNode n = some (i, k) ∧ eightNode (eightParent n) = parent i k ∧ k < bound i := by
  fin_cases n
  · exact absurd rfl hn
  · exact ⟨0, 0, rfl, rfl, by simp [bound]⟩
  · exact ⟨1, 0, rfl, rfl, by simp [bound]⟩
  · exact ⟨1, 1, rfl, rfl, by simp [bound]⟩
  · exact ⟨2, 0, rfl, rfl, by simp [bound]⟩
  · exact ⟨2, 1, rfl, rfl, by simp [bound]⟩
  · exact ⟨2, 2, rfl, rfl, by simp [bound]⟩
  · exact ⟨2, 3, rfl, rfl, by simp [bound]⟩

/-- The intersection matrix of `E₈` with the signs `e` on the edges. -/
def eightMatrix (e : Fin 8 → ℝ) (n m : Fin 8) : ℝ :=
  if n = m then -2 else if eightParent n = m then e n else if eightParent m = n then e m else 0

/-- The form of `E₈` as a sum of products along the edges. -/
theorem sum_eightMatrix (e c : Fin 8 → ℝ) :
    ∑ n, ∑ m, c n * c m * eightMatrix e n m =
      -2 * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 + c 4 ^ 2 + c 5 ^ 2 + c 6 ^ 2 + c 7 ^ 2) +
        2 * (e 1 * c 1 * c 0 + e 2 * c 2 * c 0 + e 3 * c 3 * c 2 + e 4 * c 4 * c 0 +
          e 5 * c 5 * c 4 + e 6 * c 6 * c 5 + e 7 * c 7 * c 6) := by
  simp only [Fin.sum_univ_eight, eightMatrix, eightParent, Matrix.cons_val, Fin.reduceEq,
    if_true, if_false, mul_zero, add_zero, zero_add]
  ring

/-- A quadratic form of a tree with three arms, completed to squares. -/
theorem arms_eq_squares {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ e₁ e₂ e₃ e₄ e₅ e₆ e₇ : ℝ} (h₁ : e₁ ^ 2 = 1)
    (h₂ : e₂ ^ 2 = 1) (h₃ : e₃ ^ 2 = 1) (h₄ : e₄ ^ 2 = 1) (h₅ : e₅ ^ 2 = 1) (h₆ : e₆ ^ 2 = 1)
    (h₇ : e₇ ^ 2 = 1) :
    -2 * (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2 + a₅ ^ 2 + a₆ ^ 2 + a₇ ^ 2) +
        2 * (e₁ * a₁ * a₀ + e₂ * a₂ * a₀ + e₃ * a₃ * a₂ + e₄ * a₄ * a₀ +
          e₅ * a₅ * a₄ + e₆ * a₆ * a₅ + e₇ * a₇ * a₆) =
      -(2 * (a₁ - e₁ * a₀ / 2) ^ 2 + 2 * (a₃ - e₃ * a₂ / 2) ^ 2 +
        3 / 2 * (a₂ - 2 * e₂ * a₀ / 3) ^ 2 + 2 * (a₇ - e₇ * a₆ / 2) ^ 2 +
        3 / 2 * (a₆ - 2 * e₆ * a₅ / 3) ^ 2 + 4 / 3 * (a₅ - 3 * e₅ * a₄ / 4) ^ 2 +
        5 / 4 * (a₄ - 4 * e₄ * a₀ / 5) ^ 2 + a₀ ^ 2 / 30) := by
  linear_combination (a₀ ^ 2 / 2) * h₁ + (a₂ ^ 2 / 2) * h₃ + (2 * a₀ ^ 2 / 3) * h₂ +
    (a₆ ^ 2 / 2) * h₇ + (2 * a₅ ^ 2 / 3) * h₆ + (3 * a₄ ^ 2 / 4) * h₅ +
    (4 * a₀ ^ 2 / 5) * h₄

/-- **The form of `E₈` is negative definite**, whatever the signs on the edges. -/
theorem eightMatrix_neg (e : Fin 8 → ℝ) (he : ∀ n, e n ^ 2 = 1) (c : Fin 8 → ℝ) (hc : c ≠ 0) :
    ∑ n, ∑ m, c n * c m * eightMatrix e n m < 0 := by
  rw [sum_eightMatrix, arms_eq_squares (he 1) (he 2) (he 3) (he 4) (he 5) (he 6) (he 7),
    neg_lt_zero]
  refine lt_of_le_of_ne (by positivity) fun h => hc ?_
  have hsq : ∀ (k x : ℝ), 0 < k → 0 ≤ k * x ^ 2 := fun k x hk => by positivity
  have t1 := hsq 2 (c 1 - e 1 * c 0 / 2) two_pos
  have t3 := hsq 2 (c 3 - e 3 * c 2 / 2) two_pos
  have t2 := hsq (3 / 2) (c 2 - 2 * e 2 * c 0 / 3) (by norm_num)
  have t7 := hsq 2 (c 7 - e 7 * c 6 / 2) two_pos
  have t6 := hsq (3 / 2) (c 6 - 2 * e 6 * c 5 / 3) (by norm_num)
  have t5 := hsq (4 / 3) (c 5 - 3 * e 5 * c 4 / 4) (by norm_num)
  have t4 := hsq (5 / 4) (c 4 - 4 * e 4 * c 0 / 5) (by norm_num)
  have t0 := sq_nonneg (c 0)
  have z : ∀ (k x : ℝ), 0 < k → k * x ^ 2 = 0 → x = 0 := fun k x hk hx =>
    pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hx).resolve_left hk.ne')
  have h0 : c 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) t0)
  have h1 := z _ _ two_pos (le_antisymm (by linarith) t1)
  have h3 := z _ _ two_pos (le_antisymm (by linarith) t3)
  have h2 := z _ _ (by norm_num) (le_antisymm (by linarith) t2)
  have h7 := z _ _ two_pos (le_antisymm (by linarith) t7)
  have h6 := z _ _ (by norm_num) (le_antisymm (by linarith) t6)
  have h5 := z _ _ (by norm_num) (le_antisymm (by linarith) t5)
  have h4 := z _ _ (by norm_num) (le_antisymm (by linarith) t4)
  simp only [h0, mul_zero, zero_div, sub_zero] at h1 h2 h4
  simp only [h2, mul_zero, zero_div, sub_zero] at h3
  simp only [h4, mul_zero, zero_div, sub_zero] at h5
  simp only [h5, mul_zero, zero_div, sub_zero] at h6
  simp only [h6, mul_zero, zero_div, sub_zero] at h7
  funext n
  fin_cases n <;> assumption

namespace Resolution

variable (T : Resolution)

/-- **The signature of the filling is `8` or `-8`.** -/
theorem exists_isSignature (hR : T.stage.IsRankBounded)
    (W : BordismB (BordismB.ClosedOrientedManifold.empty 3) T.boundaryLink)
    (j : W.carrier → T.stage.carrier) (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j)
    (hinj : Function.Injective j) (hr : range j = {x | T.stage.rho x ≤ 1})
    (ho : ∀ w : W.carrier, W.orientation.PreservesAt T.stage.orientation j w)
    (hint : ∀ w : W.carrier, (𝓡∂ 4).IsInteriorPoint w ↔ T.stage.rho (j w) < 1)
    (hM : ∀ c : singularChain T.Link 1, singularChainBoundary T.Link 1 c = 0 →
      ∃ (n : ℤ) (d : singularChain T.Link 2), n ≠ 0 ∧ singularChainBoundary T.Link 2 d = n • c) :
    ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ Manifold.IsSignature 1 W.orientation (8 * k) := by
  obtain ⟨C⟩ := exists_calibration
  have hnode : ∀ n, IsNode T.stage.m (eightNode n) := fun n => T.m_eq ▸ isNode_eightNode n
  choose κ hκ0 hκv hκp hκval using fun n => T.stage.exists_coreClass (eightNode n) C
  let jc : C(W.carrier, T.stage.carrier) := ⟨j, hj.continuous⟩
  obtain ⟨z, hz⟩ := BordismB.exists_isFundamentalCycle W
  have hz4 : Manifold.IsFundamentalCycle W.orientation (n := 4) z := hz
  have hbdry : ∀ w ∈ (𝓡∂ 4).boundary W.carrier, ∀ n, j w ∈ (T.stage.core (eightNode n))ᶜ := by
    intro w hw n hcore
    have hwint : (𝓡∂ 4).IsInteriorPoint w :=
      (hint w).2 (by rw [T.stage.rho_core (hnode n) hcore]; norm_num)
    exact Set.disjoint_left.1 (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 4)
      (M := W.carrier)) hwint hw
  set z' := singularChainPush 4 jc z with hz'
  have hzbd : ∀ n, singularChainBoundary T.stage.carrier 4 z' ∈
      singularChainsIn T.stage.carrier (T.stage.core (eightNode n))ᶜ 3 := fun n => by
    rw [hz', singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn 3 jc (fun w hw => hbdry w hw n) hz4.2.1
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have hzloc : ∀ n, Manifold.IsLocalCycleAt T.stage.orientation z'
      (T.stage.sphere (eightNode n) (Ruled.inr 0)) := fun n => by
    have h0 : T.stage.rho (T.stage.sphere (eightNode n) (Ruled.inr 0)) = 0 :=
      T.stage.rho_core (hnode n) (mem_image_of_mem _ (Ruled.inr_mem_zeroSection.2 rfl))
    obtain ⟨w₀, hw₀⟩ : T.stage.sphere (eightNode n) (Ruled.inr 0) ∈ range j := by
      rw [hr, mem_ofPred_eq, h0]
      norm_num
    have hw₀int : (𝓡∂ 4).IsInteriorPoint w₀ := (hint w₀).2 (by rw [hw₀, h0]; norm_num)
    rw [← hw₀]
    exact Manifold.IsLocalCycleAt.push hfin jc hw₀int (T.stage.isInteriorPoint _)
      ((hj w₀).mdifferentiableAt (by simp)) (ho w₀) (fun y hy => hinj hy)
      (hz4.2.2 w₀ hw₀int)
  -- the cup products
  let B : singularCochain T.stage.carrier ℝ 2 → singularCochain T.stage.carrier ℝ 2 → ℝ := fun a b =>
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 a b) z'
  let G : Fin 8 → Fin 8 → ℝ := fun n m =>
    Finsupp.linearCombination ℤ (κ n) (T.stage.coreCycle (eightNode m) C)
  have hB : ∀ n m, B (κ n) (κ m) = G n m * C.w ∧ B (κ n) (κ m) = G m n * C.w := fun n m =>
    ⟨((hκval m z' (hzbd m) (hzloc m)).2 (κ n) (hκ0 n)).1,
      ((hκval n z' (hzbd n) (hzloc n)).2 (κ m) (hκ0 m)).2⟩
  have hw0 : C.w ≠ 0 := by rcases C.w_eq with h | h <;> rw [h] <;> norm_num
  have hsymm : ∀ n m, G n m = G m n := fun n m =>
    mul_right_cancel₀ hw0 ((hB n m).1.symm.trans (hB n m).2)
  have hdiag : ∀ n, G n n = -2 := fun n =>
    mul_right_cancel₀ hw0 ((hB n n).1.symm.trans (hκval n z' (hzbd n) (hzloc n)).1)
  let e : Fin 8 → ℝ := fun n => if n = 0 then 1 else G n (eightParent n)
  have hedge : ∀ n, n ≠ 0 → G n (eightParent n) = 1 ∨ G n (eightParent n) = -1 := by
    intro n hn
    obtain ⟨i, k, h1, h2, hk⟩ := exists_eightNode_eq n hn
    have hk' : k < T.stage.m i := by rw [T.m_eq]; exact hk
    have h := T.stage.value_coreCycle_parent C hk' (hκ0 n) (h1 ▸ hκv n) (h1 ▸ hκp n)
    rwa [← h2] at h
  have he : ∀ n, e n ^ 2 = 1 := fun n => by
    by_cases hn : n = 0
    · simp [e, hn]
    · rcases hedge n hn with h | h <;> simp [e, hn, h]
  have hzero : ∀ n m, n ≠ m → eightParent n ≠ m → eightParent m ≠ n → G n m = 0 := by
    intro n m hnm h1 h2
    refine (hκv n).linearCombination_eq_zero
      (singularChainPush_mem_singularChainsIn_of_forall 2 (T.stage.coreMap (eightNode m)) ?_ C.μ)
    rintro y ⟨x', hx', hy⟩
    obtain ⟨i, k, -, hc⟩ := T.stage.inter_spheres _ _ (hnode n) (hnode m)
      (fun h => hnm (injective_eightNode h)) x' hx' (Ruled.sectionMap y)
      (Ruled.sectionMap_mem y) hy
    have key : ∀ a b, eightNode a = some (i, k) → eightNode b = parent i k → eightParent a = b := by
      intro a b ha hb
      have ha0 : a ≠ 0 := fun h => by simp [h, eightNode] at ha
      obtain ⟨i', k', h1', h2', -⟩ := exists_eightNode_eq a ha0
      rw [ha] at h1'
      obtain ⟨rfl, rfl⟩ : i = i' ∧ k = k' := by simpa using h1'
      exact injective_eightNode (h2'.trans hb.symm)
    rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact h1 (key n m ha hb)
    · exact h2 (key m n ha hb)
  have hG : ∀ n m, G n m = eightMatrix e n m := by
    intro n m
    unfold eightMatrix
    split_ifs with h h' h''
    · subst h
      exact hdiag n
    · subst h'
      have hn : n ≠ 0 := fun h0 => h (by subst h0; rfl)
      simp [e, hn]
    · subst h''
      have hm : m ≠ 0 := fun h0 => h (by subst h0; rfl)
      rw [hsymm]
      simp [e, hm]
    · exact hzero n m h h' h''
  -- the relative classes
  let κW : Fin 8 → relativeCocycles ℝ W.carrier ℝ ((𝓡∂ 4).boundary W.carrier) 2 := fun n =>
    ⟨singularCochainMap ℝ ℝ 2 jc (κ n),
      mem_relativeCochains_iff_isVanishingOn.2
        (((hκv n).singularCochainMap ℝ jc).mono fun w hw => hbdry w hw n), by
      change singularCoboundary ℝ W.carrier ℝ 2 _ = 0
      rw [← singularCochainMap_singularCoboundary, hκ0, map_zero]⟩
  obtain ⟨Q, hQ⟩ := Manifold.IntersectionForm.exists_quadraticForm_of_boundary_mem
    (X := W.carrier) (S := (𝓡∂ 4).boundary W.carrier) (m := 2 * 1) (z := z) hz.2.1
  let F : (Fin 8 → ℝ) →ₗ[ℝ] relativeCohomology ℝ W.carrier ℝ ((𝓡∂ 4).boundary W.carrier) 2 :=
    Fintype.linearCombination ℝ fun n =>
      (Submodule.Quotient.mk (κW n) : relativeCohomology ℝ W.carrier ℝ _ 2)
  have hQF : ∀ c : Fin 8 → ℝ, Q (F c) = C.w * ∑ n, ∑ m, c n * c m * eightMatrix e n m := by
    intro c
    have hFc : F c = Submodule.Quotient.mk (∑ n, c n • κW n) := by
      simp only [F, Fintype.linearCombination_apply, ← Submodule.mkQ_apply, map_sum, map_smul]
    have hval : ((∑ n, c n • κW n : relativeCocycles ℝ W.carrier ℝ _ 2) :
        singularCochain W.carrier ℝ 2) = singularCochainMap ℝ ℝ 2 jc (∑ n, c n • κ n) := by
      simp [κW, map_sum]
    rw [hFc]
    refine (hQ _).trans ?_
    change Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 _ _) z = _
    rw [hval, ← singularCochainMap_cochainCup, linearCombination_singularCochainMap_eq]
    change cochainEval ℝ ℝ z' (cochainCup (LinearMap.mul ℝ ℝ) 2 2 _ _) = _
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    change c m * (c n * B (κ n) (κ m)) = _
    rw [(hB n m).2, hG]
    ring
  have hinjF : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    by_contra hne
    have h := hQF c
    rw [hc, map_zero] at h
    exact (eightMatrix_neg e he c hne).ne ((mul_eq_zero.1 h.symm).resolve_left hw0)
  obtain ⟨hfd, hle⟩ := T.finrank_relativeCohomology_le hR W j hj.continuous hinj hr hM
  rw [← BordismB.boundary_eq_range_outEnd W] at hfd hle
  have hge := LinearMap.finrank_le_finrank_of_injective hinjF
  rw [finrank_fin_fun] at hge
  have hdim : finrank ℝ (relativeCohomology ℝ W.carrier ℝ ((𝓡∂ 4).boundary W.carrier) 2) = 8 :=
    le_antisymm hle hge
  have hsurj : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_fin_fun]; exact hdim.symm)).1 hinjF
  have hdef : ∀ x, x ≠ 0 → Q x * C.w < 0 := by
    intro x hx
    obtain ⟨c, rfl⟩ := hsurj x
    have hne : c ≠ 0 := fun h => hx (by rw [h, map_zero])
    have hn := eightMatrix_neg e he c hne
    have hw2 : C.w * C.w = 1 := by rcases C.w_eq with h | h <;> rw [h] <;> norm_num
    rw [hQF, mul_right_comm, hw2, one_mul]
    exact hn
  rcases C.w_eq with hw | hw
  · refine ⟨-1, Or.inr rfl, Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.2
      ⟨z, Q, hz, hQ, ?_⟩⟩
    have hpd : (-Q).PosDef := fun x hx => by
      have h := hdef x hx
      rw [hw, mul_one] at h
      rw [neg_apply]
      linarith
    have h := QuadraticForm.sigPos_sub_sigNeg_of_posDef hpd
    rw [sigPos_neg, sigNeg_neg, hdim] at h
    push_cast at h
    linarith
  · refine ⟨1, Or.inl rfl, Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.2
      ⟨z, Q, hz, hQ, ?_⟩⟩
    have hpd : Q.PosDef := fun x hx => by
      have h := hdef x hx
      rw [hw] at h
      linarith
    have h := QuadraticForm.sigPos_sub_sigNeg_of_posDef hpd
    rw [hdim] at h
    push_cast at h
    linarith

end Resolution

end EightResolution

end FurtherProofs.DInvariant.Manifold3
