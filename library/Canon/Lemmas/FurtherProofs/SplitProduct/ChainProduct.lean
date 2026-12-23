/-
Chains of two diagrams side by side.
-/
import Canon.Lemmas.FurtherProofs.SplitProduct.StepUnion
import Canon.Lemmas.FurtherProofs.SplitProduct.JoinDegree
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexAssembly

/-!
# The product of chains side by side

The joins at the joint states give a bilinear product of chains, for which the differential obeys
the Leibniz rule with the sign of the homological degree and which adds the degrees.

* `FurtherProofs.SplitProduct.Beside.chainMul`: the product.
* `FurtherProofs.SplitProduct.Beside.differential_chainMul`: **the Leibniz rule.**
* `FurtherProofs.SplitProduct.Beside.chainMul_mem_chainPart`: degrees add.
-/

namespace FurtherProofs.SplitProduct

open GlFoam FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

theorem zsmul_left {R M M' P : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup M']
    [AddCommGroup P] [Module R M] [Module R M'] [Module R P] (f : M →ₗ[R] M' →ₗ[R] P) (c : ℤ)
    (m : M) (n : M') : f (c • m) n = c • f m n := by
  rw [map_zsmul, LinearMap.smul_apply]

theorem zsmul_right {R M M' P : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup M']
    [AddCommGroup P] [Module R M] [Module R M'] [Module R P] (f : M →ₗ[R] M' →ₗ[R] P) (c : ℤ)
    (m : M) (n : M') : f m (c • n) = c • f m n :=
  map_zsmul (f m) c n

theorem smul_left {R M M' P : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup M']
    [AddCommGroup P] [Module R M] [Module R M'] [Module R P] (f : M →ₗ[R] M' →ₗ[R] P) (c : R)
    (m : M) (n : M') : f (c • m) n = c • f m n := by
  rw [map_smul, LinearMap.smul_apply]

variable {D D' D'' : DrawnDiagram} (B : Beside D D' D'') {N : ℕ}

open Classical in
/-- The value of a chain at a state, zero in the other homological degrees. -/
noncomputable def chainAt (D : DrawnDiagram) (N : ℕ) (i : ℤ) (r : D.State) :
    D.Chain N ℤ i →ₗ[SymPoly N ℤ] StateSpace N ℤ (D.resolution r) :=
  if h : D.stateDegree r = i then LinearMap.proj (⟨r, h⟩ : {r : D.State // D.stateDegree r = i})
  else 0

theorem chainAt_of_eq {i : ℤ} (r : {r : D.State // D.stateDegree r = i}) (x : D.Chain N ℤ i) :
    chainAt D N i r.1 x = x r := by
  rw [chainAt, dif_pos r.2]
  rfl

theorem chainAt_of_ne {i : ℤ} {r : D.State} (h : D.stateDegree r ≠ i) (x : D.Chain N ℤ i) :
    chainAt D N i r x = 0 := by
  rw [chainAt, dif_neg h]
  rfl

theorem chainAt_single_ne {i : ℤ} (r : {r : D.State // D.stateDegree r = i}) {u : D.State}
    (h : u ≠ r.1) (a : StateSpace N ℤ (D.resolution r.1)) :
    chainAt D N i u (Pi.single r a) = 0 := by
  classical
  by_cases hu : D.stateDegree u = i
  · rw [chainAt_of_eq ⟨u, hu⟩]
    exact Pi.single_eq_of_ne (M := fun s : {r : D.State // D.stateDegree r = i} =>
      StateSpace N ℤ (D.resolution s.1)) (fun e => h (congrArg Subtype.val e)) a
  · exact chainAt_of_ne hu _

/-! ### Transitions of joint states -/

theorem transition_none {D : DrawnDiagram} {r u : D.State} (h : ∀ c, ¬ D.IsStepAt c r u) :
    D.transition N ℤ r u = 0 :=
  Finset.sum_eq_zero fun c _ => dif_neg (h c)

theorem transition_step {D : DrawnDiagram} {c : Fin D.numCrossings} {r u : D.State}
    (h : D.IsStepAt c r u) :
    D.transition N ℤ r u = D.stepSign c r • StateSpace.foamMap N ℤ (D.stepFoam h) := by
  rw [DrawnDiagram.transition]
  refine (Finset.sum_eq_single c (fun d _ hd => dif_neg fun h' => ?_)
    (fun hc => absurd (Finset.mem_univ c) hc)).trans (dif_pos h)
  have h₂ := h.2
  rw [h'.1 c (Ne.symm hd)] at h₂
  split_ifs at h₂ <;> omega

theorem stepAt_ne {D : DrawnDiagram} {c : Fin D.numCrossings} {r u : D.State}
    (h : D.IsStepAt c r u) : u ≠ r := by
  rintro rfl
  have h2 := h.2
  split_ifs at h2 <;> omega

theorem transition_step_apply {D : DrawnDiagram} {c : Fin D.numCrossings} {r u : D.State}
    (h : D.IsStepAt c r u) (x : StateSpace N ℤ (D.resolution r)) :
    D.transition N ℤ r u x = D.stepSign c r • StateSpace.foamMap N ℤ (D.stepFoam h) x := by
  rw [transition_step h, LinearMap.smul_apply]

theorem transition_none_apply {D : DrawnDiagram} {r u : D.State} (h : ∀ c, ¬ D.IsStepAt c r u)
    (x : StateSpace N ℤ (D.resolution r)) : D.transition N ℤ r u x = 0 := by
  rw [transition_none h, LinearMap.zero_apply]

/-- The differential of a chain at one state has the transitions as its values. -/
theorem chainAt_differential_single {i : ℤ} (r : {r : D.State // D.stateDegree r = i})
    (u : D.State) (a : StateSpace N ℤ (D.resolution r.1)) :
    chainAt D N (i + 1) u (D.differential N ℤ i (i + 1) (Pi.single r a)) =
      D.transition N ℤ r.1 u a := by
  classical
  by_cases hu : D.stateDegree u = i + 1
  · rw [chainAt_of_eq ⟨u, hu⟩]
    simp only [DrawnDiagram.differential, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.comp_apply, LinearMap.proj_apply]
    refine (Finset.sum_eq_single r (fun s _ hs => ?_) (by simp)).trans (by rw [Pi.single_eq_same])
    rw [Pi.single_eq_of_ne hs, map_zero]
  · rw [chainAt_of_ne hu, transition_none (D := D) (fun c hc => hu ?_)]
    · rfl
    · rw [D.stateDegree_step hc, r.2]

/-- The join at two states. -/
noncomputable abbrev Beside.joinAt (N : ℕ) (r : D.State) (r' : D'.State) :=
  joinMap (N := N) (B.webUnion r r') (D.hasIntegralSplitting_resolution N r)
    (D'.hasIntegralSplitting_resolution N r')

theorem Beside.transition_joint_left (r u : D.State) (r' : D'.State)
    (a : StateSpace N ℤ (D.resolution r)) (b : StateSpace N ℤ (D'.resolution r')) :
    D''.transition N ℤ (B.joint (r, r')) (B.joint (u, r')) (B.joinAt N r r' a b) =
      B.joinAt N u r' (D.transition N ℤ r u a) b := by
  by_cases h : ∃ c, D.IsStepAt c r u
  · obtain ⟨c, hc⟩ := h
    have hc'' := (B.isStepAt_left c r u r' r').2 ⟨hc, rfl⟩
    refine (transition_step_apply hc'' _).trans ?_
    rw [B.stepSign_left c r r', transition_step_apply hc]
    exact (congrArg (D.stepSign c r • ·) (B.foamMap_stepFoam_left hc'' hc a b)).trans
      (zsmul_left _ _ _ _).symm
  · push Not at h
    rw [transition_none_apply h]
    refine (transition_none_apply (fun d hd => ?_) _).trans (LinearMap.map_zero₂ _ b).symm
    obtain ⟨c | c, rfl⟩ := B.cross.surjective d
    · exact h c ((B.isStepAt_left c r u r' r').1 hd).1
    · exact stepAt_ne ((B.isStepAt_right c r u r' r').1 hd).2 rfl

theorem Beside.transition_joint_right (r : D.State) (r' u' : D'.State)
    (a : StateSpace N ℤ (D.resolution r)) (b : StateSpace N ℤ (D'.resolution r')) :
    D''.transition N ℤ (B.joint (r, r')) (B.joint (r, u')) (B.joinAt N r r' a b) =
      ((D.stateDegree r).negOnePow : ℤ) •
        B.joinAt N r u' a (D'.transition N ℤ r' u' b) := by
  by_cases h : ∃ c, D'.IsStepAt c r' u'
  · obtain ⟨c, hc⟩ := h
    have hc'' := (B.isStepAt_right c r r r' u').2 ⟨rfl, hc⟩
    refine (transition_step_apply hc'' _).trans ?_
    rw [B.stepSign_right c r r', transition_step_apply hc]
    exact ((congrArg ((((D.stateDegree r).negOnePow : ℤ) * D'.stepSign c r') • ·)
      (B.foamMap_stepFoam_right hc'' hc a b)).trans (mul_smul _ _ _)).trans
        (congrArg (((D.stateDegree r).negOnePow : ℤ) • ·) (zsmul_right _ _ _ _).symm)
  · push Not at h
    rw [transition_none_apply h]
    refine (transition_none_apply (fun d hd => ?_) _).trans
      ((congrArg (((D.stateDegree r).negOnePow : ℤ) • ·) (map_zero _)).trans (smul_zero _)).symm
    obtain ⟨c | c, rfl⟩ := B.cross.surjective d
    · exact stepAt_ne ((B.isStepAt_left c r r r' u').1 hd).1 rfl
    · exact h c ((B.isStepAt_right c r r r' u').1 hd).2

/-! ### The product -/

/-- The chain with one join at a joint state. -/
noncomputable def Beside.joinSingle (N : ℕ) {i i' n : ℤ} (h : i + i' = n)
    (r : {r : D.State // D.stateDegree r = i}) (r' : {r : D'.State // D'.stateDegree r = i'})
    (a : StateSpace N ℤ (D.resolution r.1)) (b : StateSpace N ℤ (D'.resolution r'.1)) :
    D''.Chain N ℤ n :=
  LinearMap.single (SymPoly N ℤ)
    (fun s : {r : D''.State // D''.stateDegree r = n} => StateSpace N ℤ (D''.resolution s.1))
    ⟨B.joint (r.1, r'.1), by rw [B.stateDegree_joint, r.2, r'.2, h]⟩ (B.joinAt N r.1 r'.1 a b)

theorem Beside.joinSingle_smul_left {i i' n : ℤ} (h : i + i' = n)
    (r : {r : D.State // D.stateDegree r = i}) (r' : {r : D'.State // D'.stateDegree r = i'})
    (c : SymPoly N ℤ) (a : StateSpace N ℤ (D.resolution r.1))
    (b : StateSpace N ℤ (D'.resolution r'.1)) :
    B.joinSingle N h r r' (c • a) b = c • B.joinSingle N h r r' a b := by
  unfold joinSingle
  rw [smul_left, map_smul]

theorem Beside.joinSingle_smul_right {i i' n : ℤ} (h : i + i' = n)
    (r : {r : D.State // D.stateDegree r = i}) (r' : {r : D'.State // D'.stateDegree r = i'})
    (c : SymPoly N ℤ) (a : StateSpace N ℤ (D.resolution r.1))
    (b : StateSpace N ℤ (D'.resolution r'.1)) :
    B.joinSingle N h r r' a (c • b) = c • B.joinSingle N h r r' a b := by
  unfold joinSingle
  rw [map_smul, map_smul]

theorem Beside.joinSingle_add_left {i i' n : ℤ} (h : i + i' = n)
    (r : {r : D.State // D.stateDegree r = i}) (r' : {r : D'.State // D'.stateDegree r = i'})
    (a a' : StateSpace N ℤ (D.resolution r.1)) (b : StateSpace N ℤ (D'.resolution r'.1)) :
    B.joinSingle N h r r' (a + a') b =
      B.joinSingle N h r r' a b + B.joinSingle N h r r' a' b := by
  unfold joinSingle
  rw [LinearMap.map_add₂, map_add]

theorem Beside.joinSingle_add_right {i i' n : ℤ} (h : i + i' = n)
    (r : {r : D.State // D.stateDegree r = i}) (r' : {r : D'.State // D'.stateDegree r = i'})
    (a : StateSpace N ℤ (D.resolution r.1)) (b b' : StateSpace N ℤ (D'.resolution r'.1)) :
    B.joinSingle N h r r' a (b + b') =
      B.joinSingle N h r r' a b + B.joinSingle N h r r' a b' := by
  unfold joinSingle
  rw [map_add, map_add]

/-- **The product of chains side by side.** -/
noncomputable def Beside.chainMul (N : ℕ) {i i' n : ℤ} (h : i + i' = n) :
    D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i' →ₗ[SymPoly N ℤ] D''.Chain N ℤ n :=
  LinearMap.mk₂ (SymPoly N ℤ)
    (fun x y => ∑ r, ∑ r', B.joinSingle N h r r' (x r) (y r'))
    (fun x x' y => by simp only [Pi.add_apply, B.joinSingle_add_left, Finset.sum_add_distrib])
    (fun c x y => by simp only [Pi.smul_apply, B.joinSingle_smul_left, Finset.smul_sum])
    (fun x y y' => by simp only [Pi.add_apply, B.joinSingle_add_right, Finset.sum_add_distrib])
    (fun c x y => by simp only [Pi.smul_apply, B.joinSingle_smul_right, Finset.smul_sum])

theorem Beside.chainMul_apply {i i' n : ℤ} (h : i + i' = n) (x : D.Chain N ℤ i)
    (y : D'.Chain N ℤ i') (u : D.State) (u' : D'.State)
    (hn : D''.stateDegree (B.joint (u, u')) = n) :
    B.chainMul N h x y ⟨B.joint (u, u'), hn⟩ =
      B.joinAt N u u' (chainAt D N i u x) (chainAt D' N i' u' y) := by
  classical
  simp only [chainMul, LinearMap.mk₂_apply, joinSingle, Finset.sum_apply]
  by_cases hu : D.stateDegree u = i
  · have hu' : D'.stateDegree u' = i' := by
      rw [B.stateDegree_joint] at hn
      omega
    rw [chainAt_of_eq ⟨u, hu⟩, chainAt_of_eq ⟨u', hu'⟩]
    refine (Finset.sum_eq_single ⟨u, hu⟩ (fun r _ hr => Finset.sum_eq_zero fun r' _ => ?_)
      (by simp)).trans ((Finset.sum_eq_single ⟨u', hu'⟩ (fun r' _ hr' => ?_) (by simp)).trans ?_)
    · rw [LinearMap.single_apply, Pi.single_eq_of_ne fun e => hr ?_]
      exact Subtype.ext (Prod.ext_iff.1 (B.joint.injective (congrArg Subtype.val e))).1.symm
    · rw [LinearMap.single_apply, Pi.single_eq_of_ne fun e => hr' ?_]
      exact Subtype.ext (Prod.ext_iff.1 (B.joint.injective (congrArg Subtype.val e))).2.symm
    · rw [LinearMap.single_apply, Pi.single_eq_same]
  · rw [chainAt_of_ne hu, map_zero, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun r' _ => ?_
    rw [LinearMap.single_apply, Pi.single_eq_of_ne fun e => hu ?_]
    obtain rfl : u = r.1 := (Prod.ext_iff.1 (B.joint.injective (congrArg Subtype.val e))).1
    exact r.2

theorem Beside.chainMul_single {i i' n : ℤ} (h : i + i' = n)
    (r : {r : D.State // D.stateDegree r = i}) (r' : {r : D'.State // D'.stateDegree r = i'})
    (a : StateSpace N ℤ (D.resolution r.1)) (b : StateSpace N ℤ (D'.resolution r'.1)) :
    B.chainMul N h (Pi.single r a) (Pi.single r' b) = B.joinSingle N h r r' a b := by
  classical
  funext ⟨s, hs⟩
  obtain ⟨⟨u, u'⟩, rfl⟩ := B.joint.surjective s
  rw [B.chainMul_apply h _ _ u u' hs, joinSingle, LinearMap.single_apply]
  by_cases e : u = r.1 ∧ u' = r'.1
  · obtain ⟨rfl, rfl⟩ := e
    rw [chainAt_of_eq, chainAt_of_eq, Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne fun e' =>
      e (Prod.ext_iff.1 (B.joint.injective (congrArg Subtype.val e')))]
    rcases not_and_or.1 e with h | h
    · rw [chainAt_single_ne r h, map_zero, LinearMap.zero_apply]
    · rw [chainAt_single_ne r' h, map_zero]

/-- The transitions at a joint state into one that moves on the right. -/
theorem Beside.transition_joint_of_ne {i i' : ℤ} (r : {r : D.State // D.stateDegree r = i})
    (r' : {r : D'.State // D'.stateDegree r = i'})
    (a : StateSpace N ℤ (D.resolution r.1)) (b : StateSpace N ℤ (D'.resolution r'.1))
    (u : D.State) {u' : D'.State} (hu' : u' ≠ r'.1) :
    D''.transition N ℤ (B.joint (r.1, r'.1)) (B.joint (u, u')) (B.joinAt N r.1 r'.1 a b) =
      (i.negOnePow : ℤ) •
        B.joinAt N u u' (chainAt D N i u (Pi.single r a)) (D'.transition N ℤ r'.1 u' b) := by
  classical
  by_cases hu : u = r.1
  · subst hu
    have e : chainAt D N i r.1 (Pi.single r a) = a := by
      rw [chainAt_of_eq, Pi.single_eq_same]
    have hs : ((D.stateDegree r.1).negOnePow : ℤ) = i.negOnePow := by rw [r.2]
    rw [e, ← hs]
    exact B.transition_joint_right r.1 r'.1 u' a b
  · rw [chainAt_single_ne r hu, map_zero, LinearMap.zero_apply]
    refine (transition_none_apply (fun d hd => ?_) _).trans (zsmul_zero _).symm
    obtain ⟨c | c, rfl⟩ := B.cross.surjective d
    · exact hu' ((B.isStepAt_left c r.1 u r'.1 u').1 hd).2
    · exact hu ((B.isStepAt_right c r.1 u r'.1 u').1 hd).1

/-- The transitions at a joint state, as a sum over the two sides. -/
theorem Beside.transition_joint {i i' : ℤ} (r : {r : D.State // D.stateDegree r = i})
    (r' : {r : D'.State // D'.stateDegree r = i'})
    (a : StateSpace N ℤ (D.resolution r.1)) (b : StateSpace N ℤ (D'.resolution r'.1))
    (u : D.State) (u' : D'.State) :
    D''.transition N ℤ (B.joint (r.1, r'.1)) (B.joint (u, u')) (B.joinAt N r.1 r'.1 a b) =
      B.joinAt N u u' (D.transition N ℤ r.1 u a) (chainAt D' N i' u' (Pi.single r' b)) +
        (i.negOnePow : ℤ) •
          B.joinAt N u u' (chainAt D N i u (Pi.single r a)) (D'.transition N ℤ r'.1 u' b) := by
  classical
  by_cases hu' : u' = r'.1
  · subst hu'
    have e : chainAt D' N i' r'.1 (Pi.single r' b) = b := by
      rw [chainAt_of_eq, Pi.single_eq_same]
    rw [e, transition_none_apply (D := D') (r := r'.1) (u := r'.1)
      (fun c hc => stepAt_ne hc rfl) b, map_zero, smul_zero, add_zero]
    exact B.transition_joint_left r.1 u r'.1 a b
  · rw [chainAt_single_ne r' hu', map_zero, zero_add]
    exact B.transition_joint_of_ne r r' a b u hu'

theorem Beside.differential_joinSingle {i i' n : ℤ} (h : i + i' = n)
    (r : {r : D.State // D.stateDegree r = i}) (r' : {r : D'.State // D'.stateDegree r = i'})
    (a : StateSpace N ℤ (D.resolution r.1)) (b : StateSpace N ℤ (D'.resolution r'.1))
    (t : {r : D''.State // D''.stateDegree r = n + 1}) :
    D''.differential N ℤ n (n + 1) (B.joinSingle N h r r' a b) t =
      D''.transition N ℤ (B.joint (r.1, r'.1)) t.1 (B.joinAt N r.1 r'.1 a b) := by
  classical
  rw [joinSingle, LinearMap.single_apply]
  exact (chainAt_of_eq t _).symm.trans (chainAt_differential_single _ t.1 _)

theorem Beside.differential_chainMul_single {i i' n : ℤ} (h : i + i' = n)
    (r : {r : D.State // D.stateDegree r = i}) (r' : {r : D'.State // D'.stateDegree r = i'})
    (a : StateSpace N ℤ (D.resolution r.1)) (b : StateSpace N ℤ (D'.resolution r'.1)) :
    D''.differential N ℤ n (n + 1) (B.chainMul N h (Pi.single r a) (Pi.single r' b)) =
      B.chainMul N (show i + 1 + i' = n + 1 by omega)
          (D.differential N ℤ i (i + 1) (Pi.single r a)) (Pi.single r' b) +
        (i.negOnePow : ℤ) • B.chainMul N (show i + (i' + 1) = n + 1 by omega) (Pi.single r a)
          (D'.differential N ℤ i' (i' + 1) (Pi.single r' b)) := by
  funext ⟨t, ht⟩
  obtain ⟨⟨u, u'⟩, rfl⟩ := B.joint.surjective t
  rw [B.chainMul_single h r r', B.differential_joinSingle, Pi.add_apply, Pi.smul_apply,
    B.chainMul_apply _ _ _ u u' ht, B.chainMul_apply _ _ _ u u' ht, chainAt_differential_single,
    chainAt_differential_single]
  exact B.transition_joint r r' a b u u'

/-- A map additive in both variables is determined on chains at one state. -/
theorem ext_single₂ {M : Type*} [AddCommGroup M] {i i' : ℤ}
    {f g : D.Chain N ℤ i →+ D'.Chain N ℤ i' →+ M}
    (h : ∀ r a r' b, f (Pi.single r a) (Pi.single r' b) = g (Pi.single r a) (Pi.single r' b)) :
    f = g := by
  classical
  refine AddMonoidHom.functions_ext _ _ _ fun r a => ?_
  exact AddMonoidHom.functions_ext _ _ _ fun r' b => h r a r' b

/-- **The Leibniz rule.** -/
theorem Beside.differential_chainMul {i i' n : ℤ} (h : i + i' = n) (x : D.Chain N ℤ i)
    (y : D'.Chain N ℤ i') :
    D''.differential N ℤ n (n + 1) (B.chainMul N h x y) =
      B.chainMul N (show i + 1 + i' = n + 1 by omega) (D.differential N ℤ i (i + 1) x) y +
        (i.negOnePow : ℤ) • B.chainMul N (show i + (i' + 1) = n + 1 by omega) x
          (D'.differential N ℤ i' (i' + 1) y) := by
  let f : D.Chain N ℤ i →+ D'.Chain N ℤ i' →+ D''.Chain N ℤ (n + 1) :=
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun y => D''.differential N ℤ n (n + 1) (B.chainMul N h x y))
      fun y y' => by rw [map_add, map_add])
      fun x x' => AddMonoidHom.ext fun y => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, LinearMap.add_apply]
  let g : D.Chain N ℤ i →+ D'.Chain N ℤ i' →+ D''.Chain N ℤ (n + 1) :=
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun y => B.chainMul N (show i + 1 + i' = n + 1 by omega)
          (D.differential N ℤ i (i + 1) x) y +
        (i.negOnePow : ℤ) • B.chainMul N (show i + (i' + 1) = n + 1 by omega) x
          (D'.differential N ℤ i' (i' + 1) y))
      fun y y' => by simp only [map_add, smul_add]; abel)
      fun x x' => AddMonoidHom.ext fun y => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, LinearMap.add_apply,
          smul_add]
        abel
  have e : f = g := ext_single₂ fun r a r' b => B.differential_chainMul_single h r r' a b
  exact DFunLike.congr_fun (DFunLike.congr_fun e x) y

/-- **Degrees add.** -/
theorem Beside.chainMul_mem_chainPart {i i' n : ℤ} (h : i + i' = n) {j j' : ℤ}
    {x : D.Chain N ℤ i} (hx : x ∈ D.chainPart N ℤ i j) {y : D'.Chain N ℤ i'}
    (hy : y ∈ D'.chainPart N ℤ i' j') :
    B.chainMul N h x y ∈ D''.chainPart N ℤ n (j + j') := by
  rintro ⟨t, ht⟩ -
  obtain ⟨⟨u, u'⟩, rfl⟩ := B.joint.surjective t
  rw [B.chainMul_apply h x y u u' ht]
  by_cases hu : D.stateDegree u = i
  · have hu' : D'.stateDegree u' = i' := by
      rw [B.stateDegree_joint] at ht
      omega
    rw [chainAt_of_eq ⟨u, hu⟩, chainAt_of_eq ⟨u', hu'⟩]
    show _ ∈ StateSpace.part N ℤ _ (j + j' - D''.stateShift N (B.joint (u, u')))
    rw [B.stateShift_joint,
      show j + j' - (D.stateShift N u + D'.stateShift N u') =
        j - D.stateShift N u + (j' - D'.stateShift N u') by ring]
    exact joinMap_mem_part _ _ _ (hx ⟨u, hu⟩ trivial) (hy ⟨u', hu'⟩ trivial)
  · rw [chainAt_of_ne hu, map_zero, LinearMap.zero_apply]
    exact zero_mem _

end FurtherProofs.SplitProduct
