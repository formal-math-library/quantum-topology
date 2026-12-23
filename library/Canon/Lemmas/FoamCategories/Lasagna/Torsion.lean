/-
The homology of the trefoil has torsion.
-/
import Canon.Lemmas.FoamCategories.Lasagna.TrefoilSteps
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComparisonChains

/-!
# The homology of the trefoil over the integers and modulo two

For `N = 2` the homology of the trefoil vanishes over the integers in the bidegree `(-3, 7)`, but
not modulo two.  So the homology with coefficients in a ring is that of the complex with these
coefficients, and not the integral homology with its coefficients extended.

* `Supplements.subsingleton_specialHomology_trefoil`: over the integers.
* `Supplements.nontrivial_specialHomology_trefoil`: modulo two.
-/

open GlFoam GlFoam.DrawnDiagram FoamCat.KhRTwo FoamCat.Sl2 KhovanovB.CubeCommutes
open scoped TensorProduct

noncomputable section

namespace Supplements

namespace Trefoil

set_option maxSynthPendingDepth 3

/-! ### Coordinates of homogeneous elements -/

/-- Homogeneous coordinates are those of a homogeneous element. -/
theorem exists_homogeneous {D : DrawnDiagram} {r : D.State} {C : Type*} [Fintype C] [DecidableEq C]
    {c : {e : Fin (D.resolution r).numEdges // (D.resolution r).thickness e = 1} → C}
    {γ₀ : Fin (D.resolution r).numEdges → Finset (Fin 2)}
    {κ : StateSpace 2 ℤ (D.resolution r) →+ ((C → Bool) → ℤ)} (h : IsReduction c γ₀ κ) {j : ℤ}
    {F : (C → Bool) → ℤ} (hF : ∀ ℓ, F ℓ ≠ 0 → 2 * (xCount ℓ : ℤ) - Fintype.card C = j) :
    ∃ x ∈ StateSpace.part 2 ℤ (D.resolution r) j, κ x = F := by
  obtain ⟨x, rfl⟩ := h.surjective F
  obtain ⟨π, hπ⟩ := exists_projection (StateSpace.isInternal_part 2 ℤ (D.resolution r)) j
  have key : ∀ x, π x ∈ StateSpace.part 2 ℤ (D.resolution r) j ∧
      ∀ ℓ, κ (π x) ℓ = if 2 * (xCount ℓ : ℤ) - Fintype.card C = j then κ x ℓ else 0 := by
    intro x
    refine Submodule.iSup_induction (StateSpace.part 2 ℤ (D.resolution r))
      (motive := fun x => π x ∈ StateSpace.part 2 ℤ (D.resolution r) j ∧
        ∀ ℓ, κ (π x) ℓ = if 2 * (xCount ℓ : ℤ) - Fintype.card C = j then κ x ℓ else 0)
      ((StateSpace.iSup_part 2 ℤ (D.resolution r)).ge (Submodule.mem_top (x := x)))
      (fun i x hx => ?_) ?_ fun x y hx hy => ?_
    · rw [hπ i x hx]
      by_cases hi : i = j
      · subst hi
        refine ⟨by rwa [if_pos rfl], fun ℓ => ?_⟩
        rw [if_pos rfl]
        by_cases h0 : κ x ℓ = 0
        · simp [h0]
        · rw [if_pos (h.degree _ x hx ℓ h0)]
      · refine ⟨by rw [if_neg hi]; exact zero_mem _, fun ℓ => ?_⟩
        rw [if_neg hi, map_zero, Pi.zero_apply]
        by_cases h0 : κ x ℓ = 0
        · simp [h0]
        · rw [if_neg fun e => hi ((h.degree _ x hx ℓ h0).symm.trans e)]
    · simp
    · rw [map_add]
      refine ⟨add_mem hx.1 hy.1, fun ℓ => ?_⟩
      rw [map_add, map_add, Pi.add_apply, Pi.add_apply, hx.2, hy.2]
      split_ifs <;> simp
  refine ⟨π x, (key x).1, funext fun ℓ => ?_⟩
  rw [(key x).2]
  split_ifs with h0
  · rfl
  · exact (of_not_not fun e => h0 (hF ℓ (Ne.symm e)))

/-! ### The matrix of the differential -/

/-- The labelling with `x` on all circles but `a`. -/
def allBut (a b : Fin 3) : Bool := b ≠ a

/-- They are different. -/
theorem allBut_injective : Function.Injective allBut := by decide

/-- They are the labellings with two `x`. -/
theorem exists_allBut : ∀ ℓ : Fin 3 → Bool, 2 * (xCount ℓ : ℤ) - Fintype.card (Fin 3) = 1 →
    ℓ ∈ Set.range allBut := by
  simp only [Set.mem_range]
  decide

/-- The differential at a crossing on labellings with two `x`. -/
theorem edgeLin_isAway (d : Fin 3) {F : (Fin 3 → Bool) → ℤ}
    (hF : ∀ ℓ, F ℓ ≠ 0 → 2 * (xCount ℓ : ℤ) - Fintype.card (Fin 3) = 1) (ℓ' : Bool → Bool) :
    edgeLin id (isAway d) (d - 1) d F ℓ' =
      if ℓ' = fun _ => true then F (allBut (d - 1)) + F (allBut d) else 0 := by
  have h : ∀ d a : Fin 3, ∀ ℓ' : Bool → Bool,
      edgeCoeff id (isAway d) (d - 1) d mulCoeff comulCoeff (allBut a) ℓ' =
        if (ℓ' = fun _ => true) ∧ (a = d - 1 ∨ a = d) then 1 else 0 := by decide
  change ∑ ℓ, F ℓ * edgeCoeff id (isAway d) (d - 1) d mulCoeff comulCoeff ℓ ℓ' = _
  rw [← Fintype.sum_of_injective allBut allBut_injective (fun a => F (allBut a) *
    edgeCoeff id (isAway d) (d - 1) d mulCoeff comulCoeff (allBut a) ℓ') _ (fun ℓ hℓ => ?_)
    fun a => rfl]
  · rw [Fintype.sum_eq_add (d - 1) d (refines_isAway d).1 fun a ha => ?_]
    · simp only [h, true_or, or_true, and_true, mul_ite, mul_one, mul_zero]
      split_ifs
      exacts [rfl, rfl]
    · rw [h, if_neg fun e => e.2.elim ha.1 ha.2, mul_zero]
  · rw [of_not_not fun e => hℓ (exists_allBut ℓ (hF ℓ e)), zero_mul]

/-! ### Degrees of the resolutions -/

/-- The homological degree of a resolution is minus the number of its thick edges. -/
theorem stateDegree_trefoil (r : trefoil.State) :
    trefoil.stateDegree r = -∑ c : Fin 3, ((r c : ℕ) : ℤ) :=
  congrArg Neg.neg (Finset.sum_congr rfl fun c _ => by
    rw [crossingSign, if_pos (isPositive_trefoil c), one_mul])

theorem stateDegree_allThick : trefoil.stateDegree allThick = -3 :=
  (stateDegree_trefoil _).trans (by decide : -∑ _ : Fin 3, (((1 : Fin 2) : ℕ) : ℤ) = -3)

theorem stateDegree_smoothedAt (d : Fin 3) : trefoil.stateDegree (smoothedAt d) = -2 :=
  (stateDegree_trefoil _).trans ((by decide : ∀ d : Fin 3,
    -∑ c : Fin 3, (((if c = d then 0 else 1 : Fin 2) : ℕ) : ℤ) = -2) d)

/-- There is one resolution in the least degree. -/
theorem eq_allThick {r : trefoil.State} (h : trefoil.stateDegree r = -3) : r = allThick :=
  (by decide : ∀ r : Fin 3 → Fin 2, -∑ c, ((r c : ℕ) : ℤ) = -3 → r = fun _ => 1) r
    ((stateDegree_trefoil r).symm.trans h)

/-- In the next degree one crossing is smoothed. -/
theorem exists_smoothedAt {r : trefoil.State} (h : trefoil.stateDegree r = -2) :
    ∃ d, r = smoothedAt d :=
  (by decide : ∀ r : Fin 3 → Fin 2, -∑ c, ((r c : ℕ) : ℤ) = -2 →
    ∃ d : Fin 3, r = fun c => if c = d then 0 else 1) r ((stateDegree_trefoil r).symm.trans h)

theorem stateDegree_ne (r : trefoil.State) : trefoil.stateDegree r ≠ -4 := fun h =>
  (by decide : ∀ r : Fin 3 → Fin 2, -∑ c, ((r c : ℕ) : ℤ) ≠ -4) r
    ((stateDegree_trefoil r).symm.trans h)

/-- The power of `q` of the resolution with three thick edges. -/
theorem stateShift_allThick : trefoil.stateShift 2 allThick = 6 := by
  have h (c : Fin trefoil.numCrossings) :
      trefoil.crossingSign c * (trefoil.baseShift 2 c + (allThick c : ℕ)) = 2 := by
    have h₁ : trefoil.leftColour c = 1 := isUncoloured_trefoil _
    have h₂ : trefoil.rightColour c = 1 := isUncoloured_trefoil _
    have h₃ : trefoil.baseShift 2 c = 1 := by
      rw [baseShift, h₁, h₂, if_pos rfl]
      rfl
    rw [crossingSign, if_pos (isPositive_trefoil c), one_mul, h₃]
    rfl
  exact (Finset.sum_congr rfl fun c _ => h c).trans rfl

/-! ### The homology -/

section General

variable {D : DrawnDiagram} {N : ℕ} {i j : ℤ}

/-- The differential out of a single resolution. -/
theorem differential_apply_of_forall_eq {i' : ℤ} {r : D.State} (hr : D.stateDegree r = i)
    (h : ∀ s, D.stateDegree s = i → s = r) (x : D.Chain N ℤ i)
    (r' : {r : D.State // D.stateDegree r = i'}) :
    D.differential N ℤ i i' x r' = D.transition N ℤ r r'.1 (x ⟨r, hr⟩) := by
  rw [differential, LinearMap.pi_apply, LinearMap.sum_apply]
  exact Fintype.sum_eq_single (⟨r, hr⟩ : {r : D.State // D.stateDegree r = i})
    fun s hs => absurd (Subtype.ext (h s.1 s.2)) hs

/-- The chains that vanish at zero. -/
theorem mk_eq_zero_iff {x : D.Chain N ℤ i} :
    (Submodule.Quotient.mk x : D.ReducedChain N ℤ i) = 0 ↔
      ∀ r, x r ∈ nullPart N (D.resolution r.1) := by
  rw [Submodule.Quotient.mk_eq_zero, smul_top_pi]
  exact ⟨fun h r => h r (Set.mem_univ r), fun h r _ => h r⟩

/-- The chains at zero over the integers. -/
theorem exists_tmul_eq {z : D.SpecialChain N ℤ ℤ i} (hz : z ∈ D.specialPart N ℤ ℤ i j) :
    ∃ x ∈ D.chainPart N ℤ i j, (1 : ℤ) ⊗ₜ[ℤ] (Submodule.Quotient.mk x : D.ReducedChain N ℤ i) =
      z := by
  rw [specialPart, Submodule.baseChange_eq_span] at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hz
    exact ⟨x, hx, rfl⟩
  | zero => exact ⟨0, zero_mem _, by rw [Submodule.Quotient.mk_zero, TensorProduct.tmul_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    exact ⟨x + y, add_mem hx hy, by rw [Submodule.Quotient.mk_add, TensorProduct.tmul_add]⟩
  | smul n b _ hb =>
    obtain ⟨x, hx, rfl⟩ := hb
    exact ⟨n • x, Submodule.smul_mem _ n hx, by
      rw [Submodule.Quotient.mk_smul, TensorProduct.tmul_smul]⟩

/-- The cycles at zero over the integers. -/
theorem differential_mem_nullPart {i' : ℤ} {x : D.Chain N ℤ i}
    (h : D.specialDifferential N ℤ ℤ i i' (1 ⊗ₜ Submodule.Quotient.mk x) = 0) (r) :
    D.differential N ℤ i i' x r ∈ nullPart N (D.resolution r.1) := by
  rw [specialDifferential_tmul] at h
  have := congrArg (TensorProduct.lid ℤ _) h
  rw [TensorProduct.lid_tmul, one_smul, map_zero] at this
  exact mk_eq_zero_iff.1 this r

/-- A homogeneous chain at a resolution. -/
theorem apply_mem_part {x : D.Chain N ℤ i} (hx : x ∈ D.chainPart N ℤ i j) (r) :
    x r ∈ StateSpace.part N ℤ (D.resolution r.1) (j - D.stateShift N r.1) :=
  hx r (Set.mem_univ r)

/-- An element with a value that is not even is not zero modulo two. -/
theorem one_tmul_ne_zero {M : Type*} [AddCommGroup M] [Module ℤ M] {m : M} (f : M →+ ZMod 2)
    (h : f m ≠ 0) : (1 : ZMod 2) ⊗ₜ[ℤ] m ≠ 0 := fun h₀ => by
  have := congrArg (TensorProduct.liftAddHom (AddMonoidHom.mul.flip.comp f).flip fun n a m => by
    have := map_intCast_smul f ℤ ℤ n m
    simp only [Int.cast_id] at this
    simp [this, mul_assoc, mul_left_comm]) h₀
  simp only [TensorProduct.liftAddHom_tmul, map_zero] at this
  exact h ((one_mul _).symm.trans this)

/-- The chains are zero modulo two at zero. -/
theorem one_tmul_mk_eq_zero {x w : D.Chain N ℤ i}
    (h : ∀ r, x r - (2 : ℤ) • w r ∈ nullPart N (D.resolution r.1)) :
    (1 : ZMod 2) ⊗ₜ[ℤ] (Submodule.Quotient.mk x : D.ReducedChain N ℤ i) = 0 := by
  have key : (Submodule.Quotient.mk x : D.ReducedChain N ℤ i) =
      (2 : ℤ) • Submodule.Quotient.mk w := by
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub]
    exact mk_eq_zero_iff.2 h
  rw [key, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    (by decide : (2 : ℤ) • (1 : ZMod 2) = 0), TensorProduct.zero_tmul]

/-- **A cycle in the least degree** that is not zero gives a class that is not zero. -/
theorem nontrivial_specialHomology (hi : ∀ r, D.stateDegree r ≠ i - 1) {L : Type} [CommRing L]
    [Algebra ℤ L] {z : D.SpecialChain N ℤ L i} (hz : z ∈ D.specialPart N ℤ L i j)
    (h : D.specialDifferential N ℤ L i (i + 1) z = 0) (h₀ : z ≠ 0) :
    Nontrivial (D.specialHomology N ℤ L i j) := by
  refine ⟨Submodule.Quotient.mk ⟨z, hz, h⟩, 0, fun e => ?_⟩
  obtain ⟨w, -, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 e
  have key (w : D.SpecialChain N ℤ L (i - 1)) : w = 0 := by
    induction w using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b =>
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      rw [(funext fun r => absurd r.2 (hi r.1) : x = 0), Submodule.Quotient.mk_zero,
        TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact h₀ (hw.symm.trans (by rw [key w, map_zero]))

/-- **An element with even differentials** gives a class modulo two, if its resolution is the only
one in the least degree. -/
theorem nontrivial_specialHomology_of_even {r : D.State} (hr : D.stateDegree r = i)
    (h : ∀ s, D.stateDegree s = i → s = r) (hi : ∀ s, D.stateDegree s ≠ i - 1)
    {y : StateSpace N ℤ (D.resolution r)}
    (hy : y ∈ StateSpace.part N ℤ (D.resolution r) (j - D.stateShift N r))
    {f : StateSpace N ℤ (D.resolution r) →+ ZMod 2}
    (hf : ∀ x ∈ nullPart N (D.resolution r), f x = 0) (hfy : f y ≠ 0)
    (hw : ∀ s, D.stateDegree s = i + 1 →
      ∃ w, D.transition N ℤ r s y - (2 : ℤ) • w ∈ nullPart N (D.resolution s)) :
    Nontrivial (D.specialHomology N ℤ (ZMod 2) i j) := by
  classical
  obtain ⟨x, rfl⟩ : ∃ x : D.Chain N ℤ i, x ⟨r, hr⟩ = y :=
    ⟨Pi.single (⟨r, hr⟩ : {r : D.State // D.stateDegree r = i}) y, Pi.single_eq_same _ _⟩
  have hx : x ∈ D.chainPart N ℤ i j := by
    rintro ⟨s, hs⟩ -
    obtain rfl := h s hs
    exact hy
  choose w hw using fun s : {s : D.State // D.stateDegree s = i + 1} => hw s.1 s.2
  refine nontrivial_specialHomology (z := 1 ⊗ₜ Submodule.Quotient.mk x) hi
    (Submodule.tmul_mem_baseChange_of_mem _ ⟨x, hx, rfl⟩) ?_ ?_
  · rw [specialDifferential_tmul]
    refine one_tmul_mk_eq_zero (w := w) fun s => ?_
    rw [differential_apply_of_forall_eq hr h]
    exact hw s
  · let g : D.Chain N ℤ i →+ ZMod 2 :=
      { toFun a := f (a ⟨r, hr⟩)
        map_zero' := map_zero f
        map_add' a b := map_add f _ _ }
    have hg (a : D.Chain N ℤ i)
        (ha : a ∈ augmentationIdeal N ℤ • (⊤ : Submodule (SymPoly N ℤ) (D.Chain N ℤ i))) :
        g a = 0 := hf _ (mk_eq_zero_iff.1 ((Submodule.Quotient.mk_eq_zero _).2 ha) ⟨r, hr⟩)
    exact one_tmul_ne_zero (M := D.ReducedChain N ℤ i) (QuotientAddGroup.lift _ g hg) hfy

end General

/-- What the differentials at the three crossings kill at zero, is zero there. -/
theorem mem_nullPart_of_transition {y : StateSpace 2 ℤ (trefoil.resolution allThick)}
    (hy : y ∈ StateSpace.part 2 ℤ (trefoil.resolution allThick) 1)
    (h : ∀ d, trefoil.transition 2 ℤ allThick (smoothedAt d) y ∈
      nullPart 2 (trefoil.resolution (smoothedAt d))) :
    y ∈ nullPart 2 (trefoil.resolution allThick) := by
  obtain ⟨κ, hκ⟩ := exists_isReduction isCircleMap_thickCircle (isColouring_pigments allThick)
  have hF := hκ.degree 1 y hy
  rw [← hκ.apply_eq_zero_iff]
  have key (d : Fin 3) : κ y (allBut (d - 1)) + κ y (allBut d) = 0 := by
    obtain ⟨κ', hκ', σ, hσ⟩ := exists_merge hκ d
    have h' := (hκ'.apply_eq_zero_iff _).2 (h d)
    rw [hσ] at h'
    have := congrFun ((smul_eq_zero.1 h').resolve_left σ.ne_zero) fun _ => true
    rwa [edgeLin_isAway d hF, if_pos rfl] at this
  funext ℓ
  by_contra hℓ
  obtain ⟨a, rfl⟩ := exists_allBut ℓ (hF ℓ hℓ)
  have h₁ := key a
  have h₂ := key (a - 1)
  have h₃ := key (a - 1 - 1)
  rw [(by decide : ∀ a : Fin 3, a - 1 - 1 - 1 = a) a] at h₃
  exact hℓ (by rw [Pi.zero_apply]; omega)

/-- Over the integers no chain of least degree with two `x` is a cycle. -/
theorem eq_zero_of_cycle {z : trefoil.SpecialChain 2 ℤ ℤ (-3)}
    (hz : z ∈ trefoil.specialPart 2 ℤ ℤ (-3) 7)
    (h : trefoil.specialDifferential 2 ℤ ℤ (-3) (-3 + 1) z = 0) : z = 0 := by
  obtain ⟨x, hx, rfl⟩ := exists_tmul_eq hz
  have hdeg := apply_mem_part hx ⟨allThick, stateDegree_allThick⟩
  have hnull := fun d => differential_mem_nullPart h ⟨smoothedAt d, stateDegree_smoothedAt d⟩
  simp only [differential_apply_of_forall_eq stateDegree_allThick fun _ => eq_allThick] at hnull
  rw [stateShift_allThick] at hdeg
  have key := mem_nullPart_of_transition hdeg hnull
  rw [mk_eq_zero_iff.2 fun r => ?_, TensorProduct.tmul_zero]
  obtain ⟨r, hr⟩ := r
  obtain rfl := eq_allThick hr
  exact key

/-- The sum of the labellings with two `x`. -/
def twoX (ℓ : Fin 3 → Bool) : ℤ :=
  if 2 * (xCount ℓ : ℤ) - Fintype.card (Fin 3) = 1 then 1 else 0

/-- The element of the state space whose differentials are even at zero. -/
theorem exists_even : ∃ y ∈ StateSpace.part 2 ℤ (trefoil.resolution allThick) 1,
    (∃ f : StateSpace 2 ℤ (trefoil.resolution allThick) →+ ZMod 2,
      (∀ x ∈ nullPart 2 (trefoil.resolution allThick), f x = 0) ∧ f y ≠ 0) ∧
      ∀ d, ∃ w, trefoil.transition 2 ℤ allThick (smoothedAt d) y - (2 : ℤ) • w ∈
        nullPart 2 (trefoil.resolution (smoothedAt d)) := by
  obtain ⟨κ, hκ⟩ := exists_isReduction isCircleMap_thickCircle (isColouring_pigments allThick)
  have hF (ℓ) (hℓ : twoX ℓ ≠ 0) : 2 * (xCount ℓ : ℤ) - Fintype.card (Fin 3) = 1 :=
    of_not_not fun e => hℓ (if_neg e)
  have h₁ : ∀ a, twoX (allBut a) = 1 := by decide
  obtain ⟨y, hy, hκy⟩ := exists_homogeneous hκ hF
  refine ⟨y, hy, ⟨(Int.castAddHom (ZMod 2)).comp ((Pi.evalAddMonoidHom _ (allBut 0)).comp κ),
    fun x hx => ?_, ?_⟩, fun d => ?_⟩
  · simp [(hκ.apply_eq_zero_iff x).2 hx]
  · simp [hκy, h₁]
  · obtain ⟨κ', hκ', σ, hσ⟩ := exists_merge hκ d
    obtain ⟨w, hw⟩ := hκ'.surjective ((σ : ℤ) • fun ℓ => if ℓ = fun _ => true then 1 else 0)
    refine ⟨w, (hκ'.apply_eq_zero_iff _).1 ?_⟩
    rw [map_sub, map_zsmul, hw, hσ, sub_eq_zero, smul_comm, hκy]
    congr 1
    funext ℓ
    rw [edgeLin_isAway d hF, h₁, h₁, Pi.smul_apply]
    split_ifs <;> rfl

end Trefoil

open Trefoil

/-- **Over the integers** the homology of the trefoil vanishes in the bidegree `(-3, 7)`. -/
theorem subsingleton_specialHomology_trefoil :
    Subsingleton (trefoil.specialHomology 2 ℤ ℤ (-3) 7) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  exact congrArg _ (Subtype.ext ((eq_zero_of_cycle a.2.1 a.2.2).trans
    (eq_zero_of_cycle b.2.1 b.2.2).symm))

/-- **Modulo two** the homology of the trefoil does not vanish in the bidegree `(-3, 7)`. -/
theorem nontrivial_specialHomology_trefoil :
    Nontrivial (trefoil.specialHomology 2 ℤ (ZMod 2) (-3) 7) := by
  obtain ⟨y, hy, ⟨f, hf, hfy⟩, hw⟩ := exists_even
  refine nontrivial_specialHomology_of_even stateDegree_allThick (fun _ => eq_allThick)
    stateDegree_ne ?_ hf hfy fun s hs => ?_
  · rwa [stateShift_allThick]
  · obtain ⟨d, rfl⟩ := exists_smoothedAt hs
    exact hw d

end Supplements
