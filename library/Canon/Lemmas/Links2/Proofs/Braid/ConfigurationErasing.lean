import Canon.Braid.Artin.Proofs
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible

/-!
# Pure braids that become trivial when the last strand is erased

Erasing the last point of a configuration kills the full turn of the last two points, and the pure
braids that it kills are kept by the conjugation with the braids of the other strands.

## Main results

* `Published2.Links.EraseStrand.exists_conj_toBraid`: the conjugation.
* `Published2.Links.EraseStrand.toBraid_fullTurn`,
  `Published2.Links.EraseStrand.eraseStrand_fullTurn`: the full turn.
-/

open Function MulOpposite
open scoped unitInterval

noncomputable section

namespace Published2.Links.EraseStrand

open Braid Braid.ConfigPureBraidGroup UnorderedConfigurationSpace

variable {n : ℕ}

/-! ### Classes of loops -/

/-- The class of a loop, the product of classes running the left loop first. -/
def loopClass {X : Type*} [TopologicalSpace X] {x : X} (γ : Path x x) :
    (FundamentalGroup X x)ᵐᵒᵖ :=
  op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))

section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

theorem loopClass_trans (γ δ : Path x x) : loopClass (γ.trans δ) = loopClass γ * loopClass δ :=
  rfl

theorem loopClass_symm (γ : Path x x) : loopClass γ.symm = (loopClass γ)⁻¹ :=
  rfl

theorem loopClass_eq_iff {γ δ : Path x x} : loopClass γ = loopClass δ ↔ γ.Homotopic δ :=
  op_injective.eq_iff.trans Path.Homotopic.Quotient.eq

theorem loopClass_eq_one_iff {γ : Path x x} : loopClass γ = 1 ↔ γ.Homotopic (Path.refl x) :=
  loopClass_eq_iff (δ := Path.refl x)

theorem exists_loopClass_eq (g : (FundamentalGroup X x)ᵐᵒᵖ) : ∃ γ : Path x x, loopClass γ = g := by
  obtain ⟨p, rfl⟩ := op_surjective g
  induction p using Path.Homotopic.Quotient.ind with
  | mk γ => exact ⟨γ, rfl⟩

theorem op_mapOfEq_loopClass (f : C(X, Y)) (h : f x = y) (γ : Path x x) :
    MonoidHom.op (FundamentalGroup.mapOfEq f h) (loopClass γ) =
      loopClass ((γ.map f.continuous).cast h.symm h.symm) :=
  congrArg op (FundamentalGroup.mapOfEq_apply f h _)

/-- A map takes the class of a loop to the class of a loop with the image points. -/
theorem op_mapOfEq_loopClass_eq {f : C(X, Y)} {h : f x = y} {γ : Path x x} {δ : Path y y}
    (e : ∀ t, f (γ t) = δ t) :
    MonoidHom.op (FundamentalGroup.mapOfEq f h) (loopClass γ) = loopClass δ := by
  rw [op_mapOfEq_loopClass]
  exact congrArg loopClass (Path.ext (funext e))

theorem apply_conj {z : X} {w : Y} {f : X → Y} {α : Path x z} {β : Path z z} {α' : Path y w}
    {β' : Path w w} (hα : ∀ t, f (α t) = α' t) (hβ : ∀ t, f (β t) = β' t) (t : I) :
    f (((α.trans β).trans α.symm) t) = ((α'.trans β').trans α'.symm) t := by
  simp only [Path.trans_apply, Path.symm_apply]
  split_ifs
  exacts [hα _, hβ _, hα _]

/-- A loop that can be contracted stays contractible when a path leads to it and back. -/
theorem homotopic_refl_of_conj {z : X} (α : Path x z) {β : Path z z}
    (h : β.Homotopic (Path.refl z)) : ((α.trans β).trans α.symm).Homotopic (Path.refl x) :=
  (((Path.Homotopic.refl α).hcomp h).trans (Path.Homotopic.trans_refl α)).hcomp
    (Path.Homotopic.refl α.symm) |>.trans (Path.Homotopic.trans_symm α)

end

/-! ### A straight strand on the right of a braid -/

theorem rightPoint_comp (z : Fin n → ℂ) (τ : Equiv.Perm (Fin n)) :
    rightPoint (z ∘ τ) = rightPoint z := by
  rw [rightPoint, rightPoint]
  exact congrArg (fun s : ℝ => ((n + 1 + s : ℝ) : ℂ))
    (Equiv.sum_comp τ fun i => max ((z i).re - n) 0)

/-- A permutation of the points before the last one. -/
def extendPerm (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  τ.viaFintypeEmbedding (Fin.castSuccEmb (n := n))

theorem extendPerm_castSucc (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    extendPerm τ i.castSucc = (τ i).castSucc :=
  τ.viaFintypeEmbedding_apply_image (Fin.castSuccEmb (n := n)) i

theorem extendPerm_last (τ : Equiv.Perm (Fin n)) : extendPerm τ (Fin.last n) = Fin.last n :=
  τ.viaFintypeEmbedding_apply_notMem_range _ fun ⟨i, hi⟩ => Fin.castSucc_ne_last i hi

theorem eraseLast_permute (τ : Equiv.Perm (Fin n)) (w : TopCat.configurationSpace (Fin (n + 1)) ℂ) :
    eraseLast n (permute (extendPerm τ) w) = permute τ (eraseLast n w) :=
  Subtype.ext (funext fun i => congrArg w.1 (extendPerm_castSucc τ i))

theorem adjoinRight_permute (τ : Equiv.Perm (Fin n)) (w : TopCat.configurationSpace (Fin n) ℂ) :
    adjoinRight n (permute τ w) = permute (extendPerm τ) (adjoinRight n w) := by
  refine Subtype.ext (funext fun i => ?_)
  show (Fin.snoc (w.1 ∘ τ) (rightPoint (w.1 ∘ τ)) : Fin (n + 1) → ℂ) i =
    (Fin.snoc w.1 (rightPoint w.1) : Fin (n + 1) → ℂ) (extendPerm τ i)
  induction i using Fin.lastCases with
  | last => rw [extendPerm_last, Fin.snoc_last, Fin.snoc_last, rightPoint_comp]
  | cast i => rw [extendPerm_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, comp_apply]

theorem eraseLast_adjoinRight (w : TopCat.configurationSpace (Fin n) ℂ) :
    eraseLast n (adjoinRight n w) = w :=
  Subtype.ext (funext fun i => Fin.snoc_castSucc (α := fun _ => ℂ) _ _ i)

/-- Adjoining a point to the right of all the points of an unordered configuration. -/
def adjoinUnordered (n : ℕ) :
    C(UnorderedConfigurationSpace (Fin n) ℂ, UnorderedConfigurationSpace (Fin (n + 1)) ℂ) :=
  ⟨descend (fun w => mk (adjoinRight n w)) fun τ w => by
      rw [adjoinRight_permute, mk_permute],
    continuous_descend _ (continuous_mk.comp (adjoinRight n).continuous)⟩

theorem adjoinUnordered_mk (w : TopCat.configurationSpace (Fin n) ℂ) :
    adjoinUnordered n (mk w) = mk (adjoinRight n w) :=
  rfl

theorem adjoinUnordered_planeBase (n : ℕ) : adjoinUnordered n (planeBase n) = planeBase (n + 1) :=
  congrArg mk (adjoinRight_orderedBase n)

/-- Adjoining a straight strand on the right of a braid. -/
def adjoinBraid (n : ℕ) : ConfigBraidGroup n →* ConfigBraidGroup (n + 1) :=
  MonoidHom.op (FundamentalGroup.mapOfEq (adjoinUnordered n) (adjoinUnordered_planeBase n))

theorem rightPoint_of_re_le {z : Fin n → ℂ} (h : ∀ i, (z i).re ≤ n) : rightPoint z = slot n := by
  rw [rightPoint, Finset.sum_eq_zero fun i _ => max_eq_right (sub_nonpos.2 (h i)), slot]
  push_cast
  ring

theorem abs_re_exp_le (t : ℝ) : |(Complex.exp (Real.pi * t * Complex.I)).re| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [← Complex.ofReal_mul]
  exact Complex.norm_exp_ofReal_mul_I _

theorem re_halfTwistPoints_le (j : Fin (n - 1)) (t : ℝ) (k : Fin n) :
    (halfTwistPoints j t k).re ≤ n := by
  have hj : ((j : ℕ) : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : (j : ℕ) + 2 ≤ n)
  have hk : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.2
  have he := abs_le.1 (abs_re_exp_le t)
  unfold halfTwistPoints slot
  have h2 : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  split_ifs
  · rw [h2, Complex.sub_re, Complex.re_ofReal_mul, Complex.add_re, Complex.add_re,
      Complex.natCast_re, Complex.one_re, Complex.ofReal_re]
    linarith
  · rw [h2, Complex.add_re, Complex.re_ofReal_mul, Complex.add_re, Complex.add_re,
      Complex.natCast_re, Complex.one_re, Complex.ofReal_re]
    linarith
  · rw [Complex.add_re, Complex.natCast_re, Complex.one_re]
    exact hk

/-- The half twists keep their places when a straight strand is adjoined on the right. -/
theorem adjoinBraid_halfTwistClass (j : Fin (n - 1)) :
    adjoinBraid n (halfTwistClass j) = halfTwistClass ⟨j, by omega⟩ := by
  refine op_mapOfEq_loopClass_eq fun t => congrArg mk (Subtype.ext (funext fun i => ?_))
  show (Fin.snoc (halfTwistPoints j t) (rightPoint (halfTwistPoints j t)) : Fin (n + 1) → ℂ) i =
    halfTwistPoints _ t i
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, rightPoint_of_re_le (re_halfTwistPoints_le j t), halfTwistPoints,
      if_neg, if_neg]
    · rfl
    · simp only [Fin.val_last]; omega
    · simp only [Fin.val_last]; omega
  | cast i => rw [Fin.snoc_castSucc]; rfl

theorem toBraid_loopClass_eq {γ : Path (orderedBase n) (orderedBase n)}
    {δ : Path (planeBase n) (planeBase n)} (e : ∀ t, mk (γ t) = δ t) :
    toBraid n (loopClass γ) = loopClass δ :=
  congrArg loopClass (Path.ext (funext e))

/-- The order can be forgotten before or after a strand is adjoined. -/
theorem toBraid_adjoinStrand (x : ConfigPureBraidGroup n) :
    toBraid (n + 1) (adjoinStrand n x) = adjoinBraid n (toBraid n x) := by
  obtain ⟨γ, rfl⟩ := exists_loopClass_eq x
  let δ : Path (planeBase n) (planeBase n) := γ.map (forgetOrder n).continuous
  have h1 : adjoinStrand n (loopClass γ) = _ := op_mapOfEq_loopClass _ _ γ
  have h2 : adjoinBraid n (loopClass δ) = _ := op_mapOfEq_loopClass _ _ δ
  rw [h1, toBraid_loopClass_eq (δ := δ) fun _ => rfl, h2]
  exact toBraid_loopClass_eq fun _ => rfl

theorem eraseStrand_loopClass_eq {γ : Path (orderedBase (n + 1)) (orderedBase (n + 1))}
    {δ : Path (orderedBase n) (orderedBase n)} (e : ∀ t, eraseLast n (γ t) = δ t) :
    eraseStrand n (loopClass γ) = loopClass δ :=
  op_mapOfEq_loopClass_eq e

/-- A path of configurations lifts a loop of unordered configurations, and ends at a permutation of
the base point. -/
theorem exists_lift (γ : Path (planeBase n) (planeBase n)) :
    ∃ (τ : Equiv.Perm (Fin n)) (α : Path (orderedBase n) (permute τ (orderedBase n))),
      ∀ t, mk (α t) = γ t := by
  have hcov := isCoveringMap_mk (ι := Fin n) (M := ℂ)
  have h0 : γ.toContinuousMap 0 = mk (orderedBase n) := γ.source
  have hl : ∀ t, mk (hcov.liftPath γ.toContinuousMap (orderedBase n) h0 t) = γ t := fun t =>
    congrFun (hcov.liftPath_lifts γ.toContinuousMap (orderedBase n) h0) t
  obtain ⟨τ, hτ⟩ := mk_eq_mk_iff.1 ((hl 1).trans γ.target).symm
  exact ⟨τ, ⟨hcov.liftPath γ.toContinuousMap (orderedBase n) h0,
    hcov.liftPath_zero γ.toContinuousMap (orderedBase n) h0, Subtype.ext hτ⟩, hl⟩

/-- The braids of the first strands conjugate the pure braids that become trivial without their
last strand among themselves. -/
theorem exists_conj_toBraid {x : ConfigPureBraidGroup (n + 1)} (hx : eraseStrand n x = 1)
    (c : ConfigBraidGroup n) : ∃ y : ConfigPureBraidGroup (n + 1), eraseStrand n y = 1 ∧
      toBraid (n + 1) y = adjoinBraid n c * toBraid (n + 1) x * (adjoinBraid n c)⁻¹ := by
  obtain ⟨ξ, rfl⟩ := exists_loopClass_eq x
  obtain ⟨γ, rfl⟩ := exists_loopClass_eq c
  obtain ⟨τ, α, hα⟩ := exists_lift γ
  let α' : Path (orderedBase (n + 1)) (permute (extendPerm τ) (orderedBase (n + 1))) :=
    (α.map (adjoinRight n).continuous).cast (adjoinRight_orderedBase n).symm
      (by rw [adjoinRight_permute, adjoinRight_orderedBase])
  let ξ' := ξ.map (continuous_permute (extendPerm τ))
  let δ : Path (orderedBase n) (orderedBase n) := ξ.map (eraseLast n).continuous
  have hδ : δ.Homotopic (Path.refl _) :=
    loopClass_eq_one_iff.1 ((eraseStrand_loopClass_eq fun _ => rfl).symm.trans hx)
  refine ⟨loopClass ((α'.trans ξ').trans α'.symm), ?_, ?_⟩
  · rw [eraseStrand_loopClass_eq
      (δ := (α.trans (δ.map (continuous_permute τ))).trans α.symm), loopClass_eq_one_iff]
    · exact homotopic_refl_of_conj α (hδ.map ⟨permute τ, continuous_permute τ⟩)
    · exact apply_conj (fun t => eraseLast_adjoinRight (α t))
        fun t => eraseLast_permute τ (ξ t)
  · let β : Path (planeBase (n + 1)) (planeBase (n + 1)) := ξ.map (forgetOrder (n + 1)).continuous
    have h : adjoinBraid n (loopClass γ) = _ := op_mapOfEq_loopClass _ _ γ
    rw [h, toBraid_loopClass_eq (δ := β) fun _ => rfl, ← loopClass_trans, ← loopClass_symm,
      ← loopClass_trans]
    exact toBraid_loopClass_eq (apply_conj (fun t => congrArg (adjoinUnordered n) (hα t))
      fun t => mk_permute _ (ξ t))

/-! ### The full turn of the last two points -/

theorem halfTwistPoints_zero (j : Fin (n - 1)) : halfTwistPoints j 0 = (orderedBase n).1 := by
  refine funext fun k => ?_
  simp only [orderedBase, halfTwistPoints, Complex.ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, mul_one, slot]
  split_ifs with h h'
  · rw [h]; ring
  · rw [h']; push_cast; ring
  · rfl

/-- Half a turn later the two moving points have changed places. -/
theorem halfTwistPoints_add_one (j : Fin (n - 1)) (t : ℝ) :
    halfTwistPoints j (t + 1) =
      halfTwistPoints j t ∘ Equiv.swap ⟨j, by omega⟩ ⟨j + 1, by omega⟩ := by
  have e : Complex.exp (Real.pi * (t + 1 : ℝ) * Complex.I) =
      -Complex.exp (Real.pi * t * Complex.I) := by
    rw [show (Real.pi : ℂ) * (t + 1 : ℝ) * Complex.I = Real.pi * t * Complex.I +
      Real.pi * Complex.I by push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  refine funext fun k => ?_
  simp only [comp_apply, halfTwistPoints, e, Equiv.swap_apply_def, Fin.ext_iff, apply_ite Fin.val]
  split_ifs <;> first | omega | ring

theorem halfTwistPoints_two (j : Fin (n - 1)) : halfTwistPoints j 2 = (orderedBase n).1 := by
  have h := halfTwistPoints_add_one j (0 + 1)
  rw [halfTwistPoints_add_one j 0, halfTwistPoints_zero, zero_add, one_add_one_eq_two,
    comp_assoc] at h
  exact h.trans (congrArg ((orderedBase n).1 ∘ ·) (funext (Equiv.swap_apply_self _ _)))

/-- The full counterclockwise turn of two neighbouring points. -/
def fullTurn (j : Fin (n - 1)) : Path (orderedBase n) (orderedBase n) where
  toFun t := ⟨halfTwistPoints j (2 * t), halfTwistPoints_injective j _⟩
  continuous_toFun := continuous_tuple fun k => by
    show Continuous fun t : I => halfTwistPoints j (2 * t) k
    unfold halfTwistPoints
    split_ifs <;> fun_prop
  source' := Subtype.ext ((congrArg (halfTwistPoints j) (mul_zero 2)).trans
    (halfTwistPoints_zero j))
  target' := Subtype.ext ((congrArg (halfTwistPoints j) (mul_one 2)).trans
    (halfTwistPoints_two j))

/-- The full turn is the square of the half twist. -/
theorem toBraid_fullTurn (j : Fin (n - 1)) :
    toBraid n (loopClass (fullTurn j)) = halfTwistClass j ^ 2 := by
  rw [pow_two]
  refine (toBraid_loopClass_eq (δ := (halfTwistLoop j).trans (halfTwistLoop j)) fun t => ?_).trans
    (loopClass_trans _ _)
  rw [Path.trans_apply]
  split_ifs with h
  · rfl
  · refine (mk_eq_mk_iff.2 ⟨Equiv.swap ⟨j, by omega⟩ ⟨j + 1, by omega⟩, ?_⟩).symm
    show halfTwistPoints j (2 * t) = halfTwistPoints j (2 * t - 1) ∘ _
    rw [← halfTwistPoints_add_one, sub_add_cancel]

/-- The last point to the right of the points `1, …, m`, which stay in their places. -/
def rightIncl (m : ℕ) : C({w : ℂ | (m : ℝ) < w.re}, TopCat.configurationSpace (Fin (m + 1)) ℂ) :=
  (fibreIncl m).comp ⟨fun w => ⟨w.1, fun k h => by
    have hk : ((k : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast k.2
    have hw : (m : ℝ) < w.1.re := w.2
    rw [← h, Complex.add_re, Complex.natCast_re, Complex.one_re] at hw
    exact hw.not_ge hk⟩, continuous_subtype_val.subtype_mk _⟩

theorem re_halfTwistPoints_left (j : Fin (n - 1)) (t : ℝ) :
    (j : ℝ) < (halfTwistPoints j t ⟨j, by omega⟩).re := by
  have he := abs_le.1 (abs_re_exp_le t)
  have h2 : ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [halfTwistPoints, if_pos rfl, slot, h2, Complex.sub_re, Complex.re_ofReal_mul, Complex.add_re,
    Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.ofReal_re]
  linarith

/-- Erasing the last strand makes the full turn of the last two points trivial: the other point
turns alone. -/
theorem eraseStrand_fullTurn (m : ℕ) :
    eraseStrand (m + 1) (loopClass (fullTurn ⟨m, by omega⟩)) = 1 := by
  have h0 : slot m ∈ {w : ℂ | (m : ℝ) < w.re} := by
    simp [slot]
  have : ContractibleSpace {w : ℂ | (m : ℝ) < w.re} :=
    (convex_halfSpace_re_gt (m : ℝ)).contractibleSpace ⟨_, h0⟩
  have hf : orderedBase (m + 1) = rightIncl m ⟨slot m, h0⟩ := (fibreIncl_fibreBase m).symm
  let j : Fin (m + 1 + 1 - 1) := ⟨m, by omega⟩
  let p : Path (⟨slot m, h0⟩ : {w : ℂ | (m : ℝ) < w.re}) ⟨slot m, h0⟩ :=
    { toFun t := ⟨halfTwistPoints j (2 * t) ⟨m, by omega⟩, re_halfTwistPoints_left j _⟩
      continuous_toFun := Continuous.subtype_mk
        (f := fun t : I => halfTwistPoints j (2 * t) ⟨m, by omega⟩)
        ((continuous_entry (⟨m, by omega⟩ : Fin (m + 1 + 1))).comp (fullTurn j).continuous) _
      source' := Subtype.ext (congrArg (fun w => w.1 ⟨m, by omega⟩) (fullTurn j).source)
      target' := Subtype.ext (congrArg (fun w => w.1 ⟨m, by omega⟩) (fullTurn j).target) }
  rw [eraseStrand_loopClass_eq (δ := (p.map (rightIncl m).continuous).cast hf hf),
    loopClass_eq_one_iff]
  · have h := ((SimplyConnectedSpace.paths_homotopic p (Path.refl _)).map (rightIncl m)).pathCast
      hf hf
    rwa [show ((Path.refl _).map (rightIncl m).continuous).cast hf hf = Path.refl _ from
      Path.ext (funext fun _ => hf.symm)] at h
  · intro t
    refine Subtype.ext (funext fun k => ?_)
    show halfTwistPoints j (2 * t) k.castSucc =
      (Fin.snoc (fun k : Fin m => slot k) (halfTwistPoints j (2 * t) ⟨m, _⟩) : Fin (m + 1) → ℂ) k
    induction k using Fin.lastCases with
    | last => rw [Fin.snoc_last]; rfl
    | cast k =>
      rw [Fin.snoc_castSucc]
      exact (if_neg k.2.ne).trans (if_neg (k.2.trans (Nat.lt_succ_self m)).ne)

end Published2.Links.EraseStrand

end
