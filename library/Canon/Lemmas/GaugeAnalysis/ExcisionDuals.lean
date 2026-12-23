/-
The groups spanned by the duals of the tori in the excisions of three-tori.
-/
import Canon.TopologicalTheories.Excision.Setting
import Canon.Lemmas.TopologicalTheories.Excision.CircleClasses
import Canon.Lemmas.TopologicalTheories.Excision.TorusClasses

/-!
# The duals of the tori in the examples of excision

A class in `H¹` of the three-torus is fixed by its values on the three coordinate circles.  Hence
in the excision of two three-tori the classes that vanish off the tori are spanned by the windings
of the third angle of either copy, one for each torus and dual to the loop across it; in the
excision back the two tori have one dual, so there are two classes; and where every loop is
contractible there is none.

## Main results

* `GaugeAnalysis.Excision.dualClasses_tori_eq_closure`: the group of the two three-tori.
* `GaugeAnalysis.Excision.pairDual_apply_crossing`: its values on the two crossing loops.
* `GaugeAnalysis.Excision.dualClasses_tori_eq_sup`: it is the sum of the groups of the single tori.
* `GaugeAnalysis.Excision.dualClasses_symm_tori_eq_closure`: the group of the excision back.
* `GaugeAnalysis.Excision.dualClasses_eq_bot`: no class on a simply connected space.
-/

noncomputable section

namespace GaugeAnalysis.Excision

open scoped Manifold ContDiff
open Set
open FarTopology.Excision FarTopology.Excision.TorusModel FarTopology.Excision.CircleModel

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'
attribute [local instance] isManifold_pair_one isManifold_pair

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

/-! ### Classes along maps -/

/-- A class takes one value on loops with the same points. -/
theorem apply_congr (s : signClasses Y) {x y : Y} (γ : Path x x) (δ : Path y y)
    (h : ∀ t, γ t = δ t) : s.1 x γ = s.1 y δ := by
  obtain rfl : x = y := by rw [← γ.source, h, δ.source]
  obtain rfl : γ = δ := Path.ext (funext h)
  rfl

/-- The class of `Z` read on the loops of `Y` along a continuous map. -/
def classPullback (f : C(Y, Z)) (s : signClasses Z) : signClasses Y :=
  ⟨fun x γ => s.1 (f x) (γ.map f.continuous),
    fun _ _ _ h => s.2.1 _ _ _ (h.map f),
    fun x γ δ => by
      show s.1 (f x) ((γ.trans δ).map f.continuous) = _
      rw [Path.map_trans]
      exact s.2.2.1 _ _ _,
    fun x y p γ => by
      show s.1 (f x) (((p.trans γ).trans p.symm).map f.continuous) = _
      rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
      exact s.2.2.2 _ _ _ _⟩

/-- A class vanishes on constant loops. -/
theorem apply_refl (s : signClasses Y) (x : Y) : s.1 x (Path.refl x) = 0 := by
  have h := s.2.1 x _ _ (Path.Homotopic.refl_trans (Path.refl x))
  rw [s.2.2.1] at h
  exact add_eq_left.1 h

/-- A class vanishes on null-homotopic loops. -/
theorem apply_eq_zero_of_homotopic (s : signClasses Y) {x : Y} {γ : Path x x}
    (h : γ.Homotopic (Path.refl x)) : s.1 x γ = 0 :=
  (s.2.1 x _ _ h).trans (apply_refl s x)

/-- The group of a hypersurface in a simply connected space is zero. -/
theorem dualClasses_eq_bot [SimplyConnectedSpace Y] (D : Set Y) : dualClasses D = ⊥ :=
  (AddSubgroup.eq_bot_iff_forall _).2 fun s _ => Subtype.ext (funext fun _ => funext fun γ =>
    apply_eq_zero_of_homotopic s (SimplyConnectedSpace.paths_homotopic γ (Path.refl _)))

/-! ### Products and the three-torus -/

/-- A loop in a product counts as its two projections, each in a slice through the base point. -/
theorem apply_prod (s : signClasses (Y × Z)) {a : Y} {b : Z} (γ : Path (a, b) (a, b)) :
    s.1 (a, b) γ =
      s.1 (a, b) ((γ.map continuous_fst).prod (Path.refl b)) +
        s.1 (a, b) ((Path.refl a).prod (γ.map continuous_snd)) := by
  rw [← s.2.2.1, Path.trans_prod_eq_prod_trans]
  refine s.2.1 _ _ _ ?_
  have e : (γ.map continuous_fst).prod (γ.map continuous_snd) = γ := Path.ext (funext fun _ => rfl)
  conv_lhs => rw [← e]
  exact Nonempty.map2 Path.Homotopic.prodHomotopy
    (Path.Homotopic.trans_refl _).symm (Path.Homotopic.refl_trans _).symm

/-- The value on a loop of a slice is unchanged when the slice is moved along a path. -/
theorem apply_slice_move (s : signClasses (Y × Z)) {a : Y} {b b' : Z} (α : Path a a)
    (p : Path b b') : s.1 (a, b) (α.prod (Path.refl b)) = s.1 (a, b') (α.prod (Path.refl b')) := by
  rw [← s.2.2.2 (a, b) (a, b') ((Path.refl a).prod p) (α.prod (Path.refl b'))]
  refine s.2.1 _ _ _ ?_
  rw [Path.trans_prod_eq_prod_trans,
    show ((Path.refl a).prod p).symm = (Path.refl a).prod p.symm from
      Path.ext (funext fun _ => rfl),
    Path.trans_prod_eq_prod_trans]
  refine Nonempty.map2 Path.Homotopic.prodHomotopy ?_ ?_
  · exact ((Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans α)).symm
  · exact (((Path.Homotopic.trans_refl p).hcomp (Path.Homotopic.refl p.symm)).trans
      (Path.Homotopic.trans_symm p)).symm

/-- A class of the circle is its value on the loop once around times the winding. -/
theorem apply_circle (s : signClasses Circle) {x : Circle} (γ : Path x x) :
    s.1 x γ = (winding γ : ZMod 2) * s.1 1 onceAround :=
  CircleClasses.apply_eq s.2.1 s.2.2.1 s.2.2.2 γ

/-- A class on the circle times a path connected space is a winding and a class of the second
factor. -/
theorem apply_circle_prod [PathConnectedSpace Z] (s : signClasses (Circle × Z)) (z₀ : Z)
    {x : Circle × Z} (γ : Path x x) :
    s.1 x γ = (winding (γ.map continuous_fst) : ZMod 2) *
        s.1 (1, z₀) (onceAround.prod (Path.refl z₀)) +
      (classPullback ⟨fun z => ((1 : Circle), z), by fun_prop⟩ s).1 _ (γ.map continuous_snd) := by
  obtain ⟨a, b⟩ := x
  rw [apply_prod s γ]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [apply_slice_move s _ (PathConnectedSpace.somePath b z₀)]
    exact (apply_congr s _ ((γ.map continuous_fst).map
        (f := fun a => (a, z₀)) (by fun_prop)) fun _ => rfl).trans
      ((apply_circle (classPullback ⟨fun a => (a, z₀), by fun_prop⟩ s) _).trans
        (congrArg _ (apply_congr s _ _ fun _ => rfl)))
  · let s' := classPullback ⟨fun q : Z × Circle => (q.2, q.1), by fun_prop⟩ s
    exact (apply_congr s _ (((γ.map continuous_snd).prod (Path.refl a)).map
        (f := fun q : Z × Circle => (q.2, q.1)) (by fun_prop)) fun _ => rfl).trans
      ((apply_slice_move s' _ (PathConnectedSpace.somePath a 1)).trans
        (apply_congr s _ _ fun _ => rfl))

/-- The three angles as maps to the circle. -/
def angle (j : Fin 3) : C(Torus, Circle) :=
  ⟨fun y => ![(angles y).1, (angles y).2.1, (angles y).2.2] j, by
    have := contMDiff_angles.continuous
    fin_cases j <;> simp <;> fun_prop⟩

/-- The loop once around in the direction `j`. -/
def axisLoop (j : Fin 3) : Path (mk 1 1 1) (mk 1 1 1) :=
  (onceAround.map (f := fun u => mk (if j = 0 then u else 1) (if j = 1 then u else 1)
      (if j = 2 then u else 1)) (continuous_mk.comp (f := fun u : Circle =>
        ((if j = 0 then u else 1), (if j = 1 then u else 1), (if j = 2 then u else 1)))
      (by refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_) <;> split_ifs <;> fun_prop))).cast
        (by simp) (by simp)

/-- **The classes of the three-torus**: each is the combination of the three windings with its
values on the three coordinate circles. -/
theorem apply_torus (s : signClasses Torus) {x : Torus} (γ : Path x x) :
    s.1 x γ = ∑ j, (winding (γ.map (angle j).continuous) : ZMod 2) * s.1 _ (axisLoop j) := by
  let f : C(Circle × Circle × Circle, Torus) := ⟨_, continuous_mk⟩
  let t := classPullback f s
  let g : C(Circle × Circle, Circle × Circle × Circle) := ⟨fun q => (1, q), by fun_prop⟩
  let t₂ := classPullback g t
  let h : C(Circle, Circle × Circle) := ⟨fun u => (1, u), by fun_prop⟩
  have e₀ : s.1 x γ = t.1 _ (γ.map contMDiff_angles.continuous) :=
    apply_congr s _ _ fun r => (mk_angles (γ r)).symm
  have e₁ := apply_circle_prod t (1, 1) (γ.map contMDiff_angles.continuous)
  have e₂ := apply_circle_prod t₂ 1
    ((γ.map contMDiff_angles.continuous).map continuous_snd)
  have e₃ := apply_circle (classPullback h t₂)
    (((γ.map contMDiff_angles.continuous).map continuous_snd).map continuous_snd)
  rw [e₀, e₁, show classPullback _ t = t₂ from rfl, e₂, show classPullback _ t₂ =
    classPullback h t₂ from rfl, e₃, Fin.sum_univ_three, ← add_assoc]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
    refine congrArg₂ (· * ·) (congrArg Int.cast (winding_congr _ _ fun _ => rfl))
      (apply_congr s _ _ fun r => ?_) <;>
    simp [axisLoop, f, g, h]

/-- A loop in the direction of one of the first two angles at height `u` carries the same value as
at height `1`. -/
theorem apply_axisLoop_of_ne (s : signClasses Torus) {j : Fin 3} (hj : j ≠ 2) {u : Circle}
    {x : Torus} (γ : Path x x)
    (hγ : ∀ t, angles (γ t) =
      (if j = 0 then onceAround t else 1, if j = 1 then onceAround t else 1, u)) :
    s.1 x γ = s.1 _ (axisLoop j) := by
  have hw : ∀ i, (winding (γ.map (angle i).continuous) : ZMod 2) = if i = j then 1 else 0 := by
    intro i
    have hconst : ∀ (c : Circle) (δ : Path (angle i x) (angle i x)), (∀ t, δ t = c) →
        (winding δ : ZMod 2) = 0 := fun c δ h => by
      rw [winding_eq (k := 0) ⟨Complex.arg (c : ℂ), Complex.arg (c : ℂ), Path.refl _,
        fun t => by simp [h, Circle.exp_arg], by simp⟩, Int.cast_zero]
    split_ifs with h
    · subst h
      rw [winding_congr _ onceAround fun t => ?_, winding_onceAround]
      show angle i (γ t) = _
      fin_cases i <;> first | exact absurd rfl hj | simp [angle, hγ]
    · fin_cases i
      · refine hconst 1 _ fun t => ?_
        show angle 0 (γ t) = _
        simp [angle, hγ, show j ≠ 0 from Ne.symm h]
      · refine hconst 1 _ fun t => ?_
        show angle 1 (γ t) = _
        simp [angle, hγ, show j ≠ 1 from Ne.symm h]
      · refine hconst u _ fun t => ?_
        show angle 2 (γ t) = _
        simp [angle, hγ]
  simp [apply_torus s γ, hw, Finset.sum_ite_eq']

/-- A class of the three-torus that vanishes on loops at one height is a multiple of the winding
of the third angle. -/
theorem eq_mul_winding (s : signClasses Torus) (u : Circle)
    (h : ∀ x (γ : Path x x), (∀ t, (angles (γ t)).2.2 = u) → s.1 x γ = 0)
    {x : Torus} (γ : Path x x) :
    s.1 x γ = (winding (γ.map (angle 2).continuous) : ZMod 2) * s.1 _ (axisLoop 2) := by
  have h0 : ∀ j : Fin 3, j ≠ 2 → s.1 _ (axisLoop j) = 0 := fun j hj => by
    let δ := onceAround.map (f := fun v => mk (if j = 0 then v else 1) (if j = 1 then v else 1) u)
      (continuous_mk.comp (f := fun v : Circle =>
        ((if j = 0 then v else 1), (if j = 1 then v else 1), u))
        (by refine Continuous.prodMk ?_ (Continuous.prodMk ?_ continuous_const) <;>
          split_ifs <;> fun_prop))
    rw [← apply_axisLoop_of_ne s hj (u := u) δ fun t => by simp [δ, angles_mk]]
    exact h _ δ fun t => by simp [δ, angles_mk]
  rw [apply_torus s γ, Fin.sum_univ_three, h0 0 (by decide), h0 1 (by decide)]
  simp

/-! ### Two three-tori -/

/-- The third angle on one copy, and `1` on the other. -/
def copyHeight (k : Fin 2) : C(Pair, Circle) :=
  ⟨Sum.elim (fun p => if k = 0 then (angles p).2.2 else 1)
      (fun p => if k = 0 then 1 else (angles p).2.2), by
    have := contMDiff_angle_three.continuous
    fin_cases k <;> simp <;> fun_prop⟩

/-- On the copy `i` it is the third angle or `1`. -/
theorem copyHeight_copy (k i : Fin 2) (p : Torus) :
    copyHeight k (copy i p) = if i = k then (angles p).2.2 else 1 := by
  fin_cases k <;> fin_cases i <;> rfl

/-- The class dual to the torus of the copy `k`. -/
def pairDual (k : Fin 2) : signClasses Pair := windingClass (copyHeight k)

/-- The circle across the torus of the copy `j`. -/
def crossing (j : Fin 2) : Path (copy j (mk 1 1 1)) (copy j (mk 1 1 1)) :=
  (axisLoop 2).map (contMDiff_copy j).continuous

/-- Each dual is one on the circle across its torus and zero on the other. -/
theorem pairDual_apply_crossing (k j : Fin 2) :
    (pairDual k).1 _ (crossing j) = if j = k then 1 else 0 := by
  show (winding _ : ZMod 2) = _
  split_ifs with h
  · rw [winding_congr _ onceAround fun t => ?_, winding_onceAround]
    simp [crossing, axisLoop, copyHeight_copy, h, angles_mk]
  · rw [winding_eq (k := 0) ⟨0, 0, Path.refl _, fun t => ?_, by simp⟩, Int.cast_zero]
    simp [crossing, axisLoop, copyHeight_copy, h]

/-- Each dual vanishes on the loops off its torus. -/
theorem pairDual_mem (k : Fin 2) :
    pairDual k ∈ dualClasses (range fun p => collar k (p, 0)) := by
  intro x γ hγ
  show (winding _ : ZMod 2) = 0
  by_cases hx : ∃ p, copy k p = x
  · rw [winding_eq_zero _ (a := 0), Int.cast_zero]
    rintro ⟨t, ht⟩
    obtain ⟨i, p, hp⟩ := exists_copy (γ t)
    have hik : i = k := by
      obtain ⟨q, hq⟩ := hx
      have hS : IsClopen (range (copy k)) := by
        refine ⟨?_, (isOpenEmbedding_copy k).isOpen_range⟩
        exact (isCompact_range (contMDiff_copy k).continuous).isClosed
      have := (isPreconnected_range γ.continuous).subset_isClopen hS
        ⟨_, ⟨0, γ.source⟩, q, hq⟩ ⟨t, rfl⟩
      obtain ⟨q', hq'⟩ := this
      exact (copy_injective_iff.1 (hp.trans hq'.symm)).1
    subst hik
    refine hγ ⟨t, rfl⟩ ⟨((angles p).1, (angles p).2.1), ?_⟩
    have hu : (angles p).2.2 = 1 := by
      simpa [← hp, copyHeight_copy, Circle.exp_zero] using ht
    show collar i _ = _
    rw [collar_eq, ← hp]
    congr 1
    conv_rhs => rw [← mk_angles p]
    simp [heightAngle, hu]
  · rw [winding_eq_zero _ (a := Real.pi), Int.cast_zero]
    rintro ⟨t, ht⟩
    obtain ⟨i, p, hp⟩ := exists_copy (γ t)
    have hik : i ≠ k := fun h => by
      subst h
      have hS : IsClopen (range (copy i)) := by
        refine ⟨?_, (isOpenEmbedding_copy i).isOpen_range⟩
        exact (isCompact_range (contMDiff_copy i).continuous).isClosed
      exact hx ((isPreconnected_range γ.continuous).subset_isClopen hS
        ⟨_, ⟨t, rfl⟩, p, hp⟩ ⟨0, γ.source⟩)
    have h1 : (1 : Circle) = Circle.exp Real.pi := by
      simpa [← hp, copyHeight_copy, hik] using ht
    exact Circle.exp_pi_ne_one h1.symm

/-- The tori of the example are the two single tori. -/
theorem range_collar_subset_tori (k : Fin 2) :
    (range fun p => collar k (p, 0)) ⊆ torusExample.tori :=
  subset_iUnion (fun i => range fun p => collar i (p, 0)) k

/-- A class that vanishes off the two tori is a combination of their two duals. -/
theorem eq_add_of_mem (s : signClasses Pair) (hs : s ∈ dualClasses torusExample.tori) :
    s = (s.1 _ (crossing 0)).val • pairDual 0 + (s.1 _ (crossing 1)).val • pairDual 1 := by
  refine Subtype.ext (funext fun x => funext fun γ => ?_)
  obtain ⟨k, p, hp⟩ := exists_copy x
  have hS : IsClopen (range (copy k)) :=
    ⟨(isCompact_range (contMDiff_copy k).continuous).isClosed,
      (isOpenEmbedding_copy k).isOpen_range⟩
  have hin : ∀ t, ∃ q, copy k q = γ t := fun t => (isPreconnected_range γ.continuous).subset_isClopen
    hS ⟨_, ⟨0, γ.source⟩, p, hp⟩ ⟨t, rfl⟩
  let f : C(Torus, Pair) := ⟨copy k, (contMDiff_copy k).continuous⟩
  let γ' := γ.map (f := fold) (continuous_id.sumElim continuous_id)
  have hpts : ∀ t, copy k (γ' t) = γ t := fun t => by
    obtain ⟨q, hq⟩ := hin t
    show copy k (fold (γ t)) = _
    rw [← hq, fold_copy]
  have hval : ∀ c : signClasses Pair, c ∈ dualClasses torusExample.tori →
      c.1 x γ = (winding (γ'.map (angle 2).continuous) : ZMod 2) * c.1 _ (crossing k) :=
    fun c hc => (apply_congr c γ (γ'.map f.continuous) fun t => (hpts t).symm).trans
      (eq_mul_winding (classPullback f c) (Circle.exp Real.pi) (fun y δ hδ => hc _ _ (by
        rintro _ ⟨t, rfl⟩ hT
        have h1 := (mem_coreTori_collar_iff k (δ t)).1 hT
        rw [hδ t] at h1
        exact Circle.exp_pi_ne_one h1)) γ')
  have hk : ∀ i, pairDual i ∈ dualClasses torusExample.tori := fun i y δ hδ =>
    pairDual_mem i y δ (hδ.trans (compl_subset_compl.2 (range_collar_subset_tori i)))
  simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, Pi.add_apply, Pi.smul_apply,
    hval s hs, hval _ (hk 0), hval _ (hk 1), pairDual_apply_crossing]
  fin_cases k <;> simp [mul_comm]

/-- **The group `φ` of the excision of two three-tori is spanned by the duals of the two tori.** -/
theorem dualClasses_tori_eq_closure :
    dualClasses torusExample.tori = AddSubgroup.closure {pairDual 0, pairDual 1} := by
  refine le_antisymm (fun s hs => ?_) ((AddSubgroup.closure_le _).2 ?_)
  · rw [eq_add_of_mem s hs]
    exact add_mem (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
      (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (by simp)) _)
  · rintro s hs y γ hγ
    rcases hs with rfl | rfl <;>
      exact pairDual_mem _ y γ (hγ.trans (compl_subset_compl.2 (range_collar_subset_tori _)))

/-- It is the sum of the groups of the single tori. -/
theorem dualClasses_tori_eq_sup : dualClasses torusExample.tori =
    dualClasses (range fun p => collar 0 (p, 0)) ⊔ dualClasses (range fun p => collar 1 (p, 0)) := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [dualClasses_tori_eq_closure, AddSubgroup.closure_le]
    rintro s (rfl | rfl)
    exacts [AddSubgroup.mem_sup_left (pairDual_mem 0), AddSubgroup.mem_sup_right (pairDual_mem 1)]
  all_goals
    exact fun s hs y γ hγ =>
      hs y γ (hγ.trans (compl_subset_compl.2 (range_collar_subset_tori _)))

/-- The four classes are different: each value on the two crossings occurs once. -/
theorem pairDual_ne : pairDual 0 ≠ 0 ∧ pairDual 1 ≠ 0 ∧ pairDual 0 ≠ pairDual 1 := by
  have e := fun {a b : signClasses Pair} (h : a = b) (j : Fin 2) =>
    congrArg (fun c : signClasses Pair => c.1 _ (crossing j)) h
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simpa [pairDual_apply_crossing] using e h 0
  · simpa [pairDual_apply_crossing] using e h 1
  · simpa [pairDual_apply_crossing] using e h 0

/-! ### The excision back: two homologous tori -/

/-- The winding of the third angle vanishes off either torus of the one three-torus. -/
theorem windingClass_angle_mem (k : Fin 2) :
    windingClass (angle 2) ∈ dualClasses (range fun p => collar' k (p, 0)) := by
  intro x γ hγ
  show (winding _ : ZMod 2) = 0
  rw [winding_eq_zero _ (a := if k = 0 then 0 else Real.pi), Int.cast_zero]
  rintro ⟨t, ht⟩
  refine hγ ⟨t, rfl⟩ ⟨((angles (γ t)).1, (angles (γ t)).2.1), ?_⟩
  have hu : (angles (γ t)).2.2 = Circle.exp (if k = 0 then 0 else Real.pi) := ht
  conv_rhs => rw [← mk_angles (γ t), hu]
  simp [collar', heightAngle]

/-- **The two tori of the excision back have one dual, and it spans `φ`.** -/
theorem dualClasses_symm_tori_eq_closure :
    dualClasses (Y := Torus) torusExample.symm.tori =
      AddSubgroup.closure ({windingClass (angle 2)} : Set (signClasses Torus)) := by
  refine le_antisymm (fun s hs => ?_) ((AddSubgroup.closure_le _).2 ?_)
  · have e : s = (s.1 _ (axisLoop 2)).val • windingClass (angle 2) := by
      refine Subtype.ext (funext fun x => funext fun γ => ?_)
      rw [eq_mul_winding s (Circle.exp (Real.pi / 2)) (fun y δ hδ => hs _ _ (by
        rintro _ ⟨t, rfl⟩ hT
        have him : ((angles (δ t)).2.2 : ℂ).im = 1 := by
          rw [hδ t, coe_exp_im, Real.sin_pi_div_two]
        rcases (mem_coreTori_collar'_iff (δ t)).1 hT with h | h
        · rw [h] at him
          simp at him
        · rw [h, coe_exp_im, Real.sin_pi] at him
          exact zero_ne_one him)) γ]
      simp [windingClass, mul_comm]
    rw [e]
    exact nsmul_mem (AddSubgroup.subset_closure (mem_singleton (windingClass (angle 2)))) _
  · rintro s rfl y γ hγ
    exact windingClass_angle_mem 0 y γ (hγ.trans (compl_subset_compl.2
      (subset_iUnion (fun i => range fun p => collar' i (p, 0)) (0 : Fin 2))))

/-- That dual is one on the circle across the tori. -/
theorem windingClass_angle_apply : (windingClass (angle 2)).1 _ (axisLoop 2) = 1 := by
  show (winding _ : ZMod 2) = 1
  rw [winding_congr _ onceAround fun t => ?_, winding_onceAround]
  show angle 2 (axisLoop 2 t) = _
  simp [axisLoop, angle, angles_mk]

end GaugeAnalysis.Excision

end
