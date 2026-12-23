/-
Loops of poles are forgotten when the loops near each point are.
-/
import Canon.Lemmas.FloerLinks.Ball.ChartLoop.PoleLoops

/-!
# From small loops of poles to all loops

A loop of poles is contracted to its base point.  A fine grid of the contraction has vertices
near it that are joined by segments off the link, since the segments from a point that meet the
link fill too small a set of space.  Each cell lies in a set in which loops are forgotten, so the
broken lines of the rows have one value and the loop is forgotten.

## Main definitions and results

* `FloerLinks.Ball.ForgetsPoleLoopsIn`;
* `FloerLinks.Ball.exists_mem_segments_poleOff`;
* `FloerLinks.Ball.forgetsPoleLoops_of_local`.
-/

open scoped Manifold ContDiff Topology
open Knot Metric Set CategoryTheory Filter

noncomputable section

namespace FloerLinks.Ball

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S₃ : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ} {C : Type*} [Category C] (Ψ : Link.IsotopyFunctor (𝓡 3) E₃ n C)

/-- The values forget the loops of views of the link from poles in `W`. -/
def ForgetsPoleLoopsIn (L : Link (𝓡 3) S₃ n) (W : Set E₃) : Prop :=
  ∀ (γ : ℝ → E₃) (Q : ℝ → Link (𝓡 3) E₃ n) (hQ : Link.IsLinkFamily Q), ContDiff ℝ ∞ γ →
    (∀ u, Lasagna.IsView L (γ u) (Q u)) → γ 0 = γ 1 → (∀ u, γ u ∈ W) →
      ∀ {M : Link (𝓡 3) E₃ n} (h0 : Q 0 = M) (h1 : Q 1 = M), Ψ.segTo hQ 0 1 h0 h1 = 𝟙 _

variable {Ψ} {L : Link (𝓡 3) S₃ n}

/-- The turned pole of every point of the segment is off the link. -/
def SegmentOff (L : Link (𝓡 3) S₃ n) (a b : E₃) : Prop :=
  ∀ r ∈ Icc (0 : ℝ) 1, Lasagna.PoleOff L ∅ (a + r • (b - a))

/-- A segment may be read from the other end. -/
theorem SegmentOff.symm {a b : E₃} (h : SegmentOff L a b) : SegmentOff L b a := fun r hr => by
  have := h (1 - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
  rwa [show a + (1 - r) • (b - a) = b + r • (a - b) by module] at this

/-- **A vertex joined to given points off the link by segments off it**, in any open set. -/
theorem exists_mem_segments_poleOff {ι : Type*} [Finite ι] (c : ι → E₃)
    (hc : ∀ j, Lasagna.PoleOff L ∅ (c j)) {O : Set E₃} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ v ∈ O, Lasagna.PoleOff L ∅ v ∧ ∀ j, SegmentOff L (c j) v := by
  let β : Fin n → ℝ → EuclideanSpace ℝ (Fin 4) := fun i t => L i t
  have hβ : ∀ i, ContDiff ℝ ∞ (β i) := fun i =>
    ((contMDiff_coe_sphere (n := 3)).comp (L.contMDiff i)).contDiff
  -- the cone over the link from each point, with the cone from the origin
  let a : Option ι → E₃ := fun j => j.elim 0 c
  let f : Option ι × Fin n → ℝ × ℝ → E₃ := fun z q =>
    a z.1 + q.1 • (Lasagna.poleCoord (β z.2 q.2) - a z.1)
  let s : Option ι × Fin n → Set (ℝ × ℝ) := fun z => {q | β z.2 q.2 3 ≠ -1}
  have : Countable (Option ι × Fin n) := Finite.to_countable
  have hd : Dense (⋃ z, f z '' s z)ᶜ := by
    refine dense_compl_of_dimH_lt_finrank (lt_of_le_of_lt ?_ (Nat.cast_lt.2
      (show 2 < Module.finrank ℝ E₃ by simp)))
    rw [dimH_iUnion]
    refine iSup_le fun z => ?_
    refine (dimH_image_le_of_locally_lipschitzOn fun q hq => ?_).trans
      ((dimH_mono (subset_univ _)).trans_eq
        ((Real.dimH_univ_eq_finrank (ℝ × ℝ)).trans (by simp [Module.finrank_prod])))
    have h : ContDiffAt ℝ 1 (f z) q :=
      contDiffAt_const.add (contDiffAt_fst.smul
        ((((Lasagna.contDiffAt_poleCoord hq).of_le (by simp)).comp q
          (((hβ z.2).of_le (by simp)).contDiffAt.comp q contDiffAt_snd)).sub contDiffAt_const))
    obtain ⟨K, t, ht, hK⟩ := h.exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
  obtain ⟨v, hv, hvO⟩ := hd.exists_mem_open hO hne
  simp only [mem_compl_iff, mem_iUnion, not_exists] at hv
  have key : ∀ (j : Option ι) (r : ℝ), r ≠ 0 →
      Lasagna.PoleOff L ∅ (a j + r • (v - a j)) := fun j r hr => by
    refine ⟨fun i t e => hv (j, i) ⟨(r⁻¹, t), ?_, ?_⟩, notMem_empty _⟩
    · show β i t 3 ≠ -1
      rw [show β i t = (Lasagna.turnedPole (a j + r • (v - a j)) : EuclideanSpace ℝ (Fin 4)) from
        congrArg Subtype.val e]
      exact Lasagna.turnedPole_apply_three_ne _
    · show a j + r⁻¹ • (Lasagna.poleCoord (β i t) - a j) = v
      rw [show β i t = (Lasagna.turnedPole (a j + r • (v - a j)) : EuclideanSpace ℝ (Fin 4)) from
        congrArg Subtype.val e, Lasagna.poleCoord_turnedPole, add_sub_cancel_left,
        inv_smul_smul₀ hr, add_sub_cancel]
  refine ⟨v, hvO, ?_, fun j r hr => ?_⟩
  · simpa [a] using key none 1 one_ne_zero
  · rcases hr.1.eq_or_lt with rfl | h
    · simpa using hc j
    · exact key (some j) r h.ne'

/-- The view from a pole off the link. -/
def poleView (c : {c : E₃ // Lasagna.PoleOff L ∅ c}) : Link (𝓡 3) E₃ n :=
  (Lasagna.exists_view c.2).choose

/-- The chosen view is a view. -/
theorem isView_poleView (c : {c : E₃ // Lasagna.PoleOff L ∅ c}) :
    Lasagna.IsView L c (poleView c) :=
  (Lasagna.exists_view c.2).choose_spec

/-- The family of views along a segment off the link, resting near both ends. -/
theorem exists_segmentViews {a b : E₃} (h : SegmentOff L a b) :
    ∃ (Q : ℝ → Link (𝓡 3) E₃ n), Link.IsLinkFamily Q ∧
      ∀ u, Lasagna.IsView L (a + Real.smoothTransition u • (b - a)) (Q u) :=
  Lasagna.exists_view_family (U := fun _ => L) (fun i => (L.contMDiff i).comp contMDiff_snd)
    (contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const))
    fun u => (h _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩).1

variable (Ψ) in
/-- The value of moving the pole along a segment off the link. -/
def segValue (x y : {c : E₃ // Lasagna.PoleOff L ∅ c}) (h : SegmentOff L (x : E₃) y) :
    Ψ.obj (poleView x) ⟶ Ψ.obj (poleView y) :=
  Ψ.segTo (exists_segmentViews h).choose_spec.1 0 1
    (((exists_segmentViews h).choose_spec.2 0).unique (by simpa using isView_poleView x))
    (((exists_segmentViews h).choose_spec.2 1).unique (by simpa using isView_poleView y))

/-- A segment of one point has the identity as value. -/
theorem segValue_of_eq {x y : {c : E₃ // Lasagna.PoleOff L ∅ c}}
    (h : SegmentOff L (x : E₃) y) (e : x = y) :
    segValue Ψ x y h = eqToHom (congrArg (fun z => Ψ.obj (poleView z)) e) := by
  subst e
  rw [eqToHom_refl]
  exact Ψ.segTo_const _ (fun u => ((exists_segmentViews h).choose_spec.2 u).unique
    (by simpa using isView_poleView x)) 0 1

variable {W : Set E₃}

/-- Two broken lines in a set where loops are forgotten have one value. -/
theorem segValue_comp_eq (hW : ForgetsPoleLoopsIn Ψ L W)
    {x y y' z : {c : E₃ // Lasagna.PoleOff L ∅ c}} (h₁ : SegmentOff L (x : E₃) y)
    (h₂ : SegmentOff L (y : E₃) z) (h₃ : SegmentOff L (x : E₃) y') (h₄ : SegmentOff L (y' : E₃) z)
    (hc : Convex ℝ W) (hx : (x : E₃) ∈ W) (hy : (y : E₃) ∈ W) (hy' : (y' : E₃) ∈ W)
    (hz : (z : E₃) ∈ W) :
    segValue Ψ x y h₁ ≫ segValue Ψ y z h₂ = segValue Ψ x y' h₃ ≫ segValue Ψ y' z h₄ := by
  have hcd : ∀ {a b : E₃}, ContDiff ℝ ∞ fun u => a + Real.smoothTransition u • (b - a) :=
    contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)
  have hm : ∀ {a b : E₃}, a ∈ W → b ∈ W → ∀ u,
      a + Real.smoothTransition u • (b - a) ∈ W := fun ha hb u =>
    hc.add_smul_sub_mem ha hb ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  obtain ⟨Q, hQ, δ, k0, k1, hδ, q0, q1, hv, hr, hval⟩ :=
    exists_views_twoPath (Ψ := Ψ) (exists_segmentViews h₁).choose_spec.1
      (exists_segmentViews h₂).choose_spec.1 hcd hcd (exists_segmentViews h₁).choose_spec.2
      (exists_segmentViews h₂).choose_spec.2 (by simp)
      (M := poleView x) (M' := poleView y) (M'' := poleView z) _ _ _ _
  obtain ⟨Q', hQ', δ', k0', k1', hδ', q0', q1', hv', hr', hval'⟩ :=
    exists_views_twoPath (Ψ := Ψ) (exists_segmentViews h₃).choose_spec.1
      (exists_segmentViews h₄).choose_spec.1 hcd hcd (exists_segmentViews h₃).choose_spec.2
      (exists_segmentViews h₄).choose_spec.2 (by simp)
      (M := poleView x) (M' := poleView y') (M'' := poleView z) _ _ _ _
  unfold segValue
  rw [← hval, ← hval']
  refine segTo_eq_of_loops hW hQ hQ' hδ hδ' hv hv' (fun u => ?_) (fun u => ?_) (by simp [q0, q0'])
    (by simp [q1, q1']) k0 k1 k0' k1'
  · rcases hr u with ⟨r, hr⟩ | ⟨r, hr⟩ <;> rw [← hr]
    exacts [hm hx hy r, hm hy hz r]
  · rcases hr' u with ⟨r, hr⟩ | ⟨r, hr⟩ <;> rw [← hr]
    exacts [hm hx hy' r, hm hy' hz r]

/-- A piece of a path in a set where loops are forgotten has the value of its chord. -/
theorem segTo_eq_segValue (hW : ForgetsPoleLoopsIn Ψ L W) (hc : Convex ℝ W)
    {Q : ℝ → Link (𝓡 3) E₃ n} (hQ : Link.IsLinkFamily Q) {γ : ℝ → E₃} (hγ : ContDiff ℝ ∞ γ)
    (hv : ∀ u, Lasagna.IsView L (γ u) (Q u)) (hmem : ∀ u, γ u ∈ W)
    {x y : {c : E₃ // Lasagna.PoleOff L ∅ c}} (h : SegmentOff L (x : E₃) y)
    (e₀ : γ 0 = x) (e₁ : γ 1 = y) (a : Q 0 = poleView x) (b : Q 1 = poleView y) :
    Ψ.segTo hQ 0 1 a b = segValue Ψ x y h :=
  segTo_eq_of_loops hW hQ (exists_segmentViews h).choose_spec.1 hγ
    (contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)) hv
    (exists_segmentViews h).choose_spec.2 hmem
    (fun u => hc.add_smul_sub_mem (e₀ ▸ hmem 0) (e₁ ▸ hmem 1)
      ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩)
    (by simp [e₀]) (by simp [e₁]) a b _ _

/-- **Loops of poles are forgotten when those near each point are.** -/
theorem forgetsPoleLoops_of_local
    (hloc : ∀ (L : Link (𝓡 3) S₃ n) (a : E₃), ∃ W ∈ 𝓝 a, ForgetsPoleLoopsIn Ψ L W) :
    ForgetsPoleLoops Ψ := by
  intro L γ Q hQ hγ hv hloop M hM hM'
  set c : E₃ := γ 0 with hc0
  let H : ℝ × ℝ → E₃ := fun p => γ p.2 + p.1 • (c - γ p.2)
  have hH : Continuous H :=
    (hγ.continuous.comp continuous_snd).add
      (continuous_fst.smul (continuous_const.sub (hγ.continuous.comp continuous_snd)))
  set I : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 with hI
  have hIc : IsCompact I := isCompact_Icc.prod isCompact_Icc
  choose W hW hWf using hloc L
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (hIc.image hH)
    (c := fun a => interior (W a)) (fun _ => isOpen_interior) fun x _ =>
      mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hW x)⟩
  have hoffγ : ∀ u, Lasagna.PoleOff L ∅ (γ u) := fun u => (hv u).poleOff
  have hopen : IsOpen {x : E₃ | Lasagna.PoleOff L ∅ x} := by
    have hcl : IsClosed (⋃ i, L i '' Icc 0 (2 * Real.pi)) :=
      (isCompact_iUnion fun i => isCompact_Icc.image (L.contMDiff i).continuous).isClosed
    have : {x : E₃ | Lasagna.PoleOff L ∅ x} =
        Lasagna.turnedPole ⁻¹' (⋃ i, L i '' Icc 0 (2 * Real.pi))ᶜ := by
      ext x
      simp only [mem_ofPred_eq, Lasagna.PoleOff, mem_preimage, mem_compl_iff, mem_iUnion,
        mem_image, not_exists, not_and, notMem_empty, not_false_eq_true, and_true]
      refine ⟨fun h i t _ => h i t, fun h i t e => ?_⟩
      obtain ⟨t', ht', e'⟩ := (L.periodic i).exists_mem_Ico₀ Real.two_pi_pos t
      exact h i t' (Ico_subset_Icc_self ht') (e'.symm.trans e)
    rw [this]
    exact hcl.isOpen_compl.preimage
      (Lasagna.contDiff_coe_turnedPole.continuous.subtype_mk fun c => (Lasagna.turnedPole c).2)
  obtain ⟨δ₀, hδ₀, hthick⟩ := (isCompact_Icc.image hγ.continuous).exists_thickening_subset_open
    (s := γ '' Icc 0 1) hopen (by rintro _ ⟨u, -, rfl⟩; exact hoffγ u)
  set ε : ℝ := min δ δ₀ with hε
  have hε0 : 0 < ε := lt_min hδ hδ₀
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuousOn_iff.1
    (hIc.uniformContinuousOn_of_continuous hH.continuousOn) (ε / 8) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
  set w : ℝ := (m : ℝ) + 1 with hw
  have hw0 : 0 < w := by positivity
  let T : ℕ → ℝ := fun j => min ((j : ℝ) / w) 1
  have hT : ∀ j, T j ∈ Icc (0 : ℝ) 1 := fun j =>
    ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hT0 : T 0 = 0 := by simp [T]
  have hTN : ∀ j, m + 1 ≤ j → T j = 1 := fun j hj => by
    refine min_eq_right ((one_le_div hw0).2 ?_)
    rw [hw]; exact_mod_cast hj
  have hTstep : ∀ j, 0 ≤ T (j + 1) - T j ∧ T (j + 1) - T j < η := fun j => by
    have h1 : ((j + 1 : ℕ) : ℝ) / w = (j : ℝ) / w + 1 / w := by push_cast; ring
    have h2 : 0 < 1 / w := by positivity
    simp only [T, h1]
    rcases le_total ((j : ℝ) / w) 1 with h | h
    · rw [min_eq_left h]
      exact ⟨by linarith [le_min (show (j : ℝ) / w ≤ (j : ℝ) / w + 1 / w by linarith) h],
        by linarith [min_le_left ((j : ℝ) / w + 1 / w) 1]⟩
    · rw [min_eq_right h, min_eq_right (by linarith)]
      exact ⟨by simp, by simpa using hη⟩
  let P : ℕ → ℕ → E₃ := fun j k => H (T j, T k)
  have hnear : ∀ {p q : ℝ × ℝ}, p ∈ I → q ∈ I → |p.1 - q.1| < η → |p.2 - q.2| < η →
      dist (H p) (H q) < ε / 8 := fun {p q} hp hq h1 h2 => huc p hp q hq (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt h1 h2)
  have hTI : ∀ j k, (T j, T k) ∈ I := fun j k => ⟨hT j, hT k⟩
  have hdiff : ∀ j (d : ℕ), d ≤ 1 → |T (j + d) - T j| < η := fun j d hd => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hd with rfl | rfl
    · simpa using hη
    · rw [abs_of_nonneg (hTstep j).1]; exact (hTstep j).2
  -- vertices
  let cc : {c : E₃ // Lasagna.PoleOff L ∅ c} := ⟨c, hoffγ 0⟩
  have hpick : ∀ (x : E₃) (a b : {c : E₃ // Lasagna.PoleOff L ∅ c}),
      ∃ v : {c : E₃ // Lasagna.PoleOff L ∅ c}, dist (v : E₃) x < ε / 8 ∧
        SegmentOff L (a : E₃) v ∧ SegmentOff L (b : E₃) v ∧ SegmentOff L c v := fun x a b => by
    obtain ⟨v, hvx, hvo, hvs⟩ := exists_mem_segments_poleOff (L := L)
      (fun j : Fin 3 => ![(a : E₃), (b : E₃), c] j)
      (fun j => by fin_cases j; exacts [a.2, b.2, hoffγ 0]) isOpen_ball
      (nonempty_ball.2 (show 0 < ε / 8 by positivity) : (ball x (ε / 8)).Nonempty)
    exact ⟨⟨v, hvo⟩, hvx, hvs 0, hvs 1, hvs 2⟩
  choose pick hpickd hpicka hpickb hpickc using hpick
  let row0 : ℕ → {c : E₃ // Lasagna.PoleOff L ∅ c} := fun k => ⟨γ (T k), hoffγ _⟩
  let next : ℕ → (ℕ → {c : E₃ // Lasagna.PoleOff L ∅ c}) → ℕ →
      {c : E₃ // Lasagna.PoleOff L ∅ c} := fun j prev k =>
    Nat.rec (motive := fun _ => {c : E₃ // Lasagna.PoleOff L ∅ c}) cc
      (fun k left => if m + 1 ≤ j + 1 ∨ m + 1 ≤ k + 1 then cc
        else pick (P (j + 1) (k + 1)) left (prev (k + 1))) k
  let v : ℕ → ℕ → {c : E₃ // Lasagna.PoleOff L ∅ c} := fun j =>
    Nat.rec (motive := fun _ => ℕ → {c : E₃ // Lasagna.PoleOff L ∅ c}) row0 next j
  have hv0 : ∀ j, v j 0 = cc := fun j => by
    cases j with
    | zero => exact Subtype.ext (show γ (T 0) = c by rw [hT0])
    | succ j => rfl
  have hvlast : ∀ j k, m + 1 ≤ k → v j k = cc := fun j k hk => by
    cases j with
    | zero => exact Subtype.ext (show γ (T k) = c by rw [hTN k hk, ← hloop])
    | succ j =>
      cases k with
      | zero => omega
      | succ k => exact if_pos (Or.inr hk)
  have hvtop : ∀ j k, m + 1 ≤ j → v j k = cc := fun j k hj => by
    cases j with
    | zero => omega
    | succ j =>
      cases k with
      | zero => rfl
      | succ k => exact if_pos (Or.inl hj)
  have hvpick : ∀ j k, ¬ (m + 1 ≤ j + 1 ∨ m + 1 ≤ k + 1) →
      v (j + 1) (k + 1) = pick (P (j + 1) (k + 1)) (v (j + 1) k) (v j (k + 1)) := fun j k h =>
    if_neg h
  have hPc : ∀ j k, (k = 0 ∨ m + 1 ≤ j ∨ m + 1 ≤ k) → P j k = c := fun j k h => by
    rcases h with rfl | h | h
    · simp [P, H, hT0, hc0]
    · simp [P, H, hTN j h]
    · simp [P, H, hTN k h, ← hloop, hc0]
  have hvP : ∀ j k, dist (v j k : E₃) (P j k) < ε / 8 := fun j k => by
    by_cases h : k = 0 ∨ m + 1 ≤ j ∨ m + 1 ≤ k
    · have : v j k = cc := by
        rcases h with rfl | h | h
        exacts [hv0 j, hvtop j k h, hvlast j k h]
      rw [this, hPc j k h, dist_self]
      positivity
    · push Not at h
      cases j with
      | zero =>
        show dist (γ (T k)) (H (T 0, T k)) < _
        simp [H, hT0, hε0]
      | succ j =>
        cases k with
        | zero => simp at h
        | succ k =>
          rw [hvpick j k (by omega)]
          exact hpickd _ _ _
  have hconst : ∀ x : {c : E₃ // Lasagna.PoleOff L ∅ c}, SegmentOff L (x : E₃) x := fun x r _ => by
    simpa using x.2
  have hrow : ∀ k, SegmentOff L (v 0 k : E₃) (v 0 (k + 1)) := fun k r hr => by
    refine hthick (Metric.mem_thickening_iff.2 ⟨γ (T k), mem_image_of_mem γ (hT k), ?_⟩)
    have h := hnear (hTI 0 (k + 1)) (hTI 0 k) (by simpa using hη) (hdiff k 1 le_rfl)
    simp only [H, hT0, zero_smul, add_zero] at h
    show dist (γ (T k) + r • (γ (T (k + 1)) - γ (T k))) (γ (T k)) < δ₀
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1,
      ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg hr.2).trans_lt
      (h.trans_le (by linarith [min_le_right δ δ₀]))
  have sh : ∀ j k, SegmentOff L (v j k : E₃) (v j (k + 1)) := fun j k => by
    cases j with
    | zero => exact hrow k
    | succ j =>
      by_cases h : m + 1 ≤ j + 1 ∨ m + 1 ≤ k + 1
      · rw [show v (j + 1) (k + 1) = cc from if_pos h]
        cases k with
        | zero => exact hconst cc
        | succ k =>
          by_cases h' : m + 1 ≤ j + 1 ∨ m + 1 ≤ k + 1
          · rw [show v (j + 1) (k + 1) = cc from if_pos h']
            exact hconst cc
          · rw [hvpick j k h']
            exact (hpickc _ _ _).symm
      · rw [hvpick j k h]
        exact hpicka _ _ _
  have sv : ∀ j k : ℕ, SegmentOff L (v j k).1 (v (j + 1) k).1 := fun j k => by
    cases k with
    | zero => rw [hv0 j]; exact hconst cc
    | succ k =>
      by_cases h : m + 1 ≤ j + 1 ∨ m + 1 ≤ k + 1
      · rw [show v (j + 1) (k + 1) = cc from if_pos h]
        cases j with
        | zero =>
          rw [hvlast 0 (k + 1) (by omega)]
          exact hconst cc
        | succ j =>
          by_cases h' : m + 1 ≤ j + 1 ∨ m + 1 ≤ k + 1
          · rw [show v (j + 1) (k + 1) = cc from if_pos h']
            exact hconst cc
          · rw [hvpick j k h']
            exact (hpickc _ _ _).symm
      · rw [hvpick j k h]
        exact hpickb _ _ _
  have hcellW : ∀ j k, ∃ a, ball (P j k) ε ⊆ W a := fun j k => by
    obtain ⟨a, ha⟩ := hball (P j k) (mem_image_of_mem H (hTI j k))
    exact ⟨a, (ball_subset_ball (min_le_left _ _)).trans (ha.trans interior_subset)⟩
  choose A hA using hcellW
  have hmono : ∀ j k, ForgetsPoleLoopsIn Ψ L (ball (P j k) ε) := fun j k γ' Q' hQ' d hv' e hm =>
    hWf (A j k) γ' Q' hQ' d hv' e fun u => hA j k (hm u)
  have hin : ∀ j k d d', d ≤ 1 → d' ≤ 1 → (v (j + d) (k + d') : E₃) ∈ ball (P j k) ε :=
    fun j k d d' hd hd' => by
      have h1 := hvP (j + d) (k + d')
      have h2 : dist (P (j + d) (k + d')) (P j k) < ε / 8 :=
        hnear (hTI _ _) (hTI _ _) (hdiff j d hd) (hdiff k d' hd')
      rw [mem_ball]
      linarith [dist_triangle (v (j + d) (k + d') : E₃) (P (j + d) (k + d')) (P j k)]
  let hh : ∀ j k, Ψ.obj (poleView (v j k)) ⟶ Ψ.obj (poleView (v j (k + 1))) := fun j k =>
    segValue Ψ _ _ (sh j k)
  let vv : ∀ j k, Ψ.obj (poleView (v j k)) ⟶ Ψ.obj (poleView (v (j + 1) k)) := fun j k =>
    segValue Ψ _ _ (sv j k)
  have square : ∀ j k, vv j k ≫ hh (j + 1) k = hh j k ≫ vv j (k + 1) := fun j k =>
    segValue_comp_eq (hmono j k) (sv j k) (sh (j + 1) k) (sh j k) (sv j (k + 1))
      (convex_ball _ _) (hin j k 0 0 (by omega) (by omega)) (hin j k 1 0 (by omega) (by omega))
      (hin j k 0 1 (by omega) (by omega)) (hin j k 1 1 (by omega) (by omega))
  let R : ∀ j k, Ψ.obj (poleView (v j 0)) ⟶ Ψ.obj (poleView (v j k)) := fun j k =>
    Nat.rec (motive := fun k => Ψ.obj (poleView (v j 0)) ⟶ Ψ.obj (poleView (v j k)))
      (𝟙 _) (fun k r => r ≫ hh j k) k
  have eobj : ∀ {x y : {c : E₃ // Lasagna.PoleOff L ∅ c}}, x = y →
      Ψ.obj (poleView x) = Ψ.obj (poleView y) := fun h => by rw [h]
  have rows : ∀ j k, vv j 0 ≫ R (j + 1) k = R j k ≫ vv j k := by
    intro j k
    induction k with
    | zero =>
      show _ ≫ 𝟙 (Ψ.obj (poleView (v (j + 1) 0))) = 𝟙 (Ψ.obj (poleView (v j 0))) ≫ _
      rw [Category.comp_id, Category.id_comp]
    | succ k ih =>
      calc vv j 0 ≫ R (j + 1) k ≫ hh (j + 1) k
          = (vv j 0 ≫ R (j + 1) k) ≫ hh (j + 1) k := (Category.assoc _ _ _).symm
        _ = (R j k ≫ vv j k) ≫ hh (j + 1) k := by rw [ih]
        _ = R j k ≫ (hh j k ≫ vv j (k + 1)) := by rw [Category.assoc, square]
        _ = (R j k ≫ hh j k) ≫ vv j (k + 1) := (Category.assoc _ _ _).symm
  have hends : ∀ j, v j 0 = v j (m + 1) := fun j => (hv0 j).trans (hvlast j _ le_rfl).symm
  have last : ∀ k, R (m + 1) k =
      eqToHom (eobj ((hvtop _ 0 le_rfl).trans (hvtop _ k le_rfl).symm)) := by
    intro k
    induction k with
    | zero => rw [eqToHom_refl]; rfl
    | succ k ih =>
      show R (m + 1) k ≫ hh (m + 1) k = _
      rw [ih, show hh (m + 1) k = eqToHom (eobj ((hvtop _ k le_rfl).trans
        (hvtop _ (k + 1) le_rfl).symm)) from
          segValue_of_eq _ ((hvtop _ k le_rfl).trans (hvtop _ (k + 1) le_rfl).symm), eqToHom_trans]
  have back : ∀ d, d ≤ m + 1 → R (m + 1 - d) (m + 1) = eqToHom (eobj (hends (m + 1 - d))) := by
    intro d
    induction d with
    | zero => exact fun _ => last (m + 1)
    | succ d ih =>
      intro hd
      obtain ⟨j, hj⟩ : ∃ j, j = m + 1 - (d + 1) := ⟨_, rfl⟩
      rw [← hj]
      have e := rows j (m + 1)
      rw [show vv j 0 = eqToHom (eobj ((hv0 j).trans (hv0 (j + 1)).symm)) from
          segValue_of_eq _ ((hv0 j).trans (hv0 (j + 1)).symm),
        show vv j (m + 1) = eqToHom (eobj ((hvlast j _ le_rfl).trans
          (hvlast (j + 1) _ le_rfl).symm)) from
          segValue_of_eq _ ((hvlast j _ le_rfl).trans (hvlast (j + 1) _ le_rfl).symm)] at e
      have hstep := ih (by omega)
      rw [show m + 1 - d = j + 1 by omega] at hstep
      rw [hstep, eqToHom_trans] at e
      rw [← cancel_mono (eqToHom (eobj ((hvlast j _ le_rfl).trans
          (hvlast (j + 1) _ le_rfl).symm))), ← e, eqToHom_trans]
  -- the loop along the first row
  have hQv : ∀ k, Q (T k) = poleView (v 0 k) := fun k => (hv _).unique (isView_poleView (v 0 k))
  have first : ∀ k, Ψ.segTo hQ (T 0) (T k) (hQv 0) (hQv k) = R 0 k := by
    intro k
    induction k with
    | zero =>
      show _ = 𝟙 (Ψ.obj (poleView (v 0 0)))
      exact Ψ.segTo_self hQ (hQv 0)
    | succ k ih =>
      show _ = R 0 k ≫ hh 0 k
      rw [← Ψ.segTo_comp hQ (hQv 0) (hQv k) (hQv (k + 1)), ih]
      congr 1
      let φ : ℝ → ℝ := fun s => T k + Real.smoothTransition s * (T (k + 1) - T k)
      have hφ : ContDiff ℝ ∞ φ :=
        contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
      have φ0 : φ 0 = T k := by simp [φ]
      have φ1 : φ 1 = T (k + 1) := by simp [φ]
      rw [← segTo_reparam (Ψ := Ψ) hQ (hQ.comp hφ) hφ (fun _ => rfl) φ0 φ1 (hQv k) (hQv (k + 1))
        ((congrArg Q φ0).trans (hQv k)) ((congrArg Q φ1).trans (hQv (k + 1)))]
      refine segTo_eq_segValue (hmono 0 k) (convex_ball _ _) _ (hγ.comp hφ) (fun s => hv (φ s))
        (fun s => ?_) _ (show γ (φ 0) = _ from congrArg γ φ0)
        (show γ (φ 1) = _ from congrArg γ φ1) _ _
      have hs : φ s ∈ Icc (0 : ℝ) 1 := by
        constructor <;> simp only [φ] <;>
          nlinarith [(hT k).1, (hT (k + 1)).2, (hTstep k).1, Real.smoothTransition.nonneg s,
            Real.smoothTransition.le_one s]
      have hclose : |φ s - T k| < η := by
        simp only [φ, add_sub_cancel_left]
        rw [abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg s) (hTstep k).1)]
        exact (mul_le_of_le_one_left (hTstep k).1 (Real.smoothTransition.le_one s)).trans_lt
          (hTstep k).2
      have h := hnear (show ((T 0, φ s) : ℝ × ℝ) ∈ I from ⟨hT 0, hs⟩) (hTI 0 k)
        (by simpa using hη) hclose
      rw [mem_ball]
      show dist (γ (φ s)) (P 0 k) < ε
      calc dist (γ (φ s)) (P 0 k) = dist (H (T 0, φ s)) (H (T 0, T k)) := by simp [P, H, hT0]
        _ < ε := h.trans_le (by linarith)
  have hzero := back (m + 1) le_rfl
  rw [Nat.sub_self] at hzero
  have main := (first (m + 1)).trans hzero
  have names : ∀ (x y : ℝ), x = 0 → y = 1 → ∀ (X Y : Link (𝓡 3) E₃ n) (hXY : X = Y)
      (p : Q x = X) (q : Q y = Y), Ψ.segTo hQ x y p q = eqToHom (congrArg Ψ.obj hXY) →
        Ψ.segTo hQ 0 1 hM hM' = 𝟙 _ := by
    rintro _ _ rfl rfl X Y rfl p q h
    obtain rfl : X = M := p.symm.trans hM
    simpa using h
  exact names _ _ hT0 (hTN _ le_rfl) _ _ (congrArg poleView (hends 0)) _ _ main

end FloerLinks.Ball

end
