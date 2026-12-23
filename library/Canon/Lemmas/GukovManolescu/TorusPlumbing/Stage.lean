import Canon.GukovManolescu.PlumbedKnot
import Canon.Lemmas.GukovManolescu.AttachChain
import Canon.Lemmas.GukovManolescu.TorusPlumbing.SurgeryMoves
import Canon.Lemmas.GukovManolescu.TorusPlumbing.SurgerySplit
import Canon.Lemmas.Knot.LinkingDeterminant
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.MeridianPair
import Canon.Lemmas.Knot.TubeFraming
import Canon.Lemmas.Knot.TubeTransfer
import Canon.WRT.LinkTrace

/-!
# Growing a chain of meridians

The components of a link are numbered so that each one after the first is the meridian of an
earlier one; component `1` is a knot that is only carried along.  A rational coefficient `-b / β`
on a component unrolls, one slam-dunk at a time, into a chain of meridians with integer weights at
most `-2` whose continued fraction it is.

## Main definitions

* `Plumbing.IsMeridianTree`, `Plumbing.IsStage`.

## Main results

* `Plumbing.IsMeridianTree.sphereLinkingNumber_eq`: the linking numbers are the edges of the tree.
* `Plumbing.IsStage.exists_chain`: the unrolling.

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff
open Metric Knot

noncomputable section

namespace Plumbing

/-- The numbers from `0` to `n + 1` without `1`. -/
def skipOne (n : ℕ) : Fin (n + 1) ↪ Fin (n + 2) where
  toFun i := ⟨if i.val = 0 then 0 else i.val + 1, by split <;> omega⟩
  inj' i j h := by
    simp only [Fin.mk.injEq] at h
    exact Fin.ext (by split at h <;> split at h <;> omega)

/-- The values of the numbering that skips one. -/
theorem skipOne_val (n : ℕ) (i : Fin (n + 1)) :
    (skipOne n i).val = if i.val = 0 then 0 else i.val + 1 := rfl

/-- The numbering never takes the value one. -/
theorem skipOne_ne_one (n : ℕ) (i : Fin (n + 1)) : (skipOne n i).val ≠ 1 := by
  rw [skipOne_val]; split <;> omega

/-- Every other number is reached. -/
theorem exists_skipOne_eq (n : ℕ) (j : Fin (n + 2)) (hj : j.val ≠ 1) :
    ∃ i, skipOne n i = j :=
  ⟨⟨if j.val = 0 then 0 else j.val - 1, by split <;> omega⟩, Fin.ext (by
    rw [skipOne_val]; simp only; split_ifs <;> omega)⟩

/-- The numbering commutes with adding a last component. -/
theorem skipOne_castSucc (n : ℕ) (i : Fin (n + 1)) :
    skipOne (n + 1) i.castSucc = (skipOne n i).castSucc :=
  Fin.ext (by simp [skipOne_val])

/-- The last component keeps the last number. -/
theorem skipOne_last (n : ℕ) : skipOne (n + 1) (Fin.last (n + 1)) = Fin.last (n + 2) :=
  Fin.ext (by simp [skipOne_val])

/-- Each component after the first is the counterclockwise meridian of the component `par i` in a
tube of the earlier components. -/
def IsMeridianTree {m : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (par : ℕ → ℕ) : Prop :=
  ∀ i : Fin m, i.val ≠ 0 → ∃ (h : par i < i.val)
    (U : Tube (L.sublink (Fin.castLEEmb i.isLt.le))),
    U.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∀ t : ℝ, L i t = U ⟨par i, h⟩ (0, Complex.exp (t * Complex.I))

/-- The linking numbers of a tree of meridians. -/
theorem IsMeridianTree.sphereLinkingNumber_eq {m : ℕ}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {par : ℕ → ℕ}
    (h : IsMeridianTree L par) {a b : Fin m} (hab : a.val < b.val) :
    L.sphereLinkingNumber a b = if par b = a.val then 1 else 0 := by
  obtain ⟨hp, U, hU, hL⟩ := h b (by omega)
  split_ifs with he
  · let f : Fin 2 ↪ Fin m := ⟨![a, b], fun x y => by
      revert x y
      simp [Fin.forall_fin_two, Fin.ne_of_val_ne hab.ne, Fin.ne_of_val_ne hab.ne']⟩
    have e : L.sublink f = U.meridianPair ⟨par b, hp⟩ := by
      refine Link.ext fun x t => ?_
      revert x
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · rw [Tube.meridianPair_zero]
        exact congrArg (fun c : Fin m => L c t) (Fin.ext he.symm)
      · rw [Tube.meridianPair_one]
        exact hL t
    have h1 := (Tube.preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair U).1 hU
      ⟨par b, hp⟩
    rwa [← e, Link.sphereLinkingNumber_sublink] at h1
  · refine Link.sphereLinkingNumber_eq_zero_of_disc L a b
      (d := fun w => U ⟨par b, hp⟩ (0, w))
      ((U.contMDiff_self _).comp (contDiff_const.prodMk contDiff_id).contMDiff)
      (fun t => (hL t).symm) fun w _ ⟨s, hs⟩ => he ?_
    have e : U ⟨a.val, hab⟩ (s, 0) = U ⟨par b, hp⟩ (0, w) :=
      (U.core ⟨a.val, hab⟩ s).trans hs
    exact (congrArg Fin.val (U.injective e).1).symm

/-- A link with a tube, the parents, weights and coefficients of its components, and a map of the
sphere that is a surgery map on all components but `1`. -/
structure IsStage {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 2)}
    (T : Tube L) (par : ℕ → ℕ) (w p q : ℕ → ℤ)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Prop where
  /-- The link is a tree of meridians. -/
  tree : IsMeridianTree L par
  /-- No component hangs on component `1`. -/
  par_ne_one : ∀ i : Fin (n + 2), par i ≠ 1
  /-- The tube preserves orientation. -/
  orient : T.PreservesOrientation (Manifold.sphereOrientation 3)
  /-- The parallels have the weights as linking numbers. -/
  framing : ∀ i : Fin (n + 2), i.val ≠ 1 → (T.corePair i).sphereLinkingNumber 0 1 = w i
  /-- The map is the surgery. -/
  surgery : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (T.sublink (skipOne n))
    (fun i => p (skipOne n i).val) (fun i => q (skipOne n i).val)
    (Manifold.sphereOrientation 3) g

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 2)} {T : Tube L}
  {par : ℕ → ℕ} {w p q : ℕ → ℤ}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- Updating a function commutes with the numbering. -/
theorem update_comp_skipOne {α : Type*} (f : ℕ → α) {i₀ : Fin (n + 1)} (x : α) :
    (fun i => Function.update f (skipOne n i₀).val x (skipOne n i).val) =
      Function.update (fun i => f (skipOne n i).val) i₀ x := by
  funext i
  rcases eq_or_ne i i₀ with rfl | h
  · simp
  · rw [Function.update_of_ne h, Function.update_of_ne]
    exact fun e => h ((skipOne n).injective (Fin.ext e))

/-- The opposite pair is the same coefficient. -/
theorem IsStage.neg_coefficient (h : IsStage T par w p q g) (j : Fin (n + 2)) (hj : j.val ≠ 1) :
    IsStage T par w (Function.update p j.val (-p j.val)) (Function.update q j.val (-q j.val))
      g := by
  obtain ⟨i₀, rfl⟩ := exists_skipOne_eq n j hj
  refine ⟨h.tree, h.par_ne_one, h.orient, h.framing, ?_⟩
  rw [update_comp_skipOne, update_comp_skipOne]
  exact h.surgery.neg_coefficient i₀

/-- An integer coefficient becomes the weight: the tube is twisted. -/
theorem IsStage.exists_twist (h : IsStage T par w p q g) (j : Fin (n + 2)) (hj : j.val ≠ 1)
    (hq : q j.val = 1) : ∃ T' : Tube L,
    IsStage T' par (Function.update w j.val (w j.val + p j.val)) (Function.update p j.val 0) q
      g := by
  refine ⟨T.twist (Pi.single j (p j.val)), h.tree, h.par_ne_one,
    fun i => (Tube.twist_preserves_iff _).2 (h.orient i), fun i hi => ?_, ?_⟩
  · rw [Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation h.orient, h.framing i hi]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · rw [Pi.single_eq_of_ne hij, Function.update_of_ne (Fin.val_ne_iff.2 hij), add_zero]
  · have e := h.surgery.twist fun i => Pi.single (M := fun _ => ℤ) j (p j.val) (skipOne n i)
    have hp : (fun i => Function.update p j.val 0 (skipOne n i).val) = fun i =>
        p (skipOne n i).val -
          Pi.single (M := fun _ => ℤ) j (p j.val) (skipOne n i) * q (skipOne n i).val := by
      funext i
      rcases eq_or_ne (skipOne n i) j with hij | hij
      · rw [hij]; simp [hq]
      · rw [Pi.single_eq_of_ne hij, Function.update_of_ne (Fin.val_ne_iff.2 hij)]
        ring
    rw [hp]
    exact e

/-- **One slam-dunk.** -/
theorem IsStage.exists_split (h : IsStage T par w p q g) (j : Fin (n + 2)) (hj : j.val ≠ 1)
    (k : ℤ) :
    ∃ (L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1 + 2)) (T' : Tube L')
      (g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsStage T' (Function.update par (n + 2) j.val)
        (Function.update (Function.update w j.val (w j.val + k)) (n + 2) 0)
        (Function.update (Function.update p j.val 0) (n + 2) (q j.val))
        (Function.update (Function.update q j.val 1) (n + 2) (k * q j.val - p j.val)) g' ∧
      (∀ (i : ℕ) (hi : i < n + 2) (t : ℝ),
        L' ⟨i, by omega⟩ t = L ⟨i, hi⟩ t) ∧
      g' '' Set.range (L 1) = g '' Set.range (L 1) := by
  obtain ⟨i₀, rfl⟩ := exists_skipOne_eq n j hj
  obtain ⟨g', hg', hgo⟩ := h.surgery.exists_split i₀ k
  set j := skipOne n i₀
  have hlast : ∀ i : Fin (n + 2), (i.castSucc : Fin (n + 3)).val ≠ n + 2 := fun i => by
    simp; omega
  refine ⟨T.withMeridianLink j, T.splitTube j k h.orient, g', ⟨?_, ?_, ?_, ?_, ?_⟩,
    fun i hi t => T.withMeridianLink_castSucc j ⟨i, hi⟩ t, ?_⟩
  · intro i hi
    induction i using Fin.lastCases with
    | last =>
      refine ⟨by simp [Function.update_self], T.copy _ (fun a t => ?_), ?_, fun t => ?_⟩
      · exact (T.withMeridianLink_castSucc j a t)
      · exact h.orient
      · rw [T.withMeridianLink_last]
        refine congrArg (fun c => T c (0, Complex.exp (t * Complex.I))) (Fin.ext ?_)
        simp [Function.update_self]
    | cast a =>
      obtain ⟨hp, U, hU, hL⟩ := h.tree a (by simpa using hi)
      have hpar : Function.update par (n + 2) j.val (a.castSucc : Fin (n + 3)).val = par a := by
        rw [Function.update_of_ne (hlast a)]; rfl
      refine ⟨hpar ▸ hp, U.copy _ (fun c t => ?_), hU, fun t => ?_⟩
      · exact T.withMeridianLink_castSucc j ⟨c.val, by omega⟩ t
      · rw [T.withMeridianLink_castSucc, hL]
        exact congrArg (fun c => U c (0, Complex.exp (t * Complex.I))) (Fin.ext hpar.symm)
  · intro i
    induction i using Fin.lastCases with
    | last => simpa [Function.update_self] using hj
    | cast a => rw [Function.update_of_ne (hlast a)]; exact h.par_ne_one a
  · exact T.preservesOrientation_splitTube j k h.orient
  · intro i hi
    induction i using Fin.lastCases with
    | last =>
      rw [show (Fin.last (n + 2)).val = n + 2 from rfl, Function.update_self]
      rw [Link.sphereLinkingNumber_symm]
      refine Link.sphereLinkingNumber_eq_zero_of_disc _ 1 0 (d := fun z => T j (0, z))
        ((T.contMDiff_self j).comp (contDiff_const.prodMk contDiff_id).contMDiff)
        (fun t => ?_) fun z hz ⟨s, hs⟩ => ?_
      · change T j _ = T.splitTube j k h.orient (Fin.last (n + 2)) (t, ((0 : ℕ) : ℂ))
        rw [T.splitTube_last, Nat.cast_zero, T.meridianTubeMap_zero]
      · change T.splitTube j k h.orient (Fin.last (n + 2)) (s, ((1 : ℕ) : ℂ)) = _ at hs
        rw [T.splitTube_last, Nat.cast_one, Tube.meridianTubeMap, Tube.puncture_apply] at hs
        have e := congrArg norm (T.injective hs).2.1
        obtain ⟨c, hc, hc'⟩ : ∃ c : ℝ, 0 < c ∧ quarterShrink (1 : ℂ) = (c : ℂ) :=
          ⟨(√(1 + 16 * Complex.normSq 1))⁻¹, by rw [map_one]; positivity, by
            simp [quarterShrink, radialShrink, Complex.real_smul]⟩
        rw [map_one, hc', ← Complex.ofReal_one, ← Complex.ofReal_add,
          ← Complex.ofReal_log (by linarith : (0 : ℝ) ≤ 1 + c), Complex.ofReal_re,
          Complex.norm_exp] at e
        simp [Real.exp_log (by linarith : (0 : ℝ) < 1 + c)] at e
        have := mem_closedBall_zero_iff.1 hz
        linarith
    | cast a =>
      rw [Function.update_of_ne (hlast a)]
      have e : (T.splitTube j k h.orient).corePair a.castSucc = (T.splitBase j k).corePair a :=
        Link.ext fun x t => T.splitTube_castSucc j k h.orient a _
      have ha : a.val ≠ 1 := by simpa using hi
      rw [e, Tube.splitBase, Tube.sphereLinkingNumber_corePair_squash,
        Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation h.orient, h.framing a ha]
      rcases eq_or_ne a j with rfl | haj
      · simp
      · rw [Pi.single_eq_of_ne haj]
        simp [Function.update_of_ne (Fin.val_ne_iff.2 haj)]
  · refine cast ?_ (hg' _ ((T.splitTube j k h.orient).sublink (skipOne (n + 1))) (fun a x => ?_)
      (fun x => ?_) fun i => T.preservesOrientation_splitTube j k h.orient _)
    · congr 1
      · funext i
        induction i using Fin.lastCases with
        | last => rw [Fin.snoc_last, skipOne_last]; simp
        | cast a =>
          rw [Fin.snoc_castSucc, skipOne_castSucc, Function.update_of_ne (hlast _)]
          exact (congrFun (update_comp_skipOne p 0) a).symm
      · funext i
        induction i using Fin.lastCases with
        | last => rw [Fin.snoc_last, skipOne_last]; simp [j]
        | cast a =>
          rw [Fin.snoc_castSucc, skipOne_castSucc, Function.update_of_ne (hlast _)]
          exact (congrFun (update_comp_skipOne q 1) a).symm
    · change T.splitTube j k h.orient (skipOne (n + 1) a.castSucc) x = _
      rw [skipOne_castSucc, T.splitTube_castSucc]
      obtain ⟨t, z⟩ := x
      rcases eq_or_ne a i₀ with rfl | ha
      · rw [Tube.splitBase_self]
        exact ((T.sublink (skipOne n)).splitBase_self a k t z).symm
      · rw [Tube.splitBase_of_ne T j k fun e => ha ((skipOne n).injective e)]
        exact ((T.sublink (skipOne n)).splitBase_of_ne i₀ k ha _).symm
    · change T.splitTube j k h.orient (skipOne (n + 1) (Fin.last (n + 1))) x = _
      rw [skipOne_last, T.splitTube_last]
      rfl
  · refine Set.image_congr fun x hx => hgo x fun z hz => ?_
    obtain ⟨s, rfl⟩ := hx
    have e : T j z = T 1 (s, 0) := by rw [T.core]; exact hz
    exact hj (congrArg Fin.val (T.injective e).1)

/-- **Unrolling a rational coefficient.**  The coefficient `-b / β` on the component `j`, with
parallel of linking number zero, becomes a chain of meridians. -/
theorem IsStage.exists_chain {β : ℕ} : ∀ {b : ℕ}, 0 < β → β < b → Nat.Coprime β b →
    ∀ {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 2)} {T : Tube L}
      {par : ℕ → ℕ} {w p q : ℕ → ℤ}
      {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1},
      IsStage T par w p q g → ∀ (j : Fin (n + 2)), j.val ≠ 1 → w j.val = 0 →
      p j.val = b → q j.val = -(β : ℤ) →
      ∃ (l : ℕ) (k : Fin (l + 1) → ℤ),
        (∀ i, k i ≤ -2) ∧ chainFraction (List.ofFn k) = -((b : ℚ) / β) ∧
        ∃ (m : ℕ) (_ : m = n + l)
          (L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 2)) (T' : Tube L')
          (par' : ℕ → ℕ) (w' p' q' : ℕ → ℤ)
          (g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
          IsStage T' par' w' p' q' g' ∧
          (∀ (i : ℕ) (hi : i < n + 2) (t : ℝ), L' ⟨i, by omega⟩ t = L ⟨i, hi⟩ t) ∧
          g' '' Set.range (L 1) = g '' Set.range (L 1) ∧
          (∀ i < n + 2, par' i = par i) ∧
          (∀ i < n + 2, i ≠ j.val → w' i = w i ∧ p' i = p i ∧ q' i = q i) ∧
          (w' j.val = k 0 ∧ p' j.val = 0 ∧ q' j.val = 1) ∧
          ∀ i : Fin l, par' (n + 2 + i) = (if i.val = 0 then j.val else n + 1 + i) ∧
            w' (n + 2 + i) = k i.succ ∧ p' (n + 2 + i) = 0 ∧ q' (n + 2 + i) = 1 := by
  induction β using Nat.strong_induction_on with
  | _ β ih =>
    intro b hβ hβb hcop n L T par w p q g h j hj hw hp hq
    have hn : ∀ i < n + 2, i ≠ n + 2 := fun i hi => hi.ne
    rcases Nat.eq_or_lt_of_le hβ with h1 | h2
    · obtain rfl : β = 1 := h1.symm
      have h' := h.neg_coefficient j hj
      obtain ⟨T', hT'⟩ := h'.exists_twist j hj (by simp [hq])
      refine ⟨0, fun _ => -(b : ℤ), fun _ => by change -(b : ℤ) ≤ -2; omega,
        by simp [chainFraction, chainPair], n, rfl, L, T', _, _, _, _, g,
        hT', fun i hi t => rfl, rfl, fun i _ => rfl, fun i _ hi => ?_, ?_, fun i => i.elim0⟩
      · simp [Function.update_of_ne hi]
      · simp [hw, hp, hq]
    · obtain ⟨c, hc⟩ : ∃ c, c = (b + β - 1) / β := ⟨_, rfl⟩
      have hmod := Nat.div_add_mod (b + β - 1) β
      rw [← hc] at hmod
      have hlt := Nat.mod_lt (b + β - 1) hβ
      have hne : b ≠ β * c := fun e => by
        have h1 : Nat.gcd β b = β := by rw [e]; exact Nat.gcd_mul_right_right c β
        rw [hcop] at h1
        omega
      have hb1 : b < β * c := lt_of_le_of_ne (by omega) hne
      have hb2 : β * c < b + β := by omega
      have hc2 : 2 ≤ c := by
        by_contra hc
        interval_cases c <;> omega
      obtain ⟨β', hβ'⟩ : ∃ β', β * c = b + β' := Nat.exists_eq_add_of_le hb1.le
      have hcop' : Nat.Coprime β' β := by
        have : Nat.gcd β' β ∣ b := by
          have h3 : Nat.gcd β' β ∣ β * c := (Nat.gcd_dvd_right _ _).mul_right c
          rw [hβ'] at h3
          exact (Nat.dvd_add_left (Nat.gcd_dvd_left _ _)).1 h3
        exact Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd (Nat.gcd_dvd_right _ _) this)
      obtain ⟨L₁, T₁, g₁, h₁, hL₁, hg₁⟩ := h.exists_split j hj (-(c : ℤ))
      have hjn : j.val ≠ n + 2 := hn _ j.isLt
      have h₂ := h₁.neg_coefficient ⟨n + 2, by omega⟩ (by simp)
      obtain ⟨l, k, hk, hk', m, hm, L', T', par', w', p', q', g', h', hL', hg', hpar, hold, hhead,
          hnew⟩ :=
        ih β' (by omega) (b := β) (by omega) (by omega) hcop' h₂ ⟨n + 2, by omega⟩ (by simp)
          (by simp) (by simp [hq]) (by
            simp only [Function.update_self]
            rw [hp, hq]
            have : (β : ℤ) * c = b + β' := by exact_mod_cast hβ'
            linarith)
      refine ⟨l + 1, Fin.cons (-(c : ℤ)) k, Fin.cases (by simp; omega) (by simpa using hk), ?_, ?_⟩
      · have hk0 : chainFraction (List.ofFn k) ≠ 0 := by
          have : 0 < β' := by omega
          rw [hk']
          exact neg_ne_zero.2 (by positivity)
        rw [List.ofFn_cons, chainFraction_cons _ hk0, hk']
        have hc : (β : ℚ) * c = b + β' := by exact_mod_cast hβ'
        have : (β : ℚ) ≠ 0 := by positivity
        have : 0 < β' := by omega
        have : (β' : ℚ) ≠ 0 := by positivity
        push_cast
        field_simp
        linarith
      refine ⟨m, by omega, L', T', par', w', p', q', g', h', fun i hi t => ?_, ?_, fun i hi => ?_,
        fun i hi hij => ?_, ?_, fun i => ?_⟩
      · rw [← hL₁ i hi t]
        exact hL' i (by omega) t
      · rw [← hg₁]
        rwa [show Set.range (L 1) = Set.range (L₁ 1) from
          congrArg Set.range (funext fun t => (hL₁ 1 (by omega) t).symm)]
      · rw [hpar i (by omega), Function.update_of_ne (hn i hi)]
      · obtain ⟨hw', hp', hq'⟩ := hold i (by omega) (hn i hi)
        simp [hw', hp', hq', Function.update_of_ne (hn i hi), Function.update_of_ne hij]
      · obtain ⟨hw', hp', hq'⟩ := hold j.val (by omega) hjn
        simp [hw', hp', hq', Function.update_of_ne hjn, hw]
      · induction i using Fin.cases with
        | zero =>
          obtain ⟨hw', hp', hq'⟩ := hhead
          refine ⟨?_, ?_, hp', hq'⟩
          · simp only [Fin.val_zero, Nat.add_zero, if_true]
            rw [hpar _ (by omega), Function.update_self]
          · simpa using hw'
        | succ a =>
          obtain ⟨h1, h2, h3, h4⟩ := hnew a
          have e : n + 2 + (a.succ : Fin (l + 1)).val = n + 1 + 2 + a.val := by simp; omega
          rw [e]
          refine ⟨?_, by simpa using h2, h3, h4⟩
          rw [h1]
          simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
          split_ifs <;> omega

end Plumbing

end
