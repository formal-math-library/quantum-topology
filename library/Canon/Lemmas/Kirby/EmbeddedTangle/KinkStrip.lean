/-
A flat strip with a curl.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.DrawnStrands
import Canon.Lemmas.Kirby.EmbeddedTangle.FlatStrip
import Canon.Lemmas.Kirby.EmbeddedTangle.FramedCarried
import Canon.Lemmas.Kirby.EmbeddedTangle.Plain
import Canon.Lemmas.FurtherNotions.KirbyHandles.TurnedBundle
import Canon.Lemmas.Tangle.Ribbon.CableTurns
import Canon.Lemmas.Tangle.RigidCollar

/-!
# A flat strip with a curl

A strand that is turned once about its axis has a strip that turns with it.  An isotopy makes the
turned framing the blackboard framing, and it carries a thin strip to a flat one.  So parallels in
the flat strip form the curl of a bundle.

## Main results

* `Kirby.exists_isBlackboard_of_isSupportedFamily`: isotopies after which the framing can be deformed
  to the blackboard framing.
* `Kirby.exists_kinkStrip`: the strip.
-/

open Set Function Filter Topology TangleB TangleB.Curve Manifold IsotopyExtension
open FurtherNotions.KirbyHandles FurtherNotions.KirbyHandles.Undotted
open CategoryTheory MonoidalCategory
open scoped ContDiff

noncomputable section

namespace Kirby

/-- A family supported in the open box is an ambient isotopy of the box. -/
theorem isAmbientIsotopyRel_of_isSupportedFamily {w h : ℝ} {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : IsSupportedFamily (openBox w h) Θ) : IsAmbientIsotopyRel (closedBox w h) Θ := by
  refine IsAmbientIsotopyRel.of_fixed_off (W := openBox w h) ?_ (fun u x hx => hΘ.eq_of_notMem u hx)
    (interior_closedBox w h).ge
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  refine ⟨hΘ.1, hΘ.2.1, fun u => ⟨⟨Θ' u, hΘ'.contDiff u, fun x => (hinv u x).1,
    fun x => (hinv u x).2⟩, fun x hx => by simp at hx, fun x hx => hx.elim, fun x _ => not_false⟩⟩

variable {a c : ℕ} {T : FramedTangleB a c} {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- **The image of a framed tangle with the blackboard framing** is isotopic to the framed tangle if
the framing that is carried along can be deformed to the blackboard framing along segments. -/
theorem exists_isBlackboard_of_isSupportedFamily (hT : T.toTangleB.HasVerticalEnds)
    (hΘ : IsSupportedFamily (openBox T.width T.height) Θ)
    (h : ∀ p ν v, (p, ν) ∈ T.framing → (p, v) ∈ T.orientedCarrier → ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ,
      (1 - s) • fderiv ℝ (Θ 1) p ν + s • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) ≠ r • fderiv ℝ (Θ 1) p v) :
    ∃ X : FramedTangleB a c, X.IsBlackboard ∧ X.toTangleB.HasVerticalEnds ∧ X.width = T.width ∧
      X.height = T.height ∧ X.carrier = Θ 1 '' T.carrier ∧ T.FreeEndIsotopic X := by
  obtain ⟨T₁, hT₁, hf⟩ := exists_framedCarries hΘ
  have hd : ∀ {γ : ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ γ → ∀ t,
      deriv (Θ 1 ∘ γ) t = fderiv ℝ (Θ 1) (γ t) (deriv γ t) := fun hγ t =>
    (((hΘ.contDiff 1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (hγ.differentiable (by simp) t).hasDerivAt).deriv
  -- the framing vectors are carried along
  have hA : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      T₁.arcFrame i t = fderiv ℝ (Θ 1) (T.arc i t) (T.arcFrame i t) := fun i t ht => by
    refine congrArg Prod.snd (T₁.eq_of_mem_framing_of_fst_eq (Or.inl ⟨i, t, ht, rfl⟩)
      (hf.symm.subset ⟨_, Or.inl ⟨i, t, ht, rfl⟩, rfl⟩) ?_)
    exact congrFun (hT₁.arc_eq i) t
  have hC : ∀ j t, T₁.circleFrame j t = fderiv ℝ (Θ 1) (T.circle j t) (T.circleFrame j t) :=
    fun j t => by
      refine congrArg Prod.snd (T₁.eq_of_mem_framing_of_fst_eq (Or.inr ⟨j, t, rfl⟩)
        (hf.symm.subset ⟨_, Or.inr ⟨j, t, rfl⟩, rfl⟩) ?_)
      exact congrFun (hT₁.circle_eq j) t
  have h1 := FramedTangleB.fixedEndIsotopic_of_isAmbientIsotopyRel T T₁ Θ
    (isAmbientIsotopyRel_of_isSupportedFamily hΘ) hT₁.width_eq.symm hT₁.height_eq.symm
    (fun i t _ => congrFun (hT₁.arc_eq i) t) (fun j t => congrFun (hT₁.circle_eq j) t) hA hC
  -- the segments to the blackboard framing
  have ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ,
      (1 - s) • T₁.arcFrame i t + s • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) ≠ r • deriv (T₁.arc i) t :=
    fun i t ht => by
      rw [hA i t ht, hT₁.arc_eq, hd (T.arc_contDiff i)]
      exact h _ _ _ (Or.inl ⟨i, t, ht, rfl⟩) (Or.inl ⟨i, t, ht, 1, one_pos, by rw [one_smul]⟩)
  have hc : ∀ j t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ,
      (1 - s) • T₁.circleFrame j t + s • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) ≠
        r • deriv (T₁.circle j) t := fun j t => by
      rw [hC j t, hT₁.circle_eq, hd (T.circle_contDiff j)]
      exact h _ _ _ (Or.inr ⟨j, t, rfl⟩) (Or.inr ⟨j, t, 1, one_pos, by rw [one_smul]⟩)
  have hv : ∀ {v : ℝ × ℝ × ℝ}, v ≠ 0 → (∀ r : ℝ, ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) ≠ r • v) →
      v.1 ≠ 0 ∨ v.2.2 ≠ 0 := fun {v} h0 h => by
    by_contra hn
    obtain ⟨x, y, z⟩ := v
    obtain ⟨rfl, rfl⟩ : x = 0 ∧ z = 0 := by simpa [not_or] using hn
    have hy : y ≠ 0 := by simpa using h0
    exact h (-y⁻¹) (by simp [hy])
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  let X := FramedTangleB.blackboard T₁.toTangleB
    (fun i t ht => hv (T₁.arc_deriv_ne_zero i t ht) fun r => by simpa using ha i t ht 1 h1m r)
    fun j t => hv (T₁.circle_deriv_ne_zero j t) fun r => by simpa using hc j t 1 h1m r
  have e : ∀ (s : ℝ) (u v : ℝ × ℝ × ℝ), u + s • (v - u) = (1 - s) • u + s • v := fun s u v => by
    module
  have h2 : T₁.FixedEndIsotopic X := FramedTangleB.fixedEndIsotopic_of_segment rfl
    (fun i t ht s hs r => (e s _ _).trans_ne (ha i t ht s hs r))
    fun j t s hs r => (e s _ _).trans_ne (hc j t s hs r)
  refine ⟨X, ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩, ?_, hT₁.width_eq, hT₁.height_eq, ?_,
    (h1.trans h2).isotopic.freeEndIsotopic⟩
  · have hz : ∀ {z : ℝ}, z = 0 ∨ z = T.height → T₁.toTangleB.IsVerticalAt z := fun hz =>
      (hT₁.isVerticalAt_and_isFlatAt_of_notMem hf (by rcases hz with rfl | rfl <;> simp)).1
        (hT.isVerticalAt hz)
    exact hasVerticalEnds_of_isVerticalAt (hz (Or.inl rfl)) (hT₁.height_eq ▸ hz (Or.inr rfl))
  · show T₁.carrier = _
    rw [T₁.carrier_eq_image_jets, T.carrier_eq_image_jets, image_image]
    ext p
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨q, hq, rfl⟩ := hT₁.mem_jets_iff.1 hj
      exact ⟨q, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, hT₁.mem_jets_iff.2 ⟨q, hq, rfl⟩, rfl⟩

/-! ### Turned rows -/

/-- The angle of `k` full turns, up to the height `z`. -/
def turnAngle (k : ℤ) (z : ℝ) : ℝ :=
  k * (2 * Real.pi) * Real.smoothTransition (3 * z - 1)

theorem contDiff_turnAngle (k : ℤ) : ContDiff ℝ ∞ (turnAngle k) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem turnAngle_of_le (k : ℤ) {z : ℝ} (hz : z ≤ 1 / 3) : turnAngle k z = 0 := by
  rw [turnAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem turnAngle_of_ge (k : ℤ) {z : ℝ} (hz : 2 / 3 ≤ z) : turnAngle k z = k * (2 * Real.pi) := by
  rw [turnAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- Near the two faces the turned row is back at its place. -/
theorem cos_turnAngle (k : ℤ) {z : ℝ} (hz : z ≤ 1 / 3 ∨ 2 / 3 ≤ z) :
    Real.cos (turnAngle k z) = 1 ∧ Real.sin (turnAngle k z) = 0 := by
  obtain hz | hz := hz
  · simp [turnAngle_of_le k hz]
  · rw [turnAngle_of_ge k hz]
    refine ⟨Real.cos_int_mul_two_pi k, Real.sin_eq_zero_iff.2 ⟨2 * k, ?_⟩⟩
    push_cast
    ring

/-- The vertical strip, turned `k` times about the axis over `1 / 2`. -/
def turnedStrip (k : ℤ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + (p.1 - 1 / 2) * Real.cos (turnAngle k p.2), (p.1 - 1 / 2) * Real.sin (turnAngle k p.2),
    p.2)

theorem contDiff_turnedStrip (k : ℤ) : ContDiff ℝ ∞ (turnedStrip k) := by
  have h := (contDiff_turnAngle k).comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 - 1 / 2 := contDiff_fst.sub contDiff_const
  exact (contDiff_const.add (h1.mul (Real.contDiff_cos.comp h))).prodMk
    ((h1.mul (Real.contDiff_sin.comp h)).prodMk contDiff_snd)

theorem turnedStrip_of_ends (k : ℤ) (x : ℝ) {z : ℝ} (hz : z ≤ 1 / 3 ∨ 2 / 3 ≤ z) :
    turnedStrip k (x, z) = (x, 0, z) := by
  obtain ⟨h1, h2⟩ := cos_turnAngle k hz
  simp [turnedStrip, h1, h2]

theorem injective_turnedStrip (k : ℤ) : Function.Injective (turnedStrip k) := by
  rintro ⟨x, z⟩ ⟨y, w⟩ e
  simp only [turnedStrip, Prod.mk.injEq, add_right_inj] at e
  obtain ⟨e1, e2, rfl⟩ := e
  refine Prod.ext ?_ rfl
  linear_combination (-(x - y)) * Real.sin_sq_add_cos_sq (turnAngle k z) +
    Real.cos (turnAngle k z) * e1 + Real.sin (turnAngle k z) * e2

theorem fderiv_turnedStrip_one_zero (k : ℤ) (p : ℝ × ℝ) : fderiv ℝ (turnedStrip k) p (1, 0) =
    (Real.cos (turnAngle k p.2), Real.sin (turnAngle k p.2), 0) := by
  have h1 := ((contDiff_turnedStrip k).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have h2 := ((hasDerivAt_id p.1).sub_const (1 / 2)).mul_const (Real.cos (turnAngle k p.2))
  have h3 := ((hasDerivAt_id p.1).sub_const (1 / 2)).mul_const (Real.sin (turnAngle k p.2))
  refine h1.unique ?_
  have h4 := (h2.const_add (1 / 2)).prodMk (h3.prodMk (hasDerivAt_const p.1 p.2))
  rw [one_mul, one_mul] at h4
  exact h4

/-- The positive or the negative full twist of a bundle. -/
def signedCurl (b : Bool) (n : ℕ) : bundle n ⟶ bundle n :=
  cond b (curl n) (curlInv n)

/-- **A turned row** of strands with the framing that turns with it is drawn by a curl of the
bundle. -/
theorem exists_turned (b : Bool) {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x)
    (h : ∀ i, |x i - 1 / 2| < 1 / 2) : ∃ T : FramedTangleB n 0, T.width = 1 ∧ T.height = 1 ∧
      T.toTangleB.HasVerticalEnds ∧ T.HasBlackboardEnds ∧ Undotted.Draws (signedCurl b n) T ∧
      (∀ q, q ∈ T.framing ↔ ∃ i, ∃ z ∈ Icc (0 : ℝ) 1, q = (turnedStrip (cond b 1 (-1)) (x i, z),
        (Real.sin (turnAngle (cond b 1 (-1)) z), -Real.cos (turnAngle (cond b 1 (-1)) z), 0))) ∧
      ∀ q, q ∈ T.orientedCarrier ↔ ∃ i, ∃ z ∈ Icc (0 : ℝ) 1, ∃ s > (0 : ℝ),
        q = (turnedStrip (cond b 1 (-1)) (x i, z),
          s • fderiv ℝ (turnedStrip (cond b 1 (-1))) (x i, z) (0, 1)) := by
  generalize hk : (cond b 1 (-1) : ℤ) = k
  have hc : IsCableConfig 1 (1 / 2) x :=
    ⟨one_pos, hx, fun i => (h i).trans one_half_lt_one, h, fun i => (h i).trans_eq (by norm_num)⟩
  have h0 := turnAngle_of_le k (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have h1 := turnAngle_of_ge k (by norm_num : 2 / 3 ≤ (1 : ℝ))
  have hb := hc.isGraphBraid_of_phase one_pos (contDiff_turnAngle k) h0 h1
  have hf := isGraphFraming_of_phase (n := n) (contDiff_turnAngle k) h0 h1
  have hP : ∀ i z, z ≤ 1 / 3 ∨ 2 / 3 ≤ z →
      spinStrands (1 / 2) x (fun _ => turnAngle k) i z = (x i, 0) := fun i z hz => by
    obtain ⟨h1, h2⟩ := cos_turnAngle k hz
    simp [spinStrands, h1, h2]
  refine ⟨FramedTangleB.graphBraid hb hf fun _ => false, rfl, rfl, ?_, ?_, ?_, fun q => ?_,
    fun q => ?_⟩
  · refine hb.hasVerticalEnds_tangle _ (ε := 1 / 3) (by norm_num) (fun i z hz => ?_)
      fun i z hz => ?_
    · rw [hP i z (Or.inl hz.le), hP i 0 (Or.inl (by norm_num))]
    · rw [hP i z (Or.inr (by linarith)), hP i 1 (Or.inr (by norm_num))]
  · refine FramedTangleB.hasBlackboardEnds_of_forall_mem_framing (ρ := 1 / 3) (by norm_num)
      fun q hq hz => ?_
    rw [FramedTangleB.framing_graphBraid, mem_iUnion] at hq
    obtain ⟨i, z, -, rfl⟩ := hq
    obtain ⟨h1, h2⟩ := cos_turnAngle k (z := z) (hz.imp le_of_lt fun h => by
      have h3 : (1 : ℝ) - 1 / 3 < z := h
      linarith)
    simp [h1, h2]
  · have key : DrawsClass (signedCurl b (List.ofFn fun _ : Fin n => false).length)
        (FT.classFunctor.map
          (RibbonCat.twistWordAut (List.ofFn fun _ : Fin n => false) ^ k).hom) := by
      subst hk
      cases b
      · have := drawsClass_twist_inv (List.ofFn fun _ : Fin n => false)
        rwa [cond_false, zpow_neg_one]
      · have := drawsClass_twist (List.ofFn fun _ : Fin n => false)
        rwa [cond_true, zpow_one]
    have hD := key.draws (FramedHom.stacking.isClassOf_twistWordAut_zpow_spin k hc
      (contDiff_turnAngle k) h0 h1 hb hf fun _ => false)
    have hn : ∀ {m : ℕ}, (List.ofFn fun _ : Fin n => false).length = m →
        Undotted.Draws (signedCurl b m) (FramedTangleB.graphBraid hb hf fun _ => false) := by
      rintro _ rfl
      exact hD
    exact hn (List.length_ofFn ..)
  · rw [FramedTangleB.framing_graphBraid, mem_iUnion]
    rfl
  · have hd : ∀ i z, fderiv ℝ (turnedStrip k) (x i, z) (0, 1) =
        ((deriv (spinStrands (1 / 2) x (fun _ => turnAngle k) i) z).1,
          (deriv (spinStrands (1 / 2) x (fun _ => turnAngle k) i) z).2, 1) := fun i z => by
      have h1 := ((contDiff_turnedStrip k).differentiable (by simp)
        (x i, z)).hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_const z (x i)).prodMk (hasDerivAt_id z))
      have h2 := ((hb.contDiff i).differentiable (by simp) z).hasDerivAt
      exact h1.unique (h2.fst.prodMk (h2.snd.prodMk (hasDerivAt_id z)))
    refine (Set.ext_iff.1 (hb.orientedCarrier_tangle fun _ => false) q).trans ?_
    rw [mem_iUnion]
    simp only [hd]
    rfl

/-- **A flat strip with a curl.**  Lines along it form a full twist of a bundle. -/
theorem exists_kinkStrip (b : Bool) : ∃ q η, IsFlatStrip q (1 / 2) η ∧ ∀ U : Finset ℝ,
    (∀ u ∈ U, |u - 1 / 2| < η) → ∃ K : CubeTangle U U, K.IsPlain (signedCurl b U.card) ∧
      K.undotted = q '' ((U : Set ℝ) ×ˢ Icc 0 1) := by
  obtain ⟨T, hw, hh, hv, hb, -, hF, ho⟩ := exists_turned b (n := 1) (x := fun _ => 1 / 2)
    (Subsingleton.strictMono _) fun _ => by norm_num
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = cond b 1 (-1) := ⟨_, rfl⟩
  rw [← hk] at hF ho
  obtain ⟨_, _, _, _, _, _, K, -, -, -, -, Θ, hΘ, hΘo, hΘh, -⟩ :=
    isDrawable_of_hasVerticalEnds hv hb
  rw [hw, hh] at hΘ
  set S := turnedStrip k
  have hS : ContDiff ℝ ∞ S := contDiff_turnedStrip k
  have hΘ1 : ContDiff ℝ ∞ (Θ 1) := hΘ.contDiff 1
  let ν : ℝ → ℝ × ℝ × ℝ := fun z => (Real.sin (turnAngle k z), -Real.cos (turnAngle k z), 0)
  -- the carried framing at the core
  have hcore : ∀ z ∈ Icc (0 : ℝ) 1, ∃ s r : ℝ, 0 < s ∧ fderiv ℝ (Θ 1) (S (1 / 2, z)) (ν z) =
      s • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) +
        r • fderiv ℝ (Θ 1) (S (1 / 2, z)) (fderiv ℝ S (1 / 2, z) (0, 1)) := fun z hz => by
    have hm : (S (1 / 2, z), ν z) ∈ halfPlanes T :=
      ⟨ν z, _, (hF _).2 ⟨0, z, hz, rfl⟩, (ho _).2 ⟨0, z, hz, 1, one_pos, rfl⟩, 1, 0, one_pos,
        by rw [one_smul, zero_smul, add_zero]⟩
    obtain ⟨ν₂, v₂, hν₂, hv₂, s, r, hs, e⟩ := hΘh.subset (mem_image_of_mem _ hm)
    obtain rfl : ν₂ = (0, -1, 0) :=
      FramedTangleB.isBlackboard_iff_forall_mem_framing.1 K.isBlackboard _ hν₂
    obtain ⟨_, hq, e'⟩ := hΘo.symm.subset hv₂
    obtain ⟨i, z', -, s', -, rfl⟩ := (ho _).1 hq
    obtain ⟨e₁, rfl⟩ := Prod.mk.inj e'
    obtain rfl : z' = z := congrArg Prod.snd (injective_turnedStrip k ((hΘ.bijective 1).1 e₁))
    refine ⟨s, r * s', hs, e.trans ?_⟩
    rw [map_smul, smul_smul]
  -- the derivatives of the strip
  let q : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => Θ 1 (S p)
  have hq : ContDiff ℝ ∞ q := hΘ1.comp hS
  have hqd : ∀ p v, fderiv ℝ q p v = fderiv ℝ (Θ 1) (S p) (fderiv ℝ S p v) := fun p v => by
    have h := ((hΘ1.differentiable (by simp) (S p)).hasFDerivAt.comp p
      (hS.differentiable (by simp) p).hasFDerivAt).fderiv
    exact DFunLike.congr_fun h v
  -- the derivatives of the strip and the vectors between the two framings
  let F : ℝ × ℝ × ℝ → Fin 3 → ℝ × ℝ × ℝ := fun p => ![fderiv ℝ q (p.1, p.2.1) (1, 0),
    fderiv ℝ q (p.1, p.2.1) (0, 1), (1 - p.2.2) • fderiv ℝ (Θ 1) (S (p.1, p.2.1)) (ν p.2.1) +
      p.2.2 • ((0 : ℝ), (-1 : ℝ), (0 : ℝ))]
  have hFc : Continuous F := by
    have h1 : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1) := by fun_prop
    have h2 := (hq.continuous_fderiv (by simp)).comp h1
    have h3 := (hΘ1.continuous_fderiv (by simp)).comp (hS.continuous.comp h1)
    have h4 := (contDiff_turnAngle k).continuous.comp
      (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => p.2.1)
    have h5 : Continuous fun p : ℝ × ℝ × ℝ => ν p.2.1 := (Real.continuous_sin.comp h4).prodMk
      ((Real.continuous_cos.comp h4).neg.prodMk continuous_const)
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact h2.clm_apply continuous_const
    · exact h2.clm_apply continuous_const
    · exact ((continuous_const.sub continuous_snd.snd).smul (h3.clm_apply h5)).add
        (continuous_snd.snd.smul continuous_const)
  have hF0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, LinearIndependent ℝ (F (1 / 2, p)) := by
    rintro ⟨z, σ⟩ ⟨hz : z ∈ Icc (0 : ℝ) 1, hσ : σ ∈ Icc (0 : ℝ) 1⟩
    obtain ⟨s, r, hs, e⟩ := hcore z hz
    have hSz : fderiv ℝ S (1 / 2, z) (0, 1) = (0, 0, 1) := by
      have h1 := (hS.differentiable (by simp) (1 / 2, z)).hasFDerivAt.comp_hasDerivAt z
        ((hasDerivAt_const z (1 / 2 : ℝ)).prodMk (hasDerivAt_id z))
      have h2 : (S ∘ fun z => ((1 / 2 : ℝ), z)) = fun z => (1 / 2, 0, z) := by
        ext z <;> simp [S, turnedStrip]
      rw [h2] at h1
      exact h1.unique ((hasDerivAt_const z _).prodMk
        ((hasDerivAt_const z _).prodMk (hasDerivAt_id z)))
    have e' : ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) = s⁻¹ • (fderiv ℝ (Θ 1) (S (1 / 2, z)) (ν z) -
        r • fderiv ℝ (Θ 1) (S (1 / 2, z)) (0, 0, 1)) := by
      rw [e, hSz, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : fderiv ℝ (Θ 1) (S (1 / 2, z))
        (g 0 • (Real.cos (turnAngle k z), Real.sin (turnAngle k z), 0) + g 1 • (0, 0, 1) +
          g 2 • ((1 - σ) • ν z + σ • s⁻¹ • (ν z - r • (0, 0, 1)))) = 0 := by
      rw [← hg, Fin.sum_univ_three]
      simp only [F, Matrix.cons_val, hqd, hSz]
      rw [e', fderiv_turnedStrip_one_zero]
      simp only [map_add, map_sub, map_smul]
    have h1 := (hΘ.bijective_fderiv 1 _).1 (h0.trans (map_zero _).symm)
    have hc : 0 < 1 - σ + σ * s⁻¹ := by
      obtain h2 | h2 := hσ.2.lt_or_eq
      · have := mul_nonneg hσ.1 (inv_nonneg.2 hs.le)
        linarith
      · rw [h2, sub_self, zero_add, one_mul]
        exact inv_pos.2 hs
    simp only [ν, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk, Prod.mk_eq_zero, smul_eq_mul,
      mul_zero, mul_one, sub_zero, add_zero, zero_add, zero_sub] at h1
    obtain ⟨h1, h2, h3⟩ := h1
    have h4 := Real.sin_sq_add_cos_sq (turnAngle k z)
    have h5 : g 2 = 0 := by
      refine (mul_eq_zero.1 (?_ : g 2 * (1 - σ + σ * s⁻¹) = 0)).resolve_right hc.ne'
      linear_combination Real.sin (turnAngle k z) * h1 - Real.cos (turnAngle k z) * h2 -
        g 2 * (1 - σ + σ * s⁻¹) * h4
    rw [h5] at h1 h2 h3
    have h6 : g 0 = 0 := by
      linear_combination Real.cos (turnAngle k z) * h1 + Real.sin (turnAngle k z) * h2 - g 0 * h4
    have h7 : g 1 = 0 := by linear_combination h3
    intro i
    fin_cases i
    exacts [h6, h7, h5]
  have hF1 : ∀ᶠ x in 𝓝 (1 / 2 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      LinearIndependent ℝ (F (x, p)) :=
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun p hp =>
      hFc.continuousAt.eventually_mem (isOpen_setOfPred_linearIndependent.mem_nhds (hF0 p hp))
  obtain ⟨ε, hε, hLI⟩ := Metric.eventually_nhds_iff.1 hF1
  obtain ⟨η, hη, hηε, hη4⟩ : ∃ η > 0, η < ε ∧ η ≤ 1 / 4 :=
    ⟨min (ε / 2) (1 / 4), by positivity, (min_le_left _ _).trans_lt (half_lt_self hε),
      min_le_right _ _⟩
  have hdist : ∀ {x : ℝ}, |x - 1 / 2| ≤ η → dist x (1 / 2) < ε := fun hx => hx.trans_lt hηε
  have habs : ∀ {p : ℝ × ℝ}, p ∈ stripAt (1 / 2) η → |p.1 - 1 / 2| ≤ η := fun {p} hp =>
    abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  -- heights at which nothing moves
  obtain ⟨δ, hδ, hends⟩ : ∃ δ > 0, ∀ x z, z < δ ∨ 1 - δ < z → q (x, z) = (x, 0, z) := by
    obtain ⟨-, -, -, C, hC, hCO, hid⟩ := hΘ
    have hz : ∀ {ζ : ℝ}, ζ ∉ Ioo (0 : ℝ) 1 → ∃ δ > 0, ∀ v ∈ C, δ ≤ |v.2.2 - ζ| := fun hζ =>
      exists_pos_forall_le_abs_sub hC (f := fun v : ℝ × ℝ × ℝ => v.2.2)
        continuous_snd.snd.continuousOn fun v hv e => hζ (e ▸ (hCO hv).2.2.2.2)
    obtain ⟨δ₀, hδ₀, h0⟩ := hz (ζ := 0) (by simp)
    obtain ⟨δ₁, hδ₁, h1⟩ := hz (ζ := 1) (by simp)
    refine ⟨min (min δ₀ δ₁) (1 / 3), by positivity, fun x z hz => ?_⟩
    have h2 := min_le_left (min δ₀ δ₁) (1 / 3)
    have h3 := min_le_right (min δ₀ δ₁) (1 / 3)
    have h4 := min_le_left δ₀ δ₁
    have h5 := min_le_right δ₀ δ₁
    have e : S (x, z) = (x, 0, z) := turnedStrip_of_ends k x
      (hz.imp (fun h => by linarith) fun h => by linarith)
    refine (hid 1 _ fun hv => ?_).trans e
    have h6 := (hCO hv).2.2.2.2
    rw [e] at h6 hv
    obtain hz | hz := hz
    · have := h0 _ hv
      rw [sub_zero, abs_of_pos h6.1] at this
      exact absurd hz (not_lt.2 (by linarith))
    · have := h1 _ hv
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 h6.2)] at this
      simp only at this
      linarith
  have hbox : ∀ p ∈ stripAt (1 / 2) η, (S p).1 ∈ Ioo (0 : ℝ) 1 ∧ (S p).2.1 ∈ Ioo (-1 : ℝ) 1 :=
    fun p hp => by
      have h1 : ∀ {t : ℝ}, |t| ≤ 1 → |(p.1 - 1 / 2) * t| ≤ 1 / 4 := fun {t} ht => by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans ((habs hp).trans hη4)
      have h2 := abs_le.1 (h1 (Real.abs_cos_le_one (turnAngle k p.2)))
      have h3 := abs_le.1 (h1 (Real.abs_sin_le_one (turnAngle k p.2)))
      simp only [S, turnedStrip]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hflat : IsFlatStrip q (1 / 2) η := by
    refine ⟨hq, hη, ⟨δ, hδ, hends⟩, ((hΘ.bijective 1).1.comp (injective_turnedStrip k)).injOn,
      fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨h1, h2⟩ := hbox p hp
      by_cases hz : p.2 ∈ Ioo (0 : ℝ) 1
      · have h3 : q p ∈ openBox 1 1 := hΘ.mapsTo 1 (show S p ∈ openBox 1 1 from
          ⟨h1.1, h1.2, h2.1, h2.2, hz⟩)
        exact ⟨⟨h3.1, h3.2.1⟩, ⟨h3.2.2.1, h3.2.2.2.1⟩, Ioo_subset_Icc_self h3.2.2.2.2,
          fun _ => h3.2.2.2.2⟩
      · have e : q p = S p := hΘ.eq_of_notMem 1 fun h => hz h.2.2.2.2
        rw [e]
        exact ⟨h1, h2, hp.2, fun h => (hz h).elim⟩
    · rw [injective_iff_map_eq_zero]
      intro v hv
      rw [fderiv_proj_comp (hq.differentiable (by simp))] at hv
      have h1 := Fintype.linearIndependent_iff.1 (hLI (hdist (habs hp)) (p.2, 1)
        ⟨hp.2, right_mem_Icc.2 zero_le_one⟩) ![v.1, v.2, (fderiv ℝ q p v).2.1] ?_
      · exact Prod.ext (h1 0) (h1 1)
      · have h2 : v.1 • fderiv ℝ q p (1, 0) + v.2 • fderiv ℝ q p (0, 1) = fderiv ℝ q p v := by
          rw [← map_smul, ← map_smul, ← map_add]
          simp
        rw [Fin.sum_univ_three]
        simp only [F, Matrix.cons_val, sub_self, zero_smul, one_smul, zero_add]
        rw [h2]
        have h3 := congrArg Prod.fst hv
        have h4 := congrArg Prod.snd hv
        simp only at h3 h4
        exact Prod.ext (by simp [h3]) (Prod.ext (by simp) (by simp [h4]))
  refine ⟨q, η, hflat, fun U hU => ?_⟩
  obtain ⟨T', hw', hh', hv', hb', hD, hF', ho'⟩ := exists_turned b
    (U.orderEmbOfFin rfl).strictMono fun i =>
      (hU _ (U.orderEmbOfFin_mem rfl i)).trans_le (hη4.trans (by norm_num))
  rw [← hk] at hF' ho'
  have hc : ∀ p ν v, (p, ν) ∈ T'.framing → (p, v) ∈ T'.orientedCarrier →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, (1 - s) • fderiv ℝ (Θ 1) p ν +
        s • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) ≠ r • fderiv ℝ (Θ 1) p v := fun p ν' v hν hv s hs r e => by
    obtain ⟨i, z, hz, e₁⟩ := (hF' _).1 hν
    obtain ⟨j, z', hz', s', -, e₂⟩ := (ho' _).1 hv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₁
    obtain ⟨e₃, rfl⟩ := Prod.mk.inj e₂
    obtain ⟨e₄, rfl⟩ := Prod.mk.inj (injective_turnedStrip k e₃)
    rw [← e₄] at e
    have h1 := Fintype.linearIndependent_iff.1 (hLI (hdist (hU _ (U.orderEmbOfFin_mem rfl i)).le)
      (z, s) ⟨hz, hs⟩) ![0, -(r * s'), 1] ?_ 2
    · exact one_ne_zero h1
    · rw [Fin.sum_univ_three]
      simp only [F, Matrix.cons_val, hqd, zero_smul, one_smul, zero_add]
      refine (congrArg _ e).trans ?_
      rw [map_smul, smul_smul, neg_smul, neg_add_cancel]
  obtain ⟨X, hX, hXv, hXw, hXh, hXc, hTX⟩ :=
    exists_isBlackboard_of_isSupportedFamily hv' (by rwa [hw', hh']) hc
  obtain ⟨Y, Z, K', hK', hu⟩ :=
    CubeTangle.exists_isPlain_of_draws (hD.of_freeEndIsotopic hTX) hX hXv
  have hKu : K'.undotted = q '' ((U : Set ℝ) ×ˢ Icc 0 1) := by
    rw [hu, hXw, hXh, hXc, hw', hh', ← image_fst_orientedCarrier, image_image, image_image]
    ext v
    constructor
    · rintro ⟨_, hv, rfl⟩
      obtain ⟨i, z, hz, s, hs, rfl⟩ := (ho' _).1 hv
      exact ⟨(_, z), ⟨U.orderEmbOfFin_mem rfl i, hz⟩, by simp [q, S]⟩
    · rintro ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
      obtain ⟨i, rfl⟩ : x ∈ range (U.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
      exact ⟨_, (ho' _).2 ⟨i, z, hz, 1, one_pos, rfl⟩, by simp [q, S]⟩
  have hUs : ∀ {u z : ℝ}, u ∈ U → z ∈ Icc (0 : ℝ) 1 → (u, z) ∈ stripAt (1 / 2) η := fun hu hz =>
    have h := abs_lt.1 (hU _ hu)
    ⟨⟨by linarith [h.1], by linarith [h.2]⟩, hz⟩
  obtain rfl : Y = U := by
    ext x
    rw [K'.mem_source_iff, hKu]
    constructor
    · rintro ⟨⟨u, z⟩, ⟨hu, hz⟩, e⟩
      obtain rfl : z = 0 := (hflat.snd_snd_eq (hUs hu hz)).1 (congrArg (fun v => v.2.2) e)
      rw [hflat.apply_zero] at e
      obtain rfl : u = x := congrArg Prod.fst e
      exact hu
    · exact fun hx => ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩, hflat.apply_zero x⟩
  obtain rfl : Z = Y := by
    ext x
    rw [K'.mem_target_iff, hKu]
    constructor
    · rintro ⟨⟨u, z⟩, ⟨hu, hz⟩, e⟩
      obtain rfl : z = 1 := (hflat.snd_snd_eq (hUs hu hz)).2 (congrArg (fun v => v.2.2) e)
      rw [hflat.apply_one] at e
      obtain rfl : u = x := congrArg Prod.fst e
      exact hu
    · exact fun hx => ⟨(x, 1), ⟨hx, zero_le_one, le_rfl⟩, hflat.apply_one x⟩
  exact ⟨K', hK', hKu⟩

end Kirby

end
