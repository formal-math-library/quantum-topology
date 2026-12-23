/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Goldman.Diagram.Angle
import Canon.Lemmas.Goldman.Diagram.CrossingSum
import Canon.Lemmas.Goldman.Turaev.Exchange
import Canon.Lemmas.Goldman.Turaev.LoopPoisson
import Canon.Lemmas.Goldman.Turaev.MulAbove
import Canon.Lemmas.Skein.StackUnion

/-!
# The commutator of two knots over a diagram

Two classes of loops are represented by knots over a diagram of two curves, each at its own
height.  Their products in the two orders are the links with one curve or the other above, so
their commutator in the framed HOMFLYPT skein algebra is `z` times an element whose value is
Goldman's bracket of the two classes.

## Main results

* `Goldman.mul_mk_of_above`: the product of a link lying above another is their union.
* `Goldman.IsDiagram.sum_mixedPoints_eq_combinationValue`: the sum over the common points.
* `Goldman.exists_knots_commutator`: the commutator of two knots.
-/

open Set Function Module Real
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

open Skein Homfly Path.Homotopic.Quotient

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold J ∞ F]

/-- The signed sum over the common points of two curves of a diagram is the value of Goldman's
sum over their crossings. -/
theorem IsDiagram.sum_mixedPoints_eq_combinationValue {c : Fin 2 → C^∞⟮𝓡 1, Circle; J, F⟯}
    (h : IsDiagram J fun i => circleCurve (c i)) (o : Manifold.Orientation J F) (N : ℕ)
    {V : ℝ × ℝ → LoopAlgebra F}
    (hV : ∀ p : ℝ × ℝ, ∀ heq : circleCurve (c 0) p.1 = circleCurve (c 1) p.2, V p =
      (if 0 < crossSign o (circleCurve (c 0) p.1) (pathVelocity J (circleCurve (c 0)) p.1)
          (pathVelocity J (circleCurve (c 1)) p.2) then (1 : ℤ) else -1) •
        loopValue N (freeClassOf ((h.curveLoop 0 p.1 rfl).trans (h.curveLoop 1 p.2 heq.symm)))) :
    ∑ p ∈ h.mixedPoints, V p = combinationValue F N (loopBracket o (c 0) (c 1)) := by
  classical
  let e : h.mixedPoints → {st : Circle × Circle // c 0 st.1 = c 1 st.2} := fun p =>
    ⟨(Circle.exp (2 * π * p.1.1), Circle.exp (2 * π * p.1.2)), (h.mem_mixedPoints.1 p.2).2⟩
  have he : Bijective e := by
    constructor
    · rintro ⟨p, hp⟩ ⟨q, hq⟩ hpq
      have h1 := exp_two_pi_mul_eq_iff.1 (congrArg (fun st => st.1.1) hpq)
      exact Subtype.ext (h.mixedPoints_ext hp hq (Or.inl ⟨rfl, h1⟩))
    · rintro ⟨⟨s, t⟩, hst⟩
      obtain ⟨u, rfl⟩ := Circle.exists_exp_two_pi_mul s
      obtain ⟨v, rfl⟩ := Circle.exists_exp_two_pi_mul t
      refine ⟨⟨_, h.fract_mem_mixedPoints hst⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
      · exact exp_two_pi_mul_eq_iff.2 ⟨⌊u⌋, (Int.fract_add_floor u).symm⟩
      · exact exp_two_pi_mul_eq_iff.2 ⟨⌊v⌋, (Int.fract_add_floor v).symm⟩
  have hfin : {st : Circle × Circle | c 0 st.1 = c 1 st.2}.Finite := Finite.of_surjective e he.2
  rw [combinationValue_loopBracket o N hfin, ← finsum_eq_of_bijective e he (fun p => rfl),
    finsum_eq_sum_of_fintype, ← Finset.sum_coe_sort h.mixedPoints]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨⟨t, t'⟩, hp⟩ := p
  have heq := (h.mem_mixedPoints.1 hp).2
  have hseg : ∀ (i : Fin 2) (s : ℝ) (u : unitInterval),
      loopFrom (c i) (Circle.exp (2 * π * s)) u =
        circleCurve (c i) (Path.segment s (s + 1) u) := by
    intro i s u
    show c i (Circle.exp (2 * π * s) * Circle.exp (2 * π * u)) =
      c i (Circle.exp (2 * π * Path.segment s (s + 1) u))
    rw [← Circle.exp_add, Path.segment_apply, AffineMap.lineMap_apply_ring']
    congr 2
    ring
  have e₀ : h.curveLoop 0 t rfl =
      Path.Homotopic.Quotient.mk (loopFrom (c 0) (Circle.exp (2 * π * t))) :=
    track_eq_mk _ _ _ (Path.segment t (t + 1)) _ fun u => hseg 0 t u
  have e₁ : h.curveLoop 1 t' heq.symm =
      Path.Homotopic.Quotient.mk ((loopFrom (c 1) (Circle.exp (2 * π * t'))).cast heq heq) :=
    track_eq_mk _ _ _ (Path.segment t' (t' + 1)) _ fun u => hseg 1 t' u
  have hv : ∀ (i : Fin 2) (s : ℝ), pathVelocity J (circleCurve (c i)) s =
      (2 * π) • circleVelocity (c i) (Circle.exp (2 * π * s)) := fun i s =>
    pathVelocity_circleCurve (c i) s
  have hli : LinearIndependent ℝ ![pathVelocity J (circleCurve (c 0)) t,
      pathVelocity J (circleCurve (c 1)) t'] :=
    h.transverse 0 t 1 t' heq fun hs => by simpa using congrArg Fin.val hs.1
  rw [hv, hv] at hli
  have hsign := intersectionSign_eq_crossSign o (c 0) (c 1) Real.two_pi_pos hli
  rw [← hv, ← hv] at hsign
  set σ := crossSign o (c 0 (Circle.exp (2 * π * t))) (pathVelocity J (circleCurve (c 0)) t)
    (pathVelocity J (circleCurve (c 1)) t') with hσ
  have hε : intersectionSign o (c 0) (c 1) (Circle.exp (2 * π * t)) (Circle.exp (2 * π * t')) =
      if 0 < σ then (1 : ℤ) else -1 := by
    rcases (abs_eq zero_le_one).1 (abs_crossSign o (c 0 (Circle.exp (2 * π * t)))
      (pathVelocity J (circleCurve (c 0)) t) (pathVelocity J (circleCurve (c 1)) t')) with h1 | h1
    · rw [← hσ] at h1
      rw [if_pos (h1 ▸ one_pos)]
      exact_mod_cast hsign.trans h1
    · rw [← hσ] at h1
      rw [if_neg (by rw [h1]; norm_num)]
      exact_mod_cast hsign.trans h1
  show V (t, t') = intersectionSign o (c 0) (c 1) (Circle.exp (2 * π * t))
    (Circle.exp (2 * π * t')) • loopValue N (FreeLoopClass.mk (productLoop (c 0) (c 1)
      (Circle.exp (2 * π * t)) (Circle.exp (2 * π * t')) heq))
  rw [hV (t, t') heq, hε, mk_eq_freeClassOf ((loopFrom (c 0) (Circle.exp (2 * π * t))).trans
    ((loopFrom (c 1) (Circle.exp (2 * π * t'))).cast heq heq)) (productLoop _ _ _ _ heq)
    fun u => circleMapOfLoop_exp _ u, e₀, e₁]
  rfl

variable {o : Manifold.Orientation J F} {R : Type*} [CommRing R] {a z δ : R} {N : ℕ}

/-- **Two knots over two classes.**  Their commutator is `z` times an element with the value of
the bracket of the classes. -/
theorem exists_knots_commutator (Ψ : FramedSkein (thickenedOrientation o) a z δ →+ LoopAlgebra F)
    (hΨ : ∀ (m : ℕ) (b : Fin m → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) b),
      Ψ (FramedSkein.mk (thickenedOrientation o) a z δ b hb) = projectedClasses N hb)
    (u w : FreeLoopClass F) :
    ∃ (b b' : Fin 1 → ℝ × ℝ → F × ℝ) (hb : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) b)
      (hb' : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) b')
      (c : FramedSkein (thickenedOrientation o) a z δ),
      FreeLoopClass.mk (ContinuousMap.fst.comp (hb.coreLoop 0)) = u ∧
      FreeLoopClass.mk (ContinuousMap.fst.comp (hb'.coreLoop 0)) = w ∧
      FramedSkein.mk (thickenedOrientation o) a z δ b hb *
          FramedSkein.mk (thickenedOrientation o) a z δ b' hb' -
        FramedSkein.mk (thickenedOrientation o) a z δ b' hb' *
          FramedSkein.mk (thickenedOrientation o) a z δ b hb = z • c ∧
      Ψ c = combinationValue F N (classPairing o (Finsupp.single u 1) (Finsupp.single w 1)) := by
  classical
  obtain ⟨d, h, hcls⟩ := exists_isDiagram_curveClass o ![u, w]
  obtain ⟨θ, hθ⟩ := h.exists_angle
  -- heights with one curve above the other
  let f : ℝ → ℝ := fun t => cos (2 * π * (t - θ))
  have hfs : ContDiff ℝ ∞ f :=
    Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hfp : Periodic f 1 := fun t => by
    show cos (2 * π * (t + 1 - θ)) = cos (2 * π * (t - θ))
    rw [show 2 * π * (t + 1 - θ) = 2 * π * (t - θ) + 2 * π by ring, cos_add_two_pi]
  have hf1 : ∀ t, |f t| ≤ 1 := fun t => abs_cos_le_one _
  let g : (Fin 2 → ℝ) → Fin 2 → ℝ → ℝ := fun K i t => K i + f t
  have hg : ∀ K : Fin 2 → ℝ, (∀ i j, i ≠ j → 3 ≤ |K i - K j|) →
      IsHeights (fun i => circleCurve (d i)) (g K) := fun K hK =>
    ⟨fun i => contDiff_const.add hfs, fun i t => congrArg (K i + ·) (hfp t),
      fun i t j t' heq hne he => by
        rcases eq_or_ne i j with rfl | hij
        · exact hθ i t t' heq hne (add_left_cancel he)
        · have h1 := hK i j hij
          rw [show K i - K j = f t' - f t by linarith [show K i + f t = K j + f t' from he]] at h1
          linarith [abs_sub (f t') (f t), hf1 t, hf1 t']⟩
  have hK01 : ∀ i j : Fin 2, i ≠ j → 3 ≤ |(![3, 0] : Fin 2 → ℝ) i - ![3, 0] j| := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hK10 : ∀ i j : Fin 2, i ≠ j → 3 ≤ |(![0, 3] : Fin 2 → ℝ) i - ![0, 3] j| := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  obtain ⟨r₀, hr₀⟩ := (hg _ hK01).exists_isGap h
  obtain ⟨r₁, hr₁⟩ := (hg _ hK10).exists_isGap h
  set r := min (min r₀ r₁) (1 / 4)
  have hr : 0 < r := lt_min (lt_min hr₀.1 hr₁.1) (by norm_num)
  have hgap₀ := hr₀.mono hr ((min_le_left _ _).trans (min_le_left _ _))
  have hgap₁ := hr₁.mono hr ((min_le_left _ _).trans (min_le_right _ _))
  -- the single curves
  have hd : ∀ i, IsDiagram J fun _ : Fin 1 => circleCurve (d i) := fun i =>
    h.comp (e := fun _ : Fin 1 => i) (injective_of_subsingleton _)
  have hsame : ∀ {i : Fin 2} {a b : Fin 1} {t t' : ℝ}, SameParam i t i t' → SameParam a t b t' :=
    fun {i a b t t'} hs => ⟨Subsingleton.elim _ _, hs.2⟩
  have hh₁ : ∀ i (k : ℝ), IsHeights (fun _ : Fin 1 => circleCurve (d i)) fun _ t => k + f t :=
    fun i k => ⟨fun _ => contDiff_const.add hfs, fun _ t => congrArg (k + ·) (hfp t),
      fun _ t _ t' heq hne he => hθ i t t' heq (fun hs => hne (hsame hs)) (add_left_cancel he)⟩
  have hg₁ : ∀ i (k : ℝ), IsGap (fun _ : Fin 1 => circleCurve (d i)) (fun _ t => k + f t) r :=
    fun i k => ⟨hr, fun a t b t' heq hne => by
      have := hgap₀.2 i t i t' heq (fun hs => hne (hsame hs))
      simp only [g, add_sub_add_left_eq_sub] at this ⊢
      exact this⟩
  let M : ∀ (i : Fin 2) (k : ℝ), FramedSkein (thickenedOrientation o) a z δ := fun i k =>
    FramedSkein.mk _ a z δ _
      (isBandFamily_liftBands (hd i) (hh₁ i k).contDiff (hh₁ i k).periodic (hg₁ i k))
  have hiso : ∀ i k k', M i k = M i k' := fun i k k' => by
    obtain ⟨B, h1, h2, h3, h4⟩ := exists_liftFamily (hd i) (hh₁ i k) (hh₁ i k') (hg₁ i k)
      (hg₁ i k') fun _ t _ t' _ _ hlt => (add_lt_add_iff_left k').2 ((add_lt_add_iff_left k).1 hlt)
    exact FramedSkein.mk_congr _ a z δ (Quotient.sound (Relation.EqvGen.rel _ _
      ⟨B, Equiv.refl _, fun _ => 1, h1, h2, fun _ => abs_one, h3, fun i s t => by simp [h4]⟩))
  have hmul : ∀ (K : Fin 2 → ℝ) (hK : IsHeights (fun i => circleCurve (d i)) (g K))
      (hgap : IsGap (fun i => circleCurve (d i)) (g K) r) (i j : Fin 2), i ≠ j → K i = 3 →
      K j = 0 → M i 3 * M j 0 = FramedSkein.mk _ a z δ _
        (isBandFamily_liftBands h hK.contDiff hK.periodic hgap) := by
    intro K hK hgap i j hij hi hj
    have habove : ∀ p ∈ bandSet (liftBands (fun _ : Fin 1 => circleCurve (d i))
          (fun _ t => 3 + f t) r),
        ∀ q ∈ bandSet (liftBands (fun _ : Fin 1 => circleCurve (d j)) (fun _ t => 0 + f t) r),
        p.1 = q.1 → q.2 < p.2 := by
      rintro _ ⟨-, s, t, ht, rfl⟩ _ ⟨-, s', t', ht', rfl⟩ -
      simp only [liftBands_apply]
      have h1 := abs_le.1 (hf1 s)
      have h2 := abs_le.1 (hf1 s')
      have h3 : r ≤ 1 / 4 := min_le_right _ _
      have h4 := abs_le.1 ht
      have h5 := abs_le.1 ht'
      nlinarith
    have hb₁ := isBandFamily_liftBands (hd i) (hh₁ i 3).contDiff (hh₁ i 3).periodic (hg₁ i 3)
    have hb₂ := isBandFamily_liftBands (hd j) (hh₁ j 0).contDiff (hh₁ j 0).periodic (hg₁ j 0)
    rw [mul_mk_of_above hb₁ hb₂ habove (hb₁.append hb₂ (Set.disjoint_left.2
      fun p hp hq => lt_irrefl _ (habove p hp p hq rfl)))]
    refine FramedSkein.mk_congr _ a z δ (OrientedLinkClass.mk_eq_of_reindex _ _
      (Equiv.ofBijective ![i, j] (Finite.injective_iff_bijective.1 ?_)) fun k => ?_)
    · intro k l hkl
      fin_cases k <;> fin_cases l <;> simp at hkl ⊢
      exacts [hij hkl, hij hkl.symm]
    · fin_cases k <;> funext p
      · show _ = liftBands _ (g K) r i p
        simp [liftBands_apply, g, hi, Fin.append, Fin.addCases]
      · show _ = liftBands _ (g K) r j p
        simp [liftBands_apply, g, hj, Fin.append, Fin.addCases]
  set V : ℝ × ℝ → LoopAlgebra F := fun p =>
    if heq : circleCurve (d 0) p.1 = circleCurve (d 1) p.2 then
      (if 0 < crossSign o (circleCurve (d 0) p.1) (pathVelocity J (circleCurve (d 0)) p.1)
          (pathVelocity J (circleCurve (d 1)) p.2) then (1 : ℤ) else -1) •
        loopValue N (freeClassOf ((h.curveLoop 0 p.1 rfl).trans (h.curveLoop 1 p.2 heq.symm)))
    else 0 with hVdef
  have hV : ∀ p (heq : circleCurve (d 0) p.1 = circleCurve (d 1) p.2), V p = _ :=
    fun p heq => dif_pos heq
  obtain ⟨c, hc, hcv⟩ := h.exists_oriented_exchange finrank_euclideanSpace_fin N Ψ hΨ hV
    (hg _ hK01) (hg _ hK10)
    (fun t t' _ => by
      have h1 := abs_le.1 (hf1 t); have h2 := abs_le.1 (hf1 t')
      show (0 : ℝ) + f t' < 3 + f t
      linarith)
    (fun t t' _ => by
      have h1 := abs_le.1 (hf1 t); have h2 := abs_le.1 (hf1 t')
      show (0 : ℝ) + f t < 3 + f t'
      linarith)
    (fun i t t' _ _ hlt => (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).1 hlt))
    hgap₀ hgap₁
  have hcore : ∀ i k, FreeLoopClass.mk (ContinuousMap.fst.comp ((isBandFamily_liftBands (hd i)
      (hh₁ i k).contDiff (hh₁ i k).periodic (hg₁ i k)).coreLoop 0)) = ![u, w] i := fun i k => by
    refine Eq.trans (congrArg FreeLoopClass.mk (ContinuousMap.ext fun x => ?_)) (hcls i)
    obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul x
    exact congrArg Prod.fst (IsBandFamily.coreLoop_exp _ 0 s)
  refine ⟨_, _, isBandFamily_liftBands (hd 0) (hh₁ 0 3).contDiff (hh₁ 0 3).periodic (hg₁ 0 3),
    isBandFamily_liftBands (hd 1) (hh₁ 1 0).contDiff (hh₁ 1 0).periodic (hg₁ 1 0), c,
    hcore 0 3, hcore 1 0, ?_, ?_⟩
  · change M 0 3 * M 1 0 - M 1 0 * M 0 3 = _
    rw [← hc]
    refine congrArg₂ (· - ·) (hmul _ (hg _ hK01) hgap₀ 0 1 Fin.zero_ne_one rfl rfl) ?_
    rw [hiso 1 0 3, hiso 0 3 0]
    exact hmul _ (hg _ hK10) hgap₁ 1 0 Fin.zero_ne_one.symm rfl rfl
  · rw [hcv, h.sum_mixedPoints_eq_combinationValue o N hV, loopBracket_eq_classPairing o
      (h.circleVelocity_ne_zero 1) fun s t e =>
        h.linearIndependent_circleVelocity e (Or.inl Fin.zero_ne_one)]
    rw [show curveClass (d 0) = u from hcls 0, show curveClass (d 1) = w from hcls 1]

end Goldman
