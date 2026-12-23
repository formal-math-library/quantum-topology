/-
Sweeps of the part between two walls which are made inside of a third one.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.OneNeck
import Canon.Lemmas.FurtherProofs.Orbifold.Count.FamilyNumbers
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.JoinedNumber
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.ExistsNeck
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.FixedLength
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.JoinedFrames

/-!
# Sweeps inside of a wall

A wall `w` inside of the part between two walls is the boundary of a smaller part, the inside.  A
sweep of the inside, and data on the outside which do not change, are joined in a long neck at `w`.
This is a sweep of the whole part.  Its numbers of solutions are sums of products of those of the
sweep inside and those of the data outside, up to one sign.

## Main definition

* `FurtherProofs.Orbifold.incomingLast`: the order of the ends outside.

## Main result

* `FurtherProofs.Orbifold.WallPart.IsSweep.exists_isSweep`: **sweeps inside of a wall**.
-/

open scoped Manifold ContDiff NNReal
open Manifold Filter Set Module
open FurtherProofs.InstantonKnot (Slab)

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism QuaternionBundle.Ends

variable {N N' J : FloerSlice}

/-- The signs for a neck of even degree without other ends before it. -/
private theorem isUnionDegree (hJ : J.IsEven) {r₀ : Empty ⊕ (Unit ⊕ Unit) → ℕ}
    {r₁ : Unit ⊕ Empty → ℕ} {r₂ : Unit ⊕ (Unit ⊕ Unit) → ℕ} {a : ZMod 2} {a' : (∀ k, (Sum.elim
      (fun _ : Unit => J.datum) (slice (fun _ : Unit => N) fun _ : Unit => N') k).CriticalClass) →
        ZMod 2} :
    LongNeck.IsUnionDegree (N := Empty.elim) Empty.elim (endSign Unit Unit) r₁ r₂ r₀
      (fun _ : Unit => J.degree) (fun k => k.elim)
      (fun k => (Sum.elim (fun _ => N) (fun _ => N') k).degree) (fun _ => a) a'
      fun _ _ y => a * N'.degree (y (.inr ())) where
  joined z x y k t := by
    rw [hJ _, hJ _, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_mul]
  left z x y k := k.elim
  right z x y k t := by
    rcases k with k | k
    · rw [laterSum_eq_zero, laterSum_eq_zero, if_neg (by norm_num [endSign]),
        Function.update_of_ne Sum.inr_ne_inl, CharTwo.add_self_eq_zero, add_zero, add_zero,
        mul_zero]
      · rintro (j | (j | j)) h1 h2
        · exact hJ _
        · exact (h1 rfl).elim
        · norm_num [endSign] at h2
      · rintro (j | (j | j)) h1 h2
        · exact j.elim
        · exact (h1 rfl).elim
        · norm_num [endSign] at h2
    · rw [laterSum_eq_zero, laterSum_eq_zero, if_pos (show endSign Unit Unit (.inr k) = 1 from rfl),
        Function.update_self, zero_add, zero_add, ← mul_add, add_comm, mul_comm]
      · rfl
      · rintro (j | (j | j)) h1 h2
        · exact hJ _
        · norm_num [endSign] at h2
        · exact (h1 rfl).elim
      · rintro (j | (j | j)) h1 h2
        · exact j.elim
        · norm_num [endSign] at h2
        · exact (h1 rfl).elim

/-- The order of the ends outside of a neck: it lists the neck first, and the result is the last of
the incoming ends. -/
def incomingLast : Unit ⊕ (Unit ⊕ Unit) ≃ (Unit ⊕ Unit) ⊕ (Unit ⊕ Empty) :=
  (Equiv.sumAssoc _ _ _).symm.trans ((Equiv.sumComm _ _).sumCongr (Equiv.sumEmpty _ _).symm)

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r c : ℝ} {S : Slab r} {u : Wall F N.datum r} {u' : Wall F N'.datum r}
  {w : Wall F J.datum r} {p : Passage u u'} {L : WallPart (fun _ : Unit => w) fun _ => 1}
  {R : WallPart (N := slice (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
    (Sum.elim (fun _ : Unit => N') noSlice))
    (Sum.rec (Sum.rec (fun _ => u) fun _ => w) (Sum.rec (fun _ => u') fun k => k.elim))
    (endSign (Unit ⊕ Unit) (Unit ⊕ Empty))}
  {B : p.toWallPart.Neck L R w Empty.elim (slice (fun _ : Unit => N) fun _ : Unit => N') Empty.elim
    (endSign Unit Unit) (Equiv.emptySum _ _) (Equiv.sumEmpty _ _) incomingLast}
  {Q : Family L.bundle ℝ} {R₀ : Family R.bundle Unit}

/-- **The numbers of solutions for a long neck** between a family over the line on the inside and
data on the outside. -/
private theorem exists_number_eq (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hJ : J.IsEven)
    (hc : 2 ≤ c) (hr : c + 2 ≤ r) (hS : c ≤ S.lower) (hS' : S.upper + c ≤ 2 * r)
    (hQ : L.IsAlmostComplete Q c) (hR : R.IsAlmostComplete R₀ c) {U : Set ℝ}
    (hU : Q.IsRegularOver L.ends (fun _ _ => ()) U 0)
    {q₀ : Unit → ℕ} (σ : L.ends.SignSystem L.late q₀ (fun _ => J.degree) fun _ => J.signs)
    {q : Unit ⊕ Unit → ℕ} {q' : Unit ⊕ Empty → ℕ} (τ : SignSystem R.ends R.late q q') :
    ∃ χ : ℝ≥0 → ℤˣ, ∀ᶠ t : ℝ≥0 in atTop, ∀ (P : Family p.bundle ℝ) (hP : P.IsOver p.ends p.late),
      (∀ l, B.Joins S t P l Q l R₀ ()) → ∀ x y,
        p.signs.number hP U (limits (fun _ => x) fun _ => y) =
          χ t * (degreeSign (N'.degree y) * ∑ θ : J.Generator,
            σ.number hQ.isIn.toIsOver U (fun _ => θ) *
              τ.number hR.isIn.toIsOver univ (limits (Sum.rec (fun _ => x) fun _ => θ)
                (Sum.rec (fun _ => y) fun k => k.elim))) := by
  have hl := B.isReindexed_leftEnds
  have hr' := B.isReindexed_rightEnds
  have := OrbifoldSpace.sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) R.part
  obtain ⟨τ'⟩ := Bordism.nonempty_signSystem (p.ends.inFrames B.metric_eq_one)
    (p.late.inFrames p.ends B.metric_eq_one) (r := fun _ => 0) (r' := fun _ => 0)
    (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
  obtain ⟨σ', hσ⟩ := SignSystem.exists_isInFrames B.metric_eq_one p.signs τ'
    (Sum.rec (fun _ => N.isRegular) fun _ => N'.isRegular)
  have ht : (p.ends.inFrames B.metric_eq_one).time = p.ends.time := funext fun _ => sub_zero _
  have ht' : B.outerEnds.time = p.ends.time := B.isReindexed_outerEnds.time_eq.trans ht
  let dN : ∀ k : Unit ⊕ Unit, (slice (fun _ : Unit => N) (fun _ : Unit => N') k).CriticalClass →
      ZMod 2 := fun k => (Sum.elim (fun _ => N) (fun _ => N') k).degree
  let oN : ∀ k : Unit ⊕ Unit, (slice (fun _ : Unit => N) (fun _ : Unit => N') k).Signs :=
    fun k => (Sum.elim (fun _ => N) (fun _ => N') k).signs
  let σ₀ := B.isReindexed_outerEnds.signSystem (r := Sum.elim (fun _ => 0) fun _ => 0)
    (r' := fun _ => 0) (d' := Sum.rec (fun k : Empty => k.elim) dN)
    (o₀' := Sum.rec (fun k : Empty => k.elim) oN)
    (Sum.rec (fun k => k.elim) (Sum.rec (fun _ => rfl) fun _ => rfl))
    (Sum.rec (fun k => k.elim) fun _ => .rfl) (Sum.rec (fun k => k.elim) fun _ => .rfl) σ'
  let σ₁ := hl.signSystem (r := q₀) (r' := fun _ => q₀ ())
    (d' := Sum.rec (fun _ : Unit => J.degree) fun k : Empty => k.elim)
    (o₀' := Sum.rec (fun _ : Unit => J.signs) fun k : Empty => k.elim)
    (Sum.rec (fun _ => rfl) fun k => k.elim)
    (Sum.rec (fun _ => .rfl) fun k => k.elim) (Sum.rec (fun _ => .rfl) fun k => k.elim) σ
  let σ₂ := hr'.signSystem (r' := fun k => Sum.elim q q' (incomingLast k))
    (d' := Sum.rec (fun _ : Unit => J.degree) dN) (o₀' := Sum.rec (fun _ : Unit => J.signs) oN)
    (fun _ => rfl) (Sum.rec (fun _ => .rfl) (Sum.rec (fun _ => .rfl) fun _ => .rfl))
    (Sum.rec (fun _ => .rfl) (Sum.rec (fun _ => .rfl) fun _ => .rfl)) τ
  obtain ⟨a', ha'⟩ : ∃ a', B.leftEnds.HasParity Q fun _ => a' := by
    obtain ⟨a', ha'⟩ := exists_hasParity_sum (W := B.leftEnds) (P := Q)
      (d := Sum.rec (fun _ : Unit => J.degree) fun k : Empty => k.elim)
      (hl.isCylindrical hQ.isIn.toIsCylindrical) (Sum.rec (fun _ => J.isRegular) fun k => k.elim)
      (Sum.rec (fun _ => J.hasParity_cylinder) fun k => k.elim)
    refine ⟨a', ?_⟩
    convert ha' using 2 with x
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]
    exact (add_eq_left.2 (hJ _)).symm
  have hNN : ∀ k, (slice (fun _ : Unit => N) (fun _ : Unit => N') k).IsMorse :=
    Sum.rec (fun _ => N.isMorse) fun _ => N'.isMorse
  obtain ⟨a'', ha''⟩ := B.rightEnds.exists_hasParity (P := R₀)
    (Sum.rec (fun _ => J.isRegular) fun k => (hNN k).isRegular)
    (hr'.isCylindrical hR.isIn.toIsCylindrical).isAdapted
    (hr'.isCylindrical hR.isIn.toIsCylindrical).isStraight
  obtain ⟨U'', hU₀, hU'', -⟩ := (hr'.isAlmostComplete hR.isAlmostComplete).exists_isRegularOver
    (hM.hasIndexStep.openPart _) (Sum.rec (fun _ => J.isMorse) hNN)
    (hr'.isCylindrical hR.isIn.toIsCylindrical) (by rw [hr'.time_eq]; exact R.exists_time_pos)
    isCompact_univ
  obtain rfl := univ_subset_iff.1 hU₀
  obtain ⟨χ, hχ⟩ := B.joinsEnds.exists_number_eq B.hasOuterEnds S (l := atTop)
    (a := fun t : ℝ≥0 => (t : ℝ)) (fun t => t.2) (NNReal.tendsto_coe_atTop.2 tendsto_id)
    (Q := p.late.inFrames p.ends B.metric_eq_one) one_pos
    (fun x hx => (p.isLateTerm.le_time x hx).trans_eq (congrFun ht' x).symm)
    (by rw [ht']; exact p.isLateTerm.isLocalOver.stretch _ _)
    (B.isReindexed_outerEnds.isSliceTermAfter_iff.2 fun k =>
      p.ends.isSliceTermAfter_stretch le_rfl B.metric_eq_one (p.isSliceTermAfter k))
    (fun _ => J.isMorse) (fun k => k.elim) hNN (fun _ => J.hasParity_cylinder) (fun k => k.elim)
    (Sum.rec (fun _ => N.hasParity_cylinder) fun _ => N'.hasParity_cylinder)
    (hM.hasIndexStep.openPart _) (hM.hasIndexStep.openPart _)
    (by rw [hl.time_eq]; exact L.exists_time_pos) (by rw [hr'.time_eq]; exact R.exists_time_pos)
    B.canBeJoined σ₀ σ₁ σ₂ (hl.isOver_iff.2 hQ.isIn.toIsOver) (hr'.isOver_iff.2 hR.isIn.toIsOver)
    (fun l x hx => eq_one_of_mem_layeredData (hQ.isIn.mem l).1 (hl.time_eq ▸ hx))
    (fun l x hx => eq_one_of_mem_layeredData (hR.isIn.mem l).1 (hr'.time_eq ▸ hx))
    (hl.isRegularOver hU) hU'' ha' ha'' (isUnionDegree hJ)
  let e : (ℝ × Unit) ≃L[ℝ] ℝ := .prodUnique ℝ ℝ Unit
  have he : InstantonKnot.basisSign e * InstantonKnot.basisSign e = 1 :=
    InstantonKnot.basisSign_mul_self e
  refine ⟨fun t => ⟨InstantonKnot.basisSign e, InstantonKnot.basisSign e, he, he⟩ * χ t, ?_⟩
  filter_upwards [hχ] with t h1 P hP hj x y
  have hPe := hP.comp e.contDiff
  have h2 (l : ℝ × Unit) (x : p.part) := (hj l.1).isStraight t.2 (hQ.isIn.mem l.1).2
    (hR.isIn.mem ()).2 (hP.isStraight l.1 x)
  have hPf := hPe.inFrames_of_isStraight B.metric_eq_one (fun l x => (h2 l x).1) one_pos
    p.isLateTerm.le_time
  have hje (l : ℝ × Unit) : B.Joins S t (P.comp e.contDiff) l Q l.1 R₀ l.2 := hj l.1
  have h3 := h1 _ (B.isReindexed_outerEnds.isOver_iff.2 hPf) (fun l' l'' =>
    (hje (l', l'')).isJoinedAt_lengthened t.2 (by linarith) hr hS hS'
      (hl.isCylindricalAfter hQ.isCylindricalAfter) (hr'.isCylindricalAfter hR.isCylindricalAfter))
    (fun k => k.elim) (limits (fun _ => x) fun _ => y)
  have h4 : σ₀.number (B.isReindexed_outerEnds.isOver_iff.2 hPf) (U ×ˢ univ)
      (Sum.rec (fun k => k.elim) (limits (fun _ => x) fun _ => y)) =
        p.signs.number hPe (U ×ˢ univ) (limits (fun _ => x) fun _ => y) :=
    (B.isReindexed_outerEnds.number_signSystem _ _ _ σ' _ _
      (Sum.rec (fun k => k.elim) fun _ => .rfl)).trans
        (hσ.number_eq hPe hPf (fun l x c hc => (h2 l x).2 c hc) _ _)
  have h5 := p.signs.number_comp hP e U (limits (fun _ => x) fun _ => y)
  have h6 : e ⁻¹' U = U ×ˢ univ := by
    ext z
    exact (and_iff_left trivial).symm
  rw [h6] at h5
  have h7 := h5.symm.trans (h4.symm.trans h3)
  rw [Units.val_mul, mul_assoc]
  refine ((one_mul _).symm.trans ((congrArg (· * _) he.symm).trans (mul_assoc _ _ _))).trans
    (congrArg (_ * ·) (h7.trans (congrArg (_ * ·) ?_)))
  refine ((finsum_comp_equiv (Equiv.funUnique Unit J.Generator).symm).symm.trans
    (finsum_eq_sum_of_fintype _)).trans ((Finset.sum_congr rfl fun θ _ => ?_).trans
      (Finset.mul_sum _ _ _).symm)
  have h8 : σ₁.number (hl.isOver_iff.2 hQ.isIn.toIsOver) U (Sum.rec
      ((Equiv.funUnique Unit J.Generator).symm θ) fun k => k.elim) =
        σ.number hQ.isIn.toIsOver U fun _ => θ :=
    hl.number_signSystem _ _ _ σ _ _ (Sum.rec (fun _ => .rfl) fun k => k.elim)
  have h9 : σ₂.number (hr'.isOver_iff.2 hR.isIn.toIsOver) univ (Sum.rec
      ((Equiv.funUnique Unit J.Generator).symm θ) (limits (fun _ => x) fun _ => y)) =
        τ.number hR.isIn.toIsOver univ (limits (Sum.rec (fun _ => x) fun _ => θ)
          (Sum.rec (fun _ => y) fun k => k.elim)) :=
    hr'.number_signSystem _ _ _ τ _ _ (Sum.rec (fun _ => .rfl) (Sum.rec (fun _ => .rfl)
      fun _ => .rfl))
  refine (congrArg (_ * ·) (congrArg₂ (· * ·) h8 h9)).trans ?_
  by_cases h10 : σ.number hQ.isIn.toIsOver U (fun _ => θ) = 0
  · rw [h10, zero_mul, mul_zero, mul_zero]
  · obtain rfl : a' = 1 := (ha'.eq_of_number_ne_zero (fun z hz => hz.1)
      (h8.trans_ne h10)).trans (by rw [finrank_self, finrank_zero_of_subsingleton]; rfl)
    rw [one_mul]
    exact congrArg (· * _) ((by decide : ∀ a : ZMod 2, ((-1) ^ a.val : ℤ) = degreeSign a) _)

section End

variable {H : SliceDatum (𝓡 3)} {v : Wall F H r} {I : WallPart (fun _ : Unit => v) fun _ => 1}
  {A : WallPart (N := Sum.elim (fun _ : Unit => H) fun _ : Unit => J.datum)
    (Sum.rec (fun _ => v) fun _ => w) (Sum.elim (fun _ => -1) fun _ => 1)}
  {k : L.Neck I A v Empty.elim (fun _ : Unit => J.datum) Empty.elim (fun _ => 1)
    (Equiv.emptySum _ _) (Equiv.sumEmpty _ _) (Equiv.refl _)}
  {O : WallPart (N := Sum.elim (fun _ : Unit => H) (slice (fun _ : Unit => N) fun _ : Unit => N'))
    (Sum.rec (fun _ => v) (Sum.rec (fun _ => u) fun _ => u'))
    (Sum.elim (fun _ => -1) (endSign Unit Unit))}
  {V : Family I.bundle Unit} {V₁ : Family A.bundle Unit}

/-- One end of a sweep inside of the wall `w`. -/
private theorem eventually_exists_end
    (n : p.toWallPart.Neck I O v Empty.elim (slice (fun _ : Unit => N) fun _ : Unit => N')
      Empty.elim (endSign Unit Unit) (Equiv.emptySum _ _) (Equiv.sumEmpty _ _) (Equiv.refl _))
    (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hH : H.IsMorse) (hw : w.AreApart u 1 (-1))
    (hw' : w.AreApart u' 1 1) (hv : v.AreApart w 1 1) (hc : 2 ≤ c) (hr : c + 7 ≤ r)
    (hS : c + 5 ≤ S.lower) (hS' : S.upper + (c + 5) ≤ 2 * r) (hV : I.IsAlmostComplete V c)
    (hVd : V.HasDimensionsAlong I.ends ⊤ 1) (hV₁ : A.IsAlmostComplete V₁ c)
    (hR : R.IsAlmostComplete R₀ c) (e : ℝ ≃L[ℝ] ℝ)
    (hQ : ∀ᶠ t in atTop, k.Joins S t Q (e t) V () V₁ ()) :
    ∀ᶠ t in atTop, ∀ P : Family p.bundle ℝ, P.IsOver p.ends p.late →
      (∀ l, B.Joins S t P l Q l R₀ ()) → (∃ Z, O.IsAlmostComplete Z (c + 5) ∧
        ∀ᶠ t in atTop, n.Joins S t P (e t) V () Z ()) ∧
          P.HasDimensionsAlong p.ends (map e atTop) 1 := by
  have := J.connectedSpace.toNonempty
  have hN : ∀ k, (slice (fun _ : Unit => N) (fun _ : Unit => N') k).IsMorse :=
    Sum.rec (fun _ => N.isMorse) fun _ => N'.isMorse
  obtain ⟨D⟩ : Nonempty (O.Neck A R w (fun _ : Unit => H) (slice (fun _ : Unit => N)
      fun _ : Unit => N') (fun _ => -1) (endSign Unit Unit) (Equiv.refl _) (Equiv.sumComm _ _)
        incomingLast) :=
    O.nonempty_neck A R (by linarith) (Sum.rec (fun _ => rfl) fun _ => rfl)
      (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl)
      (Sum.rec (fun _ => rfl) fun _ => rfl)
      (Sum.rec (fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl))
      (Sum.rec (fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl)) .rfl (fun _ => .rfl) .rfl
      (Sum.rec (fun _ => .rfl) fun _ => .rfl) (fun _ => hv.symm)
      (Sum.rec (fun _ => hw) fun _ => hw')
  exact D.eventually_exists_end (A := B) (B := k) (C := n) hv hH J.isMorse hM hN
    (Sum.rec (fun _ => hH) fun _ => J.isMorse) (Sum.rec (fun _ => hH) hN) hc hr hS hS' hV hVd hV₁ hR
    e hQ

end End

/-- **Sweeps inside of a wall.**  A sweep of the inside of the wall `w` and data on the outside give
a sweep of the part between two walls `u` and `u'`, with the same data at its ends.  Its numbers of
solutions are sums of products, up to one sign. -/
theorem WallPart.IsSweep.exists_isSweep {H H' : SliceDatum (𝓡 3)} {v : Wall F H r}
    {v' : Wall F H' r}
    -- the inside of the wall `w`
    {I : WallPart (fun _ : Unit => v) fun _ => 1} {I' : WallPart (fun _ : Unit => v') fun _ => 1}
    {A : WallPart (N := Sum.elim (fun _ : Unit => H) fun _ : Unit => J.datum)
      (Sum.rec (fun _ => v) fun _ => w) (Sum.elim (fun _ => -1) fun _ => 1)}
    {A' : WallPart (N := Sum.elim (fun _ : Unit => H') fun _ : Unit => J.datum)
      (Sum.rec (fun _ => v') fun _ => w) (Sum.elim (fun _ => -1) fun _ => 1)}
    {k : L.Neck I A v Empty.elim (fun _ : Unit => J.datum) Empty.elim (fun _ => 1)
      (Equiv.emptySum _ _) (Equiv.sumEmpty _ _) (Equiv.refl _)}
    {k' : L.Neck I' A' v' Empty.elim (fun _ : Unit => J.datum) Empty.elim (fun _ => 1)
      (Equiv.emptySum _ _) (Equiv.sumEmpty _ _) (Equiv.refl _)}
    {V : Family I.bundle Unit} {V' : Family I'.bundle Unit} (hQ : L.IsSweep k k' S V V' Q c)
    -- the outside of the walls `v` and `v'`
    {O : WallPart (N := Sum.elim (fun _ : Unit => H) (slice (fun _ : Unit => N)
      fun _ : Unit => N')) (Sum.rec (fun _ => v) (Sum.rec (fun _ => u) fun _ => u'))
      (Sum.elim (fun _ => -1) (endSign Unit Unit))}
    {O' : WallPart (N := Sum.elim (fun _ : Unit => H') (slice (fun _ : Unit => N)
      fun _ : Unit => N')) (Sum.rec (fun _ => v') (Sum.rec (fun _ => u) fun _ => u'))
      (Sum.elim (fun _ => -1) (endSign Unit Unit))}
    (n : p.toWallPart.Neck I O v Empty.elim (slice (fun _ : Unit => N) fun _ : Unit => N')
      Empty.elim (endSign Unit Unit) (Equiv.emptySum _ _) (Equiv.sumEmpty _ _) (Equiv.refl _))
    (n' : p.toWallPart.Neck I' O' v' Empty.elim (slice (fun _ : Unit => N) fun _ : Unit => N')
      Empty.elim (endSign Unit Unit) (Equiv.emptySum _ _) (Equiv.sumEmpty _ _) (Equiv.refl _))
    -- the outside of the wall `w`
    (hR : R.IsAlmostComplete R₀ c)
    (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hJ : J.IsEven) (hH : H.IsMorse)
    (hH' : H'.IsMorse) (hw : w.AreApart u 1 (-1)) (hw' : w.AreApart u' 1 1)
    (hv : v.AreApart w 1 1) (hv' : v'.AreApart w 1 1) (hc : 2 ≤ c) (hr : c + 7 ≤ r)
    (hS : c + 5 ≤ S.lower) (hS' : S.upper + (c + 5) ≤ 2 * r) (hV : I.IsComplete V c)
    (hVd : V.HasDimensionsAlong I.ends ⊤ 1) (hV' : I'.IsComplete V' c)
    (hVd' : V'.HasDimensionsAlong I'.ends ⊤ 1) {q₀ : Unit → ℕ}
    (σ : L.ends.SignSystem L.late q₀ (fun _ => J.degree) fun _ => J.signs) {q : Unit ⊕ Unit → ℕ}
    {q' : Unit ⊕ Empty → ℕ} (τ : Bordism.SignSystem R.ends R.late q q') :
    ∃ (P : Family p.bundle ℝ) (hP : p.IsSweep n n' S V V' P (c + 5)) (s : ℤˣ), ∀ x y,
      p.signs.number hP.isAlmostComplete.isIn.toIsOver univ (limits (fun _ => x) fun _ => y) =
        s * (degreeSign (N'.degree y) * ∑ θ : J.Generator,
          σ.number hQ.isAlmostComplete.isIn.toIsOver univ (fun _ => θ) *
            τ.number hR.isIn.toIsOver univ (limits (Sum.rec (fun _ => x) fun _ => θ)
              (Sum.rec (fun _ => y) fun k => k.elim))) := by
  obtain ⟨Q₁, hQ₁, h1⟩ := hQ.exists_joins
  obtain ⟨Q₂, hQ₂, h2⟩ := hQ.exists_joins_neg
  have := J.connectedSpace.toNonempty
  have hN : ∀ k, (slice (fun _ : Unit => N) (fun _ : Unit => N') k).IsMorse :=
    Sum.rec (fun _ => N.isMorse) fun _ => N'.isMorse
  obtain ⟨B⟩ : Nonempty (p.toWallPart.Neck L R w Empty.elim (slice (fun _ : Unit => N)
      fun _ : Unit => N') Empty.elim (endSign Unit Unit) (Equiv.emptySum _ _) (Equiv.sumEmpty _ _)
        incomingLast) :=
    p.toWallPart.nonempty_neck L R (by linarith) (Sum.rec (fun k => k.elim) fun _ => rfl)
      (Sum.rec (fun k => k.elim) fun _ => rfl) (Sum.rec (fun _ => rfl) fun k => k.elim)
      (Sum.rec (fun _ => rfl) fun k => k.elim)
      (Sum.rec (fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl))
      (Sum.rec (fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl)) .rfl (fun k => k.elim) .rfl
      (Sum.rec (fun _ => .rfl) fun _ => .rfl) (fun k => k.elim) (Sum.rec (fun _ => hw) fun _ => hw')
  have := OrbifoldSpace.sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) L.part
  have := OrbifoldSpace.sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) p.part
  obtain ⟨U, -, hU, hU'⟩ := hQ.isAlmostComplete.isAlmostComplete.exists_isRegularOver
    (hM.hasIndexStep.openPart _) (fun _ => J.isMorse) hQ.isAlmostComplete.isIn.toIsCylindrical
    L.exists_time_pos isCompact_empty
  obtain ⟨χ, hχ⟩ := exists_number_eq (B := B) hM hJ hc (by linarith) (by linarith) (by linarith)
    hQ.isAlmostComplete hR hU σ τ
  have h4 := eventually_exists_end (B := B) n hM hH hw hw' hv hc hr hS hS' hV.isAlmostComplete hVd
    hQ₁ hR (.refl ℝ ℝ) h1
  have h5 := eventually_exists_end (B := B) n' hM hH' hw hw' hv' hc hr hS hS' hV'.isAlmostComplete
    hVd' hQ₂ hR (.neg ℝ) h2
  obtain ⟨t, h3, ⟨P, k1, k2, k3, k4, k5⟩, h4, h5⟩ := (hχ.and ((NNReal.tendsto_coe_atTop.2
    tendsto_id).eventually ((B.eventually_exists_joins S hM J.isMorse hN hc (by linarith)
      (by linarith) (by linarith) hQ.isAlmostComplete hR hU hU').and (h4.and h5)))).exists
  obtain ⟨h6, h7⟩ := h4 P k1.toIsOver k3
  obtain ⟨h8, h9⟩ := h5 P k1.toIsOver k3
  have h10 : P.HasDimensionsAlong p.ends (cocompact ℝ) 1 := by
    refine (Family.HasDimensionsAlong.iSup (β := Bool) (ℱ := fun b => cond b (map
      (ContinuousLinearEquiv.refl ℝ ℝ) atTop) (map (ContinuousLinearEquiv.neg ℝ) atTop))
        (Bool.rec h9 h7)).mono ?_ le_rfl
    rw [cocompact_eq_atBot_atTop, iSup_bool_eq, sup_comm]
    exact sup_le_sup (le_of_eq map_id.symm) (le_of_eq map_neg_atTop.symm)
  refine ⟨P, ⟨⟨k1, k2, k4, h10⟩, h6, h8⟩, χ t, fun x y => ?_⟩
  refine (p.signs.number_univ_eq k1.toIsOver hN (h10.principal (hM.hasIndexStep.openPart _) hN
    k1.toIsCylindrical p.exists_time_pos hU.isOpen.isClosed_compl k5) _).trans
      ((h3 P k1.toIsOver k3 x y).trans ?_)
  simp only [σ.number_univ_eq hQ.isAlmostComplete.isIn.toIsOver (fun _ => J.isMorse) hU']

end FurtherProofs.Orbifold
