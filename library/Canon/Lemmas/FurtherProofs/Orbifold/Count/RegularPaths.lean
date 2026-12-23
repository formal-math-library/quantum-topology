/-
Regular paths of metrics and perturbations over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Paths
import Canon.Lemmas.FurtherProofs.Orbifold.Count.SidesOfFamily

/-!
# Regular paths over orbifolds

A class of data, each a metric and a perturbation, is ample if its members are joined by paths, and
if families of them become regular by changes in a compact set of parameters.  Then two regular data
are joined by a regular path.

## Main definitions

* `FurtherProofs.Orbifold.Family.IsRegularIn P W Q 𝒟 k`: families with values in `𝒟` which are
  regular up to the dimension `k`.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsAmple W Q 𝒟`: ample classes.
* `FurtherProofs.Orbifold.Family.IsPathTo P p q`: the family `P` is a path from `p` to `q`.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsAmple.exists_isPathTo`: regular paths exist.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter Metric
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The metrics and perturbations of the family `P` belong to `𝒟`, and the solutions are regular up
to the dimension `k`. -/
structure Family.IsRegularIn {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (P : Family F Λ)
    (W : F.Ends N ε) (Q : Perturbation F)
    (𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))) (k : ℤ) : Prop
    extends P.IsIn W Q 𝒟 where
  isRegularTo (x) : (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} k

/-- The data in `𝒟` are joined by paths, and families of them become regular by changes in a compact
set of parameters, which keep them where they are regular already. -/
structure QuaternionBundle.Ends.IsAmple (W : F.Ends N ε) (Q : Perturbation F)
    (𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))) : Prop where
  isPathClosed : Q.IsPathClosed 𝒟
  exists_isRegularTo : ∀ {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] {P₀ : Family F Λ}, P₀.IsIn W Q 𝒟 → ∀ {U V : Set Λ}, IsOpen U →
      IsCompact (closure U) → IsOpen V → frontier U ⊆ V → ∀ {k : ℤ}, k ≤ 1 →
      (∀ x, (P₀.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ V} k) →
      ∃ P : Family F Λ, P.IsIn W Q 𝒟 ∧ (∃ K ⊆ U, IsCompact K ∧ ∀ l ∉ K, P.AgreesAt l P₀ l) ∧
        ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ closure U} k

/-- The family `P` is a path from the datum `p` to the datum `q`. -/
structure Family.IsPathTo (P : Family F (Unit × ℝ)) (p q : Family F Unit) : Prop where
  agreesAt_left : ∀ t ≤ -1, ∀ᶠ m in 𝓝 ((), t), P.AgreesAt m p ()
  agreesAt_right : ∀ t ≥ 1, ∀ᶠ m in 𝓝 ((), t), P.AgreesAt m q ()

namespace Bordism

/-- Where a family does not depend on the last parameter it is regular if the family without this
parameter is. -/
theorem isRegularTo_singleton {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {R : Family F (Λ × ℝ)} {P : Family F Λ} {z : Λ × ℝ}
    (h : ∀ᶠ m in 𝓝 z, R.AgreesAt m P m.1) {S : Set (M → FormSpace)} {k : ℤ}
    (hr : (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ S} k) {A : M → FormSpace} (hA : A ∈ S) :
    (R.problem fun _ _ => ()).IsRegularTo {(z, A)} (k + 1) := by
  have h1 : (R.problem fun _ _ => ()).AgreesNear ((P.problem fun _ _ => ()).comp Prod.fst) z :=
    h.mono fun m hm => ⟨hm.1, hm.2, rfl⟩
  exact h1.isRegularTo_iff.2 (hr.mono (singleton_subset_iff.2 hA))

/-- Where a regular family does not depend on the last parameter it has no solutions of dimension
zero. -/
theorem not_hasDimension_zero {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {R : Family F (Λ × ℝ)} {P : Family F Λ} {S : Set (M → FormSpace)}
    (hR : (R.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ S} 1) {z : (Λ × ℝ) × (M → FormSpace)}
    (hz : z ∈ (R.problem fun _ _ => ()).solutions {z | z.2 ∈ S})
    (h : ∀ᶠ m in 𝓝 z.1, R.AgreesAt m P m.1) : ¬(R.problem fun _ _ => ()).HasDimension z 0 := by
  intro hd
  have h1 : (R.problem fun _ _ => ()).AgreesNear ((P.problem fun _ _ => ()).comp Prod.fst)
      (z.1.1, z.1.2) := h.mono fun m hm => ⟨hm.1, hm.2, rfl⟩
  have h2 := h1.isRegularTo_iff (k := 0) (A := z.2) |>.1 (hR.mono (singleton_subset_iff.2 hz.2))
  have h3 := h1.hasDimension_iff.1 ((sub_add_cancel (0 : ℤ) 1).symm ▸ hd)
  linarith [h2.nonneg (z := (z.1.1, z.2)) ⟨h1.isSolution_iff.1 hz.1, rfl⟩ h3 (by norm_num)]

end Bordism

open Bordism

variable {W : F.Ends N ε} {Q : Perturbation F} {p q : Family F Unit}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}

/-- The parameters of the solutions of dimension zero on a path. -/
theorem Family.IsPathTo.abs_lt_one {P : Family F (Unit × ℝ)} (h : P.IsPathTo p q)
    {S : Set (M → FormSpace)} (hP : (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ S} 1) {z}
    (hz : z ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ S})
    (h0 : (P.problem fun _ _ => ()).HasDimension z 0) : |z.1.2| < 1 := by
  by_contra! hc
  rcases le_abs.1 hc with hc | hc
  · exact not_hasDimension_zero hP hz (h.agreesAt_right _ hc) h0
  · exact not_hasDimension_zero hP hz (h.agreesAt_left _ (le_neg_of_le_neg hc)) h0

omit [I.Boundaryless] in
/-- The sides of a path. -/
theorem Family.IsPathTo.eventually_agreesAt {P : Family F (Unit × ℝ)} {p : ℤˣ → Family F Unit}
    (h : P.IsPathTo (p (-1)) (p 1)) (i : ℤˣ) (l : Unit) :
    ∀ᶠ m in 𝓝 (l, ((i : ℤ) : ℝ)), P.AgreesAt m (p i) m.1 := by
  rcases Int.units_eq_one_or i with rfl | rfl
  · simpa using h.agreesAt_right 1 le_rfl
  · simpa using h.agreesAt_left (-1) le_rfl

omit [I.Boundaryless] in
/-- **The start of a regular path.**  Near each parameter in `V` it agrees with one of its ends, and
it stays a path if it changes in a compact part of `U`. -/
theorem Family.IsIn.exists_isPathTo_of_agreesAt (hp : p.IsIn W Q 𝒟) (hq : q.IsIn W Q 𝒟)
    (h𝒟 : Q.IsPathClosed 𝒟) : ∃ P₀ : Family F (Unit × ℝ), P₀.IsIn W Q 𝒟 ∧
      range P₀.localTerm ⊆ range p.localTerm ∪ range q.localTerm ∧ ∃ U V : Set (Unit × ℝ),
        IsOpen U ∧ IsCompact (closure U) ∧ IsOpen V ∧ Uᶜ ⊆ V ∧
          ∀ (P : Family F (Unit × ℝ)) (K : Set (Unit × ℝ)), K ⊆ U → IsCompact K →
            (∀ l ∉ K, P.AgreesAt l P₀ l) → P.IsPathTo p q ∧ ∀ l ∈ V, l ∉ K →
              (∀ᶠ m in 𝓝 l, P.AgreesAt m p m.1) ∨ ∀ᶠ m in 𝓝 l, P.AgreesAt m q m.1 := by
  obtain ⟨P₀, hP₀, ht, hP₀'⟩ := exists_homotopy h𝒟 hp hq le_rfl
    fun u hu => absurd hu (by simp [Subsingleton.elim u 0])
  refine ⟨P₀, hP₀, ht, ball 0 (3 / 4), (closedBall 0 (1 / 2))ᶜ, isOpen_ball,
    isBounded_ball.isCompact_closure, isClosed_closedBall.isOpen_compl, fun l hl h => hl ?_,
    fun P K hKU hK hP => ?_⟩
  · exact closedBall_subset_ball (by norm_num) h
  have hK' {l : Unit × ℝ} (hl : l ∉ K) : ∀ᶠ m in 𝓝 l, P.AgreesAt m P₀ m := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hl] using hP
  have hp0 {l : Unit × ℝ} (hl : l ∉ K) (h : l.2 < -1 / 2) : ∀ᶠ m in 𝓝 l, P.AgreesAt m p m.1 := by
    filter_upwards [hK' hl, continuous_snd.continuousAt.eventually_lt_const h] with m h1 h2
    exact h1.trans ((hP₀' m.1 m.2).1 (.inl h2.le))
  have hq0 {l : Unit × ℝ} (hl : l ∉ K) (h : 1 / 2 < l.2) : ∀ᶠ m in 𝓝 l, P.AgreesAt m q m.1 := by
    filter_upwards [hK' hl, continuous_snd.continuousAt.eventually_const_lt h] with m h1 h2
    exact h1.trans ((hP₀' m.1 m.2).2 (.inl h2.le))
  have hn (l : Unit × ℝ) : ‖l‖ = |l.2| := by
    rw [Prod.norm_def, Subsingleton.elim l.1 0, norm_zero, Real.norm_eq_abs]
    exact max_eq_right (abs_nonneg _)
  have hKt {t : ℝ} (ht : 1 ≤ |t|) : ((), t) ∉ K := fun h => by
    have h1 := mem_ball_zero_iff.1 (hKU h)
    rw [hn] at h1
    dsimp only at h1
    linarith
  refine ⟨⟨fun t ht => hp0 (hKt ?_) (by dsimp only; linarith), fun t ht =>
    hq0 (hKt ?_) (by dsimp only; linarith)⟩, fun l hl hlK => ?_⟩
  · exact (le_neg_of_le_neg ht).trans (neg_le_abs t)
  · exact ht.le.trans (le_abs_self t)
  · rw [mem_compl_iff, mem_closedBall_zero_iff, hn, not_le] at hl
    exact (lt_abs.1 hl).symm.imp (fun h => hp0 hlK (by linarith)) (hq0 hlK)

/-- **Two regular data are joined by a regular path.** -/
theorem QuaternionBundle.Ends.IsAmple.exists_isPathTo (h : W.IsAmple Q 𝒟)
    (hp : p.IsRegularIn W Q 𝒟 0) (hq : q.IsRegularIn W Q 𝒟 0) :
    ∃ P : Family F (Unit × ℝ), P.IsRegularIn W Q 𝒟 1 ∧ P.IsPathTo p q := by
  obtain ⟨P₀, hP₀, -, U, V, hU, hUc, hV, hUV, h0⟩ :=
    hp.toIsIn.exists_isPathTo_of_agreesAt hq.toIsIn h.isPathClosed
  have hr {P : Family F (Unit × ℝ)} {l : Unit × ℝ}
      (hl : (∀ᶠ m in 𝓝 l, P.AgreesAt m p m.1) ∨ ∀ᶠ m in 𝓝 l, P.AgreesAt m q m.1) {x}
      {A : M → FormSpace} (hA : A ∈ W.withLimits x) :
      (P.problem fun _ _ => ()).IsRegularTo {(l, A)} 1 :=
    hl.elim (fun hl => isRegularTo_singleton hl (hp.isRegularTo x) hA)
      fun hl => isRegularTo_singleton hl (hq.isRegularTo x) hA
  obtain ⟨P, hP, ⟨K, hKU, hK, hPK⟩, hPr⟩ := h.exists_isRegularTo hP₀ hU hUc hV
    (fun l hl => hUV (hU.frontier_eq ▸ hl).2) le_rfl fun x z hz =>
      hr ((h0 P₀ ∅ (empty_subset U) isCompact_empty fun _ _ => ⟨rfl, rfl⟩).2 _ hz.2.2
        (notMem_empty _)) hz.2.1 z ⟨hz.1, rfl⟩
  have h1 := h0 P K hKU hK hPK
  refine ⟨P, ⟨hP, fun x z hz => ?_⟩, h1.1⟩
  by_cases hzU : z.1 ∈ U
  · exact hPr x z ⟨hz.1, hz.2, subset_closure hzU⟩
  · exact hr (h1.2 _ (hUV hzU) fun h => hzU (hKU h)) hz.2 z ⟨hz.1, rfl⟩

end FurtherProofs.Orbifold
