/-
Data which are linked by a path without solutions of small dimension.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.RegularCylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NearSolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.RigidPaths

/-!
# Linked data

Two data are linked if there is a path from one to the other all of whose solutions have a positive
dimension.  This relation is symmetric and transitive, and the number of solutions on a regular path
between linked data is homotopic to zero.

## Main definition

* `FurtherProofs.InstantonKnot.Family.AreLinked`: the relation.

## Main results

* `FurtherProofs.InstantonKnot.Family.AreLinked.symm`,
  `FurtherProofs.InstantonKnot.Family.AreLinked.trans`: it is symmetric and transitive.
* `FurtherProofs.InstantonKnot.Bordism.IsPathNumber.exists_eq_of_areLinked`: the number of
  solutions between linked data.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace Family

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- **The data `p` and `q` are linked** by a path in `𝒟` all of whose solutions have a positive
dimension.  At connections the path begins with `p` and ends with `q`. -/
def AreLinked (W : F.Ends N ε) (Q : Perturbation F)
    (𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))) (p q : Family F Unit) : Prop :=
  ∃ P : Family F ℝ, P.IsIn W Q 𝒟 ∧ P.HasDimensionsFrom W univ 1 ∧
    (∀ t ≤ 0, P.CoincidesAt t p ()) ∧ ∀ t ≥ 1, P.CoincidesAt t q ()

/-- Other data which agree with linked ones at connections. -/
theorem AreLinked.congr {W : F.Ends N ε} {Q : Perturbation F}
    {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))} {p q p' q' : Family F Unit}
    (h : AreLinked W Q 𝒟 p q) (hp : p.CoincidesAt () p' ()) (hq : q.CoincidesAt () q' ()) :
    AreLinked W Q 𝒟 p' q' := by
  obtain ⟨P, hP, hd, h0, h1⟩ := h
  exact ⟨P, hP, hd, fun t ht => (h0 t ht).trans hp, fun t ht => (h1 t ht).trans hq⟩

variable [J.Boundaryless] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [Finite κ]
  {W : F.Ends N ε} {Q : Perturbation F}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))} {p q s : Family F Unit}
  (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3) (hN : ∀ k, (N k).IsMorse)
  (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
include hE hE' hN hW

/-- The dimensions of solutions only depend on the metric, the terms at connections and the number
of parameters. -/
theorem HasDimensionsFrom.of_coincidesAt {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ']
    {P : Family F Λ} {P' : Family F Λ'} {l : Λ} {l' : Λ'} {m : ℤ}
    (h : P.HasDimensionsFrom W {l} m) (hP : P.IsCylindrical W) (hP' : P'.IsCylindrical W)
    (hl : P'.CoincidesAt l' P l) :
    P'.HasDimensionsFrom W {l'} (m + finrank ℝ Λ' - finrank ℝ Λ) := by
  have (k : κ) := (hN k).connectedSpace
  obtain ⟨δ, -, h1⟩ :=
    hP.exists_hasDimensionsFrom hE hE' hN hW h (isRigidOn_empty P l) 0 Λ'
  refine h1.self_of_nhds P' l' ∅ hP' hl.1 (empty_subset _) (by simp) fun A hA =>
    ⟨fun y _ => congrFun (hl.2 A hA) y, fun y => ?_⟩
  rw [hl.2 A hA, sub_self, norm_zero]
  exact le_rfl

/-- On paths the dimensions are the same. -/
private theorem HasDimensionsFrom.of_path {P P' : Family F ℝ} {t t' : ℝ} {U : Set ℝ}
    (h : P.HasDimensionsFrom W U 1) (ht : t ∈ U) (hP : P.IsCylindrical W) (hP' : P'.IsCylindrical W)
    (htt' : P'.CoincidesAt t' P t) : P'.HasDimensionsFrom W {t'} 1 := by
  have h1 : P.HasDimensionsFrom W {t} 1 := fun x d z hz hzt => h z hz (by rwa [hzt])
  simpa using h1.of_coincidesAt hE hE' hN hW hP hP' htt'

/-- **Data at the ends of a path** on an interval are linked. -/
theorem IsIn.areLinked {P : Family F ℝ} (hP : P.IsIn W Q 𝒟) {a b : ℝ} (hab : a ≤ b)
    (hd : P.HasDimensionsFrom W (Icc a b) 1) (hp : P.CoincidesAt a p ())
    (hq : P.CoincidesAt b q ()) : AreLinked W Q 𝒟 p q := by
  let f (t : ℝ) : ℝ := a + (b - a) * Real.smoothTransition t
  have hf : ContDiff ℝ ∞ f := contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  have h01 (t : ℝ) : f t ∈ Icc a b := by
    have h1 := Real.smoothTransition.nonneg t
    have h2 := Real.smoothTransition.le_one t
    constructor <;> dsimp only [f] <;> nlinarith
  refine ⟨P.comp hf, hP.comp hf, fun x d z hz _ => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact hd.of_path hE hE' hN hW (h01 z.1) hP.toIsCylindrical (hP.comp hf).toIsCylindrical
      (P.agreesAt_comp hf z.1).coincidesAt z hz rfl
  · have h1 : f t = a := by simp [f, Real.smoothTransition.zero_of_nonpos ht]
    exact (P.agreesAt_comp hf t).coincidesAt.trans (h1 ▸ hp)
  · have h1 : f t = b := by simp [f, Real.smoothTransition.one_of_one_le ht]
    exact (P.agreesAt_comp hf t).coincidesAt.trans (h1 ▸ hq)

namespace AreLinked

/-- The relation is symmetric. -/
theorem symm (h : AreLinked W Q 𝒟 p q) : AreLinked W Q 𝒟 q p := by
  obtain ⟨P, hP, hd, h0, h1⟩ := h
  have hf : ContDiff ℝ ∞ fun t : ℝ => 1 - t := contDiff_const.sub contDiff_id
  refine (hP.comp hf).areLinked hE hE' hN hW zero_le_one (fun x d z hz _ => ?_)
    ((P.agreesAt_comp hf 0).coincidesAt.trans (h1 _ (by norm_num)))
    ((P.agreesAt_comp hf 1).coincidesAt.trans (h0 _ (by norm_num)))
  exact hd.of_path hE hE' hN hW (mem_univ _) hP.toIsCylindrical (hP.comp hf).toIsCylindrical
    (P.agreesAt_comp hf z.1).coincidesAt z hz rfl

/-- **The relation is transitive.** -/
theorem trans (h𝒟 : ∀ {G τ τ'}, (G, τ) ∈ 𝒟 → (∀ A, F.IsConnection A → τ' A = τ A) → (G, τ') ∈ 𝒟)
    (h : AreLinked W Q 𝒟 p q) (h' : AreLinked W Q 𝒟 q s) : AreLinked W Q 𝒟 p s := by
  obtain ⟨P, hP, hd, h0, h1⟩ := h
  obtain ⟨P', hP', hd', h0', h1'⟩ := h'
  have hf : ContDiff ℝ ∞ fun t : ℝ => 4 * t := contDiff_const.mul contDiff_id
  have hf' : ContDiff ℝ ∞ fun t : ℝ => 4 * t - 3 := hf.sub contDiff_const
  let ψ (t : ℝ) : ℝ := Real.smoothTransition (3 * t - 1)
  have hψ : ContDiff ℝ ∞ ψ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hψ0 {t : ℝ} (ht : t ≤ 1 / 3) : ψ t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hψ1 {t : ℝ} (ht : 2 / 3 ≤ t) : ψ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  -- in the middle both paths are at `q`
  have h2 {t : ℝ} (ht : 1 / 4 ≤ t) (ht' : t ≤ 3 / 4) : (P.comp hf).CoincidesAt t (P'.comp hf') t :=
    (h1 _ (by linarith)).trans (h0' _ (by linarith)).symm
  obtain ⟨R, hR, hR'⟩ := exists_mean (hP.comp hf).toIsOver (hP'.comp hf').toIsOver hψ
    (fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩) (χ := fun _ => 1)
    contDiff_const fun t _ => by
      rcases lt_or_ge t (1 / 3) with ht | ht
      · exact .inl (eventually_of_mem (Iio_mem_nhds ht) fun u hu => hψ0 (le_of_lt hu))
      rcases lt_or_ge (2 / 3) t with ht' | ht'
      · exact .inr (.inl (eventually_of_mem (Ioi_mem_nhds ht') fun u hu => hψ1 (le_of_lt hu)))
      · exact .inr (.inr (eventually_of_mem (Ioo_mem_nhds (a := 1 / 4) (b := 3 / 4) (by linarith)
          (by linarith)) fun u hu => (h2 hu.1.le hu.2.le).1))
  have h3 (t A x) : R.term t A x =
      (1 - ψ t) • (P.comp hf).term t A x + ψ t • (P'.comp hf').term t A x := by
    rw [(hR' t).2]
    module
  have h4 {t : ℝ} (ht : t ≤ 3 / 4) (h : ψ t = 0 ∨ 1 / 4 ≤ t) : R.CoincidesAt t (P.comp hf) t := by
    rcases h with h | h
    · exact ⟨MetricFrame.Stretch.ext (funext fun x => by simp [(hR' t).1, h]), fun A _ =>
        funext fun x => by simp [h3, h]⟩
    · obtain ⟨h5, h6⟩ := h2 h ht
      refine ⟨MetricFrame.Stretch.ext (funext fun x => ?_), fun A hA => funext fun x => ?_⟩
      · rw [(hR' t).1, ← h5, ← add_smul, sub_add_cancel, one_smul]
      · rw [h3, ← h6 A hA, ← add_smul, sub_add_cancel, one_smul]
  have h5 {t : ℝ} (ht : 2 / 3 ≤ t) : R.CoincidesAt t (P'.comp hf') t :=
    ⟨MetricFrame.Stretch.ext (funext fun x => by simp [(hR' t).1, hψ1 ht]), fun A _ =>
      funext fun x => by simp [h3, hψ1 ht]⟩
  have h6 (t : ℝ) : R.CoincidesAt t (P.comp hf) t ∨ R.CoincidesAt t (P'.comp hf') t := by
    rcases le_total t (2 / 3) with ht | ht
    · exact .inl (h4 (by linarith) ((le_total t (1 / 3)).imp hψ0 fun h => by linarith))
    · exact .inr (h5 ht)
  have hR𝒟 : R.IsIn W Q 𝒟 := ⟨hR, fun t => by
    rcases h6 t with h | h
    · exact h.1 ▸ h𝒟 ((hP.comp hf).mem t) h.2
    · exact h.1 ▸ h𝒟 ((hP'.comp hf').mem t) h.2⟩
  refine hR𝒟.areLinked hE hE' hN hW zero_le_one (fun x d z hz _ => ?_)
    ((h4 (by norm_num) (.inl (hψ0 (by norm_num)))).trans (h0 _ (by norm_num)))
    ((h5 (by norm_num)).trans (h1' _ (by norm_num)))
  rcases h6 z.1 with h | h
  · exact hd.of_path hE hE' hN hW (mem_univ _) hP.toIsCylindrical hR.toIsCylindrical
      (h.trans (P.agreesAt_comp hf z.1).coincidesAt) z hz rfl
  · exact hd'.of_path hE hE' hN hW (mem_univ _) hP'.toIsCylindrical hR.toIsCylindrical
      (h.trans (P'.agreesAt_comp hf' z.1).coincidesAt) z hz rfl

end AreLinked

end Family

namespace Bordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {N : ι → FloerSlice} {N' : κ → FloerSlice} {W : F.Ends (slice N N') (endSign ι κ)}
  {Q : Perturbation F} {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r : ι → ℕ} {r' : κ → ℕ}
  {σ : SignSystem W Q o₀ r r'} {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}
  {p q : Family F Unit}

/-- **The numbers on regular paths** between linked data are homotopic to zero. -/
theorem IsPathNumber.exists_eq_of_areLinked {a : Entries N N'} (ha : IsPathNumber σ 𝒟 p q a)
    (h : ComparisonLaws σ 𝒟)
    (h𝒟 : ∀ {G τ τ'}, (G, τ) ∈ 𝒟 → (∀ A, F.IsConnection A → τ' A = τ A) → (G, τ') ∈ 𝒟)
    (hE : finrank ℝ E = 4)
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hpq : Family.AreLinked W Q 𝒟 p q) :
    ∃ K : Entries N N', a = K.differentialRight r - K.differentialLeft r' := by
  obtain ⟨P, hP, hd, h0, h1⟩ := hpq
  have hf : ContDiff ℝ ∞ fun z : Unit × ℝ => z.2 + 1 / 2 := contDiff_snd.add contDiff_const
  have hN (k : ι ⊕ κ) : (slice N N' k).IsMorse := (Sum.elim N N' k).isMorse
  have h2 (z : (Unit × ℝ) × (M → FormSpace)) {x} {d : ℤ}
      (hz : z ∈ ((P.comp hf).problem fun _ _ => ()).solutions
        (W.ofDimension ((P.comp hf).problem fun _ _ => ()) x d)) : 1 ≤ d := by
    have h3 : P.HasDimensionsFrom W {z.1.2 + 1 / 2} 1 := fun x d w hw _ => hd w hw (mem_univ _)
    have h4 := h3.of_coincidesAt hE (by simp) hN hW hP.toIsCylindrical
      (hP.comp hf).toIsCylindrical (P.agreesAt_comp hf z.1).coincidesAt z hz rfl
    rwa [finrank_prod, finrank_zero_of_subsingleton, zero_add, add_sub_cancel_right] at h4
  have h5 {t : ℝ} (ht : t ≤ -1) : ∀ᶠ m in 𝓝 ((), t), (P.comp hf).CoincidesAt m p () := by
    have h6 : ((), t).2 < (-1 / 2 : ℝ) := by
      dsimp only
      linarith
    exact (continuous_snd.continuousAt.eventually_lt_const h6).mono fun m hm =>
      (P.agreesAt_comp hf m).coincidesAt.trans (h0 _ (by linarith))
  have h6 {t : ℝ} (ht : t ≥ 1) : ∀ᶠ m in 𝓝 ((), t), (P.comp hf).CoincidesAt m q () := by
    have h6 : (1 / 2 : ℝ) < ((), t).2 := by
      dsimp only
      linarith
    exact (continuous_snd.continuousAt.eventually_const_lt h6).mono fun m hm =>
      (P.agreesAt_comp hf m).coincidesAt.trans (h1 _ (by linarith))
  obtain ⟨K, hK⟩ := ha.exists_sub_eq h h𝒟 (hP.comp hf) (fun t => h5) (fun t => h6)
    (fun t _ => mem_univ _) fun x z hz L hL hF hk => by
      have := h2 z ⟨hz.1, hz.2.1, L, hL, hF, rfl⟩
      omega
  refine ⟨K, hK ▸ (sub_eq_self.2 (funext₂ fun x y => Int.cast_eq_zero.2 ?_)).symm⟩
  refine finsum_eq_zero_of_forall_eq_zero fun c => if_neg fun hc => ?_
  have := h2 c.out.1 ⟨c.out.2.1, c.out.2.2.1, hc.hasDimension⟩
  omega

end Bordism

end FurtherProofs.InstantonKnot
