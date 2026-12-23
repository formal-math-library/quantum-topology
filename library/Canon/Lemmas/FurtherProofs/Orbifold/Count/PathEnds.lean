/-
Paths of metrics and perturbations between data which agree at connections, over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Coincidence
import Canon.Lemmas.FurtherProofs.Orbifold.Count.PathCalculus

/-!
# The ends of paths over orbifolds

Only the terms at connections matter for the equations.  So the number of solutions on a path
belongs to all data which agree with its ends at connections.

## Main definition

* `FurtherProofs.Orbifold.Family.CoincidesAt P l P' l'`: the two families have the same
  metric and the same terms at connections.

## Main results

* `FurtherProofs.Orbifold.Family.IsIn.exists_replaced`: a family is replaced by another one
  for some of the parameters.
* `FurtherProofs.Orbifold.Bordism.IsPathNumber.congr`: other data at the ends of a path.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}

namespace Family

section

variable {Λ Λ' Λ'' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] {P : Family F Λ}
  {P' : Family F Λ'} {P'' : Family F Λ''} {l : Λ} {l' : Λ'} {l'' : Λ''}

/-- The family `P` for the parameter `l` and the family `P'` for the parameter `l'` have the same
metric and the same terms at connections. -/
def CoincidesAt (P : Family F Λ) (l : Λ) (P' : Family F Λ') (l' : Λ') : Prop :=
  P.metric l = P'.metric l' ∧ ∀ A, F.IsConnection A → P.term l A = P'.term l' A

theorem AgreesAt.coincidesAt (h : P.AgreesAt l P' l') : P.CoincidesAt l P' l' :=
  ⟨h.1, fun A _ => congrFun h.2 A⟩

theorem CoincidesAt.symm (h : P.CoincidesAt l P' l') : P'.CoincidesAt l' P l :=
  ⟨h.1.symm, fun A hA => (h.2 A hA).symm⟩

theorem CoincidesAt.trans (h : P.CoincidesAt l P' l') (h' : P'.CoincidesAt l' P'' l'') :
    P.CoincidesAt l P'' l'' := ⟨h.1.trans h'.1, fun A hA => (h.2 A hA).trans (h'.2 A hA)⟩

end

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {Q : Perturbation F} {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P P' : Family F Λ}

/-- **A family is replaced by another one** where the function `ψ` is one.  Where it is not zero the
two agree at connections. -/
theorem IsIn.exists_replaced (h : P.IsIn W Q 𝒟) (h' : P'.IsIn W Q 𝒟)
    (h𝒟 : ∀ {G τ τ'}, (G, τ) ∈ 𝒟 → (∀ A, F.IsConnection A → τ' A = τ A) → (G, τ') ∈ 𝒟) {ψ : Λ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hPP' : ∀ l, ψ l = 0 ∨ P.CoincidesAt l P' l) :
    ∃ R : Family F Λ, R.IsIn W Q 𝒟 ∧
      (∀ r, P.IsCylindricalAfter W r → P'.IsCylindricalAfter W r → R.IsCylindricalAfter W r) ∧
      ∀ l, R.CoincidesAt l P l ∧ (ψ l = 0 → R.AgreesAt l P l) ∧ (ψ l = 1 → R.AgreesAt l P' l) := by
  obtain ⟨R, hR, -, hr, hR'⟩ := exists_mean h.toIsOver h'.toIsOver hψ fun l =>
    (hPP' l).imp_right fun h1 => .inr h1.1
  have h2 (l) : R.CoincidesAt l P l := by
    obtain ⟨h1, h4⟩ := hR' l
    rcases hPP' l with h3 | ⟨h3, h5⟩
    · exact ⟨MetricFrame.Stretch.ext (funext fun x => by simp [h1, h3]), fun A _ =>
        funext fun x => by simp [h4, h3]⟩
    · refine ⟨MetricFrame.Stretch.ext (funext fun x => ?_), fun A hA => funext fun x => ?_⟩
      · rw [h1, ← h3, ← add_smul, sub_add_cancel, one_smul]
      · rw [h4, ← h5 A hA, ← add_smul, sub_add_cancel, one_smul]
  refine ⟨R, ⟨hR, fun l => (h2 l).1 ▸ h𝒟 (h.mem l) (h2 l).2⟩, hr, fun l => ⟨h2 l, fun h3 =>
    ⟨(h2 l).1, funext₂ fun A x => by simp [(hR' l).2, h3]⟩, fun h3 =>
      ⟨MetricFrame.Stretch.ext (funext fun x => by simp [(hR' l).1, h3]),
        funext₂ fun A x => by simp [(hR' l).2, h3]⟩⟩⟩

/-- Families which agree at connections for all parameters have the same equations. -/
theorem coincides [I.Boundaryless] (h : ∀ l, P'.CoincidesAt l P l) :
    (P.problem fun _ _ => ()).Coincides (P'.problem fun _ _ => ()) :=
  ⟨funext fun l => (h l).1, rfl,
    fun l hA hw => (h l).2 _ (hA.1.add (QuaternionBundle.isConnection_toForm hw))⟩

end Family

namespace Bordism

variable [I.Boundaryless] [T2Space M] {ι κ : Type}
  {N : ι → FloerSlice} {N' : κ → FloerSlice} {W : F.Ends (slice N N') (endSign ι κ)}
  {Q : Perturbation F} {r : ι → ℕ} {r' : κ → ℕ}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))} {σ : SignSystem W Q r r'}
  (h𝒟 : ∀ {G τ τ'}, (G, τ) ∈ 𝒟 → (∀ A, F.IsConnection A → τ' A = τ A) → (G, τ') ∈ 𝒟)
include h𝒟

/-- Other data at one end of a path. -/
private theorem exists_replaced {P : Family F (Unit × ℝ)} (hP : P.IsRegularIn W Q 𝒟 1)
    {d d' : Family F Unit} (hd' : d'.IsIn W Q 𝒟) (hdd' : d.CoincidesAt () d' ()) {e : ℝ}
    (he : e * e = 1) (hPd : ∀ t, 1 ≤ e * t → ∀ᶠ m in 𝓝 ((), t), P.AgreesAt m d ()) :
    ∃ (R : Family F (Unit × ℝ)) (hR : R.IsRegularIn W Q 𝒟 1),
      (∀ t, 1 ≤ e * t → ∀ᶠ m in 𝓝 ((), t), R.AgreesAt m d' ()) ∧
        (∀ t, e * t ≤ 0 → ∀ᶠ m in 𝓝 ((), t), R.AgreesAt m P m) ∧ ∀ x y,
          σ.number hR.toIsOver univ (limits x y) = σ.number hP.toIsOver univ (limits x y) := by
  obtain ⟨δ, hδ, hδ1, hPδ⟩ : ∃ δ > 0, δ ≤ 1 ∧ ∀ m, 1 - δ < e * m.2 → P.AgreesAt m d () := by
    obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 (hPd e he.ge)
    refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun m hm => ?_⟩
    rcases le_or_gt 1 (e * m.2) with h2 | h2
    · exact (hPd m.2 h2).self_of_nhds
    · refine h1 ((dist_prod_same_left (x := ())).trans_lt (abs_lt.2 ?_))
      have h3 := min_le_left δ 1
      rcases mul_self_eq_one_iff.1 he with rfl | rfl <;> constructor <;> linarith
  -- the parameters where the family is replaced
  let f (m : Unit × ℝ) : ℝ := (e * m.2 - 1) * (4 / δ) + 2
  have hf : ContDiff ℝ ∞ f := by fun_prop
  have hfδ {m} (hm : 0 ≤ f m) : 1 - δ < e * m.2 := by
    by_contra! hc
    have h1 := mul_le_mul_of_nonneg_right (sub_le_sub_right hc 1) (div_pos four_pos hδ).le
    rw [sub_sub_cancel_left, neg_mul, mul_div_cancel₀ _ hδ.ne'] at h1
    dsimp only [f] at hm
    linarith
  have hf1 {t} (ht : 1 ≤ e * t) : 1 < f ((), t) := by
    have h1 := mul_nonneg (sub_nonneg.2 ht) (div_pos four_pos hδ).le
    dsimp only [f]
    linarith
  have hf0 {t} (ht : e * t ≤ 0) : f ((), t) < 0 := by
    by_contra! hc
    linarith [hfδ hc]
  obtain ⟨R, hR, -, hRP⟩ := hP.toIsIn.exists_replaced
    (hd'.comp (f := fun _ => ()) contDiff_const) h𝒟 (Real.smoothTransition.contDiff.comp hf)
    fun l => (le_or_gt (f l) 0).imp Real.smoothTransition.zero_of_nonpos fun h1 =>
      (hPδ l (hfδ h1.le)).coincidesAt.trans <| hdd'.trans
        (d'.agreesAt_comp contDiff_const l).symm.coincidesAt
  have hR0 {m} (hm : f m < 0) : R.AgreesAt m P m :=
    (hRP m).2.1 (Real.smoothTransition.zero_of_nonpos hm.le)
  have h1 := Family.coincides fun l => (hRP l).1
  refine ⟨R, ⟨hR, fun x => h1.isRegularTo_iff.2 (hP.isRegularTo x)⟩, fun t ht => ?_, fun t ht => ?_,
    fun x y => (h1.number_eq _).trans (finsum_congr fun c => ?_)⟩
  · exact (hf.continuous.continuousAt.eventually_const_lt (hf1 ht)).mono fun m hm =>
      ((hRP m).2.2 (Real.smoothTransition.one_of_one_le hm.le)).trans (d'.agreesAt_comp _ m)
  · exact (hf.continuous.continuousAt.eventually_lt_const (hf0 ht)).mono fun m hm => hR0 hm
  · obtain ⟨hz, hx, -⟩ := c.out.2
    split_ifs with hr
    · have h2 : f c.out.1.1 < 0 := by
        by_contra! hc
        exact not_hasDimension_zero (hP.isRegularTo _) ⟨hz, hx⟩
          (((continuous_const.mul continuous_snd).continuousAt.eventually_const_lt (hfδ hc)).mono
            fun m hm => hPδ m hm) hr.hasDimension
      refine (dif_pos hx).trans (Eq.trans ?_ (dif_pos hx).symm)
      exact σ.sign_eq hR.toIsOver hP.toIsOver (hR0 h2) _ hx _
    · rfl

/-- **The numbers on paths belong to all data which agree with the ends at connections.** -/
theorem IsPathNumber.congr {p q p' q' : Family F Unit} {a : Entries N N'}
    (ha : IsPathNumber σ 𝒟 p q a) (hp' : p'.IsIn W Q 𝒟) (hpp' : p.CoincidesAt () p' ())
    (hq' : q'.IsIn W Q 𝒟) (hqq' : q.CoincidesAt () q' ()) : IsPathNumber σ 𝒟 p' q' a := by
  obtain ⟨P, hP, hp, hq, rfl⟩ := ha
  obtain ⟨R, hR, hR1, hR0, hRP⟩ := exists_replaced (σ := σ) h𝒟 hP hp' hpp' (e := -1) (by norm_num)
    fun t ht => hp t (by linarith)
  obtain ⟨S, hS, hS1, hS0, hSR⟩ := exists_replaced (σ := σ) h𝒟 hR hq' hqq' (e := 1) (by norm_num)
    fun t ht => (hR0 t (by linarith)).mp <| (hq t (by linarith)).mono fun m h1 h2 => h2.trans h1
  refine ⟨S, hS, fun t ht => ?_, fun t ht => hS1 t (by linarith), funext₂ fun x y => ?_⟩
  · exact (hS0 t (by linarith)).mp <| (hR1 t (by linarith)).mono fun m h1 h2 => h2.trans h1
  · rw [← hRP, ← hSR]

end Bordism

end FurtherProofs.Orbifold
