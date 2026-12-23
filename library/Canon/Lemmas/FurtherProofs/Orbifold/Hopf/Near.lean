/-
The bundles of two Hopf maps near a compact set.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.MarkAt
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Conformal
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Factor
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Positive

/-!
# Hopf maps which agree near a compact set

Along a local diffeomorphism two pairs of complex functions agree near a compact set up to factors
without zeros.  If the first factor is never a positive number and the second one never a negative
number, then they have smooth square roots, and the bundles of the two Hopf maps correspond.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfBy.exists_isCoveredAt`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [OrbifoldSpace I M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] [T2Space M']
  [SigmaCompactSpace M'] [OrbifoldSpace I' M'] {T : MetricFrame I M n} {T' : MetricFrame I' M' n}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {ψ : M → ℂ × ℂ} {ψ' : M' → ℂ × ℂ}
  {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {U' : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {o : Manifold.Orientation I M}
  {o' : Manifold.Orientation I' M'}

omit [I'.Boundaryless] [OrbifoldSpace I' M'] in
/-- Factors which are given near a compact set extend to the manifold. -/
private theorem exists_factor {f : M' → ℂ × ℂ} {K : Set M'} (hK : IsCompact K)
    (h : ∀ x ∈ K, ∃ a : M' → ℂ × ℂ, (∀ᶠ y in 𝓝 x, ContMDiffAt I' 𝓘(ℝ, ℂ × ℂ) ∞ a y) ∧
      -(a x).1 ∈ Complex.slitPlane ∧ (a x).2 ∈ Complex.slitPlane ∧
        ∀ᶠ y in 𝓝 x, f y = ((a y).1 * (ψ' y).1, (a y).2 * (ψ' y).2)) :
    ∃ b : M' → ℂ × ℂ, ContMDiff I' 𝓘(ℝ, ℂ × ℂ) ∞ b ∧
      ∀ᶠ y in 𝓝ˢ K, f y = (-Complex.exp (b y).1 * (ψ' y).1, Complex.exp (b y).2 * (ψ' y).2) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M') I'
  let P (x : M') (b : ℂ × ℂ) : Prop := |b.1.im| < Real.pi ∧ |b.2.im| < Real.pi ∧
    f x = (-Complex.exp b.1 * (ψ' x).1, Complex.exp b.2 * (ψ' x).2)
  let O : Set M' :=
    {x | ∃ b : M' → ℂ × ℂ, ∀ᶠ y in 𝓝 x, ContMDiffAt I' 𝓘(ℝ, ℂ × ℂ) ∞ b y ∧ P y (b y)}
  have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun x ⟨b, hb⟩ =>
    hb.eventually_nhds.mono fun y hy => ⟨b, hy⟩
  have hlog {w : ℂ} (hw : w ∈ Complex.slitPlane) :
      |(Complex.log w).im| < Real.pi ∧ Complex.exp (Complex.log w) = w := by
    refine ⟨?_, Complex.exp_log (Complex.slitPlane_ne_zero hw)⟩
    rw [Complex.log_im]
    exact abs_lt.2 ⟨Complex.neg_pi_lt_arg w, (Complex.arg_le_pi w).lt_of_ne
      (Complex.mem_slitPlane_iff_arg.1 hw).1⟩
  have hKO : K ⊆ O := fun x hx => by
    obtain ⟨a, ha, h1, h2, h3⟩ := h x hx
    have hc := ha.self_of_nhds.continuousAt
    refine ⟨fun y => (Complex.log (-(a y).1), Complex.log (a y).2), ?_⟩
    filter_upwards [ha, h3, hc.fst.neg.eventually_mem (Complex.isOpen_slitPlane.mem_nhds h1),
      hc.snd.eventually_mem (Complex.isOpen_slitPlane.mem_nhds h2)] with y h4 h5 h6 h7
    replace h6 : -(a y).1 ∈ Complex.slitPlane := h6
    refine ⟨?_, (hlog h6).1, (hlog h7).1, ?_⟩
    · have h8 : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => (Complex.log (-w.1), Complex.log w.2)) (a y) :=
        (((Complex.contDiffAt_log h6).restrict_scalars ℝ).comp (a y) contDiffAt_fst.neg).prodMk
          (((Complex.contDiffAt_log h7).restrict_scalars ℝ).comp (a y) contDiffAt_snd)
      exact h8.contMDiffAt.comp y h4
    · rw [(hlog h6).2, (hlog h7).2, neg_neg, h5]
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  have hexp {z w c d : ℂ} (hz : |z.im| < Real.pi) (hw : |w.im| < Real.pi)
      (h : Complex.exp z * c = d) (h' : Complex.exp w * c = d) : c = 0 ∧ d = 0 ∨ z = w := by
    by_cases hc : c = 0
    · exact .inl ⟨hc, by rw [← h, hc, mul_zero]⟩
    · refine .inr (Complex.exp_inj_of_neg_pi_lt_of_le_pi (abs_lt.1 hz).1 (abs_lt.1 hz).2.le
        (abs_lt.1 hw).1 (abs_lt.1 hw).2.le (mul_right_cancel₀ hc (h.trans h'.symm)))
  let t (x : M') : Set (ℂ × ℂ) := {b | x ∈ L → P x b}
  have ht (x) : Convex ℝ (t x) := by
    rintro a ha b hb u v hu hv huv hx
    obtain ⟨h1, h2, h3⟩ := ha hx
    obtain ⟨h4, h5, h6⟩ := hb hx
    have h7 {z w : ℂ} (hz : |z.im| < Real.pi) (hw : |w.im| < Real.pi) :
        |(u • z + v • w).im| < Real.pi := by
      have := convex_Ioo (-Real.pi) Real.pi (abs_lt.1 hz) (abs_lt.1 hw) hu hv huv
      exact abs_lt.2 (by simpa using this)
    have h8 {z w c d : ℂ} (hz : |z.im| < Real.pi) (hw : |w.im| < Real.pi)
        (h : Complex.exp z * c = d) (h' : Complex.exp w * c = d) :
        Complex.exp (u • z + v • w) * c = d := by
      rcases hexp hz hw h h' with ⟨h9, h10⟩ | rfl
      · rw [h9, h10, mul_zero]
      · rwa [← add_smul, huv, one_smul]
    rw [h3, Prod.ext_iff] at h6
    refine ⟨h7 h1 h4, h7 h2 h5, ?_⟩
    rw [h3]
    refine Prod.ext ?_ (h8 h2 h5 rfl h6.2.symm).symm
    have h9 := h8 (c := (ψ' x).1) h1 h4 rfl (neg_injective (by simpa using h6.1.symm))
    show -Complex.exp a.1 * (ψ' x).1 = -Complex.exp (u • a.1 + v • b.1) * (ψ' x).1
    rw [neg_mul, neg_mul, h9]
  obtain ⟨b, hb⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤) I' ht fun x => by
    by_cases hx : x ∈ L
    · obtain ⟨b, hb⟩ := hLO hx
      exact ⟨_, hb, b, fun y hy => hy.1.contMDiffWithinAt, fun y hy _ => hy.2⟩
    · exact ⟨Lᶜ, hL.isClosed.isOpen_compl.mem_nhds hx, fun _ => 0, contMDiffOn_const,
        fun y hy h => absurd h hy⟩
  refine ⟨b, b.contMDiff, ?_⟩
  filter_upwards [isOpen_interior.mem_nhdsSet.2 hKL] with y hy using
    (hb y (interior_subset hy)).2.2

/-- **The bundles of two Hopf maps** correspond along a map near a compact set if there the maps
agree up to two factors, of which the first one is never positive and the second one never negative.
-/
theorem QuaternionBundle.IsHopfBy.exists_isCoveredAt (hψ : IsHopfMap I ψ) (h : IsHopfSpace I ψ)
    (hT : T.IsOver o) (hF : F.IsHopfBy ψ U) (h' : IsHopfSpace I' ψ') (hT' : T'.IsOver o')
    (hF' : F'.IsHopfBy ψ' U') {c : M' → M} {K : Set M'} (hK : IsCompact K)
    (hc : ∀ᶠ x in 𝓝ˢ K, IsLocalDiffeomorphAt I' I ∞ c x ∧ o'.PreservesAt o c x)
    (ha : ∀ x ∈ K, ∃ a : M' → ℂ × ℂ, (∀ᶠ y in 𝓝 x, ContMDiffAt I' 𝓘(ℝ, ℂ × ℂ) ∞ a y) ∧
      -(a x).1 ∈ Complex.slitPlane ∧ (a x).2 ∈ Complex.slitPlane ∧
        ∀ᶠ y in 𝓝 x, ψ (c y) = ((a y).1 * (ψ' y).1, (a y).2 * (ψ' y).2)) :
    ∃ V : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, V x (p * q) = V x p * V x q) ∧
      ∀ᶠ x in 𝓝ˢ K, F'.toMetricBundle.IsCoveredAt F.toMetricBundle c V x := by
  obtain ⟨b, hb, hbK⟩ := exists_factor (f := fun y => ψ (c y)) hK ha
  have hp := h'.contMDiff_proj
  let a (x : M') : ℂ × ℂ := (-Complex.exp (b x).1, Complex.exp (b x).2)
  have ha0 (x) : (a x).1 ≠ 0 ∧ (a x).2 ≠ 0 :=
    ⟨neg_ne_zero.2 (Complex.exp_ne_zero _), Complex.exp_ne_zero _⟩
  have ha : ContMDiff I' 𝓘(ℝ, ℂ × ℂ) ∞ a :=
    (contDiff_fst.cexp.neg.prodMk contDiff_snd.cexp : ContDiff ℝ ∞ fun w : ℂ × ℂ =>
      (-Complex.exp w.1, Complex.exp w.2)).contMDiff.comp hb
  let s (x : M') : ℂ × ℂ := (Complex.I * Complex.exp ((b x).1 / 2), Complex.exp ((b x).2 / 2))
  have hs (x) : (s x).1 ^ 2 = (a x).1 ∧ (s x).2 ^ 2 = (a x).2 := by
    have h1 (w : ℂ) : Complex.exp (w / 2) ^ 2 = Complex.exp w := by
      rw [← Complex.exp_nat_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero]
    exact ⟨by rw [mul_pow, Complex.I_sq, h1, neg_one_mul], h1 _⟩
  have hsc : ContMDiff I' 𝓘(ℝ, ℂ × ℂ) ∞ s :=
    ((contDiff_const.mul (contDiff_fst.div_const 2).cexp).prodMk
      (contDiff_snd.div_const 2).cexp : ContDiff ℝ ∞ fun w : ℂ × ℂ =>
        (Complex.I * Complex.exp (w.1 / 2), Complex.exp (w.2 / 2))).contMDiff.comp hb
  obtain ⟨U₁, hU₁⟩ := hF'.exists_of_sq_mul (s := s)
    (ψ' := fun x => ((a x).1 * (ψ' x).1, (a x).2 * (ψ' x).2)) (hsc.comp hp)
    (fun x => by simp [s, Complex.exp_ne_zero]) fun x => by rw [(hs x).1, (hs x).2]
  have h'' : IsHopfSpace I' fun x => ((a x).1 * (ψ' x).1, (a x).2 * (ψ' x).2) :=
    h'.of_isConformalAt
      (fun x => ⟨fun y => (a y).1, .of_forall fun y => contDiff_fst.contMDiff.contMDiffAt.comp y
        (ha y), (ha0 x).1, .inl (.of_forall fun _ => rfl)⟩)
      fun x => ⟨fun y => (a y).2, .of_forall fun y => contDiff_snd.contMDiff.contMDiffAt.comp y
        (ha y), (ha0 x).2, .inl (.of_forall fun _ => rfl)⟩
  obtain ⟨O, hO, hKO, hO'⟩ := mem_nhdsSet_iff_exists.1 (hc.and hbK)
  refine ⟨fun x => (U₁ x).symm.trans (U (c x)), fun x p q => ?_, ?_⟩
  · have h1 : (U₁ x).symm (p * q) = (U₁ x).symm p * (U₁ x).symm q :=
      (U₁ x).injective (by simp [hU₁.map_mul])
    simp [h1, hF.map_mul]
  filter_upwards [hO.mem_nhdsSet.2 hKO] with x hx
  obtain ⟨Φ, hxΦ, hΦ⟩ := (hO' hx).1.1
  let j := Φ.toOpenPartialHomeomorph.restrOpen O hO
  have hj (y) (hy : y ∈ j.source) : c y = j y := hΦ hy.1
  have hj1 : ContMDiffOn I' I ∞ j j.source := Φ.contMDiffOn_toFun.mono inter_subset_left
  have hj2 : ContMDiffOn I I' ∞ j.symm j.target := Φ.contMDiffOn_invFun.mono fun y hy => hy.1
  have hj3 (y) (hy : y ∈ j.source) : ψ (j y) = ((a y).1 * (ψ' y).1, (a y).2 * (ψ' y).2) := by
    rw [← hj y hy]
    exact (hO' hy.2).2
  have hj4 : j =ᶠ[𝓝 x] c := by
    filter_upwards [j.open_source.mem_nhds ⟨hxΦ, hx⟩] with y hy using (hj y hy).symm
  refine ⟨j, ⟨hxΦ, hx⟩, hj4, hT'.isPositive hψ h h'' hT hj1 hj2 hj3 fun y hy => ?_,
    (QuaternionBundle.IsHopfBy.isCovered hψ h h'' hU₁ hF hj1 hj2 hj3).congr fun y hy => by
      rw [hj y hy]⟩
  refine Orientation.PreservesAt.congr_of_eventuallyEq (hO' hy.2).1.2 ?_
  filter_upwards [j.open_source.mem_nhds hy] with z hz using hj z hz

end FurtherProofs.Orbifold
