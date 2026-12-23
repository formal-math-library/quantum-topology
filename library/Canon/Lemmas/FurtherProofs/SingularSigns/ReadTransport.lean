/-
Transported signs of borders which are read by operators between Banach spaces.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TransportHomotopy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OrientationExists
import Canon.Lemmas.FurtherProofs.SingularSigns.ReadBorders

/-!
# Transport of borders whose functions are controlled

The functions of a border need not be bounded in the norm of the Banach space of the unknowns.  Let
them be bounded by this norm and by a small multiple of a stronger size, for example that of a
Sobolev space of high order, which elliptic estimates bound along solutions.  Then transport along a
family of maps which are realised by operators of one class compares the signs of the borders.

## Main definitions

* `FloerAnalysis.Orientation.Realisation.AreControlled`: functions which are controlled by a size.
* `FloerAnalysis.Orientation.Realisation.HasGain`: elliptic estimates for a family of maps.

## Main result

* `FloerAnalysis.Orientation.Realisation.transportSign_iff_of_hasReadSign`
-/

open Set Filter Topology SingularInstanton
open FarTopology.InstantonClosed (IsContinuousFraming exists_transportSign_of_local)
open FurtherProofs.InstantonKnot (BorderFunction IsOperatorClass Orients withCorner
  withCorner_corner continuous_withCorner)

noncomputable section

open FurtherProofs.InstantonKnot FurtherProofs.PropertyP in
/-- The signs of a class of operators are locally constant. -/
theorem FurtherProofs.InstantonKnot.Orients.eventually_eq {W E : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {𝒟 : Set (W →L[ℝ] E)} {σ : BorderFunction W E} {p q : ℕ}
    {S : W × (Fin p → ℝ) →L[ℝ] E × (Fin q → ℝ)} (h : Orients 𝒟 σ) (h𝒟 : IsOperatorClass 𝒟)
    (hS : corner S ∈ 𝒟) (hi : S.IsInvertible) : ∀ᶠ S' in 𝓝 S, corner S' ∈ 𝒟 → σ S' = σ S := by
  obtain ⟨c, hc, hcS⟩ := exists_pos_le_norm (isInvertible_padded hi)
  have h0 : ∀ᶠ S' in 𝓝 S, padded S' ∈ Metric.ball (padded S) c :=
    continuous_padded.continuousAt.eventually (Metric.ball_mem_nhds (padded S) hc)
  filter_upwards [hi.eventually_nhds, h0] with S' hi' h1 hS'
  rw [h.eq_mul_sign hS hS' hi hi', FurtherProofs.InstantonKnot.sign,
    relSign_eq_one_of_norm_lt (isInvertible_padded hi)
      (padded_sub_padded_mem hi hi' (h𝒟.sub_mem hS hS')) hcS (mem_ball_iff_norm.1 h1), mul_one]

namespace FloerAnalysis.Orientation.Realisation

/-- Numbers tend to zero if they are bounded by small multiples of bounded numbers and by multiples
of numbers which tend to zero. -/
theorem tendsto_zero_of_forall_le {ι : Type*} {l : Filter ι} {a b e : ι → ℝ} {B : ℝ}
    (hb : ∀ᶠ i in l, b i ≤ B) (he : Tendsto e l (𝓝 0))
    (h : ∀ δ > 0, ∃ C, ∀ᶠ i in l, |a i| ≤ δ * b i + C * e i) : Tendsto a l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨C, hC⟩ := h (ε / (2 * (|B| + 1))) (by positivity)
  have h1 := he.const_mul C
  rw [mul_zero] at h1
  filter_upwards [hb, hC, (tendsto_order.1 h1).2 (ε / 2) (half_pos hε)] with i h2 h3 h4
  rw [Real.dist_0_eq_abs]
  have h5 : ε / (2 * (|B| + 1)) * b i ≤ ε / (2 * (|B| + 1)) * (|B| + 1) := by
    gcongr
    linarith [le_abs_self B]
  have h6 : ε / (2 * (|B| + 1)) * (|B| + 1) = ε / 2 := by field_simp
  linarith

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 Q₁ : Set (U → ℝ)} (R : Realisation U0 T0 Q0 W E)
  (N : Seminorm ℝ U0) (N' : Seminorm ℝ T0)

/-- The functions in `Q₁` are linear, and bounded by the norm of `W` up to small multiples of the
size `N`. -/
def AreControlled (Q₁ : Set (U → ℝ)) : Prop :=
  ∀ q ∈ Q₁, (IsLinearMap ℝ fun u : U0 => q u) ∧
    ∀ δ > 0, ∃ C, ∀ u : U0, |q u| ≤ δ * N u + C * ‖R.emb u‖

/-- Along solutions of the maps `D i` the size `N` is in the end bounded by the norm of `W` and the
size `N'` of the right-hand side. -/
def HasGain {ι : Type*} (l : Filter ι) (D : ι → U → T) : Prop :=
  ∃ C, ∀ᶠ i in l, ∀ (u : U0) (f : T0), D i u = f → N u ≤ C * (‖R.emb u‖ + N' f)

variable {R N N'} {J : Set ℝ} {D : ℝ → U → T} {L : ℝ → W →L[ℝ] E}

/-- Controlled functions are continuous along solutions. -/
private theorem continuousOn_form (hQ₁ : R.AreControlled N Q₁) (hN : R.HasGain N N' (𝓟 J) D)
    {m : ℕ} {ψ : Fin m → T} (hψ : ∀ j, ψ j ∈ T0) {f : T0} {u : ℝ → U0}
    {p : ℝ → Fin m → ℝ} (hu : ContinuousOn (fun t => R.emb (u t)) J) (hp : ContinuousOn p J)
    (h : ∀ t ∈ J, D t (u t) + ∑ j, p t j • ψ j = f) {q : U → ℝ} (hq : q ∈ Q₁) :
    ContinuousOn (fun t => q (u t)) J := by
  obtain ⟨C, hC⟩ := hN
  rw [eventually_principal] at hC
  -- the size of the solutions is locally bounded
  let b : ℝ → ℝ := fun t =>
    |C| * (‖R.emb (u t)‖ + (N' f + ∑ j, |p t j| * N' ⟨ψ j, hψ j⟩))
  have hb : ContinuousOn b J := continuousOn_const.mul (hu.norm.add (continuousOn_const.add
    (continuousOn_finsetSum _ fun j _ => ((continuousOn_pi.1 hp j).abs.mul continuousOn_const))))
  have hNb : ∀ t ∈ J, N (u t) ≤ b t := fun t ht => by
    have h1 : D t (u t) = (f - ∑ j, p t j • ⟨ψ j, hψ j⟩ : T0) := by
      rw [eq_sub_of_add_eq (h t ht)]
      simp
    refine (hC t ht (u t) _ h1).trans ?_
    have h2 : N' (f - ∑ j, p t j • ⟨ψ j, hψ j⟩) ≤ N' f + ∑ j, |p t j| * N' ⟨ψ j, hψ j⟩ :=
      (map_sub_le_add N' _ _).trans (add_le_add_right ((Finset.le_sum_of_subadditive N'
        (map_zero N').le (map_add_le_add N') _ _).trans_eq (Finset.sum_congr rfl fun j _ =>
          map_smul_eq_mul N' _ _)) _)
    exact mul_le_mul (le_abs_self C) (add_le_add_right h2 _)
      (add_nonneg (norm_nonneg _) (apply_nonneg N' _)) (abs_nonneg C)
  intro t ht
  have h1 : Tendsto (fun s => q (u s - u t : U0)) (𝓝[J] t) (𝓝 0) := by
    refine tendsto_zero_of_forall_le (b := fun s => N (u s - u t)) (B := b t + 1 + N (u t))
      (e := fun s => ‖R.emb (u s - u t)‖) ?_ ?_ fun δ hδ => ?_
    · filter_upwards [self_mem_nhdsWithin, (hb t ht).eventually_le_const (lt_add_one (b t))]
        with s hs h2
      exact (map_sub_le_add N _ _).trans (add_le_add_left ((hNb s hs).trans h2) _)
    · have h2 := ((hu t ht).sub_const (R.emb (u t))).norm
      simpa using h2
    · obtain ⟨C', hC'⟩ := (hQ₁ q hq).2 δ hδ
      exact ⟨C', .of_forall fun s => hC' _⟩
  have h2 := h1.add_const (q (u t))
  rw [zero_add] at h2
  refine h2.congr fun s => ?_
  rw [(hQ₁ q hq).1.map_sub, sub_add_cancel]

section Local

variable {b : Border U T} {S : ℝ → W × (Fin b.m → ℝ) →L[ℝ] E × (Fin b.n → ℝ)} [CompleteSpace W]
  (hQ₁ : R.AreControlled N Q₁) (hN : R.HasGain N N' (𝓟 J) D)
  (hD : ∀ t ∈ J, R.Realises (D t) (L t)) (hψ : ∀ j, b.ψ j ∈ T0)
  (hbQ : ∀ i, (fun u => b.Q u i) ∈ Q₁) (hS : ∀ t ∈ J, R.HasVectors (L t) b.ψ (S t))
  (hc : ContinuousOn S J) (hi : ∀ t ∈ J, (S t).IsInvertible)
include hQ₁ hN hD hψ hbQ hS hc hi

/-- Solutions with continuous last components are continuous. -/
private theorem exists_solution (f : T0) {y : ℝ → Fin b.n → ℝ} (hy : ContinuousOn y J) :
    ∃ (u : ℝ → U0) (p : ℝ → Fin b.m → ℝ), (∀ t ∈ J, S t (R.emb (u t), p t) = (R.tgt f, y t) ∧
      D t (u t) + ∑ j, p t j • b.ψ j = f) ∧ ContinuousOn p J ∧
        (∀ q ∈ Q₁, ContinuousOn (fun t => q (u t)) J) ∧
          ContinuousOn (fun t => b.Q (u t) + b.M.mulVec (p t)) J := by
  have h1 : ContinuousOn (fun t => (S t).inverse (R.tgt f, y t)) J := fun t ht => by
    obtain ⟨e, he⟩ := hi t ht
    have h2 : ContinuousAt ContinuousLinearMap.inverse (S t) := by
      rw [← he]
      exact (contDiffAt_map_inverse (n := 0) e).continuousAt
    exact (h2.comp_continuousWithinAt (hc t ht)).clm_apply
      (continuousWithinAt_const.prodMk (hy t ht))
  have h2 : ∀ t ∈ J, ∃ u : U0, R.emb u = ((S t).inverse (R.tgt f, y t)).1 ∧
      D t u + ∑ j, ((S t).inverse (R.tgt f, y t)).2 j • b.ψ j = f := fun t ht =>
    (hS t ht).exists_good (hD t ht) (congrArg Prod.fst ((hi t ht).self_apply_inverse _))
  choose! u hu using h2
  have h3 : ∀ q ∈ Q₁, ContinuousOn (fun t => q (u t)) J := fun q hq => continuousOn_form hQ₁ hN hψ
    (h1.fst.congr fun t ht => (hu t ht).1) h1.snd (fun t ht => (hu t ht).2) hq
  refine ⟨u, fun t => ((S t).inverse (R.tgt f, y t)).2, fun t ht => ⟨?_, (hu t ht).2⟩, h1.snd, h3,
    (continuousOn_pi.2 fun i => h3 _ (hbQ i)).add
      ((Continuous.matrix_mulVec continuous_const continuous_id).comp_continuousOn h1.snd)⟩
  rw [(hu t ht).1]
  exact (hi t ht).self_apply_inverse _

variable {A : ℝ → (Fin b.n → ℝ) →L[ℝ] Fin b.n → ℝ}
  (hA : ∀ t ∈ J, ∀ (u : U0) (p : Fin b.m → ℝ) (y : Fin b.n → ℝ), S t (R.emb u, p) = (0, y) →
    b.Q u + b.M.mulVec p = A t y)
include hA

/-- The functions of a border on solutions depend continuously on the parameter. -/
private theorem continuousOn_lastMap : ContinuousOn A J := continuousOn_clm_apply.2 fun y => by
  obtain ⟨u, p, hu, -, -, h⟩ := exists_solution hQ₁ hN hD hψ hbQ hS hc hi 0 (y := fun _ => y)
    continuousOn_const
  exact h.congr fun t ht => (hA t ht (u t) (p t) y (by rw [(hu t ht).1, map_zero])).symm

private theorem isContinuousFraming (hA' : ∀ t ∈ J, 0 < (A t).det) :
    IsContinuousFraming D U0 T0 Q₁ J b := by
  have hf : ∀ t ∈ J, b.IsFraming (D t) U0 T0 Q₁ := fun t ht =>
    Reads.isFraming ⟨hS t ht, hi t ht, A t, hA' t ht, hA t ht⟩ (hD t ht)
      (fun q hq => (hQ₁ q hq).1) hbQ
  refine ⟨hf, fun f hf' y => ?_⟩
  obtain ⟨v, z, hv, -, -, hvq⟩ := exists_solution hQ₁ hN hD hψ hbQ hS hc hi ⟨f, hf'⟩
    (y := fun _ => 0) continuousOn_const
  have hAi : ∀ t ∈ J, (A t).IsInvertible := fun t ht =>
    ⟨_, (A t).coe_toContinuousLinearEquivOfDetNeZero (hA' t ht).ne'⟩
  have hy : ContinuousOn (fun t => (A t).inverse (y - (b.Q (v t) + b.M.mulVec (z t)))) J :=
    fun t ht => by
      obtain ⟨e, he⟩ := hAi t ht
      have h1 : ContinuousAt ContinuousLinearMap.inverse (A t) := by
        rw [← he]
        exact (contDiffAt_map_inverse (n := 0) e).continuousAt
      exact (h1.comp_continuousWithinAt (continuousOn_lastMap hQ₁ hN hD hψ hbQ hS hc hi hA t
        ht)).clm_apply (continuousWithinAt_const.sub (hvq t ht))
  obtain ⟨u, p, hu, hp, hq, -⟩ := exists_solution hQ₁ hN hD hψ hbQ hS hc hi ⟨f, hf'⟩ hy
  have hsolve : ∀ t ∈ J, Border.solve (D t) U0 b.ψ b.Q b.M (f, y) = ((u t : U), p t) :=
    fun t ht => by
      refine Border.solve_eq ((hf t ht).2.2.2.2 f hf' y) ⟨(u t).2, Prod.ext (hu t ht).2 ?_⟩
      have h1 := hA t ht (u t - v t) (p t - z t) _ (by
        rw [map_sub, ← Prod.mk_sub_mk, map_sub, (hu t ht).1, (hv t ht).1, Prod.mk_sub_mk, sub_self,
          sub_zero])
      have h2 : b.Q ((u t - v t : U0) : U) = b.Q (u t) - b.Q (v t) :=
        funext fun i => (hQ₁ _ (hbQ i)).1.map_sub _ _
      rw [(hAi t ht).self_apply_inverse, h2, Matrix.mulVec_sub, sub_add_sub_comm,
        sub_left_inj] at h1
      exact h1
  exact ⟨hp.congr fun t ht => congrArg Prod.snd (hsolve t ht), fun q hqQ =>
    (hq q hqQ).congr fun t ht => congrArg (fun z => q z.1) (hsolve t ht)⟩

end Local

variable [CompleteSpace W] [CompleteSpace E] {f g b : Border U T} {σ : BorderFunction W E}
  {s s₀ s₁ : ℤ} {𝒟 : Set (W →L[ℝ] E)} {I : Set ℝ}

/-- A border which frames one map frames the near ones, with continuous solutions and one sign. -/
private theorem exists_isContinuousFraming (hD : ∀ t ∈ I, R.Realises (D t) (L t))
    (hc : ContinuousOn L I) (hQ₁ : R.AreControlled N Q₁) (hN : R.HasGain N N' (𝓟 I) D)
    (h𝒟 : IsOperatorClass 𝒟) (hσ : Orients 𝒟 σ) (hL : ∀ t ∈ I, L t ∈ 𝒟) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hb : b.IsFraming (D t₀) U0 T0 Q₁) : ∃ J ∈ 𝓝[I] t₀, J ⊆ I ∧ IsContinuousFraming D U0 T0 Q₁ J b ∧
      ∃ c, ∀ t ∈ J, R.HasReadSign (L t) σ b c := by
  obtain ⟨S₀, hS₀, -⟩ := (hD t₀ ht₀).exists_reads (h𝒟.isFredholm (hL t₀ ht₀)) hb ⊥
  -- the operators with the further unknowns and equations of `S₀`
  let S : ℝ → W × (Fin b.m → ℝ) →L[ℝ] E × (Fin b.n → ℝ) := fun t => withCorner S₀ (L t)
  have hS : ∀ t, R.HasVectors (L t) b.ψ (S t) := fun t => ⟨hb.1, fun x p => by
    change (S₀ (x, p)).1 + (L t x - FurtherProofs.InstantonKnot.corner S₀ x) = _
    rw [hS₀.fst_eq, hS₀.corner_eq]
    abel⟩
  have hSt₀ : S t₀ = S₀ := by rw [← withCorner_corner S₀, hS₀.corner_eq]
  have hSc : ContinuousOn S I := (continuous_withCorner S₀).comp_continuousOn hc
  let J₀ : Set ℝ := {t ∈ I | (S t).IsInvertible ∧ σ (S t) = σ S₀}
  have hJ₀ : J₀ ⊆ I := fun t ht => ht.1
  have ht₀' : t₀ ∈ J₀ := ⟨ht₀, hSt₀ ▸ hS₀.isInvertible, by rw [hSt₀]⟩
  have hn : J₀ ∈ 𝓝[I] t₀ := by
    have h1 := hSc t₀ ht₀
    rw [ContinuousWithinAt, hSt₀] at h1
    filter_upwards [self_mem_nhdsWithin, h1.eventually hS₀.isInvertible.eventually_nhds,
      h1.eventually (hσ.eventually_eq h𝒟 (hS₀.corner_eq.symm ▸ hL t₀ ht₀) hS₀.isInvertible)]
      with t ht h2 h3
    exact ⟨ht, h2, h3 ((hS t).corner_eq.symm ▸ hL t ht)⟩
  have hA : ∀ t ∈ J₀, ∃ A : (Fin b.n → ℝ) →L[ℝ] Fin b.n → ℝ,
      ∀ (u : U0) (p : Fin b.m → ℝ) (y : Fin b.n → ℝ), S t (R.emb u, p) = (0, y) →
        b.Q u + b.M.mulVec p = A y := fun t ht =>
    (hS t).exists_lastMap (hD t ht.1) ht.2.1 ⟨fun u v => hb.2.2.1 u u.2 v v.2,
      fun c u => hb.2.2.2.1 c u u.2⟩ b.M
  choose! A hA using hA
  have hN₀ : ∀ {J : Set ℝ}, J ⊆ I → R.HasGain N N' (𝓟 J) D := fun hJ => by
    obtain ⟨C, hC⟩ := hN
    exact ⟨C, hC.filter_mono (principal_mono.2 hJ)⟩
  have hAc : ContinuousOn A J₀ := continuousOn_lastMap hQ₁ (hN₀ hJ₀) (fun t ht => hD t (hJ₀ ht))
    hb.1 hb.2.1 (fun t _ => hS t) (hSc.mono hJ₀) (fun t ht => ht.2.1) hA
  have hA₀ : 0 < (A t₀).det := by
    obtain ⟨A₀, hA₀, hAQ⟩ := hS₀.exists_lastMap
    convert hA₀
    refine ContinuousLinearMap.ext fun y => ?_
    obtain ⟨z, hz⟩ := ht₀'.2.1.surjective (0, y)
    obtain ⟨u, hu, -⟩ := (hS t₀).exists_good (hD t₀ ht₀) (x := z.1) (p := z.2) (f := 0)
      ((congrArg Prod.fst hz).trans (map_zero _).symm)
    have hz' : S t₀ (R.emb u, z.2) = (0, y) := by rw [hu, hz]
    exact (hA t₀ ht₀' u z.2 y hz').symm.trans (hAQ u z.2 y (hSt₀ ▸ hz'))
  have hJ : {t ∈ J₀ | 0 < (A t).det} ⊆ J₀ := fun t ht => ht.1
  have h5 : ∀ᶠ t in 𝓝[J₀] t₀, 0 < (A t).det :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt
      (hAc t₀ ht₀')).eventually_const_lt hA₀
  exact ⟨{t ∈ J₀ | 0 < (A t).det}, inter_mem hn (nhdsWithin_le_of_mem hn h5), hJ.trans hJ₀,
    isContinuousFraming hQ₁ (hN₀ (hJ.trans hJ₀)) (fun t ht => hD t ht.1.1) hb.1 hb.2.1
      (fun t _ => hS t) (hSc.mono (hJ.trans hJ₀)) (fun t ht => ht.1.2.1) (fun t ht => hA t ht.1)
        fun t ht => ht.2,
    σ S₀, fun t ht => ⟨S t, ⟨hS t, ht.1.2.1, A t, ht.2, hA t ht.1⟩, ht.1.2.2⟩⟩

/-- A border which frames the maps on an interval has one sign there. -/
private theorem exists_hasReadSign (hD : ∀ t ∈ I, R.Realises (D t) (L t)) (hc : ContinuousOn L I)
    (hQ₁ : R.AreControlled N Q₁) (hN : R.HasGain N N' (𝓟 I) D) (h𝒟 : IsOperatorClass 𝒟)
    (hσ : Orients 𝒟 σ) (hL : ∀ t ∈ I, L t ∈ 𝒟) {x y : ℝ} (hI : Icc x y ⊆ I)
    (hb : ∀ t ∈ Icc x y, b.IsFraming (D t) U0 T0 Q₁) :
    ∃ c, ∀ t ∈ Icc x y, R.HasReadSign (L t) σ b c := by
  have h1 : ∀ t ∈ Icc x y, ∃ c, ∀ᶠ s in 𝓝[Icc x y] t, R.HasReadSign (L s) σ b c := fun t ht => by
    obtain ⟨J, hJ, -, -, c, h⟩ := exists_isContinuousFraming hD hc hQ₁ hN h𝒟 hσ hL (hI ht) (hb t ht)
    exact ⟨c, mem_of_superset (nhdsWithin_mono t hI hJ) h⟩
  choose! c hcJ using h1
  have h2 : ∀ t ∈ Icc x y, R.HasReadSign (L t) σ b (c t) := fun t ht =>
    (hcJ t ht).self_of_nhdsWithin ht
  rcases (Icc x y).eq_empty_or_nonempty with h | ⟨t₁, ht₁⟩
  · exact ⟨0, fun t ht => absurd ht (h ▸ notMem_empty t)⟩
  refine ⟨c t₁, fun t ht => ?_⟩
  rw [← isPreconnected_Icc.constant (f := c) (fun t₀ ht₀ => ?_) ht ht₁]
  · exact h2 t ht
  refine continuousWithinAt_const.congr_of_eventuallyEq (f := fun _ => c t₀) ?_ rfl
  filter_upwards [self_mem_nhdsWithin, hcJ t₀ ht₀] with s hs h3
  exact (h2 s hs).eq h3 (hD s (hI hs)) hσ (hL s (hI hs)) (fun q hq => (hQ₁ q hq).1) (hb s hs).2.1

/-- **Transport** along a family of operators in one class compares the signs of two borders. -/
theorem transportSign_iff_of_hasReadSign {D : ℝ → U → T} {L : ℝ → W →L[ℝ] E}
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, R.Realises (D t) (L t)) (hc : ContinuousOn L (Icc 0 1))
    (hQ₁ : R.AreControlled N Q₁) (hsep : ∀ u : U0, (∀ q ∈ Q₁, q u = 0) → u = 0)
    (hN : R.HasGain N N' (𝓟 (Icc (0 : ℝ) 1)) D)
    (h𝒟 : IsOperatorClass 𝒟) (hσ : Orients 𝒟 σ) (hL : ∀ t ∈ Icc (0 : ℝ) 1, L t ∈ 𝒟)
    (hf : R.HasReadSign (L 0) σ f s₀) (hg : R.HasReadSign (L 1) σ g s₁)
    (hfQ : ∀ i, (fun u => f.Q u i) ∈ Q₁) (hgQ : ∀ i, (fun u => g.Q u i) ∈ Q₁) :
    TransportSign D U0 T0 Q₁ f g s ↔ s = s₀ * s₁ := by
  have key : ∀ s, TransportSign D U0 T0 Q₁ f g s → s = s₀ * s₁ := fun s hs =>
    hs.eq_mul (P := fun t g c => (∀ i, (fun u => g.Q u i) ∈ Q₁) ∧ R.HasReadSign (L t) σ g c)
      (fun t ht f g a b h h' => h.2.relSign_eq h'.2 (hD t ht) hσ (hL t ht)
        (fun q hq => (hQ₁ q hq).1) h.1 h'.1)
      (fun a b hab g hg => by
        obtain ⟨c, h⟩ := exists_hasReadSign hD hc hQ₁ hN h𝒟 hσ hL hab hg
        exact ⟨c, fun t ht => ⟨(hg t ht).2.1, h t ht⟩⟩) ⟨hfQ, hf⟩ ⟨hgQ, hg⟩
  refine ⟨key s, ?_⟩
  rintro rfl
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨S, hS, -⟩ := id hf
  obtain ⟨S', hS', -⟩ := id hg
  obtain ⟨s, -, hs⟩ := exists_transportSign_of_local (fun t ht => (hD t ht).isLinearMap)
    (fun t ht => by
      obtain ⟨b, hb, -⟩ := (hD t ht).exists_isFraming (h𝒟.isFredholm (hL t ht))
        (fun q hq => (hQ₁ q hq).1) hsep
      obtain ⟨J, hJ, -, hbJ, -⟩ := exists_isContinuousFraming hD hc hQ₁ hN h𝒟 hσ hL ht hb
      exact ⟨b, J, hJ, hbJ⟩) (hS.isFraming (hD 0 h0) (fun q hq => (hQ₁ q hq).1) hfQ)
    (hS'.isFraming (hD 1 h1) (fun q hq => (hQ₁ q hq).1) hgQ)
  exact key s hs ▸ hs

end FloerAnalysis.Orientation.Realisation
