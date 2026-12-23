/-
The connection of a Wirtinger–KZ family near a level, in the square root of the distance to the
level.
-/
import Canon.Lemmas.Analysis.NilpotentHalfBox
import Canon.Lemmas.Kontsevich.Milnor.ConnectionChart
import Canon.Lemmas.Kontsevich.Milnor.SideCharts

/-!
# The connection of a string picture on one side of a level

Near a level `E` at which edges of a string picture begin or end, the connection form of a
family `Θ` of series is singular in the height `t`, but not in the square root `u` of the
distance to the level: with `t = E ± u ^ 2` the positions of the edges that live on that side of
the level are smooth functions of `u` (`StringPicture.SideData`), and the pullback of the
connection form to the coordinates `(z, u)` extends continuously to `u = 0`
(`StringPicture.sideConnection`).

## Main definitions and results

* `StringPicture.SideData`, `StringPicture.IsMorseLike.exists_sideData`: charts of the edges on
  a side of a level, in the square root of the distance to the level.
* `StringPicture.sideConnection`: the connection form in the coordinates `(z, u)`;
  `sideConnection_nil`, `continuousOn_sideConnection`, `sideConnection_eq_pullback`: it has no
  constant term, it is continuous up to the level off the closure of the curve, and off the
  level it is the pullback of the connection form.
* `StringPicture.sliceConnection`, `StringPicture.sideConnection_comp_inl`: the connection form
  on the level, and the restriction of the form of either side to the level: for a solution of
  the Wirtinger–KZ system the edges that end at the level from the other side cancel.
-/

open Set Filter

open scoped ContDiff Topology

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance NilpotentConnection

/-! ### The form `dlog (z - ψ u)` in a chart -/

/-- The form `dlog (z - ψ u)` is continuous where the curve `ψ` and its derivative are
continuous and `z` is off the curve. -/
theorem continuousOn_dlogForm {ψ : ℝ → ℂ} {S : Set (ℂ × ℝ)}
    (h1 : ContinuousOn (fun x : ℂ × ℝ => ψ x.2) S)
    (h2 : ContinuousOn (fun x : ℂ × ℝ => deriv ψ x.2) S) (h3 : ∀ x ∈ S, x.1 ≠ ψ x.2) :
    ContinuousOn (dlogForm ψ) S := by
  have hA : ContinuousOn (fun x : ℂ × ℝ => (x.1 - ψ x.2)⁻¹) S :=
    (continuousOn_fst.sub h1).inv₀ fun x hx => sub_ne_zero.2 (h3 x hx)
  have hB : ContinuousOn (fun x : ℂ × ℝ => ContinuousLinearMap.fst ℝ ℂ ℝ -
      deriv ψ x.2 • (Complex.ofRealCLM ∘L ContinuousLinearMap.snd ℝ ℂ ℝ)) S :=
    continuousOn_const.sub (h2.smul continuousOn_const)
  exact hA.smul hB

/-- The pullback of `dlog (z - p t)` to the coordinates `(z, u)` with `t = E + s u ^ 2` is
`dlog (z - ψ u)` for the curve `ψ u = p (E + s u ^ 2)`. -/
theorem dlogForm_comp_halfChartDeriv {p ψ : ℝ → ℂ} {s E : ℝ} {x : ℂ × ℝ}
    (hp : DifferentiableAt ℝ p (E + s * x.2 ^ 2))
    (hψ : ψ =ᶠ[𝓝 x.2] fun u => p (E + s * u ^ 2)) :
    (dlogForm p (halfChart s E x)).comp (halfChartDeriv s x) = dlogForm ψ x := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 : ψ x.2 = p (E + s * x.2 ^ 2) := hψ.eq_of_nhds
  have h2 : deriv ψ x.2 = (2 * s * x.2) • deriv p (E + s * x.2 ^ 2) := by
    rw [hψ.deriv_eq]
    have hτ : HasDerivAt (fun u : ℝ => E + s * u ^ 2) (2 * s * x.2) x.2 := by
      refine (((hasDerivAt_pow 2 x.2).const_mul s).const_add E).congr_deriv ?_
      norm_num
      ring
    exact (hp.hasDerivAt.scomp x.2 hτ).deriv
  simp only [ContinuousLinearMap.comp_apply, dlogForm_apply, halfChart, halfChartDeriv_apply,
    h1, h2]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- Finitely many positive numbers and one more have a common positive lower bound. -/
theorem exists_pos_le_forall {ι : Type*} [Finite ι] (g : ι → ℝ) (hg : ∀ i, 0 < g i) {a : ℝ}
    (ha : 0 < a) : ∃ δ, 0 < δ ∧ δ ≤ a ∧ ∀ i, δ ≤ g i := by
  classical
  have := Fintype.ofFinite ι
  have hne : (insert a (Finset.univ.image g)).Nonempty := Finset.insert_nonempty _ _
  refine ⟨(insert a (Finset.univ.image g)).min' hne, ?_, ?_, fun i => ?_⟩
  · have hmem := Finset.min'_mem _ hne
    rcases Finset.mem_insert.1 hmem with h | h
    · rw [h]
      exact ha
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
      rw [← hi]
      exact hg i
  · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g
      (Finset.mem_univ i)))

namespace StringPicture

variable {m : ℕ} (M : StringPicture m)

/-- The edge `f` lives on the side `s` of the level `E`, at the heights near `E`: above the
level for `s = 1`, below it for `s = -1`. -/
def SideAlive (s E : ℝ) (f : Fin M.c) : Prop :=
  (s = 1 ∧ M.lo f ≤ E ∧ E < M.hi f) ∨ (s = -1 ∧ M.lo f < E ∧ E ≤ M.hi f)

open Classical in
/-- The connection form of a family `Θ` on the side `s` of the level `E`, in the coordinates
`(z, u)` with `t = E + s u ^ 2`, for curves `ψ f` that present the edges in the coordinate `u`:
the coefficient of the word `w` in `(2πi)⁻¹ ∑_f ε_f Θ_f(E + s u ^ 2) dlog (z - ψ_f(u))`, the sum
being over the edges that live on this side of the level. -/
def sideConnection (Θ : Fin M.c → ℝ → List (Fin m) → ℂ) (ψ : Fin M.c → ℝ → ℂ) (s E : ℝ)
    (w : List (Fin m)) (x : ℂ × ℝ) : ℂ × ℝ →L[ℝ] ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    ∑ f : Fin M.c, if M.SideAlive s E f then
      (M.dir f * Θ f (E + s * x.2 ^ 2) w) • Milnor.dlogForm (ψ f) x else 0

open Classical in
/-- The connection form of a family `Θ` on the level `E`: the coefficient of the word `w` in
`(2πi)⁻¹ ∑_f ε_f Θ_f(E) dz / (z - z_f)`, the sum being over the edges whose closed interval of
heights contains `E`, with `z_f` the limit position of the edge at this height. -/
def sliceConnection (Θ : Fin M.c → ℝ → List (Fin m) → ℂ) (E : ℝ) (w : List (Fin m)) (z : ℂ) :
    ℂ →L[ℝ] ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
    ∑ f : Fin M.c, if M.lo f ≤ E ∧ E ≤ M.hi f then
      (M.dir f * Θ f E w / (z - M.endPos f E)) • ContinuousLinearMap.id ℝ ℂ else 0

/-- Curves `ψ f` that present, in the square root `u` of the distance to the level `E`, the
edges that live on the side `s` of the level, for `0 < u < δ`: at these heights the edges that
live are the same, no edge begins or ends, and the position of the edge `f` at the height
`E + s u ^ 2` is `ψ f u`, with `ψ f` smooth near `0` and `ψ f 0` the limit position of the
edge. -/
structure SideData (s E : ℝ) (ψ : Fin M.c → ℝ → ℂ) (δ : ℝ) : Prop where
  /-- The range of the charts is not empty. -/
  pos : 0 < δ
  /-- The edges that live at the heights of the charts. -/
  alive_iff : ∀ v ∈ Ioo 0 δ, ∀ f, M.Alive f (E + s * v ^ 2) ↔ M.SideAlive s E f
  /-- No edge begins or ends at the heights of the charts. -/
  regular : ∀ v ∈ Ioo 0 δ, ∀ f, E + s * v ^ 2 ≠ M.lo f ∧ E + s * v ^ 2 ≠ M.hi f
  /-- The charts are smooth. -/
  contDiffOn : ∀ f, M.SideAlive s E f → ContDiffOn ℝ ∞ (ψ f) (Ioo (-δ) δ)
  /-- The charts present the edges. -/
  chart : ∀ f, M.SideAlive s E f → ∀ v ∈ Ioo 0 δ, M.pos f (E + s * v ^ 2) = ψ f v
  /-- The charts start at the limit positions of the edges. -/
  zero : ∀ f, M.SideAlive s E f → ψ f 0 = M.endPos f E

variable {M}

/-- Every level of the picture of a Morse string link has charts on each of its two sides. -/
theorem IsMorseLike.exists_sideData {h : ℝ} {p : Fin m → ℂ} (hM : M.IsMorseLike h p) (E : ℝ)
    {s : ℝ} (hs : s = 1 ∨ s = -1) : ∃ ψ δ, M.SideData s E ψ δ := by
  obtain ⟨δ₁, hδ₁, hal⟩ := M.exists_side_alive E
  have key : ∀ f, ∃ (ψ : ℝ → ℂ) (δ : ℝ), 0 < δ ∧ (M.SideAlive s E f →
      ContDiffOn ℝ ∞ ψ (Ioo (-δ) δ) ∧
      (∀ v ∈ Ioo 0 δ, M.Alive f (E + s * v ^ 2) ∧ M.pos f (E + s * v ^ 2) = ψ v) ∧
      ψ 0 = M.endPos f E) := by
    intro f
    by_cases hf : M.SideAlive s E f
    · obtain ⟨ψ, δ, h1, h2⟩ := hM.exists_side_chart f hf
      exact ⟨ψ, δ, h1, fun _ => h2⟩
    · exact ⟨fun _ => 0, 1, one_pos, fun hf' => absurd hf' hf⟩
  choose ψ δf hδf hψ using key
  obtain ⟨δ, hδ, hδ₁', hδf'⟩ := exists_pos_le_forall δf hδf hδ₁
  refine ⟨ψ, δ, hδ, fun v hv f => ?_, fun v hv f => ?_, fun f hf => ?_, fun f hf v hv => ?_,
    fun f hf => (hψ f hf).2.2⟩
  · have h1 := (hal v ⟨hv.1, hv.2.trans_le hδ₁'⟩).1 f
    rcases hs with rfl | rfl
    · rw [one_mul, h1.1]
      constructor
      · exact fun h => Or.inl ⟨rfl, h⟩
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact h
        · norm_num at h
    · have e : E + -1 * v ^ 2 = E - v ^ 2 := by ring
      rw [e, h1.2]
      constructor
      · exact fun h => Or.inr ⟨rfl, h⟩
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · norm_num at h
        · exact h
  · have h1 := (hal v ⟨hv.1, hv.2.trans_le hδ₁'⟩).2
    rcases hs with rfl | rfl
    · rw [one_mul]
      exact h1.1 f
    · have e : E + -1 * v ^ 2 = E - v ^ 2 := by ring
      rw [e]
      exact h1.2 f
  · exact (hψ f hf).1.mono (Ioo_subset_Ioo (by linarith [hδf' f]) (hδf' f))
  · exact ((hψ f hf).2.1 v ⟨hv.1, hv.2.trans_le (hδf' f)⟩).2

section Side

variable {h : ℝ} {p : Fin m → ℂ} {Θ : Fin M.c → ℝ → List (Fin m) → ℂ} {ψ : Fin M.c → ℝ → ℂ}
  {s E δ : ℝ}

/-- The heights of the charts, the level included, lie in the closed interval of heights of
every edge that lives on the side of the level. -/
theorem SideData.mem_Icc (hd : M.SideData s E ψ δ) {f : Fin M.c} (hf : M.SideAlive s E f)
    {u : ℝ} (hu : u ∈ Ico 0 δ) : E + s * u ^ 2 ∈ Icc (M.lo f) (M.hi f) := by
  rcases hu.1.eq_or_lt with h0 | h0
  · rw [← h0]
    have e : E + s * (0 : ℝ) ^ 2 = E := by ring
    rw [e]
    rcases hf with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
    · exact ⟨h1, h2.le⟩
    · exact ⟨h1.le, h2⟩
  · have := (hd.alive_iff u ⟨h0, hu.2⟩ f).2 hf
    exact ⟨this.1.le, this.2.le⟩

/-- The connection form on a side of a level has no constant term. -/
theorem sideConnection_nil (hΘ : M.IsWirtingerKZ Θ) (hd : M.SideData s E ψ δ) {x : ℂ × ℝ}
    (hx : x.2 ∈ Ico 0 δ) : M.sideConnection Θ ψ s E [] x = 0 := by
  classical
  rw [sideConnection, Finset.sum_eq_zero, smul_zero]
  intro f _
  split_ifs with hf
  · rw [hΘ.nil f _ (hd.mem_Icc hf hx), mul_zero]
    exact zero_smul ℂ (Milnor.dlogForm (ψ f) x)
  · rfl

/-- The connection form on a side of a level is continuous up to the level, on a box that does
not meet the closure of the edges. -/
theorem continuousOn_sideConnection (hΘ : M.IsWirtingerKZ Θ) (hM : M.IsMorseLike h p)
    (hd : M.SideData s E ψ δ) {B : Set ℂ} {u₀ : ℝ} (hu₀ : u₀ ≤ δ)
    (hB : ∀ z ∈ B, ∀ u ∈ Ico 0 u₀, (z, E + s * u ^ 2) ∉ closure M.curve) (w : List (Fin m)) :
    ContinuousOn (M.sideConnection Θ ψ s E w) (B ×ˢ Ico 0 u₀) := by
  classical
  have hsum : ContinuousOn (fun x : ℂ × ℝ => ∑ f : Fin M.c, if M.SideAlive s E f then
      (M.dir f * Θ f (E + s * x.2 ^ 2) w) • Milnor.dlogForm (ψ f) x else 0)
      (B ×ˢ Ico 0 u₀) := by
    refine continuousOn_finsetSum _ fun f _ => ?_
    by_cases hf : M.SideAlive s E f
    · simp only [if_pos hf]
      have hmaps : MapsTo (fun x : ℂ × ℝ => x.2) (B ×ˢ Ico 0 u₀) (Ioo (-δ) δ) := fun x hx =>
        ⟨by linarith [hx.2.1, hd.pos], hx.2.2.trans_le hu₀⟩
      have hΘc : ContinuousOn (fun x : ℂ × ℝ => Θ f (E + s * x.2 ^ 2) w) (B ×ˢ Ico 0 u₀) :=
        (hΘ.continuousOn f w).comp (by fun_prop) fun x hx =>
          hd.mem_Icc hf ⟨hx.2.1, hx.2.2.trans_le hu₀⟩
      have hA : ContinuousOn (fun x : ℂ × ℝ => M.dir f * Θ f (E + s * x.2 ^ 2) w)
          (B ×ˢ Ico 0 u₀) :=
        continuousOn_const.mul hΘc
      have hD : ContinuousOn (Milnor.dlogForm (ψ f)) (B ×ˢ Ico 0 u₀) := by
        refine continuousOn_dlogForm
          ((hd.contDiffOn f hf).continuousOn.comp continuousOn_snd hmaps)
          (((hd.contDiffOn f hf).continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).comp
            continuousOn_snd hmaps) fun x hx heq => ?_
        rcases hx.2.1.eq_or_lt with h0 | h0
        · have hE : M.lo f ≤ E ∧ E ≤ M.hi f := by
            rcases hf with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
            · exact ⟨h1, h2.le⟩
            · exact ⟨h1.le, h2⟩
          have h1 := hM.endPos_mem_closure hE
          refine hB x.1 hx.1 0 ⟨le_rfl, lt_of_le_of_lt hx.2.1 hx.2.2⟩ ?_
          have e : E + s * (0 : ℝ) ^ 2 = E := by ring
          rw [e, heq, ← h0, hd.zero f hf]
          exact h1
        · have hv : x.2 ∈ Ioo 0 δ := ⟨h0, hx.2.2.trans_le hu₀⟩
          refine hB x.1 hx.1 x.2 hx.2 (subset_closure ⟨f, (hd.alive_iff x.2 hv f).2 hf, ?_⟩)
          change x.1 = M.pos f (E + s * x.2 ^ 2)
          rw [hd.chart f hf x.2 hv]
          exact heq
      exact hA.smul hD
    · simp only [if_neg hf]
      exact continuousOn_const
  exact hsum.const_smul ((2 * (Real.pi : ℂ) * Complex.I)⁻¹)

/-- Off the level, the connection form on a side of a level is the pullback of the connection
form to the coordinates `(z, u)`. -/
theorem sideConnection_eq_pullback (hM : M.IsMorseLike h p) (hd : M.SideData s E ψ δ)
    {x : ℂ × ℝ} (hx : x.2 ∈ Ioo 0 δ) (w : List (Fin m)) :
    M.sideConnection Θ ψ s E w x =
      pullback (M.connection Θ) (halfChart s E) (halfChartDeriv s) w x := by
  classical
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [pullback_apply, sideConnection, connection, smul_apply, _root_.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : M.SideAlive s E f
  · have ha : M.Alive f (E + s * x.2 ^ 2) := (hd.alive_iff x.2 hx f).2 hf
    rw [if_pos hf, if_pos (show M.Alive f (halfChart s E x).2 from ha)]
    simp only [smul_apply]
    congr 1
    have hdiff : DifferentiableAt ℝ (M.pos f) (E + s * x.2 ^ 2) :=
      ((hM.smooth f).differentiableOn (by simp) _ ha).differentiableAt
        (Ioo_mem_nhds ha.1 ha.2)
    have hev : ψ f =ᶠ[𝓝 x.2] fun u => M.pos f (E + s * u ^ 2) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu using (hd.chart f hf u hu).symm
    exact (congrArg (fun L : ℂ × ℝ →L[ℝ] ℂ => L v)
      (dlogForm_comp_halfChartDeriv hdiff hev)).symm
  · rw [if_neg hf, if_neg (show ¬ M.Alive f (halfChart s E x).2 from fun ha =>
      hf ((hd.alive_iff x.2 hx f).1 ha))]
    rfl

/-- An edge that lives on a side of a level has the level in its closed interval of heights. -/
theorem SideAlive.mem_Icc {f : Fin M.c} (hf : M.SideAlive s E f) : M.lo f ≤ E ∧ E ≤ M.hi f := by
  rcases hf with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · exact ⟨h1, h2.le⟩
  · exact ⟨h1.le, h2⟩

/-- The restriction to the level of the connection form on a side of the level is the connection
form on the level: the edges that end at the level on the other side cancel. -/
theorem sideConnection_comp_inl (hΘ : M.IsWirtingerKZ Θ) (hM : M.IsMorseLike h p)
    (hd : M.SideData s E ψ δ) (hs : (s = 1 ∧ E < h) ∨ (s = -1 ∧ 0 < E)) (w : List (Fin m))
    (z : ℂ) :
    (M.sideConnection Θ ψ s E w (z, 0)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ) =
      M.sliceConnection Θ E w z := by
  classical
  refine ContinuousLinearMap.ext fun v => ?_
  have hE0 : E + s * ((z, (0 : ℝ)) : ℂ × ℝ).2 ^ 2 = E := by
    change E + s * (0 : ℝ) ^ 2 = E
    ring
  have hextra : ∑ f : Fin M.c, (if (M.lo f ≤ E ∧ E ≤ M.hi f) ∧ ¬ M.SideAlive s E f then
      M.dir f * Θ f E w / (z - M.endPos f E) else 0) = 0 := by
    rcases hs with ⟨rfl, hE⟩ | ⟨rfl, hE⟩
    · refine Eq.trans ?_ (hΘ.sum_hi_eq_zero hM hE w z)
      refine Finset.sum_congr rfl fun f _ => ?_
      have hiff : ((M.lo f ≤ E ∧ E ≤ M.hi f) ∧ ¬ M.SideAlive 1 E f) ↔ M.hi f = E := by
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          by_contra hne
          exact h3 (Or.inl ⟨rfl, h1, lt_of_le_of_ne h2 (Ne.symm hne)⟩)
        · intro he
          refine ⟨⟨by linarith [hM.lo_lt_hi f], he.ge⟩, ?_⟩
          rintro (⟨-, -, h2⟩ | ⟨h1, -⟩)
          · linarith
          · norm_num at h1
      simp only [hiff]
    · refine Eq.trans ?_ (hΘ.sum_lo_eq_zero hM hE w z)
      refine Finset.sum_congr rfl fun f _ => ?_
      have hiff : ((M.lo f ≤ E ∧ E ≤ M.hi f) ∧ ¬ M.SideAlive (-1) E f) ↔ M.lo f = E := by
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          by_contra hne
          exact h3 (Or.inr ⟨rfl, lt_of_le_of_ne h1 hne, h2⟩)
        · intro he
          refine ⟨⟨he.le, by linarith [hM.lo_lt_hi f]⟩, ?_⟩
          rintro (⟨h1, -⟩ | ⟨-, h2, -⟩)
          · norm_num at h1
          · linarith
      simp only [hiff]
  have hL : ∀ f : Fin M.c, (if M.SideAlive s E f then
      (M.dir f * Θ f (E + s * ((z, (0 : ℝ)) : ℂ × ℝ).2 ^ 2) w) • Milnor.dlogForm (ψ f) (z, 0)
        else 0) ((v, 0) : ℂ × ℝ) =
      if M.SideAlive s E f then M.dir f * Θ f E w / (z - M.endPos f E) * v else 0 := by
    intro f
    by_cases hf : M.SideAlive s E f
    · rw [if_pos hf, if_pos hf, hE0]
      simp only [smul_apply, Milnor.dlogForm_apply, hd.zero f hf, smul_eq_mul]
      simp only [Complex.ofReal_zero, mul_zero, sub_zero]
      ring
    · rw [if_neg hf, if_neg hf]
      rfl
  have hR : ∀ f : Fin M.c, (if M.lo f ≤ E ∧ E ≤ M.hi f then
      (M.dir f * Θ f E w / (z - M.endPos f E)) • ContinuousLinearMap.id ℝ ℂ else 0) v =
      (if M.SideAlive s E f then M.dir f * Θ f E w / (z - M.endPos f E) * v else 0) +
        (if (M.lo f ≤ E ∧ E ≤ M.hi f) ∧ ¬ M.SideAlive s E f then
          M.dir f * Θ f E w / (z - M.endPos f E) else 0) * v := by
    intro f
    by_cases hf : M.SideAlive s E f
    · rw [if_pos hf.mem_Icc, if_pos hf, if_neg (fun hc => hc.2 hf), zero_mul, add_zero]
      rfl
    · by_cases hE : M.lo f ≤ E ∧ E ≤ M.hi f
      · rw [if_pos hE, if_neg hf, if_pos ⟨hE, hf⟩, zero_add]
        rfl
      · rw [if_neg hE, if_neg hf, if_neg (fun hc => hE hc.1), zero_mul, add_zero]
        rfl
  simp only [ContinuousLinearMap.comp_apply, sideConnection, sliceConnection, smul_apply,
    _root_.sum_apply, ContinuousLinearMap.inl_apply]
  congr 1
  rw [Finset.sum_congr rfl fun f _ => hL f, Finset.sum_congr rfl fun f _ => hR f,
    Finset.sum_add_distrib, ← Finset.sum_mul, hextra, zero_mul, add_zero]

end Side

end StringPicture

end Milnor

end Kontsevich

end
