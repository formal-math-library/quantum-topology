/-
Families of sections of the prequantum line bundle from local ones.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.LocalRatio
import Canon.Lemmas.FurtherTheory.Faithful.Relator.Moduli
import Canon.Lemmas.Disproofs.HitchinConnection.SecondOrder

/-!
# Families of sections from local ones

Let there be, near every point of the moduli space, vectors of sections of the prequantum line
bundle with given ratios, of which one has a given connection form, and let everything depend
smoothly on parameters.  They are unique up to a function of the parameters, so they fit together to
sections over the whole moduli space.

## Main definitions

* `FurtherTheory.Faithful.IsFrameAt`: such families of sections.

## Main results

* `FurtherTheory.Faithful.exists_isOpen_isFrameAt`: over the compact moduli space the local families
  exist for the same parameters.
* `FurtherTheory.Faithful.exists_isFrameAt`: local families give a global one.
-/

open FlatConnection QuantumRep.SUn Disproofs Filter Function Set Topology
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The smooth functions without zeros on `U`, extended by one. -/
def smoothUnits (U : Set T) : Subgroup (T → ℂˣ) where
  carrier := {a | (∀ z ∈ U, ContDiffAt ℝ ∞ (fun z => (a z : ℂ)) z) ∧ ∀ z ∉ U, a z = 1}
  mul_mem' := fun {a a'} ha ha' => ⟨fun z hz => by
    simpa using (ha.1 z hz).mul (ha'.1 z hz), fun z hz => by simp [ha.2 z hz, ha'.2 z hz]⟩
  one_mem' := ⟨fun z _ => by simpa using contDiffAt_const, fun z _ => rfl⟩
  inv_mem' := fun {a} ha => ⟨fun z hz => by
    simp only [Pi.inv_apply, Units.val_inv_eq_inv_val]
    exact (ha.1 z hz).inv (a z).ne_zero, fun z hz => by simp [ha.2 z hz]⟩

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d) {m : ℕ}

/-- The vectors `F z` of sections of the line bundle have, for `z` in `U`, the ratios and connection
forms of `z` at `x`, and depend smoothly on `z`. -/
structure IsFrameAt (b : Fin m) (D : T → Set (SpecialUnitaryModuli g n d))
    (c : T → SpecialUnitaryModuli g n d → Fin m → ℂ)
    (β : T → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ)
    (U : Set T) (F : T → Q.Total → Fin m → ℂ) (x : SpecialUnitaryModuli g n d) :
    Prop where
  isSolutionAt : ∀ z ∈ U, IsSolutionAt Q b (D z) (c z) (β z) (F z) x
  continuousAt : ∀ z ∈ U, ∀ p, Q.proj p = x →
    ContinuousAt (fun q : T × Q.Total => F q.1 q.2) (z, p)
  contMDiffAt : ∀ z ∈ U, ∀ p : IrrTotal Q, Q.proj p.1 = x →
    ContMDiffAt (𝓘(ℝ, T).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, Fin m → ℂ) ∞
      (fun q : T × IrrTotal Q => F q.1 q.2.1) (z, p)
  exists_tendsto : ∀ z ∈ U, ∀ v p, Q.proj p = x → ∃ l : Fin m → ℂ, Tendsto
    (fun q : IrrTotal Q => fderiv ℝ (fun z' => F z' q.1) z v) (comap Subtype.val (𝓝 p)) (𝓝 l)

variable {Q} {b : Fin m} {D : T → Set (SpecialUnitaryModuli g n d)}
  {c : T → SpecialUnitaryModuli g n d → Fin m → ℂ}
  {β : T → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ}
  {U U' : Set T}
  {F F' : T → Q.Total → Fin m → ℂ} {x : SpecialUnitaryModuli g n d}

/-- A family of sections is one over every smaller set of parameters. -/
theorem IsFrameAt.mono (h : IsFrameAt Q b D c β U F x) (hU : U' ⊆ U) :
    IsFrameAt Q b D c β U' F x :=
  ⟨fun z hz => h.1 z (hU hz), fun z hz => h.2 z (hU hz), fun z hz => h.3 z (hU hz),
    fun z hz => h.4 z (hU hz)⟩

/-- The covariant derivative of a multiple. -/
theorem covDeriv_const_mul {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    (θ : Π x : X, TangentSpace I x →L[ℝ] ℝ) (k : ℕ) (a : ℂ) {s : X → ℂ} {x : X}
    (hs : MDifferentiableAt I 𝓘(ℝ, ℂ) s x) (v : E) :
    covDeriv I θ k (fun y => a * s y) x v = a * covDeriv I θ k s x v := by
  have h := ((ContinuousLinearMap.mul ℝ ℂ a).hasMFDerivAt.comp x hs.hasMFDerivAt).mfderiv
  simp only [covDeriv]
  erw [h]
  change a * (id (mfderiv I 𝓘(ℝ, ℂ) s x v) : ℂ) + ((k : ℕ) * θ x v : ℝ) * Complex.I * (a * s x) = _
  ring

/-- The frame of one parameter is smooth. -/
theorem IsFrameAt.contMDiffAt_right (h : IsFrameAt Q b D c β U F x) {z : T} (hz : z ∈ U)
    {p : IrrTotal Q} (hp : Q.proj p.1 = x) :
    ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) ∞ (fun q : IrrTotal Q => F z q.1) p :=
  (h.contMDiffAt z hz p hp).comp p (contMDiffAt_const.prodMk contMDiffAt_id)

/-- The frame at one point is smooth in the parameter. -/
theorem IsFrameAt.contDiffAt (h : IsFrameAt Q b D c β U F x) {z : T} (hz : z ∈ U)
    {p : IrrTotal Q} (hp : Q.proj p.1 = x) : ContDiffAt ℝ ∞ (fun z => F z p.1) z :=
  ((h.contMDiffAt z hz p hp).comp z (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt

/-- Multiples of frames are frames. -/
theorem IsFrameAt.smul (hU : IsOpen U) (h : ∀ᶠ y in 𝓝 x, IsFrameAt Q b D c β U F' y)
    (a : smoothUnits U) (hF : ∀ᶠ y in 𝓝 x, ∀ z ∈ U, ∀ p, Q.proj p = y →
      F z p = (a.1 z : ℂ) • F' z p) : IsFrameAt Q b D c β U F x := by
  have h0 := h.self_of_nhds
  have hF0 := hF.self_of_nhds
  have hπ : Continuous Q.proj := Q.isQuotientMap_proj.continuous
  have hev : ∀ p, Q.proj p = x → ∀ᶠ q in 𝓝 p, ∀ z ∈ U, F z q = (a.1 z : ℂ) • F' z q := by
    rintro p rfl
    filter_upwards [hπ.continuousAt.eventually hF] with q hq z hz
    exact hq z hz q rfl
  have hev' : ∀ p : IrrTotal Q, Q.proj p.1 = x → ∀ᶠ q : IrrTotal Q in 𝓝 p, ∀ z ∈ U,
      F z q.1 = (a.1 z : ℂ) • F' z q.1 := fun p hp =>
    continuous_subtype_val.continuousAt.eventually (hev p.1 hp)
  have hdiff : ∀ z ∈ U, ∀ p : IrrTotal Q, Q.proj p.1 = x → ∀ i, MDifferentiableAt
      (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (fun q : IrrTotal Q => F' z q.1 i) p := fun z hz p hp i =>
    ((contDiff_apply ℝ ℂ i).contDiffAt.contMDiffAt.comp p
      (h0.contMDiffAt_right hz hp)).mdifferentiableAt (by simp)
  have hcov : ∀ z ∈ U, ∀ (p : IrrTotal Q) i v, Q.proj p.1 = x →
      Q.cov 1 (fun q => F z q.1 i) p v = a.1 z * Q.cov 1 (fun q => F' z q.1 i) p v :=
    fun z hz p i v hp => by
      have e : (fun q : IrrTotal Q => F z q.1 i) =ᶠ[𝓝 p] fun q => (a.1 z : ℂ) * F' z q.1 i := by
        filter_upwards [hev' p hp] with q hq
        exact congrFun (hq z hz) i
      exact (covDeriv_congr Q.θ e _ v).trans (covDeriv_const_mul Q.θ _ _ (hdiff z hz p hp i) v)
  refine ⟨fun z hz => ⟨fun p hp => ?_, fun u p hp => ?_, fun p hp => ?_, fun p hp hx => ?_,
    fun p hp hx => ?_, fun p hp hx v => ?_⟩, fun z hz p hp => ?_, fun z hz p hp => ?_,
      fun z hz v p hp => ?_⟩
  · refine (((h0.1 z hz).continuousAt p hp).const_smul (a.1 z : ℂ)).congr ?_
    filter_upwards [hev p hp] with q hq
    exact (hq z hz).symm
  · rw [hF0 z hz p hp, hF0 z hz (u • p) (((Q.proj_eq_iff p _).2 ⟨u, rfl⟩).symm.trans hp), smul_comm,
      (h0.1 z hz).smul_eq u p hp]
  · rw [hF0 z hz p hp]
    exact smul_ne_zero (a.1 z).ne_zero ((h0.1 z hz).ne_zero p hp)
  · rw [hF0 z hz p hp, Pi.smul_apply, (h0.1 z hz).base_eq_zero p hp hx, smul_zero]
  · rw [hF0 z hz p hp, Pi.smul_apply, smul_assoc, ← (h0.1 z hz).eq_smul p hp hx]
  · rw [hcov z hz p b v hp, (h0.1 z hz).cov_eq p hp hx v, hF0 z hz p.1 hp, Pi.smul_apply,
      smul_eq_mul, mul_left_comm]
  · refine ((ContinuousAt.comp (g := fun z => (a.1 z : ℂ)) (f := Prod.fst) (a.2.1 z hz).continuousAt
      continuousAt_fst).smul (h0.continuousAt z hz p hp)).congr ?_
    filter_upwards [(hU.eventually_mem hz).prod_nhds (hev p hp)] with q hq
    exact (hq.2 q.1 hq.1).symm
  · have h1 : ContMDiffAt (𝓘(ℝ, T).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
        (fun q : T × IrrTotal Q => (a.1 q.1 : ℂ)) (z, p) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, T)) (g := fun z => (a.1 z : ℂ)) (f := Prod.fst) (z, p)
        (a.2.1 z hz).contMDiffAt contMDiffAt_fst
    refine ((contDiff_smul (𝕜 := ℝ) (𝕜' := ℂ) (F := Fin m → ℂ)).contDiffAt.contMDiffAt.comp (z, p)
      (h1.prodMk_space (h0.contMDiffAt z hz p hp))).congr_of_eventuallyEq ?_
    filter_upwards [(hU.eventually_mem hz).prod_nhds (hev' p hp)] with q hq
    exact hq.2 q.1 hq.1
  · obtain ⟨l, hl⟩ := h0.exists_tendsto z hz v p hp
    have h1 : Tendsto (fun q : IrrTotal Q => F' z q.1) (comap Subtype.val (𝓝 p)) (𝓝 (F' z p)) :=
      ((h0.1 z hz).continuousAt p hp).tendsto.comp tendsto_comap
    refine ⟨(a.1 z : ℂ) • l + fderiv ℝ (fun z => (a.1 z : ℂ)) z v • F' z p,
      ((hl.const_smul _).add (h1.const_smul _)).congr' ?_⟩
    filter_upwards [tendsto_comap.eventually ((hev p hp).and
      ((hp ▸ hπ.continuousAt.tendsto : Tendsto Q.proj (𝓝 p) (𝓝 x)).eventually h))] with q hq
    have h2 : (fun z' => F z' q.1) =ᶠ[𝓝 z] fun z' => (a.1 z' : ℂ) • F' z' q.1 := by
      filter_upwards [hU.mem_nhds hz] with z' hz'
      exact hq.1 z' hz'
    rw [h2.fderiv_eq, fderiv_fun_smul ((a.2.1 z hz).differentiableAt (by simp))
      ((hq.2.contDiffAt hz rfl).differentiableAt (by simp))]
    rfl

/-- Two frames over a connected set differ by a function of the parameter. -/
theorem exists_smoothUnits (hU : IsOpen U) (hirr : Dense (irreducibleModuli g n d))
    (hext : ExtendsConstants g n d) (hD : ∀ z ∈ U, Dense (D z)ᶜ)
    {N : Set (SpecialUnitaryModuli g n d)} (hNo : IsOpen N) (hNc : IsConnected N)
    (h : ∀ y ∈ N, IsFrameAt Q b D c β U F y) (h' : ∀ y ∈ N, IsFrameAt Q b D c β U F' y) :
    ∃ a : smoothUnits U, ∀ z ∈ U, ∀ p, Q.proj p ∈ N → F z p = (a.1 z : ℂ) • F' z p := by
  classical
  obtain ⟨y, hy, hyi⟩ := hirr.inter_open_nonempty N hNo hNc.nonempty
  obtain ⟨q, rfl⟩ := Q.isQuotientMap_proj.surjective y
  let p₁ : IrrTotal Q := ⟨q, hyi⟩
  let l : T → ℂ := fun z => factor (F z q, F' z q)
  have hl : ∀ z ∈ U, l z ≠ 0 ∧ ∀ p, Q.proj p ∈ N → F z p = l z • F' z p := fun z hz => by
    obtain ⟨r, hr, hrF⟩ := exists_ratio (hD z hz) hext hNo (fun y hy => (h y hy).1 z hz)
      (fun y hy => (h' y hy).1 z hz) (fun p hp => (h _ hp).contMDiffAt_right hz rfl)
      fun p hp => (h' _ hp).contMDiffAt_right hz rfl
    have e : l z = r (Q.proj q) := by
      simp only [l, hrF q hy]
      exact factor_smul (((h' _ hy).1 z hz).ne_zero q rfl) _
    refine ⟨e ▸ (hr _ hy).1, fun p hp => ?_⟩
    rw [hrF p hp, e, eq_of_isPreconnected hNc.isPreconnected (φ := r) (fun x hx =>
      ⟨_, mem_nhdsWithin_of_mem_nhds (hr x hx).2, fun _ h => h⟩) hp hy]
  refine ⟨⟨fun z => if hz : z ∈ U then Units.mk0 (l z) (hl z hz).1 else 1, fun z hz => ?_,
    fun z hz => dif_neg hz⟩, fun z hz p hp => ?_⟩
  · refine ContDiffAt.congr_of_eventuallyEq (f := l) ((contDiffAt_factor
      (((h' _ hy).1 z hz).ne_zero q rfl)).comp z (((h _ hy).contDiffAt hz (p := p₁) rfl).prodMk
        ((h' _ hy).contDiffAt hz (p := p₁) rfl))) ?_
    filter_upwards [hU.mem_nhds hz] with z' hz'
    simp [hz']
  · simpa [hz] using (hl z hz).2 p hp

/-- Over the compact moduli space the local frames exist for the same parameters. -/
theorem exists_isOpen_isFrameAt {z₀ : T}
    (h : ∀ x, ∃ U ∈ 𝓝 z₀, ∃ F, ∀ᶠ y in 𝓝 x, IsFrameAt Q b D c β U F y) :
    ∃ U, IsOpen U ∧ z₀ ∈ U ∧ ∀ x, ∃ F, ∀ᶠ y in 𝓝 x, IsFrameAt Q b D c β U F y := by
  have : CompactSpace (SpecialUnitaryModuli g n d) := compactSpace_moduli
  choose V hV F hF using h
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover _ fun x _ => (hF x).eventually_nhds
  refine ⟨interior (⋂ x ∈ t, V x), isOpen_interior, mem_interior_iff_mem_nhds.2
    ((biInter_finset_mem t).2 fun x _ => hV x), fun x => ?_⟩
  obtain ⟨y, hy, hx⟩ : ∃ y ∈ t, ∀ᶠ z in 𝓝 x, IsFrameAt Q b D c β (V y) (F y) z := by
    simpa using ht (mem_univ x)
  refine ⟨F y, hx.mono fun z hz => hz.mono fun w hw => ?_⟩
  have h1 := interior_subset hw
  simp only [mem_iInter] at h1
  exact h1 y hy

/-- **Local frames give a global one.** -/
theorem exists_isFrameAt [LocallyConnectedSpace (SpecialUnitaryModuli g n d)]
    (hU : IsOpen U) (hirr : Dense (irreducibleModuli g n d)) (hext : ExtendsConstants g n d)
    (hD : ∀ z ∈ U, Dense (D z)ᶜ) (h : ∀ x, ∃ F, ∀ᶠ y in 𝓝 x, IsFrameAt Q b D c β U F y) :
    ∃ F, ∀ x, IsFrameAt Q b D c β U F x := by
  have : CompactSpace (SpecialUnitaryModuli g n d) := compactSpace_moduli
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  choose F hF using h
  choose O hO using fun x => eventually_nhds_iff.1 (hF x)
  have hfr : ∀ p, ∀ y ∈ O p, IsFrameAt Q b D c β U (F p) y := fun p => (hO p).1
  have hi : ∀ p, p ∈ O p := fun p => (hO p).2.2
  have key : ∀ p q x, x ∈ O p → x ∈ O q → ∃ a : smoothUnits U, ∀ᶠ y in 𝓝 x, ∀ z ∈ U, ∀ s,
      Q.proj s = y → F p z s = (a.1 z : ℂ) • F q z s := fun p q x hp hq => by
    obtain ⟨N, hNO, hNo, hxN, hNc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
      inferInstance x _ (((hO p).2.1.inter (hO q).2.1).mem_nhds ⟨hp, hq⟩)
    obtain ⟨a, ha⟩ := exists_smoothUnits hU hirr hext hD hNo hNc
      (fun y hy => hfr p y (hNO hy).1) fun y hy => hfr q y (hNO hy).2
    refine ⟨a, ?_⟩
    filter_upwards [hNo.mem_nhds hxN] with y hy z hz s hs
    exact ha z hz s (hs ▸ hy)
  have huniq : ∀ (a a' : smoothUnits U) p s, Q.proj s ∈ O p →
      (∀ z ∈ U, (a.1 z : ℂ) • F p z s = (a'.1 z : ℂ) • F p z s) → a = a' :=
    fun a a' p s hs h => Subtype.ext <| funext fun z => by
      by_cases hz : z ∈ U
      · exact Units.ext (smul_left_injective ℂ (((hfr p _ hs).1 z hz).ne_zero s rfl) (h z hz))
      · rw [a.2.2 z hz, a'.2.2 z hz]
  classical
  let r : SpecialUnitaryModuli g n d → SpecialUnitaryModuli g n d → smoothUnits U := fun p x =>
    if h : x ∈ O p then (key p x x h (hi x)).choose else 1
  have hr : ∀ p s, Q.proj s ∈ O p → ∀ z ∈ U, F p z s =
      ((r p (Q.proj s)).1 z : ℂ) • F (Q.proj s) z s := fun p s hs z hz => by
    simp only [r, dif_pos hs]
    exact (key p _ _ hs (hi _)).choose_spec.self_of_nhds z hz s rfl
  have hr' : ∀ p q x, x ∈ O p ∩ O q → ∀ᶠ y in 𝓝 x, r p y / r q y = r p x / r q x := by
    intro p q x hx
    obtain ⟨a, ha⟩ := key p q x hx.1 hx.2
    have h1 : ∀ᶠ y in 𝓝 x, r p y / r q y = a := by
      filter_upwards [ha, (hO p).2.1.mem_nhds hx.1, (hO q).2.1.mem_nhds hx.2]
        with y h2 h3 h4
      obtain ⟨s, rfl⟩ := Q.isQuotientMap_proj.surjective y
      rw [div_eq_iff_eq_mul]
      refine huniq _ _ (Q.proj s) s (hi _) fun z hz => ?_
      rw [← hr p s h3 z hz, h2 z hz s rfl, hr q s h4 z hz, smul_smul]
      rfl
    filter_upwards [h1] with y hy
    rw [hy, h1.self_of_nhds]
  obtain ⟨a, ha⟩ := exists_flatSection (isFlatAcyclic_moduli Q.two_le_genus Q.rank_pos)
    (fun p => (hO p).2.1) hi hr'
  refine ⟨fun z s => ((a (Q.proj s)).1 z : ℂ) • F (Q.proj s) z s,
    fun x => .smul (F' := F x) hU ?_ (a x / r x x) ?_⟩
  · filter_upwards [(hO x).2.1.mem_nhds (hi x)] with y hy
    exact hfr x y hy
  · filter_upwards [ha x x (hi x), (hO x).2.1.mem_nhds (hi x)] with y h1 h2 z hz s hs
    subst hs
    rw [← h1, hr x s h2 z hz, smul_smul]
    congr 1
    have h3 := congrArg (fun a : smoothUnits U => (a.1 z : ℂ)) (div_mul_cancel (a (Q.proj s))
      (r x (Q.proj s)))
    exact h3.symm

end FurtherTheory.Faithful

end
