import Canon.Lemmas.HigherFusion.Ribbon.Bun.CompatibleCharts
import Canon.Lemmas.HigherFusion.Ribbon.Bun.ConicalTopology
import Canon.Lemmas.HigherFusion.Ribbon.Bun.WallProjections

/-!
# Structures that are smooth across the walls

Near a wall with two sides the coordinates of a conically smooth family are smooth only on either
side.  A projection to the wall with a height gives other coordinates, which are compatible.  So the
family is the conically smooth structure of a space that is smooth across its walls.

## Main results

* `HigherFusion.SmoothSpace.IsConicallySmooth.exists_bend_eq_of_isChart`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion.SmoothSpace

variable {P : ParameterSpace} {Y : SmoothSpace P 0} {D : ∀ k : ℕ, Set (Plot P (0 : Fin 1) k)}

/-- The smooth maps to the space and the maps of the class `D`, as maps to its points. -/
def mapClass (Y : SmoothSpace P 0) (D : ∀ k : ℕ, Set (Plot P (0 : Fin 1) k)) : MapClass Y.Carrier :=
  fun k => {c | ∃ d ∈ Y.smooth 0 k ∪ D k, d.domain = c.1 ∧ ∀ v ∈ c.1, (c.2 v).1 = d.point v}

/-- A map to the space as a map to its points. -/
theorem exists_eq_val [Nonempty Y.Carrier] {k : ℕ} {c : Plot P (0 : Fin 1) k}
    (hc : ∀ v ∈ c.domain, c.point v ∈ Y.space) :
    ∃ F : (Fin k → ℝ) → Y.Carrier, ∀ v ∈ c.domain, (F v).1 = c.point v := by
  have H v : ∃ y : Y.Carrier, v ∈ c.domain → y.1 = c.point v := by
    by_cases hv : v ∈ c.domain
    · exact ⟨⟨_, hc v hv⟩, fun _ => rfl⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hv⟩
  exact Classical.skolem.1 H

/-- This map is continuous if the inverse images of open sets are open. -/
theorem continuousOn_of_eq_val {k : ℕ} {c : Plot P (0 : Fin 1) k} {F : (Fin k → ℝ) → Y.Carrier}
    (hF : ∀ v ∈ c.domain, (F v).1 = c.point v) (hc : ∀ N, Y.IsOpen N → ∀ v ∈ c.domain,
      c.point v ∈ N → ∀ᶠ w in 𝓝[c.domain] v, c.point w ∈ N) : ContinuousOn F c.domain := by
  refine fun v hv => tendsto_nhds.2 fun N hN hvN => ?_
  filter_upwards [hc _ hN v hv ⟨_, hvN, hF v hv⟩, self_mem_nhdsWithin] with w hw hw'
  obtain ⟨z, hz, e⟩ := hw
  exact (congrArg (· ∈ N) (Carrier.ext (e.trans (hF w hw').symm))).mp hz

variable [FiniteDimensional ℝ P.Vec] {ι : Type}

/-- The coordinates near the walls with two sides. -/
theorem exists_isTwoSidedAtlas [Nonempty Y.Carrier] (hD : ∀ k, ∀ c ∈ D k, ∀ v ∈ c.domain,
      c.point v ∈ Y.space ∧ ∀ O, Y.IsOpen O → c.point v ∈ O → ∀ᶠ w in 𝓝[c.domain] v, c.point w ∈ O)
    {O : ι → Set (P.Places 0)} {t : ι → P.Places 0 → Fin 3 → ℝ}
    {κ : ι → (Fin 3 → ℝ) × P.Point → P.Places 0}
    (h : ∀ i, Y.IsChart True (univ, {0}) (O i) (t i) (κ i))
    (ht : ∀ i k, ∀ c ∈ D k, ∀ v ∈ c.domain, c.point v ∈ O i →
      ContDiffWithinAt ℝ ∞ (fun w => t i (c.point w)) c.domain v) :
    ∃ κ' : ι → (Fin 3 → ℝ) × P.Point → Y.Carrier, IsTwoSidedAtlas (Y.mapClass D) (fun x => x.1.1.1)
      {x | x.1 ∈ Y.wall} (fun i => {x | x.1 ∈ O i}) (fun i x => t i x.1) κ' := by
  have H i z : ∃ y : Y.Carrier, κ i z ∈ Y.space → y.1 = κ i z := by
    by_cases hz : κ i z ∈ Y.space
    · exact ⟨⟨_, hz⟩, fun _ => rfl⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hz⟩
  choose κ' hκ' using H
  have hl i (y : Y.Carrier) (hy : y.1 ∈ O i) : κ' i (t i y.1, y.1.1.1) = y :=
    have e := ((h i).left_inv _ hy).2
    Carrier.ext ((hκ' i _ (e.symm ▸ y.2)).trans e)
  refine ⟨κ', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_def.2 fun U hU => (Y.isOpen_base (hU.preimage continuous_fst)).isOpen_carrier
  · rintro k ⟨S, c⟩ ⟨d, hd, rfl, hc⟩
    exact continuousOn_of_eq_val hc fun N hN v hv hvN => hd.elim (fun hd => hN 0 k d hd v hv hvN)
      fun hd => (hD k d hd v hv).2 N hN hvN
  · rintro k ⟨S, c⟩ ⟨d, hd, rfl, hc⟩
    exact (contDiff_fst.comp_contDiffOn d.contDiffOn).congr fun v hv =>
      congrArg (fun x => P.vec x.1.1) (hc v hv)
  · exact fun i => (h i).isOpen.isOpen_carrier
  · exact fun i y hy => continuousAt_fst.comp ((h i).continuousAt hy)
  · intro i y hy
    filter_upwards [(h i).isOpen.isOpen_carrier.mem_nhds hy] with z hz k c hc v hv hcv
    obtain ⟨S, c⟩ := c
    obtain ⟨d, hd, rfl, hc⟩ := hc
    subst hcv
    have hvO : d.point v ∈ O i := hc v hv ▸ hz
    exact (hd.elim (fun hd => (h i).contDiffWithinAt hd hv hvO)
      fun hd => ht i k d hd v hv hvO).congr (fun w hw => congrArg (t i) (hc w hw))
        (congrArg (t i) (hc v hv))
  · exact hl
  · intro i y hy
    filter_upwards [(h i).right_inv _ hy] with z hz
    obtain ⟨h₁, h₂, h₃⟩ := hz trivial
    have e := hκ' i z ((h i).subset h₁)
    exact ⟨(congrArg (t i) e).trans h₂, (congrArg (fun x => x.1.1) e).trans h₃⟩
  · intro i y hy
    refine tendsto_nhds.2 fun N hN hyN => ?_
    filter_upwards [(h i).eventually_mem hy hN ⟨y, hl i y hy ▸ hyN, rfl⟩] with z hz
    obtain ⟨x, hx, e⟩ := hz trivial
    exact (congrArg (· ∈ N) (Carrier.ext (e.trans (hκ' i z (e ▸ x.2)).symm))).mp hx
  · exact fun i y hy => (h i).mem_wall _ hy
  · intro i k S c hcO hct hcb ⟨s, hs⟩
    let d : Plot P (0 : Fin 1) k :=
      ⟨S, fun v => ⟨((c v).1.1.1, fun i => i.elim0), fun i => i.elim0⟩, fun v => (c v).1.2,
        hcb.prodMk contDiffOn_const⟩
    have hd v : d.point v = (c v).1 := Prod.ext (Prod.ext rfl (Subsingleton.elim _ _)) rfl
    refine ⟨d, .inl (((h i).mem_smooth k d fun v hv => hd v ▸ hcO v hv).2 ⟨?_, fun _ _ v hv =>
      ⟨s, ?_⟩⟩), rfl, fun v hv => (hd v).symm⟩
    · exact hct.congr fun v hv => congrArg (t i) (hd v)
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact hd w ▸ hs w hw
  · exact fun i j y hy hy' hyw => (h i).exists_sign_eq (h j) hy hy' hyw

/-- Numbers with the same sign lie on the same side. -/
theorem nonneg_of_sign_eq {s : ℤˣ} {a b : ℝ} (h : SignType.sign a = SignType.sign b)
    (ha : 0 ≤ ((s : ℤ) : ℝ) * a) : 0 ≤ ((s : ℤ) : ℝ) * b := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using sign_nonneg_iff.1 (h ▸ sign_nonneg_iff.2 (by simpa using ha))
  · simpa using sign_nonpos_iff.1 (h ▸ sign_nonpos_iff.2 (by simpa using ha))

/-- **The new coordinates near a wall with two sides** are coordinates of the conically smooth
family. -/
theorem exists_isChart_straighten {O : ι → Set (P.Places 0)} {t : ι → P.Places 0 → Fin 3 → ℝ}
    {κ : ι → (Fin 3 → ℝ) × P.Point → P.Places 0}
    (h : ∀ i, Y.IsChart True (univ, {0}) (O i) (t i) (κ i))
    (hD : ∀ k, ∀ c ∈ D k, ∀ v ∈ c.domain, c.point v ∈ Y.space)
    {κ' : ι → (Fin 3 → ℝ) × P.Point → Y.Carrier} (hA : IsTwoSidedAtlas (Y.mapClass D)
      (fun x => x.1.1.1) {x | x.1 ∈ Y.wall} (fun i => {x | x.1 ∈ O i}) (fun i x => t i x.1) κ')
    {f : Y.Carrier → Y.Carrier × ℝ} {y : Y.Carrier} (hf : IsProjectionAt (Y.mapClass D)
      (fun x => x.1.1.1) {x | x.1 ∈ Y.wall} (fun i => {x | x.1 ∈ O i}) (fun i x => t i x.1) f y)
    {i : ι} (hy : y.1 ∈ O i) (hyw : y.1 ∈ Y.wall) : ∃ N θ κ, y.1 ∈ N ∧ N ⊆ O i ∧
      Y.IsChart True (univ, {0}) N θ κ ∧
        (∀ z : Y.Carrier, θ z.1 = straighten (fun x => t i x.1) f z) ∧
          ∀ k, ∀ c ∈ D k, ∀ v ∈ c.domain, c.point v ∈ N →
            ContDiffWithinAt ℝ ∞ (fun w => θ (c.point w)) c.domain v := by
  have : Nonempty Y.Carrier := ⟨y⟩
  let t' : Y.Carrier → Fin 3 → ℝ := straighten (fun x => t i x.1) f
  let θ : P.Places 0 → Fin 3 → ℝ := Function.extend Carrier.val t' 0
  have hθ (z : Y.Carrier) : θ z.1 = t' z :=
    Function.Injective.extend_apply (fun _ _ h => Carrier.ext h) t' 0 z
  obtain ⟨l, hl, hr, hc, hK⟩ := hA.exists_straighten_inverse hf hy hyw
  choose K hK hKt using hK
  have hst := hA.eventually_straighten hf hy
  have hy' : t' y = t i y.1 := hst.self_of_nhds.1 hyw
  have ht' : ContinuousAt (fun z => (t' z, P.vec z.1.1.1)) y :=
    (hA.continuousAt_of_isSmoothNear (hf.isSmoothNear i hy) hy hyw).prodMk
      (P.continuous_vec.comp hA.continuous_base).continuousAt
  rw [ContinuousAt, hy'] at ht'
  obtain ⟨N₀, hN₀, hN₀o, hyN₀⟩ := eventually_nhds_iff.1
    (((hf.isSmoothNear i hy).and ((hA.isOpen i).eventually_mem hy)).and ((hl.and hst).and
      (eventually_all.2 fun s => (ht'.eventually (hK s)).and (hKt s))))
  have hl' : l (t i y.1, y.1.1.1) = y := hy' ▸ hl.self_of_nhds
  obtain ⟨B, hB, hBo, hyB⟩ := eventually_nhds_iff.1
    ((hc.eventually (hl'.symm ▸ hN₀o.mem_nhds hyN₀)).and hr)
  -- the part on which the new coordinates are coordinates
  let N : Set (P.Places 0) := Carrier.val '' N₀ ∩ {x | (θ x, x.1.1) ∈ B}
  have hNs {k} {c : Plot P (0 : Fin 1) k} (hc : c ∈ Y.smooth 0 k ∪ D k) {v} (hv : v ∈ c.domain)
      (hvN : c.point v ∈ N) : ContDiffWithinAt ℝ ∞ (fun w => θ (c.point w)) c.domain v := by
    obtain ⟨F, hF⟩ := exists_eq_val (hc.elim (Y.mem_space 0 k c) (hD k c))
    obtain ⟨⟨z, hz, e⟩, -⟩ := hvN
    have e' w (hw : w ∈ c.domain) : θ (c.point w) = t' (F w) := hF w hw ▸ hθ _
    exact ((hN₀ z hz).1.1 k (c.domain, F) ⟨c, hc, rfl, hF⟩ v hv
      (Carrier.ext ((hF v hv).trans e.symm))).congr e' (e' v hv)
  have hy'' : (θ y.1, y.1.1.1) ∈ B := by rwa [hθ, hy']
  have hNO : N ⊆ O i := by
    rintro _ ⟨⟨z, hz, rfl⟩, -⟩
    exact (hN₀ z hz).1.2
  refine ⟨N, θ, fun z => (l z).1, ⟨⟨y, hyN₀, rfl⟩, hy''⟩, hNO, ?_, hθ,
    fun k c hc v hv hvN => hNs (.inr hc) hv hvN⟩
  have hsign : ∀ x ∈ N, SignType.sign (θ x 2) = SignType.sign (t i x 2) := by
    rintro _ ⟨⟨z, hz, rfl⟩, -⟩
    exact hθ z ▸ (hN₀ z hz).2.1.2.2
  refine ⟨fun j k c hc v hv hvN => ?_, ?_, ?_, ?_, fun x hx => ?_, fun k c hcN => ?_⟩
  · obtain rfl := Fin.fin_one_eq_zero j
    exact (hN₀o 0 k c hc v hv hvN.1).and (((hNs (.inl hc) hv hvN).continuousWithinAt.prodMk
      (continuousAt_fst.comp_continuousWithinAt (c.continuousOn_point v hv))).eventually
        (hBo.mem_nhds hvN.2))
  · rintro _ ⟨⟨z, -, rfl⟩, -⟩
    exact z.2
  · rintro _ ⟨⟨z, hz, rfl⟩, -⟩
    refine ⟨trivial, ?_⟩
    rw [hθ]
    exact congrArg Carrier.val (hN₀ z hz).2.1.1
  · intro x hx
    filter_upwards [hBo.mem_nhds hx.2] with z hz _
    obtain ⟨h₁, h₂, h₃⟩ := hB z hz
    have h₂ := (hθ _).trans h₂
    exact ⟨⟨⟨_, h₁, rfl⟩, (congrArg (· ∈ B) (Prod.ext h₂ h₃)).mpr hz⟩, h₂, h₃⟩
  · refine ((h i).mem_wall x (hNO hx)).trans ?_
    rw [mem_singleton_iff, mem_singleton_iff, ← sign_eq_zero_iff, ← hsign x hx, sign_eq_zero_iff]
  · refine ⟨fun hs => ⟨fun v hv => hNs (.inl hs) hv (hcN v hv), fun _ _ v hv => ?_⟩,
      fun hs => ((h i).mem_smooth k c fun v hv => hNO (hcN v hv)).2 ⟨fun v hv => ?_,
        fun _ _ v hv => ?_⟩⟩
    · obtain ⟨s, hs⟩ :=
        (((h i).mem_smooth k c fun v hv => hNO (hcN v hv)).1 hs).2 trivial ⟨0, rfl⟩ v hv
      refine ⟨s, ?_⟩
      filter_upwards [hs, self_mem_nhdsWithin] with w hw hw'
      exact nonneg_of_sign_eq (hsign _ (hcN w hw')).symm hw
    · obtain ⟨s, hs'⟩ := hs.2 trivial ⟨0, rfl⟩ v hv
      have e (w) (hw : w ∈ c.domain) (hws : 0 ≤ ((s : ℤ) : ℝ) * θ (c.point w) 2) :
          t i (c.point w) = K s (θ (c.point w), P.vec (c.point w).1.1) := by
        have hws := nonneg_of_sign_eq (hsign _ (hcN w hw)) hws
        obtain ⟨⟨z, hz, e⟩, -⟩ := hcN w hw
        rw [← e] at hws ⊢
        exact hθ z ▸ ((hN₀ z hz).2.2 s).2 hws
      have hKs : ContDiffAt ℝ ∞ (K s) (θ (c.point v), P.vec (c.point v).1.1) := by
        obtain ⟨⟨z, hz, e⟩, -⟩ := hcN v hv
        exact e ▸ hθ z ▸ ((hN₀ z hz).2.2 s).1
      refine (hKs.comp_contDiffWithinAt v ((hs.1 v hv).prodMk
        (contDiff_fst.comp_contDiffOn c.contDiffOn v hv))).congr_of_eventuallyEq ?_
          (e v hv (hs'.self_of_nhdsWithin hv))
      filter_upwards [hs', self_mem_nhdsWithin] with w hw hw' using e w hw' hw
    · obtain ⟨s, hs⟩ := hs.2 trivial ⟨0, rfl⟩ v hv
      refine ⟨s, ?_⟩
      filter_upwards [hs, self_mem_nhdsWithin] with w hw hw'
      exact nonneg_of_sign_eq (hsign _ (hcN w hw')) hw

/-- A conically smooth family has compatible coordinates, along which the maps of the class `D` are
smooth, if near every point of a wall with two sides there are coordinates that are smooth along
these maps, and if elsewhere these maps are already smooth. -/
theorem IsConicallySmooth.exists_compatible (hY : Y.IsConicallySmooth)
    (hD : ∀ k, ∀ c ∈ D k, ∀ v ∈ c.domain, c.point v ∈ Y.space ∧
      ∀ O, Y.IsOpen O → c.point v ∈ O → ∀ᶠ w in 𝓝[c.domain] v, c.point w ∈ O)
    (h : ∀ x, Y.IsTwoSidedAt x → ∃ O t κ, x ∈ O ∧ Y.IsChart True (univ, {0}) O t κ ∧
      ∀ k, ∀ c ∈ D k, ∀ v ∈ c.domain, c.point v ∈ O →
        ContDiffWithinAt ℝ ∞ (fun w => t (c.point w)) c.domain v)
    (h' : ∀ k, ∀ c ∈ D k, ∀ v ∈ c.domain, ¬Y.IsTwoSidedAt (c.point v) → ∃ d ∈ Y.smooth 0 k,
      ∀ᶠ w in 𝓝[c.domain] v, w ∈ d.domain ∧ d.base w = c.base w ∧ d.place w = c.place w) :
    ∃ (m : Y.Carrier → Set ℝ × Set ℝ) (O : Y.Carrier → Set (P.Places 0))
      (t : Y.Carrier → P.Places 0 → Fin 3 → ℝ)
      (κ : Y.Carrier → (Fin 3 → ℝ) × P.Point → P.Places 0),
      (∀ x, m x ∈ wallModels ∧ x.1 ∈ O x ∧ Y.IsChart True (m x) (O x) (t x) (κ x)) ∧
      (∀ x k, ∀ c ∈ D k, ∀ v ∈ c.domain, c.point v ∈ O x →
        ContDiffWithinAt ℝ ∞ (fun w => t x (c.point w)) c.domain v) ∧
      ∀ x y k (c : Plot P (0 : Fin 1) k), (∀ v ∈ c.domain, c.point v ∈ O x ∩ O y) →
        ContDiffOn ℝ ∞ (fun v => t x (c.point v)) c.domain →
          ContDiffOn ℝ ∞ (fun v => t y (c.point v)) c.domain := by
  rcases isEmpty_or_nonempty Y.Carrier with hE | hE
  · exact ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
      isEmptyElim⟩
  have := hY.t2Space
  have := hY.locallyCompactSpace
  have := hY.secondCountableTopology
  choose O t κ hxO hO hs using fun i : {x // Y.IsTwoSidedAt x} => h i.1 i.2
  obtain ⟨κ', hA⟩ := exists_isTwoSidedAtlas hD hO hs
  obtain ⟨f, hf⟩ := hA.exists_isProjectionAt
  have H (x : Y.Carrier) : ∃ m N θ κ, m ∈ wallModels ∧ x.1 ∈ N ∧ Y.IsChart True m N θ κ ∧
      (∀ k, ∀ c ∈ D k, ∀ v ∈ c.domain, c.point v ∈ N →
        ContDiffWithinAt ℝ ∞ (fun w => θ (c.point w)) c.domain v) ∧
      ∀ y ∈ N, Y.IsTwoSidedAt y → ∃ i, y ∈ O i ∧
        ∀ z : Y.Carrier, θ z.1 = straighten (fun x => t i x.1) f z := by
    by_cases hx : Y.IsTwoSidedAt x.1
    · obtain ⟨N, θ, κ, hxN, hNO, hN, hθ, hs⟩ := exists_isChart_straighten hO
        (fun k c hc v hv => (hD k c hc v hv).1) hA (hf ⟨_, hx⟩ x (hxO ⟨_, hx⟩) hx.1)
          (hxO ⟨_, hx⟩) hx.1
      exact ⟨_, N, θ, κ, by simp [wallModels], hxN, hN, hs, fun y hy _ => ⟨_, hNO hy, hθ⟩⟩
    · obtain ⟨m, hm, N, θ, κ, hxN, hN, hNx⟩ := hY.exists_isChart_of_not_isTwoSidedAt x.2 hx
      refine ⟨m, N, θ, κ, hm, hxN, hN, fun k c hc v hv hvN => ?_,
        fun y hy hyw => absurd hyw (hNx y hy)⟩
      obtain ⟨d, hd, H⟩ := h' k c hc v hv (hNx _ hvN)
      have e {w} (hw : w ∈ d.domain ∧ d.base w = c.base w ∧ d.place w = c.place w) :
          c.point w = d.point w := by rw [Plot.point, ← hw.2.1, ← hw.2.2, Plot.point]
      have hv' := H.self_of_nhdsWithin hv
      exact ((hN.contDiffWithinAt hd hv'.1 (e hv' ▸ hvN)).mono_of_mem_nhdsWithin
        (H.mono fun w hw => hw.1)).congr_of_eventuallyEq (H.mono fun w hw => congrArg θ (e hw))
          (congrArg θ (e hv'))
  choose m N θ κ'' hm hxN hN hs hst using H
  refine ⟨m, N, θ, κ'', fun x => ⟨hm x, hxN x, hN x⟩, hs, fun x y k c hc hct v hv => ?_⟩
  by_cases hvw : Y.IsTwoSidedAt (c.point v)
  · obtain ⟨i, hi, hθi⟩ := hst x _ (hc v hv).1 hvw
    obtain ⟨j, hj, hθj⟩ := hst y _ (hc v hv).2 hvw
    obtain ⟨F, hF⟩ := exists_eq_val (c := c) fun w hw => (hN x).subset (hc w hw).1
    have hF' := continuousOn_of_eq_val hF fun N' hN' v hv =>
      (hN x).eventually_mem_of_contDiffOn (fun w hw => (hc w hw).1) hct hN' hv
    have hFi : (F v).1 ∈ O i := hF v hv ▸ hi
    have hFw : (F v).1 ∈ Y.wall := hF v hv ▸ hvw.1
    have hFj : (F v).1 ∈ O j := hF v hv ▸ hj
    refine (hA.contDiffWithinAt_straighten hFi hFj hFw (hf i _ hFi hFw) hF'
      ((contDiff_fst.comp_contDiffOn c.contDiffOn).congr fun w hw => ?_)
        (hct.congr fun w hw => ?_) hv rfl).congr (fun w hw => ?_) ?_
    · exact congrArg (fun x => P.vec x.1.1) (hF w hw)
    · rw [← hθi, hF w hw]
    · rw [← hθj, hF w hw]
    · rw [← hθj, hF v hv]
  · exact (hN x).contDiffWithinAt_of_not_isTwoSidedAt (hm x) (hN y) (fun w hw => (hc w hw).1) hct hv
      (hc v hv).2 hvw

/-- **A structure that is smooth across the walls.**  A conically smooth family has one for which
the maps of the class `D` are smooth, if near every point of a wall with two sides there are
coordinates that are smooth along these maps, and if elsewhere these maps are already smooth. -/
theorem IsConicallySmooth.exists_bend_eq_of_isChart (hY : Y.IsConicallySmooth)
    (hD : ∀ k, ∀ c ∈ D k, ∀ v ∈ c.domain, c.point v ∈ Y.space ∧
      ∀ O, Y.IsOpen O → c.point v ∈ O → ∀ᶠ w in 𝓝[c.domain] v, c.point w ∈ O)
    (h : ∀ x, Y.IsTwoSidedAt x → ∃ O t κ, x ∈ O ∧ Y.IsChart True (univ, {0}) O t κ ∧
      ∀ k, ∀ c ∈ D k, ∀ v ∈ c.domain, c.point v ∈ O →
        ContDiffWithinAt ℝ ∞ (fun w => t (c.point w)) c.domain v)
    (h' : ∀ k, ∀ c ∈ D k, ∀ v ∈ c.domain, ¬Y.IsTwoSidedAt (c.point v) → ∃ d ∈ Y.smooth 0 k,
      ∀ᶠ w in 𝓝[c.domain] v, w ∈ d.domain ∧ d.base w = c.base w ∧ d.place w = c.place w) :
    ∃ Z : SmoothSpace P 0, Z.bend = Y ∧
      (∀ x ∈ Z.space, ∃ m ∈ wallModels, ∃ O t κ, x ∈ O ∧ Z.IsChart False m O t κ) ∧
        ∀ k, D k ⊆ Z.smooth 0 k := by
  obtain ⟨m, O, t, κ, hO, hs, hc⟩ := hY.exists_compatible hD h h'
  refine ⟨_, bend_ofCharts (fun x => (hO x).2.2) hc (fun x => (hO x).1) fun x hx =>
    mem_iUnion.2 ⟨⟨x, hx⟩, (hO _).2.1⟩, fun x hx => ⟨_, (hO ⟨x, hx⟩).1, _, _, _, (hO ⟨x, hx⟩).2.1,
      isChart_ofCharts (fun x => (hO x).2.2) hc _⟩, fun k c hcD v hv => ?_⟩
  let x : Y.Carrier := ⟨c.point v, (hD k c hcD v hv).1⟩
  exact ⟨x, {w ∈ c.domain | c.point w ∈ O x}, eventually_mem_nhdsWithin.and
    ((hD k c hcD v hv).2 _ (hO x).2.2.isOpen (hO x).2.1), fun w hw => hw.2,
      fun w hw => (hs x k c hcD w hw.1 hw.2).mono (sep_subset _ _)⟩

end HigherFusion.SmoothSpace

end
