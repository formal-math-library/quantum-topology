/-
Values across the box of one fold, given the dotted sphere centred on a cocore.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Body
import Canon.Lemmas.Lasagna.TwoHandle.Neck.CapSphere
import Canon.Lemmas.Lasagna.TwoHandle.Neck.CarriedValue
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Cut
import Canon.Lemmas.Lasagna.TwoHandle.Neck.DottedCap

/-!
# Crossing one fold

Cut along the waist, a filling with a fold box becomes a body and a tip.  Capped, the tip is moved
to a round dotted sphere about its centre, which lies at the height `36/25`; the height `3` misses
it.  Values of the body are the same at both heights, since the tip is no longer in it.  So, as
soon as a dotted sphere centred on a cocore counts like one off the cocores, values are carried
across the box.

## Main results

* `Lasagna.FoldModel.tipBall_height`: the ball around the tip lies below the height `3`.
* `Lasagna.HandleChart.IsFoldBox.hasValue_shift_iff_of_lens`: crossing the box.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

universe v w

namespace FoldModel

/-- The ball around the tip lies below the height `3`. -/
theorem tipBall_height {x : Space} (hx : x ∈ ball tipCentre tipRadius) : x 0 < 3 := by
  have h : |(x - tipCentre) 0| ≤ ‖x - tipCentre‖ := PiLp.norm_apply_le (x - tipCentre) 0
  have h' := mem_ball_iff_norm.1 hx
  have e : (x - tipCentre) 0 = x 0 - 36 / 25 := by simp [tipCentre]
  rw [e] at h
  rw [tipRadius] at h'
  linarith [(abs_le.1 h).2]

/-- The tip lies in the ball around it. -/
theorem tip_mem_tipBall :
    EuclideanSpace.single (0 : Fin 4) (13 / 5 : ℝ) ∈ ball tipCentre tipRadius := by
  rw [mem_ball_iff_norm, tipRadius, show EuclideanSpace.single (0 : Fin 4) (13 / 5 : ℝ) - tipCentre
    = EuclideanSpace.single 0 (29 / 25 : ℝ) by ext j; fin_cases j <;> simp [tipCentre]; norm_num,
    PiLp.norm_single]
  norm_num

end FoldModel

open FoldModel

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L} {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W}

namespace HandleChart

variable {H : HandleChart o g η T} {ι : Type} [Fintype ι] [LinearOrder ι] {Ls : ι → SphereLink}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} {i : Fin m} {pos : ℝ → ℂ}
  {K : FoldModel.Space → ℂ × ℂ} {A : Theory.{v} R N} {d : ι → ℤ × ℤ}
  {v : ∀ j, A.space (Ls j) (d j)}
  {P : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} {hP : ∀ j w, 1 ≤ ‖w‖ → P j w = w}

omit [LinearOrder ι] in
/-- In the chart of the model a moved cocore is its plane `x₀ = c`, `x₁ = 0`. -/
theorem IsFoldBox.exists_eq_shift_iff (h : H.IsFoldBox i F pos 60 60 K) {c : ℝ}
    (hi : P i 0 = pos c) {y : FoldModel.Space} (hy : y ∈ unstretchMap ⁻¹' ball 0 60) (l : Fin m) :
    (∃ z : ℂ, ‖z‖ < 1 ∧ (H i ∘ K ∘ unstretchMap) y = (H.shift P hP) l (0, z)) ↔
      l = i ∧ y 0 = c ∧ y 1 = 0 := by
  obtain ⟨-, -, -, -, hpt, -, -⟩ := h.modelChart
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz, e⟩
    obtain ⟨rfl, e'⟩ := H.injective' i l _ (h.mapsTo hy) (P l 0, z)
      ⟨mem_ball_zero_iff.2 ((norm_apply_lt_one (P l) (hP l) (by simp)).trans one_lt_two),
        mem_ball_zero_iff.2 hz⟩ e
    exact ⟨rfl, ((hpt y hy).2.2.2.2 c).1 (by rw [e', ← hi])⟩
  · rintro ⟨rfl, hc⟩
    refine ⟨(K (unstretchMap y)).2, mem_ball_zero_iff.1 (h.mapsTo hy).2, ?_⟩
    show H l (K (unstretchMap y)) = H l (P l 0, (K (unstretchMap y)).2)
    rw [hi, ← ((hpt y hy).2.2.2.2 c).2 hc]

/-- **Values across the box of a fold**, given the values of fillings with a dotted sphere whose
centre lies on a cocore. -/
theorem IsFoldBox.hasValue_shift_iff_of_lens (hm : IsHandleMaps o T g η) (hA : A.IsNeckCutting)
    (huniq : ∀ (H : HandleChart o g η T) {ι : Type} [Fintype ι] [LinearOrder ι]
      {Ls : ι → SphereLink} {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}
      {d : ι → ℤ × ℤ} {v : ∀ j, A.space (Ls j) (d j)}
      {x y : ⨁ α : Fin m → ℤ, CabledHomology A T α},
      H.HasValue A F d v x → H.HasValue A F d v y → x = y)
    {P₀ P₁ : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} {hP₀ : ∀ j w, 1 ≤ ‖w‖ → P₀ j w = w}
    {hP₁ : ∀ j w, 1 ≤ ‖w‖ → P₁ j w = w}
    (hlens : ∀ (q : FoldModel.Space → W)
      (F₂ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (cappedLinks Ls))
      (F₀ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
        (Sum.elim (fun _ : Unit => sideLink false) Ls)),
      IsDottedSphere q tipCentre (1 / 2) tipRadius F₂ →
      (∀ y ∈ ball tipCentre tipRadius,
        (∃ z : ℂ, ‖z‖ < 1 ∧ q y = (H.shift P₀ hP₀) i (0, z)) ↔
          y 0 = tipCentre 0 ∧ y 1 = tipCentre 1) →
      (∀ l ≠ i, ∀ z : ℂ, ‖z‖ < 1 →
        (H.shift P₀ hP₀) l (0, z) ∉ q '' ball tipCentre tipRadius) →
      (H.shift P₀ hP₀).IsTransverse (fun j => (F₂.ball j).image) F₂.surface.frames →
      (∀ j, EqOn (F₀.ball j).toFun (F₂.ball (some j)).toFun (closedBall 0 1)) →
      F₀.surface.carrier = F₂.surface.carrier \ q '' ball tipCentre tipRadius →
      F₀.surface.frames =
        {p | p ∈ F₂.surface.frames ∧ p.1.proj ∉ q '' ball tipCentre tipRadius} →
      F₀.surface.normal =
        {u | u ∈ F₂.surface.normal ∧ u.proj ∉ q '' ball tipCentre tipRadius} →
      ∀ (d₀ : Unit ⊕ ι → ℤ × ℤ)
        (u : ∀ j, A.space (Sum.elim (fun _ : Unit => sideLink false) Ls j) (d₀ j))
        (x : ⨁ α : Fin m → ℤ, CabledHomology A T α),
        letI := sumOrder Unit ι
        (H.shift P₀ hP₀).HasValue A F₀ d₀ u x →
        letI := optionOrder (Unit ⊕ ι)
        (∀ e : A.space roundUnknot (0, (N : ℤ) - 1), A.IsDot e →
          (H.shift P₀ hP₀).HasValue A F₂ (fun j => j.elim (0, (N : ℤ) - 1) d₀)
            (insertLabel u e) x) ∧
        ∀ (p : ℤ × ℤ) (y : A.space roundUnknot p), p.2 < (N : ℤ) - 1 →
          (H.shift P₀ hP₀).HasValue A F₂ (fun j => j.elim p d₀) (insertLabel u y) 0)
    {R' : ℝ} (hR : 60 ≤ R') (hbox : H.IsFoldBox i F pos 60 R' K) (hi₀ : P₀ i 0 = pos (36 / 25))
    (hi₁ : P₁ i 0 = pos 3) (hne : ∀ j ≠ i, P₁ j 0 = P₀ j 0)
    (hF₀ : (H.shift P₀ hP₀).IsTransverse (fun j => (F.ball j).image) F.surface.frames)
    (hF₁ : (H.shift P₁ hP₁).IsTransverse (fun j => (F.ball j).image) F.surface.frames)
    (x : ⨁ α : Fin m → ℤ, CabledHomology A T α) :
    (H.shift P₀ hP₀).HasValue A F d v x ↔ (H.shift P₁ hP₁).HasValue A F d v x := by
  classical
  have h := hbox.mono le_rfl hR
  have hg : IsOpen (g '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_ball fun p hp =>
      hm.isLocalDiffeomorphAt_ball (mem_ball_zero_iff.1 hp)
  refine h.hasValue_shift_iff_of_splitNeck hm hA huniq (by norm_num) (by norm_num) hi₀ hi₁ hF₀ hF₁
    (fun F' hsn hballs hfr hT₀ hT₁ dE u _ => ?_) x
  let _ : LinearOrder (Bool ⊕ ι) := sumOrder Bool ι
  let _ : LinearOrder (Unit ⊕ ι) := sumOrder Unit ι
  let _ : LinearOrder (Option (Unit ⊕ ι)) := optionOrder (Unit ⊕ ι)
  obtain ⟨hU, h4, -, -, hpt, -, -⟩ := h.modelChart
  have hBU : ball tipCentre tipRadius ⊆ unstretchMap ⁻¹' ball 0 60 := tipBall_subset.trans h4
  set q : FoldModel.Space → W := H i ∘ K ∘ unstretchMap with hq
  -- the tip capped and moved to a round sphere
  obtain ⟨Fc, hsurf, hnone, hsome, hC⟩ := hsn.exists_capped
  obtain ⟨F₂, hds, hEq, hfr₂, hiso⟩ := hsn.exists_dottedSphere hsurf hnone hsome
  have hTc : ∀ {P : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} {hP : ∀ j w, 1 ≤ ‖w‖ → P j w = w},
      (H.shift P hP).IsTransverse (fun j => (F'.ball j).image) F'.surface.frames →
      (H.shift P hP).IsTransverse (fun j => (Fc.ball j).image) Fc.surface.frames := fun hT => by
    refine ⟨fun j => ?_, hsurf ▸ hT.2⟩
    have := hC.2.2.2.1 j
    rw [Diffeomorph.coe_refl, image_id] at this
    show Disjoint (Fc.ball j).image _
    rw [this]
    exact hT.1 (cappedEquiv j)
  have hrays : ∀ {P : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} {hP : ∀ j w, 1 ≤ ‖w‖ → P j w = w}
      {c : ℝ}, P i 0 = pos c → (c = 36 / 25 ∨ 3 ≤ c) →
      (H.shift P hP).IsTransverse (fun j => (F'.ball j).image) F'.surface.frames →
      (H.shift P hP).TransverseIsotopic Fc F₂ := fun {P hP c} hi hc hT => by
    refine hiso (H.shift P hP) (fun l y hy s hs hsy hz => ?_) (hTc hT)
    obtain ⟨rfl, hy0, hy1⟩ := (h.exists_eq_shift_iff hi (hBU hy) l).1 hz
    refine (h.exists_eq_shift_iff hi (hBU hsy) l).2 ⟨rfl, ?_, ?_⟩
    · rcases hc with rfl | hc
      · simp [tipCentre, hy0]
      · linarith [tipBall_height hy, hy0]
    · simp [tipCentre, hy1]
  have hiso₀ := hrays hi₀ (Or.inl rfl) hT₀
  have hiso₁ := hrays hi₁ (Or.inr le_rfl) hT₁
  -- the body
  have hoff : ∀ l (z : ℂ), ‖z‖ < 1 → (H.shift P₁ hP₁) l (0, z) ∉ q '' ball tipCentre tipRadius :=
    fun l z hz => by
      rintro ⟨y, hy, e⟩
      obtain ⟨-, hy0, -⟩ := (h.exists_eq_shift_iff hi₁ (hBU hy) l).1 ⟨z, hz, e⟩
      linarith [tipBall_height hy]
  obtain ⟨F₀, hb₀, hc₀, hf₀, hn₀, hval₁⟩ := exists_filling_dottedSphere hm hA hds hoff
    hiso₁.isTransverse.2 fun _ _ _ _ _ => huniq _
  have hfr₀ : F₀.surface.frames ⊆ F.surface.frames := fun Q hQ => by
    obtain ⟨hQ₂, hQB⟩ := hf₀.le hQ
    exact hfr (hsurf ▸ (hfr₂ Q hQB).1 hQ₂)
  have himg₀ : ∀ j, (F₀.ball j).image = (F'.ball (cappedEquiv (some j))).image := fun j => by
    rw [hb₀, ← hsome]
    exact image_congr fun p hp => hEq j hp
  have htip : H i (K (EuclideanSpace.single 0 (13 / 5))) ∉ F₀.surface.carrier := fun hmem => by
    refine (hc₀.le hmem).2 ⟨_, tip_mem_tipBall, congrArg (fun y => H i (K y)) ?_⟩
    ext j
    fin_cases j <;> simp [unstretchMap]
  have hball₀ : ∀ c ∈ uIcc (36 / 25 : ℝ) 3, ∀ z : ℂ, ‖z‖ < 1 → ∀ j,
      H i (pos c, z) ∉ (F₀.ball j).image := by
    intro c hc z hz j hmem
    rw [uIcc_of_le (by norm_num)] at hc
    have hc60 : |c| ≤ 60 := abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩
    rw [himg₀] at hmem
    rcases j with u | j
    · obtain ⟨p, hp, e⟩ := hmem
      rw [show cappedEquiv (some (.inl u) : Option (Unit ⊕ ι)) = .inl false from rfl,
        hsn.ball_eq false p hp] at e
      have hn : ‖splitCentre false + (1 / 4 : ℝ) • p‖ ≤ 1 := by
        have h1 := norm_add_le (splitCentre false) ((1 / 4 : ℝ) • p)
        have h2 : ‖splitCentre false‖ = 1 / 2 := by simp [splitCentre]
        rw [norm_smul, h2] at h1
        have := mem_closedBall_zero_iff.1 hp
        norm_num at h1
        linarith
      have hxU : splitCentre false + (1 / 4 : ℝ) • p ∈ unstretchMap ⁻¹' ball 0 60 :=
        h4 (mem_closedBall_zero_iff.2 (hn.trans (by norm_num)))
      obtain ⟨-, e'⟩ := H.injective' i i _ (h.mapsTo hxU) (pos c, z)
        ⟨mem_ball_zero_iff.2 ((h.norm_lt c hc60).trans one_lt_two), mem_ball_zero_iff.2 hz⟩ e
      have hx0 := (((hpt _ hxU).2.2.2.2 c).1 (congrArg Prod.fst e')).1
      have := (le_abs_self _).trans ((PiLp.norm_apply_le _ 0).trans hn)
      rw [hx0] at this
      linarith [hc.1]
    · exact h.notMem_disc c hc60 z hz j (hballs j ▸ hmem)
  have hT₀' : (H.shift P₀ hP₀).IsTransverse (fun j => (F₀.ball j).image) F₀.surface.frames := by
    refine ⟨fun j => ?_, fun Q hQ => hiso₀.isTransverse.2.2 Q (hf₀.le hQ).1⟩
    show Disjoint (F₀.ball j).image _
    rw [hb₀]
    exact hiso₀.isTransverse.2.1 (some j)
  -- the labels
  let db : Unit ⊕ ι → ℤ × ℤ := Sum.elim (fun _ => dE false) d
  let ub : ∀ j, A.space (Sum.elim (fun _ : Unit => sideLink false) Ls j) (db j) := fun j =>
    match j with
    | .inl _ => u (.inl false)
    | .inr j => u (.inr j)
  obtain ⟨x₀, hx₀⟩ := exists_hasValue (H.shift P₀ hP₀) hm F₀ hT₀' A db ub
  have hx₁ : (H.shift P₁ hP₁).HasValue A F₀ db ub x₀ :=
    (h.hasValue_shift_iff_of_notMem hg (by norm_num) (by norm_num) hfr₀ htip hball₀ hi₀ hi₁ hne
      x₀).1 hx₀
  have hl₀ := hlens q F₂ F₀ hds
    (fun y hy => by
      rw [h.exists_eq_shift_iff hi₀ (hBU hy) i]
      simp [tipCentre])
    (fun l hl z hz => by
      rintro ⟨y, hy, e⟩
      exact hl ((h.exists_eq_shift_iff hi₀ (hBU hy) l).1 ⟨z, hz, e⟩).1)
    hiso₀.isTransverse.2 (fun j => by rw [hb₀]; exact eqOn_refl _ _) hc₀ hf₀ hn₀ db ub x₀ hx₀
  have hl₁ := hval₁ db ub x₀ hx₁
  obtain ⟨e, he, hspan⟩ := hA.exists_isDot
  have hboth : ∀ (p : ℤ × ℤ) (y : A.space roundUnknot p),
      ∃ z, (H.shift P₀ hP₀).HasValue A F₂ (fun j => j.elim p db) (insertLabel ub y) z ∧
        (H.shift P₁ hP₁).HasValue A F₂ (fun j => j.elim p db) (insertLabel ub y) z := by
    intro p y
    rcases hspan p y with hp | ⟨s, hs⟩
    · exact ⟨0, hl₀.2 p y hp.2, hl₁.2 p y hp.2⟩
    refine ⟨s • x₀, ?_, ?_⟩
    · obtain ⟨Φ, hΦ⟩ := (hl₀.1 e he).exists_linear db ub
      have := hΦ p y
      rwa [hs, map_smul, huniq _ (hΦ _ e) (hl₀.1 e he)] at this
    · obtain ⟨Φ, hΦ⟩ := (hl₁.1 e he).exists_linear db ub
      have := hΦ p y
      rwa [hs, map_smul, huniq _ (hΦ _ e) (hl₁.1 e he)] at this
  -- back to the split neck
  let y₀ : A.space roundUnknot (dE true) :=
    (A.transport (cappedChange none) (hC.2.2.2.2.2.1 none) roundUnknot (sideLink true)
      (hC.2.2.2.2.2.2 none) (dE true)).symm (u (.inl true))
  obtain ⟨z, hz₀, hz₁⟩ := hboth (dE true) y₀
  let sg : ℤ := koszulSign cappedEquiv fun j : Option (Unit ⊕ ι) => j.elim (dE true) db
  have hback : ∀ {P : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} {hP : ∀ j w, 1 ≤ ‖w‖ → P j w = w},
      (H.shift P hP).TransverseIsotopic Fc F₂ →
      (H.shift P hP).HasValue A F₂ (fun j => j.elim (dE true) db) (insertLabel ub y₀) z →
      ∀ x, (H.shift P hP).HasValue A F' (Sum.elim dE d) u x → sg • x = z := by
    intro P hP hiso' hz x hx
    refine huniq _ (hx.of_isCarriedTo hm hC fun j => ?_) (hz.of_transverseIsotopic hiso')
    match j with
    | none => exact congrArg _ (LinearEquiv.apply_symm_apply _ _).symm
    | some (.inl _) => exact congrArg _ (A.transport_refl' _ _ _ _ _).symm
    | some (.inr j) => exact congrArg _ (A.transport_refl' _ _ _ _ _).symm
  have hsg : sg * sg = 1 := koszulSign_mul_self _ _
  obtain ⟨a₀, ha₀⟩ := exists_hasValue (H.shift P₀ hP₀) hm F' hT₀ A (Sum.elim dE d) u
  obtain ⟨a₁, ha₁⟩ := exists_hasValue (H.shift P₁ hP₁) hm F' hT₁ A (Sum.elim dE d) u
  have hae : a₀ = a₁ := by
    have := congrArg (sg • ·) ((hback hiso₀ hz₀ a₀ ha₀).trans (hback hiso₁ hz₁ a₁ ha₁).symm)
    simpa only [smul_smul, hsg, one_smul] using this
  refine fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [huniq _ hx ha₀, hae]
    exact ha₁
  · rw [huniq _ hx ha₁, ← hae]
    exact ha₀

end HandleChart

end Lasagna

end
