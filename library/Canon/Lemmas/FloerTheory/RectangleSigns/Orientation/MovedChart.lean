/-
Chart families of rectangles and their sections moved to another height.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.MoveSections
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartData
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSetting
import Canon.Lemmas.FloerAnalysis.TRI.VertexGlued

/-!
# Chart families moved by a change of the time

A move `g` from the height `H` to the height `h` pulls a chart family of rectangles of height `h`
back to one of height `H` with the same vertices and radius: deep in an end `g` is a translation
that carries the coordinate of the end at one height to that at the other.  The representative of a
moved section is the moved representative, and the move inverse to the translation in the band
turns a band section at the height `h` into a section at the height `h + δ`.

## Main definitions

* `FloerTheory.RectangleSigns.moveChart`: a map on the strip and a fibre, read through a change of
  the time.
* `FloerTheory.RectangleSigns.bandBack`: the inverse of the translation in the band.

## Main results

* `FloerTheory.RectangleSigns.IsHeightMove.exists_isRectangleChart`: the moved chart family.
* `FloerTheory.RectangleSigns.rep_moveSections`: the representative of a moved section.
* `FloerTheory.RectangleSigns.isRectangleSection_moveChart`: band sections become sections.
-/

open Set Filter Metric MeasureTheory
open HeegaardFloer (strip)
open FloerAnalysis
open Complex (equivRealProdCLM)
open scoped Manifold ContDiff Topology Real ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

/-- The map `Φ` of points of the strip and a second argument, read through the change `g` of the
time. -/
def moveChart {α β : Type*} (g : ℝ → ℝ) (Φ : (ℝ × ℝ) × α → β) (q : (ℝ × ℝ) × α) : β :=
  Φ (movePoint g q.1, q.2)

/-- The inverse of the translation in the band. -/
def bandBack (h δ : ℝ) : ℝ → ℝ :=
  Function.invFun fun t => t + δ * rectangleBandWeight h t

/-- The translation in the band is the map of the strip of its change of the time. -/
theorem movePoint_band (h δ : ℝ) :
    movePoint (fun t => t + δ * rectangleBandWeight h t) = bandPoint h δ :=
  rfl

/-- **The inverse of the translation is a move back to the height of the band.** -/
theorem isHeightMove_bandBack {h δ : ℝ} (hh : 1 / 5 ≤ h) (hδ : |δ| < bandRadius h) :
    IsHeightMove (h + δ) h (bandBack h δ) :=
  (isHeightMove_band hh hδ).inverse

/-- The translation undoes its inverse. -/
theorem bandPoint_bandBack {h δ : ℝ} (hh : 1 / 5 ≤ h) (hδ : |δ| < bandRadius h) (x : ℝ × ℝ) :
    bandPoint h δ (movePoint (bandBack h δ) x) = x :=
  Prod.ext rfl ((isHeightMove_band hh hδ).apply_invFun x.2)

/-- The inverse undoes the translation. -/
theorem bandBack_bandPoint {h δ : ℝ} (hh : 1 / 5 ≤ h) (hδ : |δ| < bandRadius h) (x : ℝ × ℝ) :
    movePoint (bandBack h δ) (bandPoint h δ x) = x :=
  Prod.ext rfl ((isHeightMove_band hh hδ).invFun_apply x.2)

/-- The coordinate at a puncture is moved with the puncture. -/
theorem holoMap_cornerMap_translate (c e : ℝ) (x : ℝ × ℝ) :
    holoMap (cornerMap (c + e)) (x.1, x.2 + e) = holoMap (cornerMap c) x := by
  have h : ((x.1 : ℂ) + ((x.2 : ℂ) + e) * Complex.I - ((c : ℂ) + e) * Complex.I) =
      x.1 + x.2 * Complex.I - c * Complex.I := by ring
  simp [holoMap, cornerMap, cornerExp, Complex.equivRealProdCLM_symm_apply,
    Complex.equivRealProdCLM_apply, h]

/-- Deep in the coordinate at a puncture a point of the strip is at its height. -/
theorem abs_sub_le_of_cornerMap {c R : ℝ} (hR : 2 ≤ R) {x : ℝ × ℝ} (hx : x ∈ strip)
    (hne : x ≠ (0, c)) (hd : (holoMap (cornerMap c) x).2 < -R) : |x.2 - c| ≤ 1 / 40 := by
  refine abs_sub_le_of_cornerSize ?_
  have hmem : x ∈ Punctured.puncturedStrip ({c} : Finset ℝ) :=
    mem_puncturedStrip_iff.2 ⟨hx, by simpa using hne⟩
  rw [← (Punctured.cornerMap_near (fun a ha b hb hab => absurd
    ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) hab)
    (Finset.mem_singleton_self c) hmem).2.1]
  refine lt_of_lt_of_le (Real.exp_lt_exp.2 (show 2 * π * (holoMap (cornerMap c) x).2 < -12 by
    nlinarith [Real.pi_gt_three, Real.pi_pos])) ?_
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  calc (((1 : ℝ) / 20) ^ 2)⁻¹ ≤ (2 : ℝ) ^ 12 := by norm_num
    _ ≤ Real.exp 1 ^ 12 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
    _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num

variable {d : ℕ} {h H : ℝ} {g : ℝ → ℝ}

/-- A move carries the strip of the rectangle of one height into that of the other. -/
theorem IsHeightMove.mapsTo_rectangleStrip (hg : IsHeightMove H h g) :
    MapsTo (movePoint g) (rectangleStrip H) (rectangleStrip h) := by
  rw [rectangleStrip_eq, rectangleStrip_eq]
  exact hg.mapsTo_puncturedStrip

/-- The map of the strip of a move is smooth. -/
theorem IsHeightMove.contDiff_movePoint (hg : IsHeightMove H h g) :
    ContDiff ℝ ∞ (movePoint g) :=
  contDiff_fst.prodMk (hg.contDiff.comp contDiff_snd)

/-- The coordinates at the two punctures are kept deep in them. -/
theorem IsHeightMove.cornerMap_movePoint (hg : IsHeightMove H h g) {c : ℝ}
    (hc : c ∈ ({0, H} : Finset ℝ)) {x : ℝ × ℝ} (hx : |x.2 - c| ≤ 1 / 40) :
    holoMap (cornerMap (if c = 0 then 0 else h)) (movePoint g x) = holoMap (cornerMap c) x := by
  split_ifs with hc0
  · subst hc0
    rw [movePoint, hg.low x.2 (by rw [sub_zero] at hx; linarith [(abs_le.1 hx).2])]
  · obtain rfl : c = H := by simpa [hc0] using hc
    rw [movePoint, hg.high x.2 hx]
    have key := holoMap_cornerMap_translate c (h - c) x
    rwa [add_sub_cancel] at key

section Chart

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}

/-- The derivative of a moved map: that of the map after the derivative of the move. -/
theorem IsHeightMove.flatDeriv_moveChart (hg : IsHeightMove H h g) {q : (ℝ × ℝ) × (Fin d → ℂ)}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ
      (movePoint g q.1, q.2)) (w : (ℝ × ℝ) × (Fin d → ℂ)) :
    (GLUB.flatDeriv (moveChart g Φ) q w : Fin d → ℂ) =
      GLUB.flatDeriv Φ (movePoint g q.1, q.2) ((w.1.1, deriv g q.1.2 * w.1.2), w.2) := by
  set L := ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (deriv g q.1.2 • ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hm : HasFDerivAt (movePoint g) L q.1 :=
    hasFDerivAt_fst.prodMk ((hg.hasDerivAt q.1.2).comp_hasFDerivAt q.1 hasFDerivAt_snd)
  have hM : HasFDerivAt (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (movePoint g q.1, q.2))
      (L.prodMap (ContinuousLinearMap.id ℝ (Fin d → ℂ))) q :=
    hm.prodMap q (hasFDerivAt_id q.2)
  have hc := mfderiv_comp (I := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
    (I' := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ))) (I'' := 𝓘(ℝ, Fin d → ℂ)) q hΦ
    hM.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hM.fderiv] at hc
  exact (ContinuousLinearMap.ext_iff.1 hc w).trans (by
    simp [L, GLUB.flatDeriv]; rfl)

/-- The fibre derivative of a moved map is the moved one. -/
theorem IsHeightMove.fibreDeriv_moveChart (hg : IsHeightMove H h g)
    {q : (ℝ × ℝ) × (Fin d → ℂ)}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ
      (movePoint g q.1, q.2)) :
    GLUB.fibreDeriv (moveChart g Φ) q = GLUB.fibreDeriv Φ (movePoint g q.1, q.2) :=
  ContinuousLinearMap.ext fun w => by
    simp [GLUB.fibreDeriv, hg.flatDeriv_moveChart hΦ]
    rfl

variable {Ta Tb Tc Td : Set X} {x y z v : X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- **A chart family moved to another height** is a chart family with the same vertices, radius
and sources moved. -/
theorem IsHeightMove.exists_isRectangleChart (hg : IsHeightMove H h g) (hH : 0 < H)
    (hc : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R) :
    ∃ R', IsRectangleChart Ta Tb Tc Td H x y z v (moveChart g Φ) (moveChart g Ψ)
      ((fun q => (movePoint g q.1, q.2)) ⁻¹' V) ((fun q => (movePoint g q.1, q.2)) ⁻¹' W) ρ R' := by
  obtain ⟨T, c₀, hfar⟩ := hg.far
  set R' := max (max R 2) (max T (R - c₀))
  have hR' : R ≤ R' ∧ 2 ≤ R' ∧ T ≤ R' ∧ R - c₀ ≤ R' :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hlow : ∀ t < -R', g t = t ∧ t < -R := fun t ht =>
    ⟨hg.low t (by linarith), by linarith⟩
  have hhigh : ∀ t, R' < t → g t = t + c₀ ∧ R < g t := fun t ht => by
    have e := hfar t (by linarith)
    exact ⟨e, by rw [e]; linarith⟩
  have hcorner : ∀ c ∈ ({0, H} : Finset ℝ), ∀ p ∈ rectangleStrip H,
      (holoMap (cornerMap c) p).2 < -R' →
      movePoint g p ∈ rectangleStrip h ∧
        holoMap (cornerMap (if c = 0 then 0 else h)) (movePoint g p) = holoMap (cornerMap c) p :=
    fun c hcm p hp hd => ⟨hg.mapsTo_rectangleStrip hp, hg.cornerMap_movePoint hcm
      (abs_sub_le_of_cornerMap hR'.2.1 hp.1 (by
        rw [rectangleStrip_eq, mem_puncturedStrip_iff] at hp
        exact hp.2 c hcm) hd)⟩
  have hm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (movePoint g) :=
    hg.contDiff_movePoint.contMDiff
  have hmv : Continuous fun q : (ℝ × ℝ) × (Fin d → ℂ) => (movePoint g q.1, q.2) :=
    (hg.continuous_movePoint.comp continuous_fst).prodMk continuous_snd
  have hmw : Continuous fun q : (ℝ × ℝ) × X => (movePoint g q.1, q.2) :=
    (hg.continuous_movePoint.comp continuous_fst).prodMk continuous_snd
  refine ⟨R', hH, hc.radius_pos, by linarith, hc.isOpen_source.preimage hmv,
    hc.isOpen_target.preimage hmw, fun q hq => hc.subset_source
      ⟨hg.mapsTo_rectangleStrip hq.1, hq.2⟩, ?_,
    fun q hq => hg.fibreDeriv_moveChart ((hc.contMDiffOn.contMDiffAt
      (hc.isOpen_source.mem_nhds hq)).mdifferentiableAt (by simp)) ▸ hc.isInvertible _ hq,
    hc.contMDiffOn_inverse.comp
      ((hm.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn fun q hq => hq,
    fun q hq => hc.left_inv (movePoint g q.1, q.2) hq,
    fun q hq => hc.right_inv (movePoint g q.1, q.2) hq, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun t => ?_, fun t ht => ?_, fun t ht ht' => ?_, fun t ht => ?_⟩
  · exact hc.contMDiffOn.comp (contMDiff_iff_contDiff.2
      ((hg.contDiff_movePoint.comp contDiff_fst).prodMk contDiff_snd)).contMDiffOn fun q hq => hq
  · intro q t hq h₁ h₂
    exact hc.static_pos (movePoint g q.1, q.2) (g t) hq (hhigh _ h₁).2 (hhigh _ h₂).2
  · intro q t hq h₁ h₂
    refine hc.static_neg (movePoint g q.1, q.2) (g t) hq ?_ ?_
    · show g q.1.2 < -R
      rw [(hlow _ h₁).1]; exact (hlow _ h₁).2
    · rw [(hlow _ h₂).1]; exact (hlow _ h₂).2
  · intro c hcm q p hq hq1 hp h₁ h₂ heq
    obtain ⟨mq, eq⟩ := hcorner c hcm q.1 hq1 h₁
    obtain ⟨mp, ep⟩ := hcorner c hcm p hp h₂
    refine hc.static_puncture (if c = 0 then 0 else h) (by split <;> simp) (movePoint g q.1, q.2)
      (movePoint g p) hq mq mp ?_ ?_ ?_
    · rw [eq]; linarith
    · rw [ep]; linarith
    · rw [eq, ep, heq]
  · intro p hp h₁
    exact hc.zero_pos (movePoint g p) hp (hhigh _ h₁).2
  · intro p hp h₁
    refine hc.zero_neg (movePoint g p) hp ?_
    show g p.2 < -R
    rw [(hlow _ h₁).1]; exact (hlow _ h₁).2
  · intro p hp h₁
    obtain ⟨mp, ep⟩ := hcorner 0 (by simp) p hp h₁
    rw [if_pos rfl] at ep
    exact hc.zero_origin _ mp (by rw [ep]; linarith)
  · intro p hp h₁
    obtain ⟨mp, ep⟩ := hcorner H (by simp) p hp h₁
    rw [if_neg hH.ne'] at ep
    exact hc.zero_height _ mp (by rw [ep]; linarith)
  · exact hc.edge_one (g t)
  · exact hc.edge_lower (g t) (by
      simpa [hg.low 0 (by norm_num)] using hg.strictMono ht)
  · exact hc.edge_middle (g t) (by simpa [hg.low 0 (by norm_num)] using hg.strictMono ht) (by
      simpa [hg.high H (by norm_num)] using hg.strictMono ht')
  · exact hc.edge_upper (g t) (by simpa [hg.high H (by norm_num)] using hg.strictMono ht)

end Chart

/-- **The representative of a moved section** is the moved representative. -/
theorem rep_moveSections {hg : IsHeightMove h H g} {hh : 1 / 5 ≤ h} {hH : 1 / 5 ≤ H}
    (η : RectangleW d hH) :
    Punctured.rep (moveSections hg hh hH η) = fun p => Punctured.rep η (movePoint g p) := by
  funext p
  by_cases hp : p ∈ Punctured.puncturedStrip ({0, h} : Finset ℝ)
  · refine Punctured.eqOn_puncturedStrip_of_ae ?_ (Punctured.continuousOn_rep _)
      ((Punctured.continuousOn_rep η).comp hg.continuous_movePoint.continuousOn
        hg.mapsTo_puncturedStrip) hp
    filter_upwards [Punctured.rep_ae_eq (moveSections hg hh hH η),
      ae_movePoint hg hh hH (Punctured.rep_ae_eq η),
      coeFn_moveJets hg hh hH (η : Lp (TR.Jet d) 4 (puncturedMeasure ({0, H} : Finset ℝ)))]
      with q h₁ h₂ h₃
    rw [← h₁, coe_moveSections]
    exact (congrArg Prod.fst h₃).trans h₂
  · have hout : movePoint g p ∉ Punctured.puncturedStrip ({0, H} : Finset ℝ) := fun hmem => hp <| by
      simpa [movePoint, hg.invFun_apply] using hg.inverse.mapsTo_puncturedStrip hmem
    rw [Punctured.rep_of_notMem _ hp, Punctured.rep_of_notMem _ hout]

/-- The representative of a section moved back. -/
theorem rep_moveSections_symm {hg : IsHeightMove h H g} {hh : 1 / 5 ≤ h} {hH : 1 / 5 ≤ H}
    (η : RectangleW d hh) :
    Punctured.rep ((moveSections hg hh hH).symm η) =
      fun p => Punctured.rep η (movePoint (Function.invFun g) p) := by
  funext p
  conv_rhs => rw [← (moveSections hg hh hH).apply_symm_apply η, rep_moveSections]
  simp [movePoint, hg.apply_invFun]

/-- **A band section becomes a section at the height `h + δ`.** -/
theorem isRectangleSection_moveChart {X : Type*} [TopologicalSpace X] (hh : 1 / 5 ≤ h) {δ : ℝ}
    (hδ : |δ| < bandRadius h) {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {ρ : ℝ}
    {ξ : ℝ × ℝ → Fin d → ℂ} {u : C(closedBall (0 : ℂ) 1, X)}
    (hξ : IsBandSection h Φ ρ δ ξ u) :
    IsRectangleSection (h + δ) (moveChart (bandBack h δ) Φ) ρ
      (fun p => ξ (movePoint (bandBack h δ) p)) u := by
  have hm := (isHeightMove_bandBack hh hδ).mapsTo_rectangleStrip
  obtain ⟨⟨r, hr, hle⟩, hu⟩ := hξ
  refine ⟨⟨r, hr, fun p hp => hle _ (hm hp)⟩, fun p hp => ?_⟩
  rw [moveChart, ← hu _ (hm hp), bandPoint_bandBack hh hδ]

end FloerTheory.RectangleSigns

end
