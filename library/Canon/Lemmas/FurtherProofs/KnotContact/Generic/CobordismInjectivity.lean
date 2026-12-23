/-
Injective points of discs of cobordisms.
-/
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.CriticalPoints
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.Repeats
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.LocalFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Reaching
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Tangency
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.UpperEnds

/-!
# Injective points of discs of cobordisms

Where a disc of a cobordism repeats its values, so does a component of the points off a closed set
which contains the two Lagrangians.  This component reaches an upper end of the disc, along an edge
over the point, where the disc has no repeats.

## Main results

* `KnotContact.Cobordism.Disc.exists_isOpen_separated`: injective points are dense.
-/

open Set Filter Topology Bornology

noncomputable section

namespace KnotContact

/-- Chords from a point and to it that have a point in common. -/
private theorem eq_of_reebFlow_eq {x y : Phase} (hx : ‖x.2‖ = 1) {α β T : ℝ}
    (h : reebFlow α x = reebFlow β y) (hp : x.1 = (reebFlow T y).1) (hα : 0 ≤ α) (hβ : β ≤ T) :
    α = 0 ∧ β = T := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [reebFlow] at h1 h2 hp
  rw [hp, ← h2, add_assoc, add_right_inj, ← add_smul] at h1
  have h3 : (T + α - β) • x.2 = 0 := by rw [sub_smul, h1, sub_self]
  have h4 := (smul_eq_zero.1 h3).resolve_right fun h => by simp [h] at hx
  constructor <;> linarith

/-- Ultrafilters along which a function tends to infinity. -/
private theorem exists_ultrafilter {g : ℂ → ℝ} {A : Set ℂ} (h : ∀ r, ∃ z ∈ A, r ≤ g z) :
    ∃ l : Ultrafilter ℂ, A ∈ l ∧ Tendsto g l atTop := by
  choose z hz hg using fun n : ℕ => h n
  refine ⟨(hyperfilter ℕ).map z, Ultrafilter.mem_map.2 (univ_mem' hz), ?_⟩
  refine tendsto_map'_iff.2 (Tendsto.mono_left ?_ Nat.hyperfilter_le_atTop)
  exact tendsto_atTop_mono hg tendsto_natCast_atTop_atTop

namespace Cobordism.Disc

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {D : C.Disc} {e : Option (Fin D.arity)} {c : LinkChord K₁ p₁}

/-- The chords of two upper ends have only the point over `p₁` in common. -/
theorem IsCountedShape.exists_edge (hD : D.IsCountedShape) (h : D.IsUpperEnd e c) :
    ∃ s : ℝ, |s| = 1 ∧ ∀ e' c', D.IsUpperEnd e' c' → e' ≠ e →
      (reebFlow ((s : ℂ).arg / Real.pi * c.length) c.start).1 = p₁ ∧
        ∀ t ∈ Icc 0 Real.pi, ∀ t' ∈ Icc 0 Real.pi,
          reebFlow (t / Real.pi * c.length) c.start =
            reebFlow (t' / Real.pi * c'.length) c'.start → t = (s : ℂ).arg := by
  have hpi := Real.pi_pos
  rcases hD with hD | ⟨htop, h0, ⟨a, ha, hlast⟩, hleft⟩
  · have key {e c} (h : D.IsUpperEnd e c) : e = none := by
      rcases e with _ | i
      · rfl
      · have := hD i
        rw [show D.chord i = .inr c from h] at this
        simp at this
    exact ⟨1, abs_one, fun e' c' h' hne => absurd ((key h').trans (key h).symm) hne⟩
  set i₀ : Fin D.arity := ⟨D.arity - 1, by omega⟩
  have key {e c} (h : D.IsUpperEnd e c) : e = none ∧ c = D.top ∨ e = some i₀ ∧ c = a := by
    rcases e with _ | i
    · exact .inl ⟨rfl, (show D.top = c from h).symm⟩
    · have h1 : D.chord i = .inr c := h
      by_cases hi : (i : ℕ) < D.arity - 1
      · have := hleft i hi
        rw [h1] at this
        simp at this
      · obtain rfl : i = i₀ := Fin.ext (by have := i.2; simp only [i₀]; omega)
        exact .inr ⟨rfl, Sum.inr_injective (h1.symm.trans hlast)⟩
  have ht {c : LinkChord K₁ p₁} {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
      0 ≤ t / Real.pi * c.length ∧ t / Real.pi * c.length ≤ c.length := by
    have := c.length_pos
    exact ⟨mul_nonneg (div_nonneg ht.1 hpi.le) this.le,
      mul_le_of_le_one_left this.le ((div_le_one hpi).2 ht.2)⟩
  have hp : D.top.start.1 = (reebFlow a.length a.start).1 := htop.1.1.trans ha.2.1.symm
  rcases key h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨1, abs_one, fun e' c' h' hne => ?_⟩
    obtain ⟨rfl, rfl⟩ := (key h').resolve_left fun h => hne h.1
    rw [Complex.ofReal_one, Complex.arg_one]
    refine ⟨by simpa [reebFlow] using htop.1.1, fun t h1 t' h1' h2 => ?_⟩
    have h3 := (eq_of_reebFlow_eq D.top.norm_start h2 hp (ht h1).1 (ht h1').2).1
    simpa [hpi.ne', D.top.length_pos.ne'] using h3
  · refine ⟨-1, by simp, fun e' c' h' hne => ?_⟩
    obtain ⟨rfl, rfl⟩ := (key h').resolve_right fun h => hne h.1
    rw [Complex.ofReal_neg, Complex.ofReal_one, Complex.arg_neg_one, div_self hpi.ne', one_mul]
    refine ⟨ha.2.1, fun t h1 t' h1' h2 => ?_⟩
    have h3 := (eq_of_reebFlow_eq D.top.norm_start h2.symm hp (ht h1').1 (ht h1).2).2
    exact (div_eq_one_iff_eq hpi.ne').1
      (mul_right_cancel₀ c.length_pos.ne' (h3.trans (one_mul _).symm))

/-- A point of a disc with a value that no other point has is far from the other points. -/
theorem exists_nhds_separated {z : ℂ} (hz : z ∈ puncturedHalf D.puncture)
    (hp : ∀ z' ∈ puncturedHalf D.puncture, D.toFun z' = D.toFun z → z' = z) {O : Set ℂ}
    (hO : O ∈ 𝓝 z) :
    ∃ V ∈ 𝓝 (D.toFun z), ∀ z' ∈ puncturedHalf D.puncture, D.toFun z' ∈ V → z' ∈ O := by
  by_contra! h
  have hbot : (comap D.toFun (𝓝 (D.toFun z)) ⊓ 𝓟 (puncturedHalf D.puncture \ O)).NeBot :=
    inf_principal_neBot_iff.2 fun U ⟨V, hV, hVU⟩ => by
      obtain ⟨z', h1, h2, h3⟩ := h V hV
      exact ⟨z', hVU h2, h1, h3⟩
  set l := @Ultrafilter.of _ _ hbot
  have hl := @Ultrafilter.of_le _ _ hbot
  have hl1 : Tendsto D.toFun l (𝓝 (D.toFun z)) := tendsto_iff_comap.2 (hl.trans inf_le_left)
  have hl2 : ∀ᶠ z' in l, z' ∈ puncturedHalf D.puncture \ O :=
    le_principal_iff.1 (hl.trans inf_le_right)
  rcases exists_limit (hl2.mono fun _ h => h.1) with ⟨z₁, h1, h2, h3⟩ | ⟨q, h1⟩ | ⟨e, c, h1, h2⟩
  · obtain ⟨w, hw, hw'⟩ := (hl2.and (h2 (hp z₁ h1 (tendsto_nhds_unique h3 hl1) ▸ hO))).exists
    exact hw.2 hw'
  · exact D.isDisc.fibre_ne_zero z hz (congrArg Prod.snd (tendsto_nhds_unique hl1 h1))
  · exact (h1.tendsto_cobounded (hl2.mono fun z hz => hz.1.1) h2).not_tendsto
      (Metric.disjoint_cobounded_nhds _) hl1

/-- The points of a disc with values in a compact set form a compact set. -/
theorem isCompact_preimage {A : Set Phase} (hA : IsCompact A) (h0 : ∀ x ∈ A, x.2 ≠ 0) :
    IsCompact {z | z ∈ puncturedHalf D.puncture ∧ D.toFun z ∈ A} := by
  refine isCompact_iff_ultrafilter_le_nhds.2 fun l hl => ?_
  have hl' : ∀ᶠ z in l, z ∈ puncturedHalf D.puncture ∧ D.toFun z ∈ A := le_principal_iff.1 hl
  obtain ⟨x, hx, hlim⟩ := hA.ultrafilter_le_nhds (l.map D.toFun)
    (le_principal_iff.2 (mem_map.2 (hl'.mono fun _ => And.right)))
  have hlim' : Tendsto D.toFun l (𝓝 x) := hlim
  rcases exists_limit (hl'.mono fun _ h => h.1) with ⟨z₁, h1, h2, h3⟩ | ⟨q, h1⟩ | ⟨e, c, h1, h2⟩
  · exact ⟨z₁, ⟨h1, tendsto_nhds_unique hlim' h3 ▸ hx⟩, h2⟩
  · exact absurd (congrArg Prod.snd (tendsto_nhds_unique hlim' h1)) (h0 x hx)
  · exact absurd hlim' ((h1.tendsto_cobounded (hl'.mono fun z hz => hz.1.1) h2).not_tendsto
      (Metric.disjoint_cobounded_nhds _))

variable (D)

/-- A disc is holomorphic in the open half plane. -/
theorem isHolomorphicOn : HolomorphicCurve.IsHolomorphicOn C.acs D.toFun {z | 0 < z.im} :=
  ⟨D.contDiffOn_upper, fun _ => D.holomorphic_of_pos⟩

/-- Critical points of a disc are isolated. -/
theorem eventually_fderiv_ne_zero {z : ℂ} (hz : 0 < z.im) :
    ∀ᶠ y in 𝓝[≠] z, fderiv ℝ D.toFun y ≠ 0 := by
  have hH : IsOpen {z : ℂ | 0 < z.im} := LinkDisc.isOpen_upper
  have hHc : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hhol := D.isHolomorphicOn
  refine (hhol.forall_fderiv_eq_zero_or C.contDiffOn C.apply_apply hH hHc
    fun z hz => D.fibre_ne_zero_of_pos hz).resolve_left (fun h => ?_) z hz
  obtain ⟨y, hy, h1⟩ := D.exists_fderiv_ne_zero hH ⟨z, hz⟩ fun _ hy => hy
  exact h1 (h y hy)

variable {D} in
/-- **A point with a value that no other point has** has a neighbourhood of separated points. -/
theorem exists_isOpen_of_injective {z : ℂ} (hz : 0 < z.im) (hd : fderiv ℝ D.toFun z ≠ 0)
    (hp : ∀ z' ∈ puncturedHalf D.puncture, D.toFun z' = D.toFun z → z' = z) {S : Set ℂ}
    (hS : S ∈ 𝓝 z) :
    ∃ U ⊆ S, IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U, fderiv ℝ D.toFun z Complex.I ≠ 0 ∧
      ∀ O ∈ 𝓝 z, ∃ V ∈ 𝓝 (D.toFun z), ∀ z' ∈ puncturedHalf D.puncture, D.toFun z' ∈ V → z' ∈ O := by
  have hH : IsOpen {z : ℂ | 0 < z.im} := LinkDisc.isOpen_upper
  have hhol := D.isHolomorphicOn
  have hm {z : ℂ} (hz : 0 < z.im) := LinkDisc.mem_puncturedHalf_of_pos D.puncture hz
  obtain ⟨N, hN, hinj⟩ := hhol.exists_nhds_injOn hH hz
    (C.apply_apply _ (D.isDisc.fibre_ne_zero z (hm hz))) hd
  obtain ⟨V, hV, hVN⟩ := exists_nhds_separated (hm hz) hp hN
  have h1 : ∀ᶠ y in 𝓝 z, fderiv ℝ D.toFun y ≠ 0 :=
    ((hhol.1.continuousOn_fderiv_of_isOpen hH (by simp)).continuousAt
      (hH.mem_nhds hz)).eventually_ne hd
  have h2 : ∀ᶠ y in 𝓝 z, D.toFun y ∈ V :=
    (hhol.1.continuousOn.continuousAt (hH.mem_nhds hz)).eventually_mem hV
  obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1
    ((h1.and h2).and ((eventually_mem_set.2 hN).and ((hH.eventually_mem hz).and
      (eventually_mem_set.2 hS))))
  refine ⟨U, fun y hy => (hU y hy).2.2.2, hUo, ⟨z, hzU⟩, fun y hy => ?_⟩
  obtain ⟨⟨h3, h4⟩, h5, h6, -⟩ := hU y hy
  exact ⟨(hhol.fderiv_eq_zero_iff h6).not.1 h3, fun O hO => exists_nhds_separated (hm h6)
    (fun z' h7 h8 => hinj (hVN z' h7 (h8 ▸ h4)) h5 h8) hO⟩

/-- **Injective points of discs of a cobordism** are dense. -/
theorem exists_isOpen_separated (hp : ∀ s, K₀ 0 s ≠ p₀) (hD : D.IsCountedShape) {S : Set ℂ}
    (hS : IsOpen S) (hne : S.Nonempty) (hS0 : ∀ z ∈ S, 0 < z.im) :
    ∃ U ⊆ S, IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U, fderiv ℝ D.toFun z Complex.I ≠ 0 ∧
      ∀ O ∈ 𝓝 z, ∃ V ∈ 𝓝 (D.toFun z), ∀ z' ∈ puncturedHalf D.puncture, D.toFun z' ∈ V → z' ∈ O := by
  by_cases hinj : ∃ z ∈ S, fderiv ℝ D.toFun z ≠ 0 ∧
      ∀ z' ∈ puncturedHalf D.puncture, D.toFun z' = D.toFun z → z' = z
  · obtain ⟨z, hz, h1, h2⟩ := hinj
    exact exists_isOpen_of_injective (hS0 z hz) h1 h2 (hS.mem_nhds hz)
  push Not at hinj
  exfalso
  obtain ⟨Z, hLZ, hZc, ⟨ε, hε, hZp⟩, hZ⟩ := C.exists_forall_reaches hp
  obtain ⟨hZ1, hZ2⟩ := hZ D
  have hH : IsOpen {z : ℂ | 0 < z.im} := LinkDisc.isOpen_upper
  have hhol := D.isHolomorphicOn
  have hm {z : ℂ} (hz : 0 < z.im) := LinkDisc.mem_puncturedHalf_of_pos D.puncture hz
  -- the component of a point of `S` off `Z`
  set Ω : Set ℂ := {z | 0 < z.im ∧ D.toFun z ∉ Z}
  have hΩ : IsOpen Ω := by
    have h1 : Ω = {z | 0 < z.im} ∩ D.toFun ⁻¹' (closure Z)ᶜ := by
      ext z
      exact ⟨fun h => ⟨h.1, fun h1 => h.2 (hZc _ h1 (D.isDisc.fibre_ne_zero z (hm h.1)))⟩,
        fun h => ⟨h.1, fun h1 => h.2 (subset_closure h1)⟩⟩
    rw [h1]
    exact hhol.1.continuousOn.isOpen_inter_preimage hH isClosed_closure.isOpen_compl
  obtain ⟨z₁, hz₁, hz₁Z⟩ := hZ1 S hS hne hS0
  set M := connectedComponentIn Ω z₁
  have hMΩ : M ⊆ Ω := connectedComponentIn_subset Ω z₁
  have hM : IsOpen M := hΩ.connectedComponentIn
  have hz₁M : z₁ ∈ M := mem_connectedComponentIn ⟨hS0 z₁ hz₁, hz₁Z⟩
  have hfr : ∀ z ∈ frontier M, 0 < z.im → D.toFun z ∈ Z := by
    intro z hz h0
    rw [hM.frontier_eq] at hz
    exact not_not.1 fun h =>
      hz.2 (SphereArcs.closure_connectedComponentIn_inter_subset hΩ z₁ ⟨hz.1, h0, h⟩)
  -- without its critical points
  set M' := M \ {z | fderiv ℝ D.toFun z = 0}
  have hM'c : IsPreconnected M' := HolomorphicCurve.isPreconnected_diff_of_isolated hM
    isPreconnected_connectedComponentIn fun z hz => D.eventually_fderiv_ne_zero (hMΩ hz).1
  have hM' : IsOpen M' := ((hhol.1.continuousOn_fderiv_of_isOpen hH (by simp)).mono
    fun z hz => (hMΩ hz).1).isOpen_inter_preimage hM isClosed_singleton.isOpen_compl
  have hnear {z : ℂ} (hz : z ∈ M) : ∀ᶠ y in 𝓝[≠] z, y ∈ M' :=
    (eventually_nhdsWithin_of_eventually_nhds (hM.eventually_mem hz)).and
      (D.eventually_fderiv_ne_zero (hMΩ hz).1)
  have hpos {z z' : ℂ} (hz : z ∈ M) (hz' : z' ∈ puncturedHalf D.puncture)
      (h : D.toFun z' = D.toFun z) : 0 < z'.im := by
    refine hz'.1.lt_of_ne fun h0 => (hMΩ hz).2 (hLZ ?_)
    have h1 : z' = (z'.re : ℂ) := Complex.ext rfl h0.symm
    rw [← h, h1]
    exact D.isDisc.boundary _ fun i hi => hz'.2 i (by rw [h1, hi])
  have hrep : ∀ z ∈ M', 0 < z.im ∧ ∃ z' : ℂ, 0 < z'.im ∧ z' ≠ z ∧ D.toFun z' = D.toFun z := by
    refine fun z hz => ⟨(hMΩ hz.1).1, HolomorphicCurve.exists_repeat_of_isPreconnected (J := C.acs)
      (X := {x | x.2 ≠ 0}) (isOpen_ne.preimage continuous_snd) C.contDiffOn C.apply_apply hH hM'
      hM'c hhol (hhol.mono fun z hz => (hMΩ hz.1).1)
      (fun z hz => D.isDisc.fibre_ne_zero z (hm hz)) (fun z hz => hz.2)
      (fun z _ => .inr (.of_forall fun _ => rfl)) (fun A hA hAc => ?_) (hS.inter hM') ?_
      inter_subset_right (fun z hz => ?_) z hz⟩
    · refine ⟨{z' | z' ∈ puncturedHalf D.puncture ∧ D.toFun z' ∈ D.toFun '' A}, ?_,
        isCompact_preimage (hAc.image_of_continuousOn (hhol.1.continuousOn.mono
          fun z hz => (hMΩ (hA hz).1).1)) ?_, fun z hz z' hz' h => ⟨hm hz', z, hz, h.symm⟩⟩
      · rintro z' ⟨h1, z, hz, h2⟩
        exact hpos (hA hz).1 h1 h2.symm
      · rintro _ ⟨z, hz, rfl⟩
        exact D.isDisc.fibre_ne_zero z (hm (hMΩ (hA hz).1).1)
    · obtain ⟨z, h1, h2⟩ := ((eventually_nhdsWithin_of_eventually_nhds
        (hS.eventually_mem hz₁)).and (hnear hz₁M)).exists
      exact ⟨z, h1, h2⟩
    · obtain ⟨z', h1, h2, h3⟩ := hinj z hz.1 hz.2.2
      exact ⟨z', hpos hz.2.1 h1 h2, h3, h2⟩
  have him {l : Ultrafilter ℂ} (hl : M' ∈ l) : ∀ᶠ z : ℂ in l, 0 < z.im :=
    mem_of_superset hl fun z hz => (hMΩ hz.1).1
  -- the component reaches an upper end, near an edge over the point
  obtain ⟨l, hl, hlim⟩ := exists_ultrafilter (g := fun z => ‖(D.toFun z).2‖) (A := M') fun r => by
    obtain ⟨z, hz, h1⟩ := hZ2 M hM ⟨z₁, hz₁M⟩ (fun z hz => hMΩ hz) hfr (r + 1)
    have h2 : ∀ᶠ y in 𝓝 z, r < ‖(D.toFun y).2‖ :=
      ((hhol.1.continuousOn.continuousAt (hH.mem_nhds (hMΩ hz).1)).snd.norm).eventually_const_lt
        (by linarith)
    obtain ⟨y, h3, h4⟩ := ((hnear hz).and (eventually_nhdsWithin_of_eventually_nhds h2)).exists
    exact ⟨y, h3, h4.le⟩
  obtain ⟨e, c, h, he⟩ := exists_isUpperEnd ((him hl).mono fun z => hm)
    (tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono (fun z => norm_snd_le _) hlim))
  obtain ⟨s, hs, hedge⟩ := hD.exists_edge h
  obtain ⟨e', c', h', hee', t, ht, t', ht', hlt, htt'⟩ := h.exists_other hrep hl he
  obtain ⟨hbase, ht₀⟩ := hedge e' c' h' hee'
  obtain rfl := ht₀ t ht t' ht' htt'
  obtain ⟨r, hr, η, hη, hthin⟩ := h.exists_forall_notMem hs hbase hLZ hε hZp
  -- so it contains a thin strip along this edge
  set θ : ℝ := (s : ℂ).arg
  have hpi := Real.pi_pos
  set T : Set ℂ := {w | Real.log r < w.re ∧ w.im ∈ Ioo 0 Real.pi ∧ |w.im - θ| < η}
  have hexp {w : ℂ} (hw : w.im ∈ Ioo 0 Real.pi) :
      0 < (Complex.exp w).im ∧ (Complex.exp w).arg = w.im := by
    refine ⟨?_, ?_⟩
    · rw [Complex.exp_im]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hw.1 hw.2)
    · rw [← Complex.log_im, Complex.log_exp (by linarith [hw.1]) hw.2.le]
  have hTM : (fun w => (D.endCoordinate e).symm (Complex.exp w)) '' T ⊆ M := by
    have hTc : IsPreconnected T := by
      have h1 : T = Complex.reLm ⁻¹' Ioi (Real.log r) ∩
          Complex.imLm ⁻¹' (Ioo 0 Real.pi ∩ Metric.ball θ η) := by
        ext w
        simp [T, Real.dist_eq]
      rw [h1]
      exact (((convex_Ioi _).linear_preimage _).inter
        (((convex_Ioo _ _).inter (convex_ball θ η)).linear_preimage _)).isPreconnected
    have hTΩ : (fun w => (D.endCoordinate e).symm (Complex.exp w)) '' T ⊆ Ω := by
      rintro _ ⟨w, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨endCoordinate_symm_im_pos (hexp h2).1, hthin _ (hexp h2).1 ?_ ?_⟩
      · rw [Complex.norm_exp]
        exact ((Real.log_lt_iff_lt_exp hr).1 h1).le
      · rwa [(hexp h2).2]
    obtain ⟨z, h1, h2, h3⟩ := ((eventually_mem_set.2 hl).and ((he.eventually_gt_atTop r).and
      ((tendsto_iff_norm_sub_tendsto_zero.1 hlt).eventually_lt_const hη))).exists
    have h4 := endCoordinate_im_pos (e := e) (hMΩ h1.1).1
    have h5 : D.endCoordinate e z ≠ 0 := fun h => by simp [h] at h4
    have h6 : z ∈ (fun w => (D.endCoordinate e).symm (Complex.exp w)) '' T := by
      refine ⟨Complex.log (D.endCoordinate e z), ⟨?_, ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [Complex.log_re]
        exact Real.log_lt_log hr h2
      · rw [Complex.log_im]
        exact (Complex.arg_nonneg_iff.2 h4.le).lt_of_ne fun h =>
          h4.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
      · rw [Complex.log_im]
        exact Complex.arg_lt_pi_iff.2 (.inr h4.ne')
      · rwa [Complex.log_im]
      · simp only [Complex.exp_log h5, Equiv.symm_apply_apply]
    refine ((hTc.image _ fun w _ => ?_).subset_connectedComponentIn h6 hTΩ).trans_eq
      (connectedComponentIn_eq h1.1).symm
    exact (ContinuousAt.comp (continuousAt_endCoordinate_symm (Complex.exp_ne_zero w))
      Complex.continuous_exp.continuousAt).continuousWithinAt
  -- but its points at a fixed height have no repeats
  obtain ⟨θ₀, hθ₀, hθη, hθθ⟩ : ∃ θ₀ ∈ Ioo 0 Real.pi, |θ₀ - θ| < η ∧ θ₀ ≠ θ := by
    have h1 : 0 < min η Real.pi / 2 := by positivity
    have h2 : min η Real.pi / 2 < η := (half_lt_self (by positivity)).trans_le (min_le_left _ _)
    have h3 : min η Real.pi / 2 < Real.pi :=
      (half_lt_self (by positivity)).trans_le (min_le_right _ _)
    rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl
    · have h4 : θ = 0 := by simp [θ]
      exact ⟨min η Real.pi / 2, ⟨h1, h3⟩, by rwa [h4, sub_zero, abs_of_pos h1], h4 ▸ h1.ne'⟩
    · have h4 : θ = Real.pi := by simp [θ]
      refine ⟨Real.pi - min η Real.pi / 2, ⟨by linarith, by linarith⟩, ?_, by rw [h4]; linarith⟩
      rwa [h4, sub_sub_cancel_left, abs_neg, abs_of_pos h1]
  obtain ⟨l', hl', he'⟩ := exists_ultrafilter (g := fun z => ‖D.endCoordinate e z‖)
    (A := {z | z ∈ M' ∧ |θ₀ - θ| / 2 ≤ |(D.endCoordinate e z).arg - θ|}) fun ρ => by
    set R := max r ρ + 1
    have hrR : r < R := (le_max_left _ _).trans_lt (lt_add_one _)
    have hρR : ρ < R := (le_max_right _ _).trans_lt (lt_add_one _)
    set w : ℂ := Real.log R + θ₀ * Complex.I
    have him : w.im = θ₀ := by simp [w]
    have hre : w.re = Real.log R := by simp [w]
    have hz : (D.endCoordinate e).symm (Complex.exp w) ∈ M :=
      hTM ⟨w, ⟨hre ▸ Real.log_lt_log hr hrR, him ▸ hθ₀, him ▸ hθη⟩, rfl⟩
    set z := (D.endCoordinate e).symm (Complex.exp w)
    have h1 : D.endCoordinate e z = Complex.exp w := Equiv.apply_symm_apply _ _
    have h2 := continuousAt_endCoordinate (e := e) (hMΩ hz).1
    have h3 : ∀ᶠ y in 𝓝 z, ρ < ‖D.endCoordinate e y‖ := h2.norm.eventually_const_lt (by
      beta_reduce
      rwa [h1, Complex.norm_exp, hre, Real.exp_log (hr.trans hrR)])
    have h4 : ContinuousAt (fun y => |(D.endCoordinate e y).arg - θ|) z := by
      refine ((ContinuousAt.comp (g := Complex.arg) ?_ h2).sub continuousAt_const).abs
      rw [h1]
      exact Complex.continuousAt_arg (.inr (hexp (him ▸ hθ₀)).1.ne')
    have h5 : ∀ᶠ y in 𝓝 z, |θ₀ - θ| / 2 < |(D.endCoordinate e y).arg - θ| :=
      h4.eventually_const_lt (by
        beta_reduce
        rw [h1, (hexp (him ▸ hθ₀)).2, him]
        exact half_lt_self (abs_pos.2 (sub_ne_zero.2 hθθ)))
    obtain ⟨y, h6, h7, h8⟩ := ((hnear hz).and
      (eventually_nhdsWithin_of_eventually_nhds (h3.and h5))).exists
    exact ⟨y, ⟨h6, h8.le⟩, h7.le⟩
  have hl'M : M' ∈ l' := mem_of_superset hl' fun z hz => hz.1
  obtain ⟨e', c', h', hee', t, ht, t', ht', hlt', htt'⟩ := h.exists_other hrep hl'M he'
  obtain rfl := (hedge e' c' h' hee').2 t ht t' ht' htt'
  have h1 := tendsto_iff_norm_sub_tendsto_zero.1 hlt'
  obtain ⟨z, h2, h3⟩ := ((h1.eventually_lt_const (half_pos (abs_pos.2 (sub_ne_zero.2 hθθ)))).and
    (eventually_mem_set.2 hl')).exists
  exact absurd h3.2 (not_le.2 h2)

end Cobordism.Disc

end KnotContact
