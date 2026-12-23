/-
Surfaces, orbifold metrics and almost complex structures on `ℝ × S³` whose pieces over disjoint
balls are moved in time.
-/
import Canon.InstantonFloer.CubeFamily
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.ExactStructure

/-!
# Moving pieces in time

Over closed sets `B i` that do not meet, the pieces of a surface in `ℝ × S³` are moved in time by
the numbers `τ i`.  If the surface does not depend on the time off these sets, then near every point
of the sphere the moved surface is the old one, moved in time as a whole.  So it is a surface, moved
metrics are orbifold metrics along it, and it is a complex curve for moved almost complex structures.

## Main results

* `isSurface_movedSurface`, `isOrbifoldMetricAlong_movedGram`, `isAlmostComplex_movedGram`.
-/

open Set Filter Topology SingularInstanton
open scoped Quaternion ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

variable {N : ℕ} {B : Fin N → Set ℍ[ℝ]} {I : Finset (Fin N)} {S S' : Set (ℝ × ℍ[ℝ])}
  {G J : Gram4} {τ : Fin N → ℝ}

/-! ### Translations in time -/

/-- The differential of a function that is moved in time. -/
theorem surfaceDeriv_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → ℍ[ℝ] → F)
    (c t : ℝ) (x : ℍ[ℝ]) (w : Fin 4 → ℝ) :
    surfaceDeriv (fun s => f (s - c)) (t, x) w = surfaceDeriv f (t - c, x) w := by
  simp only [surfaceDeriv]
  rw [deriv_comp_sub_const (f := fun s => f s x)]

/-- A surface that is a translate of another one over an open set has the moved equations there. -/
theorem _root_.SingularInstanton.IsSurfaceFunctionOn.translate {U : Set (ℝ × ℍ[ℝ])}
    {ζ : ℝ → ℍ[ℝ] → ℂ} (h : IsSurfaceFunctionOn S U ζ) {O : Set ℍ[ℝ]} (hO : IsOpen O) {c : ℝ}
    (hn : ∀ p ∈ S', ‖p.2‖ = 1)
    (hS : ∀ t, ∀ x ∈ O, ‖x‖ = 1 → ((t, x) ∈ S' ↔ (t - c, x) ∈ S)) :
    IsSurfaceFunctionOn S' {p | (p.1 - c, p.2) ∈ U ∧ p.2 ∈ O} fun t => ζ (t - c) := by
  have hs : Continuous fun p : ℝ × ℍ[ℝ] => (p.1 - c, p.2) := by fun_prop
  refine ⟨(h.1.preimage hs).inter (hO.preimage continuous_snd), ?_, fun t x hx hp => ?_, ?_⟩
  · exact h.2.1.comp (f := fun p : ℝ × ℍ[ℝ] => (p.1 - c, p.2)) (by fun_prop)
      fun p hp => ⟨hp.1, hp.2.1⟩
  · exact (h.2.2.1 _ x hx hp.1).trans (hS t x hp.2 hx).symm
  · rintro ⟨t, x⟩ ⟨hp, hU, hxO⟩ z
    obtain ⟨w, hw⟩ := h.2.2.2 (t - c, x) ⟨(hS t x hxO (hn _ hp)).1 hp, hU⟩ z
    exact ⟨w, (surfaceDeriv_sub ζ c t x w).trans hw⟩

/-! ### The moved pieces near a point -/

/-- The time by which the piece at the point `x` is moved. -/
def pieceTime (B : Fin N → Set ℍ[ℝ]) (I : Finset (Fin N)) (τ : Fin N → ℝ) (x : ℍ[ℝ]) : ℝ :=
  ∑ i ∈ I, (B i).indicator (fun _ => τ i) x

/-- Near a point all points are moved by the same time, or lie in no piece. -/
theorem eventually_pieceTime (hB : ∀ i ∈ I, IsClosed (B i))
    (hd : (I : Set (Fin N)).PairwiseDisjoint B) (x₀ : ℍ[ℝ]) :
    ∀ᶠ x in 𝓝 x₀, (∀ i ∈ I, x ∉ B i) ∨ ∀ τ, pieceTime B I τ x = pieceTime B I τ x₀ := by
  have hfar : ∀ᶠ x in 𝓝 x₀, ∀ i ∈ I, x₀ ∉ B i → x ∉ B i := by
    refine (Finset.eventually_all I).2 fun i hi => ?_
    by_cases hx : x₀ ∈ B i
    · exact .of_forall fun x h => absurd hx h
    · filter_upwards [(hB i hi).isOpen_compl.mem_nhds hx] with x h _ using h
  filter_upwards [hfar] with x hx
  refine or_iff_not_imp_left.2 fun h τ => ?_
  push Not at h
  obtain ⟨i, hi, hxi⟩ := h
  have hi0 : x₀ ∈ B i := not_not.1 fun h0 => hx i hi h0 hxi
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases e : j = i
  · subst e
    rw [indicator_of_mem hxi, indicator_of_mem hi0]
  · have hji := hd hj hi e
    rw [indicator_of_notMem (disjoint_right.1 hji hxi),
      indicator_of_notMem (disjoint_right.1 hji hi0)]

/-- Off the sets `B i` with `i` in `I` the field `F` on the sphere does not depend on the time. -/
def IsStaticOff {α : Type*} (B : Fin N → Set ℍ[ℝ]) (I : Finset (Fin N)) (F : ℝ → ℍ[ℝ] → α) :
    Prop :=
  ∀ t t' x, ‖x‖ = 1 → (∀ i ∈ I, x ∉ B i) → F t x = F t' x

/-- Near a point of the sphere the moved field is the old one, moved as a whole. -/
theorem IsStaticOff.exists_isOpen {α : Type*} {F : ℝ → ℍ[ℝ] → α} (hF : IsStaticOff B I F)
    (hB : ∀ i ∈ I, IsClosed (B i)) (hd : (I : Set (Fin N)).PairwiseDisjoint B) (x₀ : ℍ[ℝ]) :
    ∃ O : Set ℍ[ℝ], IsOpen O ∧ x₀ ∈ O ∧ ∀ τ t, ∀ x ∈ O, ‖x‖ = 1 →
      F (movedTime B I τ t x) x = F (t - pieceTime B I τ x₀) x := by
  obtain ⟨O, hO, hOo, hx₀⟩ := eventually_nhds_iff.1 (eventually_pieceTime hB hd x₀)
  refine ⟨O, hOo, hx₀, fun τ t x hx hn => ?_⟩
  rcases hO x hx with h | h
  · exact hF _ _ x hn h
  · exact congrArg (fun s => F (t - s) x) (h τ)

/-! ### Surfaces -/

/-- The points of the moved surface lie on the sphere. -/
theorem norm_eq_one_of_mem_movedSurface (hS : ∀ p ∈ S, ‖p.2‖ = 1) :
    ∀ p ∈ movedSurface B I S τ, ‖p.2‖ = 1 := fun p hp => hS (movedTime B I τ p.1 p.2, p.2) hp

/-- **A surface with moved pieces is a surface.** -/
theorem isSurface_movedSurface (hS : IsSurface S) (hst : IsStaticOff B I fun t x => (t, x) ∈ S)
    (hB : ∀ i ∈ I, IsClosed (B i)) (hd : (I : Set (Fin N)).PairwiseDisjoint B) :
    IsSurface (movedSurface B I S τ) := by
  refine ⟨norm_eq_one_of_mem_movedSurface hS.1, fun t₀ x₀ hx₀ => ?_⟩
  obtain ⟨O, hO, hxO, h⟩ := hst.exists_isOpen hB hd x₀
  obtain ⟨U, ζ, hU, hζ⟩ := hS.2 (t₀ - pieceTime B I τ x₀) x₀ hx₀
  exact ⟨{p | (p.1 - pieceTime B I τ x₀, p.2) ∈ U ∧ p.2 ∈ O}, fun t => ζ (t - pieceTime B I τ x₀),
    ⟨hU, hxO⟩, hζ.translate hO (norm_eq_one_of_mem_movedSurface hS.1)
      fun t x hx hn => iff_of_eq (h τ t x hx hn)⟩

/-! ### Metrics -/

/-- Near a point of the sphere the moved surface and the moved field along it are the old ones,
moved as a whole. -/
theorem exists_isOpen_moved (hst : IsStaticOff B I fun t x => (t, x) ∈ S)
    (hG : ∀ t t' x, ‖x‖ = 1 → (∀ i ∈ I, x ∉ B i) → (t, x) ∉ S → G t x = G t' x)
    (hB : ∀ i ∈ I, IsClosed (B i)) (hd : (I : Set (Fin N)).PairwiseDisjoint B) (x₀ : ℍ[ℝ]) :
    ∃ O : Set ℍ[ℝ], IsOpen O ∧ x₀ ∈ O ∧ ∀ τ t, ∀ x ∈ O, ‖x‖ = 1 →
      ((t, x) ∈ movedSurface B I S τ ↔ (t - pieceTime B I τ x₀, x) ∈ S) ∧
      ((t, x) ∉ movedSurface B I S τ →
        movedGram B I G τ t x = G (t - pieceTime B I τ x₀) x) := by
  obtain ⟨O, hO, hOo, hx₀⟩ := eventually_nhds_iff.1 (eventually_pieceTime hB hd x₀)
  refine ⟨O, hOo, hx₀, fun τ t x hx hn => ?_⟩
  rcases hO x hx with h | h
  · exact ⟨iff_of_eq (hst _ _ x hn h), fun hS => hG _ _ x hn h hS⟩
  · have e : movedTime B I τ t x = t - pieceTime B I τ x₀ := congrArg (t - ·) (h τ)
    exact ⟨by rw [← e]; rfl, fun _ => by rw [← e]; rfl⟩

/-- **A metric with moved pieces** is an orbifold metric along the moved surface. -/
theorem isOrbifoldMetricAlong_movedGram (hG : IsOrbifoldMetricAlong S G) (hS : ∀ p ∈ S, ‖p.2‖ = 1)
    (hst : IsStaticOff B I fun t x => (t, x) ∈ S)
    (hst' : ∀ t t' x, ‖x‖ = 1 → (∀ i ∈ I, x ∉ B i) → (t, x) ∉ S → G t x = G t' x)
    (hB : ∀ i ∈ I, IsClosed (B i)) (hd : (I : Set (Fin N)).PairwiseDisjoint B) :
    IsOrbifoldMetricAlong (movedSurface B I S τ) (movedGram B I G τ) := by
  refine ⟨fun t x hx h => hG.1 _ x hx h, fun t₀ x₀ hx₀ => ?_⟩
  obtain ⟨O, hO, hxO, h⟩ := exists_isOpen_moved hst hst' hB hd x₀
  replace h := h τ
  set c := pieceTime B I τ x₀
  obtain ⟨U, ζ, Q, hU, hζ, hQ, hQ2, hQG, hQp⟩ := hG.2 (t₀ - c) x₀ hx₀
  refine ⟨{p | (p.1 - c, p.2) ∈ U ∧ p.2 ∈ O}, fun t => ζ (t - c),
    fun q => Q ((q.1.1 - c, q.1.2), q.2), ⟨hU, hxO⟩,
    hζ.translate hO (norm_eq_one_of_mem_movedSurface hS) fun t x hx hn => (h t x hx hn).1,
    hQ.comp (by fun_prop), fun p ξ r => hQ2 _ ξ r, fun t x w hp hw v => ?_,
    fun t x w hp v z hz hv => ?_⟩
  · obtain ⟨hx, ⟨hpU, hpO⟩, hpw⟩ := hp
    have hS' : (t, x) ∉ movedSurface B I S τ := fun hm => hw (by
      have e := (hζ.2.2.1 _ x hx hpU).2 ((h t x hpO hx).1.1 hm)
      exact pow_eq_zero_iff two_ne_zero |>.1 (hpw.trans e))
    rw [(h t x hpO hx).2 hS', surfaceDeriv_sub]
    exact hQG (t - c) x w ⟨hx, hpU, hpw⟩ hw v
  · exact hQp (t - c) x w ⟨hp.1, hp.2.1.1, hp.2.2⟩ v z (hz.trans (surfaceDeriv_sub ζ c t x v)) hv

/-! ### Almost complex structures -/

/-- **An almost complex structure with moved pieces** is one for which the moved surface is a complex
curve. -/
theorem isAlmostComplex_movedGram (hJ : IsAlmostComplex S J)
    (hst : IsStaticOff B I fun t x => (t, x) ∈ S) (hst' : IsStaticOff B I J)
    (hB : ∀ i ∈ I, IsClosed (B i)) (hd : (I : Set (Fin N)).PairwiseDisjoint B) :
    IsAlmostComplex (movedSurface B I S τ) (movedGram B I J τ) := by
  refine ⟨isSurface_movedSurface hJ.isSurface hst hB hd, fun μ ν p₀ hp₀ => ?_,
    fun t x hx => hJ.mul_self _ x hx, fun t x hx => hJ.isPositive _ x hx,
    fun U' ζ' hζ' p hp v hv => ?_⟩
  · obtain ⟨O, hO, hxO, h⟩ := hst'.exists_isOpen hB hd (‖p₀.2‖⁻¹ • p₀.2)
    replace h := h τ
    set c := pieceTime B I τ (‖p₀.2‖⁻¹ • p₀.2)
    have hn : ∀ x : ℍ[ℝ], x ≠ 0 → ‖‖x‖⁻¹ • x‖ = 1 := fun x hx => norm_smul_inv_norm hx
    have hc : ContinuousAt (fun p : ℝ × ℍ[ℝ] => ‖p.2‖⁻¹ • p.2) p₀ :=
      (continuousAt_snd.norm.inv₀ (norm_ne_zero_iff.2 hp₀)).smul continuousAt_snd
    have h1 := (hJ.contDiffOn μ ν (p₀.1 - c, p₀.2) hp₀).comp p₀
      (f := fun p : ℝ × ℍ[ℝ] => (p.1 - c, p.2)) (by fun_prop) fun p (hp : p.2 ≠ 0) => hp
    refine h1.congr_of_eventuallyEq ?_ (congrFun (congrFun (h _ _ hxO (hn _ hp₀)) μ) ν)
    filter_upwards [nhdsWithin_le_nhds (hc.eventually (hO.mem_nhds hxO)), self_mem_nhdsWithin] with
      p hp hm
    exact congrFun (congrFun (h _ _ hp (hn _ hm)) μ) ν
  · have hS := norm_eq_one_of_mem_movedSurface (B := B) (I := I) (τ := τ) hJ.isSurface.1
    have hx := hS p hp.1
    obtain ⟨O, hO, hxO, h⟩ := hst.exists_isOpen hB hd p.2
    obtain ⟨O', -, hxO', h'⟩ := hst'.exists_isOpen hB hd p.2
    replace h := h τ
    set c := pieceTime B I τ p.2
    obtain ⟨U, ζ, hU, hζ⟩ := hJ.isSurface.2 (p.1 - c) p.2 hx
    have hζc := hζ.translate hO hS fun t x hx hn => iff_of_eq (h t x hx hn)
    have hpU : p ∈ {p : ℝ × ℍ[ℝ] | (p.1 - c, p.2) ∈ U ∧ p.2 ∈ O} := ⟨hU, hxO⟩
    refine hζc.surfaceDeriv_eq_zero hζ' hx hp.1 hpU hp.2 ?_
    have h1 := hζ'.surfaceDeriv_eq_zero hζc hx hp.1 hp.2 hpU hv
    rw [show movedGram B I J τ p.1 p.2 = J (p.1 - c) p.2 from h' τ p.1 p.2 hxO' hx]
    rw [show p = (p.1, p.2) from rfl, surfaceDeriv_sub] at h1 ⊢
    exact hJ.tangent U ζ hζ (p.1 - c, p.2) ⟨(iff_of_eq (h p.1 p.2 hxO hx)).1 hp.1, hU⟩ v h1

end FurtherProofs.SingularCube
