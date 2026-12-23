import Canon.Bridge.Proofs.Surface.DehnLickorish.BandArc
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CurveIsotopy.Proofs.Cap

/-!
# Cutting a surface along a curve and capping

A surface, compact or not, is cut along the core of a band, and each of the two sides of the band
is closed by a point.

## Main definitions

* `FurtherProofs.DInvariant.CurveIsotopy.Capping`: the new surface.

## Main results

* `FurtherProofs.DInvariant.CurveIsotopy.nonempty_capping`
-/

noncomputable section

open Set Function Filter Topology Canon

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.CurveIsotopy

open FurtherProofs.DInvariant

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- The core of a band. -/
def core (e : ℝ × ℝ → F) : Set F := range fun t => e (t, 0)

/-- The surface made from one cut along the core of a band by closing each side with a point. -/
structure Capping (e : ℝ × ℝ → F) where
  /-- The new surface. -/
  surface : Type
  [topologicalSpace : TopologicalSpace surface]
  [t2Space : T2Space surface]
  [secondCountableTopology : SecondCountableTopology surface]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 2)) surface]
  [isManifold : IsManifold (𝓡 2) ∞ surface]
  /-- The old surface in the new one; only its values off the core matter. -/
  toFun : F → surface
  /-- The two sides with the new points. -/
  disc : Bool → EuclideanSpace ℝ (Fin 2) → surface
  isLocalDiffeomorphAt_toFun : ∀ x ∉ core e, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ toFun x
  injOn_toFun : InjOn toFun (core e)ᶜ
  image_toFun : toFun '' (core e)ᶜ = {disc true 0, disc false 0}ᶜ
  isLocalDiffeomorph_disc : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (disc i)
  injective_disc : ∀ i, Injective (disc i)
  disjoint_disc : Disjoint (range (disc true)) (range (disc false))
  toFun_pos : ∀ x s, 0 < s → toFun (e (x, s)) = disc true (turnPolar (x, s))
  toFun_neg : ∀ x s, 0 < s → toFun (e (x, -s)) = disc false (turnPolar (x, s))

instance {e : ℝ × ℝ → F} (c : Capping e) : TopologicalSpace c.surface := c.topologicalSpace

instance {e : ℝ × ℝ → F} (c : Capping e) : T2Space c.surface := c.t2Space

instance {e : ℝ × ℝ → F} (c : Capping e) : SecondCountableTopology c.surface :=
  c.secondCountableTopology

instance {e : ℝ × ℝ → F} (c : Capping e) : ChartedSpace (EuclideanSpace ℝ (Fin 2)) c.surface :=
  c.chartedSpace

instance {e : ℝ × ℝ → F} (c : Capping e) : IsManifold (𝓡 2) ∞ c.surface := c.isManifold

/-- The closed strips of a band are closed. -/
theorem isClosed_image_strip [T2Space F] {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) (ε : ℝ) :
    IsClosed (e '' {q | |q.2| ≤ ε}) := by
  obtain ⟨b, hb, hbe⟩ := he.exists_isOpenEmbedding_circle
  have : e '' {q | |q.2| ≤ ε} = b '' (univ ×ˢ Icc (-ε) ε) := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, ⟨mem_univ _, abs_le.1 (show |q.2| ≤ ε from hq)⟩, hbe q.1 q.2⟩
    · rintro ⟨⟨u, s⟩, ⟨-, hs⟩, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      refine ⟨(t / (2 * Real.pi), s), abs_le.2 hs, ?_⟩
      rw [← hbe, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  rw [this]
  exact ((isCompact_univ.prod isCompact_Icc).image hb.continuous).isClosed

/-- The core of a band is closed. -/
theorem isClosed_core [T2Space F] {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) :
    IsClosed (core e) := by
  convert isClosed_image_strip he 0 using 1
  ext x
  exact ⟨fun ⟨t, ht⟩ => ⟨(t, 0), (abs_zero (α := ℝ)).le, ht⟩, fun ⟨q, hq, hx⟩ =>
    ⟨q.1, by rw [← hx, ← abs_nonpos_iff.1 (show |q.2| ≤ 0 from hq)]⟩⟩

/-- The thin strips about the core stay away from a point off the core. -/
theorem exists_nhds_avoid_strip [T2Space F] {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) {a : F}
    (ha : a ∉ core e) : ∃ ε > 0, ∃ W ∈ 𝓝 a, ∀ q : ℝ × ℝ, |q.2| ≤ ε → e q ∉ W := by
  obtain ⟨ε, hε, h⟩ : ∃ ε > 0, a ∉ e '' {q | |q.2| ≤ ε} := by
    by_cases h : a ∈ range e
    · obtain ⟨p, rfl⟩ := h
      have hp : p.2 ≠ 0 := fun h => ha ⟨p.1, by rw [← h]⟩
      refine ⟨|p.2| / 2, by positivity, ?_⟩
      rintro ⟨q, hq, hqp⟩
      have h1 : |q.2| ≤ |p.2| / 2 := hq
      rw [(he.injective_mod _ _ hqp).1] at h1
      exact h1.not_gt (half_lt_self (abs_pos.2 hp))
    · exact ⟨1, one_pos, fun ⟨q, _, hq⟩ => h ⟨q, hq⟩⟩
  exact ⟨ε, hε, _, (isClosed_image_strip he ε).isOpen_compl.mem_nhds h,
    fun q hq h => h ⟨q, hq, rfl⟩⟩

/-- A surface can be cut along the core of a band and capped. -/
theorem nonempty_capping [T2Space F] [SecondCountableTopology F] [IsManifold (𝓡 2) ∞ F]
    {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) : Nonempty (Capping e) := by
  have hf := he.flip
  set f : ℝ × ℝ → F := fun q => e (q.1, -q.2) with hfdef
  have hoff : ∀ q : ℝ × ℝ, q.2 ≠ 0 → e q ∉ core e := fun q hq ⟨t, ht⟩ =>
    hq (he.injective_mod _ _ ht).1.symm
  have hoff₁ : ∀ v ≠ 0, bandPolar e v ∈ (core e)ᶜ := fun v hv => hoff _ (norm_ne_zero_iff.2 hv)
  have hoff₂ : ∀ v ≠ 0, bandPolar f v ∈ (core e)ᶜ := fun v hv =>
    hoff (_, -‖v‖) (neg_ne_zero.2 (norm_ne_zero_iff.2 hv))
  have hsmall : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ v : EuclideanSpace ℝ (Fin 2) in 𝓝[≠] 0, ‖v‖ ≤ ε :=
    fun hε => eventually_nhdsWithin_of_eventually_nhds
      ((continuous_norm.tendsto' _ _ norm_zero).eventually (ge_mem_nhds hε))
  have hne : ∀ v w, v ≠ 0 → w ≠ 0 → bandPolar e v ≠ bandPolar f w := fun v w hv hw h => by
    have h2 : ‖v‖ = -‖w‖ := (he.injective_mod _ _ h).1
    exact (norm_pos_iff.2 hv).not_ge (h2.trans_le (neg_nonpos.2 (norm_nonneg w)))
  have hcore := isClosed_core he
  -- the positive side
  obtain ⟨X, _, _, _, _, _, j, d, hj, hji, hd, hdi, hdj, hjr⟩ :=
    exists_cap (A := (core e)ᶜ) hcore.isOpen_compl hoff₁
      (fun v hv => he.isLocalDiffeomorphAt_bandPolar hv) he.injOn_bandPolar fun a ha => by
        obtain ⟨ε, hε, W, hW, hWe⟩ := exists_nhds_avoid_strip he ha
        exact ⟨W, hW, (hsmall hε).mono fun v hv => hWe _ (by rwa [abs_norm])⟩
  -- the negative side
  have hjd : ∀ w, ∀ a ∉ core e, j a = d w → w ≠ 0 ∧ a = bandPolar e w := fun w a ha h => by
    have hw : w ≠ 0 := by
      rintro rfl
      exact hjr.subset ⟨a, ha, rfl⟩ h
    exact ⟨hw, hji ha (hoff₁ w hw) (h.trans (hdj w hw))⟩
  obtain ⟨Y, _, _, _, _, _, k, d', hk, hki, hd', hdi', hdk, hkr⟩ :=
    exists_cap (F := X) (A := univ) isOpen_univ (φ := fun v => j (bandPolar f v))
      (fun v _ => mem_univ _)
      (fun v hv => (hf.isLocalDiffeomorphAt_bandPolar hv).comp (K := 𝓡 2) (P := X)
        (hj _ (hoff₂ v hv)))
      (fun v hv w hw h => hf.injOn_bandPolar hv hw (hji (hoff₂ v hv) (hoff₂ w hw) h))
      fun x _ => by
        by_cases hx : x = d 0
        · refine ⟨range d, hx ▸ hd.isOpen_range.mem_nhds (mem_range_self 0), ?_⟩
          filter_upwards [self_mem_nhdsWithin] with v hv
          rintro ⟨w, hw⟩
          obtain ⟨hw0, hw1⟩ := hjd w _ (hoff₂ v hv) hw.symm
          exact hne w v hw0 hv hw1.symm
        · obtain ⟨a, ha, rfl⟩ := hjr.superset hx
          obtain ⟨ε, hε, W, hW, hWe⟩ := exists_nhds_avoid_strip he ha
          refine ⟨j '' (W ∩ (core e)ᶜ), ?_, ?_⟩
          · rw [← (hj a ha).map_nhds_eq']
            exact image_mem_map (inter_mem hW (hcore.isOpen_compl.mem_nhds ha))
          · filter_upwards [hsmall hε, self_mem_nhdsWithin] with v hv hv0
            rintro ⟨b, hb, hbv⟩
            rw [hji hb.2 (hoff₂ v hv0) hbv] at hb
            exact hWe (_, -‖v‖) (by rwa [abs_neg, abs_norm]) hb.1
  have hkinj : Injective k := injOn_univ.1 hki
  have hkd : ∀ x, k x ≠ d' 0 := fun x h => hkr.subset ⟨x, mem_univ x, rfl⟩ h
  have hpol : ∀ {q : ℝ × ℝ}, 0 < q.2 → turnPolar q ≠ 0 := fun {q} hq h => by
    have := norm_turnPolar q
    rw [h, norm_zero, abs_of_pos hq] at this
    exact hq.ne this
  exact ⟨{
    surface := Y
    toFun := k ∘ j
    disc := fun i => bif i then k ∘ d else d'
    isLocalDiffeomorphAt_toFun := fun x hx => (hj x hx).comp (K := 𝓡 2) (P := Y) (hk _ trivial)
    injOn_toFun := fun x hx y hy h => hji hx hy (hkinj h)
    image_toFun := by
      rw [image_comp, hjr]
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩ (h | h)
        exacts [hx (hkinj h), hkd x h]
      · intro hy
        obtain ⟨x, -, rfl⟩ := hkr.superset fun h => hy (.inr h)
        exact ⟨x, fun h => hy (.inl (congrArg k h)), rfl⟩
    isLocalDiffeomorph_disc := by
      rintro (_ | _)
      exacts [hd', fun v => (hd v).comp (K := 𝓡 2) (P := Y) (hk _ trivial)]
    injective_disc := by
      rintro (_ | _)
      exacts [hdi', hkinj.comp hdi]
    disjoint_disc := by
      refine disjoint_left.2 ?_
      rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact hkd _ hw.symm
      have h1 : j (bandPolar f w) = d v := hkinj ((hdk w hw0).symm.trans hw)
      obtain ⟨hv0, hv1⟩ := hjd v _ (hoff₂ w hw0) h1
      exact hne v w hv0 hw0 hv1.symm
    toFun_pos := fun x s hs => by
      show k (j _) = k (d _)
      rw [hdj _ (hpol (q := (x, s)) hs), he.bandPolar_turnPolar (q := (x, s)) hs]
    toFun_neg := fun x s hs => by
      show k (j _) = d' _
      rw [hdk _ (hpol (q := (x, s)) hs), hf.bandPolar_turnPolar (q := (x, s)) hs] }⟩

end FurtherProofs.DInvariant.CurveIsotopy
