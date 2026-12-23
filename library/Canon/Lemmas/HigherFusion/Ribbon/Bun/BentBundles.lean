import Canon.Lemmas.HigherFusion.Ribbon.Bun.ConicallySmooth
import Canon.Lemmas.HigherFusion.Ribbon.Bun.OneSidedParts
import Canon.Lemmas.HigherFusion.Ribbon.Bun.Resolution

/-!
# Fibre bundles that are bent along their walls

A space over the parameters that is smooth across its walls has a conically smooth structure.  If
the space with this structure is a fibre bundle, then so is the space itself.

## Main results

* `HigherFusion.SmoothSpace.IsGivenBy.isFibreBundle_of_bend`
* `HigherFusion.SmoothSpace.IsLocallyResolved.isConstructibleBundle_of_bend`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)

namespace SmoothSpace

variable {P : ParameterSpace} {X : SmoothSpace P 0}

/-- The points of a one-sided set are a smooth map to the conically smooth space. -/
theorem IsGivenBy.mem_smooth_bend {j : Fin 1} {V : WalledFamily (P.prod (cube j))}
    {p : (P.prod (cube j)).Points V.dim → Place} (h : X.IsGivenBy j V p)
    {ρ : (P.prod (cube j)).Point → (P.prod (cube j)).Point}
    {S : Set ((P.prod (cube j)).Points V.dim)} (hS : ((V.withFrame 0).pull ρ).IsOneSided S)
    (hSW : ∀ w ∈ S, (w.1, ρ w.2) ∈ V.space) {k : ℕ}
    {e : (Fin k → ℝ) ≃L[ℝ] (Fin V.dim → ℝ) × (P.prod (cube j)).Vec} {c : Plot P j k}
    (hd : c.domain = {v | (P.prod (cube j)).ofVec (e v) ∈ S})
    (hc : ∀ v ∈ c.domain, (c.base v).1 = ρ ((P.prod (cube j)).ofVec (e v)).2 ∧
      c.place v = p ((e v).1, ρ ((P.prod (cube j)).ofVec (e v)).2))
    (hcB : ∀ v ∈ c.domain, (c.base v).1 ∈ overStratum P j) : c ∈ X.bend.smooth j k := by
  have hdS {v} (hv : v ∈ c.domain) : (P.prod (cube j)).ofVec (e v) ∈ S :=
    (congrArg (v ∈ ·) hd).mp hv
  refine ⟨(h.mem_smooth_iff k c hcB).2 fun v hv => ⟨fun v => (e v).1, c.domain,
    self_mem_nhdsWithin, (contDiff_fst.comp e.contDiff).contDiffOn, fun w hw => ?_⟩, fun v hv => ?_⟩
  · rw [(hc w hw).1]
    exact ⟨hSW _ (hdS hw), (hc w hw).2.symm⟩
  let Q := P.prod (cube j)
  let a : (Fin k → ℝ) → Q.Points V.dim := fun v => Q.ofVec (e v)
  have hac : Continuous a := ParameterSpace.continuous_ofVec.comp e.continuous
  have ha : Tendsto a (𝓝[c.domain] v) (𝓝[S] (a v)) := tendsto_nhdsWithin_iff.2
    ⟨hac.continuousWithinAt, eventually_mem_nhdsWithin.mono fun w hw => hdS hw⟩
  have hw {w} (hw : w ∈ c.domain) (u : Fin V.dim → ℝ) (hu : (u, ρ (a w).2) ∈ V.space) :
      (overSimplex j (c.base w), p (u, ρ (a w).2)) ∈ X.wall ↔ (u, ρ (a w).2) ∈ V.wall := by
    have := h.mem_wall_iff (c.base w) (hcB w hw) u
    rw [(hc w hw).1] at this
    exact this hu
  refine (hS (a v) (hdS hv)).imp (fun h' => ?_) fun ⟨d, hds, hd'⟩ => ?_
  · filter_upwards [ha.eventually h', self_mem_nhdsWithin] with w h1 h2
    have := (hw h2 _ (hSW _ (hdS h2))).2 h1
    rwa [Plot.point, (hc w h2).2]
  · have hi : ContDiff ℝ ∞ fun z : Fin (k + 1) → ℝ => (Fin.init z : Fin k → ℝ) :=
      contDiff_pi.2 fun i => contDiff_apply ℝ ℝ _
    have hA : ContDiff ℝ ∞ fun z : Fin (k + 1) → ℝ =>
        (Q.toVec (a (Fin.init z)), z (Fin.last k)) :=
      ((Q.contDiff_toVec_ofVec V.dim).comp (e.contDiff.comp hi)).prodMk (contDiff_apply ℝ ℝ _)
    let D : Plot P j (k + 1) :=
      { domain := {z | Fin.init z ∈ c.domain ∧
          ContDiffAt ℝ ∞ d (Q.toVec (a (Fin.init z)), z (Fin.last k)) ∧
            (d (Q.toVec (a (Fin.init z)), z (Fin.last k)), ρ (a (Fin.init z)).2) ∈ V.space}
        base := fun z => c.base (Fin.init z)
        place := fun z => p (d (Q.toVec (a (Fin.init z)), z (Fin.last k)), ρ (a (Fin.init z)).2)
        contDiffOn := c.contDiffOn.comp hi.contDiffOn fun z hz => hz.1 }
    refine ⟨D, (h.mem_smooth_iff _ D fun z hz => hcB _ hz.1).2 fun z hz => ⟨fun z =>
      d (Q.toVec (a (Fin.init z)), z (Fin.last k)), D.domain, self_mem_nhdsWithin, fun y hy =>
        (hy.2.1.comp y hA.contDiffAt).contDiffWithinAt, fun y hy => ?_⟩, ?_⟩
    · rw [(hc _ hy.1).1]
      exact ⟨hy.2.2, rfl⟩
    · have h1 : Tendsto (fun z : (Fin k → ℝ) × ℝ => (Q.toVec (a z.1), z.2))
          (𝓝[c.domain] v ×ˢ 𝓝[≥] 0) (𝓝 (Q.toVec (a v), 0)) :=
        (((ParameterSpace.continuous_toVec.comp hac).tendsto v).comp
          (tendsto_fst.mono_right nhdsWithin_le_nhds)).prodMk_nhds
            (tendsto_snd.mono_right nhdsWithin_le_nhds)
      filter_upwards [(ha.prodMap tendsto_id).eventually hd', h1.eventually hds,
        prod_mem_prod self_mem_nhdsWithin univ_mem] with z ⟨h2, h3, h4⟩ h5 h6
      simp only [D, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last, Plot.point]
      refine ⟨⟨h6.1, h5, h2⟩, trivial, fun hz => ?_, fun hz => h4 ((hw h6.1 _ h2).1 hz)⟩
      exact (congrArg (fun u => p (u, ρ (a z.1).2)) (h3 hz)).trans (hc _ h6.1).2.symm

variable [FiniteDimensional ℝ P.Vec]

/-- **A family is a fibre bundle if its space is one up to bends along the walls.** -/
theorem IsGivenBy.isFibreBundle_of_bend {V : WalledFamily (P.prod (cube (0 : Fin 1)))}
    {p : (P.prod (cube (0 : Fin 1))).Points V.dim → Place} (h : X.IsGivenBy 0 V p)
    (hV : V.IsManifold (overCube P (0 : Fin 1))) (hX : X.bend.IsFibreBundle 0) :
    (V.withFrame 0).IsFibreBundle (overStratum P (0 : Fin 1)) := by
  have hC (b) : b ∈ overCube P (0 : Fin 1) := fun k => k.elim0
  have hB (b) : b ∈ overStratum P (0 : Fin 1) := fun k => k.elim0
  refine FramedFamily.isFibreBundle_of_isSmoothOnSides (fun b _ => hC b)
    (fun w hw _ => hV.exists_isChartAt w hw) hV.subset (fun b _ => .of_forall fun _ _ _ => hB _)
      fun b _ => ?_
  obtain ⟨V', hV', τ, hτ, hτs⟩ := hX ⟨b, hC b⟩ (hB b)
  obtain ⟨O, hO, hOV⟩ := (mem_nhds_subtype _ _ _).1 hV'
  have hOV' (b' : overCube P (0 : Fin 1)) (h : b'.1 ∈ interior O) : b' ∈ V' :=
    hOV (mem_preimage.2 (interior_subset h))
  obtain ⟨t, s, ht, hs, hts⟩ := h.exists_maps hV (b := ⟨b, hC b⟩) (hB b) (D := interior O)
    fun b' hb' => ⟨hB _, hτ b' (hOV' b' hb') (hB _)⟩
  have hO' : interior O ∩ overStratum P (0 : Fin 1) = interior O := inter_eq_left.2 fun b _ => hB b
  refine ⟨interior O, interior_mem_nhds.2 hO, t, s, ?_, ?_, fun w hw hw' => ht w hw hw'.1,
    fun w hw hw' => hs w hw hw'.1 (hC _)⟩
  · rw [hO']
    refine FramedFamily.isSmoothOnSides_of_contDiffOn (W := V.withFrame 0) hV.exists_isChartAt
      hV.subset isOpen_interior fun S hS hS' => ?_
    obtain ⟨k, e, c, hd, hc⟩ := exists_plot (S := S) (fun w _ => hC w.2) p
    have hdS {v} (hv : v ∈ c.domain) : (P.prod (cube (0 : Fin 1))).ofVec (e v) ∈ S :=
      (congrArg (v ∈ ·) hd).mp hv
    have hcX : c ∈ X.bend.smooth 0 k :=
      h.mem_smooth_bend (ρ := id) hS' (fun w hw => (hS hw).1) hd hc fun v _ => hB _
    have hcX' := (hτs k c fun v hv => ⟨hOV' _ ((hc v hv).1 ▸ (hS (hdS hv)).2), hB _,
      X.mem_space _ k c hcX.1 v hv⟩).1 hcX
    refine e.contDiffOn_comp_iff.1 ((h.contDiffOn hcX'.1 (fun v hv => hB b) fun v hv =>
      ⟨(ht _ (hS (hdS hv)).1 (hS (hdS hv)).2).1, ?_⟩).mono hd.ge)
    refine (hts _ (hS (hdS hv)).1 (hS (hdS hv)).2 (hC _)).trans ?_
    exact congrArg₂ (fun x y => τ (overSimplex (0 : Fin 1) x, y)) (Subtype.ext (hc v hv).1.symm)
      (hc v hv).2.symm
  · rw [hO']
    have hW : ∀ w ∈ ((V.withFrame 0).pull fun _ => b).space, ∃ m φ κ,
        ((V.withFrame 0).pull fun _ => b).IsChartAt (overCube P (0 : Fin 1)) w m φ κ := by
      intro w hw
      obtain ⟨m, φ, κ, h⟩ := hV.exists_isChartAt _ hw
      have h' := h.pull (Q' := P.prod (cube (0 : Fin 1))) (g := fun _ => b) contDiff_const
      exact ⟨m, _, _, (Set.ext fun b' => iff_of_true (hC b) (hC b') :
        (fun _ => b) ⁻¹' overCube P (0 : Fin 1) = overCube P (0 : Fin 1)) ▸ h'⟩
    refine FramedFamily.isSmoothOnSides_of_contDiffOn hW (fun w hw => hV.subset hw)
      isOpen_interior fun S hS hS' => ?_
    obtain ⟨k, e, c, hd, hc⟩ := exists_plot (S := S) (fun w _ => hC w.2) fun w => p (s w, w.2)
    have hdS {v} (hv : v ∈ c.domain) : (P.prod (cube (0 : Fin 1))).ofVec (e v) ∈ S :=
      (congrArg (v ∈ ·) hd).mp hv
    have hsv {v} (hv : v ∈ c.domain) := hs _ (hS (hdS hv)).1 (hS (hdS hv)).2 (hC _)
    have hcs : ∀ v ∈ c.domain, (s ((P.prod (cube (0 : Fin 1))).ofVec (e v)), (c.base v).1) ∈
        V.space ∧ p (s ((P.prod (cube (0 : Fin 1))).ofVec (e v)), (c.base v).1) = c.place v :=
      fun v hv => by
        rw [(hc v hv).1]
        exact ⟨(hsv hv).1, (hc v hv).2.symm⟩
    have hcX : c ∈ X.bend.smooth 0 k := by
      refine (hτs k c fun v hv => ⟨hOV' _ ((hc v hv).1 ▸ (hS (hdS hv)).2), hB _, ?_⟩).2
        (h.mem_smooth_bend (ρ := fun _ => b) hS' (fun w hw => (hS hw).1) hd
          (fun v hv => ⟨rfl, ?_⟩) fun v _ => hB b)
      · exact (congrArg (fun y => (overSimplex (0 : Fin 1) (c.base v), y) ∈ X.space)
          (hcs v hv).2).mp ((h.bijOn _ (hB _)).mapsTo (hcs v hv).1)
      · refine Eq.trans ?_ ((hts _ (hsv hv).1 (hS (hdS hv)).2 (hC _)).symm.trans
          (congrArg (fun u => p (u, b)) (hsv hv).2))
        exact congrArg₂ (fun x y => τ (overSimplex (0 : Fin 1) x, y)) (Subtype.ext (hc v hv).1)
          (hc v hv).2
    exact e.contDiffOn_comp_iff.1 ((h.contDiffOn hcX.1 (fun v _ => hB _) hcs).mono hd.ge)

/-- **A separated space that is locally the total space of a resolved bundle is a constructible
bundle** if it is a fibre bundle up to bends along the walls. -/
theorem IsLocallyResolved.isConstructibleBundle_of_bend (h : X.IsLocallyResolved)
    (hX : X.IsSeparated) (hb : X.bend.IsFibreBundle 0) : X.IsConstructibleBundle :=
  h.isConstructibleBundle hX fun j _ _ hV hp => by
    obtain rfl := Fin.fin_one_eq_zero j
    exact hp.isFibreBundle_of_bend hV hb

end SmoothSpace

end HigherFusion

end
