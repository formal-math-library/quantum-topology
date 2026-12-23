import Canon.Lemmas.HigherFusion.Ribbon.Bun.OpenSets
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Sections
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.SmoothExtension

/-!
# Unzips of constructible bundles are fibre bundles over the strata

A constructible bundle is a fibre bundle over every stratum of the simplex.  If its part over a
stratum is the part over the open cube of a family of manifolds with walls over the cube, with the
same walls and the same smooth maps, then this family is a fibre bundle over the open cube.

## Main definitions

* `HigherFusion.SmoothSpace.IsGivenBy`: the part of a space over a stratum is a given family.

## Main results

* `HigherFusion.FramedFamily.isSmoothOn_of_isOpen`: smooth functions on open parts of manifolds with
  walls extend near every point.
* `HigherFusion.SmoothSpace.IsGivenBy.isFibreBundle`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)

variable {P : ParameterSpace} [FiniteDimensional ℝ P.Vec]

/-- **Smooth functions on open parts of manifolds with walls extend** near every point. -/
theorem FramedFamily.isSmoothOn_of_isOpen {j : ℕ} {W : FramedFamily (P.prod (cube j))}
    (hW : ∀ w ∈ W.space, ∃ m φ κ, W.IsChartAt (overCube P j) w m φ κ)
    {O : Set (P.prod (cube j)).Point} (hO : IsOpen O) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : (P.prod (cube j)).Points W.dim → F}
    (hf : ContDiffOn ℝ ∞ (fun v => f ((P.prod (cube j)).ofVec v))
      ((P.prod (cube j)).ofVec ⁻¹' {w ∈ W.space | w.2 ∈ O})) :
    (P.prod (cube j)).IsSmoothOn f {w ∈ W.space | w.2 ∈ O} := by
  rintro w ⟨hw, hwO⟩
  have hO' : IsOpen ((P.prod (cube j)).retract ⁻¹' O) :=
    hO.preimage (P.prod (cube j)).continuous_retract
  -- a function of the parameters that is one near the parameter of `w` and zero outside `O`
  obtain ⟨ε, hε, hεO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO'.mem_nhds
    (mem_preimage.2 (((P.prod (cube j)).retract_vec w.2).symm ▸ hwO)))
  let χ : ContDiffBump ((P.prod (cube j)).vec w.2) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hb {z : (P.prod (cube j)).Points W.dim} (hz : z ∈ W.space) : z.2 ∈ overCube P j :=
    have ⟨_, _, _, h⟩ := hW z hz
    (h.mem_space.self_of_nhds.1 hz).1
  have h : (P.prod (cube j)).IsSmoothOn (fun z => χ ((P.prod (cube j)).vec z.2) • f z)
      {z ∈ W.space | z.2 ∈ overCube P j} := by
    refine isSmoothOn hW Subset.rfl (r := id) (P.prod (cube j)).contDiff_vec_retract
      (fun _ h => h) (fun _ _ => rfl) fun v hv => ?_
    have hr : ContDiff ℝ ∞ fun v : (Fin W.dim → ℝ) × (P.prod (cube j)).Vec =>
        (P.prod (cube j)).vec ((P.prod (cube j)).retract v.2) :=
      (P.prod (cube j)).contDiff_vec_retract.comp contDiff_snd
    by_cases hvO : (P.prod (cube j)).retract v.2 ∈ O
    · refine ((χ.contDiff.comp hr).contDiffAt.contDiffWithinAt).smul
        ((hf v ⟨hv.1, hvO⟩).mono_of_mem_nhdsWithin ?_)
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds ((hO'.preimage continuous_snd).mem_nhds hvO)] with z hz hz'
        using ⟨hz.1, hz'⟩
    · have h0 : (P.prod (cube j)).vec ((P.prod (cube j)).retract v.2) ∉ tsupport χ := fun h => by
        have := hεO (χ.tsupport_eq ▸ h)
        rw [mem_preimage, (P.prod (cube j)).retract_vec] at this
        exact hvO this
      have h1 := hr.continuous.continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.1 h0)
      refine (contDiffAt_const (c := (0 : F))).contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds h1] with z hz
        exact (congrArg (· • _) hz).trans (zero_smul ℝ _)
      · exact (congrArg (· • _) h1.self_of_nhds).trans (zero_smul ℝ _)
  obtain ⟨g, hg, hfg⟩ := h w ⟨hw, hb hw⟩
  have hW' : {z ∈ W.space | z.2 ∈ O} ⊆ {z ∈ W.space | z.2 ∈ overCube P j} :=
    fun z hz => ⟨hz.1, hb hz.1⟩
  refine ⟨g, hg, ?_⟩
  filter_upwards [hfg.filter_mono (nhdsWithin_mono w hW'),
    mem_nhdsWithin_of_mem_nhds (((P.prod (cube j)).continuous_vec.comp'
      continuous_snd).continuousAt.eventually χ.eventuallyEq_one)] with z hz hz'
  rw [← hz]
  exact ((congrArg (· • f z) hz').trans (one_smul ℝ _)).symm

/-- Over the stratum `j` the space is the family `V` over the cube: the map `p` gives its points,
its walls and its smooth maps. -/
structure SmoothSpace.IsGivenBy {n : ℕ} (X : SmoothSpace P n) (j : Fin (n + 1))
    (V : WalledFamily (P.prod (cube j))) (p : (P.prod (cube j)).Points V.dim → Place) : Prop where
  bijOn : ∀ b : overCube P j, b.1 ∈ overStratum P j → BijOn (fun u => p (u, b.1))
    {u | (u, b.1) ∈ V.space} {y | (overSimplex j b, y) ∈ X.space}
  mem_wall_iff : ∀ b : overCube P j, b.1 ∈ overStratum P j → ∀ u, (u, b.1) ∈ V.space →
    ((overSimplex j b, p (u, b.1)) ∈ X.wall ↔ (u, b.1) ∈ V.wall)
  mem_smooth_iff : ∀ (k : ℕ) (c : Plot P j k), (∀ v ∈ c.domain, (c.base v).1 ∈ overStratum P j) →
    (c ∈ X.smooth j k ↔ ∀ v ∈ c.domain, ∃ F : (Fin k → ℝ) → Fin V.dim → ℝ, ∃ U ∈ 𝓝[c.domain] v,
      ContDiffOn ℝ ∞ F U ∧ ∀ w ∈ U, (F w, (c.base w).1) ∈ V.space ∧
        p (F w, (c.base w).1) = c.place w)

namespace SmoothSpace.IsGivenBy

variable {n : ℕ} {X : SmoothSpace P n} {j : Fin (n + 1)} {V : WalledFamily (P.prod (cube j))}
  {p : (P.prod (cube j)).Points V.dim → Place}

omit [FiniteDimensional ℝ P.Vec] in
/-- Smooth maps to the space are smooth maps to the family. -/
theorem contDiffOn (h : X.IsGivenBy j V p) {k : ℕ} {c : Plot P j k} (hc : c ∈ X.smooth j k)
    (hcB : ∀ v ∈ c.domain, (c.base v).1 ∈ overStratum P j) {t : (Fin k → ℝ) → Fin V.dim → ℝ}
    (ht : ∀ v ∈ c.domain, (t v, (c.base v).1) ∈ V.space ∧ p (t v, (c.base v).1) = c.place v) :
    ContDiffOn ℝ ∞ t c.domain := fun v hv => by
  obtain ⟨F, U, hU, hF, H⟩ := (h.mem_smooth_iff k c hcB).1 hc v hv
  have e {w} (hw : w ∈ U) (hw' : w ∈ c.domain) : t w = F w :=
    (h.bijOn _ (hcB w hw')).injOn (ht w hw').1 (H w hw).1 ((ht w hw').2.trans (H w hw).2.symm)
  refine ((hF v (mem_of_mem_nhdsWithin hv hU)).mono_of_mem_nhdsWithin hU).congr_of_eventuallyEq
    ?_ (e (mem_of_mem_nhdsWithin hv hU) hv)
  filter_upwards [hU, self_mem_nhdsWithin] with w hw hw' using e hw hw'

omit [FiniteDimensional ℝ P.Vec] in
/-- Maps to the fibre of the space over `b` are maps to the fibre of the family. -/
theorem exists_maps (h : X.IsGivenBy j V p) (hV : V.IsManifold (overCube P j)) {b : overCube P j}
    (hb : b.1 ∈ overStratum P j) {D : Set (P.prod (cube j)).Point} {τ : P.Places n → Place}
    (hτ : ∀ b' : overCube P j, b'.1 ∈ D → b'.1 ∈ overStratum P j ∧
      BijOn (fun y => τ (overSimplex j b', y)) {y | (overSimplex j b', y) ∈ X.space}
          {y | (overSimplex j b, y) ∈ X.space} ∧
        ∀ y, (overSimplex j b', y) ∈ X.space →
          ((overSimplex j b, τ (overSimplex j b', y)) ∈ X.wall ↔
            (overSimplex j b', y) ∈ X.wall)) :
    ∃ t s : (P.prod (cube j)).Points V.dim → Fin V.dim → ℝ,
      (∀ w ∈ V.space, w.2 ∈ D → (t w, b.1) ∈ V.space ∧ s (t w, w.2) = w.1 ∧
        ((t w, b.1) ∈ V.wall ↔ w ∈ V.wall)) ∧
      (∀ w : (P.prod (cube j)).Points V.dim, (w.1, b.1) ∈ V.space → w.2 ∈ D → w.2 ∈ overCube P j →
        (s w, w.2) ∈ V.space ∧ t (s w, w.2) = w.1) ∧
      ∀ w ∈ V.space, w.2 ∈ D → ∀ h : w.2 ∈ overCube P j,
        p (t w, b) = τ (overSimplex j ⟨w.2, h⟩, p w) := by
  have hp := h.bijOn
  have h1 : ∀ w ∈ V.space, w.2 ∈ D → ∃ u, (u, b.1) ∈ V.space ∧ ∀ h : w.2 ∈ overCube P j,
      p (u, b.1) = τ (overSimplex j ⟨w.2, h⟩, p w) := fun w hwV hwD => by
    obtain ⟨hB, hbij, -⟩ := hτ ⟨w.2, hV.mem_base hwV⟩ hwD
    obtain ⟨u, hu, e⟩ := (hp b hb).surjOn (hbij.mapsTo ((hp _ hB).mapsTo hwV))
    exact ⟨u, hu, fun _ => e⟩
  have h2 : ∀ w : (P.prod (cube j)).Points V.dim, (w.1, b.1) ∈ V.space → w.2 ∈ D →
      w.2 ∈ overCube P j → ∃ u, (u, w.2) ∈ V.space ∧ ∀ h : w.2 ∈ overCube P j,
        τ (overSimplex j ⟨w.2, h⟩, p (u, w.2)) = p (w.1, b.1) := fun w hwV hwD hC => by
    obtain ⟨hB, hbij, -⟩ := hτ ⟨w.2, hC⟩ hwD
    obtain ⟨y, hy, e⟩ := hbij.surjOn ((hp b hb).mapsTo hwV)
    obtain ⟨u, hu, rfl⟩ := (hp _ hB).surjOn hy
    exact ⟨u, hu, fun _ => e⟩
  choose! t ht ht' using h1
  choose! s hs hs' using h2
  refine ⟨t, s, fun w hwV hwD => ?_, fun w hwV hwD hC => ?_, ht'⟩
  · have hC := hV.mem_base hwV
    obtain ⟨hB, hbij, hw⟩ := hτ ⟨w.2, hC⟩ hwD
    have h3 := ht w hwV hwD
    have h4 := hs (t w, w.2) h3 hwD hC
    have h5 := (hp ⟨w.2, hC⟩ hB).mapsTo hwV
    refine ⟨h3, (hp _ hB).injOn h4 hwV (hbij.injOn ((hp _ hB).mapsTo h4) h5
      ((hs' (t w, w.2) h3 hwD hC hC).trans (ht' w hwV hwD hC))), ?_⟩
    refine (h.mem_wall_iff b hb _ h3).symm.trans (Iff.trans ?_
      ((hw _ h5).trans (h.mem_wall_iff ⟨w.2, hC⟩ hB _ hwV)))
    exact Eq.to_iff (congrArg (fun y => (overSimplex j b, y) ∈ X.wall) (ht' w hwV hwD hC))
  · have h3 := hs w hwV hwD hC
    exact ⟨h3, (hp b hb).injOn (ht _ h3 hwD) hwV ((ht' _ h3 hwD hC).trans (hs' w hwV hwD hC hC))⟩

/-- **A family is a fibre bundle over a stratum** if it is there a space that is one. -/
theorem isFibreBundle (h : X.IsGivenBy j V p) (hV : V.IsManifold (overCube P j))
    (hX : X.IsFibreBundle j) : (V.withFrame 0).IsFibreBundle (overStratum P j) := by
  intro b hb
  have hBC : overStratum P j ⊆ overCube P j := fun b hb k => Ioc_subset_Icc_self (hb k)
  obtain ⟨V', hV', τ, hτ, hτs⟩ := hX ⟨b, hBC hb⟩ hb
  obtain ⟨O, hO, hOV⟩ := (mem_nhds_subtype _ _ _).1 hV'
  -- the open set of parameters
  set D := interior O ∩ {b | ∀ k, 0 < b.2 k}
  have hDo : _root_.IsOpen D := isOpen_interior.inter (by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt continuous_const ((continuous_apply k).comp' continuous_snd))
  have hDB {b'} (h : b' ∈ D) (h' : b' ∈ overCube P j) : b' ∈ overStratum P j :=
    fun k => ⟨h.2 k, (h' k).2⟩
  have hDV (b' : overCube P j) (h : b'.1 ∈ D) : b' ∈ V' :=
    hOV (mem_preimage.2 (interior_subset h.1))
  obtain ⟨t, s, ht, hs, hts⟩ := h.exists_maps hV (b := ⟨b, hBC hb⟩) hb fun b' hb' =>
    ⟨hDB hb' b'.2, hτ b' (hDV b' hb') (hDB hb' b'.2)⟩
  refine ⟨D, ?_, t, s, ?_, ?_, fun w hwV hwD => ht w hwV hwD.1,
    fun w hwV hwD => hs w hwV hwD.1 (hBC hwD.2)⟩
  · exact hDo.mem_nhds ⟨mem_interior_iff_mem_nhds.2 hO, fun k => (hb k).1⟩
  · refine (FramedFamily.isSmoothOn_of_isOpen (W := V.withFrame 0) hV.exists_isChartAt hDo
      ?_).mono fun w hw => ⟨hw.1, hw.2.1⟩
    obtain ⟨k, e, c, hd, hc⟩ := exists_plot (S := {w ∈ V.space | w.2 ∈ D})
      (fun w hw => hV.mem_base hw.1) p
    have hd' {v} (hv : v ∈ c.domain) : (P.prod (cube j)).ofVec (e v) ∈ {w ∈ V.space | w.2 ∈ D} :=
      (congrArg (v ∈ ·) hd).mp hv
    have hcD {v} (hv : v ∈ c.domain) : (c.base v).1 ∈ D := (hc v hv).1 ▸ (hd' hv).2
    have hcB : ∀ v ∈ c.domain, (c.base v).1 ∈ overStratum P j :=
      fun v hv => hDB (hcD hv) (c.base v).2
    have hcX : c ∈ X.smooth j k := (h.mem_smooth_iff k c hcB).2 fun v hv => ⟨fun v => (e v).1,
      c.domain, self_mem_nhdsWithin, (contDiff_fst.comp e.contDiff).contDiffOn, fun w hw => by
        rw [show ((e w).1, (c.base w).1) = (P.prod (cube j)).ofVec (e w) from
          Prod.ext rfl (hc w hw).1]
        exact ⟨(hd' hw).1, (hc w hw).2.symm⟩⟩
    have hcX' := (hτs k c fun v hv => ⟨hDV _ (hcD hv), hcB v hv, X.mem_space j k c hcX v hv⟩).1 hcX
    refine e.contDiffOn_comp_iff.1 ((h.contDiffOn hcX' (fun v hv => hb) fun v hv =>
      ⟨(ht _ (hd' hv).1 (hd' hv).2).1, ?_⟩).mono hd.ge)
    refine (hts _ (hd' hv).1 (hd' hv).2 (hV.mem_base (hd' hv).1)).trans ?_
    exact congrArg₂ (fun x y => τ (overSimplex j x, y)) (Subtype.ext (hc v hv).1.symm)
      (hc v hv).2.symm
  · let V₁ : WalledFamily (P.prod (cube j)) := (V.pull fun _ => b).inter {w | w.2 ∈ overCube P j}
    have hV₁ : V₁.IsManifold (overCube P j) := by
      have := (hV.pull (Q' := P.prod (cube j)) (g := fun _ => b) contDiff_const).over (overCube P j)
      rwa [(inter_eq_right (s := (fun _ => b) ⁻¹' overCube P j)).2 fun _ _ => hBC hb] at this
    refine (FramedFamily.isSmoothOn_of_isOpen (W := V₁.withFrame 0)
      hV₁.exists_isChartAt hDo ?_).mono fun w hw => ⟨⟨hw.1, hBC hw.2.2⟩, hw.2.1⟩
    obtain ⟨k, e, c, hd, hc⟩ := exists_plot (N := V.dim)
      (S := {w | ((w.1, b) ∈ V.space ∧ w.2 ∈ overCube P j) ∧ w.2 ∈ D})
        (fun w hw => hw.1.2) fun w => p (s w, w.2)
    have hd' {v} (hv : v ∈ c.domain) : (P.prod (cube j)).ofVec (e v) ∈
        {w | ((w.1, b) ∈ V.space ∧ w.2 ∈ overCube P j) ∧ w.2 ∈ D} :=
      (congrArg (v ∈ ·) hd).mp hv
    have hcD {v} (hv : v ∈ c.domain) : (c.base v).1 ∈ D := (hc v hv).1 ▸ (hd' hv).2
    have hcB : ∀ v ∈ c.domain, (c.base v).1 ∈ overStratum P j :=
      fun v hv => hDB (hcD hv) (c.base v).2
    have hsv {v} (hv : v ∈ c.domain) := hs _ (hd' hv).1.1 (hd' hv).2 (hd' hv).1.2
    have hcs : ∀ v ∈ c.domain, (s ((P.prod (cube j)).ofVec (e v)), (c.base v).1) ∈ V.space ∧
        p (s ((P.prod (cube j)).ofVec (e v)), (c.base v).1) = c.place v := fun v hv => by
      rw [(hc v hv).1]
      exact ⟨(hsv hv).1, (hc v hv).2.symm⟩
    have hcX : c ∈ X.smooth j k := by
      refine (hτs k c fun v hv => ⟨hDV _ (hcD hv), hcB v hv, ?_⟩).2 ?_
      · have := (h.bijOn _ (hcB v hv)).mapsTo (hcs v hv).1
        exact (congrArg (fun y => (overSimplex j (c.base v), y) ∈ X.space) (hcs v hv).2).mp this
      · refine (h.mem_smooth_iff k _ fun v hv => hb).2 fun v hv => ⟨fun v => (e v).1, c.domain,
          self_mem_nhdsWithin, (contDiff_fst.comp e.contDiff).contDiffOn, fun w hw =>
            ⟨(hd' hw).1.1, ?_⟩⟩
        refine Eq.trans ?_ ((hts _ (hsv hw).1 (hd' hw).2 (hd' hw).1.2).trans ?_)
        · exact congrArg (fun u => p (u, b)) (hsv hw).2.symm
        · exact congrArg₂ (fun x y => τ (overSimplex j x, y)) (Subtype.ext (hc w hw).1.symm)
            (hc w hw).2.symm
    exact e.contDiffOn_comp_iff.1 ((h.contDiffOn hcX hcB hcs).mono hd.ge)

end SmoothSpace.IsGivenBy

end HigherFusion

end
