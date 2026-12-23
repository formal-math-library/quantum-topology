import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Folds
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.LinkCharts
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Links
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient

/-!
# Folds are constructible

A framed map that is a fold at every point over the walls is a fibre bundle over the walls and over
their complement.  In the coordinates of a fold the fibres are a product near every point, and in
coordinates of the target the walls and their complement contract to their points, so that proper
families over them are fibre bundles.

## Main results

* `HigherFusion.FramedFamily.isConstructibleMap_of_isFoldAt`
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.FramedFamily

open ParameterSpace (cube)

variable {Q Q' : ParameterSpace} {W V : FramedFamily Q} {W' : FramedFamily Q'}
  {ρ : Q.Point → Q'.Point} {B C : Set Q.Point} {B' C' : Set Q'.Point} {m m' : Set ℝ × Set ℝ}

/-- Coordinates pull back along smooth maps of the parameters. -/
theorem IsCoordinatesAt.pull {φ : (Fin W'.dim → ℝ) × Q'.Vec → Fin 3 → ℝ}
    {κ : (Fin 3 → ℝ) × Q'.Vec → Fin W'.dim → ℝ} {w : Q.Points W'.dim}
    (h : W'.IsCoordinatesAt C' (w.1, ρ w.2) m φ κ) (hρ : ParameterSpace.IsSmooth ρ)
    (hρC : MapsTo ρ C C') :
    (W'.pull ρ).IsCoordinatesAt C w m (fun v => φ (v.1, Q'.vec (ρ (Q.retract v.2))))
      fun v => κ (v.1, Q'.vec (ρ (Q.retract v.2))) := by
  have hc : Continuous fun y : Q.Points W'.dim => (y.1, ρ y.2) :=
    continuous_fst.prodMk (hρ.continuous.comp' continuous_snd)
  have hG := hρ.contDiff_prodMk W'.dim
  have hG' := hρ.contDiff_prodMk 3
  have ht := hG.continuous.tendsto (Q.toVec w)
  have ht' := hG'.continuous.tendsto
    (φ ((Q.toVec w).1, Q'.vec (ρ (Q.retract (Q.toVec w).2))), Q.vec w.2)
  simp only [ParameterSpace.toVec, Q.retract_vec] at ht ht'
  refine ⟨h.mem_wallModels, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [ParameterSpace.toVec, Q.retract_vec]
  · filter_upwards [ht.eventually h.contDiffAt] with v hv
    exact ContDiffAt.comp (g := φ) v hv hG.contDiffAt
  · filter_upwards [ht'.eventually h.contDiffAt_symm] with v hv
    exact ContDiffAt.comp (g := κ) v hv hG'.contDiffAt
  · exact ht'.eventually h.left_inv
  · exact h.height
  · exact ((hc.tendsto w).eventually h.mem_space).mono fun z hz hzC => hz (hρC hzC)
  · exact ((hc.tendsto w).eventually h.mem_wall).mono fun z hz hzC => hz (hρC hzC)

/-- A part `T` of a family of manifolds over `C` that is given in coordinates by a convex set of
heights has smooth contractions to its points. -/
theorem IsCoordinatesAt.exists_contraction [FiniteDimensional ℝ Q.Vec] {b : Q.Points V.dim}
    {φ : (Fin V.dim → ℝ) × Q.Vec → Fin 3 → ℝ} {κ : (Fin 3 → ℝ) × Q.Vec → Fin V.dim → ℝ}
    (h : V.IsCoordinatesAt C b m φ κ) (hC : ∀ᶠ q in 𝓝[C] b.2, ∀ t ∈ Icc (0 : ℝ) 1,
      Q.retract (Q.vec q + t • (Q.vec b.2 - Q.vec q)) ∈ C)
    {T : Set (Q.Points V.dim)} (hT : ∀ z ∈ T, z ∈ V.space ∧ z.2 ∈ C) (hb : b ∈ T) {s : Set ℝ}
    (hs : Convex ℝ s) (hsm : s ⊆ m.1)
    (hTs : ∀ᶠ z in 𝓝 b, z.2 ∈ C → z ∈ V.space → (z ∈ T ↔ φ (Q.toVec z) 2 ∈ s)) :
    ∃ O ∈ 𝓝 b, ∃ r : ((Fin V.dim → ℝ) × Q.Vec) × ℝ → Q.Points V.dim,
      ContDiff ℝ ∞ (fun v => Q.toVec (r v)) ∧
        ∀ z ∈ O ∩ T, r (Q.toVec z, 0) = z ∧ r (Q.toVec z, 1) = b ∧ ∀ t, r (Q.toVec z, t) ∈ T := by
  obtain ⟨Φ, hΦ, hΦφ⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt h.contDiffAt
  obtain ⟨K, hK, hKκ⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt h.contDiffAt_symm
  have hbC := (hT b hb).2
  have hκb := h.symm_apply (hT b hb).1 hbC
  -- the straight lines in the coordinates
  let q : ((Fin V.dim → ℝ) × Q.Vec) × ℝ → Q.Point := fun v =>
    Q.retract (v.1.2 + v.2 • (Q.vec b.2 - v.1.2))
  let a : ((Fin V.dim → ℝ) × Q.Vec) × ℝ → Fin 3 → ℝ := fun v =>
    Φ v.1 + v.2 • (φ (Q.toVec b) - Φ v.1)
  have hq : ContDiff ℝ ∞ fun v => Q.vec (q v) := Q.contDiff_vec_retract.comp (by fun_prop)
  have hqc : Continuous q := Q.continuous_retract.comp (by fun_prop)
  have ha : ContDiff ℝ ∞ a := by fun_prop
  -- near `b` they are near `b`
  have hnear : ∀ᶠ z in 𝓝 b, ∀ t ∈ Icc (0 : ℝ) 1,
      K (a (Q.toVec z, t), Q.vec (q (Q.toVec z, t))) =
        κ (a (Q.toVec z, t), Q.vec (q (Q.toVec z, t))) ∧
      (q (Q.toVec z, t) ∈ C → a (Q.toVec z, t) 2 ∈ s →
        (κ (a (Q.toVec z, t), Q.vec (q (Q.toVec z, t))), q (Q.toVec z, t)) ∈ T) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have h1 : Tendsto (fun z : Q.Points V.dim × ℝ => (a (Q.toVec z.1, z.2), q (Q.toVec z.1, z.2)))
        (𝓝 (b, t)) (𝓝 (φ (Q.toVec b), b.2)) := by
      have hc : Continuous fun z : Q.Points V.dim × ℝ => (Q.toVec z.1, z.2) :=
        (ParameterSpace.continuous_toVec.comp continuous_fst).prodMk continuous_snd
      refine Continuous.tendsto' ((ha.continuous.comp hc).prodMk (hqc.comp hc)) _ _ (Prod.ext ?_ ?_)
      · simp [a, hΦφ.self_of_nhds]
      · simp [q, ParameterSpace.toVec, Q.retract_vec]
    have h2 : Tendsto (fun y : (Fin 3 → ℝ) × Q.Point => (y.1, Q.vec y.2))
        (𝓝 (φ (Q.toVec b), b.2)) (𝓝 (φ (Q.toVec b), Q.vec b.2)) :=
      (continuous_fst.prodMk (Q.continuous_vec.comp continuous_snd)).tendsto _
    have h3 : Tendsto (fun y : (Fin 3 → ℝ) × Q.Point => ((κ (y.1, Q.vec y.2), y.2) :
        Q.Points V.dim)) (𝓝 (φ (Q.toVec b), b.2)) (𝓝 b) := by
      have h3 := h.contDiffAt_symm.self_of_nhds.continuousAt.tendsto.comp h2
      rw [hκb] at h3
      exact h3.prodMk_nhds (continuous_snd.tendsto _)
    have h4 : ∀ᶠ y : (Fin 3 → ℝ) × Q.Point in 𝓝 (φ (Q.toVec b), b.2), y.2 ∈ C → y.1 2 ∈ s →
        (κ (y.1, Q.vec y.2), y.2) ∈ T := by
      filter_upwards [h2.eventually h.left_inv, h3.eventually h.mem_space, h3.eventually hTs] with
        y h4 h5 h6 hyC hys
      have h4 : φ (Q.toVec (κ (y.1, Q.vec y.2), y.2)) = y.1 := h4
      rw [h4] at h5 h6
      exact (h6 hyC ((h5 hyC).2 ⟨hsm hys, rfl⟩)).2 hys
    exact h1.eventually ((h2.eventually hKκ).and h4)
  obtain ⟨O, hO, hOC⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hC
  refine ⟨_, hnear.and ((h.mem_space.and hTs).and
    ((ParameterSpace.continuous_toVec.tendsto b |>.eventually hΦφ).and
      (continuous_snd.tendsto b |>.eventually hO))),
    fun v => (K (a (v.1, Real.smoothTransition v.2), Q.vec (q (v.1, Real.smoothTransition v.2))),
      q (v.1, Real.smoothTransition v.2)), ?_, ?_⟩
  · have hs : ContDiff ℝ ∞ fun v : ((Fin V.dim → ℝ) × Q.Vec) × ℝ =>
      (v.1, Real.smoothTransition v.2) :=
        contDiff_fst.prodMk (Real.smoothTransition.contDiff.comp contDiff_snd)
    exact (hK.comp ((ha.comp hs).prodMk (hq.comp hs))).prodMk (hq.comp hs)
  rintro z ⟨⟨h1, ⟨h2, h3⟩, h4, h5⟩, hz⟩
  obtain ⟨hzV, hzC⟩ := hT z hz
  have hqz : q (Q.toVec z, 0) = z.2 := by simp [q, ParameterSpace.toVec, Q.retract_vec]
  have haz : a (Q.toVec z, 0) = φ (Q.toVec z) := by simpa [a] using h4
  have hqz' : q (Q.toVec z, 1) = b.2 := by simp [q, Q.retract_vec]
  have haz' : a (Q.toVec z, 1) = φ (Q.toVec b) := by simp [a]
  refine ⟨?_, ?_, fun t => ?_⟩
  · have h6 := (h1 0 ⟨le_rfl, zero_le_one⟩).1
    rw [hqz, haz, ((h2 hzC).1 hzV).2] at h6
    simp only [Real.smoothTransition.zero, hqz, haz, h6]
  · have h6 := (h1 1 ⟨zero_le_one, le_rfl⟩).1
    rw [hqz', haz', hκb] at h6
    simp only [Real.smoothTransition.one, hqz', haz', h6]
  · have ht : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
    obtain ⟨h6, h7⟩ := h1 _ ht
    simp only [h6]
    have h4 : Φ (Q.toVec z) = φ (Q.toVec z) := h4
    exact h7 (hOC ⟨h5, hzC⟩ _ ht) (hs.add_smul_sub_mem (h4 ▸ (h3 hzC hzV).1 hz)
      ((hTs.self_of_nhds hbC (hT b hb).1).1 hb) ht)

/-- Let a map keep the first two coordinates near a point.  Then its fibres are products there, if
the difference of the third coordinates of a point and of its image decides which points of the
manifold lie in the fibres and which of these on the walls. -/
theorem exists_isProductAt_fibres {f : Q.Points W.dim → Fin V.dim → ℝ}
    (hf : ∀ z ∈ W.space, z.2 ∈ C → (f z, z.2) ∈ V.space)
    (hfc : ContinuousOn f {z ∈ W.space | z.2 ∈ C}) {w : ((cube V.dim).prod Q).Points W.dim}
    (hw : w ∈ (W.fibres f).space) {A : Set ((cube V.dim).prod Q).Point}
    (hA : ∀ y ∈ A, y ∈ V.space ∧ y.2 ∈ C) (hwA : w.2 ∈ A)
    {φ : (Fin W.dim → ℝ) × Q.Vec → Fin 3 → ℝ} {κ : (Fin 3 → ℝ) × Q.Vec → Fin W.dim → ℝ}
    (h : W.IsCoordinatesAt C (w.1, w.2.2) m φ κ)
    {φ' : (Fin V.dim → ℝ) × Q.Vec → Fin 3 → ℝ} {κ' : (Fin 3 → ℝ) × Q.Vec → Fin V.dim → ℝ}
    (h' : V.IsCoordinatesAt C w.2 m' φ' κ') (h0 : ∀ᶠ z in 𝓝 (w.1, w.2.2), z ∈ W.space → z.2 ∈ C →
      φ (Q.toVec z) 0 = φ' (Q.toVec (f z, z.2)) 0 ∧ φ (Q.toVec z) 1 = φ' (Q.toVec (f z, z.2)) 1)
    {s s' : Set ℝ} (hs : s ∈ ({univ, Ici 0, Iic 0, {0}} : Set (Set ℝ))) (hs' : s' ⊆ {0})
    (h1 : ∀ᶠ z in 𝓝 w, z.2 ∈ A → φ (Q.toVec (z.1, z.2.2)) 2 - φ' (Q.toVec z.2) 2 ∈ s →
      φ (Q.toVec (z.1, z.2.2)) 2 ∈ m.1)
    (h2 : ∀ᶠ z in 𝓝 w, z.2 ∈ A → (z.1, z.2.2) ∈ W.space →
      (φ (Q.toVec (z.1, z.2.2)) 2 - φ' (Q.toVec z.2) 2 ∈ s ↔
        φ' (Q.toVec (f (z.1, z.2.2), z.2.2)) 2 = φ' (Q.toVec z.2) 2))
    (h3 : ∀ᶠ z in 𝓝 w, z.2 ∈ A → (z.1, z.2.2) ∈ W.space →
      ((z.1, z.2.2) ∈ W.wall ↔ φ (Q.toVec (z.1, z.2.2)) 2 - φ' (Q.toVec z.2) 2 ∈ s')) :
    ∃ s s' φ κ, LineFamily.IsProductAt ((W.fibres f).vectors A) ((W.fibres f).wallVectors A)
      (((cube V.dim).prod Q).vec '' A) (.id ℝ ℝ) (((cube V.dim).prod Q).toVec w) s s' φ κ := by
  obtain ⟨hwW, hfw⟩ := hw
  have hwC := (hA _ hwA).2
  let p : (Fin W.dim → ℝ) × (Fin V.dim → ℝ) × Q.Vec → ℝ := fun v => φ (v.1, v.2.2) 2 - φ' v.2 2
  let u : ℝ × (Fin V.dim → ℝ) × Q.Vec → (Fin 3 → ℝ) × Q.Vec := fun y =>
    (φ' y.2 + y.1 • Pi.single 2 1, y.2.2)
  let v₀ := ((cube V.dim).prod Q).toVec w
  have hφw : φ' v₀.2 = φ (Q.toVec (w.1, w.2.2)) := by
    have h4 := h0.self_of_nhds hwW hwC
    rw [hfw] at h4
    funext k
    fin_cases k
    exacts [h4.1.symm, h4.2.symm, h'.height.trans h.height.symm]
  have hpw : p v₀ = 0 := sub_eq_zero.2 (congrFun hφw 2).symm
  have hp : ∀ᶠ v in 𝓝 v₀, ContDiffAt ℝ ∞ p v := by
    have h4 : Continuous fun v : (Fin W.dim → ℝ) × (Fin V.dim → ℝ) × Q.Vec => (v.1, v.2.2) := by
      fun_prop
    filter_upwards [(h4.tendsto v₀).eventually h.contDiffAt,
      (continuous_snd.tendsto v₀).eventually h'.contDiffAt] with v h5 h6
    exact (contDiffAt_pi.1 (ContDiffAt.comp v h5 (f := fun v => (v.1, v.2.2)) (by fun_prop)) 2).sub
      (contDiffAt_pi.1 (ContDiffAt.comp v h6 contDiffAt_snd) 2)
  have hu : ∀ᶠ y in 𝓝 (p v₀, v₀.2), ContDiffAt ℝ ∞ u y := by
    filter_upwards [(continuous_snd.tendsto (p v₀, v₀.2)).eventually h'.contDiffAt] with y h4
    exact ((ContDiffAt.comp y h4 contDiffAt_snd).add (by fun_prop)).prodMk (by fun_prop)
  have huw : u (p v₀, v₀.2) = (φ (Q.toVec (w.1, w.2.2)), Q.vec w.2.2) :=
    Prod.ext (by simp only [u, hpw, zero_smul, add_zero, hφw]) rfl
  have hut : Tendsto u (𝓝 (p v₀, v₀.2)) (𝓝 (φ (Q.toVec (w.1, w.2.2)), Q.vec w.2.2)) :=
    huw ▸ hu.self_of_nhds.continuousAt.tendsto
  have hπ : Tendsto (fun z : ((cube V.dim).prod Q).Points W.dim => ((z.1, z.2.2) : Q.Points W.dim))
      (𝓝 w) (𝓝 (w.1, w.2.2)) := Continuous.tendsto (by fun_prop) w
  refine ⟨s, s', p, κ ∘ u, isProductAt_vectors hs hs' hp ?_ ?_ ?_ ?_⟩
  · filter_upwards [hu, hut.eventually h.contDiffAt_symm] with y h4 h5
    exact ContDiffAt.comp y h5 h4
  · filter_upwards [hut.eventually h.left_inv] with y h4
    refine (congrArg (· 2 - φ' y.2 2) h4).trans ?_
    simp [u]
  · have h4 : ∀ᶠ z in 𝓝 w, φ (κ (u (p (((cube V.dim).prod Q).toVec z), Q.toVec z.2)), Q.vec z.2.2) =
        (u (p (((cube V.dim).prod Q).toVec z), Q.toVec z.2)).1 :=
      (hut.comp ((hp.self_of_nhds.continuousAt.tendsto.comp
        (ParameterSpace.continuous_toVec.tendsto w)).prodMk_nhds
          ((((cube V.dim).prod Q).continuous_vec.comp continuous_snd).tendsto w))).eventually
            h.left_inv
    have h5 : ∀ᶠ z in 𝓝 w, (z.1, z.2.2) ∈ W.space → z.2.2 ∈ C →
        κ' (φ' (Q.toVec (f (z.1, z.2.2), z.2.2)), Q.vec z.2.2) = f (z.1, z.2.2) := by
      have h6 := (hfc _ ⟨hwW, hwC⟩).tendsto.prodMk_nhds
        ((continuous_snd.tendsto (w.1, w.2.2)).mono_left nhdsWithin_le_nhds)
      rw [hfw] at h6
      exact (hπ.eventually (eventually_nhdsWithin_iff.1 (h6.eventually h'.mem_space))).mono
        fun z h7 hz hzC => ((h7 ⟨hz, hzC⟩ hzC).1 (hf _ hz hzC)).2
    have h6 : ∀ᶠ z in 𝓝 w, z.2 ∈ A → κ' (φ' (Q.toVec z.2), Q.vec z.2.2) = z.2.1 :=
      ((continuous_snd.tendsto w).eventually h'.mem_space).mono fun z h7 hz =>
        ((h7 (hA _ hz).2).1 (hA _ hz).1).2
    filter_upwards [h1, h2, h4, h5, h6, hπ.eventually h.mem_space, hπ.eventually h0] with
      z h1 h2 h4 h5 h6 h7 h8 hz
    have hzC := (hA _ hz).2
    have hu1 (k : Fin 3) : (u (p (((cube V.dim).prod Q).toVec z), Q.toVec z.2)).1 k =
        if k = 2 then φ (Q.toVec (z.1, z.2.2)) 2 else φ' (Q.toVec z.2) k := by
      change (φ' (Q.toVec z.2) + (φ (Q.toVec (z.1, z.2.2)) 2 - φ' (Q.toVec z.2) 2) •
        (Pi.single 2 1 : Fin 3 → ℝ)) k = _
      fin_cases k <;> simp
    refine ⟨fun ⟨h9, h10⟩ => ?_, fun ⟨h9, h10⟩ => ?_⟩
    · have h11 := h8 h9 hzC
      rw [h10] at h11
      refine ⟨(h2 hz h9).2 (by rw [h10]), ?_⟩
      refine (congrArg (fun y => κ (y, Q.vec z.2.2)) (funext fun k => ?_)).trans ((h7 hzC).1 h9).2
      refine (hu1 k).trans ?_
      fin_cases k
      exacts [h11.1.symm, h11.2.symm, rfl]
    · have h11 : φ (Q.toVec (z.1, z.2.2)) = _ :=
        (congrArg (fun x => φ (x, Q.vec z.2.2)) h10).symm.trans h4
      have h12 := (h7 hzC).2 ⟨h1 hz h9, (congrArg (fun y => κ (y, Q.vec z.2.2)) h11).trans h10⟩
      refine ⟨h12, (h5 h12 hzC).symm.trans (.trans ?_ (h6 hz))⟩
      refine congrArg (fun y => κ' (y, Q.vec z.2.2)) (funext fun k => ?_)
      fin_cases k
      exacts [(h8 h12 hzC).1.symm.trans ((congrFun h11 0).trans (hu1 0)),
        (h8 h12 hzC).2.symm.trans ((congrFun h11 1).trans (hu1 1)), (h2 hz h12).1 h9]
  · filter_upwards [h3] with z h3 hz hzW
    exact ⟨fun h => (h3 hz hzW.1).1 h.1, fun h => ⟨(h3 hz hzW.1).2 h, hzW.2⟩⟩

/-- The fibres of a framed map over a compact set are compact. -/
theorem IsFramedMap.isCompact_fibres {f : Q.Points W.dim → Fin W'.dim → ℝ}
    {F : Q.Points W.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ} (hf : W.IsFramedMap W' ρ C f F)
    {K : Set ((cube W'.dim).prod Q).Point} (hKc : IsCompact K)
    (hK : ∀ y ∈ K, (y.1, ρ y.2) ∈ W'.space ∧ y.2 ∈ C) :
    IsCompact {w ∈ (W.fibres f).space | w.2 ∈ K} := by
  refine (congrArg IsCompact (Set.ext fun w => ⟨?_, fun hw => ?_⟩)).mp
    ((hf.proper K hK hKc).image_of_continuousOn (f := fun x => (x.1, f x, x.2))
      (continuousOn_fst.prodMk ((hf.continuousOn_map.mono fun x hx =>
        ⟨hx.1, hx.2.1⟩).prodMk continuousOn_snd)))
  · rintro ⟨x, ⟨hx, -, hxK⟩, rfl⟩
    exact ⟨⟨hx, rfl⟩, hxK⟩
  · have hwK : (f (w.1, w.2.2), w.2.2) = w.2 := Prod.ext hw.1.2 rfl
    exact ⟨(w.1, w.2.2), ⟨hw.1.1, (hK _ hw.2).2, hwK ▸ hw.2⟩, Prod.ext rfl hwK⟩

/-- Near a point of the wall a manifold is a standard one with a wall. -/
theorem IsCoordinatesAt.eq_of_mem_wall {w : Q.Points W.dim}
    {φ : (Fin W.dim → ℝ) × Q.Vec → Fin 3 → ℝ} {κ : (Fin 3 → ℝ) × Q.Vec → Fin W.dim → ℝ}
    (h : W.IsCoordinatesAt C w m φ κ) (hw : w ∈ W.space) (hwC : w.2 ∈ C) (hwW : w ∈ W.wall) :
    0 ∈ m.1 ∧ m.2 = {0} := by
  have h1 := (h.mem_wall.self_of_nhds hwC hw).1 hwW
  rw [h.height] at h1
  rcases h.mem_wallModels with rfl | rfl | rfl | rfl | rfl
  exacts [h1.elim, ⟨trivial, rfl⟩, ⟨self_mem_Ici, rfl⟩, ⟨self_mem_Iic, rfl⟩, ⟨rfl, rfl⟩]

/-- **Framed maps that are folds at every point over the walls are constructible.** -/
theorem isConstructibleMap_of_isFoldAt [FiniteDimensional ℝ Q.Vec]
    {f : Q.Points W.dim → Fin W'.dim → ℝ}
    {F : Q.Points W.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ} (hW : W.IsManifold B)
    (hC : C ⊆ B) (hW' : W'.IsManifold B') (hC' : C' ⊆ B')
    (hCs : ∀ b ∈ C, ∀ᶠ b' in 𝓝[C] b, ∀ t ∈ Icc (0 : ℝ) 1,
      Q.retract (Q.vec b' + t • (Q.vec b - Q.vec b')) ∈ C)
    (hρ : ParameterSpace.IsSmooth ρ) (hρC : MapsTo ρ C C') (hf : W.IsFramedMap W' ρ C f F)
    (hfs : Q.IsSmoothOn f {w ∈ W.space | w.2 ∈ C})
    (h : ∀ w ∈ W.space, w.2 ∈ C → (f w, ρ w.2) ∈ W'.wall → W.IsFoldAt W' ρ C C' f w) :
    W.IsConstructibleMap W' ρ C f := by
  have hπ (w : ((cube W'.dim).prod Q).Points W.dim) :
      Tendsto (fun z : ((cube W'.dim).prod Q).Points W.dim => ((z.1, z.2.2) : Q.Points W.dim))
        (𝓝 w) (𝓝 (w.1, w.2.2)) := Continuous.tendsto (by fun_prop) w
  constructor
  · have hA : ∀ z ∈ {z : Q.Points W'.dim | (z.1, ρ z.2) ∈ W'.wall ∧ z.2 ∈ C},
      z ∈ (W'.pull ρ).space ∧ z.2 ∈ C := fun z hz => ⟨hW'.subset hz.1, hz.2⟩
    refine isFibreBundle_of_contraction (l := .id ℝ ℝ) (fun b hb => ?_) (fun w hw hwB => ?_)
      fun K hK hKc => hf.isCompact_fibres hKc fun y hy => hA y (hK hy)
    · obtain ⟨m', φ', κ', h'⟩ := hW'.exists_isCoordinatesAt hC' (hA b hb).1
      have h1 := h'.eq_of_mem_wall (hA b hb).1 (hρC hb.2) hb.1
      refine (h'.pull hρ hρC).exists_contraction (hCs _ hb.2) hA hb (convex_singleton 0)
        (singleton_subset_iff.2 h1.1) ?_
      exact (h1.2 ▸ (h'.pull hρ hρC).mem_wall).mono fun z hz hzC hzW =>
        (and_iff_left hzC).trans (hz hzC hzW)
    · obtain ⟨m', φ', κ', h'⟩ := hW'.exists_isCoordinatesAt hC' (hA _ hwB).1
      obtain ⟨m, φ, κ, e, hc, h0⟩ := h (w.1, w.2.2) hw.1 hwB.2 (hw.2 ▸ hwB.1) m' φ' κ' (hw.2 ▸ h')
      -- the heights over the wall
      have h4 := ((hc.mem_space.self_of_nhds hwB.2).1 hw.1).1
      have h5 := (h0.self_of_nhds hw.1 hwB.2).2.2
      rw [hw.2, h'.height, hc.height, sign_zero] at h5
      rw [hc.height] at h4
      obtain ⟨s, hs, hsS⟩ := exists_eventually_sign_mem_iff (t := 0)
        (S := {σ | σ ∈ SignType.sign '' m.1 ∧ e σ = 0}) ⟨mem_image_of_mem _ h4, by simp [← h5]⟩
      have hsφ := (hπ w).eventually ((((continuous_apply 2).tendsto _).comp
        (hc.contDiffAt.self_of_nhds.continuousAt.tendsto.comp
          (ParameterSpace.continuous_toVec.tendsto _))).eventually (hc.height.symm ▸ hsS))
      have h6 : ∀ᶠ z in 𝓝 w, z.2 ∈ {z | (z.1, ρ z.2) ∈ W'.wall ∧ z.2 ∈ C} →
          φ' (z.2.1, Q'.vec (ρ (Q.retract (Q.vec z.2.2)))) 2 = 0 := by
        have h1 := h'.eq_of_mem_wall (hA _ hwB).1 (hρC hwB.2) hwB.1
        refine ((continuous_snd.tendsto w).eventually (h'.pull hρ hρC).mem_wall).mono ?_
        exact fun z h7 hz => h1.2.subset ((h7 hz.2 (hA _ hz).1).1 hz.1)
      refine exists_isProductAt_fibres hf.mapsTo hf.continuousOn_map hw hA hwB hc
        (h'.pull hρ hρC) ?_ hs (s' := m.2) ?_ ?_ ?_ ?_
      · filter_upwards [h0] with z h1 h2 h3
        simp only [ParameterSpace.toVec, Q.retract_vec] at h1 ⊢
        exact ⟨(h1 h2 h3).1, (h1 h2 h3).2.1⟩
      · rcases hc.mem_wallModels with rfl | rfl | rfl | rfl | rfl
        exacts [empty_subset _, subset_rfl, subset_rfl, subset_rfl, subset_rfl]
      · filter_upwards [h6, hsφ] with z h7 h8 hz h9
        simp only [ParameterSpace.toVec] at h8 h9 ⊢
        rw [h7 hz, sub_zero] at h9
        obtain ⟨⟨t, ht, h10⟩, -⟩ := h8.2 h9
        exact (mem_wallModels_iff hc.mem_wallModels h10).1 ht
      · filter_upwards [h6, hsφ, (hπ w).eventually h0, (hπ w).eventually hc.mem_space] with
          z h7 h8 h9 h10 hz hzW
        have h11 := (h9 hzW hz.2).2.2
        simp only [ParameterSpace.toVec, Q.retract_vec] at h7 h8 h10 h11 ⊢
        rw [h7 hz, sub_zero]
        refine h8.symm.trans ((and_iff_right (mem_image_of_mem _ ((h10 hz.2).1 hzW).1)).trans ?_)
        exact h11 ▸ sign_eq_zero_iff
      · filter_upwards [h6, (hπ w).eventually hc.mem_wall] with z h7 h8 hz hzW
        have h9 := h8 hz.2 hzW
        simp only [ParameterSpace.toVec] at h9 ⊢
        rwa [h7 hz, sub_zero]
  · have hA : ∀ z ∈ {z : Q.Points W'.dim | (z.1, ρ z.2) ∈ W'.space \ W'.wall ∧ z.2 ∈ C},
      z ∈ (W'.pull ρ).space ∧ z.2 ∈ C := fun z hz => ⟨hz.1.1, hz.2⟩
    refine isFibreBundle_of_contraction (l := .id ℝ ℝ) (fun b hb => ?_) (fun w hw hwB => ?_)
      fun K hK hKc => hf.isCompact_fibres hKc fun y hy => hA y (hK hy)
    · obtain ⟨m', φ', κ', h'⟩ := hW'.exists_isCoordinatesAt hC' (hA b hb).1
      obtain rfl := h'.eq_of_notMem_wall (hA b hb).1 (hρC hb.2) hb.1.2
      refine (h'.pull hρ hρC).exists_contraction (hCs _ hb.2) hA hb convex_univ subset_rfl ?_
      exact (h'.pull hρ hρC).mem_wall.mono fun z hz hzC hzW =>
        iff_of_true ⟨⟨hzW, fun h => (hz hzC hzW).1 h⟩, hzC⟩ trivial
    · obtain ⟨m', φ', κ', h'⟩ := hW'.exists_isCoordinatesAt hC' (hA _ hwB).1
      obtain ⟨φ, κ, hc, h0⟩ := hf.exists_coordinates_eq hW hC hW'.subset hρ hρC hfs
        (w := ((w.1, w.2.2) : Q.Points W.dim)) hw.1 hwB.2 (hw.2 ▸ hwB.1.2) (hw.2 ▸ h')
      refine exists_isProductAt_fibres hf.mapsTo hf.continuousOn_map hw hA hwB hc
        (h'.pull hρ hρC) ?_ (s := {0}) (by simp) (empty_subset _) ?_ ?_ ?_
      · filter_upwards [h0] with z h1 h2 h3
        simp only [ParameterSpace.toVec, Q.retract_vec] at h1 ⊢
        exact ⟨congrFun (h1 h2 h3) 0, congrFun (h1 h2 h3) 1⟩
      · exact .of_forall fun z _ _ => mem_univ _
      · filter_upwards [(hπ w).eventually h0] with z h1 hz hzW
        simp only [ParameterSpace.toVec, Q.retract_vec] at h1 ⊢
        rw [mem_singleton_iff, sub_eq_zero, h1 hzW hz.2]
      · filter_upwards [(hπ w).eventually hc.mem_wall] with z h1 hz hzW
        exact h1 hz.2 hzW

end HigherFusion.FramedFamily

end
