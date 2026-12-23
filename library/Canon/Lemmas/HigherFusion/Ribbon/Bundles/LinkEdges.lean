import Canon.Lemmas.HigherFusion.Ribbon.Bundles.CleanLinks
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.RegionHeight
import Canon.Lemmas.HigherFusion.Ribbon.Links.FibreCharts
import Canon.Lemmas.HigherFusion.Ribbon.Regions.LinkMaps

/-!
# Link maps that are constructible bundles, at every point

The link maps of a family of bundles with regions as fibres are constructible bundles if and only if
they satisfy a condition at every point: near the point, the side of a wall on which the image lies
depends only on the side of a surface on which the point lies.  For a fibre bundle over a wall this
surface is the section through the point.

## Main results

* `HigherFusion.Region.isClean_of_isConstructibleMap`
* `HigherFusion.Region.SimplexBundle.hasConstructibleLinks_iff`
-/

open Filter Set Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (cube)

variable {P : ParameterSpace} {i j : ℕ} {D E : Region P} {U : Set (P.prod (cube j)).Space}
  {V : Set (P.prod (cube i)).Space} {f : (P.prod (cube j)).Space → Fin 3 → ℝ}
  {F : (P.prod (cube j)).Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}
  {x : (P.prod (cube j)).Space} {h : i ≤ j}

/-- Smooth functions of the position and the vector of the parameter are smooth. -/
theorem hasSmoothDeriv_of_contDiffAt {x : P.Space} {k : (Fin 3 → ℝ) × P.Vec → ℝ}
    (hk : ∀ᶠ v in 𝓝 (x.1, P.vec x.2), ContDiffAt ℝ ∞ k v) (X : Set P.Space) :
    HasSmoothDeriv X (fun y => k (y.1, P.vec y.2))
      ((fderiv ℝ k (x.1, P.vec x.2)).comp (.inl ℝ (Fin 3 → ℝ) P.Vec)) x := by
  have hv : Continuous fun y : P.Space => (y.1, P.vec y.2) :=
    continuous_fst.prodMk (P.continuous_vec.comp continuous_snd)
  refine ⟨⟨_, (hv.tendsto x).eventually hk, fun v hv => ?_⟩, ?_⟩
  · have h : ContDiffAt ℝ ∞ k (v.1, P.vec (P.retract v.2)) := hv.2
    exact (h.comp v (f := fun v : (Fin 3 → ℝ) × P.Vec => (v.1, P.vec (P.retract v.2)))
      (contDiff_fst.prodMk (P.contDiff_vec_retract.comp contDiff_snd)).contDiffAt).contDiffWithinAt
  · exact ((hk.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp x.1
      (f := fun z : Fin 3 → ℝ => (z, P.vec x.2)) (hasFDerivAt_prodMk_left _ _)).hasFDerivWithinAt

/-- Differences of smooth functions are smooth. -/
theorem HasSmoothDeriv.sub {x : P.Space} {X : Set P.Space} {k l : P.Space → ℝ}
    {k' l' : (Fin 3 → ℝ) →L[ℝ] ℝ} (hk : HasSmoothDeriv X k k' x) (hl : HasSmoothDeriv X l l' x) :
    HasSmoothDeriv X (fun y => k y - l y) (k' - l') x := by
  obtain ⟨⟨O, hO, hk⟩, hk'⟩ := hk
  obtain ⟨⟨O', hO', hl⟩, hl'⟩ := hl
  exact ⟨⟨_, inter_mem hO hO', (hk.mono fun v hv => ⟨hv.1, hv.2.1⟩).sub
    (hl.mono fun v hv => ⟨hv.1, hv.2.2⟩)⟩, hk'.sub hl'⟩

/-- Over a wall a link map that is a fibre bundle satisfies the condition at every point. -/
theorem isClean_of_isConstructibleMap (hD : D.IsBoundedManifold) (hE : E.IsBoundedManifold)
    (hU : IsOpenPart D U) (hV : IsOpenPart E V)
    (hf : IsFramedMap (resolved D {x | x.2.2 ∈ face i j})
      ((resolved E V).pull (Prod.map id (lower h))) (U ∩ {x | x.2.2 ∈ face i j}) f F)
    (hx : x ∈ U ∩ {x | x.2.2 ∈ face i j}) (hw : (f x, x.2.1) ∈ E.wall)
    (hc : ((unzipFamily D U).fibres f).IsFibreBundle {z |
      (z.1, Prod.map id (lower h) z.2) ∈ (unzipFamily E V).wall ∧
        z.2.1 = x.2.1 ∧ z.2.2 ∈ face i j ∧ ∀ k, z.2.2 k = 0 ↔ x.2.2 k = 0}) :
    IsClean {y ∈ U ∩ {x | x.2.2 ∈ face i j} | SameFace y.2 x.2} (D.pull Prod.fst).wall f (F x 0)
      x := by
  have hxD : (x.1, x.2.1) ∈ D.space := ((hU.eventually hx.1).self_of_nhds.1 hx.1).1
  obtain ⟨n, m, hm, hn, hnw, hXm⟩ := hD.exists_height hxD (hf.submersion x hx) fun hw =>
    (hf.cut x hx hw).2.2
  let X : Set ((Fin 3 → ℝ) × (Fin j → ℝ)) :=
    {y | (y.1, x.2.1, y.2) ∈ U ∧ y.2 ∈ face i j ∧ ∀ k, y.2 k = 0 ↔ x.2.2 k = 0}
  let B : Set (Fin j → ℝ) := {u | u ∈ face i j ∧ ∀ k, u k = 0 ↔ x.2.2 k = 0}
  let x' : (Fin 3 → ℝ) × (Fin j → ℝ) := (x.1, x.2.2)
  let f' : (Fin 3 → ℝ) × (Fin j → ℝ) → Fin 3 → ℝ := fun y => f (y.1, x.2.1, y.2)
  have hι : Continuous fun y : (Fin 3 → ℝ) × (Fin j → ℝ) => (y.1, x.2.1, y.2) := by fun_prop
  have hU' : ∀ᶠ y in 𝓝 x', (∀ k, y.2 k ∈ Icc 0 1) →
      ((y.1, x.2.1, y.2) ∈ U ↔ n ⬝ᵥ (y.1 - x'.1) ∈ m) := by
    filter_upwards [(hι.tendsto x').eventually (hU.eventually hx.1),
      (continuous_fst.tendsto x').eventually hXm] with y h1 h2 h3
    exact h1.trans ((and_iff_left h3).trans h2)
  have hX : ∀ᶠ y in 𝓝 x', y.2 ∈ B → (y ∈ X ↔ n ⬝ᵥ (y.1 - x'.1) ∈ m) :=
    hU'.mono fun y hy hyB => (and_iff_left hyB).trans (hy hyB.1.1)
  have hxX : x' ∈ X := ⟨hx.1, hx.2, fun _ => Iff.rfl⟩
  have hfS : ContDiffOn ℝ ∞ f' {y | (y.1, x.2.1, y.2) ∈ U ∩ {x | x.2.2 ∈ face i j}} := by
    have e (y : (Fin 3 → ℝ) × (Fin j → ℝ)) :
        (P.prod (cube j)).point (y.1, P.vec x.2.1, y.2) = (y.1, x.2.1, y.2) :=
      Prod.ext rfl (Prod.ext (P.retract_vec _) rfl)
    refine (hf.contDiffOn.comp (f := fun y : (Fin 3 → ℝ) × (Fin j → ℝ) => (y.1, P.vec x.2.1, y.2))
      (by fun_prop) fun y hy => ?_).congr fun y _ => congrArg f (e y).symm
    exact (congrArg (· ∈ U ∩ {x | x.2.2 ∈ face i j}) (e y)).mpr hy
  obtain ⟨κ, hκ⟩ := exists_isFibreChart (I := {k | x.2.2 k = 0}) hm hn hfS hxX (fun y hy => hy.2)
    (fun u hu => ⟨hu.1.1, fun k hk => (hu.2 k).2 hk⟩) (hU'.mono fun y hy h1 h2 h3 =>
      ⟨(hy h2).2 h1, h2, fun h => h3 _ (hx.2.2 h)⟩) hX ((hf.hasFDerivWithinAt x hx).mono
        fun z hz => ⟨((hU.eventually hz.1).self_of_nhds.1 hz.1).1, hz.2.1⟩)
  -- the wall under the point
  let β : (Fin 3 → ℝ) × (Fin j → ℝ) → ((cube 3).prod (P.prod (cube j))).Point :=
    fun c => (c.1, x.2.1, c.2)
  let Z : Set ((Fin 3 → ℝ) × (Fin j → ℝ)) :=
    {c | (c.1, x.2.1, lower h c.2) ∈ (unzipFamily E V).wall ∧ c.2 ∈ B}
  have hfE := hf.mapsTo x hx
  have hwE : (f x, x.2.1) ∈ E.family.wall := ⟨hfE.1, hw⟩
  have hZ : ∀ᶠ c in 𝓝 (f' x', x'.2), c ∈ Z ↔ c.2 ∈ B ∧ c.1 2 = f' x' 2 := by
    obtain ⟨m', -, hm'⟩ := hE.exists_shape hwE
    have h1 : Continuous fun c : (Fin 3 → ℝ) × (Fin j → ℝ) => (c.1, x.2.1, lower h c.2) := by
      refine continuous_fst.prodMk (continuous_const.prodMk (continuous_pi fun k => ?_))
      exact (continuous_apply _).comp continuous_snd
    filter_upwards [(h1.tendsto (f' x', x'.2)).eventually (hV.eventually hfE.2),
      (continuous_fst.tendsto (f' x', x'.2)).eventually hm'] with c h2 h3
    refine and_comm.trans (and_congr_right fun hc => ?_)
    refine Iff.trans ?_ h3.2
    exact ⟨fun h => h.1, fun h => ⟨h, h2.2 ⟨h.1, fun k => hc.1.1 _⟩⟩⟩
  have hb₀ : (f' x', x'.2) ∈ Z := ⟨⟨hwE, hfE.2⟩, hxX.2⟩
  obtain ⟨O, hO, τ, σ, hτs, hσs, hτ, hσ⟩ := hc (β (f' x', x'.2)) ⟨hb₀.1, rfl, hb₀.2⟩
  have hβ : Continuous β := by fun_prop
  have hO₀ : (f' x', x'.2) ∈ β ⁻¹' O ∩ Z := ⟨show β _ ∈ O from mem_of_mem_nhds hO, hb₀⟩
  have hXs : ∀ y ∈ X, (y.1, β (f' y, y.2)) ∈ ((unzipFamily D U).fibres f).space := fun y hy =>
    ⟨⟨((hU.eventually hy.1).self_of_nhds.1 hy.1).1, hy.1⟩, rfl⟩
  have hτ : ∀ y ∈ X, (f' y, y.2) ∈ β ⁻¹' O ∩ Z → _ := fun y hy hc =>
    hτ (y.1, β (f' y, y.2)) (hXs y hy) ⟨hc.1, hc.2.1, rfl, hc.2.2⟩
  have hσ : ∀ e, (e, β (f' x', x'.2)) ∈ ((unzipFamily D U).fibres f).space → ∀ c ∈ β ⁻¹' O ∩ Z,
      (σ (e, β c), c.2) ∈ X ∧ f' (σ (e, β c), c.2) = c.1 ∧ τ (σ (e, β c), β c) = e :=
    fun e he c hc => by
      obtain ⟨h1, h2⟩ := hσ (e, β c) he ⟨hc.1, hc.2.1, rfl, hc.2.2⟩
      exact ⟨⟨h1.1.2, hc.2.2⟩, h1.2, h2⟩
  have hmo : OrdConnected m := by
    rcases hm with rfl | rfl | rfl | rfl <;> infer_instance
  have hfX : ContinuousOn f' X := hfS.continuousOn.mono fun y hy => ⟨hy.1, hy.2.1⟩
  have hβf : ContinuousOn (fun y => β (f' y, y.2)) X :=
    hβ.comp_continuousOn (hfX.prodMk continuousOn_snd)
  have hτc : ContinuousOn (fun y => τ (y.1, β (f' y, y.2))) {y ∈ X | (f' y, y.2) ∈ β ⁻¹' O ∩ Z} :=
    hτs.continuousOn.comp (continuousOn_fst.prodMk (hβf.mono fun y hy => hy.1)) fun y hy =>
      ⟨hXs y hy.1, hy.2.1, hy.2.2.1, rfl, hy.2.2.2⟩
  have hτc : ContinuousOn (fun y => σ (τ (y.1, β (f' y, y.2)), β (f' x', x'.2)))
      {y ∈ X | (f' y, y.2) ∈ β ⁻¹' O ∩ Z} :=
    hσs.continuousOn.comp (hτc.prodMk continuousOn_const) fun y hy =>
      ⟨(hτ y hy.1 hy.2).1, hO₀.1, hb₀.1, rfl, hb₀.2⟩
  have hσt : ∀ e, (e, β (f' x', x'.2)) ∈ ((unzipFamily D U).fibres f).space →
      Tendsto (fun c => (e, β c)) (𝓝[Z] (f' x', x'.2))
        (𝓝[{w | (w.1, β (f' x', x'.2)) ∈ ((unzipFamily D U).fibres f).space ∧ w.2 ∈ O ∩ {z |
          (z.1, Prod.map id (lower h) z.2) ∈ (unzipFamily E V).wall ∧ z.2.1 = x.2.1 ∧
            z.2.2 ∈ face i j ∧ ∀ k, z.2.2 k = 0 ↔ x.2.2 k = 0}}] (e, β (f' x', x'.2))) :=
    fun e he => tendsto_nhdsWithin_iff.2 ⟨((continuous_const.prodMk hβ).tendsto _).mono_left
      nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (hβ.continuousAt.preimage_mem_nhds hO)] with c hc hcO
        exact ⟨he, hcO, hc.1, rfl, hc.2⟩⟩
  have hσc : ∀ e, (e, β (f' x', x'.2)) ∈ ((unzipFamily D U).fibres f).space →
      ContinuousWithinAt (fun c => σ (e, β c)) Z (f' x', x'.2) := fun e he =>
    (hσs.continuousOn (e, β (f' x', x'.2)) ⟨he, hO₀.1, hb₀.1, rfl, hb₀.2⟩).tendsto.comp (hσt e he)
  obtain ⟨p, hp⟩ := hκ.exists_sign_eq (F := fun y => F (y.1, x.2.1, y.2) 0) (S := Z)
    (O := β ⁻¹' O) (τ := fun y => σ (τ (y.1, β (f' y, y.2)), β (f' x', x'.2)))
    (σ := fun e c => σ (τ (e, β (f' x', x'.2)), β c)) hmo hfX
    ((hf.continuousOn.comp (f := fun y : (Fin 3 → ℝ) × (Fin j → ℝ) =>
      ((y.1, x.2.1, y.2), (0 : unitInterval))) (by fun_prop) fun y hy =>
        ⟨⟨hy.1, hy.2.1⟩, mem_univ _⟩) x' hxX)
    (fun y hy => (isFramedMap_iff.1 hf).1.det_nonneg _ ⟨hy.1, hy.2.1⟩) hn
    (fun y hy => (hf.hasFDerivWithinAt _ ⟨hy.1, hy.2.1⟩).mono fun z hz =>
      ⟨((hU.eventually hz.1).self_of_nhds.1 hz.1).1, hz.2.1⟩)
    (mem_nhdsWithin_of_mem_nhds (hβ.continuousAt.preimage_mem_nhds hO)) hZ hτc
    (fun y hy hc => by
      obtain ⟨h1, h2, -⟩ := hτ y hy hc
      obtain ⟨h3, h4, h5⟩ := hσ _ h1 _ hO₀
      exact ⟨h3, h4, by rw [h5]; exact h2⟩)
    (fun e he hef => by
      obtain ⟨h1, h2, -⟩ := hτ (e, x'.2) he (hef.symm ▸ hO₀)
      rw [hef] at h1 h2
      refine ⟨h2, hσc _ h1, fun c hc => ?_⟩
      obtain ⟨h3, h4, h5⟩ := hσ _ h1 c hc
      exact ⟨h3, h4, by rw [h4]; exact (congrArg (fun e => σ (e, _)) h5).trans h2⟩)
  let X' : Set (P.prod (cube j)).Space := {y ∈ U ∩ {x | x.2.2 ∈ face i j} | SameFace y.2 x.2}
  have hX' : Tendsto (fun y : (P.prod (cube j)).Space => (y.1, y.2.2)) (𝓝[X'] x) (𝓝[X] x') := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto (by fun_prop) x).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun y hy => ?_⟩
    obtain ⟨y, q, u⟩ := y
    obtain rfl : q = x.2.1 := hy.2.1
    exact ⟨hy.1.1, hy.1.2, hy.2.2⟩
  have hι' : ∀ y ∈ X', (y.1, x.2.1, y.2.2) = y := fun y hy =>
    Prod.ext rfl (Prod.ext hy.2.1.symm rfl)
  obtain ⟨he, hex, hew⟩ := hτ x' hxX hO₀
  set e := τ (x'.1, β (f' x', x'.2))
  have hp' : ∀ᶠ y in 𝓝[X'] x, SignType.sign (f y 2 - f x 2) = p (SignType.sign
      (n ⬝ᵥ (y.1 - x.1) - n ⬝ᵥ (σ (e, β (![f y 0, f y 1, f x 2], y.2.2)) - x.1))) := by
    filter_upwards [hX'.eventually hp, self_mem_nhdsWithin] with y hy hyX
    have := hι' y hyX
    simp only [f', this] at hy
    exact hy
  have hbase : Tendsto (fun y => ((![f y 0, f y 1, f x 2] : Fin 3 → ℝ), y.2.2)) (𝓝[X'] x)
      (𝓝[Z] (f' x', x'.2)) := by
    refine ((hκ.tendsto_base hfX hZ).comp hX').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have := hι' y hy
    simp only [Function.comp_apply, f', this]
    rfl
  by_cases hxw : (x.1, x.2.1) ∈ D.wall
  · -- the section through a point of a wall lies in this wall
    obtain ⟨m', -, hm'⟩ := hD.exists_shape (x := (x.1, x.2.1)) ⟨hxD, hxw⟩
    have hs := (hσc e he).tendsto
    rw [hex] at hs
    have hwall : ∀ᶠ c in 𝓝[Z] (f' x', x'.2), σ (e, β c) 2 = x.1 2 := by
      filter_upwards [hs.eventually hm', self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (hβ.continuousAt.preimage_mem_nhds hO)] with c h1 hc hcO
      obtain ⟨h3, h4, h5⟩ := hσ e he c ⟨hcO, hc⟩
      have h6 := (hτ (σ (e, β c), c.2) h3 (by rw [h4]; exact ⟨hcO, hc⟩)).2.2
      simp only [h4] at h6
      rw [show τ (σ (e, β c), β (c.1, c.2)) = e from h5] at h6
      exact h1.2.1 (h6.1 (hew.2 ⟨⟨⟨hxD, hxw⟩, hx.1⟩, rfl⟩)).1.1
    refine ⟨fun y => y.1 2 - x.1 2, p, ?_, .inl ⟨hxw, fun _ => rfl⟩⟩
    filter_upwards [hp', hbase.eventually hwall] with y h1 h2
    rw [h1, hnw hxw, single_one_dotProduct, single_one_dotProduct, Pi.sub_apply, Pi.sub_apply, h2,
      sub_self, sub_zero]
  · -- else it is a smooth surface that is transversal to the fibres
    obtain ⟨g, hg, hgσ⟩ := hσs (e, β (f' x', x'.2)) ⟨he, hO₀.1, hb₀.1, rfl, hb₀.2⟩
    let l : (Fin 3 → ℝ) →L[ℝ] ℝ := (dotProductBilin ℝ ℝ n).toContinuousLinearMap
    let u : (Fin 3 → ℝ) × P.Vec × (Fin j → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) × P.Vec × (Fin j → ℝ) :=
      fun v => (e, ![v.1 0, v.1 1, f x 2], v.2)
    have hu : ContDiff ℝ ∞ u := by
      refine contDiff_const.prodMk (ContDiff.prodMk (contDiff_pi.2 fun i => ?_) contDiff_snd)
      fin_cases i <;> dsimp <;> fun_prop
    let k : (Fin 3 → ℝ) × (P.prod (cube j)).Vec → ℝ := fun v => l (g (u v))
    have hk : ∀ᶠ v in 𝓝 (f x, (P.prod (cube j)).vec x.2), ContDiffAt ℝ ∞ k v := by
      have hux : u (f x, P.vec x.2.1, x.2.2) = (e, f x, P.vec x.2.1, x.2.2) :=
        Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl)
      have h1 := hu.continuous.tendsto (f x, P.vec x.2.1, x.2.2)
      rw [hux] at h1
      filter_upwards [h1.eventually hg] with v hv
      exact l.contDiff.contDiffAt.comp v (hv.comp v hu.contDiffAt)
    let l' : (Fin 3 → ℝ) × (P.prod (cube j)).Vec →L[ℝ] ℝ := l.comp (.fst ℝ _ _)
    have H := (hasSmoothDeriv_of_contDiffAt (x := x) (.of_forall fun _ => l'.contDiff.contDiffAt)
      X').sub ((hasSmoothDeriv_of_contDiffAt (x := (f x, x.2)) hk univ).comp hf (X := X')
        (fun y hy => hy.1) (fun _ _ => mem_univ _) hx)
    refine ⟨_, p, ?_, .inr ⟨hxw, _, H, ?_⟩⟩
    · filter_upwards [hp', hbase.eventually ((hσt e he).eventually hgσ), self_mem_nhdsWithin]
        with y h1 h2 hy
      rw [h1, h2, dotProduct_sub, dotProduct_sub, sub_sub_sub_cancel_right]
      exact congrArg (fun q => p (SignType.sign (n ⬝ᵥ y.1 - n ⬝ᵥ g (e, ![f y 0, f y 1, f x 2],
        P.vec q, y.2.2)))) hy.2.1.symm
    · obtain ⟨v, hv⟩ := Matrix.mulVec_surjective_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hn)) (Pi.single 2 1)
      have hv' : ∀ i ≠ 2, (F x 0 *ᵥ v) i = 0 := fun i hi => by
        have := congrFun hv i
        rwa [Pi.single_eq_of_ne hi, Matrix.mulVec, Matrix.updateRow_ne hi] at this
      refine ⟨v, hv' 0 (by decide), hv' 1 (by decide), ?_⟩
      have h1 : fderiv ℝ l' (x.1, (P.prod (cube j)).vec x.2) (v, 0) = 1 := by
        have := congrFun hv 2
        rw [Matrix.mulVec, Matrix.updateRow_self, Pi.single_eq_same] at this
        rw [l'.fderiv]
        exact this
      have h2 : fderiv ℝ k (f x, (P.prod (cube j)).vec x.2) (F x 0 *ᵥ v, 0) = 0 := by
        rw [← (hk.self_of_nhds.differentiableAt (by simp)).lineDeriv_eq_fderiv, lineDeriv]
        refine (congrArg (deriv · 0) (funext fun t => ?_)).trans
          (deriv_const 0 (k (f x, (P.prod (cube j)).vec x.2)))
        simp [k, u, hv']
      exact ne_of_eq_of_ne (congrArg₂ (· - ·) h1 h2) (by norm_num)

/-- Link maps that are fibre bundles over all strata satisfy the condition at every point. -/
theorem isCleanOver_of_isConstructibleMap (hD : D.IsBoundedManifold) (hE : E.IsBoundedManifold)
    (hU : IsOpenPart D U) (hV : IsOpenPart E V)
    (hf : IsFramedMap (resolved D {x | x.2.2 ∈ face i j})
      ((resolved E V).pull (Prod.map id (lower h))) (U ∩ {x | x.2.2 ∈ face i j}) f F)
    (hc : ∀ (p : P.Point) (Z : Set (Fin j)), (unzipFamily D U).IsConstructibleMap (unzipFamily E V)
      (Prod.map id (lower h)) {b | b.1 = p ∧ b.2 ∈ face i j ∧ ∀ k, b.2 k = 0 ↔ k ∈ Z} f) :
    IsCleanOver SameFace (D.pull Prod.fst).wall (U ∩ {x | x.2.2 ∈ face i j}) f F := fun x hx => by
  by_cases hw : (f x, x.2.1) ∈ E.wall
  · exact isClean_of_isConstructibleMap hD hE hU hV hf hx hw (hc x.2.1 {k | x.2.2 k = 0}).1
  · exact hf.isClean_of_det_ne_zero {s | SameFace s x.2} hx (fun h => hw (hf.cut x hx h).1)
      fun h => hw (hf.singular x hx h).1

/-- **The link maps of a bundle with regions as fibres are fibre bundles over all strata if and only
if they are so near every point.** -/
theorem SimplexBundle.hasConstructibleLinks_iff [FiniteDimensional ℝ P.Vec] {n : ℕ}
    (b : SimplexBundle P n) (hD : ∀ j, (b.fibre j).IsBoundedManifold) :
    (b.toConstructible hD).HasConstructibleLinks ↔ b.IsConstructible :=
  ⟨fun hb i j hij => isCleanOver_of_isConstructibleMap (hD j) (hD i) (b.exists_isOpen j)
    (b.exists_isOpen i) (b.isFramedMap i j hij) (hb i j hij), fun hb => hb.hasConstructibleLinks hD⟩

end HigherFusion.Region

end
