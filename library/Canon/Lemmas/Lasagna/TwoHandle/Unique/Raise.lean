/-
Standard fillings seen from a larger ball of the 0-handle.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Cores
import Canon.Lemmas.Lasagna.TwoHandle.Inverse
import Canon.Lemmas.Lasagna.TwoHandle.StandardPush
import Canon.Lemmas.Lasagna.TwoHandle.ValueClass

/-!
# Raising the radius of a standard filling

A standard filling of radius `r` is standard of every radius `ρ ∈ (r, 1)`, with the same value:
its diagram of radius `ρ` is the old one inserted into the diagram of the cores, which is radial.

## Main results

* `Lasagna.HandleChart.apply_mem_image_smul_ball`: the ends of the charts in the 0-handle.
* `Lasagna.HandleChart.IsStandard.isCarriedTo_refl`: standard fillings with the same balls and
  surface have the same diagram.
* `Lasagna.HandleChart.exists_isStandard_of_core`: fillings made of flat discs outside a ball.
* `Lasagna.HandleChart.IsStandard.exists_raise`: raising the radius.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

universe v w

section Relabel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W} {bd : OrientedFramedLink I W}

/-- A filling with its balls renamed, the links given by a family equal to the renamed one. -/
theorem Filling.exists_relabel {ι ι' : Type} [Finite ι] [Finite ι'] {Ls : ι → SphereLink}
    (F : Filling o bd Ls) (e : ι' ≃ ι) {Ls' : ι' → SphereLink} (hL : ∀ i, Ls' i = Ls (e i)) :
    ∃ G : Filling o bd Ls', (∀ i, G.ball i = F.ball (e i)) ∧ G.surface = F.surface := by
  obtain rfl := funext hL
  exact ⟨F.reindex e, fun _ => rfl, rfl⟩

/-- A surface has one framing vector at each point. -/
theorem Surface.eq_of_mem_normal (S : Surface I W) {v w : TangentBundle I W} (hv : v ∈ S.normal)
    (hw : w ∈ S.normal) (h : v.proj = w.proj) : v = w := by
  obtain ⟨X, _, _, _, _, _, oX, i, ν, -, hi, -, -, hνp, -, -, -, -, hn⟩ :=
    S.exists_parametrization'
  rw [hn] at hv hw
  obtain ⟨s, rfl⟩ := hv
  obtain ⟨s', rfl⟩ := hw
  rw [hνp, hνp] at h
  rw [hi h]

end Relabel

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

namespace HandleChart

section ChartBall

variable (H : HandleChart o g η T)

omit [T2Space W] in
/-- A point of a chart over `2 - ρ < ‖w‖` lies in `g` of the open ball of radius `ρ`. -/
theorem apply_mem_image_smul_ball {ρ : ℝ} (hρ : ρ < 1) {i : Fin m} {q : ℂ × ℂ}
    (hq : q ∈ handleDomain) (h : 2 - ρ < ‖q.1‖) :
    H i q ∈ (fun x => g (ρ • x)) '' Metric.ball 0 1 := by
  have h2 := mem_ball_zero_iff.1 hq.1
  have hρ0 : 0 < ρ := by linarith
  refine ⟨((2 - ‖q.1‖) / ρ) • (T i (Complex.arg q.1, q.2) : EuclideanSpace ℝ (Fin 4)), ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg (div_nonneg (by linarith) hρ0.le), div_lt_one hρ0]
    linarith
  · show g (ρ • (((2 - ‖q.1‖) / ρ) • _)) = _
    rw [smul_smul, mul_div_cancel₀ _ hρ0.ne']
    exact (H.eq_radial' i q.1 q.2 (by linarith) h2 (mem_ball_zero_iff.1 hq.2)).symm

omit [T2Space W] in
/-- The charts meet `g (r B)` only over `2 - r ≤ ‖w‖`. -/
theorem two_sub_le_norm_of_apply_eq (hm : IsHandleMaps o T g η) {r : ℝ} (hr : r < 1) {i : Fin m}
    {q : ℂ × ℂ} (hq : q ∈ handleDomain) {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ ≤ r)
    (he : g p = H i q) : 2 - r ≤ ‖q.1‖ := by
  have hz := mem_ball_zero_iff.1 hq.2
  rcases le_or_gt ‖q.1‖ 1 with h | h
  · exact absurd ⟨p, mem_ball_zero_iff.2 (hp.trans_lt hr), he⟩ (H.notMem_ball' i q.1 q.2 h hz)
  · have h2 := mem_ball_zero_iff.1 hq.1
    rw [show H i q = _ from H.eq_radial' i q.1 q.2 h.le h2 hz] at he
    have hn : ‖(2 - ‖q.1‖) • (T i (Complex.arg q.1, q.2) : EuclideanSpace ℝ (Fin 4))‖ =
        2 - ‖q.1‖ := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith)]
    have e := hm.injOn_ball (mem_closedBall_zero_iff.2 (hp.trans hr.le))
      (mem_closedBall_zero_iff.2 (by rw [hn]; linarith)) he
    rw [e, hn] at hp
    linarith

end ChartBall

variable {H : HandleChart o g η T} {k : (Fin m → ℕ) × (Fin m → ℕ)} {r ρ : ℝ}

/-- Standard fillings of the same radius with the same balls, renamed, and the same surface have
diagrams carried to each other by the identity. -/
theorem IsStandard.isCarriedTo_refl {ι ι' : Type} [Finite ι] [Finite ι'] {Ls : ι → SphereLink}
    {Ls' : ι' → SphereLink} {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}
    {F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls'} {D : Diagram Ls (cable T k)}
    {D' : Diagram Ls' (cable T k)} (hF : H.IsStandard ρ D F) (hF' : H.IsStandard ρ D' F')
    (hm : IsHandleMaps o T g η) (e : ι ≃ ι')
    (hb : ∀ i, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (F'.ball (e i)).toFun p = (F.ball i).toFun p)
    (hs : F'.surface = F.surface) (hL : ∀ i, Ls' (e i) = Ls i) :
    IsCarriedTo (Diffeomorph.refl (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞) e
      (fun _ => Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
      D.ball Ls D.surface D'.ball Ls' D'.surface := by
  obtain ⟨b, hbf⟩ := hm.exists_innerBall hF.1
  obtain ⟨hc, hf, hn⟩ := hF.inter_image hm hbf
  obtain ⟨hc', hf', hn'⟩ := hF'.inter_image hm hbf
  rw [hs] at hc' hf' hn'
  have hball : ∀ i, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (D.ball i).toFun p = (D'.ball (e i)).toFun p := fun i p hp => by
    refine b.injOn_closedBall (ball_subset_closedBall (D.image_subset' i (mem_image_of_mem _ hp)))
      (ball_subset_closedBall (D'.image_subset' (e i) (mem_image_of_mem _ hp))) ?_
    rw [hbf]
    exact ((hF.2.1 i p hp).symm.trans (hb i p hp).symm).trans (hF'.2.1 (e i) p hp)
  refine ⟨?_, ?_, ?_, fun i => ?_, fun i p => hball i p (sphere_subset_closedBall p.2),
    fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, fun i => ?_⟩
  · rw [Diffeomorph.coe_refl, image_id]
    exact (b.injOn_closedBall.image_eq_image_iff D.carrier_subset' D'.carrier_subset').1
      (hc.symm.trans hc')
  · simp only [Diffeomorph.coe_refl, tangentMap_id, Prod.map_id, image_id]
    have hinj : InjOn (Prod.map (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun)
        (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun))
        {q | q.1.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ∧
          q.2.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1} := fun q hq q' hq' e' =>
      Prod.ext (b.injOn_tangentMap hq.1 hq'.1 (congrArg Prod.fst e'))
        (b.injOn_tangentMap hq.2 hq'.2 (congrArg Prod.snd e'))
    exact (hinj.image_eq_image_iff (fun q hq =>
      ⟨D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_frames hq).1,
        D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_frames hq).2⟩) fun q hq =>
      ⟨D'.carrier_subset' (D'.surface.proj_mem_carrier_of_mem_frames hq).1,
        D'.carrier_subset' (D'.surface.proj_mem_carrier_of_mem_frames hq).2⟩).1 (hf.symm.trans hf')
  · simp only [Diffeomorph.coe_refl, tangentMap_id, image_id]
    exact (b.injOn_tangentMap.image_eq_image_iff
      (fun v hv => D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_normal hv))
      fun v hv => D'.carrier_subset' (D'.surface.proj_mem_carrier_of_mem_normal hv)).1
        (hn.symm.trans hn')
  · rw [Diffeomorph.coe_refl, image_id]
    exact image_congr fun p hp => hball i p hp
  · simp [hL i, OrientedFramedLink.IsMappedTo, Diffeomorph.coe_refl, tangentMap_id]

/-- A filling with balls in `g (ρ B)` whose surface consists of the flat discs as far as `g (r B)`,
`r ≤ ρ`, and of parts over the open ball `g (ρ B)` is standard of radius `ρ`. -/
theorem exists_isStandard_of_core (hm : IsHandleMaps o T g η) (hr : 0 < r) (hrρ : r ≤ ρ)
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) {ι : Type} [Finite ι] {Ls : ι → SphereLink}
    (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls)
    {X : Set W} {P : Set (TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W)}
    {Q : Set (TangentBundle (𝓡∂ 4) W)}
    (hin : ∀ j, (F.ball j).image ⊆ (fun x => g (ρ • x)) '' Metric.ball 0 1)
    (hc : F.surface.carrier = H.coreCarrier k r ∪ X)
    (hX : X ⊆ (fun x => g (ρ • x)) '' Metric.ball 0 1)
    (hf : F.surface.frames = H.coreFrames k r ∪ P)
    (hP : ∀ q ∈ P, q.1.proj ∈ (fun x => g (ρ • x)) '' Metric.ball 0 1)
    (hn : F.surface.normal = H.coreNormal k r ∪ Q)
    (hQ : ∀ v ∈ Q, v.proj ∈ (fun x => g (ρ • x)) '' Metric.ball 0 1) :
    ∃ D : Diagram Ls (cable T k), H.IsStandard ρ D F := by
  have key : ∀ (a : Strand k) (w : ℂ), ‖w‖ ≤ 2 - r →
      H a.1 (w, a.point) ∉ (fun x => g (ρ • x)) '' Metric.ball 0 1 → ‖w‖ ≤ 2 - ρ :=
    fun a w hw hx => not_lt.1 fun hlt => by
      exact hx (H.apply_mem_image_smul_ball hρ.2
        ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 a.norm_point_lt⟩ hlt)
  refine H.exists_isStandard_of_outside hm hρ F hin (fun x hx => ?_) (fun q hq => ?_)
    fun v hv => ?_
  · rw [hc]
    constructor
    · rintro (⟨a, w, hw, rfl⟩ | h)
      · exact ⟨a, w, key a w hw hx, rfl⟩
      · exact absurd (hX h) hx
    · rintro ⟨a, w, hw, rfl⟩
      exact Or.inl ⟨a, w, hw.trans (by linarith), rfl⟩
  · rw [hf]
    constructor
    · rintro (⟨a, w, u, v, hw, hd, rfl⟩ | h)
      · exact ⟨a, w, u, v, key a w hw hq, hd, rfl⟩
      · exact absurd (hP q h) hq
    · rintro ⟨a, w, u, v, hw, hd, rfl⟩
      exact Or.inl ⟨a, w, u, v, hw.trans (by linarith), hd, rfl⟩
  · rw [hn]
    constructor
    · rintro (⟨a, w, hw, rfl⟩ | h)
      · exact ⟨a, w, key a w hw hv, rfl⟩
      · exact absurd (hQ v h) hv
    · rintro ⟨a, w, hw, rfl⟩
      exact Or.inl ⟨a, w, hw.trans (by linarith), rfl⟩

/-- The diagram of the cores at a larger radius is radial. -/
theorem isRadial_of_core (hm : IsHandleMaps o T g η) (hr : r ∈ Ioo (0 : ℝ) 1) (hrρ : r < ρ)
    (hρ : ρ < 1) {C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hCb : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (C.ball 0).toFun p = g (r • p))
    (hCc : C.surface.carrier = H.coreCarrier k r)
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)}
    {G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Unit => cable T k}
    (hE : H.IsStandard ρ E G)
    (hGb : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (G.ball ()).toFun p = g (r • p))
    (hGs : G.surface = C.surface)
    (hu : ∀ u, r < u → u < 1 → ∃ D : Diagram (fun _ : Unit => cable T k) (cable T k),
      H.IsStandard u D G) :
    E.IsRadial := by
  have hρ0 : 0 < ρ := hr.1.trans hrρ
  set s : ℝ := r / ρ
  have hs0 : 0 < s := div_pos hr.1 hρ0
  have hs1 : s < 1 := (div_lt_one hρ0).2 hrρ
  obtain ⟨b, hbf⟩ := hm.exists_innerBall hE.1
  obtain ⟨hc, -, hn⟩ := hE.inter_image hm hbf
  rw [hGs] at hc hn
  have hclosed : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → ∀ {q : EuclideanSpace ℝ (Fin 4)}, ‖q‖ ≤ 1 →
      t • q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun {t} h0 h1 {q} hq => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg h0]
    exact mul_le_one₀ h1 (norm_nonneg _) hq
  -- the framing of the cable along each sphere between
  have hframe : ∀ u, r ≤ u → u < 1 → ∀ w ∈ (cable T k).framing,
      tangentMap (𝓡 4) (𝓡∂ 4) (fun q => g (u • q))
        (tangentMap (𝓡 3) (𝓡 4)
          (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q : EuclideanSpace ℝ (Fin 4))) w) ∈
        C.surface.normal := by
    intro u h1 h2 w hw
    rcases h1.lt_or_eq with hlt | rfl
    · obtain ⟨D, hD⟩ := hu u hlt h2
      rw [← hGs, hD.2.2.2.2]
      exact Or.inr (mem_image_of_mem _ (D.crosses_standard'.2.2 (mem_image_of_mem _ hw)))
    · obtain ⟨c, hcf⟩ := hm.exists_innerBall hr
      have e : (C.ball 0).sphereMap = c.toFun ∘
          fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q : EuclideanSpace ℝ (Fin 4)) :=
        funext fun q => by
          rw [comp_apply, hcf]
          exact hCb q (sphere_subset_closedBall q.2)
      have h := (C.crosses' 0).2.2 (mem_image_of_mem _ hw)
      have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      rw [e, tangentMap_comp_at w (c.mdifferentiableAt_toFun (sphere_subset_closedBall w.proj.2))
        ((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)), hcf] at h
      exact h
  have hmem : ∀ w ∈ (cable T k).framing, ∀ t ∈ Icc s 1,
      tangentMap (𝓡 4) (𝓡 4) (fun q : EuclideanSpace ℝ (Fin 4) => t • q)
        (tangentMap (𝓡 3) (𝓡 4)
          (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q : EuclideanSpace ℝ (Fin 4))) w) ∈
        E.surface.normal := by
    intro w hw t ht
    set a := tangentMap (𝓡 3) (𝓡 4)
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q : EuclideanSpace ℝ (Fin 4))) w
    have hp : t • a.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      hclosed (hs0.le.trans ht.1) ht.2 (norm_eq_of_mem_sphere w.proj).le
    set a' := tangentMap (𝓡 4) (𝓡 4) (fun q : EuclideanSpace ℝ (Fin 4) => t • q) a
    have h1 : tangentMap (𝓡 4) (𝓡∂ 4) b.toFun a' =
        tangentMap (𝓡 4) (𝓡∂ 4) (fun q => g ((ρ * t) • q)) a := by
      rw [← tangentMap_comp_at a (b.mdifferentiableAt_toFun hp)
        (contDiff_const_smul t |>.contMDiff.mdifferentiableAt one_ne_zero)]
      rw [hbf]
      exact congrArg (fun f => tangentMap (𝓡 4) (𝓡∂ 4) f a) (funext fun q => by
        simp only [comp_apply, smul_smul])
    have h2 : r ≤ ρ * t := by
      have := mul_le_mul_of_nonneg_left ht.1 hρ0.le
      rwa [mul_div_cancel₀ _ hρ0.ne'] at this
    have h3 : tangentMap (𝓡 4) (𝓡∂ 4) b.toFun a' ∈ C.surface.normal := by
      rw [h1]
      exact hframe _ h2 ((mul_le_of_le_one_right hρ0.le ht.2).trans_lt hρ) w hw
    have hp' : a'.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := hp
    clear_value a'
    obtain ⟨a'', ha'', he⟩ := hn.subset ⟨h3, mem_image_of_mem b.toFun hp'⟩
    have hp'' : a''.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      E.carrier_subset' (E.surface.proj_mem_carrier_of_mem_normal ha'')
    have e : a'' = a' := b.injOn_tangentMap hp'' hp' he
    exact e ▸ ha''
  have hinj : InjOn g (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) := hm.injOn_ball
  have hcar : E.surface.carrier =
      {x | ∃ p ∈ (cable T k).carrier, ∃ t ∈ Icc s 1, x = t • (p : EuclideanSpace ℝ (Fin 4))} := by
    refine Subset.antisymm (fun x hx => ?_) ?_
    · have hxn : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 (E.carrier_subset' hx)
      have h := (hc.symm.subset (mem_image_of_mem b.toFun hx)).1
      rw [hCc, hbf] at h
      obtain ⟨a, w, hw, he⟩ := h
      have hρx : ‖ρ • x‖ ≤ ρ := by
        rw [norm_smul, Real.norm_of_nonneg hρ0.le]
        exact mul_le_of_le_one_right hρ0.le hxn
      have hw2 : ‖w‖ < 2 := by linarith [hr.1]
      have hdom : (w, a.point) ∈ handleDomain :=
        ⟨mem_ball_zero_iff.2 hw2, mem_ball_zero_iff.2 a.norm_point_lt⟩
      have hwρ : 2 - ρ ≤ ‖w‖ := H.two_sub_le_norm_of_apply_eq hm hρ hdom hρx he
      rw [H.eq_radial' a.1 w a.point (by linarith) hw2 a.norm_point_lt] at he
      have hq := norm_eq_of_mem_sphere (T a.1 (Complex.arg w, a.point))
      have e := hinj (mem_closedBall_zero_iff.2 (hρx.trans hρ.le))
        (hclosed (by linarith) (by linarith) hq.le) he
      refine ⟨_, mem_carrier_cable.2 ⟨a, Complex.arg w, rfl⟩, (2 - ‖w‖) / ρ,
        ⟨div_le_div_of_nonneg_right (by linarith) hρ0.le, (div_le_one hρ0).2 (by linarith)⟩, ?_⟩
      rw [div_eq_inv_mul, ← smul_smul, ← e, inv_smul_smul₀ hρ0.ne']
    · rintro _ ⟨p, hp, t, ht, rfl⟩
      obtain ⟨a, τ, rfl⟩ := mem_carrier_cable.1 hp
      exact E.surface.proj_mem_carrier_of_mem_normal
        (hmem (T.parallelField a.point Complex.I a.1 τ) ⟨a, τ, rfl⟩ t ht)
  refine ⟨s, hs0, hs1, fun p hp => ?_, hcar, Subset.antisymm (fun y hy => ?_) ?_⟩
  · refine smul_right_injective _ hρ0.ne' (hinj ?_ ?_ ((hE.2.1 () p hp).symm.trans ?_))
    · exact hclosed hρ0.le hρ.le (mem_ball_zero_iff.1 (E.image_subset' () (mem_image_of_mem _ hp))).le
    · exact hclosed hρ0.le hρ.le (mem_closedBall_zero_iff.1
        (hclosed hs0.le hs1.le (mem_closedBall_zero_iff.1 hp)))
    · rw [hGb p hp]
      simp only [s, smul_smul, mul_div_cancel₀ _ hρ0.ne']
  · obtain ⟨p, hp, t, ht, he⟩ := hcar.subset (E.surface.proj_mem_carrier_of_mem_normal hy)
    obtain ⟨a, τ, rfl⟩ := mem_carrier_cable.1 hp
    have hw : T.parallelField a.point Complex.I a.1 τ ∈ (cable T k).framing := ⟨a, τ, rfl⟩
    exact ⟨_, hw, t, ht, E.surface.eq_of_mem_normal hy (hmem _ hw t ht) he⟩
  · rintro _ ⟨w, hw, t, ht, rfl⟩
    exact hmem w hw t ht

/-- **Raising the radius**: a standard filling of radius `r` is standard of every larger radius
`ρ < 1`, and its value is the same. -/
theorem IsStandard.exists_raise {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N) {ι : Type}
    [Fintype ι] [LinearOrder ι] {Ls : ι → SphereLink} {D : Diagram Ls (cable T k)}
    {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} (hF : H.IsStandard r D F)
    (hm : IsHandleMaps o T g η) (hrρ : r < ρ) (hρ : ρ < 1) :
    ∃ D' : Diagram Ls (cable T k), H.IsStandard ρ D' F ∧
      ∀ (d : ι → ℤ × ℤ) (v : ∀ j, A.space (Ls j) (d j)),
        cabledValue A D' d v = cabledValue A D d v := by
  have hr := hF.1
  have hρ' : ρ ∈ Ioo (0 : ℝ) 1 := ⟨hr.1.trans hrρ, hρ⟩
  obtain ⟨-, hFb, hFc, hFf, hFn⟩ := id hF
  have hsmall : ∀ {u : ℝ}, r < u → ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      g (r • p) ∈ (fun x => g (u • x)) '' Metric.ball 0 1 := fun {u} hu p hp => by
    have hu0 : 0 < u := hr.1.trans hu
    refine ⟨(r / u) • p, ?_, by simp only [smul_smul, mul_div_cancel₀ _ hu0.ne']⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hr.1.le hu0.le)]
    exact (mul_le_of_le_one_right (div_nonneg hr.1.le hu0.le)
      (mem_closedBall_zero_iff.1 hp)).trans_lt ((div_lt_one hu0).2 hu)
  obtain ⟨D', hD'⟩ := exists_isStandard_of_core (H := H) hm hr.1 hrρ.le hρ' F
    (by
      rintro j _ ⟨p, hp, rfl⟩
      rw [hFb j p hp]
      exact hsmall hrρ _ (ball_subset_closedBall (D.image_subset' j (mem_image_of_mem _ hp))))
    hFc
    (by rintro _ ⟨p, hp, rfl⟩; exact hsmall hrρ p (D.carrier_subset' hp))
    hFf
    (by
      rintro _ ⟨q, hq, rfl⟩
      exact hsmall hrρ _ (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_frames hq).1))
    hFn
    (by
      rintro _ ⟨q, hq, rfl⟩
      exact hsmall hrρ _ (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_normal hq)))
  refine ⟨D', hD', fun d v => ?_⟩
  -- the filling by cores and its diagrams
  obtain ⟨C, -, hCb, hCc, hCf, hCn⟩ := H.exists_isCores hm k hr
  obtain ⟨Co, hCob, hCos⟩ := C.exists_relabel (Equiv.ofUnique (Option Empty) (Fin 1))
    (Ls' := fun i : Option Empty => i.elim (cable T k) Empty.elim)
    (fun i => by rcases i with _ | e; exacts [rfl, e.elim])
  obtain ⟨Cu, hCub, hCus⟩ := C.exists_relabel (Equiv.ofUnique Unit (Fin 1))
    (Ls' := fun _ => cable T k) fun _ => rfl
  have hone : ∀ i : Fin 1, C.ball i = C.ball 0 := fun i => by rw [Subsingleton.elim i 0]
  have hcore : ∀ {κ : Type} [Finite κ] {Ks : κ → SphereLink}
      (G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ks) {u : ℝ}, r < u → u < 1 →
      (∀ j, G.ball j = C.ball 0) → G.surface = C.surface →
      ∃ E : Diagram Ks (cable T k), H.IsStandard u E G := fun {κ} _ {Ks} G {u} hu hu1 hG hGs =>
    exists_isStandard_of_core (H := H) hm hr.1 hu.le ⟨hr.1.trans hu, hu1⟩ G
      (X := ∅) (P := ∅) (Q := ∅)
      (fun j => by
        rw [hG j]
        rintro _ ⟨p, hp, rfl⟩
        rw [hCb p hp]
        exact hsmall hu p hp)
      (by rw [hGs, hCc, union_empty]) (empty_subset _) (by rw [hGs, hCf, union_empty])
      (fun _ h => h.elim) (by rw [hGs, hCn, union_empty]) (fun _ h => h.elim)
  obtain ⟨D₂, hD₂⟩ := hcore Co hrρ hρ (fun i => (hCob i).trans (hone _)) hCos
  obtain ⟨E, hE⟩ := hcore Cu hrρ hρ (fun i => (hCub i).trans (hone _)) hCus
  -- the filling is the insertion of its diagram into the cores
  obtain ⟨F', hF'b, hF's⟩ := F.exists_relabel (Equiv.sumEmpty ι Empty)
    (Ls' := Sum.elim Ls Empty.elim) (fun i => by rcases i with j | e; exacts [rfl, e.elim])
  obtain ⟨b, hbf⟩ := hm.exists_innerBall hr
  have hball0 : EqOn (C.ball 0).toFun b.toFun (closedBall 0 1) := fun p hp => by
    rw [hCb p hp, hbf]
  have hCo0 : (Co.ball none).toFun = (C.ball 0).toFun := by rw [hCob, hone]
  have htang : ∀ u : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)),
      u.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        tangentMap (𝓡 4) (𝓡∂ 4) (C.ball 0).toFun u = tangentMap (𝓡 4) (𝓡∂ 4) b.toFun u :=
    fun u hu => tangentMap_eq_of_eqOn_closedBall hball0 hu
      ((C.ball 0).mdifferentiableAt_toFun hu) (b.mdifferentiableAt_toFun hu)
  have hins : IsInsertion D Co.ball Co.surface F'.ball F'.surface := by
    refine ⟨fun j p hp => ?_, fun j => j.elim, ?_, ?_, ?_⟩
    · rw [hF'b, hCo0]
      show (F.ball j).toFun p = _
      rw [hFb j p hp, hCb _ (ball_subset_closedBall (D.image_subset' j (mem_image_of_mem _ hp)))]
    · rw [hF's, hCos, hCo0, hFc, hCc]
      refine congrArg _ (image_congr fun p hp => ?_)
      rw [hCb p (D.carrier_subset' hp)]
    · rw [hF's, hCos, hCo0, hFf, hCf, ← hbf]
      exact congrArg _ (image_congr fun q hq => Prod.ext
        (htang _ (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_frames hq).1)).symm
        (htang _ (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_frames hq).2)).symm)
    · rw [hF's, hCos, hCo0, hFn, hCn, ← hbf]
      exact congrArg _ (image_congr fun q hq =>
        (htang _ (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_normal hq))).symm)
  obtain ⟨D₁, hD₁, hins'⟩ := hD₂.exists_insertion hm hins Co.isIsotopyTo_refl F'.isIsotopyTo_refl
  -- the diagram of the cores is radial
  have hrad : E.IsRadial := isRadial_of_core hm hr hrρ hρ hCb hCc hE
    (fun p hp => by rw [hCub, hone, hCb p hp]) (by rw [hCus]) fun u h1 h2 => hcore Cu h1 h2
      (fun i => (hCub i).trans (hone _)) hCus
  let e₁ : ι ≃ ι ⊕ Empty := (Equiv.sumEmpty ι Empty).symm
  let e₂ : Unit ≃ Option Empty :=
    ⟨fun _ => none, fun _ => (), fun _ => rfl, fun i => by rcases i with _ | e; exacts [rfl, e.elim]⟩
  let _ := sumOrder ι Empty
  let _ := optionOrder Empty
  have hs₁ : (koszulSign e₁ d : ℤ) = 1 := by
    rw [koszulSign_of_strictMono (fun a b h => Sum.Lex.inl h) d]; simp
  have hs₂ : ∀ q : Unit → ℤ × ℤ, (koszulSign e₂ q : ℤ) = 1 := fun q => by
    rw [koszulSign_of_subsingleton]; simp
  let d₁ : ι ⊕ Empty → ℤ × ℤ := Sum.elim d Empty.elim
  let v₁ : ∀ i, A.space (Sum.elim Ls Empty.elim i) (d₁ i) := fun i => match i with
    | .inl j => v j
    | .inr j => j.elim
  set p := D.surface.degree N d
  set x := A.evaluate D d v
  let v₂ : ∀ i : Option Empty, A.space (i.elim (cable T k) Empty.elim) (i.elim p Empty.elim) :=
    fun i => match i with
    | none => x
    | some j => j.elim
  calc cabledValue A D' d v = cabledValue A D₁ d₁ v₁ := by
        refine (Eq.trans (cabledValue_natural D' D₁ _ e₁ _
          (hD'.isCarriedTo_refl hD₁ hm e₁ (fun i q _ => by rw [hF'b]; rfl) hF's fun _ => rfl)
          (Manifold.Orientation.preserves_diffeomorph_refl _) (image_id _) (fun _ => rfl) d d₁ v v₁
          fun i => A.of_transport_refl _ _ _ _) ?_).symm
        rw [hs₁, one_smul]
    _ = cabledValue A D₂ (fun i : Option Empty => i.elim p Empty.elim) v₂ := by
        refine Eq.trans ?_ ((cabledValue_comp D D₂ D₁ hins' d Empty.elim v fun j => j.elim).trans ?_)
        · congr 1
          funext i
          rcases i with j | e
          exacts [rfl, e.elim]
        · congr 1
          funext i
          rcases i with _ | e
          exacts [rfl, e.elim]
    _ = cabledValue A E (fun _ => p) fun _ => x := by
        refine (cabledValue_natural E D₂ _ e₂ _
          (hE.isCarriedTo_refl hD₂ hm e₂ (fun i q _ => by rw [hCob, hCub, hone, hone (Equiv.ofUnique Unit (Fin 1) i)])
            (hCos.trans hCus.symm) fun _ => rfl)
          (Manifold.Orientation.preserves_diffeomorph_refl _) (image_id _) (fun _ => rfl)
          (fun _ => p) _ (fun _ => x) v₂ fun i => A.of_transport_refl _ _ _ _).trans ?_
        rw [hs₂, one_smul]
    _ = cabledValue A D d v := by
        rw [cabledValue_eq, cabledValue_eq]
        exact congrArg (cableClass A T k) (A.evaluate_radial' E hrad p x)

end HandleChart

end Lasagna

end
