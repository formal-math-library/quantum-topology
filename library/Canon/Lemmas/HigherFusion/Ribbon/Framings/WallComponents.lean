import Canon.Lemmas.HigherFusion.Ribbon.Bundles.StratumProduct

/-!
# The walls of a fibre bundle over a stratum

A property of the points of the walls that is locally constant over the stratum holds everywhere if
it holds over one parameter: the stratum is connected, and so every component of the walls over it
meets every fibre.

## Main results

* `HigherFusion.FramedFamily.IsFibreBundle.forall_mem_wall`
-/

open Set Filter Topology

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)

/-- The stratum is locally connected. -/
theorem exists_isPreconnected_mem_nhdsWithin_overStratum {P : ParameterSpace} {j : ℕ}
    {b : (P.prod (cube j)).Point} {O : Set (P.prod (cube j)).Point} (hO : O ∈ 𝓝 b) :
    ∃ C ⊆ O ∩ overStratum P j, C ∈ 𝓝[overStratum P j] b ∧ IsPreconnected C := by
  let Q := P.prod (cube j)
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 <|
    Q.continuous_retract.continuousAt.preimage_mem_nhds ((Q.retract_vec b).symm ▸ hO)
  have hK : Convex ℝ {v : Q.Vec | ∀ k, v.2 k ∈ Ioc (0 : ℝ) 1} := fun v hv w hw s t hs ht hst k =>
    convex_Ioc (0 : ℝ) 1 (hv k) (hw k) hs ht hst
  refine ⟨Q.retract '' (Metric.ball (Q.vec b) ε ∩ {v | ∀ k, v.2 k ∈ Ioc (0 : ℝ) 1}), ?_, ?_,
    ((convex_ball _ _).inter hK).isPreconnected.image _ Q.continuous_retract.continuousOn⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨h hv.1, hv.2⟩
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Q.continuous_vec.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε))] with b' hb' hb''
    exact ⟨Q.vec b', ⟨hb'', hb'⟩, Q.retract_vec b'⟩

namespace FramedFamily

variable {P : ParameterSpace} {j : ℕ} {W : FramedFamily (P.prod (cube j))}

/-- Let a family of manifolds with walls be a fibre bundle over the stratum.  A property of the
points of the walls that is locally constant over the stratum holds there if it holds over one
parameter. -/
theorem IsFibreBundle.forall_mem_wall (hW : W.IsFibreBundle (overStratum P j))
    (hs : W.wall ⊆ W.space) {b₀ : (P.prod (cube j)).Point} (hb₀ : b₀ ∈ overStratum P j)
    {p : (P.prod (cube j)).Points W.dim → Prop}
    (hp : ∀ w ∈ W.wall, w.2 ∈ overStratum P j →
      ∀ᶠ w' in 𝓝[{z ∈ W.wall | z.2 ∈ overStratum P j}] w, (p w' ↔ p w))
    (h : ∀ w ∈ W.wall, w.2 = b₀ → p w) : ∀ w ∈ W.wall, w.2 ∈ overStratum P j → p w := by
  let A : (P.prod (cube j)).Point → Prop := fun b => ∀ w ∈ W.wall, w.2 = b → p w
  suffices hA : ∀ b ∈ overStratum P j, ∀ᶠ b' in 𝓝[overStratum P j] b, (A b ↔ A b') from
    fun w hw hwB => ((isPreconnected_overStratum P j).induction₂ (fun b b' => A b ↔ A b') hA
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hb₀ hwB).1 h w hw rfl
  intro b hb
  obtain ⟨O, hO, τ, σ, -, hσ, h1, h2⟩ := hW b hb
  obtain ⟨C, hC, hCb, hCc⟩ := exists_isPreconnected_mem_nhdsWithin_overStratum hO
  have hbC : b ∈ C := mem_of_mem_nhdsWithin hb hCb
  -- the sections through the points of the wall over `b`
  have hsec : ∀ y, (y, b) ∈ W.wall → ∀ c ∈ C, (σ (y, c), c) ∈ W.wall := fun y hy c hc =>
    have h3 := h2 (y, c) (hs hy) (hC hc)
    (h1 _ h3.1 (hC hc)).2.2.1 (h3.2.symm ▸ hy)
  have hconst : ∀ y, (y, b) ∈ W.wall → ∀ c ∈ C, (p (σ (y, c), c) ↔ p (σ (y, b), b)) := by
    refine fun y hy c hc => hCc.induction₂ (fun c c' => p (σ (y, c), c) ↔ p (σ (y, c'), c'))
      (fun c hc => ?_) (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hc hbC
    have hσc : ContinuousOn (fun c => σ (y, c)) C :=
      hσ.continuousOn.comp (by fun_prop) fun c hc => ⟨hs hy, hC hc⟩
    have ht : Tendsto (fun c => (σ (y, c), c)) (𝓝[C] c)
        (𝓝[{z ∈ W.wall | z.2 ∈ overStratum P j}] (σ (y, c), c)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hσc c hc).prodMk continuousWithinAt_id,
        eventually_mem_nhdsWithin.mono fun c hc => ⟨hsec y hy c hc, (hC hc).2⟩⟩
    exact (ht.eventually (hp _ (hsec y hy c hc) (hC hc).2)).mono fun _ => Iff.symm
  have hA : ∀ c ∈ C, A c ↔ ∀ y, (y, b) ∈ W.wall → p (σ (y, b), b) := by
    refine fun c hc => ⟨fun h y hy => (hconst y hy c hc).1 (h _ (hsec y hy c hc) rfl), ?_⟩
    rintro h ⟨y, _⟩ hy rfl
    obtain ⟨-, h3, h4⟩ := h1 _ (hs hy) (hC hc)
    have h5 := (hconst _ (h4.2 hy) _ hc).2 (h _ (h4.2 hy))
    rwa [h3] at h5
  filter_upwards [hCb] with b' hb'
  exact (hA b hbC).trans (hA b' hb').symm

end FramedFamily

end HigherFusion

end
