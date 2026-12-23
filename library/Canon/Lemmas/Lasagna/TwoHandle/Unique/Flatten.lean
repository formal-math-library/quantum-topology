/-
The stages of a path of sheets made flat near the cocores.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Straighten
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Defs
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Flatten.TubeFamilies

/-!
# Flat stages

Along a path of sheets of an isotopy of fillings diffeomorphisms supported in thin tubes pull the
sheets back to the flat discs through the strands and the normal parts of their fields to `I`.
The isotopy so corrected has flat stages, and its end is carried to the given one by a shell move.

## Main results

* `Lasagna.HandleChart.IsSheetPath.exists_flatIsotopy`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} {ι : Type} [Finite ι]
  {Ls : ι → SphereLink}

namespace HandleChart

variable {H : HandleChart o g η T} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- A diffeomorphism which in the charts carries the graphs of `z`, with a field of normal part
`b`, back to the flat discs through the strands carries the sheets to flat ones with the normal
part `I`. -/
theorem IsSheets.pull_flat {ε δ : ℝ} {S S' : Surface (𝓡∂ 4) W} {z : Strand k → ℂ → ℂ}
    {ν : Strand k → ℂ → ℂ × ℂ} (h : H.IsSheets ε S z ν) (hδ : 0 < δ) (hδε : δ ≤ ε)
    {Ξ Ξ' : Fin m → ℝ → ℂ × ℂ → ℂ × ℂ}
    (hΞ : ∀ i, Manifold.IsSupportedFamily (handleTube ε) (Ξ i))
    (hΞ' : ∀ i, Manifold.IsSupportedFamily (handleTube ε) (Ξ' i))
    (hinv : ∀ i t q, Ξ' i t (Ξ i t q) = q ∧ Ξ i t (Ξ' i t q) = q)
    (hfst : ∀ i t q, (Ξ i t q).1 = q.1) {t : ℝ}
    (hflat : ∀ (a : Strand k), ∀ w ∈ ball (0 : ℂ) δ, Ξ a.1 t (w, a.point) = (w, z a w) ∧
      ∀ u, fderiv ℝ (Ξ a.1 t) (w, a.point) (u, Complex.I) =
        (u, fderiv ℝ (z a) w u + Manifold.graphNormalPart (z a) w (ν a w)))
    {φ : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}
    (hφ : ∀ i, ∀ q ∈ handleDomain, φ (H i q) = H i (Ξ' i t q))
    (hdφ : ∀ i, ∀ q ∈ handleDomain, ∀ v, tangentMap (𝓡∂ 4) (𝓡∂ 4) φ (H.push i q v) =
      H.push i (Ξ' i t q) (fderiv ℝ (Ξ' i t) q v))
    (hc : φ '' S.carrier = S'.carrier)
    (hf : Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) φ) (tangentMap (𝓡∂ 4) (𝓡∂ 4) φ) '' S.frames =
      S'.frames)
    (hn : tangentMap (𝓡∂ 4) (𝓡∂ 4) φ '' S.normal = S'.normal) :
    H.IsSheets δ S' (fun a _ => a.point) fun a w => ((ν a w).1, Complex.I) := by
  have hfst' : ∀ i q, (Ξ' i t q).1 = q.1 := fun i q => by
    rw [← hfst i t (Ξ' i t q), (hinv i t q).2]
  have hs := h.isSheets_stage hΞ' t (z' := fun a w => (Ξ' a.1 t (w, z a w)).2)
    (fun a w _ => Prod.ext (hfst' a.1 _) rfl) hφ hdφ hc hf hn
  refine (hs.mono hδ hδε).congr (fun a w hw => ?_) fun a w hw => ?_
  · show a.point = (Ξ' a.1 t (w, z a w)).2
    rw [← (hflat a w hw).1, (hinv a.1 t _).1]
  · show _ = fderiv ℝ (Ξ' a.1 t) (w, z a w) (ν a w)
    have e : fderiv ℝ (Ξ a.1 t) (w, a.point) ((ν a w).1, Complex.I) = ν a w := by
      rw [(hflat a w hw).2, Manifold.graphNormalPart, add_sub_cancel]
    have hd := fderiv_comp (w, a.point) (((hΞ' a.1).contDiff t).differentiable (by simp) _)
      (((hΞ a.1).contDiff t).differentiable (by simp) (w, a.point))
    rw [show Ξ' a.1 t ∘ Ξ a.1 t = _root_.id from funext fun q => (hinv a.1 t q).1, fderiv_id,
      (hflat a w hw).1] at hd
    conv_rhs => rw [← e]
    exact DFunLike.congr_fun hd ((ν a w).1, Complex.I)

variable {G G' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}

/-- **Flat stages.**  The isotopy of a path of sheets is one with flat stages followed by a shell
move. -/
theorem IsSheetPath.exists_flatIsotopy {σ : CablePerm k} {ε : ℝ}
    {ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W} {z : ℝ → Strand k → ℂ → ℂ}
    {ν : ℝ → Strand k → ℂ → ℂ × ℂ} (h : H.IsSheetPath σ ε ψ z ν G G') :
    ∃ (δ : ℝ) (Θ : Fin m → ℝ → ℂ → ℂ) (β : ℝ → ℝ) (Q φ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W)
      (G₂ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls),
      H.IsShellMove σ δ Θ β Q ∧ H.IsFlatIsotopy k δ φ G G₂ ∧ G₂.IsIsotopyTo Q G' := by
  obtain ⟨⟨hψ, hψ0, hψb, hball, hcar, hfr, hno⟩, hε, hz, hν, hs, hB, h0, h1⟩ := h
  have hmem : (0 : ℂ) ∈ ball (0 : ℂ) ε := mem_ball_self hε
  obtain ⟨δ, Θ, β, τ, S, Ξ, hδ, hδ1, hδε, hΘ, hΘ1, hβ, hβ1, hβ0, hτ, hτ0, hτ1, hτI, hS, hSq,
      hΞ, hΞfst, hΞ1, hflat⟩ := exists_tubeFamilies hε
    (b := fun s a w => Manifold.graphNormalPart (z s a) w (ν s a w)) hz
    (fun a => contDiffOn_graphNormalPart_family isOpen_ball (z := fun s w => z s a w)
      (ν := fun s w => ν s a w) (hz a) (hν a))
    (fun s a => (hs s).field_ne a 0 hmem) (fun s a => (hs s).norm_lt a 0 hmem)
    (fun s a a' => (hs s).injective a a' 0 hmem) (π := σ.onStrands)
    (fun a w hw => by
      have e : z 0 a =ᶠ[𝓝 w] fun _ => a.point :=
        eventually_of_mem (isOpen_ball.mem_nhds hw) fun y hy => (h0 a y hy).1
      exact ⟨(h0 a w hw).1, by simp [Manifold.graphNormalPart, e.fderiv_eq, (h0 a w hw).2]⟩)
    fun a w hw => by
      have e : z 1 a =ᶠ[𝓝 w] fun _ => (σ.onStrands a).point :=
        eventually_of_mem (isOpen_ball.mem_nhds hw) fun y hy => (h1 a y hy).1
      exact ⟨(h1 a w hw).1, by simp [Manifold.graphNormalPart, e.fderiv_eq, (h1 a w hw).2]⟩
  have hdom : ∀ _i : Fin m, handleTube (2 * δ) ⊆ handleDomain := fun _ => handleTube_subset hδ1
  choose Ξ' hΞ' hinv using fun i => (hΞ i).exists_inverse
  obtain ⟨Q, hQ, hQ0, hQb, hQout, -, hQeq, -⟩ := H.exists_isotopy_charts hdom hS
  obtain ⟨Λ, hΛ, hΛ0, hΛb, hΛout, -, hΛeq, hΛd⟩ := H.exists_isotopy_charts hdom hΞ'
  -- the stages pulled back
  let φ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W := fun u =>
    (ψ (Real.smoothTransition (τ u))).trans (Λ u)
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun p : ℝ × W => φ p.1 p.2 :=
    hΛ.comp (contMDiff_fst.prodMk (hψ.comp
      (((Real.smoothTransition.contDiff.comp hτ).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)))
  have hφ0 : ∀ x, φ 0 x = x := fun x => by simp [φ, hτ0, hψ0, hΛ0]
  have hφb : ∀ u, ∀ x ∈ (𝓡∂ 4).boundary W, φ u x = x := fun u x hx => by
    simp [φ, hψb _ x hx, hΛb u x hx]
  obtain ⟨G₂, hG₂, -, -⟩ := G.exists_isIsotopyTo hφ hφ0 hφb
  have hstage : ∀ u (S' : Surface (𝓡∂ 4) W), φ u '' G.surface.carrier = S'.carrier →
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ u)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ u)) ''
        G.surface.frames = S'.frames →
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ u) '' G.surface.normal = S'.normal →
      H.IsSheets δ S' (fun (a : Strand k) _ => a.point)
        fun a w => ((ν (τ u) a w).1, Complex.I) := fun u S' hc hf hn => by
    refine ((hs (τ u)).mono (mul_pos two_pos hδ) hδε).pull_flat hδ (by linarith) hΞ hΞ'
      hinv hΞfst (fun a w hw => hflat a u w hw) (hΛeq u) (hΛd u) ?_ ?_ ?_
    · rw [← hc]
      exact image_image _ _ _
    · rw [← hf]
      refine (image_image _ _ _).trans (image_congr fun p _ => ?_)
      exact Prod.ext (tangentMap_trans_apply _ _ _).symm (tangentMap_trans_apply _ _ _).symm
    · rw [← hn]
      refine (image_image _ _ _).trans (image_congr fun p _ => ?_)
      exact (tangentMap_trans_apply _ _ _).symm
  have hballs : ∀ u j i, ∀ q ∈ handleTube δ, H i q ∉ φ u '' (G.ball j).image := by
    rintro u j i q hq ⟨x, hx, e⟩
    have hq2 : q ∈ handleTube ε := ⟨ball_subset_ball (by linarith) hq.1, hq.2⟩
    have hy : ψ (Real.smoothTransition (τ u)) x ∈
        ψ (Real.smoothTransition (τ u)) '' (G.ball j).image := mem_image_of_mem _ hx
    rw [show φ u x = Λ u (ψ (Real.smoothTransition (τ u)) x) from rfl,
      hΛout u _ fun l => by
        rintro ⟨p, hp, he⟩
        exact hB (τ u) j l p ⟨ball_subset_ball hδε hp.1, hp.2⟩ (he ▸ hy)] at e
    exact hB (τ u) j i q hq2 (e ▸ hy)
  have hflatG : H.IsFlatNear k δ G.surface := by
    have hid : ⇑(φ 0) = _root_.id := funext hφ0
    refine (hstage 0 G.surface ?_ ?_ ?_).congr (fun a w _ => rfl) fun a w hw => ?_
    · rw [hid, image_id]
    · rw [hid, tangentMap_id, Prod.map_id, image_id]
    · rw [hid, tangentMap_id, image_id]
    · simp [hτ0, (h0 a w (ball_subset_ball (by linarith) hw)).2]
  obtain ⟨-, -, -, hball₂, hcar₂, hfr₂, hno₂⟩ := id hG₂
  have hflatG₂ : H.IsFlatNear k δ G₂.surface := by
    refine (hstage 1 G₂.surface hcar₂ hfr₂ hno₂).congr (fun a w _ => rfl) fun a w hw => ?_
    simp [hτ1, (h1 a w (ball_subset_ball (by linarith) hw)).2]
  -- the last stage is undone by the shell move
  have hQΛ : ∀ x, Q 1 (Λ 1 x) = x := fun x => by
    by_cases hx : ∀ i, x ∉ H i '' handleTube (2 * δ)
    · rw [hΛout 1 x hx, hQout 1 x hx]
    · simp only [not_forall, not_not] at hx
      obtain ⟨i, q, hq, rfl⟩ := hx
      rw [hΛeq 1 i q (hdom i hq), hQeq 1 i _ (hdom i ((hΞ' i).mapsTo 1 hq)), ← hΞ1,
        (hinv i 1 q).2]
  have hQφ : ∀ x, Q 1 (φ 1 x) = ψ 1 x := fun x => by simp [φ, hτ1, hQΛ]
  have hQφt : ∀ v, tangentMap (𝓡∂ 4) (𝓡∂ 4) (Q 1) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ 1) v) =
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1) v := fun v => by
    rw [← tangentMap_trans_apply,
      show ⇑((φ 1).trans (Q 1)) = ⇑(ψ 1) from funext hQφ]
  refine ⟨δ, Θ, β, Q, φ, G₂, ⟨hδ, hδ1, hΘ, hΘ1, hβ, hβ1, hβ0, ⟨hQ, hQ0, hQb⟩,
    fun u i q hq => by rw [hQeq u i q hq, hSq], hQout⟩,
    ⟨hG₂, hflatG, hflatG₂, fun u _ => hballs u,
      fun u _ => ⟨_, hstage u _ rfl rfl rfl, fun a w _ => rfl⟩⟩,
    hQ, hQ0, hQb, fun j p hp => ?_, ?_, ?_, ?_⟩
  · rw [← hball₂ j p hp, hQφ, hball j p hp]
  · rw [← hcar₂, image_image, ← hcar]
    exact image_congr fun x _ => hQφ x
  · rw [← hfr₂, image_image, ← hfr]
    exact image_congr fun p _ => Prod.ext (hQφt p.1) (hQφt p.2)
  · rw [← hno₂, image_image, ← hno]
    exact image_congr fun p _ => hQφt p

end HandleChart

end Lasagna

end
