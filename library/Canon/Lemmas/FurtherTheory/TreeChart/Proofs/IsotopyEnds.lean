/-
The tree formula for links of the sphere that isotopies make vertical.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.Carried
import Canon.Lemmas.FurtherTheory.TreeChart.Proofs.RowProduct
import Canon.Lemmas.FurtherTheory.TreeChart.Proofs.TreeFormula

/-!
# The tree formula for arbitrary links

The links of a lasagna diagram need not be vertical; isotopies of the spheres, ending in `g i` and
`g₀`, make them so.  These ends extend to diffeomorphisms of `ℝ⁴` that keep the norm, which carry
the diagram to one with vertical links.  A tree chart of the diagram becomes one of the carried
diagram, seen by identities, so the tree formula for vertical links gives the value of the diagram.

## Main results

* `FurtherTheory.TreeChart.isTreeChart_carried`, `FurtherTheory.TreeChart.isCobordismIn_push`: the
  chart and the cobordism of the carried diagram.
* `FurtherTheory.TreeChart.exists_eval_eq_of_isotopyEnds`: **the tree formula.**
-/

open Set Function Metric Knot FoamCat Lasagna
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheory.TreeChart

section carried

variable {n : ℕ} {L K : Fin n → SphereLink} {T M : SphereLink} {D : Lasagna.Diagram L T}
  {D' : Lasagna.Diagram K M} {Ψ : R4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ R4} {Φ : Space × ℝ → R4}

/-- **The chart of a carried diagram**: the links that were seen by `g i` and `g₀` are seen as they
are. -/
theorem isTreeChart_carried {X : Fin n → DrawnLink}
    {g : Fin n → sphere (0 : R4) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : R4) 1}
    {g₀ : sphere (0 : R4) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : R4) 1} (hΦ : IsTreeChart D X g g₀ Φ)
    (hΨ : ∀ x, ‖Ψ x‖ = ‖x‖) (hg₀ : ∀ p : sphere (0 : R4) 1, Ψ p = g₀ p)
    {ψ : Fin n → R4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ R4} (hψ : ∀ i x, ‖ψ i x‖ = ‖x‖)
    (hg : ∀ i (p : sphere (0 : R4) 1), ψ i p = g i p)
    (hb : ∀ i x, (D'.ball i).toFun (ψ i x) = Ψ ((D.ball i).toFun x)) :
    IsTreeChart D' X (fun _ => Diffeomorph.refl _ _ ∞) (Diffeomorph.refl _ _ ∞) (Ψ ∘ Φ) := by
  obtain ⟨hc, hinj, hd, h1, hball, hoff, U, hU, hlt⟩ := hΦ
  have hΨc : ContDiff ℝ ∞ Ψ := contMDiff_iff_contDiff.1 Ψ.contMDiff
  refine ⟨hΨc.comp hc, Ψ.injective.comp_injOn hinj, fun q h0 h => ?_, fun x => ?_,
    fun q h0 h => ?_, fun q h0 h i => ?_, U, fun i => ?_, hlt⟩
  · rw [fderiv_comp q (hΨc.differentiable (by simp) _) (hc.differentiable (by simp) _),
      ContinuousLinearMap.coe_comp]
    refine Bijective.comp ?_ (hd q h0 h)
    rw [← mfderiv_eq_fderiv]
    exact (Ψ.mfderivToContinuousLinearEquiv (by simp) (Φ q)).bijective
  · rw [comp_apply, h1, hg₀, Diffeomorph.apply_symm_apply]
    rfl
  · rw [comp_apply, mem_ball_zero_iff, hΨ]
    exact mem_ball_zero_iff.1 (hball q h0 h)
  · rw [image_carriedBall (hψ i) (hb i)]
    exact fun h' => hoff q h0 h i ((Ψ.injective.mem_set_image (f := ⇑Ψ)).1 h')
  · obtain ⟨ho, hv, hne, hX, h⟩ := hU i
    refine ⟨ho, hv, hne, hX, fun x hx => ?_⟩
    rw [comp_apply, h x hx]
    refine (hb i _).symm.trans ?_
    rw [hg, Diffeomorph.apply_symm_apply]
    rfl

/-- **The cobordism of a carried diagram.** -/
theorem isCobordismIn_push (hD' : D'.surface = D.surface.push Ψ) (hΦ : ContDiff ℝ ∞ Φ) {m m' : ℕ}
    {M₀ : Link (𝓡 3) Space m} {M₁ : Link (𝓡 3) Space m'} {S : LinkCobordism M₀ M₁}
    (hS : IsCobordismIn D Φ S) : IsCobordismIn D' (Ψ ∘ Φ) S := by
  have hΨc : ContDiff ℝ ∞ Ψ := contMDiff_iff_contDiff.1 Ψ.contMDiff
  have ht (q u) : (⟨Ψ (Φ q), fderiv ℝ (Ψ ∘ Φ) q u⟩ : TangentBundle (𝓡 4) R4) =
      tangentMap (𝓡 4) (𝓡 4) Ψ ⟨Φ q, fderiv ℝ Φ q u⟩ := by
    rw [fderiv_comp q (hΨc.differentiable (by simp) _) (hΦ.differentiable (by simp) _)]
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (DFunLike.congr_fun mfderiv_eq_fderiv _).symm)
  refine ⟨?_, fun q hq u v h => hS.2 q hq u v ?_⟩
  · rw [hD', image_comp, ← hS.1]
    rfl
  · rw [hD'] at h
    obtain ⟨w, hw, e⟩ := h
    have hi : Injective (tangentMap (𝓡 4) (𝓡 4) Ψ) :=
      LeftInverse.injective (tangentMap_symm_tangentMap Ψ)
    obtain rfl : w = (⟨Φ q, fderiv ℝ Φ q u⟩, ⟨Φ q, fderiv ℝ Φ q v⟩) :=
      hi.prodMap hi (e.trans (congrArg₂ Prod.mk (ht q u) (ht q v)))
    exact hw

end carried

variable {N : ℕ} {k : Type} [CommRing k] {A : Theory.{0} k N}
  {e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
    ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p)}

/-- **The tree formula for arbitrary links**: when isotopies of the spheres make the links of a
diagram vertical, the classes of its links have a product, and the cobordism carries it to the value
of the diagram. -/
theorem exists_eval_eq_of_isotopyEnds (hA : IsReading A e) {n : ℕ} {L K : Fin n → SphereLink}
    {T M : SphereLink} (D : Lasagna.Diagram L T)
    {g : Fin n → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {g₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hg : ∀ i, (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (g i))
    (hg₀ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g₀)
    (hL : ∀ i, (L i).IsMappedTo (g i) (K i)) (hT : T.IsMappedTo g₀ M)
    {X : Fin n → DrawnLink} {Y : Fin (n + 1) → DrawnLink} {Z : DrawnLink}
    (hX : ∀ i, IsVerticalLink (K i) (X i).link) (hZ : IsVerticalLink M Z.link)
    {Φ : Space × ℝ → EuclideanSpace ℝ (Fin 4)} {S : LinkCobordism (Y (Fin.last n)).link Z.link}
    {f : KhR N k (Y (Fin.last n)).diagram →ₗ[k] KhR N k Z.diagram}
    (hi : ∀ i, ∃ G : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => G q.1 q.2) ∧
      (∀ x, G 0 x = x) ∧ ∀ x, G 1 x = g i x)
    (hi₀ : ∃ G : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => G q.1 q.2) ∧
      (∀ x, G 0 x = x) ∧ ∀ x, G 1 x = g₀ x)
    (hΦ : IsTreeChart D X g g₀ Φ) (hY : IsRow X Y) (hS : IsCobordismIn D Φ S)
    (hf : IsMovieMap N k (Y (Fin.last n)) Z S f) (d : Fin n → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)) :
    ∃ y : ∀ j, KhR N k (Y j).diagram,
      IsRowProduct N k (fun i => (e (X i) (K i) (hX i) (d i)
        (A.transport (g i) (hg i) (L i) (K i) (hL i) (d i) (v i))).1) y ∧
      (e Z M hZ _ (A.transport g₀ hg₀ T M hT _ (A.evaluate D d v))).1 = f (y (Fin.last n)) := by
  have hext {g : sphere (0 : R4) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : R4) 1}
      (h : ∃ G : ℝ → sphere (0 : R4) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : R4) 1,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
          (fun q : ℝ × sphere (0 : R4) 1 => G q.1 q.2) ∧ (∀ x, G 0 x = x) ∧ ∀ x, G 1 x = g x) :
      ∃ Ψ : R4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ R4, (Manifold.Orientation.euclidean 4).Preserves
        (Manifold.Orientation.euclidean 4) Ψ ∧ (∀ x, ‖Ψ x‖ = ‖x‖) ∧
        ∀ p : sphere (0 : R4) 1, Ψ p = g p := by
    obtain ⟨G, hG, h0, h1⟩ := h
    obtain ⟨Ψ, hΨ, hn, hr⟩ := exists_shellExtension (.of_family hG h0 h1)
    exact ⟨Ψ, hΨ, hn, fun p => by simpa using hr p 1 (by norm_num)⟩
  obtain ⟨Ψ, hΨ, hΨn, hΨg⟩ := hext hi₀
  choose ψ hψ hψn hψg using fun i => hext (hi i)
  obtain ⟨D', hD', hb, hv⟩ := exists_carriedDiagram A hΨ hΨn hΨg hg₀ hψ hψn hψg hg hL hT D
  obtain ⟨y, hy⟩ := exists_isRowProduct N k hY (fun i => (e (X i) (K i) (hX i) (d i)
    (A.transport (g i) (hg i) (L i) (K i) (hL i) (d i) (v i))).1) fun i => ⟨_, (e (X i) _ _ _ _).2⟩
  exact ⟨y, hy, (coe_eq_of_of_eq hZ (hv d v)).symm.trans (eval_of_isTreeChart hA D' hX hZ
    (isTreeChart_carried hΦ hΨn hΨg hψn hψg hb) hY (isCobordismIn_push hD' hΦ.1 hS) hf d _ hy)⟩

end FurtherTheory.TreeChart

end
