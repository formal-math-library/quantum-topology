/-
One step of the removal of crossings.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.GoodSurgery
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Meridian.Surgery
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Disc
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Model
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Move
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Rescale

/-!
# The Whitney step

Two crossings of opposite signs have a model.  The surgery on a good circle pushed into its disc
stabilises both manifolds of the pair and leaves a disc, across which the second sphere moves off
the two crossings.

## Main results

* `HandleCalculus.Wall.exists_whitneyStep_of_goodPushed`: the step.
-/

open Set Function Filter Topology Metric Manifold
open BordismB (IsStabilisation)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

variable {Z Z' M : ClosedFour} {F F' : SphereModel → M.carrier}

/-- The model moved onto spheres with the same cores. -/
private theorem isWhitneyModel_congr {p q : S2} {Θ : ℂ × ℂ → M.carrier} {N : Set (ℂ × ℂ)}
    (h : IsWhitneyModel F F' p q Θ N) {G G' : SphereModel → M.carrier}
    (hG : sphereCore G = sphereCore F) (hG' : sphereCore G' = sphereCore F')
    (hp : G (p, 0) = F (p, 0)) (hq : G (q, 0) = F (q, 0)) : IsWhitneyModel G G' p q Θ N :=
  ⟨h.isOpen, h.edge_subset, h.isLocalDiffeomorphAt, h.injOn, fun z hz => hG ▸ h.mem_core_iff z hz,
    fun z hz => hG' ▸ h.mem_core_iff' z hz, h.apply_left.trans hp.symm,
    h.apply_right.trans hq.symm⟩

/-- Moving across a disc leaves the spheres crossed in the other points. -/
private theorem exists_uncrossed (hp : IsSpherePair Z Z' M F F') {s : Finset S2}
    (hs : IsCrossed F F' s) {p q : S2} {Θ : ℂ × ℂ → M.carrier} {N : Set (ℂ × ℂ)}
    (hm : IsWhitneyModel F F' p q Θ N) (hD : whitneyDisc ×ˢ {0} ⊆ N) :
    ∃ F'', IsSpherePair Z Z' M F F'' ∧ IsCrossed F F'' ((s.erase p).erase q) := by
  classical
  obtain ⟨Φ, hΦ, hmeet, hloc⟩ := exists_move hm hD hp.sphereTube'
  refine ⟨Φ 1 ∘ F', hp.map_right _ (hΦ.preserves 1) (hΦ.homotopic_id 1), ?_, fun x hx => ?_⟩
  · rw [hmeet, hs.1, ← image_pair (fun x => F (x, (0 : R2))),
      ← image_sdiff (fun a b hab => congrArg Prod.fst (hp.sphereTube.injective hab))]
    congr 1
    ext x
    simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_erase, mem_insert_iff, mem_singleton_iff]
    tauto
  · simp only [Finset.mem_erase] at hx
    obtain ⟨U, hU, hxU, hUe⟩ := hs.2 x hx.2.2
    obtain ⟨V, hV, hxV, hVe⟩ := hloc (F (x, 0)) ⟨hs.1.symm.subset ⟨x, hx.2.2, rfl⟩, fun h => by
      rcases h with h | h
      · exact hx.2.1 (congrArg Prod.fst (hp.sphereTube.injective h))
      · exact hx.1 (congrArg Prod.fst (hp.sphereTube.injective h))⟩
    refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, ?_⟩
    rw [inter_comm U, ← inter_assoc, hVe, inter_assoc, inter_comm V, ← inter_assoc, hUe,
      inter_assoc]

/-- **The Whitney step**: if every model has a good circle pushed into its disc, crossed spheres
of a pair lose two crossings after one stabilisation of each manifold. -/
theorem exists_whitneyStep_of_goodPushed (hp : IsSpherePair Z Z' M F F')
    (hgood : ∀ {T : CircleModel → Z.carrier} {h : Z.carrier → M.carrier}
      {T' : CircleModel → Z'.carrier} {h' : Z'.carrier → M.carrier}
      {p q : S2} {Θ : ℂ × ℂ → M.carrier} {N : Set (ℂ × ℂ)},
      IsExchange Z M T F h → IsExchange Z' M T' F' h' → IsWhitneyModel F F' p q Θ N →
      ∀ {f : M.carrier → Circle} {ε : ℤˣ} (hf : ContinuousOn f (sphereCore F ∪ sphereCore F')ᶜ),
      (∀ (x : S2) (r : ℝ), 0 < r → (∀ w : R2, ‖w‖ ≤ r → F (x, w) ∉ sphereCore F') →
        Circle.winding (fun z => f (F (x, planeVector z))) 0 r = 1) →
      (∀ (x : S2) (r : ℝ), 0 < r → (∀ w : R2, ‖w‖ ≤ r → F' (x, w) ∉ sphereCore F) →
        Circle.winding (fun z => f (F' (x, planeVector z))) 0 r = ε) →
      ∃ (Θ₁ : ℂ × ℂ → M.carrier) (N₁ : Set (ℂ × ℂ)) (ρ : Circle → ℝ) (r : ℝ) (τ : ℂ ≃ₗᵢ[ℝ] ℂ)
        (hU : IsCircleTube M (Θ₁ ∘ pushedTube ρ r τ))
        (hUF : ∀ x, (Θ₁ ∘ pushedTube ρ r τ) x ∉ sphereCore F ∪ sphereCore F')
        (V : CircleModel → Z.carrier) (V' : CircleModel → Z'.carrier)
        (hV : IsCircleTube Z V) (hV' : IsCircleTube Z' V'),
        IsWhitneyModel F F' p q Θ₁ N₁ ∧ IsPushed ρ r τ N₁ ∧
        h ∘ V = Θ₁ ∘ pushedTube ρ r τ ∧ (∀ x, V x ∉ circleCore T) ∧
        h' ∘ V' = Θ₁ ∘ pushedTube ρ r τ ∧ (∀ x, V' x ∉ circleCore T') ∧
        hV.IsGood ∧ hV'.IsGood ∧
        Circle.degree (⟨fun θ => f ((Θ₁ ∘ pushedTube ρ r τ) (0, θ)), hf.comp_continuous
          (hU.isLocalDiffeomorph.contMDiff.continuous.comp (Continuous.prodMk_right 0))
          fun _ => hUF _⟩ : C(Circle, Circle)) = 0)
    {s : Finset S2} (hs : IsCrossed F F' s) (hne : s.Nonempty) :
    ∃ (j : ℕ) (Z₁ Z₁' M₁ : ClosedFour) (F₁ F₁' : SphereModel → M₁.carrier) (s₁ : Finset S2),
      IsStabilisation j Z Z₁ ∧ IsStabilisation j Z' Z₁' ∧ IsSpherePair Z₁ Z₁' M₁ F₁ F₁' ∧
        IsCrossed F₁ F₁' s₁ ∧ s₁.card < s.card := by
  classical
  have := hp.simplyConnected
  have := hp.left.1
  have := hp.right.1
  have hfin : (sphereCore F ∩ sphereCore F').Finite := hs.1 ▸ (s.finite_toSet.image _)
  obtain ⟨o, o', z₁, z₂, u₁, u₂, C₁, C₂, D₁, D₂, hp₁, hp₂, hz, h₁, h₂, hC, hD⟩ :=
    hp.exists_opposite hs hne
  obtain ⟨Θ, N, hm⟩ := exists_model hp.sphereTube hp.sphereTube' hfin h₁ h₂ hz hC hD
  obtain ⟨f, ε, hf, hw, hw'⟩ := hp.exists_circleMap hfin
  obtain ⟨T, h, e⟩ := hp.exchange
  obtain ⟨T', h', e'⟩ := hp.exchange'
  obtain ⟨Θ₁, N₁, ρ, r, τ, hU, hUF, V, V', hV, hV', hm₁, hP, hVU, hVT, hVU', hVT', hg, hg', hdeg⟩ :=
    hgood e e' hm hf hw hw'
  obtain ⟨r₀, M₁, G₀, k, hr₀, hM₁, eU₀⟩ := hU.exists_exchange
  obtain ⟨r₁, Z₁, G₁, k₁, hr₁, hZ₁, eV₁⟩ := hg.exists_exchange hp.left.2
  obtain ⟨r₂, Z₁', G₁', k₁', hr₂, hZ₁', eV₂⟩ := hg'.exists_exchange hp.right.2
  obtain ⟨σ, ⟨⟨⟨G, eU⟩, ⟨G', eV⟩, G'', eV'⟩, hσ1⟩, hσ0⟩ :=
    ((((eU₀.eventually_exists_rescaled hr₀).and ((eV₁.eventually_exists_rescaled hr₁).and
      (eV₂.eventually_exists_rescaled hr₂)))).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (one_pos (α := ℝ))) :
        ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≤ 1)).and self_mem_nhdsWithin |>.exists
  have hσ : 0 < σ := hσ0
  have := simplyConnectedSpace_sphereProductSum hZ₁
  have := simplyConnectedSpace_sphereProductSum hZ₁'
  have hUF' : ∀ x, rescaledTube σ (Θ₁ ∘ pushedTube ρ r τ) x ∉ sphereCore F ∪ sphereCore F' :=
    fun x => hUF _
  obtain ⟨δ, hδ, hp₁', hs₁⟩ := hp.exists_surgery hs e e'
    (U := rescaledTube σ (Θ₁ ∘ pushedTube ρ r τ)) (V := rescaledTube σ V)
    (V' := rescaledTube σ V') (funext fun x => congrFun hVU _) (fun x => hVT _)
    (funext fun x => congrFun hVU' _) (fun x => hVT' _) hUF' eV eV' eU hM₁
    ⟨simplyConnectedSpace_sphereProductSum hZ₁, hp.left.2.sphereProductSum hZ₁⟩
    ⟨simplyConnectedSpace_sphereProductSum hZ₁', hp.right.2.sphereProductSum hZ₁'⟩ hf hw (by
      rw [← hdeg]
      congr 1
      ext θ
      simp [rescaledTube, squash_zero])
  have hr' : 0 < r * σ * thinFactor σ := mul_pos (mul_pos hP.pos hσ) (thinFactor_pos σ)
  have hle : r * σ * thinFactor σ ≤ r := by
    rw [mul_assoc]
    refine mul_le_of_le_one_right hP.pos.le (mul_le_one₀ hσ1 (thinFactor_pos σ).le ?_)
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith))
  obtain ⟨Θ₂, N₂, hm₂, hD₂⟩ := exists_disc hm₁ (hP.of_le hr' hle)
    (rescaledTube_pushedTube Θ₁ ρ hσ τ ▸ eU)
  obtain ⟨F'', hp₂', hs₂⟩ := exists_uncrossed hp₁' hs₁
    (isWhitneyModel_congr hm₂ (G := k ∘ thinSphere δ F) (G' := k ∘ thinSphere δ F')
      ((sphereCore_surgery hδ F k).trans (image_comp k F _).symm)
      ((sphereCore_surgery hδ F' k).trans (image_comp k F' _).symm)
      (by simp [thinSphere, squash_zero]) (by simp [thinSphere, squash_zero])) hD₂
  exact ⟨1, Z₁, Z₁', M₁, _, F'', _, ⟨Z, BordismB.Equiv.refl Z, hZ₁⟩,
    ⟨Z', BordismB.Equiv.refl Z', hZ₁'⟩, hp₂', hs₂,
    (Finset.card_le_card (Finset.erase_subset _ _)).trans_lt (Finset.card_erase_lt_of_mem hp₁)⟩

end HandleCalculus.Wall
