/-
The readings of a rectangle and of the rectangle turned twice.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleSections
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnedReading

/-!
# The readings of a rectangle and of the one turned twice

The double turn extends smoothly around the strip without the punctures, carries each end and each
part of the edges two places on and needs no bound on the dual height.  So the change between the
readings of a rectangle and of its double turn at one height is bounded along the sections.

## Main results

* `FloerTheory.RectangleSigns.isEndShift_doubleTurn`: the double turn shifts the ends by two.
* `FloerTheory.RectangleSigns.exists_extension_doubleTurn`: the extension.
* `FloerTheory.RectangleSigns.doubleTurn_edges`: the edges.
* `FloerTheory.RectangleSigns.exists_doubledReading`: the bounded change between the readings.
-/

open Set Filter Metric MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology Real ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {H : ℝ}

/-- **The double turn shifts the ends by two.** -/
theorem isEndShift_doubleTurn (hH : 0 < H) : IsEndShift H H (holoMap (doubleTurn H)) 2 := by
  have h := (isEndShift_turnStrip hH).comp (isEndShift_turnStrip (dualHeight_pos hH))
  rw [dualHeight_dualHeight hH] at h
  rwa [show holoMap (doubleTurn H) =
    holoMap (turnStrip (dualHeight H)) ∘ holoMap (turnStrip H) from
      funext fun x => holoMap_doubleTurn H x, show (2 : Fin 4) = 1 + 1 from rfl]

/-- **The double turn extends smoothly to an open set around the strip without the punctures.** -/
theorem exists_extension_doubleTurn (hH : 0 < H) :
    ∃ (O : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ × ℝ), IsOpen O ∧
      Punctured.puncturedStrip ({0, H} : Finset ℝ) ⊆ O ∧ ContDiffOn ℝ ∞ g O ∧
        EqOn g (holoMap (doubleTurn H)) (Punctured.puncturedStrip ({0, H} : Finset ℝ)) := by
  obtain ⟨O, g, hO, hsub, hg, hgc⟩ := exists_extension_turnStrip H
  obtain ⟨O', g', hO', hsub', hg', hgc'⟩ := exists_extension_turnStrip (dualHeight H)
  refine ⟨O ∩ g ⁻¹' O', g' ∘ g, hg.continuousOn.isOpen_inter_preimage hO hO',
    fun x hx => ⟨hsub hx, ?_⟩, hg'.comp (hg.mono inter_subset_left) fun x hx => hx.2,
    fun x hx => ?_⟩
  · show g x ∈ O'
    rw [hgc hx]
    exact hsub' (mapsTo_turnStrip_puncturedStrip hH hx)
  · rw [Function.comp_apply, hgc hx, hgc' (mapsTo_turnStrip_puncturedStrip hH hx),
      holoMap_doubleTurn]

/-- **The double turn carries each part of the edges two places on.** -/
theorem doubleTurn_edges (hH : 0 < H) {t : ℝ} :
    ((holoMap (doubleTurn H) (1, t)).1 = 0 ∧ 0 < (holoMap (doubleTurn H) (1, t)).2 ∧
      (holoMap (doubleTurn H) (1, t)).2 < H) ∧
    (((0, t) : ℝ × ℝ) ∈ Punctured.puncturedStrip ({0, H} : Finset ℝ) →
      (t < 0 → (holoMap (doubleTurn H) (0, t)).1 = 0 ∧ H < (holoMap (doubleTurn H) (0, t)).2) ∧
      (0 < t → t < H → (holoMap (doubleTurn H) (0, t)).1 = 1) ∧
      (H < t → (holoMap (doubleTurn H) (0, t)).1 = 0 ∧
        (holoMap (doubleTurn H) (0, t)).2 < 0)) := by
  have hd := dualHeight_pos hH
  simp only [holoMap_doubleTurn]
  obtain ⟨⟨r₁, r₂⟩, hleft⟩ := turnStrip_edges hH (t := t)
  have hm : ∀ {s : ℝ}, ((s, t) : ℝ × ℝ) ∈ Punctured.puncturedStrip ({0, H} : Finset ℝ) →
      holoMap (turnStrip H) (s, t) ∈ Punctured.puncturedStrip ({0, dualHeight H} : Finset ℝ) :=
    fun hx => mapsTo_turnStrip_puncturedStrip hH hx
  constructor
  · have hx : ((1, t) : ℝ × ℝ) ∈ Punctured.puncturedStrip ({0, H} : Finset ℝ) := by
      rw [← rectangleStrip_eq, mem_rectangleStrip]
      exact ⟨⟨zero_le_one, le_rfl⟩, fun h => absurd h one_ne_zero⟩
    obtain ⟨-, hl⟩ := turnStrip_edges hd (t := (holoMap (turnStrip H) (1, t)).2)
    have hp : ((0, (holoMap (turnStrip H) (1, t)).2) : ℝ × ℝ) =
        holoMap (turnStrip H) (1, t) := Prod.ext r₁.symm rfl
    rw [hp] at hl
    have := (hl (hm hx)).1 r₂
    rwa [dualHeight_dualHeight hH] at this
  intro hx
  obtain ⟨hlo, hmid, hhi⟩ := hleft hx
  refine ⟨fun ht => ?_, fun ht ht' => ?_, fun ht => ?_⟩
  · obtain ⟨e, e₁, e₂⟩ := hlo ht
    obtain ⟨-, hl⟩ := turnStrip_edges hd (t := (holoMap (turnStrip H) (0, t)).2)
    have hp : ((0, (holoMap (turnStrip H) (0, t)).2) : ℝ × ℝ) =
        holoMap (turnStrip H) (0, t) := Prod.ext e.symm rfl
    rw [hp] at hl
    have := (hl (hm hx)).2.1 e₁ e₂
    rwa [dualHeight_dualHeight hH] at this
  · obtain ⟨e, e₁⟩ := hmid ht ht'
    obtain ⟨-, hl⟩ := turnStrip_edges hd (t := (holoMap (turnStrip H) (0, t)).2)
    have hp : ((0, (holoMap (turnStrip H) (0, t)).2) : ℝ × ℝ) =
        holoMap (turnStrip H) (0, t) := Prod.ext e.symm rfl
    rw [hp] at hl
    exact (hl (hm hx)).2.2 e₁
  · obtain ⟨hr, -⟩ := turnStrip_edges hd (t := (holoMap (turnStrip H) (0, t)).2)
    have hp : ((1, (holoMap (turnStrip H) (0, t)).2) : ℝ × ℝ) =
        holoMap (turnStrip H) (0, t) := Prod.ext (hhi ht).symm rfl
    rwa [hp] at hr

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {J : RectangleFields S d}
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ Ψ' : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ}

/-- **The change between the readings of a rectangle and of its double turn** at one height is
bounded along the sections, with bounded inverse, in an extension of the double turn. -/
theorem exists_doubledReading (hh : 1 / 5 ≤ H) {ξ ξ' : RectangleW d hh}
    (hr : IsRectangleReading a b c e J q hh Φ Ψ 0 ξ)
    (hr' : IsRectangleReading c e a b (turnedFamily (turnedFamily J)) (turnPair (turnPair q)) hh
      Φ' Ψ' 0 ξ') :
    ∃ (x y z v : SymmetricProductSpace S d) (V V' : Set ((ℝ × ℝ) × (Fin d → ℂ)))
      (W W' : Set ((ℝ × ℝ) × SymmetricProductSpace S d)) (ρ ρ' R R' : ℝ) (O : Set (ℝ × ℝ))
      (g : ℝ × ℝ → ℝ × ℝ),
      IsRectangleChart (torus fun i => range (a i)) (torus fun i => range (b i))
        (torus fun i => range (c i)) (torus fun i => range (e i)) H x y z v Φ Ψ V W ρ R ∧
      IsRectangleChart (torus fun i => range (c i)) (torus fun i => range (e i))
        (torus fun i => range (a i)) (torus fun i => range (b i)) H z v x y Φ' Ψ' V' W' ρ' R' ∧
      IsOpen O ∧ ContDiffOn ℝ ∞ g O ∧
      EqOn g (holoMap (doubleTurn H)) (Punctured.puncturedStrip ({0, H} : Finset ℝ)) ∧
      (∃ r < ρ, ∀ p, ‖Punctured.rep ξ p‖ ≤ r) ∧ (∃ r < ρ', ∀ p, ‖Punctured.rep ξ' p‖ ≤ r) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, ∀ u w, J (H, ζ) u (J (H, ζ) u w) = -w) ∧
      ContDiffOn ℝ ∞ (Punctured.rep (doubleSections hh ξ)) (interior strip) ∧
      ContDiffOn ℝ ∞ (Punctured.rep ξ') (interior strip) ∧
      rectangleEquation H Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, 0), ξ) = 0 ∧
      Punctured.IsBoundedChange (fun p => Φ (g p.1, p.2)) Ψ'
          (Prod.fst ⁻¹' O ∩ (fun p : (ℝ × ℝ) × (Fin d → ℂ) => (g p.1, p.2)) ⁻¹' V) W'
          (doubleSections hh ξ) ξ' ∧
        (∀ p ∈ GLUA.transitionDomain (fun p => Φ (g p.1, p.2))
            (Prod.fst ⁻¹' O ∩ (fun p : (ℝ × ℝ) × (Fin d → ℂ) => (g p.1, p.2)) ⁻¹' V) W',
          (Punctured.fibreField (GLUA.transition (fun p => Φ (g p.1, p.2)) Ψ') p).IsInvertible) ∧
        ∃ B : ℝ, ∀ x ∈ interior strip,
          let F := fun p =>
            (Punctured.fibreField (GLUA.transition (fun p => Φ (g p.1, p.2)) Ψ') p).inverse
          let p := (x, Punctured.rep (doubleSections hh ξ) x)
          ‖F p‖ ≤ B ∧ ‖(fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B ∧
            Punctured.scale ({0, H} : Finset ℝ) x *
              ‖(fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B := by
  have hH := pos_of_fifth_le hh
  obtain ⟨x, y, z, v, V, W, ρ, R, hsm, hc, hq, -, hs, h0⟩ := hr
  obtain ⟨x', y', z', v', V', W', ρ', R', hsm', hc', hq', -, hs', -⟩ := hr'
  rw [add_zero] at hq
  have he := fun m => (apply_rectangleVertex hsm'.2.1 m).symm.trans
    (apply_rectangleVertex (u := (turnPair (turnPair q)).2)
      (boundaryIn_turn (dualHeight_pos hsm.1) (boundaryIn_turn hsm.1 hsm.2.1)) m)
  obtain rfl : x' = z := he 0
  obtain rfl : y' = v := he 1
  obtain rfl : z' = x := he 2
  obtain rfl : v' = y := he 3
  obtain ⟨O, g, hO, hsub, hg, hgc⟩ := exists_extension_doubleTurn hH
  have hξ := hs.exists_norm_le
  have hξ' := hs'.exists_norm_le
  have hball : ∀ h : ℝ, ball (0 : ℂ) 1 ⊆ closedBall 0 1 \ rectangleCorners h := fun h w hw =>
    ⟨ball_subset_closedBall hw, Set.disjoint_left.1 (disjoint_ball_rectangleCorners h) hw⟩
  have hsξ : ContDiffOn ℝ ∞ (Punctured.rep ξ) (interior strip) :=
    (hc.contDiffOn_rep_band hs (contMDiffOn_stripForm_openStrip
      (hsm.2.2.smooth.mono (hball _)))).mono Punctured.interior_strip_eq_openStrip.subset
  have hsξ' : ContDiffOn ℝ ∞ (Punctured.rep ξ') (interior strip) :=
    (hc'.contDiffOn_rep_band hs' (contMDiffOn_stripForm_openStrip
      (hsm'.2.2.smooth.mono (hball _)))).mono Punctured.interior_strip_eq_openStrip.subset
  have hT := isEndShift_doubleTurn hH
  have hrep : ∀ p ∈ Punctured.puncturedStrip ({0, H} : Finset ℝ),
      Punctured.rep (doubleSections hh ξ) p = Punctured.rep ξ (holoMap (doubleTurn H) p) :=
    fun p hp => rep_doubleSections ξ hp
  have hsη : ContDiffOn ℝ ∞ (Punctured.rep (doubleSections hh ξ)) (interior strip) :=
    (hsξ.comp ((hg.mono (Punctured.interior_strip_subset.trans hsub)).congr
      fun p hp => (hgc (Punctured.interior_strip_subset hp)).symm) hT.mapsTo_interior).congr
        fun p hp => hrep p (Punctured.interior_strip_subset hp)
  have heq : ∀ p ∈ Punctured.puncturedStrip ({0, H} : Finset ℝ),
      Φ' (p, Punctured.rep ξ' p) =
        Φ (holoMap (doubleTurn H) p, Punctured.rep ξ (holoMap (doubleTurn H) p)) := fun p hp => by
    rw [← (isBandSection_zero.1 hs').2 p (rectangleStrip_eq H ▸ hp),
      stripForm_turnPair_twice hH hq hp]
    exact (isBandSection_zero.1 hs).2 _ (rectangleStrip_eq H ▸ hT.mapsTo hp)
  refine ⟨z', v', x', y', V, V', W, W', ρ, ρ', R, R', O, g, hc, hc', hO, hg, hgc, hξ, hξ',
    fun ζ hζ u w => by simpa [hq] using hsm.2.2.sq ζ hζ u w, hsη, hsξ', h0,
    isBoundedChange_endShift hT hc hc' (fun m => by fin_cases m <;> rfl) hO hsub hg hgc ?_ hrep
      hξ hξ' heq⟩
  rintro ⟨s, t⟩ hp he
  obtain ⟨⟨r, r₁, r₂⟩, hleft⟩ := doubleTurn_edges hH (t := t)
  rcases he with hs | hs <;> obtain rfl : s = _ := hs
  · obtain ⟨hlo, hmid, hhi⟩ := hleft hp
    obtain ⟨h0, h1⟩ := (mem_rectangleStrip.1 (rectangleStrip_eq H ▸ hp)).2 rfl
    rcases h0.lt_or_gt with ht | ht
    · obtain ⟨e₀, e₁⟩ := hlo ht
      refine ⟨torus fun i => range (e i), ?_, hc'.edge_lower t ht⟩
      rw [← Prod.mk.eta (p := holoMap (doubleTurn H) (0, t)), e₀]
      exact hc.edge_upper _ e₁
    rcases h1.lt_or_gt with ht' | ht'
    · refine ⟨torus fun i => range (a i), ?_, hc'.edge_middle t ht ht'⟩
      rw [← Prod.mk.eta (p := holoMap (doubleTurn H) (0, t)), hmid ht ht']
      exact hc.edge_one _
    · obtain ⟨e₀, e₁⟩ := hhi ht'
      refine ⟨torus fun i => range (b i), ?_, hc'.edge_upper t ht'⟩
      rw [← Prod.mk.eta (p := holoMap (doubleTurn H) (0, t)), e₀]
      exact hc.edge_lower _ e₁
  · refine ⟨torus fun i => range (c i), ?_, hc'.edge_one t⟩
    rw [← Prod.mk.eta (p := holoMap (doubleTurn H) (1, t)), r]
    exact hc.edge_middle _ r₁ r₂

end FloerTheory.RectangleSigns

end
