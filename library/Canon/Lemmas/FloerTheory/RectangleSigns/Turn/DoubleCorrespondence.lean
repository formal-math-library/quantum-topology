/-
The isomorphisms between the readings of a rectangle and of its double turn, with the height, and
the coordinates of the doubly turned rectangles along curves of readings.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleColumn
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleConjugation
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.TurnCoordinate

/-!
# Corresponding linearisations at a rectangle and its double turn

Readings at one height of a rectangle and of the rectangle turned twice give isomorphisms under
which the derivatives in the height and the section correspond with the rate one of the height.
Along a curve of readings the coordinates of the doubly turned rectangles are differentiable.

## Main results

* `FloerTheory.RectangleSigns.exists_correspondence_doubleTurn`: **the correspondence**.
* `FloerTheory.RectangleSigns.exists_hasDerivAt_doubleCoordinate`: **the coordinate**.
-/

open Set Filter Metric MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open scoped Manifold ContDiff Topology Real ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {J : RectangleFields S d} {H : ℝ} {hh : 1 / 5 ≤ H}
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ Ψ' : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ}
  {x y z v x' y' z' v' : SymmetricProductSpace S d}
  {M M' : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
  {ξ ξ' : RectangleW d hh}

/-- The double turn keeps the open strip. -/
theorem holoMap_doubleTurn_mem {p : ℝ × ℝ} (hp : p ∈ openStrip) :
    holoMap (doubleTurn H) p ∈ openStrip := by
  rw [holoMap_doubleTurn]
  exact holoMap_turnStrip_mem (holoMap_turnStrip_mem hp)

/-- The change between the readings of a rectangle and of its double turn is defined. -/
theorem mem_turnDomain_doubleReading (hr : IsRectangleReading a b c e J q hh Φ Ψ 0 ξ)
    (hr' : IsRectangleReading c e a b (turnedFamily (turnedFamily J)) (turnPair (turnPair q)) hh
      Φ' Ψ' 0 ξ') :
    ∃ (V V' : Set ((ℝ × ℝ) × (Fin d → ℂ)))
      (W W' : Set ((ℝ × ℝ) × SymmetricProductSpace S d)),
      GLUA.IsChartFamily Φ Ψ V W ∧ GLUA.IsChartFamily Φ' Ψ' V' W' ∧
      ∀ p ∈ interior strip,
        ((p, holoMap (doubleTurn H) p), Punctured.rep ξ (holoMap (doubleTurn H) p)) ∈
            turnDomain Φ V W' ∧
          turnTransition Φ Ψ'
              ((p, holoMap (doubleTurn H) p), Punctured.rep ξ (holoMap (doubleTurn H) p)) =
            Punctured.rep ξ' p := by
  obtain ⟨_, _, _, _, _, _, _, _, -, -, hq, -⟩ := id hr
  exact mem_turnDomain_change hr hr' fun p hp => ⟨holoMap_doubleTurn_mem hp,
    stripForm_turnPair_twice (pos_of_fifth_le hh) (hq.trans (add_zero _))
      (Punctured.openStrip_subset_puncturedStrip hp)⟩

/-- **The correspondence.** -/
theorem exists_correspondence_doubleTurn (hS : IsRectangleSpace a b c e J x y z v M)
    (hS' : IsRectangleSpace c e a b (turnedFamily (turnedFamily J)) x' y' z' v' M')
    (hr : IsRectangleReading a b c e J q hh Φ Ψ 0 ξ)
    (hr' : IsRectangleReading c e a b (turnedFamily (turnedFamily J)) (turnPair (turnPair q)) hh
      Φ' Ψ' 0 ξ')
    (hF : (sliceLinearization (turnedFamily (turnedFamily J)) hh Φ' 0 ξ').IsFredholm) :
    ∃ (P : RectangleW d hh ≃L[ℝ] RectangleW d hh) (Q : RectangleE d H ≃L[ℝ] RectangleE d H)
      (Δ : RectangleW d hh),
      (∀ t η, Q (heightLinearization J hh Φ 0 ξ (t, η)) =
        heightLinearization (turnedFamily (turnedFamily J)) hh Φ' 0 ξ' (t, P η + t • Δ)) ∧
      (∀ η, ∀ p ∈ interior strip, Punctured.rep (P η) p = turnField Φ Ψ'
        ((p, holoMap (doubleTurn H) p), Punctured.rep ξ (holoMap (doubleTurn H) p))
        (Punctured.rep η (holoMap (doubleTurn H) p))) ∧
      ∀ f, ⇑(Q f) =ᵐ[puncturedMeasure ({0, H} : Finset ℝ)] fun p => turnField Φ Ψ'
        ((p, holoMap (doubleTurn H) p), Punctured.rep ξ (holoMap (doubleTurn H) p))
        (conjAction (rectangleLead H Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
            (holoMap (doubleTurn H) p) ((0, 0), Punctured.rep ξ (holoMap (doubleTurn H) p)))
          (changeFactor ({0, H} : Finset ℝ) {0, H} (doubleTurn H) (doubleDeriv H) p)
          (f (holoMap (doubleTurn H) p))) := by
  obtain ⟨P, Q, hPQ, hP, hQ⟩ := exists_doubleTurnConjugation hh hS hS' hr hr'
  obtain ⟨V, V', W, W', hf, hf', hdom⟩ := mem_turnDomain_doubleReading hr hr'
  have hQ' : ∀ f, ⇑(Q f) =ᵐ[puncturedMeasure ({0, H} : Finset ℝ)] fun p => turnField Φ Ψ'
      ((p, holoMap (doubleTurn H) p), Punctured.rep ξ (holoMap (doubleTurn H) p))
      (conjAction (rectangleLead H Φ (fun _ : EuclideanSpace ℝ (Fin 0) => J)
          (holoMap (doubleTurn H) p) ((0, 0), Punctured.rep ξ (holoMap (doubleTurn H) p)))
        (changeFactor ({0, H} : Finset ℝ) {0, H} (doubleTurn H) (doubleDeriv H) p)
        (f (holoMap (doubleTurn H) p))) := fun f => by
    filter_upwards [hQ f, Punctured.ae_mem_interior ({0, H} : Finset ℝ)] with p hp hpi
    rw [hp]
    refine (fibreDeriv_eq_iff hf hf' (hdom p hpi).1 (hdom p hpi).2).1 ?_
    obtain ⟨hm, e⟩ := hdom p hpi
    have hv := (hf'.right_inv _ hm.2).1
    rw [show Ψ' (p, Φ (holoMap (doubleTurn H) p,
      Punctured.rep ξ (holoMap (doubleTurn H) p))) = Punctured.rep ξ' p from e] at hv
    exact (hf'.isInvertible _ hv).self_apply_inverse _
  obtain ⟨Δ, hΔ⟩ := exists_heightLinearization_doubleTurn hh hS hS' hr hr'
    (by simpa [LinearMap.coe_range] using hF.isClosed_range)
    (P : RectangleW d hh →L[ℝ] RectangleW d hh) (Q : RectangleE d H →L[ℝ] RectangleE d H) hPQ hQ'
  exact ⟨P, Q, Δ, hΔ,
    fun η p hp => (fibreDeriv_eq_iff hf hf' (hdom p hp).1 (hdom p hp).2).1 (hP η p hp), hQ'⟩

/-- **The coordinate of the doubly turned rectangles along a curve of readings.** -/
theorem exists_hasDerivAt_doubleCoordinate {u : M}
    (hr : IsRectangleReading a b c e J u.1 hh Φ Ψ 0 ξ)
    (hr' : IsRectangleReading c e a b (turnedFamily (turnedFamily J)) (turnPair (turnPair u.1)) hh
      Φ' Ψ' 0 ξ')
    {γ : ℝ → ℝ × RectangleW d hh} {t : ℝ} {η : RectangleW d hh} {s₀ : ℝ}
    (hγ : HasDerivAt γ (t, η) s₀) (hγ₀ : γ s₀ = (0, ξ)) (α : ℝ) {p₁ : ℝ × ℝ}
    (hp₁ : p₁ ∈ interior strip) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) :
    ∃ (G : ℝ → ℝ) (m : ℝ), HasDerivAt G m s₀ ∧
      (∀ᶠ s in 𝓝 s₀, ∀ w : M, IsRectangleReading a b c e J w.1 hh Φ Ψ (γ s).1 (γ s).2 →
        rectangleCoordinate H Ψ' α p₁ ℓ (turnPair (turnPair w.1)) = G s) ∧
      (t = 0 → m = ℓ (turnField Φ Ψ'
        ((p₁, holoMap (doubleTurn H) p₁), Punctured.rep ξ (holoMap (doubleTurn H) p₁))
        (Punctured.rep η (holoMap (doubleTurn H) p₁)))) := by
  have hH := pos_of_fifth_le hh
  have hp : p₁ ∈ openStrip := Punctured.interior_strip_eq_openStrip ▸ hp₁
  obtain ⟨V, V', W, W', hf, hf', hdom⟩ := mem_turnDomain_doubleReading hr hr'
  obtain ⟨_, _, _, _, V₁, W₁, ρ, R, hsm, hc, hu, -, hs, -⟩ := hr
  rw [hu, add_zero] at hsm
  have hδ : HasDerivAt (fun s => (γ s).1) t s₀ := hγ.fst
  have hδ₀ : (γ s₀).1 = 0 := by rw [hγ₀]
  set τ : ℝ → ℝ := fun s => turnedTranslation H (γ s).1 with hτdef
  have hτ : HasDerivAt τ (-turnRate H * t) s₀ :=
    (hasDerivAt_turnedTranslation hH).comp_of_eq s₀ hδ hδ₀.symm
  have hτ₀ : τ s₀ = 0 := by simp [hτdef, hδ₀]
  set Y : ℝ → ℝ × ℝ := fun s => turnedBandPoint H ((γ s).1, p₁)
  have hY : HasDerivAt Y (fderiv ℝ (turnedBandPoint H) ((0 : ℝ), p₁) (t, 0)) s₀ :=
    ((contDiffAt_turnedBandPoint (k := H) (q := ((0 : ℝ), p₁)) hp).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq s₀ (hδ.prodMk (hasDerivAt_const s₀ p₁))
        (by rw [hδ₀])
  have hY₀ : Y s₀ = holoMap (turnStrip H) p₁ := by simp [Y, hδ₀, turnedBandPoint, bandPoint]
  have harg : Y s₀ + (0, -τ s₀) ∈ openStrip := by
    simpa [hY₀, hτ₀, Prod.mk_zero_zero] using holoMap_turnStrip_mem (k := H) hp
  set Z : ℝ → ℝ × ℝ := fun s => holoMap (turnStrip (dualHeight H)) (Y s + (0, -τ s))
  have hZ : HasDerivAt Z _ s₀ :=
    HasFDerivAt.comp_hasDerivAt (l := holoMap (turnStrip (dualHeight H)))
      (f := fun s => Y s + (0, -τ s)) s₀
      ((contDiffAt_holoMap_turnStrip (k := dualHeight H) harg).differentiableAt
        (by simp)).hasFDerivAt (hY.add ((hasDerivAt_const s₀ (0 : ℝ)).prodMk hτ.neg))
  have hZ₀ : Z s₀ = holoMap (doubleTurn H) p₁ := by
    simp [Z, hY₀, hτ₀, holoMap_doubleTurn, Prod.mk_zero_zero]
  have hy : Z s₀ ∈ openStrip := hZ₀ ▸ holoMap_doubleTurn_mem hp
  obtain ⟨p, m, hval, hpe, hm0⟩ := exists_hasDerivAt_movedValue hf hf' hγ hγ₀
    (p₁ := p₁) (Z := Z) hZ hy (by rw [hZ₀]; exact (hdom p₁ hp₁).1)
    (((contDiffOn_section hc hs hsm).mono
      Punctured.openStrip_subset_puncturedStrip).contDiffAt
        (isOpen_openStrip.mem_nhds hy) |>.differentiableAt (by simp))
  refine ⟨fun s => α * (H + (γ s).1) + ℓ (Ψ' (p₁, Φ (p s, Punctured.rep (γ s).2 (p s)))), _,
    ((hδ.const_add H).const_mul α).add (ℓ.hasFDerivAt.comp_hasDerivAt s₀ hval), ?_, fun ht => ?_⟩
  · filter_upwards [hpe] with s ⟨hps, hpZ⟩
    rintro w ⟨_, _, _, _, _, _, _, _, hsw, -, hw, -, hws, -⟩
    have hpos : 0 < H + (γ s).1 := hw ▸ hsw.1
    have hpb : bandPoint H (γ s).1 p₁ ∈ openStrip := ⟨hp.1, mem_univ _⟩
    show α * (turnPair (turnPair w.1)).1 + ℓ (Ψ' (p₁, stripForm (turnPair (turnPair w.1)).2
      (bandPoint H ((turnPair (turnPair w.1)).1 - H) p₁))) = _
    rw [fst_turnPair_twice hsw.1, hw, add_sub_cancel_left,
      stripForm_turnPair_twice hpos hw (Punctured.openStrip_subset_puncturedStrip hpb),
      holoMap_doubleTurn, show holoMap (turnStrip (H + (γ s).1)) (bandPoint H (γ s).1 p₁) = Y s from
        holoMap_turnStrip_add _, show dualHeight (H + (γ s).1) = dualHeight H + τ s by
        simp [hτdef, turnedTranslation], holoMap_turnStrip_add,
      show holoMap (turnStrip (dualHeight H)) (Y s + (0, -τ s)) = Z s from rfl, ← hpZ,
      hws.2 (p s) (openStrip_subset_rectangleStrip _ hps)]
  rw [hm0 ht (by simp [ht, Prod.mk_zero_zero]), hZ₀]
  simp [ht]

end FloerTheory.RectangleSigns

end
