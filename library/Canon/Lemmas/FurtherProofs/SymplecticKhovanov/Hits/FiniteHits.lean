/-
Finitely many of the discs between two points meet the zeros of a function.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.Turns
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.PairLimits
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ResidueLimit

/-!
# Finitely many hits

Let discs with conditions converge up to breaking, and let the degree fall by two along each of them
that meets the zeros of a function `E` on a segment of the strip.  Between two points whose degrees
differ by two there are only finitely many such discs, and they meet these zeros finitely often: the
zeros on a compact segment survive in the limit, so nothing breaks off.

## Main results

* `SeidelSmith.TendstoOnParts.exists_eq_zero`: the limit meets the zeros of a function.
* `SeidelSmith.HasLimits.finite_hits`: **finitely many hits**.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis SeidelSmith
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open scoped Manifold ContDiff Topology ENNReal unitInterval

noncomputable section

namespace SymplecticKhovanov

/-- The limit of discs that meet the zeros of a function on a compact part of the strip does so,
too. -/
theorem _root_.SeidelSmith.TendstoOnParts.exists_eq_zero {X W : Type*} [TopologicalSpace X]
    [MetricSpace W] {e : X → W} {u : ℕ → C(closedBall (0 : ℂ) 1, X)}
    {v : C(closedBall (0 : ℂ) 1, X)} (h : TendstoOnParts e u v) (he : Topology.IsInducing e)
    {E : X → ℂ} (hE : Continuous E) {K : Set ℂ} (hK : IsCompact K)
    (hK' : ∀ a ∈ K, a.re ∈ Ioo (0 : ℝ) 1)
    (hu : ∀ n, ∃ a ∈ K, planeForm E (stripForm (u n)) a = 0) :
    ∃ a ∈ K, planeForm E (stripForm v) a = 0 := by
  by_contra! hne
  have h1 : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝ˢ K, planeForm E (stripForm (u p.1)) p.2 ≠ 0 :=
    hK.mem_prod_nhdsSet_of_forall fun a ha => ((hE.tendsto _).comp
      (h.tendsto_stripForm he (hK' a ha))).eventually_ne (hne a ha)
  obtain ⟨n, hn⟩ := h1.curry.exists
  obtain ⟨a, ha, h0⟩ := hu n
  exact hn.self_of_nhdsSet a ha h0

variable {W : Type*} [MetricSpace W] {d k : ℕ} {X : Type} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  [T2Space X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {e : X → W} {deg : X → ℤ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {S Q : Set C(closedBall (0 : ℂ) 1, X)}
  {x z : ↥(Tα ∩ Tβ)}

/-- **Finitely many hits.**  Let the degree fall by two along each disc of `S` that meets the zeros
of `E` on a segment.  Between two points whose degrees differ by two, the discs with conditions meet
these zeros finitely often if each time they have a sign. -/
theorem _root_.SeidelSmith.HasLimits.finite_hits (h : HasLimits Tα Tβ J e deg 1 S S Q)
    (he : Topology.IsEmbedding e) (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
    (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥)
    (hG : ∀ χ, IsCutOut J χ G (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ))
    (hreg : ∀ χ, ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ,
      IsRegularOfIndex p Tα Tβ J (x : X) z w (k + 1) ∧ ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) G w ∧
          h.IsRegularAt p Tα Tβ J (x : X) z w)
    {E : X → ℂ} (hE : MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) E) {s₀ s₁ τ : ℝ} (hs₀ : 0 < s₀)
    (hs : s₀ < s₁) (hs₁ : s₁ < 1)
    (hdeg : ∀ y y' v, IsDiscBetween Tα Tβ J y y' v → v ∈ S →
      (∃ a ∈ Icc s₀ s₁ ×ℂ {τ}, planeForm E (stripForm v) a = 0) → deg y' + 2 ≤ deg y)
    (hxz : deg x - deg z = 2) {b b' : ℂ}
    (hhit : ∀ χ, ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ,
      0 < (planeForm E (stripForm w) ⟨s₀, τ⟩ / b).re ∧
      0 < (planeForm E (stripForm w) ⟨s₁, τ⟩ / b').re ∧
      ∀ a ∈ Icc s₀ s₁ ×ℂ {τ}, planeForm E (stripForm w) a = 0 →
        ∃ ε ≠ 0, HasHitSign o J χ G E a w ε) :
    {b : C(closedBall (0 : ℂ) 1, X) × I | b.1 ∈ S ∧ (b.2 : ℝ) ∈ Icc s₀ s₁ ∧
      IsDiscBetween Tα Tβ J (x : X) z b.1 ∧ E (stripForm b.1 (b.2, τ)) = 0}.Finite := by
  have hne : ∀ {z c : ℂ}, 0 < (z / c).re → z ≠ 0 := fun h h0 => by simp [h0] at h
  have hpass := fun χ (w : ↥(S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ)) =>
    (hG χ).exists_isPassage_hits (o := o) hp hp' hα hβ hT hJ hF h𝒥 (hreg χ) w hE hs₀ hs hs₁
      (hhit χ w w.2).2.2 (hne (hhit χ w w.2).1) (hne (hhit χ w w.2).2.1)
  -- the discs with a hit
  set S' := {v ∈ S | ∃ a ∈ Icc s₀ s₁ ×ℂ {τ}, planeForm E (stripForm v) a = 0}
  have hsub : S' ⊆ S := sep_subset _ _
  have hlim : HasLimits Tα Tβ J e deg 2 S' S' Q :=
    { hasChains := fun x hx z hz u hu => h.hasChains x hx z hz u fun n => ⟨hsub (hu n).1, (hu n).2⟩
      mem_of_tendsto := fun hu hv ht =>
        ⟨h.mem_of_tendsto (fun n => ⟨hsub (hu n).1, (hu n).2⟩) hv ht,
          ht.exists_eq_zero he.isInducing hE.continuous (isCompact_Icc.reProdIm isCompact_singleton)
            (fun a ha => ⟨hs₀.trans_le ha.1.1, ha.1.2.trans_lt hs₁⟩) fun n => (hu n).1.2⟩
      add_le := fun hv hv' => hdeg _ _ _ hv hv'.1 hv'.2
      mem_of_tendsto_translate := fun hu =>
        h.mem_of_tendsto_translate fun n => ⟨hsub (hu n).1, (hu n).2⟩
      lt := h.lt }
  have hfin := hlim.finite_discs (x := x) (z := z) hJ two_pos he hT hxz (fun _ hv _ => hv)
    fun χ w hw => by
      obtain ⟨hC, hM⟩ := (hG χ).isOrientingFamily_positiveCoordinates (o := o) hp hp' hα hβ hT hJ hF
        h𝒥 (hreg χ)
      obtain ⟨-, κ, Z, L, hκ, -⟩ := hpass χ ⟨w, hsub hw.1, hw.2⟩
      have h1 := (eventually_nhds_subtype_iff _ _ fun u => u ≠ w → ∀ t ∈ Icc (0 : ℝ) 1,
        planeForm E (stripForm u) (segmentPoint s₀ s₁ τ t) ≠ 0).1 ((hκ.eventually_ne_zero
          hM hC).mono fun u hu hne => hu fun h => hne (congrArg Subtype.val h))
      filter_upwards [nhdsWithin_mono _ (inter_subset_inter_left _ hsub) h1, self_mem_nhdsWithin]
        with u hu hu'
      by_contra hne
      obtain ⟨a, ha, h0⟩ := hu'.1.2
      obtain ⟨t, ht, rfl⟩ :=
        (Set.ext_iff.1 (image_segmentPoint hs τ fun _ => True) a).2 ⟨ha, trivial⟩
      exact hu hne t ht.1 h0
  refine .of_finite_fibers Prod.fst (hfin.subset ?_) ?_
  · rintro _ ⟨b, ⟨hb, hbs, hd, h0⟩, rfl⟩
    exact ⟨⟨hb, ⟨b.2, τ⟩, ⟨hbs, rfl⟩, h0⟩, hd⟩
  · rintro _ ⟨b, ⟨hb, -, hd, -⟩, rfl⟩
    refine .of_injOn (f := fun b => (⟨b.2, τ⟩ : ℂ)) ?_ ?_
      (hpass _ ⟨b.1, hb, (mem_moduliSpace_iff hJ.1 x.2 z.2).2 ⟨hd, rfl⟩⟩).1
    · rintro ⟨_, t⟩ ⟨⟨-, ht, -, h0⟩, rfl⟩
      exact ⟨⟨ht, rfl⟩, h0⟩
    · rintro c ⟨-, hc⟩ c' ⟨-, hc'⟩ h
      exact Prod.ext (hc.trans hc'.symm) (Subtype.ext (congrArg Complex.re h))

end SymplecticKhovanov
