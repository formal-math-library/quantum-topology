/-
Band slides of a short band sum.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.CarriedExit
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OtherCarried
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OtherExit
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidCarries
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidDeathRings
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidRingsExit
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidStages
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlideTopRings

/-!
# Band slides of a short band sum

A short band sum has a band, and the diagram a marking at it.  The cables of the two diagrams are
the straight level and the level of all caps, and the saddle between these two commutes with every
generator: with dots, with the annuli at the components off the band and with the rings that a
turnback of the slid component makes.

## Main results

* `FoamCat.exists_shortBandSlides`: **band slides exist for every short band sum**.
-/

open CategoryTheory CategoryTheory.Limits BarNatan Diagram.Layered

attribute [local instance] FoamCat.Indization.preadditive FoamCat.Indization.linear

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] [CharZero k]

/-- **Band slides exist for every short band sum.** -/
theorem exists_shortBandSlides {n : ℕ} {u v : List Bool} {T T' : FramedTangle (n + 1) u v}
    {i : Fin (n + 1)} {J : Option (Fin (n + 1))} (h : IsShortBandSum T T' i J) :
    have := hasFiniteBiproducts_homotopyCategory
      (Mat_ (BarNatan.ShiftedDotted k (u.length + v.length))) (ComplexShape.up ℤ)
    ∃ (Φ Φ' : (Fin (n + 1) → ShiftedDottedTL k) ⥤
        TangleHomotopyCategory k (u.length + v.length)) (w : (Fin n → ℕ) → ℕ),
      IsSatelliteFunctor T Φ ∧ IsSatelliteFunctor T' Φ' ∧
        (∀ μ μ' : Fin n → ℕ, (∀ l, μ l % 2 = μ' l % 2) → w μ % 2 = w μ' % 2) ∧
          Nonempty (BandSlides i Φ' Φ w) := by
  obtain ⟨side, flip, j₀, d, path, z, w, posZ, posW, placeZ, placeY, F⟩ := exists_bandFrame h
  obtain ⟨M, hi, hJ⟩ := exists_siteMarking T F.w_at F.w_eq F.z_at F.z_eq F.slid_ne
  have hsite : ∀ (m : Fin (n + 1) → ℕ) (a : ℕ), a ≤ m i →
      M.IsBandSite m i a (min posZ posW) := fun _ _ ha => F.isBandSite M hi ha
  have hwidth := F.siteLevel_beside M hi
  obtain ⟨Φ, e, hΦ, he⟩ := M.exists_satellite k
  obtain ⟨Φ', e', hΦ', he'⟩ := (F.pushedMarking M hi hJ).exists_satellite k
  obtain ⟨θ₁, hcut, hdot₁⟩ := F.exists_topCuts (k := k) M hi hJ hsite hwidth
  obtain ⟨θ₀, hwin, hdot₀, hfam⟩ := TangleMarking.exists_slideCuts (k := k) hsite hwidth
  refine ⟨Φ, Φ', fun μ => cableBase (i.insertNth 0 μ) J, hΦ, hΦ',
    fun μ μ' hμ => cableBase_insertNth_mod_two i J hμ, ?_⟩
  refine TangleMarking.exists_bandSlides_of_squares hsite hwidth e e' hΦ.1 hΦ'.1 he he' θ₀ θ₁
    (TangleMarking.slideLevels hsite hwidth e e' θ₀ θ₁
      (TangleMarking.exists_slideBottom hsite hwidth he θ₀ hwin hdot₀)
      (TangleMarking.exists_slideTop hsite hwidth he' θ₁ hdot₁ ?_ ?_))
    (TangleMarking.fwdMap_slideLevels hsite hwidth e e' θ₀ θ₁ _ _) ?_ ?_
  · exact fun t μ => fun ha f hf R hR =>
      F.eqUpToUnit_topCuts_birth M hi hJ hsite hwidth θ₁ hcut t μ ha f hf R hR
  · exact fun t μ => fun ha f hf R hR =>
      F.eqUpToUnit_topCuts_death M hi hJ hsite hwidth θ₁ hcut t μ ha f hf R hR
  · exact F.exists_otherExit M hi hJ hsite hwidth θ₀ θ₁ hwin hcut (hΘ := hfam)
      (F.eqUpToUnit_otherAnnulus M hi hJ fun {g} hg {c} hci hcJ =>
        F.exists_otherCarried M hi hJ hg hci hcJ)
  · intro j hj g t μ a b hn m
    rcases g with ⟨⟩ | _ | _
    · exact ⟨1, fun _ => rfl, fun {Z} h' _ => (F.exists_slidDot M hi hJ hsite hwidth e e' he he'
        θ₀ θ₁ _ (TangleMarking.fwdMap_slideLevels hsite hwidth e e' θ₀ θ₁ _ _) hcut hfam j hj t μ
        a b hn m h').trans (by rw [Units.val_one, one_smul])⟩
    · exact F.exists_slidCup_of_rings M hi hJ hsite hwidth θ₀ θ₁ e e' hwin hcut
        (fun h => by subst h; exact F.hasBandSumRings M hi hJ k)
        (fun h => by subst h; exact F.reverseComponent.hasBandSumRings _ _ _ k)
        (fun _ => F.hasCarriedCups M hi hJ hsite hwidth θ₁ hcut) _ _ hΦ.1 he he' hj t μ a b hn m
    · exact F.exists_slidCap_of_rings M hi hJ hsite hwidth θ₀ θ₁ e e' hwin hcut
        (fun h => by subst h; exact F.hasBandSumRingDeaths M hi hJ)
        (fun h => by subst h; exact F.reverseComponent.hasBandSumRingDeaths _ _ _)
        (fun _ => F.hasCarriedCaps M hi hJ hsite hwidth θ₁ hcut) _ _ hΦ.1 hΦ'.1 he he' hj t μ a b
        hn m

end FoamCat

end
