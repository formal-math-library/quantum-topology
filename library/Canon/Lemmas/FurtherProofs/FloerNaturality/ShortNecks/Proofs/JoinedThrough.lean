/-
Joined paths, read through a diffeomorphism of diagrams.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.MarkedThrough
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PositiveDatum

/-!
# Joined paths on the surface of another diagram

A diffeomorphism between the surfaces of two diagrams that matches their circles and basepoints
carries paths whose discs have positive index, and curves of them, from the one to the other.

## Main results

* `FurtherProofs.FloerNaturality.isPositivePath_through`: the paths.
* `FurtherProofs.FloerNaturality.PositiveDatum.IsJoined.through`: joined paths.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.SymFamily
open FloerTheory.BorderedUniqueness FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

variable {P Q : PointedDiagram} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface}
  (hΦ : IsOrientationPreservingOn Φ univ) (hd : Q.d = P.d)
  (hl : (range fun i => range (Φ ∘ P.lower i)) = range (range ∘ Q.lower))
  (hu : (range fun i => range (Φ ∘ P.upper i)) = range (range ∘ Q.upper))
  {S : Set P.Generator} {T : Set Q.Generator}
  (hS : ∀ x ∈ S, ∀ y : P.Generator, Nonempty (Degeneration.Cls P.lower P.upper x y) → y ∈ S)
  (hT : ∀ x ∈ S, ∃ y ∈ T, Carries Φ x.1 y.1)

include hl hu hS hT

/-- **Paths whose discs have positive index are carried** by a diffeomorphism of diagrams. -/
theorem isPositivePath_through {Y : MarkedSurface Q.Surface}
    {J : EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Y.Carrier Q.d)}
    (hJ : IsPositivePath (D := markedDiagram Q Y) (markedGenerator Q Y '' T) J) :
    IsPositivePath (D := markedDiagram P (markedThrough ⟨Q.Surface, Φ, hΦ⟩ Y))
      (markedGenerator P (markedThrough ⟨Q.Surface, Φ, hΦ⟩ Y) '' S)
      (castPath (S := Y.Carrier) hd J) := by
  refine ⟨isClassClosed_marked _ hS, ?_⟩
  obtain ⟨g', k', d', hd1', hd0', S', hS', lo', up', w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := Q
  obtain rfl : d' = P.d := hd
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin P.d), ∀ i, range (Φ ∘ P.lower i) = range (lo' (π i)) :=
    exists_perm_of_range hld' P.lower_disjoint Φ.injective hl
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Equiv.Perm (Fin P.d), ∀ i, range (Φ ∘ P.upper i) = range (up' (ρ i)) :=
    exists_perm_of_range hud' P.upper_disjoint Φ.injective hu
  have hπ' : ∀ i, range (Y.map ∘ lo' i) = range (Y.map ∘ Φ ∘ P.lower (π.symm i)) := fun i => by
    rw [range_comp Y.map (Φ ∘ _), hπ, π.apply_symm_apply, ← range_comp]
  have hρ' : ∀ i, range (Y.map ∘ up' i) = range (Y.map ∘ Φ ∘ P.upper (ρ.symm i)) := fun i => by
    rw [range_comp Y.map (Φ ∘ _), hρ, ρ.apply_symm_apply, ← range_comp]
  have hA : torus (range ∘ fun i => Y.map ∘ lo' i) =
      torus (range ∘ fun i => Y.map ∘ Φ ∘ P.lower i) := torus_eq_of_perm hπ'
  have hB : torus (range ∘ fun i => Y.map ∘ up' i) =
      torus (range ∘ fun i => Y.map ∘ Φ ∘ P.upper i) := torus_eq_of_perm hρ'
  have hcar : ∀ {x : P.Generator} {x' : SymmetricProductSpace S' P.d}, Carries Φ x.1 x' →
      symmetricHomeomorph Y.map x' =
        (markedGenerator P (markedThrough ⟨S', Φ, hΦ⟩ Y) x).1 := fun {x x'} h =>
    ((map_through ⟨S', Φ, hΦ⟩ Y x.1).trans
      (congrArg (symmetricHomeomorph Y.map) (map_eq_of_carries h))).symm
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ φ μ hμ u ⟨hac, hw, rfl, hol⟩ hne
  obtain ⟨x', hx', hxx⟩ := hT x hx
  obtain ⟨y', hy', hyy⟩ := hT y hy
  have hw' : IsWhitneyDisk (torus (range ∘ fun i => Y.map ∘ lo' i))
      (torus (range ∘ fun i => Y.map ∘ up' i)) (symmetricHomeomorph Y.map x'.1)
      (symmetricHomeomorph Y.map y'.1) u := by
    rw [hA, hB, hcar hxx, hcar hyy]
    exact hw
  exact hJ.one_le _ (mem_image_of_mem _ hx') _ (mem_image_of_mem _ hy') (Quot.mk _ ⟨u, hw'⟩) μ
    (((isMaslovIndex_perm_iff hπ' hρ' (hcar hxx) (hcar hyy) hw hw').1 μ).2 hμ) u
    ⟨hac, hw', rfl, hol⟩ hne

/-- **Joined paths are carried** to joined paths, with any data. -/
theorem PositiveDatum.IsJoined.through (hw : ∀ m, Φ (P.w m) ∈ range Q.w) {p q : PositiveDatum T}
    (h : p.IsJoined q) {A A' : AnalyticData P}
    (hA : (markedData (markedThrough ⟨Q.Surface, Φ, hΦ⟩ p.surface) A).IsPath
      (castPath (S := p.surface.Carrier) hd p.path))
    (hA' : (markedData (markedThrough ⟨Q.Surface, Φ, hΦ⟩ q.surface) A').IsPath
      (castPath (S := q.surface.Carrier) hd q.path)) :
    PositiveDatum.IsJoined (S := S)
      ⟨_, A, _, hA, isPositivePath_through hΦ hd hl hu hS hT p.isPositive⟩
      ⟨_, A', _, hA', isPositivePath_through hΦ hd hl hu hS hT q.isPositive⟩ := by
  induction h generalizing A' with
  | refl => exact .single (.data _ A A' _ hA hA' _)
  | tail _ h ih =>
    cases h with
    | data X A₁ A₂ J h₁ h₂ hpos => exact ih hA'
    | curve c A₁ J hJ hJA t t' hpos =>
      obtain ⟨B, hB, hBc⟩ := exists_data_through hΦ hd hl hu hw A₁
      refine ((ih (hB _ _ (hJA t))).tail (.curve
        (fun t => markedThrough ⟨Q.Surface, Φ, hΦ⟩ (c t)) B
        (fun t => castPath (S := (c t).Carrier) hd (J t)) (fun t₀ => hBc _ _ (hJ t₀))
        (fun t => hB _ _ (hJA t)) t t' fun s hs => isPositivePath_through hΦ hd hl hu hS hT
          (hpos s hs))).tail (.data _ B A' _ _ hA' _)

end FurtherProofs.FloerNaturality
