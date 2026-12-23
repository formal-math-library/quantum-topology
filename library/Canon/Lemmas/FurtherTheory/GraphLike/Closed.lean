/-
Relative skeins without framed points are absolute skeins.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Classes
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.Relative.WithoutFramedPoints

/-!
# Relative skeins without framed points

A relative framed link of a region `N` without framed points consists of closed bands, so it is a
framed link of the manifold, and this gives a linear map to the absolute skein module.

## Main results

* `FurtherTheory.exists_linearMap_absolute`.
-/

open scoped ContDiff
open Set

noncomputable section

namespace FurtherTheory

open Skein

section Absolute

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W]
  [IsManifold I ∞ W] {N : Set W} {ξ : Fin 0 → ℝ → W}

/-- Without framed points there are no rectangles. -/
theorem isEmpty_rectangles {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) : IsEmpty (Fin m) :=
  ⟨fun j => (h.2.2.2.2.2.2.2.1 j).choose.elim0⟩

/-- Without framed points the bands alone make the link. -/
theorem union_arcSet_eq {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) : bandSet b ∪ arcSet a = bandSet b := by
  have := isEmpty_rectangles h
  exact union_eq_left.2 fun x ⟨j, _⟩ => isEmptyElim j

/-- A relative framed link without framed points is a framed link. -/
theorem exists_framedLink_of_isRelLink {L : Set W} (h : IsRelLink I N ξ L) :
    ∃ L' : FramedLink I W, (L' : Set W) = L := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := isRelLink_fin_zero_iff_directed.1 h
  exact ⟨⟨bandSet b, n, b, hp.1, rfl⟩, (union_arcSet_eq hp).symm⟩

open Classical in
/-- **Relative skeins without framed points map to absolute skeins**, the class of a link to the
class of that framed link. -/
theorem exists_linearMap_absolute (o : Manifold.Orientation I W) (N : Set W) (ξ : Fin 0 → ℝ → W)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ Φ : RelSkeinModule o N ξ R A →ₗ[R] SkeinModule o R A,
      ∀ (L : Set W) (L' : FramedLink I W), IsRelLink I N ξ L → (L' : Set W) = L →
        Φ (RelSkeinModule.mk o N ξ R A L) = SkeinModule.mk o R A L' := by
  let f : Set W → SkeinModule o R A := fun L =>
    if h : ∃ L' : FramedLink I W, (L' : Set W) = L then SkeinModule.mk o R A h.choose else 0
  have hf : ∀ L' : FramedLink I W, f L' = SkeinModule.mk o R A L' := fun L' => by
    have h : ∃ L'' : FramedLink I W, (L'' : Set W) = L' := ⟨L', rfl⟩
    simp only [f, dif_pos h, FramedLink.ext h.choose_spec]
  refine ⟨RelSkeinModule.lift f (fun L L' h => ?_) (fun Lp L0 Li h => ?_) (fun L L' h => ?_),
    fun L L' hL hL' => by rw [RelSkeinModule.lift_mk _ _ _ _ hL, ← hL', hf]⟩
  · obtain ⟨n, m, b, a, hb, -, hp, rfl, rfl⟩ := relBandIsotopic_fin_zero_iff_directed.1 h
    have h0 := hp 0 (left_mem_Icc.2 zero_le_one)
    have h1 := hp 1 (right_mem_Icc.2 zero_le_one)
    rw [union_arcSet_eq h0, union_arcSet_eq h1, show bandSet (b 0) =
        ((⟨bandSet (b 0), n, b 0, h0.1, rfl⟩ : FramedLink I W) : Set W) from rfl,
      show bandSet (b 1) =
        ((⟨bandSet (b 1), n, b 1, h1.1, rfl⟩ : FramedLink I W) : Set W) from rfl, hf, hf]
    exact SkeinModule.mk_eq_of_isotopic o R A
      (FramedLink.BandIsotopic.isotopic ⟨n, b, hb, fun u hu => (hp u hu).1, rfl, rfl⟩)
  · obtain ⟨Lp', hLp⟩ := exists_framedLink_of_isRelLink h.isRelLink_pos
    obtain ⟨h0, hi, φ, hφ, -, ⟨n, m, b, a, hp, e, hover, hunder⟩, hrest⟩ := h
    obtain ⟨L0', rfl⟩ := exists_framedLink_of_isRelLink h0
    obtain ⟨Li', rfl⟩ := exists_framedLink_of_isRelLink hi
    subst hLp
    have hp := isRelBandSystem_fin_zero_iff.1 hp
    rw [hf, hf, hf]
    have := isEmpty_rectangles hp
    exact SkeinModule.mk_skeinTriple o R A ⟨φ, hφ, ⟨n, b, hp.1, e.trans (union_arcSet_eq hp),
      hover.resolve_right fun ⟨j, _⟩ => isEmptyElim j,
      hunder.resolve_right fun ⟨j, _⟩ => isEmptyElim j⟩, hrest⟩
  · obtain ⟨hL, hL', φ, hφ, -, hd, e⟩ := h
    obtain ⟨K, rfl⟩ := exists_framedLink_of_isRelLink hL
    obtain ⟨K', rfl⟩ := exists_framedLink_of_isRelLink hL'
    rw [hf, hf]
    exact SkeinModule.mk_trivialUnion o R A ⟨φ, hφ, hd, e⟩

end Absolute

end FurtherTheory

end
