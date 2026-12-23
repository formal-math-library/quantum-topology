/-
Relations of the Temperley-Lieb category between drawn tangles.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DrawnLinks
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.NegligibleValues
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.RingValue

/-!
# Relations of drawn tangles

Tangles of the cylinder over a surface with banded points are drawn in the strips over the points,
and the drawings differ at one point only.  Every linear relation of their matchings in the
Temperley-Lieb category holds for their linear maps, each divided by its loop values, and so does
every relation modulo negligible elements.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.drawnMap`: the linear map of a drawn tangle.

## Main results

* `FurtherTheorems.GraphLikeBasis.sum_smul_drawnMap_eq_zero`
* `FurtherTheorems.GraphLikeBasis.sum_smul_drawnMap_eq_zero_of_isNegligible`
-/

noncomputable section

open BordismB Function Set GilmerMasbaum FurtherNotions.PointAction
open Canon (FramedLink PlanarMatching SkeinModule)
open Canon.TL (diagram IsNegligible)
open Canon.Skein (IsPositiveEmbedding)
open Canon.Skein.BoxAlgebra (AgreesOff IsPlanarOver)
open Canon.Skein.BoxAlgebra.TailEnds (stripTails stripTails_self)
open Canon.Skein.Encircling (rowLines)
open Canon.Skein.LineKink (Space)
open WRT (BandedPoints IsExtendedValue PointFilling)
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphLikeBasis

/-! ### Drawings in the wide coordinates -/

/-- In the wide coordinates a drawing is narrow. -/
theorem IsDrawing.abs_stripCoord_lt {m n q : ℕ} {D : PlanarMatching m n} {T : Set (ℝ × ℝ)}
    (h : IsDrawing D q T) : ∀ z ∈ stripCoord '' T, |z.1| < 1 := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨h1, h2⟩ := abs_lt.1 (h.over_interval z hz)
  exact abs_lt.2 ⟨by simp only [stripCoord]; linarith, by simp only [stripCoord]; linarith⟩

/-- The straight drawing in the wide coordinates, with its tails. -/
theorem stripCoord_strandLines (n : ℕ) :
    stripCoord '' strandLines n (Icc (-2) 9) ∪ stripTails (ringRow n) (ringRow n) =
      rowLines (ringRow n) := by
  ext z
  constructor
  · rintro (⟨w, ⟨-, r, hr⟩, rfl⟩ | ⟨-, r, hr⟩ | ⟨-, r, hr⟩)
    exacts [⟨r, eq_ringRow_iff.1 (by simp only [stripCoord, hr]; ring)⟩, ⟨r, hr⟩, ⟨r, hr⟩]
  · rintro ⟨r, hr⟩
    rcases le_total z.2 (-1) with h | h
    · exact .inr (.inl ⟨h, r, hr⟩)
    rcases le_total 1 z.2 with h' | h'
    · exact .inr (.inr ⟨h', r, hr⟩)
    · exact .inl ⟨(3 + 24 * z.1, 7 / 2 + 11 / 2 * z.2), ⟨⟨by linarith, by linarith⟩, r,
        eq_ringRow_iff.2 hr⟩, Prod.ext (by simp [stripCoord]) (by simp [stripCoord]; ring)⟩

/-! ### Relations -/

variable {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
  {S : ExtendedSurface} {B : BandedPoints S} {c c' : Fin B.count → ℕ}

/-- The linear map of a drawn tangle, which reads the drawings from above to below. -/
def drawnMap {T : Fin B.count → Set (ℝ × ℝ)} {V : Set (cylinder S.surface).carrier}
    (h : IsDrawnTangle B c c' T V) :
    RawSpace p A (B.recolour c') →ₗ[ℂ] RawSpace p A (B.recolour c) :=
  throughMap hp hA (M := FurtherNotions.QuantumAction.cylinder S) h.isThrough

variable (i : Fin B.count) {ι : Type*} (s : Finset ι) (a : ι → ℂ)
  {T : ι → Fin B.count → Set (ℝ × ℝ)} {V : ι → Set (cylinder S.surface).carrier}
  (hV : ∀ j, IsDrawnTangle B c c' (T j) (V j)) (hT : ∀ j l, ∀ z ∈ T j l, z.2 ∈ Icc (-2 : ℝ) 9)
  (hoff : ∀ j j', ∀ l ≠ i, T j l = T j' l)
include hT hoff

/-- A relation of planar links of closed 3-manifolds holds for drawn tangles, whose drawings differ
at one point only. -/
theorem sum_smul_drawnMap_eq_zero_of (h : ∀ (E E' : ExtendedSurface) [IsEmpty E.surface.carrier]
    [IsEmpty E'.surface.carrier] (X : ExtendedBordismB E E')
    (ψ : Space → X.toBordismB.toOther.carrier)
    (L : ι → FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier),
    IsPositiveEmbedding (I := Canon.collarModel 2) X.toBordismB.toOther.orientation ψ →
    (∀ j, IsPlanarOver ψ (L j)
      (stripCoord '' T j i ∪ stripTails (ringRow (c i)) (ringRow (c' i)))) →
    (∀ j j', AgreesOff ψ (L j) (L j')) →
    ∃ Φ : SkeinModule (I := Canon.collarModel 2) X.toBordismB.toOther.orientation ℂ A →ₗ[ℂ] ℂ,
      (∀ (K : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) (z : ℂ),
        IsExtendedValue p A X K z → z = Φ (SkeinModule.mk (I := Canon.collarModel 2)
          X.toBordismB.toOther.orientation ℂ A (X.toBordismB.toOtherLink K))) ∧
      ∑ j ∈ s, a j • Φ (SkeinModule.mk (I := Canon.collarModel 2)
        X.toBordismB.toOther.orientation ℂ A (L j)) = 0) :
    ∑ j ∈ s, a j • drawnMap hp hA (hV j) = 0 := by
  refine raw_hom_ext fun F => ?_
  obtain ⟨WZ, j₁, j₂, hj⟩ := ExtendedBordismB.exists_extendedGluing F.2.1
    (FurtherNotions.QuantumAction.cylinder S)
  let G : ι → PointFilling (B.recolour c) := fun j =>
    ⟨F.1, WZ, _, (hV j).isThrough.isTangle hj⟩
  have hG : ∀ j, drawnMap hp hA (hV j) (rawMk p A F) = rawMk p A (G j) := fun j =>
    throughMap_rawMk hp hA _ _ hj rfl
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, hG, LinearMap.zero_apply]
  refine (sum_smul_rawMk_eq hp hA (s' := (∅ : Finset ι)) (b := a) (G := G) fun t => ?_).trans
    Finset.sum_empty
  obtain ⟨X, g₁, g₂, hX⟩ := ExtendedBordismB.exists_extendedGluing WZ t.2.1
  obtain ⟨ψ, L, hψ, hLs, hLp, hout⟩ := exists_drawnLinks i hV hT hoff F t WZ hj hX
  have := F.1.2
  have := t.1.2
  obtain ⟨ev, hev, h0⟩ := h _ _ X ψ L hψ hLp hout
  refine (Finset.sum_congr rfl fun j _ => ?_).trans (h0.trans Finset.sum_empty.symm)
  rw [smul_eq_mul, testValue_eq_of_isSwept (G := G j) hp hA hX hev (hLs j)]

variable {δ : ℂ} (hδ : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hδ0 : δ ≠ 0)
include hδ hδ0

/-- **Relations of drawn tangles.**  The matchings of the drawings satisfy a linear relation in the
Temperley-Lieb category. -/
theorem sum_smul_drawnMap_eq_zero {m n : ℕ} (hm : c i = m) (hn : c' i = n)
    {D : ι → PlanarMatching m n} {q : ι → ℕ} (hD : ∀ j, IsDrawing (D j) (q j) (T j i))
    (hz : ∑ j ∈ s, a j • diagram δ (D j) = 0) :
    ∑ j ∈ s, (a j * (δ ^ q j)⁻¹) • drawnMap hp hA (hV j) = 0 := by
  subst hm hn
  refine sum_smul_drawnMap_eq_zero_of hp hA i s _ hV hT hoff
    fun E E' _ _ X ψ L hψ hL hout => ?_
  obtain ⟨ev, hev⟩ := WRT.exists_skeinFunctional hp hA X
  refine ⟨ev, hev, ?_⟩
  have h := Canon.Skein.BoxAlgebra.sum_smul_mk_eq_zero hδ hδ0 (by simp [Module.finrank_prod]) hψ
    (fun r => (ringRow_spec (c i)).2 r |>.trans (by norm_num))
    (fun r => (ringRow_spec (c' i)).2 r |>.trans (by norm_num)) (ringRow_spec (c i)).1.injective
    (ringRow_spec (c' i)).1.injective s a (fun j _ => (hD j).abs_stripCoord_lt) (fun j _ => hL j)
    (fun j _ j' _ => hout j j') D (fun j _ => (hD j).isPlanarTangle_coord) hz
  simpa only [map_sum, map_smul, map_zero] using congrArg ev h

/-- **Negligible combinations of drawn tangles** are zero.  One of the drawings is straight. -/
theorem sum_smul_drawnMap_eq_zero_of_isNegligible (hodd : Odd p) {n : ℕ} (hm : c i = n)
    (hn : c' i = n) {j₀ : ι} (h₀ : T j₀ i = strandLines n (Icc (-2) 9))
    {D : ι → PlanarMatching n n} {q : ι → ℕ} (hD : ∀ j, IsDrawing (D j) (q j) (T j i))
    (hz : IsNegligible (∑ j ∈ s, a j • diagram δ (D j))) :
    ∑ j ∈ s, (a j * (δ ^ q j)⁻¹) • drawnMap hp hA (hV j) = 0 := by
  refine sum_smul_drawnMap_eq_zero_of hp hA i s _ hV hT hoff
    fun E E' _ _ X ψ L hψ hL hout => ?_
  obtain ⟨ev, hev, h⟩ := exists_skeinFunctional_isNegligible hδ hδ0 hp hodd hA X
  rw [hm, hn] at hL
  refine ⟨ev, hev, h s a D hz hψ (fun r => (ringRow_spec n).2 r |>.trans (by norm_num))
    (ringRow_spec n).1 (L₀ := L j₀) (by rw [← stripCoord_strandLines, ← h₀]; exact hL j₀)
    fun j _ => ⟨_, (hD j).isPlanarTangle_coord, (hD j).abs_stripCoord_lt, ?_, hout j j₀⟩⟩
  rw [← stripTails_self]
  exact hL j

end FurtherTheorems.GraphLikeBasis
