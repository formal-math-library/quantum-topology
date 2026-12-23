/-
A second handle below a foot of the first one, on the same band.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.FootPush
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SecondHandle

/-!
# A second handle below a foot of the first one

A band runs through the second foot of a handle, at the place `(1 / 4, 0)`. The second handle stands
on the same band, with feet at `(0, -1)` and `(1 / 2, -1)`. Half a turn of the band near the second
handle exchanges its feet and keeps the foot of the first one. An arch joins the feet of the second
handle through the foot of the first one.

## Main definitions

* `FurtherProofs.FloerNaturality.Cut.Dual.HasWindow`: the arc of a dual circle meets a part of the
  band in the foot only;
* `FurtherProofs.FloerNaturality.Cut.IsStacked`: the two handles on the band;
* `FurtherProofs.FloerNaturality.Cut.IsHalfTurn`: half a turn near the second handle;
* `FurtherProofs.FloerNaturality.Cut.IsArch`: an arc from foot to foot through the foot of the
  first handle.
-/

noncomputable section

open Set Filter Topology Canon
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality.Cut

open BasedSurface

/-- The band runs through the second foot of the handle, off the basepoint and the first foot, and
near that foot the arc of the dual circle is on its upper side. -/
structure Dual.HasWindow {F : BasedSurface} {L : Cut F} (d : L.Dual) (B : ℝ × ℝ → L.base) :
    Prop where
  isAnnularBand : IsAnnularBand (𝓡 2) B
  range_subset : range B ⊆ L.offFoot
  apply_foot : B (1 / 4, 0) = L.cap.disc₂ 0
  arc_inter : d.arc ∩ B '' (Icc 0 (1 / 2) ×ˢ Icc (-2) 0) = {(L.cap.disc₂ 0 : L.base)}

/-- Off the core the band misses the feet of the first handle. -/
theorem band_notMem_centres {F : BasedSurface} {L : Cut F} {B : ℝ × ℝ → L.base}
    (hB : IsAnnularBand (𝓡 2) B) (hs : range B ⊆ L.offFoot) (hq : B (1 / 4, 0) = L.cap.disc₂ 0)
    {p : ℝ × ℝ} (hp : p.2 ≠ 0) : B p ∉ L.cap.centres := by
  rintro (h | h)
  · exact (hs ⟨p, rfl⟩).2 h
  · exact hp (hB.injective_mod _ _ (h.trans hq.symm)).1

variable {F : BasedSurface} {K K' : Cut F} {L' : Cut K.base} {L : Cut K'.base}
  {h : Diffeo L'.base L.base} {B : ℝ × ℝ → L.base}

variable (K K' L' L h B) in
/-- **Two handles on one band.** The band is on the surface without handles. The second foot of the
first handle `K` is at the place `(1 / 4, 0)`, and the feet of the second handle `K'` are at the
places `(0, -1)` and `(1 / 2, -1)`. -/
structure IsStacked : Prop where
  isSquare : K.IsSquare K' L' L h
  isAnnularBand : IsAnnularBand (𝓡 2) B
  range_subset : range B ⊆ L.offFoot
  apply_foot : B (1 / 4, 0) = L.cap.disc₂ 0
  isBelow : K'.IsBelow L B
  disjoint_centres : Disjoint K.cap.centres L'.curve.range
  disjoint_centres' : Disjoint K'.cap.centres L.curve.range
  eventually_disc (b : Bool) : ∀ᶠ v in 𝓝 0, h (L'.cap.toFun (K.disc b v)) = L.disc b v
  eventually_disc' (b : Bool) : ∀ᶠ v in 𝓝 0, h (L'.disc b v) = B (foot b (-1) v)

variable (K K' L' L h B) in
/-- **Half a turn near the second handle**, on the surface with both handles (`g`), with one of them
(`g₁` and `g₂`), and with none (`r`): on the band it turns the circle at height `s` by `ρ s`. -/
structure IsHalfTurn (g : Diffeo F F) (g₁ : Diffeo K.base K.base) (g₂ : Diffeo K'.base K'.base)
    (r : Diffeo L.base L.base) (ρ : ℝ → ℝ) : Prop where
  induces₁ : K.Induces K g g₁
  induces₂ : K'.Induces K' g g₂
  induces : L.Induces L g₂ r
  induces' : L'.Induces L' g₁ (h.trans (r.trans h.symm))
  isTrivial₂ : g₂.IsTrivial
  isTrivial : r.IsTrivial
  continuous : Continuous ρ
  apply_band (x s : ℝ) : r (B (x, s)) = B (x + ρ s, s)
  eq_half : ∀ᶠ s in 𝓝 (-1), ρ s = 1 / 2
  eq_zero (s : ℝ) (hs : -(1 / 2) ≤ s) : ρ s = 0
  eventually_eq : ∀ z ∈ K.cap.centres, ∀ᶠ y in 𝓝 z, g₁ y = y

/-- **An arch** in the plane of the band: it leaves the feet `(0, -1)` and `(1 / 2, -1)` of the
second handle upwards and runs through the foot `(1 / 4, 0)` of the first one. -/
structure IsArch (a : ℝ → ℝ × ℝ) : Prop where
  continuous : Continuous a
  apply_zero : a 0 = (1 / 4, 0)
  left : ∀ᶠ r in 𝓝[>] 0, a (r - 1) = (0, r - 1)
  right : ∀ᶠ r in 𝓝[>] 0, a (1 - r) = (1 / 2, r - 1)
  mem (t : ℝ) (ht : t ∈ Ioo (-1) 1) : a t ∈ Icc 0 (1 / 2) ×ˢ Ioc (-1) 0

end FurtherProofs.FloerNaturality.Cut

end
