/-
The collared set of the cores of disjoint bands and the official multicurve with its collar.
-/
import Canon.Lemmas.Links2.Proofs.DehnTwist.AnnularBand
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandsCut
import Canon.Published2.CollaredMulticurve

/-!
# The cores of disjoint bands with their collar

`Canon.bandsCut` makes the union of the cores of finitely many disjoint open bands into a collared
set.  The official multicurve `Published2.CollaredMulticurve.curves` and its collar
`Published2.CollaredMulticurve.bicollar` are made from closed bands.  For the closed parts of the
open bands between the heights `-1` and `1` both give the same set and the same collar, up to the
scale of the collar parameter.

## Main results

* `Published2.Links.DehnTwist.range_curves_closedBands`: the sets agree.
* `Published2.Links.DehnTwist.bandsCut_collar_eq`: the collars agree.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.DehnTwist

open Published2.CollaredMulticurve
open Published2.DehnTwist (AnnularBand)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [T2Space M] {ι : Type*} {band : ι → ℝ × ℝ → M} {n : ℕ}

/-- The closed parts, between the heights `-1` and `1`, of a numbered family of open bands. -/
def closedBands (hb : ∀ c, Canon.IsAnnularBand (𝓡 2) (band c)) (σ : Fin n ≃ ι) (i : Fin n) :
    AnnularBand (𝓡 2) M :=
  closedBand (hb (σ i)) (a := -1) (b := 1) (by norm_num)

/-- The closed parts in the coordinates of the open bands. -/
theorem closedBands_exp (hb : ∀ c, Canon.IsAnnularBand (𝓡 2) (band c)) (σ : Fin n ≃ ι) (i : Fin n)
    (x : ℝ) (t : Icc (0 : ℝ) 1) :
    closedBands hb σ i (Circle.exp (2 * Real.pi * x), t) = band (σ i) (x, 2 * t - 1) :=
  (closedBand_apply (hb (σ i)) _ x t).trans (congrArg (band (σ i)) (Prod.ext rfl (by ring)))

/-- The official multicurve in the coordinates of the open bands. -/
theorem curves_closedBands (hb : ∀ c, Canon.IsAnnularBand (𝓡 2) (band c)) (σ : Fin n ≃ ι)
    (i : Fin n) (x : ℝ) :
    curves (closedBands hb σ) (i, Circle.exp (2 * Real.pi * x)) = band (σ i) (x, 0) :=
  (closedBands_exp hb σ i x _).trans (congrArg (band (σ i)) (Prod.ext rfl (by norm_num)))

/-- Closed parts of disjoint open bands are disjoint. -/
theorem pairwise_closedBands (hb : ∀ c, Canon.IsAnnularBand (𝓡 2) (band c)) (σ : Fin n ≃ ι)
    (hd : Pairwise (Disjoint on fun c => range (band c))) :
    Pairwise fun i j => Disjoint (range (closedBands hb σ i)) (range (closedBands hb σ j)) := by
  have h : ∀ i, range (closedBands hb σ i) ⊆ range (band (σ i)) := fun i => by
    rintro _ ⟨⟨z, t⟩, rfl⟩
    obtain ⟨x, rfl⟩ := Circle.exp_surjective z
    refine ⟨(x / (2 * Real.pi), 2 * t - 1), ?_⟩
    rw [← closedBands_exp hb σ, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  exact fun i j hij => (hd (σ.injective.ne hij)).mono (h i) (h j)

/-- The union of the cores of finitely many open bands is the image of the official multicurve of
their closed parts. -/
theorem range_curves_closedBands (hb : ∀ c, Canon.IsAnnularBand (𝓡 2) (band c)) (σ : Fin n ≃ ι)
    {S : Set M} (hS : ∀ y, y ∈ S ↔ ∃ c x, band c (x, 0) = y) :
    range (curves (closedBands hb σ)) = S := by
  ext y
  rw [hS]
  constructor
  · rintro ⟨⟨i, z⟩, rfl⟩
    obtain ⟨x, rfl⟩ := Circle.exp_surjective z
    refine ⟨σ i, x / (2 * Real.pi), ?_⟩
    rw [← curves_closedBands hb σ, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  · rintro ⟨c, x, rfl⟩
    refine ⟨(σ.symm c, Circle.exp (2 * Real.pi * x)), ?_⟩
    rw [curves_closedBands, σ.apply_symm_apply]

/-- **The collars agree.**  The collar of the proofs along the cores of disjoint open bands is the
official collar of the multicurve of their closed parts between the heights `-1` and `1`; the
collar parameter `t` of the official one corresponds to the height `2 σ(t) - 1`, where `σ` is the
logistic function. -/
theorem bandsCut_collar_eq [Finite ι] (hb : ∀ c, Canon.IsAnnularBand (𝓡 2) (band c))
    (hd : Pairwise (Disjoint on fun c => range (band c))) {S : Set M}
    (hS : ∀ y, y ∈ S ↔ ∃ c x, band c (x, 0) = y) (σ : Fin n ≃ ι) (u : Fin n × Circle) (t : ℝ) :
    (Canon.bandsCut hb hd hS).collar (⟨curves (closedBands hb σ) u,
        range_curves_closedBands hb σ hS ▸ mem_range_self u⟩, 2 * Real.sigmoid t - 1) =
      (bicollar (closedBands hb σ) (pairwise_closedBands hb σ hd)).toFun (u, t) := by
  obtain ⟨i, z⟩ := u
  obtain ⟨x, hx⟩ := Circle.exp_surjective z
  obtain rfl : Circle.exp (2 * Real.pi * (x / (2 * Real.pi))) = z := by
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hx]
  have h : band (σ i) (x / (2 * Real.pi), 0) ∈ S := (hS _).2 ⟨σ i, _, rfl⟩
  have hz := curves_closedBands hb σ i (x / (2 * Real.pi))
  refine (congrArg (fun y => (Canon.bandsCut hb hd hS).collar (y, 2 * Real.sigmoid t - 1))
    (Subtype.ext hz : _ = (⟨_, h⟩ : S))).trans ?_
  exact (Canon.bandsCut_collar hb hd hS _ _ _ h).trans
    (closedBands_exp hb σ i _ (unitInterval.sigmoid t)).symm

end Published2.Links.DehnTwist
