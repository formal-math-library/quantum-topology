import Canon.Lemmas.HigherFusion.Ribbon.Bun.Operators
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Stratified

/-!
# Curves in the strata of the fibres of a space over the simplex

A fibre of a space over the parameters and the simplex has two strata, the walls and their
complement.  The smooth curves in the strata of the fibres are natural in the space: isomorphisms
take them to each other, and for a restriction, to other parameters or to another simplex, they are
those of the space.

## Main definitions

* `HigherFusion.SmoothSpace.IsCurve`: the smooth curves in a stratum of a fibre, near the time `0`.

## Main results

* `HigherFusion.SmoothSpace.isCurve_iff`
* `HigherFusion.SmoothSpace.isCurve_pull`, `HigherFusion.SmoothSpace.isCurve_reindex`
* `HigherFusion.SmoothSpace.IsSmoothMap.isCurve`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

open ParameterSpace (cube IsSmooth)
open Region (unzipMap unzipMap_mem unzipMap_mem_Ioc)

variable {P Q : ParameterSpace} {k m n q : ℕ} {i j : Fin (n + 1)}

/-- The points over open strata are determined by their points of the simplex. -/
theorem overSimplex_injective {b : overCube P i} {b' : overCube P j} (hb : b.1 ∈ overStratum P i)
    (hb' : b'.1 ∈ overStratum P j) (h : overSimplex i b = overSimplex j b') :
    (⟨i, b⟩ : Σ j : Fin (n + 1), overCube P j) = ⟨j, b'⟩ := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  obtain rfl : i = j := Region.eq_of_mem_stratum (Region.cubeStratum i ⟨b.1.2, hb⟩).2
    ((congrArg (· ∈ Region.stratum j) h₂).mpr (Region.cubeStratum j ⟨b'.1.2, hb'⟩).2)
  have h₃ := congrArg Subtype.val ((Region.cubeStratum i).injective (a₁ := ⟨b.1.2, hb⟩)
    (a₂ := ⟨b'.1.2, hb'⟩) (Subtype.ext h₂))
  exact congrArg (Sigma.mk i) (Subtype.ext (Prod.ext h₁ h₃))

/-- Every point of the simplex lies in an open stratum. -/
theorem exists_overSimplex_eq (s : P.Point × stdSimplex ℝ (Fin (n + 1))) :
    ∃ (j : Fin (n + 1)) (b : overCube P j), b.1 ∈ overStratum P j ∧ overSimplex j b = s := by
  obtain ⟨j, hj⟩ : ∃ j, s.2 ∈ Region.stratum j := ⟨_, WalledBundle.last_eq_iff.1 rfl⟩
  obtain ⟨u, hu⟩ := (Region.cubeStratum j).surjective ⟨s.2, hj⟩
  exact ⟨j, ⟨(s.1, u.1), fun i => Ioc_subset_Icc_self (u.2 i)⟩, u.2,
    Prod.ext rfl (congrArg Subtype.val hu)⟩

/-- The places of a curve over the base `b` at the times in `U`. -/
def Plot.ofCurve (b : overCube P k) (U : Set ℝ) (γ : ℝ → Place) : Plot P k 1 :=
  ⟨{v | v 0 ∈ U}, fun _ => b, fun v => γ (v 0), contDiffOn_const⟩

namespace SmoothSpace

variable {X : SmoothSpace P n} {γ : ℝ → Place}

variable (X) in
/-- Near the time `0` the map `γ` is a smooth curve in a stratum of the fibre over `s`. -/
def IsCurve (s : P.Point × stdSimplex ℝ (Fin (n + 1))) (γ : ℝ → Place) : Prop :=
  ∃ (j : Fin (n + 1)) (b : overCube P j), b.1 ∈ overStratum P j ∧ overSimplex j b = s ∧
    ∃ c ∈ X.smooth j 1, ∀ᶠ t : ℝ in 𝓝 0, (fun _ => t) ∈ c.domain ∧ c.base (fun _ => t) = b ∧
      c.place (fun _ => t) = γ t ∧ ((s, γ t) ∈ X.wall ↔ (s, γ 0) ∈ X.wall)

/-- The smooth curves in the strata of the fibre over a point of an open stratum of the simplex. -/
theorem isCurve_iff {b : overCube P j} (hb : b.1 ∈ overStratum P j) :
    X.IsCurve (overSimplex j b) γ ↔ ∃ U ∈ 𝓝 (0 : ℝ), Plot.ofCurve b U γ ∈ X.smooth j 1 ∧
      ∀ t ∈ U, ((overSimplex j b, γ t) ∈ X.wall ↔ (overSimplex j b, γ 0) ∈ X.wall) := by
  constructor
  · rintro ⟨i, b', hb', h, c, hc, H⟩
    obtain ⟨⟩ := overSimplex_injective hb' hb h
    refine ⟨_, H, X.mem_smooth j 1 _ fun v _ => ⟨c, hc, ?_⟩, fun t ht => ht.2.2.2⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    have e : (fun _ => w 0) = w := funext fun i => congrArg w (Subsingleton.elim 0 i)
    obtain ⟨h₁, h₂, h₃, -⟩ := hw
    exact ⟨e ▸ h₁, e ▸ h₂, e ▸ h₃⟩
  · rintro ⟨U, hU, h, H⟩
    exact ⟨j, b, hb, rfl, _, h, Filter.mem_of_superset hU fun t ht => ⟨ht, rfl, rfl, H t ht⟩⟩

/-- Isomorphisms take the smooth curves in the strata of the fibres to such curves. -/
theorem IsSmoothMap.isCurve {Y : SmoothSpace P n} {f g : P.Places n → Place}
    (hf : X.IsSmoothMap Y f) (hg : Y.IsSmoothMap X g) (h : ∀ x ∈ X.space, g (x.1, f x) = x.2)
    {s : P.Point × stdSimplex ℝ (Fin (n + 1))} (hγ : X.IsCurve s γ) :
    Y.IsCurve s fun t => f (s, γ t) := by
  obtain ⟨j, b, hb, rfl⟩ := exists_overSimplex_eq s
  obtain ⟨U, hU, hc, H⟩ := (isCurve_iff hb).1 hγ
  have hw {t} (ht : t ∈ U) : (overSimplex j b, f (overSimplex j b, γ t)) ∈ Y.wall ↔
      (overSimplex j b, γ t) ∈ X.wall :=
    ⟨fun h' => (congrArg (fun y => (overSimplex j b, y) ∈ X.wall) (h _ (X.mem_space j 1 _ hc
      (fun _ => t) ht))).mp (hg.mapsTo_wall _ h'), hf.mapsTo_wall _⟩
  exact (isCurve_iff hb).2 ⟨U, hU, hf.map_mem j 1 _ hc, fun t ht =>
    (hw ht).trans ((H t ht).trans (hw (mem_of_mem_nhds hU)).symm)⟩

/-- The curves in the fibres of a restriction to other parameters. -/
theorem isCurve_pull {g : Q.Point → P.Point} (hg : IsSmooth g)
    {s : Q.Point × stdSimplex ℝ (Fin (n + 1))} :
    (X.pull g hg).IsCurve s γ ↔ X.IsCurve (g s.1, s.2) γ := by
  obtain ⟨j, b, hb, rfl⟩ := exists_overSimplex_eq s
  exact (isCurve_iff hb).trans (isCurve_iff (b := ⟨(g b.1.1, b.1.2), b.2⟩) hb).symm

/-- The curves in the fibres of a restriction to another simplex. -/
theorem isCurve_reindex (θ : Fin (m + 1) →o Fin (n + 1))
    {s : P.Point × stdSimplex ℝ (Fin (m + 1))} :
    (X.reindex θ).IsCurve s γ ↔ X.IsCurve (s.1, stdSimplex.map θ s.2) γ := by
  obtain ⟨j, b, hb, rfl⟩ := exists_overSimplex_eq s
  let b' : overCube P (θ j) := ⟨(b.1.1, unzipMap θ j b.1.2), unzipMap_mem θ j b.2⟩
  have h : (b.1.1, stdSimplex.map θ (overSimplex j b).2) = overSimplex (θ j) b' :=
    Prod.ext rfl (Region.simplexPoint_unzipMap θ j ⟨_, b.2⟩).symm
  refine (isCurve_iff hb).trans (.trans ?_ (iff_of_eq (congrArg (X.IsCurve · γ) h.symm)))
  rw [isCurve_iff (b := b') (unzipMap_mem_Ioc θ j hb), ← h]
  rfl

end SmoothSpace

end HigherFusion

end
