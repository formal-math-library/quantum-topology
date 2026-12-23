import Canon.Lemmas.Cluster.PolyhedralCone
import Canon.Lemmas.Cluster.Scattering.ConsistentFamily
import Canon.Lemmas.Cluster.Scattering.WallProduct
import Canon.Published3.Cluster.WallCrossing

/-!
# Wall crossings of scattering diagrams

The proofs attach a wall-crossing automorphism to a normal and a wall function, without a wall.  It
is the official automorphism of every wall with this normal and this function, and there is such a
wall for every primitive normal and every function with constant term `1`.  So the products of
crossings agree too, and so do the products of the functions of the walls through a point.

## Main results

* `wallAutomorphism_eq`, `exists_wall`: the crossings.
* `monomialAutomorphism_eq_iff`: a map of monomials of the form `z ^ m ↦ z ^ m * F ⟨n, m⟩` is a
  crossing exactly when `F` is the series of the crossing.
* `eventProduct_eq`: the products of crossings.
* `wallProductAt_eq`: the products of the wall functions through a point.
-/

namespace Published3.Links.WallCrossing

open _root_.Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- Every primitive normal and every series with constant term `1` are those of a wall, when the
fixed data allow walls at all. -/
theorem exists_wall (skew : ∀ i j : ex, B i j = -B j i) (injective : Function.Injective B.mulVec)
    {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {f : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 1) : ∃ W : Wall B k, W.normal = n ∧ W.series = f := by
  refine ⟨⟨wallHyperplane n, n, f, skew, injective, hn, hf, ⟨∅, by simp⟩, ?_⟩, rfl, rfl⟩
  have hc : (Int.cast ∘ wallNormal n : ι → ℝ) ≠ 0 := fun h =>
    wallNormal_ne_zero (ne_zero_of_gcd_eq_one hn) (funext fun l => by simpa using congrFun h l)
  rw [show wallHyperplane n = ((LinearMap.ker (dotProductBilin ℝ ℝ
    (Int.cast ∘ wallNormal n : ι → ℝ)) : Submodule ℝ (ι → ℝ)) : Set (ι → ℝ)) from rfl,
    Submodule.span_eq]
  exact finrank_ker_dotProduct hc

section Automorphism

variable [DecidableEq ι]

/-- The automorphism of a normal and a wall function is the official one of the wall. -/
theorem wallAutomorphism_eq (W : Wall B k) (q : kˣ) (σ : SignType) :
    _root_.Cluster.wallAutomorphism q W.normal W.series σ = Cluster.wallAutomorphism W q σ :=
  rfl

/-- A map of monomials that multiplies `z ^ m` by a series `F s` in the monomial of the normal, for
the height `s` of `m`, is the crossing of the wall exactly when all the series are those of the
crossing. -/
theorem monomialAutomorphism_eq_iff (W : Wall B k) (q : kˣ) (σ : SignType) (F : ℤ → PowerSeries k) :
    monomialAutomorphism q W.normal F = Cluster.wallAutomorphism W q σ ↔
      ∀ s, F s = crossingSeries q W.series s σ := by
  refine ⟨fun h s => ?_, fun h => by rw [funext h]; rfl⟩
  have hn := ne_zero_of_gcd_eq_one W.normal_primitive
  obtain ⟨m, hm⟩ := exists_wallHeight_eq_one (ι := ι) W.normal_primitive
  have hs : wallHeight W.normal (s • m) = s := by
    rw [wallHeight, smul_dotProduct]
    exact (congrArg (s • ·) hm).trans (mul_one s)
  ext j
  have h1 := congrArg (MvPowerSeries.coeff (j • W.normal)) (congrFun h (s • m))
  rw [← wallAutomorphism_eq, _root_.Cluster.wallAutomorphism,
    coeff_monomialAutomorphism_nsmul q hn, coeff_monomialAutomorphism_nsmul q hn, hs] at h1
  exact (Units.mul_right_inj _).1 h1

/-- The composite along a list of crossings is the official product of the crossings. -/
theorem eventProduct_eq (q : kˣ) (l : List (Wall B k × SignType)) :
    eventProduct B q (l.map fun x => (x.1.normal, x.1.series, x.2)) =
      Cluster.crossingProduct q l := by
  have h : ∀ Θ : (ι → ℤ) → MvPowerSeries ex k,
      l.foldl (fun Θ x => crossingComp B (Cluster.wallAutomorphism x.1 q x.2) Θ) Θ =
        crossingComp B (eventProduct B q (l.map fun x => (x.1.normal, x.1.series, x.2))) Θ := by
    induction l with
    | nil => exact fun Θ => (crossingComp_one_left Θ).symm
    | cons x l ih => exact fun Θ => (ih _).trans (crossingComp_assoc _ _ _)
  exact ((h _).trans (crossingComp_one_right _)).symm

end Automorphism

/-- The products of the functions of the walls through a point agree. -/
theorem wallProductAt_eq (𝔇 : ScatteringDiagram B k) (N : ℕ) (x : ι → ℝ) :
    𝔇.wallProductAt N x = Cluster.wallProductAt 𝔇 N x := by
  rw [ScatteringDiagram.wallProductAt, Cluster.wallProductAt, ← finprod_mem_coe_finset]
  refine finprod_mem_congr (Set.ext fun W => ?_) fun _ _ => rfl
  rw [Finset.mem_coe, ScatteringDiagram.mem_wallsAt, and_comm (a := x ∈ W.support)]
  rfl

end Published3.Links.WallCrossing
