/-
The winding number and the degree: existence, uniqueness and the boundary of curves.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Degree
import Canon.Homfly.FramedAnnulus.SkeinCount.FourChain
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryWinding
import Canon.Lemmas.FurtherProofs.SkeinCount.CoreDisc

/-!
# Winding number and degree

## Main results

* `SkeinCount.exists_isDegree`: existence.
* `SkeinCount.IsDegree.turn_boundary`: the first number is the winding number of the boundary.
* `SkeinCount.IsDegree.exists_zeroSection`: the classes whose first number is zero.
* `SkeinCount.IsDegree.injective`: the two numbers determine the class.
* `SkeinCount.IsDegree.fst_eq_zero`: the first number of a closed surface is zero.
-/

open AlgebraicTopology ConifoldTransition JHolomorphic Metric Set SkeinsOnBranes Topology
open scoped Manifold ContDiff Matrix

noncomputable section

namespace SkeinCount

variable {X : Type} [TopologicalSpace X] {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
  {i : thickening Homfly.Annulus.region → X}
  {d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ}

/-- The relative classes are free on the zero section and a disc that caps the core. -/
theorem IsDegree.exists_basis (hd : IsDegree e i d)
    {h : ContinuousMap.HomotopyEquiv (range i) Circle}
    (hh : ∀ p : thickening Homfly.Annulus.region,
      (h.toFun ⟨i p, mem_range_self p⟩ : ℂ) = Homfly.shadow p / (‖Homfly.shadow p‖ : ℂ))
    {P : OnePoint ℂ → X} (hP : ∀ z, e (P z) = (sphereVector z, 0)) :
    d ((relativeHomology.map ℤ (ContinuousMap.id X) (subset_univ ∅) (subset_univ (range i))
      (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom (sphereClass P)) = (0, 2) ∧
    ∃ y, (d y).1 = 1 ∧
      turn h.toFun ((relativeHomology.boundary ℤ univ (range i) (subset_univ _) 1).hom y) =
        2 * Real.pi ∧
      ∀ A, ∃ k : ℤ × ℤ, A = k.1 • (relativeHomology.map ℤ (ContinuousMap.id X) (subset_univ ∅)
        (subset_univ (range i)) (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom (sphereClass P) +
          k.2 • y := by
  obtain ⟨he, hr, -, P', u, hP', hPz, hdP, hu, hc, hdu⟩ := hd
  obtain ⟨Q, hQ, hQu⟩ := existsUnique_zeroSection he hr
  obtain rfl : P = P' := (funext fun z => he.injective ((hP z).trans (hQ z).symm)).trans
    (hQu P' hP' hPz).symm
  have hb := turn_coreDisc hh hu hc
  refine ⟨hdP, _, hdu, hb, fun A => ?_⟩
  obtain ⟨k, hk⟩ := (bijective_relativeClass h (bijective_zsmul_zeroSection he hr hP) hb).2 A
  exact ⟨k, hk.symm⟩

/-- **The first number** counts the turns of the boundary. -/
theorem IsDegree.turn_boundary (hd : IsDegree e i d)
    {h : ContinuousMap.HomotopyEquiv (range i) Circle}
    (hh : ∀ p : thickening Homfly.Annulus.region,
      (h.toFun ⟨i p, mem_range_self p⟩ : ℂ) = Homfly.shadow p / (‖Homfly.shadow p‖ : ℂ))
    (A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2) :
    turn h.toFun ((relativeHomology.boundary ℤ univ (range i) (subset_univ _) 1).hom A) =
      2 * Real.pi * (d A).1 := by
  obtain ⟨P, hP, -⟩ := existsUnique_zeroSection hd.1 hd.2.1
  obtain ⟨hx, y, hdy, hy, hxy⟩ := hd.exists_basis hh hP
  obtain ⟨k, rfl⟩ := hxy A
  have h1 : (d (k.1 • (relativeHomology.map ℤ (ContinuousMap.id X) (subset_univ ∅)
      (subset_univ (range i)) (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom (sphereClass P) +
        k.2 • y)).1 = k.2 := by simp [hx, hdy]
  rw [h1, ← map_zsmul, map_add, (boundary_eq_zero_iff_exists).2 ⟨_, rfl⟩, zero_add, map_zsmul,
    map_zsmul]
  exact (congrArg (k.2 • ·) hy).trans ((zsmul_eq_mul _ _).trans (mul_comm _ _))

/-- The classes with the first number zero are the multiples of that of the zero section. -/
theorem IsDegree.exists_zeroSection (hd : IsDegree e i d) :
    ∃ x, d x = (0, 2) ∧ ∀ A, (d A).1 = 0 → ∃ j : ℤ, A = j • x := by
  obtain ⟨h, hh⟩ := exists_torusHomotopyEquiv hd.2.2.1
  obtain ⟨P, hP, -⟩ := existsUnique_zeroSection hd.1 hd.2.1
  obtain ⟨hx, y, hdy, -, hxy⟩ := hd.exists_basis hh hP
  refine ⟨_, hx, fun A hA => ?_⟩
  obtain ⟨k, rfl⟩ := hxy A
  have h2 : k.2 = 0 := by simpa [hx, hdy] using hA
  exact ⟨k.1, by rw [h2, zero_smul, add_zero]⟩

/-- **The class** is determined by the two numbers. -/
theorem IsDegree.injective (hd : IsDegree e i d) : Function.Injective d := by
  obtain ⟨x, hx, hx'⟩ := hd.exists_zeroSection
  refine (injective_iff_map_eq_zero d).2 fun A hA => ?_
  obtain ⟨j, rfl⟩ := hx' A (congrArg Prod.fst hA)
  have hj : j = 0 := by simpa [hx] using congrArg Prod.snd hA
  rw [hj, zero_smul]

/-- **The choice.**  Two such homomorphisms differ by a multiple of the winding number. -/
theorem IsDegree.exists_eq_add (hd : IsDegree e i d)
    {d' : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ}
    (hd' : IsDegree e i d') : ∃ m : ℤ, ∀ A, d' A = d A + (0, m * (d A).1) := by
  obtain ⟨h, hh⟩ := exists_torusHomotopyEquiv hd.2.2.1
  obtain ⟨P, hP, -⟩ := existsUnique_zeroSection hd.1 hd.2.1
  obtain ⟨hx, y, hdy, -, hxy⟩ := hd.exists_basis hh hP
  have hx' := (hd'.exists_basis hh hP).1
  have h1 : ∀ A, (d' A).1 = (d A).1 := fun A => by
    have := (hd'.turn_boundary hh A).symm.trans (hd.turn_boundary hh A)
    exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' this
  refine ⟨(d' y).2 - (d y).2, fun A => ?_⟩
  obtain ⟨k, rfl⟩ := hxy A
  refine Prod.ext (by rw [h1]; exact (add_zero _).symm) ?_
  simp [hx, hx', hdy]
  ring

/-- **Existence**, with any second number for a disc that caps the core. -/
theorem exists_isDegree (he : IsEmbedding e) (hr : range e = resolvedConifold)
    (hi : IsEmbedding i) {u : ℂ → X} (hu : ContinuousOn u (closedBall 0 1))
    (hc : ∀ t : ℝ, ∃ h, u (Complex.exp (t * Complex.I)) =
      i ⟨Braid.ClosedBraid.cyl (3 / 2, 0) t, h⟩) (m : ℤ) :
    ∃ d, IsDegree e i d ∧ d (discClass (range i) u) = (1, m) := by
  obtain ⟨P, hP, -⟩ := existsUnique_zeroSection he hr
  obtain ⟨d, hd, hdu⟩ := exists_hom he hr hi hP hu hc (0, 2) (1, m)
  refine ⟨d, ⟨he, hr, hi, P, u, P.continuous, fun z => ?_, hd, hu, hc, congrArg Prod.fst hdu⟩, hdu⟩
  rw [hP]
  exact ⟨sphereVector_mem z, mulVec_lineProjection_iff.2 rfl⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- **The first number** of a closed surface is zero. -/
theorem IsDegree.fst_eq_zero [CompactSpace S] (hd : IsDegree e i d) {u : S → X}
    (hu : (𝓡∂ 2).boundary S = ∅)
    {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2}
    (hA : HasClass (range i) u A) : (d A).1 = 0 := by
  obtain ⟨h, hh⟩ := exists_torusHomotopyEquiv hd.2.2.1
  have h1 := hA.turn_boundary (n := 0) (γ := nofun) nofun nofun (fun p hp => (hu.subset hp).elim)
    h.toFun (g := nofun) nofun nofun
  rw [hd.turn_boundary hh, Fin.sum_univ_zero] at h1
  exact_mod_cast (mul_eq_zero.1 h1).resolve_left Real.two_pi_pos.ne'

/-- **The first number** is the winding number of the boundary link of every curve of the class. -/
theorem IsDegree.winding_boundary [CompactSpace S] (hd : IsDegree e i d) {u : S → X}
    {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2}
    (hA : HasClass (range i) u A)
    {v : ∀ m : thickening Homfly.Annulus.region, TangentSpace (𝓡 3) m}
    {D : Homfly.ClosedLink Homfly.Annulus.region} (hD : IsBoundaryLink i v u D) :
    ∑ j, ∫ t in (0 : ℝ)..1, deriv (fun t => Homfly.shadow ((D.1.2.2.2 j).1 t)) t /
      Homfly.shadow ((D.1.2.2.2 j).1 t) = 2 * Real.pi * Complex.I * (d A).1 := by
  obtain ⟨h, hh⟩ := exists_torusHomotopyEquiv hd.2.2.1
  obtain ⟨γ, hγ, hb, hu, hDγ⟩ := hD
  have hs : ContDiff ℝ ∞ Homfly.shadow := Complex.equivRealProdCLM.symm.contDiff.comp
    (by fun_prop : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => (p 0, p 1))
  have hf : ∀ j, ContDiff ℝ ∞ fun t => Homfly.shadow ((D.1.2.2.2 j).1 t) := fun j =>
    hs.comp (D.2.2.1 j).1
  have h0 : ∀ j t, Homfly.shadow ((D.1.2.2.2 j).1 t) ≠ 0 := fun j t => norm_pos_iff.1 <|
    one_pos.trans (Homfly.Annulus.mem_thickening_region.1 (D.2.2.2.2.2.2.2.1 j t)).1
  choose g hg hgf hgi using fun j => exists_angle
    (fun t => ((hf j).differentiable (by simp) t).hasDerivAt) ((hf j).continuous_deriv (by simp))
    (h0 j) (congrArg Homfly.shadow (by simpa using (D.2.2.1 j).2.2.1 0))
  have key := hA.turn_boundary hγ hb hu h.toFun hg fun j t ht => by
    obtain ⟨m, hm, hmt, -⟩ := hDγ j t
    refine Circle.ext ((Circle.coe_exp _).trans ((hgf j t).trans ?_))
    rw [hmt]
    exact (hh m).symm.trans (congrArg (fun q => (h.toFun q : ℂ)) (Subtype.ext hm))
  rw [Finset.sum_congr rfl fun j _ => hgi j, ← Finset.sum_mul, ← Complex.ofReal_sum, ← key,
    hd.turn_boundary hh]
  push_cast
  ring

end SkeinCount
