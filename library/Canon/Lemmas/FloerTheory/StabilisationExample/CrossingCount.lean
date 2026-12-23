/-
The intersection points of the discs of index one with the divisor of a point in general position.
-/
import Canon.FloerAnalysis.Naturality.Stabilisation
import Canon.Lemmas.HeegaardFloer.MultiplicityPositive

/-!
# The points at which a point in general position is met

When the point `σ` of a stabilisation datum is in general position, a holomorphic disc of index one
meets the divisor of `σ` at finitely many interior points, each of them a transverse crossing of
sign `+1`.  So their number is the multiplicity of the disc at `σ`, and of its class: the disc
determines an unordered tuple of `n` points of the open disc, `n` the multiplicity of the class.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 10.

## Main results

* `FloerTheory.CrossingCount.eventually_not_meets`: transverse crossings are isolated.
* `FloerTheory.CrossingCount.exists_crossings`: the crossings of a disc of index one and their
  number.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.CrossingCount

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [T2Space S] {d : ℕ}

/-- Near a transverse crossing the disc does not meet the divisor again. -/
theorem eventually_not_meets {w : S} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) {ε : ℤ}
    (h : IsTransverseCrossing SymmetricProductSpace.mk w u z₀ ε) :
    ∀ᶠ z in 𝓝[≠] z₀, ¬ ∃ p, SymmetricProductSpace.mk p = diskExtension u z ∧ ∃ k, p k = w := by
  obtain ⟨hone, r, L, hr, hrc, hev, hL, -, hdet⟩ := h
  obtain ⟨p₀, hp₀⟩ := SymmetricProductSpace.mk_surjective (diskExtension u z₀)
  obtain ⟨k₀, hk₀, huniq⟩ := hone p₀ hp₀
  obtain ⟨U, V, hU, hV, hwU, hRV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_singleton (x := w)) ((finite_range p₀).sdiff (t := {w})).isCompact
    (disjoint_singleton_left.2 fun hm => hm.2 rfl)
  set box : Set (Fin d → S) := univ.pi fun k => if k = k₀ then U else V
  have hbox : IsOpen box := isOpen_set_pi finite_univ fun k _ => by
    split_ifs
    exacts [hU, hV]
  have hp₀box : p₀ ∈ box := fun k _ => by
    show p₀ k ∈ if k = k₀ then U else V
    split_ifs with hk
    · exact hk ▸ hk₀ ▸ hwU rfl
    · exact hRV ⟨mem_range_self k, fun e => hk (huniq k e)⟩
  have hcu : ContinuousAt (diskExtension u) z₀ := by
    have hcl : ContinuousOn (diskExtension u) (closedBall 0 1) :=
      continuousOn_iff_continuous_domRestrict.2 (u.continuous.congr fun z => by
        rw [domRestrict_apply, diskExtension, dif_pos z.2])
    exact hcl.continuousAt (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz₀))
      ball_subset_closedBall)
  have hlift : ∀ᶠ z in 𝓝 z₀, ∃ q ∈ box, SymmetricProductSpace.mk q = diskExtension u z :=
    hcu.eventually (((SymmetricProductSpace.isOpenMap_mk _ hbox).mem_nhds
      ⟨p₀, hp₀box, hp₀⟩))
  have hd : L.det ≠ 0 := fun h0 => by simp [h0] at hdet
  obtain ⟨A, hA⟩ : ∃ A : ℂ ≃L[ℝ] ℂ, (A : ℂ →L[ℝ] ℂ) = L :=
    ⟨ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero L hd, by ext; simp⟩
  have hne : ∀ᶠ z in 𝓝[≠] z₀, chartAt ℂ w (r z) ≠ chartAt ℂ w (r z₀) :=
    hL.eventually_ne ⟨_, by
      rw [← hA]
      exact A.antilipschitz⟩
  filter_upwards [hne, hev.filter_mono nhdsWithin_le_nhds, hlift.filter_mono nhdsWithin_le_nhds,
    (hrc.eventually (hU.mem_nhds (hr.symm ▸ hwU rfl))).filter_mono nhdsWithin_le_nhds] with z hz
    ⟨p, hp, j, hj⟩ ⟨q, hq, hqz⟩ hrU ⟨p', hp', k, hk⟩
  refine hz ?_
  have honly : ∀ i, q i ∈ U → i = k₀ := fun i hi => by
    by_contra hik
    have := hq i trivial
    simp only [if_neg hik] at this
    exact disjoint_left.1 hUV hi this
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 (hqz.trans hp.symm)
  obtain ⟨τ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p').1 (hqz.trans hp'.symm)
  rw [Function.comp_apply] at hj hk
  have hk' := honly (τ k) (hk ▸ hwU rfl)
  have hj' := honly (σ j) (hj ▸ hrU)
  rw [hr, ← hj, hj', ← hk', hk]

/-! ### The crossings of the point of a datum -/

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
  (K : StabilisationDatum D J)

/-- On the divisor of the point the path is the complex structure. -/
theorem path_eq_smul_I {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : D.SymProduct}
    (hx : K.chart.symm 0 ∈ SymmetricProductSpace.points x) (v : Fin (D.genus + 1 - 1) → ℂ) :
    J t x v = Complex.I • v := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  obtain ⟨k, hk⟩ := SymmetricProductSpace.mem_points_mk.1 hx
  rw [← K.interp_of_one_le 1 le_rfl t ht]
  exact (K.isNearlySymmetric_interp 1).2.1 t ht _
    (K.mem_nearDiagonal p ⟨k, 0, mem_closedBall_self zero_le_one, hk.symm⟩) v

/-- **The crossings of a disc of index one.**  They are finitely many interior points, all of sign
`+1`, and their number is the multiplicity of the disc and of its class at the point. -/
theorem exists_crossings {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
    (h : K.IsGeneralPosition s) {x y : D.spinGenerators s}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1.1 y.1.1}
    (hφ : ∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ μ
      ↔ μ = 1)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface (D.genus + 1 - 1))}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1.1 y.1.1 φ) :
    ∃ Z : Finset ℂ,
      (∀ ζ ∈ closedBall (0 : ℂ) 1, (∃ p, SymmetricProductSpace.mk p = diskExtension u ζ ∧
        ∃ k, p k = K.chart.symm 0) ↔ ζ ∈ Z) ∧
      (∀ ζ ∈ Z, ‖ζ‖ < 1 ∧
        IsTransverseCrossing SymmetricProductSpace.mk (K.chart.symm 0) u ζ 1) ∧
      HasMultiplicity SymmetricProductSpace.mk (K.chart.symm 0) u Z.card ∧
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
        (K.chart.symm 0) φ Z.card := by
  have : T2Space D.Surface := D.isDiagram.complexStructure.isEmbedding.t2Space
  obtain ⟨hJ, hW, hclass, hhol⟩ := hu
  set w := K.chart.symm 0
  have hoff : ∀ i, w ∉ range (D.lower i) ∧ w ∉ range (D.upper i) := fun i =>
    ⟨fun hi => disjoint_left.1 K.disjoint_disc ⟨0, mem_closedBall_self zero_le_one, rfl⟩
        (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hi⟩))),
      fun hi => disjoint_left.1 K.disjoint_disc ⟨0, mem_closedBall_self zero_le_one, rfl⟩
        (Or.inl (Or.inr (mem_iUnion.2 ⟨i, hi⟩)))⟩
  set M : Set ℂ := {ζ ∈ closedBall (0 : ℂ) 1 |
    ∃ p, SymmetricProductSpace.mk p = diskExtension u ζ ∧ ∃ k, p k = w}
  have hext : ∀ {ζ} (hζ : ζ ∈ closedBall (0 : ℂ) 1), diskExtension u ζ = u ⟨ζ, hζ⟩ := fun hζ => by
    rw [diskExtension, dif_pos hζ]
  have hint : ∀ ζ ∈ M, ‖ζ‖ < 1 := by
    rintro ζ ⟨hζ, p, hp, k, hk⟩
    refine (mem_closedBall_zero_iff.1 hζ).lt_of_ne fun h1 => ?_
    rw [hext hζ] at hp
    rcases le_total 0 ζ.re with hre | hre
    · obtain ⟨q, hq, hqu⟩ := hW.2.2.1 ⟨ζ, hζ⟩ h1 hre
      obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 (hqu.trans hp.symm)
      exact (hoff (σ k)).1 (hk ▸ hq (σ k))
    · obtain ⟨q, hq, hqu⟩ := hW.2.2.2 ⟨ζ, hζ⟩ h1 hre
      obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 (hqu.trans hp.symm)
      exact (hoff (σ k)).2 (hk ▸ hq (σ k))
  have hcross : ∀ ζ ∈ M, IsTransverseCrossing SymmetricProductSpace.mk w u ζ 1 := fun ζ hζ => by
    obtain ⟨ε, hε⟩ := h x y φ hφ u ⟨hJ, hW, hclass, hhol⟩ ζ hζ.1 hζ.2
    obtain rfl : ε = 1 := MultiplicityPositive.eq_one_of_isTransverseCrossing hhol
      (fun t ht x' hx' v => path_eq_smul_I K ht hx' v) (mem_ball_zero_iff.2 (hint ζ hζ)) hε
    exact hε
  have hclosed : IsClosed M := by
    have hdiv : IsClosed {x : D.SymProduct | ∃ p, SymmetricProductSpace.mk p = x ∧
        ∃ k, p k = w} := by
      rw [← SymmetricProductSpace.isQuotientMap_mk.isClosed_preimage]
      convert isClosed_iUnion_of_finite (fun k : Fin (D.genus + 1 - 1) =>
        (isClosed_singleton (x := w)).preimage
          (continuous_apply (A := fun _ : Fin (D.genus + 1 - 1) => D.Surface) k)) using 1
      ext p
      simp only [mem_preimage, mem_ofPred_eq, mem_iUnion, mem_singleton_iff]
      refine ⟨fun ⟨q, hq, k, hk⟩ => ?_, fun hk => ⟨p, rfl, hk⟩⟩
      obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 hq.symm
      exact ⟨σ k, hk⟩
    exact ((continuousOn_iff_continuous_domRestrict.2 (u.continuous.congr fun z => by
      rw [domRestrict_apply, diskExtension, dif_pos z.2])) :
        ContinuousOn (diskExtension u) _).preimage_isClosed_of_isClosed isClosed_closedBall hdiv
  have hfin : M.Finite := by
    refine ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hclosed fun ζ hζ => hζ.1).finite ?_
    rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
    intro ζ hζ
    rw [inf_principal_eq_bot]
    filter_upwards [eventually_not_meets (hint ζ hζ) (hcross ζ hζ)] with z hz hmem
    exact hz hmem.2
  have hiff : ∀ ζ ∈ closedBall (0 : ℂ) 1,
      (∃ p, SymmetricProductSpace.mk p = diskExtension u ζ ∧ ∃ k, p k = w) ↔ ζ ∈ hfin.toFinset :=
    fun ζ hζ => ⟨fun hm => hfin.mem_toFinset.2 ⟨hζ, hm⟩, fun hm => (hfin.mem_toFinset.1 hm).2⟩
  have hall : ∀ ζ ∈ hfin.toFinset,
      ‖ζ‖ < 1 ∧ IsTransverseCrossing SymmetricProductSpace.mk w u ζ 1 := fun ζ hζ =>
    ⟨hint ζ (hfin.mem_toFinset.1 hζ), hcross ζ (hfin.mem_toFinset.1 hζ)⟩
  have hmult : HasMultiplicity SymmetricProductSpace.mk w u hfin.toFinset.card :=
    ⟨hfin.toFinset, fun _ => 1, hiff, hall, by simp⟩
  exact ⟨hfin.toFinset, hiff, hall, hmult, u, hW, hclass, hmult⟩

end FloerTheory.CrossingCount
