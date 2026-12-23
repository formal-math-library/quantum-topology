/-
Isomorphisms of bifold bundles which extend to lifts off collared hypersurfaces.
-/
import Canon.Lemmas.FurtherProofs.Excision.CollarSigns
import Canon.Lemmas.FurtherProofs.Excision.EvenWinding
import Canon.Lemmas.FurtherProofs.Excision.LocalExtensions

/-!
# Obstructions dual to hypersurfaces

An isomorphism of bifold bundles which extends to lifts of the bundles off finitely many collared
hypersurfaces has an obstruction to an extension over everything: across each hypersurface the
extension may jump by a sign.  The obstruction is the sum of the duals of the hypersurfaces where it
does.

## Main result

* `FarTopology.Excision.exists_hasObstruction_of_collars`
-/

open Set Filter Topology InstantonWeb FarTopology.Excision.TorusModel GaugeAnalysis.Excision

namespace FarTopology.Excision

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- A space with a bifold atlas is locally path connected. -/
theorem locallyPathConnectedSpace_of_bifoldAtlas {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S : Set M} (A : BifoldAtlas n I M S) : LocallyPathConnectedSpace M := by
  refine ⟨fun m => hasBasis_self.2 fun O hO => ?_⟩
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart m
  have h1 : A.chart i ⁻¹' O ∩ A.domain i ∈ 𝓝 x :=
    inter_mem (((A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds hx)) hO)
      ((A.isOpen_domain i).mem_nhds hx)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨A.chart i '' Metric.ball x δ, (A.isOpen_image i _ Metric.isOpen_ball
    fun y hy => (h2 hy).2).mem_nhds (mem_image_of_mem _ (Metric.mem_ball_self hδ)),
    ((convex_ball x δ).isPathConnected ⟨x, Metric.mem_ball_self hδ⟩).image'
      ((A.continuousOn_chart i).mono fun y hy => (h2 hy).2), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (h2 hy).1

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M] {K w : Set M} {A : BifoldAtlas n I M K}
  {P Q : BifoldBundle A}

/-- **Isomorphisms which extend off collared hypersurfaces** have an obstruction dual to them. -/
theorem exists_hasObstruction_of_collars {ι : Type*} [Finite ι] {Z : ι → Type*}
    [∀ k, TopologicalSpace (Z k)] {c : ∀ k, Z k × ℝ → M} (hc : ∀ k, IsOpenEmbedding (c k))
    (hdisj : Pairwise fun k l => Disjoint (range (c k)) (range (c l)))
    (hclosed : ∀ k, IsClosed (c k '' (univ ×ˢ Icc (-1) 1)))
    (hconn : ∀ k, IsPreconnected {p | c k (p, 0) ∉ K ∪ w})
    (L : SpinLift P (univ \ (K ∪ w))) (L' : SpinLift Q (univ \ (K ∪ w))) {τ : FrameZeroForm A}
    (hτ : P.IsBundleIso Q τ)
    (h : L.IsCompatible L' ((univ \ (K ∪ w)) \ ⋃ k, range fun p => c k (p, 0)) τ) :
    ∃ s ∈ dualClasses (⋃ k, range fun p => c k (p, 0)), HasObstruction L L' τ s := by
  classical
  have := locallyPathConnectedSpace_of_bifoldAtlas A
  obtain ⟨σ, hσ, hσ'⟩ := exists_signs hτ L L'
  have hR := FurtherProofs.Orbifold.Official.isOpen_of_spinLift L
  let C : (Σ k, Z k × ℝ) → M := fun q => c q.1 q.2
  have hC : IsOpenEmbedding C := .of_continuous_injective_isOpenMap
    (continuous_sigma fun k => (hc k).continuous) (fun ⟨k, q⟩ ⟨l, r⟩ h => by
      obtain rfl : k = l := by
        by_contra hkl
        exact disjoint_left.1 (hdisj hkl) ⟨q, rfl⟩ ⟨r, h.symm⟩
      exact congrArg _ ((hc k).injective h)) (isOpenMap_sigma.2 fun k => (hc k).isOpenMap)
  have hCb : IsClosed (C '' {q | |q.2.2| ≤ 1}) := by
    have h1 : C '' {q | |q.2.2| ≤ 1} = ⋃ k, c k '' (univ ×ˢ Icc (-1) 1) := by
      ext y
      simp [C, abs_le, Sigma.exists, and_assoc]
    exact h1 ▸ isClosed_iUnion_of_finite hclosed
  have hD : (range fun p => (C ∘ Homeomorph.sigmaProdDistrib) (p, 0)) =
      ⋃ k, range fun p => c k (p, 0) := by
    ext y
    simp only [mem_range, mem_iUnion, Sigma.exists]
    rfl
  have hDc : IsClosed (⋃ k, range fun p => c k (p, 0)) := by
    have h1 : IsClosed {q : Σ k, Z k × ℝ | q.2.2 = 0} :=
      isClosed_eq (continuous_sigma fun k => continuous_snd) continuous_const
    obtain ⟨G, hG, hG'⟩ := hC.isInducing.isClosed_iff.1 h1
    have h2 : ⋃ k, range (fun p => c k (p, 0)) = G ∩ C '' {q | |q.2.2| ≤ 1} := by
      rw [← image_preimage_inter, hG']
      refine Subset.antisymm (iUnion_subset fun k => ?_) ?_
      · rintro _ ⟨p, rfl⟩
        exact ⟨⟨k, p, 0⟩, by simp, rfl⟩
      · rintro _ ⟨⟨k, p, s⟩, ⟨hs, -⟩, rfl⟩
        exact mem_iUnion.2 ⟨k, p, congrArg (fun s => c k (p, s)) (show s = 0 from hs).symm⟩
    exact h2 ▸ hG.inter hCb
  obtain ⟨ε, hε⟩ := (hσ' _ (hR.sdiff hDc) sdiff_subset).1 h
  obtain ⟨e, ε', he, hε', hjump⟩ := exists_jump
    (hC.comp Homeomorph.sigmaProdDistrib.isOpenEmbedding) (hD ▸ hDc) hR hσ (hD ▸ hε)
  have he' : ∀ k, ∃ e₀, ∀ p, c k (p, 0) ∈ univ \ (K ∪ w) → e ⟨k, p⟩ = e₀ := fun k => by
    by_cases h1 : ∃ p, c k (p, 0) ∉ K ∪ w
    · obtain ⟨p₀, hp₀⟩ := h1
      refine ⟨e ⟨k, p₀⟩, fun p hp => (hconn k).constant (f := fun p => e ⟨k, p⟩) (fun p hp => ?_)
        hp.2 hp₀⟩
      have h2 := (continuous_sigmaMk (i := k)).continuousAt.eventually (he ⟨k, p⟩ ⟨trivial, hp⟩)
      exact (continuousAt_const.congr (h2.mono fun _ h => h.symm)).continuousWithinAt
    · exact ⟨1, fun p hp => (h1 ⟨p, hp.2⟩).elim⟩
  choose e₀ he₀ using he'
  obtain ⟨F, hF, hF'⟩ := exists_circleMap hC hCb {k | e₀ k = -1}
  have key : ∀ m ∈ univ \ (K ∪ w), ∀ᶠ z in 𝓝 m, ε' z =
      ε' m * σ m z * if F m = 1 ∧ (F z : ℂ).im < 0 then -1 else 1 := fun m hm => by
    by_cases h1 : m ∈ ⋃ k, range fun p => c k (p, 0)
    · obtain ⟨k, p, rfl⟩ := mem_iUnion.1 h1
      have h2 : ContinuousAt (fun q : Z k × ℝ => ((⟨k, q.1⟩ : Σ k, Z k), q.2)) (p, 0) :=
        ((continuous_sigmaMk.comp continuous_fst).prodMk continuous_snd).continuousAt
      have h3 := h2.eventually (hjump ⟨k, p⟩ hm)
      have h4 := he₀ k p hm
      rw [← (hc k).map_nhds_eq (p, 0), eventually_map]
      by_cases h5 : e₀ k = -1
      · filter_upwards [h3, (hF' k h5 p).2] with q h6 h7
        rw [h4, h5] at h6
        have h8 : q.2 < 0 ↔ F (c k (p, 0)) = 1 ∧ (F (c k q) : ℂ).im < 0 :=
          ⟨fun h => ⟨(hF' k h5 p).1, h7.2 h⟩, fun h => h7.1 h.2⟩
        exact h6.trans (congrArg _ (if_congr h8 rfl rfl))
      · filter_upwards [h3] with q h6
        rw [h4, (Int.units_eq_one_or _).resolve_right h5, ite_self] at h6
        rw [if_neg fun h => ?_]
        · exact h6
        · obtain ⟨k', hk', p', hp'⟩ := hF _ h.1
          obtain rfl : k' = k :=
            congrArg Sigma.fst (hC.injective (a₁ := ⟨k', p', 0⟩) (a₂ := ⟨k, p, 0⟩) hp')
          exact h5 hk'
    · rw [← hD] at h1
      filter_upwards [hε' m ⟨hm, h1⟩] with z h2
      rw [h2, if_neg fun h => h1 ?_, mul_one]
      obtain ⟨k, -, p, hp⟩ := hF m h.1
      exact ⟨⟨k, p⟩, hp⟩
  refine ⟨windingClass F, windingClass_mem_dualClasses F fun y hy => ?_, fun N hN hNR => ?_⟩
  · obtain ⟨k, -, p, hp⟩ := hF y hy
    exact mem_iUnion.2 ⟨k, p, hp⟩
  · rw [hσ' N hN hNR, vanishesOn_windingClass_iff hN]
    constructor
    · rintro ⟨ε₁, h1⟩
      refine ⟨fun m => ε₁ m * ε' m, fun m hm => ?_⟩
      filter_upwards [h1 m hm, key m (hNR hm)] with z h2 h3
      have h4 := Int.units_mul_self (σ m z)
      have h5 : ε₁ m * σ m z * (ε' m * σ m z) = ε₁ m * ε' m := by
        rw [mul_mul_mul_comm, h4, mul_one]
      rw [h2, h3, ← mul_assoc, h5]
      split_ifs <;> simp
    · rintro ⟨ε₁, h1⟩
      refine ⟨fun m => ε₁ m * ε' m, fun m hm => ?_⟩
      filter_upwards [h1 m hm, key m (hNR hm)] with z h2 h3
      rw [h2, h3]
      split_ifs <;> simp [mul_assoc]

end FarTopology.Excision
