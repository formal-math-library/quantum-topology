/-
Circles that follow a frame are wound round others and follow it still.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.TripleWitness
import Canon.Lemmas.FurtherProofs.ContactClass.Pinned.WindingOff
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Room
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.ShortPush

/-!
# Winding off a frame

Circles that follow a frame and have room off its windows are wound round other circles that miss
its connected set: first by fingers off the windows, then by a short isotopy that makes them
transverse to the other circles.

## Main results

* `FurtherProofs.ContactClass.exists_wound`: the isotopy.
-/

open Set Filter Function Metric Topology Manifold3 HeegaardFloer.CurveFamily FloerAnalysis.MOV
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {n : ℕ} {κ : Type*} [Finite κ] {Z : Set X} {Ψ : κ → OpenPartialHomeomorph X ℂ} {ζ : ℂ}

/-- **Winding off a frame.** -/
theorem exists_wound {κ' : Type*} [Finite κ'] {avoid : Set X} (hfin : avoid.Finite) {w : X}
    (hwZ : w ∈ Z) (hΨ : IsFrame Z Ψ) (hζ : ‖ζ‖ = 1) {β : Fin n → Circle → X}
    (hβ : IsSystem avoid β) (hfree : FollowsFreely Z Ψ ζ (range fun i => range (β i)))
    {α : κ' → Fin n → Circle → X} (hα : ∀ k, IsSystem {w} (α k))
    (hαZ : ∀ k, Disjoint Z (circleSet (α k))) {P : Set X} (hP : P.Finite)
    {F : CutFamily X (Fin n)} (hF : ∀ i, F.curve i = range (β i)) (N : ℕ) :
    ∃ (B : AmbientIsotopy 𝓘(ℝ, ℂ) avoid) (Q : Set X),
      FollowsFreely Z Ψ ζ (range fun i => range (B.map 1 ∘ β i)) ∧
      (∀ k, Crosses (α k) fun i => B.map 1 ∘ β i) ∧
      Disjoint P (circleSet fun i => B.map 1 ∘ β i) ∧ Q.Finite ∧
      Q ⊆ (⋃ k, circleSet (α k))ᶜ ∧ Disjoint Q (F.comap (B.back 1)).union ∧
      HasWindingPaths (F.comap (B.back 1)) w (⋃ k, circleSet (α k))ᶜ Q N := by
  obtain ⟨hfol, C, hC⟩ := hfree
  have hsU : ∀ c : Fin n → Circle → X, ⋃₀ (range fun i => range (c i)) = circleSet c := fun c =>
    sUnion_range _
  rw [hsU] at hfol
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X := HeegaardFloer.SmoothEmbedding.isManifold_real X
  have hlc : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  have hlp : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace ℂ X
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  have hFu : F.union = circleSet β := by simp only [CutFamily.union, hF, circleSet]
  set U : Set X := (⋃ k, circleSet (α k))ᶜ with hU
  have hUo : IsOpen U := (isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun i =>
    (isCompact_range ((hα k).isSmoothEmbedding i).isEmbedding.continuous).isClosed).isOpen_compl
  have hZU : Z ⊆ U := fun z hz h => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hαZ k) hz hk
  have hZβ : Disjoint Z F.union := hFu ▸ hfol.disjoint
  -- the fingers
  obtain ⟨p, hpZ, hpC⟩ := hC.nonempty
  obtain ⟨O, A, Q, hO, hCO, hQ, hQC, hQF, hQU, hpaths⟩ := exists_windingFingers_off (I := 𝓘(ℝ, ℂ))
    hrank F (C := C ∪ avoid) (hC.isClosed.union hfin.isClosed) (by
      rw [union_right_comm, compl_union, hFu]
      exact Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) hrank
        (hC.isClosed.union (hFu ▸ F.isClosed_union)).isOpen_compl (hsU β ▸ hC.isPreconnected)
        (fun _ _ => BoundarylessManifold.isInteriorPoint) hfin)
    (fun i => by
      obtain ⟨x, hx, hxC⟩ := not_subset.1 (hC.notSubset _ (mem_range_self i))
      exact ⟨x, (hF i).ge hx, fun h => h.elim hxC (disjoint_left.1 (hβ.disjoint_avoid i) hx)⟩)
    hUo (x := w) ⟨p, by
      rw [compl_union]
      exact closure_minimal ((dense_compl_of_finite 𝓘(ℝ, ℂ) hfin).open_subset_closure_inter
        hC.isClosed.isOpen_compl) isClosed_closure hpC,
      (hΨ.isPathConnected.joinedIn w hwZ p hpZ).mono fun z hz =>
        ⟨hZU hz, Or.inl (hC.subset hz), disjoint_left.1 hZβ hz⟩⟩ N
  have hAC : ∀ t, ∀ z ∈ C ∪ avoid, A.map t z = z := fun t z hz => A.map_eq_self t z (hCO hz)
  set β₁ : Fin n → Circle → X := fun i => A.map 1 ∘ β i with hβ₁
  have hAimg : ∀ T ⊆ C ∪ avoid, A.map 1 '' T = T := fun T hT =>
    (image_congr fun z hz => hAC 1 z (hT hz)).trans (image_id' T)
  have hβ₁s : IsSystem avoid β₁ := by
    have h := hβ.map (A.map 1)
    rwa [hAimg _ subset_union_right] at h
  have hβ₁u : circleSet β₁ = A.map 1 '' circleSet β := circleSet_comp _ _
  have hmem : ∀ z ∈ C ∪ avoid, z ∈ A.map 1 '' circleSet β ↔ z ∈ circleSet β := fun z hz =>
    ⟨fun ⟨y, hy, e⟩ => (A.map 1).injective (e.trans (hAC 1 z hz).symm) ▸ hy,
      fun h => ⟨z, h, hAC 1 z hz⟩⟩
  have hfol₁ : Follows Z Ψ ζ (circleSet β₁) := hfol.congr hζ hC.subset
    (fun j => (hC.image_subset j).trans interior_subset) fun z hz => hβ₁u ▸ hmem z (Or.inl hz)
  have hrr : ∀ (e : X → X) (c : Fin n → Circle → X), (image e '' range fun i => range (c i)) =
      range fun i => range (e ∘ c i) := fun e c => by
    simp only [← range_comp, comp_def]
  have hC₁ : LeavesRoom Z Ψ (range fun i => range (β₁ i)) C := by
    have h := hC.map (A.map 1).toHomeomorph (fun z hz => hAC 1 z (Or.inl (hC.subset hz)))
    simp only [Diffeomorph.coe_toHomeomorph, hAimg _ subset_union_left, hrr] at h
    exact h hC.image_subset
  -- the short isotopy
  have hFβ₁ : (F.comap (A.back 1)).union = circleSet β₁ := by
    rw [F.union_comap, hFu, hβ₁u]
    exact ((A.map 1).toEquiv.image_eq_preimage_symm _).symm
  have hKd : Disjoint (avoid ∪ Q ∪ Z) (circleSet β₁) := by
    rw [disjoint_union_left, disjoint_union_left]
    refine ⟨⟨disjoint_iUnion_right.2 fun i => (hβ₁s.disjoint_avoid i).symm, ?_⟩, hfol₁.disjoint⟩
    rwa [← hFβ₁]
  have : Finite P := hP.to_subtype
  obtain ⟨Φ, hΦ⟩ := exists_ambientIsotopy_transverse
    ((hfin.isClosed.union hQ.isClosed).union hΨ.isClosed) hβ₁s.isSmoothEmbedding hβ₁s.disjoint
    (fun i => (hKd.mono_right (subset_iUnion (fun i => range (β₁ i)) i)).symm)
    (b := Sum.elim (fun p : κ' × Fin n => α p.1 p.2) fun p : P => fun _ => (p : X))
    fun p => by
      cases p with
      | inl p => exact ((hα p.1).isSmoothEmbedding p.2).contMDiff
      | inr p => exact contMDiff_const
  have hΦZ : ∀ τ, ∀ z ∈ Z, Φ.map τ z = z := fun τ z hz => Φ.map_eq_self τ z (Or.inr hz)
  obtain ⟨ε, hε, hshort⟩ := Metric.eventually_nhds_iff.1
    ((hfol₁.eventually hζ hΨ.isWindow (Φ.contMDiff_symm.of_le (by simp)) Φ.map_zero hΦZ).and
      (hC₁.eventually hΨ.isWindow Φ.contMDiff_symm.continuous Φ.map_zero hΦZ))
  obtain ⟨τ, hτ, htr⟩ := hΦ (ε / 2) (half_pos hε)
  obtain ⟨hfol₂, hC₂⟩ := hshort (y := τ) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
    linarith [hτ.2])
  let D : AmbientIsotopy 𝓘(ℝ, ℂ) (avoid ∪ Q ∪ Z) :=
    { map := fun t => Φ.map (τ * t)
      contMDiff_map := Φ.contMDiff_map.comp
        ((contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd)
      contMDiff_symm := Φ.contMDiff_symm.comp
        ((contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd)
      map_zero := fun z => by rw [mul_zero]; exact Φ.map_zero z
      map_eq_self := fun t z hz => Φ.map_eq_self _ z hz }
  obtain ⟨B, hB⟩ := (A.restrict (subset_union_right.trans hCO)).exists_trans
    (subset_union_left.trans subset_union_left) D
  have hBβ : ∀ i, B.map 1 ∘ β i = Φ.map τ ∘ β₁ i := fun i => by
    funext t
    exact (hB _).1.trans (by show Φ.map (τ * 1) _ = _; rw [mul_one]; rfl)
  have hBF : ∀ j, (F.comap (B.back 1)).cut j = ((F.comap (A.back 1)).comap (D.back 1)).cut j :=
    fun j => funext fun z => congrArg (F.cut j) (hB z).2
  have hQK : Q ⊆ avoid ∪ Q ∪ Z := subset_union_right.trans subset_union_left
  refine ⟨B, Q, ?_⟩
  simp only [hBβ]
  refine ⟨⟨by rwa [hsU, circleSet_comp], _, hrr _ β₁ ▸ hC₂⟩,
    fun k i j s t hst => htr j (.inl (k, i)) s t hst, disjoint_left.2 fun p hp hm => ?_, hQ, hQU,
    disjoint_left.2 fun q hq h => disjoint_left.1 hQF hq ?_, fun i e he => ?_⟩
  · obtain ⟨i, t, ht⟩ := mem_iUnion.1 hm
    exact htr i (.inr ⟨p, hp⟩) 1 t ht.symm (by simp [HeegaardFloer.velocity])
  · rw [F.union_comap, mem_preimage] at h ⊢
    rwa [(hB q).2, D.back_eq_self 1 (hQK hq)] at h
  · obtain ⟨y, hy, γ, hγ, h1, h2⟩ := hpaths i e he
    have hkeep : ∀ j, crossing ((F.comap (B.back 1)).isCut j) γ =
        crossing ((F.comap (A.back 1)).isCut j) γ := fun j =>
      (crossing_congr _ (((F.comap (A.back 1)).comap (D.back 1)).isCut j) (hBF j) γ).trans
        (crossing_comp_eq_self (e := D.back) D.continuous_back D.back_zero
          ((F.comap (A.back 1)).isCut j) (fun t => D.back_eq_self t (Or.inr hwZ))
          (fun t => D.back_eq_self t (hQK hy)) γ)
    exact ⟨y, hy, γ, hγ, (hkeep i).trans h1, fun j hj => (hkeep j).trans (h2 j hj)⟩

end FurtherProofs.ContactClass

end
