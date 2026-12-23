/-
Radial bands of a tube with tunnels for other lower circles.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.NarrowBands
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TubeFrame

/-!
# Radial bands for other lower circles

The bands about the upper circles of a tube with tunnels in which given lower circles are radii are
straightened about other lower circles that cross the cores and the parallel.

## Main results

* `FurtherProofs.ContactClass.exists_radialBands_of_crosses`
-/

open Set Filter Function Topology Manifold3 Manifold3.TunnelFilling FloerAnalysis HeegaardFloer
open FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand bandDeriv)
open FarFloer.LensSpace (isBand_phase)
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L : Knot.Link (𝓡 3) Y 1} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {T : Knot.Tube L} {φ : Fin d → EuclideanSpace ℝ (Fin 3) → Y} {ι : S → Y} {a₀ θ₀ δ : ℝ}
  {α α' : Fin (d + 1) → Circle → S} {B : Fin (d + 1) → ℝ × ℝ → S} {c : Circle → S}
  {σ : ℝ × ℝ → ℝ}

/-- The parallel meets the cores in one point. -/
theorem eq_of_mem_long (R : IsRadialBands T φ ι a₀ θ₀ α B c δ σ) {j : Fin (d + 1)} {s : ℝ}
    (h : B j (s, 0) ∈ range c) : B j (s, 0) = B (Fin.last d) (θ₀, 0) ∧ j = Fin.last d := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨a, ha⟩ : ι (c u) ∈ range fun a : ℝ => T 0 (a, (Circle.exp θ₀ : ℂ)) :=
    R.level_long ▸ mem_range_self (f := fun u => ι (c u)) u
  rw [hu] at ha
  induction j using Fin.lastCases with
  | last =>
    rw [R.level_band (s, 0) (by simp), R.angle_zero] at ha
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Subtype.coe_injective (T.disc_eq_of_apply_eq ha))
    rw [hk, (R.isBand _).periodic_int]
    exact ⟨rfl, rfl⟩
  | cast i =>
    refine absurd ?_ (R.notMem_torus i (s, 0) (by simp))
    rw [← ha]
    exact T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe _⟩

/-- The parallel meets the band of the meridian only at its own angle. -/
theorem notMem_long_of_mem_Ioo (R : IsRadialBands T φ ι a₀ θ₀ α B c δ σ) {s t : ℝ}
    (hs : s ∈ Ioo (θ₀ - 2 * π) θ₀) (ht : |t| < 1) : B (Fin.last d) (s, t) ∉ range c := fun h => by
  have h0 := (eq_of_mem_long R (((R.isRadial (Fin.last d)).mem_iff none (s, t) ht).1 h)).1
  have h1 := (R.isBand _).eq_of_abs_lt (p := (s, 0)) (q := (θ₀, 0)) (by simp) (by simp) h0
    (abs_lt.2 ⟨by simp only; linarith [hs.1], by simp only; linarith [hs.2, Real.pi_pos]⟩)
  exact hs.2.ne (congrArg Prod.fst h1)

/-- **Radial bands for other lower circles**, the angles of the bands being moved by `ψ`. -/
theorem exists_radialBands_of_crosses [RiemannSurface S] [CompactSpace S]
    (R : IsRadialBands T φ ι a₀ θ₀ α B c δ σ) {ψ : Fin (d + 1) → ℝ} (hψ : ψ (Fin.last d) = 0)
    (hα : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α' i))
    (hαd : Pairwise fun i j => Disjoint (range (α' i)) (range (α' j)))
    (hαcore : CurveFamily.Crosses α' fun j => graphCircle (B j) 0)
    (hαlong : ∀ i u v, α' i u = c v → (conj (velocity (α' i) u) * velocity c v).im ≠ 0)
    (hP : ∀ j i (m : ℤ),
      B j ((if j = Fin.last d then θ₀ else 0) + m * π + ψ j, 0) ∉ range (α' i)) :
    ∃ (B' : Fin (d + 1) → ℝ × ℝ → S) (δ' : ℝ) (σ' : ℝ × ℝ → ℝ),
      IsRadialBands T φ ι a₀ θ₀ α' B' c δ' σ' ∧ ∀ j s, B' j (s, 0) = B j (s + ψ j, 0) := by
  have hPμ : ∀ l, B (Fin.last d) (θ₀, 0) ∉ range (α' l) := fun l => by
    simpa [hψ] using hP (Fin.last d) l 0
  have hcv : ∀ u, velocity c u ≠ 0 :=
    (Diag.isCurveFamily_of_isSmoothEmbedding (c := fun _ : Fin 1 => c)
      (fun _ => R.isSmoothEmbedding_long) fun i j hij => absurd (Subsingleton.elim i j) hij)
      |>.velocity_ne_zero 0
  have hrad : ∀ j, IsRadialFamily (B j) (fun _ : Unit => c) fun _ => {s | B j (s, 0) ∈ range c} :=
    fun j => ⟨fun _ => R.isSmoothEmbedding_long, fun _ => (R.isRadial j).mem_iff none,
      fun _ => (R.isRadial j).discrete none⟩
  have hvel : ∀ j s, velocity (graphCircle (fun p : ℝ × ℝ => B j (p.1 + ψ j, p.2)) 0)
      (Circle.exp s) = bandDeriv (B j) (s + ψ j, 0) (1, 0) := fun j s => by
    rw [velocity_graphCircle_zero (isBand_phase (R.isBand j) (ψ j)).1,
      (isBand_phase (R.isBand j) (ψ j)).2.1]
  have hcross : ∀ i j u v, α' i u = graphCircle (fun p : ℝ × ℝ => B j (p.1 + ψ j, p.2)) 0 v →
      (conj (velocity (α' i) u) *
        velocity (graphCircle (fun p : ℝ × ℝ => B j (p.1 + ψ j, p.2)) 0) v).im ≠ 0 := by
    intro i j u v e
    obtain ⟨s, rfl⟩ := Circle.exp_surjective v
    rw [graphCircle_zero_exp (isBand_phase (R.isBand j) (ψ j)).1] at e
    rw [hvel, ← velocity_graphCircle_zero (R.isBand j)]
    exact hαcore i j u _ (e.trans (graphCircle_zero_exp (R.isBand j) _).symm)
  have hstr := fun j => exists_positive_straighten (isBand_phase (R.isBand j) (ψ j)).1
    (fun p hp => by
      rw [(isBand_phase (R.isBand j) (ψ j)).2.1 p]
      exact R.band_pos j (p.1 + ψ j, p.2) hp)
    (c := fun o : Option (Fin (d + 1)) => o.elim c α')
    (fun o => by cases o; exacts [R.isSmoothEmbedding_long, hα _])
    (fun i k s hi hk => by
      rcases i with _ | i <;> rcases k with _ | k <;> simp only [Option.elim] at hi hk
      · rfl
      · exact absurd ((eq_of_mem_long R hi).1 ▸ hk) (hPμ k)
      · exact absurd ((eq_of_mem_long R hk).1 ▸ hi) (hPμ i)
      · by_contra hne
        exact disjoint_left.1 (hαd fun e => hne (congrArg some e)) hi hk)
    (fun o u v e => by
      rcases o with _ | i <;> simp only [Option.elim] at e ⊢
      · obtain ⟨s, rfl⟩ := Circle.exp_surjective v
        rw [graphCircle_zero_exp (isBand_phase (R.isBand j) (ψ j)).1] at e
        obtain ⟨v, hv, hcv⟩ := (hrad j).exists_velocity_eq (R.isBand j) (fun _ => hcv) (i := ())
          (p := (s + ψ j, 0)) (by simp) e
        rw [hvel, hcv]
        exact (R.isBand j).im_conj_mul_ne_zero (by simp) (by simpa using hv)
      · exact hcross i j u v e)
  choose η hη hη1 σ' B' hB' hB'pos hB'0 hσ hσ2 hσ0 hB'eq hB'rad using hstr
  have hηlt : ∀ j {u : ℝ}, |u| < 1 → |η j * u| < 1 := fun j u hu =>
    abs_mul_lt (hη j) (hη1 j).le hu
  have hgraph : ∀ j, graphCircle (B' j) 0 =
      graphCircle (fun p : ℝ × ℝ => B j (p.1 + ψ j, p.2)) 0 := fun j =>
    graphCircle_zero_congr (hB'0 j)
  have hδle : δ * η (Fin.last d) ≤ δ := mul_le_of_le_one_right R.pos.le (hη1 _).le
  refine ⟨B', δ * η (Fin.last d), fun p => σ (σ' (Fin.last d) p, η (Fin.last d) * p.2),
    { isBand := hB'
      band_pos := hB'pos
      band_disjoint := fun i j p q hp hq e => by
        rw [hB'eq i p hp, hB'eq j q hq] at e
        exact R.band_disjoint i j _ _ (hηlt i hp) (hηlt j hq) e
      notMem_torus := fun i p hp => by
        rw [hB'eq _ p hp]
        exact R.notMem_torus i _ (hηlt _ hp)
      pos := mul_pos R.pos (hη _)
      le_one := hδle.trans R.le_one
      notMem_feet := fun a θ ha => R.notMem_feet a θ (ha.trans (by linarith))
      parallel_notMem_feet := R.parallel_notMem_feet
      contDiff_angle := R.contDiff_angle.comp ((hσ _).prodMk (contDiff_const.mul contDiff_snd))
      angle_add_two_pi := fun s u => by simp only [hσ2, R.angle_add_two_pi]
      angle_zero := fun s => by simp only [hσ0, mul_zero, R.angle_zero]
      level_band := fun p hp => by
        rw [hB'eq _ p hp, hψ, add_zero, R.level_band _ (hηlt _ hp)]
        simp only [mul_assoc]
      level_core := fun j => by
        rw [hgraph, (isBand_phase (R.isBand j) (ψ j)).2.2, R.level_core]
      level_long := R.level_long
      isSmoothEmbedding_long := R.isSmoothEmbedding_long
      long_zero := by rw [hB'0, hψ, add_zero]; exact R.long_zero
      isRadial := fun j => by simpa only [hB'0] using hB'rad j
      lower_disjoint := hαd
      crosses_core := fun i j => by simpa only [hgraph] using hcross i j
      crosses_long := hαlong
      zero_notMem := fun j i m => by rw [hB'0]; exact hP j i m }, hB'0⟩

end FurtherProofs.ContactClass

end
