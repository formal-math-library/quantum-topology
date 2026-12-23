/-
The Levi-Civita connection of a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cylinder

/-!
# The Levi-Civita connection of a cylinder

On the cylinder over a Riemannian manifold the direction of the line is parallel, and the
Levi-Civita connection is that of the slices.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.cylinder_bracket_succ`: the brackets.
* `FurtherProofs.InstantonKnot.MetricFrame.cylinder_connection_zero`,
  `FurtherProofs.InstantonKnot.MetricFrame.cylinder_connection_succ`: the connection.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {n : ℕ} {p : ℝ × N}

section Snd

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : N → V}
  {e : Fin n → (y : N) → TangentSpace I y}

/-- A function of the point of the slice does not change along the line. -/
theorem frameDeriv_cylinderFrame_zero_comp_snd (hg : MDifferentiableAt I 𝓘(ℝ, V) g p.2) :
    frameDeriv (cylinderFrame e) 0 (fun q => g q.2) p = 0 :=
  (frameDeriv_cylinderFrame_zero (hg.comp p mdifferentiableAt_snd)).trans (deriv_const p.1 (g p.2))

/-- The derivatives of a function of the point of the slice. -/
theorem frameDeriv_cylinderFrame_succ_comp_snd (hg : MDifferentiableAt I 𝓘(ℝ, V) g p.2)
    (i : Fin n) : frameDeriv (cylinderFrame e) i.succ (fun q => g q.2) p = frameDeriv e i g p.2 :=
  frameDeriv_cylinderFrame_succ (hg.comp p mdifferentiableAt_snd) i

end Snd

variable [IsManifold I ∞ N]

namespace MetricFrame

variable (T : MetricFrame I N n) {k : T.Index}

/-- The gauges of the cylinder. -/
theorem cylinder_gauge (k : T.Index) : T.cylinder.gauge k = cylinderFrame (T.gauge k) := by
  funext i p
  refine (sum_smul_cylinderFrame _ p).trans (Fin.cases (Prod.ext rfl ?_) (fun i => rfl) i)
  show ∑ j, (0 : ℝ) • (T.frame j p.2 : E) = 0
  simp

variable [FiniteDimensional ℝ E] [BoundarylessManifold I N]

/-- The brackets have no component in the direction of the line. -/
theorem cylinder_bracket_right_zero (hk : p.2 ∈ T.source k) (i j : Fin (n + 1)) :
    T.cylinder.bracket k i j 0 p = 0 := by
  have h0 (j : Fin (n + 1)) : frameDeriv (cylinderFrame (T.gauge k)) j
      (Prod.fst : ℝ × N → ℝ) = fun _ => Fin.cons (α := fun _ => ℝ) 1 0 j := by
    funext q
    refine Fin.cases ?_ (fun j => ?_) j
    · exact (frameDeriv_cylinderFrame_zero mdifferentiableAt_fst).trans (deriv_id _)
    · exact (frameDeriv_cylinderFrame_succ mdifferentiableAt_fst j).trans
        (frameDeriv_fun_const _ _ _ _)
  have h := T.cylinder.frameDeriv_gauge_frameDeriv_sub (x := p) hk
    (f := (Prod.fst : ℝ × N → ℝ)) contMDiffAt_fst i j
  rw [cylinder_gauge] at h
  simpa [h0, Fin.sum_univ_succ, frameDeriv_fun_const] using h.symm

/-- The commutators of the derivatives of a function of the point of the slice. -/
private theorem sum_cylinder_bracket {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {φ : N → V} (hφ : ContMDiffAt I 𝓘(ℝ, V) 2 φ p.2) (hk : p.2 ∈ T.source k) (j : Fin n) :
    ∑ m : Fin n, T.cylinder.bracket k 0 j.succ m.succ p • frameDeriv (T.gauge k) m φ p.2 = 0 ∧
      ∀ i : Fin n, ∑ m : Fin n, T.cylinder.bracket k i.succ j.succ m.succ p •
        frameDeriv (T.gauge k) m φ p.2 =
          ∑ m, T.bracket k i j m p.2 • frameDeriv (T.gauge k) m φ p.2 := by
  have : IsManifold I 2 N := IsManifold.of_le (n := ∞) ENat.LEInfty.out
  have hd (j) := mdifferentiableAt_frameDeriv (i := j)
    ((T.isLocalFrameOn_gauge k).contMDiffAt (T.isOpen_source k) hk j) hφ
  have h1 : ∀ᶠ q : ℝ × N in 𝓝 p, MDifferentiableAt I 𝓘(ℝ, V) φ q.2 :=
    continuousAt_snd.eventually (((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hφ).mono
      fun y hy => hy.mdifferentiableAt (by simp))
  have hc (i) {f g : ℝ × N → V} (h : f =ᶠ[𝓝 p] g) : frameDeriv (cylinderFrame (T.gauge k)) i f p =
      frameDeriv (cylinderFrame (T.gauge k)) i g p :=
    congrArg (fun L : ℝ × E →L[ℝ] V => L (cylinderFrame (T.gauge k) i p)) h.mfderiv_eq
  have h2 (i) := hc i (f := frameDeriv (cylinderFrame (T.gauge k)) 0 fun q => φ q.2)
    (g := fun _ => 0) (h1.mono fun q hq => frameDeriv_cylinderFrame_zero_comp_snd hq)
  have h3 (i) (j : Fin n) := hc i (h1.mono fun q hq => frameDeriv_cylinderFrame_succ_comp_snd
    (e := T.gauge k) hq j)
  have h4 (i) := T.cylinder.frameDeriv_gauge_frameDeriv_sub (x := p) hk
    (f := fun q : ℝ × N => φ q.2) (hφ.comp p contMDiffAt_snd) i j.succ
  have h5 := h1.self_of_nhds
  simp only [cylinder_gauge, h3, Fin.sum_univ_succ, frameDeriv_cylinderFrame_zero_comp_snd h5,
    frameDeriv_cylinderFrame_succ_comp_snd h5, smul_zero, zero_add] at h4
  refine ⟨?_, fun i => ?_⟩
  · rw [← h4, frameDeriv_cylinderFrame_zero_comp_snd (hd j), h2, frameDeriv_fun_const, sub_zero]
  · rw [← h4, h3, frameDeriv_cylinderFrame_succ_comp_snd (hd j),
      frameDeriv_cylinderFrame_succ_comp_snd (hd i), T.frameDeriv_gauge_frameDeriv_sub hk hφ]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I N] in
/-- Coefficients are determined by the sum of the fields of the frame. -/
private theorem eq_of_sum_eq (hk : p.2 ∈ T.source k) {b c : Fin n → ℝ}
    (h : ∑ m, b m • frameDeriv (T.gauge k) m (extChartAt I p.2) p.2 =
      ∑ m, c m • frameDeriv (T.gauge k) m (extChartAt I p.2) p.2) : b = c := by
  have h1 := (isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source p.2)).injective
  have h2 := ((T.isLocalFrameOn_gauge k).linearIndependent hk).map' _ (LinearMap.ker_eq_bot.2 h1)
  have h3 := Fintype.linearIndependent_iff.1 h2 (fun m => b m - c m) (by
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h)
  exact funext fun m => sub_eq_zero.1 (h3 m)

/-- The direction of the line commutes with the gauges. -/
theorem cylinder_bracket_zero (hk : p.2 ∈ T.source k) (j m : Fin (n + 1)) :
    T.cylinder.bracket k 0 j m p = 0 := by
  have h : IsManifold I 2 N := IsManifold.of_le (n := ∞) ENat.LEInfty.out
  refine Fin.cases (T.cylinder_bracket_right_zero hk 0 j) (fun m => ?_) m
  refine Fin.cases ?_ (fun j => ?_) j
  · linarith [T.cylinder.bracket_swap k 0 0 m.succ p]
  · exact congrFun (T.eq_of_sum_eq (b := fun m => T.cylinder.bracket k 0 j.succ m.succ p) (c := 0)
      hk (((T.sum_cylinder_bracket (contMDiffAt_extChartAt (n := 2)) hk j).1).trans (by simp))) m

/-- **The brackets of the gauges** are those of the slice. -/
theorem cylinder_bracket_succ (hk : p.2 ∈ T.source k) (i j m : Fin n) :
    T.cylinder.bracket k i.succ j.succ m.succ p = T.bracket k i j m p.2 := by
  have h : IsManifold I 2 N := IsManifold.of_le (n := ∞) ENat.LEInfty.out
  exact congrFun (T.eq_of_sum_eq (b := fun m => T.cylinder.bracket k i.succ j.succ m.succ p)
    (c := fun m => T.bracket k i j m p.2) hk
      ((T.sum_cylinder_bracket (contMDiffAt_extChartAt (n := 2)) hk j).2 i)) m

omit [FiniteDimensional ℝ E] [BoundarylessManifold I N] in
variable {T} in
private theorem leviCivita_eq {i j m : Fin n} {x : N} {a b c : ℝ} (ha : T.bracket k i j m x = a)
    (hb : T.bracket k j m i x = b) (hc : T.bracket k m i j x = c) :
    T.leviCivita k i j m x = (a - b + c) / 2 := by
  rw [leviCivita, ha, hb, hc]

variable (hk : p.2 ∈ T.source k)
include hk

private theorem cylinder_bracket_mid_zero (i m : Fin (n + 1)) : T.cylinder.bracket k i 0 m p = 0 :=
  (T.cylinder.bracket_swap k i 0 m p).trans (neg_eq_zero.2 (T.cylinder_bracket_zero hk i m))

private theorem cylinder_leviCivita_zero (j m : Fin (n + 1)) :
    T.cylinder.leviCivita k 0 j m p = 0 :=
  (leviCivita_eq (T.cylinder_bracket_zero hk j m) (T.cylinder_bracket_right_zero hk j m)
    (T.cylinder_bracket_mid_zero hk m j)).trans (by norm_num)

private theorem cylinder_leviCivita_mid_zero (i m : Fin (n + 1)) :
    T.cylinder.leviCivita k i 0 m p = 0 :=
  (leviCivita_eq (T.cylinder_bracket_mid_zero hk i m) (T.cylinder_bracket_zero hk m i)
    (T.cylinder_bracket_right_zero hk m i)).trans (by norm_num)

/-- The connection is trivial along the line. -/
theorem cylinder_connection_zero (j m : Fin (n + 1)) : T.cylinder.connection k 0 p j m = 0 :=
  Finset.sum_eq_zero fun a _ => Fin.cases
    (mul_eq_zero_of_right _ (T.cylinder_leviCivita_zero hk j m)) (fun _ => zero_mul _) a

/-- The direction of the line is parallel. -/
theorem cylinder_connection_left_zero (i m : Fin (n + 1)) : T.cylinder.connection k i p 0 m = 0 :=
  Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ (T.cylinder_leviCivita_mid_zero hk a m)

/-- The direction of the line is parallel. -/
theorem cylinder_connection_right_zero (i j : Fin (n + 1)) : T.cylinder.connection k i p j 0 = 0 :=
  (T.cylinder.connection_swap k i j 0 p).trans
    (neg_eq_zero.2 (T.cylinder_connection_left_zero hk i j))

/-- **The connection on the slices.** -/
theorem cylinder_connection_succ (i j m : Fin n) :
    T.cylinder.connection k i.succ p j.succ m.succ = T.connection k i p.2 j m := by
  refine (Fin.sum_univ_succ fun a => T.cylinder.turn k p a i.succ *
    T.cylinder.leviCivita k a j.succ m.succ p).trans (Eq.trans (congrArg₂ (· + ·)
      (mul_eq_zero_of_right _ (T.cylinder_leviCivita_zero hk j.succ m.succ))
        (Finset.sum_congr rfl fun a _ => congrArg (T.turn k p.2 a i * ·) ?_)) (zero_add _))
  exact leviCivita_eq (T.cylinder_bracket_succ hk a j m) (T.cylinder_bracket_succ hk j m a)
    (T.cylinder_bracket_succ hk m a j)

end MetricFrame

end FurtherProofs.InstantonKnot
