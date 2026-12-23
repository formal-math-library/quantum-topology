/-
The families of a wave and a graph at the meridian do not disconnect the surface.
-/
import Canon.Lemmas.FloerAnalysis.SURG.BandScale
import Canon.Lemmas.FloerAnalysis.SURG.EndClassFamilies
import Canon.Lemmas.FloerAnalysis.SURG.TriangleBands
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.ProductFamilies

/-!
# Complements of families of graphs

The cores do not disconnect the surface, and pushing out of the bands they can be replaced by any
graphs in them.  In the same way small waves over the cores of the tunnels can be moved, about
them, to others beside any curve off the middle halves of the tunnels.

## Main results

* `KnotFloer.SurgeryFormula.isPreconnected_waveFamily_graph`: the complement is preconnected.
* `KnotFloer.SurgeryFormula.isPreconnected_waveFamily_zero`: the waves can be flattened.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Manifold3 FloerAnalysis FloerAnalysis.Surgery HeegaardFloer
open FloerAnalysis.Isotopy (wave periodic_wave abs_wave_le)

noncomputable section

namespace KnotFloer.SurgeryFormula

/-- **A sheared band**: the middle of a band about a graph, made a band. -/
private theorem isBand_shear {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}
    (hG : Isotopy.IsBand G) {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hper : Periodic v (2 * π)) {c : ℝ}
    (hc : 0 < c) (hvc : ∀ s, |v s| + c ≤ 1) :
    Isotopy.IsBand fun p : ℝ × ℝ => G (p.1, v p.1 + c * p.2) := by
  have hsmall : ∀ p : ℝ × ℝ, |p.2| < 1 → |v p.1 + c * p.2| < 1 := fun p hp => by
    refine ((abs_add_le _ _).trans_lt ?_).trans_le (hvc p.1)
    rw [abs_mul, abs_of_pos hc]
    have := mul_lt_mul_of_pos_left hp hc
    linarith
  refine ⟨hG.contMDiff.comp (contDiff_fst.prodMk
    ((hv.comp contDiff_fst).add (contDiff_const.mul contDiff_snd))).contMDiff,
    fun s t => ?_, fun p hp => ?_, fun p q hp hq h => ?_⟩
  · rw [show v (s + 2 * π) = v s from hper s]
    exact hG.periodic s _
  · let e : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
      { toFun := fun q => (q.1, v q.1 + c * q.2)
        invFun := fun q => (q.1, c⁻¹ * (q.2 - v q.1))
        left_inv := fun q => Prod.ext rfl (by simp [hc.ne'])
        right_inv := fun q => Prod.ext rfl (by simp [hc.ne'])
        contMDiff_toFun := (contDiff_fst.prodMk
          ((hv.comp contDiff_fst).add (contDiff_const.mul contDiff_snd))).contMDiff
        contMDiff_invFun := (contDiff_fst.prodMk
          (contDiff_const.mul (contDiff_snd.sub (hv.comp contDiff_fst)))).contMDiff }
    exact (e.isLocalDiffeomorph p).comp _ _ (hG.isLocalDiffeomorphAt (e p) (hsmall p hp))
  · obtain ⟨h2, k, hk⟩ := hG.injective _ _ (hsmall p hp) (hsmall q hq) h
    refine ⟨?_, k, hk⟩
    simp only at h2 hk
    rw [show p.1 = q.1 + k * (2 * π) by linarith, (hper.int_mul k) q.1] at h2
    exact mul_left_cancel₀ hc.ne' (add_left_cancel h2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}
  {F : WindingFrame S (t + 1)}

/-- **The complement of a family of waves and a graph is preconnected.** -/
theorem isPreconnected_waveFamily_graph {v : ℝ × ℝ} (hv : |v.1| + |v.2| ≤ 1 / 2) {h : ℝ → ℝ}
    (hper : Periodic h (2 * π)) (hb : ∀ s, |h s| < 3 / 4) :
    IsPreconnected (circleSet (waveFamily F v (graphCircle (F.band F.μ) h)))ᶜ := by
  have := F.isOfType.t2Space
  set g : Fin (t + 1) → ℝ → ℝ := update (fun _ => wave v) F.μ h
  have hg : waveFamily F v (graphCircle (F.band F.μ) h) =
      fun j => graphCircle (F.band j) (g j) := funext fun j => by
    rcases eq_or_ne j F.μ with rfl | hj
    · simp [g, waveFamily_self]
    · simp [g, hj, waveFamily_of_ne]
  have hgp : ∀ j, Periodic (g j) (2 * π) := fun j => by
    rcases eq_or_ne j F.μ with rfl | hj
    · simpa [g] using hper
    · simpa [g, hj] using periodic_wave v
  have hgb : ∀ j s, |g j s| < 3 / 4 := fun j s => by
    rcases eq_or_ne j F.μ with rfl | hj
    · simpa [g] using hb s
    · simpa [g, hj] using ((abs_wave_le v s).trans hv).trans_lt (by norm_num)
  have hcirc : ∀ {e : Fin (t + 1) → ℝ → ℝ}, (∀ j, Periodic (e j) (2 * π)) →
      circleSet (fun j => graphCircle (F.band j) (e j)) =
        (⋃ j, range fun s => F.band j (s, e j s)) ∪ ∅ := fun he => by
    rw [union_empty]
    exact iUnion_congr fun j => range_graphCircle ((F.isBand j).periodic_graph (he j))
  have hcore := F.core_isPreconnected
  rw [hcirc fun _ _ => rfl] at hcore
  rw [hg, hcirc hgp]
  exact isPreconnected_diff_graphs F.isBand F.band_disjoint (fun _ _ _ => notMem_empty _)
    (a := 3 / 4) (by norm_num) hgp hgb
    (isPreconnected_diff_strips F.isBand F.band_disjoint (fun _ _ _ => notMem_empty _)
      (by norm_num) (by norm_num) hcore)


/-- A family of waves as graphs over the cores of the tunnels with its curve at the meridian. -/
theorem circleSet_waveFamily (v : ℝ × ℝ) (γ : Circle → S) :
    circleSet (waveFamily F v γ) =
      (⋃ i : Fin t, range fun s => F.band (F.μ.succAbove i) (s, wave v s)) ∪ range γ := by
  ext p
  constructor
  · intro h
    obtain ⟨j, u, rfl⟩ := mem_iUnion.1 h
    rcases eq_or_ne j F.μ with rfl | hj
    · exact Or.inr ⟨u, by rw [waveFamily_self]⟩
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      exact Or.inl (mem_iUnion.2 ⟨i, s, (waveFamily_exp v γ (Fin.succAbove_ne _ i) s).symm⟩)
  · rintro (h | ⟨u, rfl⟩)
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨_, Circle.exp s, waveFamily_exp v γ (Fin.succAbove_ne _ i) s⟩
    · exact mem_iUnion.2 ⟨F.μ, u, by rw [waveFamily_self]⟩

/-- **Waves an eighth apart** cut off the same: about the first the strips hold the second. -/
theorem isPreconnected_waveFamily_of_near {v u : ℝ × ℝ} (hv : |v.1| + |v.2| ≤ 1 / 4)
    (hd : |(u - v).1| + |(u - v).2| ≤ 1 / 8) {γ : Circle → S} (hγ : MissesTunnels F γ)
    (h : IsPreconnected (circleSet (waveFamily F v γ))ᶜ) :
    IsPreconnected (circleSet (waveFamily F u γ))ᶜ := by
  have := F.isOfType.t2Space
  set G : Fin t → ℝ × ℝ → S := fun i p =>
    F.band (F.μ.succAbove i) (p.1, wave v p.1 + 1 / 4 * p.2) with hG
  have hband : ∀ i, Isotopy.IsBand (G i) := fun i =>
    isBand_shear (F.isBand _) (Isotopy.contDiff_wave v) (periodic_wave v) (by norm_num)
      fun s => by linarith [(abs_wave_le v s).trans hv]
  have hhalf : ∀ p : ℝ × ℝ, |p.2| < 1 → |wave v p.1 + 1 / 4 * p.2| ≤ 1 / 2 := fun p hp => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith [(abs_wave_le v p.1).trans hv]
  have hd' : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j :=
    fun i j p q hp hq e => Fin.succAbove_right_injective (F.band_disjoint _ _ _ _
      ((hhalf p hp).trans_lt (by norm_num)) ((hhalf q hq).trans_lt (by norm_num)) e)
  have hD : ∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ∉ range γ := fun i p hp ⟨u, hu⟩ =>
    hγ _ (Fin.succAbove_ne _ i) _ (hhalf p hp) u hu.symm
  rw [circleSet_waveFamily] at h ⊢
  have hcore : ∀ i, (range fun s => F.band (F.μ.succAbove i) (s, wave v s)) =
      range fun s => G i (s, 0) := fun i => by simp [hG]
  have hgraph : ∀ i, (range fun s => F.band (F.μ.succAbove i) (s, wave u s)) =
      range fun s => G i (s, 4 * (wave u s - wave v s)) := fun i =>
    congrArg range (funext fun s => congrArg (fun y => F.band _ (s, y)) (by simp))
  simp only [hcore] at h
  simp only [hgraph]
  refine isPreconnected_diff_graphs hband hd' hD (a := 3 / 4) (by norm_num)
    (fun _ s => by simp only [periodic_wave u s, periodic_wave v s]) (fun _ s => ?_)
    (isPreconnected_diff_strips hband hd' hD (by norm_num) (by norm_num) h)
  have := (abs_wave_le (u - v) s).trans hd
  rw [Isotopy.wave_sub] at this
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

/-- **The waves can be flattened**: in two steps, halving them. -/
theorem isPreconnected_waveFamily_zero {v : ℝ × ℝ} (hv : |v.1| + |v.2| ≤ 1 / 4)
    {γ : Circle → S} (hγ : MissesTunnels F γ)
    (h : IsPreconnected (circleSet (waveFamily F v γ))ᶜ) :
    IsPreconnected (circleSet (waveFamily F 0 γ))ᶜ := by
  have e : ∀ x : ℝ, |x / 2| = |x| / 2 := fun x => by rw [abs_div, abs_two]
  refine isPreconnected_waveFamily_of_near (v := (v.1 / 2, v.2 / 2)) ?_ ?_ hγ
    (isPreconnected_waveFamily_of_near hv ?_ hγ h) <;>
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, zero_sub, abs_neg,
      half_sub, e] <;>
    linarith [abs_nonneg v.1, abs_nonneg v.2]

end KnotFloer.SurgeryFormula

end
