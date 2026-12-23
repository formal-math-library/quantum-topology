/-
The corners of the product of the twisted surgery triangle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingTheta
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalIdentity
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductWaves
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedSmall
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedSpiral

/-!
# The corners of the product

In the bands of the tunnels, halved so that their strips miss the curves at the meridian, the
waves of the first family, the translates and the cores are waves, and the first corners take
there the top crossing of the first two.  Beside the first corners, whose crossing at the meridian
is that of the strands `i` and `i + m q`, the pair of the translates and cores has a corner at
each residue with the crossing of that strand of the second curve with the meridian, and so has
the pair of the waves and cores with the strand of the first curve.

## Main definitions

* `KnotFloer.SurgeryFormula.tunnelBand`: the halved bands.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.secondCorner`, `thirdCorner`: the corners with the
  cores.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.firstCorner_eq`, `secondCorner_eq`, `thirdCorner_eq`:
  the corners by tops and points of the band of the meridian.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (IsBand IsBandFamily IsPositiveAt wave topPoint topAngle waveArg)
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {φ : ℝ}

/-- The band `j` with half its width. -/
def tunnelBand (F : WindingFrame S (t + 1)) (j : Fin (t + 1)) (p : ℝ × ℝ) : S :=
  F.band j (p.1, p.2 / 2)

/-- The wave of the first family in a halved band. -/
def firstWave (φ : ℝ) : ℝ × ℝ :=
  (Real.cos φ / 4, Real.sin φ / 4)

/-- The wave of the translates in a halved band. -/
def secondWave : ℝ × ℝ :=
  (1 / 2, 0)

variable {F : WindingFrame S (t + 1)}

/-- The halved bands are disjoint bands. -/
theorem isBandFamily_tunnelBand : IsBandFamily (∅ : Set S) (tunnelBand F) where
  isBand j := by
    have hh : ∀ {x : ℝ}, |x| < 1 → |x / 2| < 1 := fun {x} hx => by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_nonneg x]
    refine ⟨(F.isBand j).contMDiff.comp
      (contDiff_fst.prodMk (contDiff_snd.div_const 2)).contMDiff,
      fun s u => (F.isBand j).periodic s (u / 2), fun p hp => ?_, fun p r hp hr h => ?_⟩
    · set A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
        (ContinuousLinearEquiv.smulLeft (Units.mk0 (2⁻¹ : ℝ) (by norm_num))) with hA
      have hA' : ∀ x, A x = (x.1, x.2 / 2) := fun x => Prod.ext rfl (by
        simp [hA, div_eq_inv_mul])
      rw [show tunnelBand F j = F.band j ∘ A from funext fun x => by rw [comp_apply, hA']; rfl]
      exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S (A.toDiffeomorph.isLocalDiffeomorph p)
        ((F.isBand j).isLocalDiffeomorphAt (A p) (by rw [hA']; exact hh hp))
    · obtain ⟨h2, k, hk⟩ := (F.isBand j).injective _ _ (hh hp) (hh hr) h
      exact ⟨by simpa using h2, k, hk⟩
  eq_of_apply_eq i j p r hp hr h := by
    refine F.band_disjoint i j _ _ ?_ ?_ h <;>
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] <;>
      linarith [abs_nonneg p.2, abs_nonneg r.2]
  notMem _ _ _ := notMem_empty _

/-- In the halved bands the waves of the first family, the translates and the cores are waves. -/
theorem families_eq_wave {γ δ : Circle → S} {j : Fin (t + 1)} (hj : j ≠ F.μ) (s : ℝ) :
    shiftedFamily F φ γ j (Circle.exp s) = tunnelBand F j (s, wave (firstWave φ) s) ∧
      fractionalFamily F δ j (Circle.exp s) = tunnelBand F j (s, wave secondWave s) ∧
      F.core j (Circle.exp s) = tunnelBand F j (s, wave 0 s) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [shiftedFamily_exp φ γ hj, tunnelBand]
    refine congrArg (fun x => F.band j (s, x)) ?_
    simp only [shiftHeight, wave, firstWave, Real.sin_add]
    ring
  · rw [fractionalFamily_exp δ hj, tunnelBand]
    refine congrArg (fun x => F.band j (s, x)) ?_
    simp only [translateHeight, wave, secondWave]
    ring
  · rw [F.core_exp, tunnelBand]
    simp [wave]

variable [RiemannSurface S]

/-- The halved bands are positive. -/
theorem isPositiveAt_tunnelBand (j : Fin (t + 1)) : IsPositiveAt (tunnelBand F j) 0 := by
  have hB := F.isBand j
  refine (hB.isPositiveAt_comp (A := fun p : ℝ × ℝ => (p.1, p.2 / 2))
    (by fun_prop) (by simp) ?_).2
    (F.isPositiveAt_band j)
  have hd : HasFDerivAt (fun p : ℝ × ℝ => (p.1, p.2 / 2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((2 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ))
        (0, 0) := by
    refine hasFDerivAt_fst.prodMk ?_
    simpa [div_eq_inv_mul] using
      (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).const_mul (2 : ℝ)⁻¹
  rw [hd.fderiv]
  simp

/-- A crossing of two waves in a halved band where the second rises is their top. -/
theorem tunnelBand_eq_top {v v' : ℝ × ℝ} {j : Fin (t + 1)} {s : ℝ}
    (h : wave v' s = wave v s) (hd : 0 < wave (-v'.2, v'.1) s - wave (-v.2, v.1) s) :
    tunnelBand F j (s, wave v s) = topPoint (tunnelBand F) v v' j := by
  classical
  rw [band_eq_waveArg (isBandFamily_tunnelBand.isBand j) h hd, topPoint, topAngle,
    if_pos (isPositiveAt_tunnelBand j), add_zero]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η : ℝ} {γ δ : Circle → S}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

omit [RiemannSurface S] in
/-- The two curves on the core and at their crossings. -/
theorem corner_apply (i : ℤ) :
    γ (cornerParam a₀ δ₀ q n m a c i) =
        F.band F.μ (b + slotLevel q ε i, cornerHeight m a c) ∧
      γ (strandParam a₀ δ₀ q n i 0) = F.band F.μ (b + slotLevel q ε i, 0) ∧
      δ (strandParam a₀ δ₀ q (n + q * m) i 0) =
        F.band F.μ (b + c + slotLevel q ε i - π * (2 * a + 1), 0) := by
  obtain ⟨h1, -⟩ := D.cornerHeight_spec
  have hθ : |cornerHeight m a c| ≤ 3 / 4 := abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have h0 : |(0 : ℝ)| ≤ 3 / 4 := by norm_num
  rw [cornerParam, D.first.apply_strandParam i hθ, D.first.apply_strandParam i h0,
    D.second.apply_strandParam i h0]
  exact ⟨by rw [turnLevel_of_le (by linarith [h1.2])], by rw [turnLevel_of_le (by norm_num)],
    by rw [twistLevel_middle ⟨by norm_num, by norm_num⟩]⟩

/-- **The first corner** by the top and the point of the band of the meridian. -/
theorem firstCorner_eq (i : ℤ) : (D.firstCorner i).1 = SymmetricProductSpace.mk
    (update (fun j => topPoint (tunnelBand F) (firstWave φ) secondWave j) F.μ
      (F.band F.μ (b + slotLevel q ε i, cornerHeight m a c))) := by
  refine congrArg SymmetricProductSpace.mk (funext fun j => ?_)
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [update_self, shiftedFamily_self, cornerTuple, update_self, (D.corner_apply i).1]
  rw [update_of_ne hj, cornerTuple, update_of_ne hj, (families_eq_wave (δ := δ) hj _).1]
  obtain ⟨A, hA, hsin⟩ := exists_translateHeight_sub_shiftHeight φ
  have hwave : ∀ s, wave secondWave s - wave (firstWave φ) s =
      2 * A * Real.sin (s - cornerAngle φ) := fun s => by
    rw [mul_assoc, ← hsin s]
    simp only [wave, secondWave, firstWave, translateHeight, shiftHeight, Real.sin_add]
    ring
  have hcos : HasDerivAt (fun s => wave secondWave s - wave (firstWave φ) s) (2 * A)
      (cornerAngle φ) :=
    ((((hasDerivAt_id' (cornerAngle φ)).sub_const (cornerAngle φ)).sin).const_mul
      (2 * A)).congr_deriv (by simp) |>.congr_of_eventuallyEq (Eventually.of_forall hwave)
  refine tunnelBand_eq_top ?_ ?_
  · have := hwave (cornerAngle φ)
    rw [sub_self, Real.sin_zero, mul_zero] at this
    linarith
  · rw [((Isotopy.hasDerivAt_wave secondWave _).sub
      (Isotopy.hasDerivAt_wave (firstWave φ) _)).unique hcos]
    positivity

omit [RiemannSurface S] in
/-- The tops of the waves and translates with the cores lie on the families. -/
theorem corner_mem (i : ℤ) (j : Fin (t + 1)) :
    fractionalFamily F δ j
        (update (fun _ => Circle.exp π) F.μ (strandParam a₀ δ₀ q (n + q * m) i 0) j) ∈
        range (F.core j) ∧
      shiftedFamily F φ γ j
        (update (fun _ => Circle.exp (π - φ)) F.μ (strandParam a₀ δ₀ q n i 0) j) ∈
        range (F.core j) := by
  rcases eq_or_ne j F.μ with rfl | hj
  · simp only [update_self, shiftedFamily_self, fractionalFamily_self, (D.corner_apply i).2.1,
      (D.corner_apply i).2.2]
    exact ⟨⟨_, F.core_exp _ _⟩, ⟨_, F.core_exp _ _⟩⟩
  · simp only [update_of_ne hj, shiftedFamily_exp φ γ hj, fractionalFamily_exp δ hj]
    refine ⟨⟨Circle.exp π, ?_⟩, ⟨Circle.exp (π - φ), ?_⟩⟩
    · simp [F.core_exp, translateHeight]
    · rw [F.core_exp]
      simp [shiftHeight]

/-- **The second corner** of the residue `k`. -/
def secondCorner (k : Fin q) : Gen (fractionalFamily F δ) F.core :=
  ⟨SymmetricProductSpace.mk fun j =>
      fractionalFamily F δ j (spiralCorner F.μ a₀ δ₀ q (n + q * m) k j),
    mk_mem_torus _ _, _, fun j => (D.corner_mem (k : ℕ) j).1, rfl⟩

/-- **The third corner**, of the waves and cores, at the strand of the residue `k`. -/
def thirdCorner (k : Fin q) : Gen (shiftedFamily F φ γ) F.core :=
  ⟨SymmetricProductSpace.mk fun j => shiftedFamily F φ γ j
      (update (fun _ => Circle.exp (π - φ)) F.μ (strandParam a₀ δ₀ q n (k : ℕ) 0) j),
    mk_mem_torus _ _, _, fun j => (D.corner_mem (k : ℕ) j).2, rfl⟩

/-- **The second corner** by the top and the point of the band of the meridian. -/
theorem secondCorner_eq (k : Fin q) : (D.secondCorner k).1 = SymmetricProductSpace.mk
    (update (fun j => topPoint (tunnelBand F) secondWave 0 j) F.μ
      (F.band F.μ (b + c + ε * (k : ℕ) - π * (2 * a + 1), 0))) := by
  refine congrArg SymmetricProductSpace.mk (funext fun j => ?_)
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [update_self, spiralCorner, update_self, fractionalFamily_self, (D.corner_apply _).2.2,
      IsMiddleCluster.slotLevel_residue (by positivity) (by exact_mod_cast k.2), Int.cast_natCast]
  · rw [update_of_ne hj, spiralCorner, update_of_ne hj,
      (families_eq_wave (φ := φ) (γ := γ) hj π).2.1]
    exact tunnelBand_eq_top (by simp [wave, secondWave]) (by simp [wave, secondWave])

/-- **The third corner** by the top and the point of the band of the meridian. -/
theorem thirdCorner_eq (k : Fin q) : (D.thirdCorner k).1 = SymmetricProductSpace.mk
    (update (fun j => topPoint (tunnelBand F) (firstWave φ) 0 j) F.μ
      (F.band F.μ (b + ε * (k : ℕ), 0))) := by
  refine congrArg SymmetricProductSpace.mk (funext fun j => ?_)
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [update_self, update_self, shiftedFamily_self, (D.corner_apply _).2.1,
      IsMiddleCluster.slotLevel_residue (by positivity) (by exact_mod_cast k.2), Int.cast_natCast]
  · rw [update_of_ne hj, update_of_ne hj, (families_eq_wave (δ := δ) hj (π - φ)).1]
    refine tunnelBand_eq_top ?_ ?_
    · simp [wave, firstWave, Real.sin_pi_sub, Real.cos_pi_sub]
      ring
    · simp only [wave, firstWave, Prod.fst_zero, Prod.snd_zero, neg_zero, zero_mul, add_zero,
        zero_sub, Real.sin_pi_sub, Real.cos_pi_sub]
      linarith [Real.sin_sq_add_cos_sq φ]

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
