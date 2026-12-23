/-
The discs of a tube in a 3-manifold are turned about the core.
-/
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SameClass
import Canon.Lemmas.Skein.CoreComplement.CoverImplant

/-!
# Turning the discs of a tube

The discs of a tube about a knot are turned about the core, by an angle that depends on the disc and
on the distance from the core and vanishes far from the core.  This is a diffeomorphism of the
3-manifold, homotopic to the identity.

## Main definitions

* `InstantonKnot.discTurn b`: the map of the solid torus.

## Main results

* `InstantonKnot.exists_discTurn`: the diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Metric Knot Skein.CoreComplement

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The discs are turned by the angle `b (t, |w| ^ 2)`. -/
def discTurn (b : ℝ × ℝ → ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, p.2 * Complex.exp (b (p.1, ‖p.2‖ ^ 2) * Complex.I))

/-- The turn keeps the distance from the core. -/
theorem norm_discTurn (b : ℝ × ℝ → ℝ) (p : ℝ × ℂ) : ‖(discTurn b p).2‖ = ‖p.2‖ := by
  rw [discTurn, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Turns by opposite angles are inverse to each other. -/
theorem discTurn_discTurn {b c : ℝ × ℝ → ℝ} (h : ∀ q, b q + c q = 0) (p : ℝ × ℂ) :
    discTurn b (discTurn c p) = p := by
  have h1 : discTurn b (discTurn c p) =
      (p.1, (discTurn c p).2 * Complex.exp (b (p.1, ‖p.2‖ ^ 2) * Complex.I)) := by
    rw [discTurn, norm_discTurn]
    rfl
  rw [h1, discTurn, mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_comm, h,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]

/-- The turns by the multiples of a smooth angle are a smooth family. -/
theorem contDiff_discTurn {b : ℝ × ℝ → ℝ}
    (hb : ContDiff ℝ ∞ fun p : ℝ × ℂ => b (p.1, ‖p.2‖ ^ 2)) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => discTurn (fun p => q.1 * b p) q.2 :=
  (contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).mul
    ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul (hb.comp contDiff_snd))).mul
      contDiff_const).cexp)

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {K : Link (𝓡 3) Y 1}

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The fibres of a tube are the cosets of the periods. -/
theorem tube_eq_iff (T : Tube K) (p q : ℝ × ℂ) :
    T 0 p = T 0 q ↔ p - q ∈ AddSubgroup.zmultiples ((2 * Real.pi, 0) : ℝ × ℂ) := by
  rw [show p = (p.1, p.2) from rfl, show q = (q.1, q.2) from rfl, T.apply_eq_iff,
    AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨-, hw, k, hk⟩
    exact ⟨k, Prod.ext (by simpa using hk.symm) (by simp [hw])⟩
  · rintro ⟨k, hk⟩
    have h1 := congrArg Prod.fst hk
    have h2 := congrArg Prod.snd hk
    simp only [Prod.smul_mk, zsmul_eq_mul, smul_zero, Prod.mk_sub_mk] at h1 h2
    exact ⟨rfl, (sub_eq_zero.1 h2.symm), k, h1.symm⟩

/-- **The discs of a tube are turned about the core.**  This keeps the classes of maps to the
circle. -/
theorem exists_discTurn (T : Tube K) {b : ℝ × ℝ → ℝ}
    (hb : ContDiff ℝ ∞ fun p : ℝ × ℂ => b (p.1, ‖p.2‖ ^ 2))
    (hp : ∀ t s, b (t + 2 * Real.pi, s) = b (t, s)) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ t s, R ^ 2 ≤ s → b (t, s) = 0) :
    ∃ Θ : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y, (∀ p, Θ (T 0 p) = T 0 (discTurn b p)) ∧
      (∀ y ∉ T 0 '' {p | ‖p.2‖ ≤ R}, Θ y = y) ∧
      ∀ η : Y → ℂ, Continuous η → (∀ y, ‖η y‖ = 1) → SameClassOn univ η (η ∘ Θ) := by
  set Γ := AddSubgroup.zmultiples ((2 * Real.pi, 0) : ℝ × ℂ)
  have hloc : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T 0) p := fun p =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun _ => (T.contMDiff_self 0).contMDiffAt)
      (T.mfderiv_self_bijective 0 p)
  have hΓ : ∀ (u : ℝ) z, ∀ γ ∈ Γ, discTurn (fun p => u * b p) (z + γ) =
      discTurn (fun p => u * b p) z + γ := by
    rintro u ⟨t, w⟩ _ ⟨k, rfl⟩
    have h1 : b (t + k * (2 * Real.pi), ‖w‖ ^ 2) = b (t, ‖w‖ ^ 2) :=
      Function.Periodic.int_mul (f := fun t => b (t, ‖w‖ ^ 2)) (fun t => hp t _) k t
    simp [discTurn, h1]
  let C : Set (ℝ × ℂ) := Icc 0 (2 * Real.pi) ×ˢ closedBall 0 R
  have hC : IsCompact C := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hid : ∀ (u : ℝ) z, (∀ γ ∈ Γ, z + γ ∉ C) → discTurn (fun p => u * b p) z = z := by
    rintro u ⟨t, w⟩ h
    have hw : R ≤ ‖w‖ := by
      by_contra! hw
      have ht := sub_toIcoDiv_zsmul_mem_Ico Real.two_pi_pos 0 t
      refine h (-toIcoDiv Real.two_pi_pos 0 t • (2 * Real.pi, 0)) ⟨_, rfl⟩ ⟨?_, ?_⟩
      · rw [zero_add] at ht
        simpa [sub_eq_add_neg] using Ico_subset_Icc_self ht
      · simpa using hw.le
    simp [discTurn, hR t _ (pow_le_pow_left₀ hR0 hw 2)]
  let G : ℝ → Y → Y := fun u => coverImplant (T 0) (discTurn fun p => u * b p)
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × Y => G q.1 q.2 :=
    contMDiff_coverImplant (tube_eq_iff T) hloc (contDiff_discTurn hb) hΓ hC hid
  have hGT : ∀ u p, G u (T 0 p) = T 0 (discTurn (fun p => u * b p) p) := fun u p =>
    coverImplant_apply (tube_eq_iff T) (hΓ u) p
  have hinv : ∀ u v : ℝ, u + v = 0 → ∀ y, G u (G v y) = y := fun u v h y => by
    by_cases hy : y ∈ range (T 0)
    · obtain ⟨p, rfl⟩ := hy
      rw [hGT, hGT, discTurn_discTurn fun q => by rw [← add_mul, h, zero_mul]]
    · simp only [G]
      rw [coverImplant_of_notMem _ hy, coverImplant_of_notMem _ hy]
  have hs : ∀ u, ContMDiff (𝓡 3) (𝓡 3) ∞ (G u) := fun u =>
    hG.comp ((contMDiff_const (c := u)).prodMk contMDiff_id)
  have hfix : ∀ u y, (∀ p, T 0 p = y → ∀ s, u * b (p.1, s) = 0 ∨ s ≠ ‖p.2‖ ^ 2) → G u y = y := by
    intro u y h
    by_cases hy : y ∈ range (T 0)
    · obtain ⟨p, rfl⟩ := hy
      rw [hGT, discTurn, (h p rfl _).resolve_right (not_not.2 rfl)]
      simp
    · exact coverImplant_of_notMem _ hy
  refine ⟨⟨⟨G 1, G (-1), hinv _ _ (by norm_num), hinv _ _ (by norm_num)⟩, hs 1, hs (-1)⟩,
    fun p => ?_, fun y hy => ?_, fun η hη h1 => ?_⟩
  · exact (hGT 1 p).trans (by simp only [one_mul])
  · refine hfix 1 y fun p hpy s => or_iff_not_imp_right.2 fun hs => ?_
    rw [not_not.1 hs, hR, mul_zero]
    exact pow_le_pow_left₀ hR0 (not_lt.1 fun h => hy ⟨p, h.le, hpy⟩) 2
  · refine (SameClassOn.of_continuous (F := fun u y => η (G u y)) (hη.comp hG.continuous)
      (fun _ _ => h1 _) 0 1).congr (fun y _ => congrArg η (hfix 0 y fun _ _ _ => Or.inl ?_))
      fun _ _ => rfl
    exact zero_mul _

end FurtherProofs.InstantonKnot

end
