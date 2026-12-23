/-
The window data of given lifts in the bands.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.GeometryHook

/-!
# The window data of given lifts

Lifts `M` in the bands of a frame give winding data: along the cores their middles, along the
translates their values there.  So on a surgery geometry the lifts of a gap extend to one bound
and, for every shift and number of turns, a lift and the classes over the generators of the knot,
with the lifts along the family those of `M`.

## Main results

* `KnotFloer.SurgeryFormula.exists_windingData_of_bandLifts`: the winding data.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_bandWindow`: the windows of given lifts.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {Hb : Fin d → ℝ → ℝ} {M : Fin d → ℝ × ℝ → ℝ}

omit [Nonempty S] in
/-- **The winding data of lifts in the bands.** -/
theorem exists_windingData_of_bandLifts (hM : F.IsBandLifts Hb M) :
    ∃ Hb' H, IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
        (fun _ => id) F.map Hb' H ∧ F.IsBandLifts Hb' M ∧
      ∀ j, j ≠ F.μ → ∀ s, H j s = M j (s, translateHeight s) := by
  obtain ⟨Hb₀, H₀, hW⟩ := F.isWindingData
  have hcore : ∀ j, IsCircleLift F.map (F.core j) fun s => M j (s, 0) := fun j =>
    ⟨(hM.continuous j).comp (continuous_id.prodMk continuous_const),
      fun s => by rw [hM.exp_eq, F.core_exp]⟩
  refine ⟨fun j s => M j (s, 0), fun j => if j = F.μ then H₀ j else fun s =>
    M j (s, translateHeight s), ?_, ⟨hM.continuous, hM.exp_eq, hM.add_two_pi,
      fun j i u hu t ht => ?_⟩, fun j hj s => by simp [if_neg hj]⟩
  · refine
    { isBand := hW.isBand
      isRadial := hW.isRadial
      disjoint := hW.disjoint
      isRadius := hW.isRadius
      notMem_level := hW.notMem_level
      meridian := hW.meridian
      apply_one := hW.apply_one
      isLift_meridian := hcore F.μ
      degree_meridian := fun s => by simp [hM.add_two_pi, WindingFrame.coreDegree]
      isLift := fun j => ?_
      degree_zero := fun j θ => ?_
      bijOn := hW.bijOn
      turns_eq := fun j hj i u hu => ?_ }
    · split_ifs with hj
      · exact hW.isLift j
      · exact ⟨(hM.continuous j).comp (continuous_id.prodMk translateHeight_spec.1.continuous),
          fun s => by
            rw [hM.exp_eq, WindingFrame.longFamily, update_of_ne hj, graphCircle,
              Manifold.circleDescent_exp ((F.isBand j).periodic_graph translateHeight_spec.2.1)]⟩
    · split_ifs with hj
      · exact hW.degree_zero j θ
      · simp [hM.add_two_pi, WindingFrame.coreDegree, hj, translateHeight_spec.2.1 θ]
    · have hq : F.coreAngle j u = Complex.arg u := if_neg hj
      have hsm := (translateHeight_spec.2.2 (Complex.arg u)).trans_lt
        (by norm_num : (1 / 4 : ℝ) < 1)
      simp only [id_eq, if_neg hj]
      have h₁ := hM.apply_crossing j i u hu (translateHeight (Complex.arg u)) hsm
      have h₂ := hM.apply_crossing j i u hu 0 (by norm_num)
      rw [hq] at h₁ h₂
      rw [Surgery.turns_eq (H := fun s => M j (s, translateHeight s)) h₁,
        Surgery.turns_eq (H := fun s => M j (s, 0)) h₂]
  · rw [hM.apply_crossing j i u hu t ht,
      Surgery.turns_eq (H := fun s => M j (s, 0)) (hM.apply_crossing j i u hu 0 (by norm_num))]

namespace SurgeryGeometry

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n)

/-- **The windows of given lifts**: with the same `M` and `R` one bound serves all systems, and
the lifts along each family are those of `M` with that of its curve. -/
theorem exists_bandWindow {Hb : Fin (G.t + 1) → ℝ → ℝ} {M : Fin (G.t + 1) → ℝ × ℝ → ℝ}
    {R : ℝ × ℝ → ℝ} (hM : G.F.IsBandLifts Hb M)
    (hR : IsGapLift T (Diag.level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ G.η (M G.F.μ) R) :
    ∃ (Hb' H : Fin (G.t + 1) → ℝ → ℝ) (B : ℤ),
      IsWindingData (G.F.band G.F.μ) G.F.lower G.F.core G.F.longFamily (G.F.level G.F.μ) G.F.μ
          G.F.s₀ (fun _ => id) G.F.map Hb' H ∧
      G.F.IsBandLifts Hb' M ∧
      (∀ Hw, update H G.F.μ Hw = familyLifts G.F M Hw) ∧
      ∀ c : ℝ, c < 0 → -c ≤ G.ε / 2 → ∀ m a : ℕ, a < m → |n| < q * m →
        ∃ (Hw : ℝ → ℝ) (x₀ : ℝ),
          IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε (G.b + c)
            (twistLevel q n m a G.ε (G.b + c)) (G.δ c m a) (M G.F.μ) R Hw ∧
          x₀ ∈ Ioo (G.a₀ + G.δ₀ * (3 / 4)) (G.a₀ + 2 * π - G.δ₀ * (3 / 4)) ∧
          (∀ i : ℤ, G.δ c m a (Circle.exp (cutPosition x₀ q i)) ∉ circleSet G.F.lower) ∧
          ∀ (N : ℕ) (t : ℤ), (N : ℤ) = n + q * m → q * B + |n| < q * a + t →
            q * a + t + (q * B + |n|) < q * m →
            (∀ v, generatorStrand G.F q a Hb' t v ∈ Ico (max 0 (-n)) (q * m + min 0 n)) ∧
            ∃ E : ↥(torus (range ∘ G.F.lower) ∩ torus (range ∘ G.F.core)) ≃
                {y : ↥(torus (range ∘ G.F.lower) ∩
                    torus (range ∘ fractionalFamily G.F (G.δ c m a))) //
                  (q : ZMod N) * surgeryLabel N (fractionalFamily G.F (G.δ c m a))
                    (update H G.F.μ Hw) y = ((-(q * a + t) : ℤ) : ZMod N)},
              ∀ v, torusParam (fractionalFamily G.F (G.δ c m a)) (E v).1.1 =
                largeTuple G.F.μ G.a₀ G.δ₀ q (n + q * m) (twistLevel q n m a G.ε (G.b + c)) G.F.s₀
                  (torusParam G.F.core v.1) (generatorStrand G.F q a Hb' t v) := by
  obtain ⟨Hb', H, hW, hM', hH⟩ := exists_windingData_of_bandLifts hM
  obtain ⟨B, hB⟩ := G.exists_windowData hW hM' hR
  refine ⟨Hb', H, B, hW, hM', fun Hw => funext fun j => ?_, hB⟩
  rcases eq_or_ne j G.F.μ with rfl | hj
  · simp [familyLifts]
  · rw [familyLifts, update_of_ne hj, update_of_ne hj]
    exact funext (hH j hj)

end SurgeryGeometry

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
