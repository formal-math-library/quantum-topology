/-
The degrees of the triangles across one step.
-/
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.Proofs.SurgeryLabelJoined
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.MoveDegrees
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SeamLabels

/-!
# The degrees across one step

On the diagram of a step of a surgery of the three-sphere one residue of `q` times the label means
one class of generators.  With loops of every turn at the meridian and the waves in the tunnels,
the rigid triangles at a corner of the step then move the residue by the shift of the step and the
grading by one number for each residue, plus twice their multiplicity at the basepoint.

Ozsváth and Szabó, *Knot Floer homology and rational surgeries*, Section 4.

## Main results

* `KnotFloer.SurgeryFormula.IsStepSystem.whitneyClass_of_label_eq`: one residue, joined.
* `KnotFloer.SurgeryFormula.IsStepSystem.hasDiscArcs_tunnels`: the classes in the tunnels.
* `KnotFloer.SurgeryFormula.IsStepSystem.exists_stepDegree`: the degrees.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 FurtherProofs.RationalSurgery.Manifold3
  Manifold3.TunnelFilling FloerAnalysis FurtherProofs.RationalSurgery.FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag
  HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (IsBandFamily wave periodic_wave contDiff_wave bandCurve abs_wave_le)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsStepSystem

open FurtherProofs.RationalSurgery

section Tunnels

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1} {t : ℕ}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b' b η : ℝ} {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ}
  {γ' γ : Circle → S} {d r : ℤ} {l₁ h₁ l₂ h₂ : ℝ}
  (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r l₁ h₁ l₂ h₂) {p : S}
  (hp' : p ∉ circleSet (waveFamily F v' γ')) (hp : p ∉ circleSet (waveFamily F v γ))
  (hband : ∀ j, j ≠ F.μ → ∀ u : ℝ × ℝ, |u.2| ≤ 1 / 2 → F.band j u ≠ p)

include D hp' hp hband

/-- **Periodic classes in the tunnels** of the two families of a step, of degree zero at a point
off the halved bands. -/
theorem hasDiscArcs_tunnels {x : SymmetricProductSpace S (t + 1)}
    (hx' : x ∈ torus (range ∘ waveFamily F v' γ')) (hx : x ∈ torus (range ∘ waveFamily F v γ))
    (M : Fin (t + 1) → ℤ) (hM : M F.μ = 0) :
    HasDiscArcs (waveFamily F v' γ') (waveFamily F v γ) p x x (turnLengths M)
      (turnLengths (-M)) 0 := by
  have ha := D.isMovePair.isCurveFamily
  have hb := D.isMovePair.isCurveFamily'
  have hab := D.isMovePair.crosses_families
  set G : {k : Fin (t + 1) // k ≠ F.μ} → ℝ × ℝ → S := fun k => tunnelBand F k.1 with hGdef
  have hG : IsBandFamily (∅ : Set S) G :=
    ⟨fun k => isBandFamily_tunnelBand.isBand k.1, fun k l r s hr hs h =>
      Subtype.ext (isBandFamily_tunnelBand.eq_of_apply_eq k.1 l.1 r s hr hs h),
      fun k r _ => notMem_empty _⟩
  have hhalf : ∀ {r : ℝ × ℝ}, |r.2| < 1 → |r.2 / 2| ≤ 1 / 2 := fun {r} hr => by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg r.2]
  have hdouble : ∀ (u : ℝ × ℝ) s, wave ((2 : ℝ) • u) s / 2 = wave u s := fun u s => by
    simp [wave]
    ring
  have hcurve : ∀ (u : ℝ × ℝ) (g : Circle → S) (k : {k : Fin (t + 1) // k ≠ F.μ}),
      waveFamily F u g k.1 = bandCurve G ((2 : ℝ) • u) k := fun u g k => by
    funext z
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    rw [waveFamily_exp u g k.2, bandCurve, Manifold.circleDescent_exp fun s => by
      show tunnelBand F k.1 (s + 2 * π, wave ((2 : ℝ) • u) (s + 2 * π)) = _
      rw [(periodic_wave _) s, (isBandFamily_tunnelBand.isBand k.1).periodic]
      rfl]
    show F.band k.1 (s, wave u s) = F.band k.1 (s, wave ((2 : ℝ) • u) s / 2)
    rw [hdouble]
  have hsmall : ∀ {u : ℝ × ℝ}, |u.1| + |u.2| ≤ 1 / 4 →
      |((2 : ℝ) • u).1| + |((2 : ℝ) • u).2| < 1 := fun {u} hu => by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_two]
    linarith
  obtain ⟨φ₀, f, hf, hμ, hout, hja, hjb⟩ := hG.exists_periodicClass_of_bands
    (hsmall D.waves.small') (hsmall D.waves.small) ha hb hab (e := Subtype.val)
    Subtype.val_injective (hcurve v' γ') (hcurve v γ) (fun k hk l r hr hm => by
      have hk' : k = F.μ := by_contra fun h => hk ⟨⟨k, h⟩, rfl⟩
      subst hk'
      simp only [waveFamily_self] at hm
      rcases hm with ⟨u, hu⟩ | ⟨u, hu⟩
      · exact D.upper.missesTunnels l.1 l.2 (r.1, r.2 / 2) (hhalf hr) u hu.symm
      · exact D.lower.missesTunnels l.1 l.2 (r.1, r.2 / 2) (hhalf hr) u hu.symm)
    hx' hx M fun k hk => by
      rw [show k = F.μ from by_contra fun h => hk ⟨⟨k, h⟩, rfl⟩, hM]
  have h0 : f p = 0 := hout p
    (by simpa [offCurves, curveUnion, circleSet] using And.intro hp' hp)
    fun k r hr => hband k.1 k.2 (r.1, r.2 / 2) (hhalf hr)
  have h := exists_hasDiscArcs_of_jumps ha hb hab hp' hp hμ hf (N := M) hja hjb
  rw [h0] at h
  simpa using h

end Tunnels

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {t : ℕ} {φT : Fin t → E3 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b' b η : ℝ}
  {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → S} {d r : ℤ} {l₁ h₁ l₂ h₂ : ℝ}
  (D : IsStepSystem T φT (level C ∘ Φ) F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r l₁ h₁ l₂ h₂)
  (h : SurfaceCollar (Manifold.sphereOrientation 3) T φT oX C)
  (hφ : IsTunnelCharts T.closedTube φT)
  (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φT))
  (hoS : ∀ x, oS.toFun x =
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
  (hΦ : oS.Preserves oX Φ) {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace E3 P]
  [IsManifold (𝓡 3) ∞ P] {oP : Manifold.Orientation (𝓡 3) P}
  (hP : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => N) (fun _ => (q : ℤ)) oP)
  (hz : T.IsZeroFramed) (hN : N ≠ 0) {p : S} (hp : ∀ i, p ∉ circleSet (stepFamilies F v' v γ' γ i))
  {Hb : Fin (t + 1) → ℝ → ℝ} {M : Fin (t + 1) → ℝ × ℝ → ℝ} {R' R : ℝ × ℝ → ℝ} {Hw' Hw : ℝ → ℝ}
  (hM : F.IsBandLifts Hb M)
  (hHw' : IsFractionalLift F a₀ δ₀ q N ε b' L' γ' (M F.μ) R' Hw')

include D h hφ hH hoS hΦ hP hz hN hp hM hHw'

/-- **One residue of `q` times the label, one class** on the upper family of a step. -/
theorem whitneyClass_of_label_eq
    (x y : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ waveFamily F v' γ')))
    (hxy : (q : ZMod N.natAbs) * surgeryLabel N.natAbs (waveFamily F v' γ')
        (update (fun j s => M j (s, wave v' s)) F.μ Hw') x.1 =
      (q : ZMod N.natAbs) * surgeryLabel N.natAbs (waveFamily F v' γ')
        (update (fun j s => M j (s, wave v' s)) F.μ Hw') y.1) :
    Nonempty (WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ waveFamily F v' γ'))
      x.1 y.1) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hoff : p ∉ circleSet F.lower ∪ circleSet (waveFamily F v' γ') := fun hm =>
    hm.elim (hp 0) (hp 1)
  obtain ⟨H₁, H₂, j, hd⟩ := D.upper.exists_complexDiagram h hφ hH hoS hΦ hP
    (wave := wave v') (contDiff_wave v').continuous (periodic_wave v')
    (isSmoothEmbedding_waveFamily (D.waves.small'.trans_lt (by norm_num))
      D.upper.curve.isSmoothEmbedding)
    (D.isCurveFamily 1) D.preconnected' (D.crosses 0 1 (by decide)) (p := p) hoff
  -- `q` is a unit modulo the slope
  have hq : IsUnit (q : ZMod N.natAbs) := by
    obtain ⟨u, w, e⟩ := D.upper.strands.coprime
    refine IsUnit.of_mul_eq_one (u : ZMod N.natAbs) ?_
    have hN0 : (N : ZMod N.natAbs) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 Int.natAbs_dvd_self
    have e' := congrArg (Int.cast : ℤ → ZMod N.natAbs) e
    push_cast [hN0, mul_zero, add_zero] at e'
    rw [mul_comm]
    exact e'
  have hdeg : Circle.degree (F.map.comp
      ⟨F.core F.μ, F.isCurveFamily_core.continuous F.μ⟩) = 1 :=
    Circle.degree_eq_of_lift (F := fun s => M F.μ (s, 0))
      ((hM.continuous F.μ).comp (continuous_id.prodMk continuous_const))
      (fun s => by simp [hM.exp_eq, F.core_exp])
      (t := 0) (by simpa [WindingFrame.coreDegree] using hM.add_two_pi F.μ 0 0)
  refine CrossingRing.joined_of_surgeryLabel_eq (N := N.natAbs)
    (hP.isRationalHomologySphere hz hN) hd t.succ_pos F.isCurveFamily_lower
    D.isMovePair.isCurveFamily F.map_lower hdeg
    (n := update (fun _ => (0 : ℤ)) F.μ N)
    (fun k => (hHw'.family_lifts (periodic_wave v') (contDiff_wave v').continuous hM k).1)
    (fun k => (hHw'.family_lifts (periodic_wave v') (contDiff_wave v').continuous hM k).2)
    (fun k => ?_) ?_ x y (hq.mul_left_cancel hxy)
  · rcases eq_or_ne k F.μ with rfl | hk
    · rw [update_self, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natAbs_dvd_self
    · rw [update_of_ne hk, Int.cast_zero]
  · rw [hP.firstHomologyOrder_eq_natAbs_det, Matrix.det_fin_one, surgeryRelationMatrix_apply,
      if_pos rfl, Knot.Link.linkingMatrix_apply_self, T.isZeroFramed_iff_corePair.1 hz 0,
      mul_zero, add_zero]

variable (hband : ∀ j, j ≠ F.μ → ∀ u : ℝ × ℝ, |u.2| ≤ 1 / 2 → F.band j u ≠ p)
  (hHw : IsFractionalLift F a₀ δ₀ q N ε b L γ (M F.μ) R Hw)
  {θ : ↥(torus (range ∘ waveFamily F v' γ') ∩ torus (range ∘ waveFamily F v γ))}
  (hloops : ∀ n : ℤ, ∃ (c : WhitneyClass (torus (range ∘ waveFamily F v' γ'))
      (torus (range ∘ waveFamily F v γ)) θ.1 θ.1) (g : S → ℤ),
    IsDomain (range ∘ waveFamily F v' γ') (range ∘ waveFamily F v γ) c g ∧
      IsMaslovIndex (range ∘ waveFamily F v' γ') (range ∘ waveFamily F v γ) c 0 ∧ g p = 0 ∧
      ∀ x, (∀ j, waveFamily F v' γ' F.μ (Circle.exp x) ∉ range (waveFamily F v γ j)) →
        HasJump g (waveFamily F v' γ' F.μ) x n)
  {M₁ : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ waveFamily F v' γ')) → ℤ}
  {M₂ : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ waveFamily F v γ)) → ℤ}
  (hM₁ : ∀ x x' (φ : WhitneyClass (torus (range ∘ F.lower))
    (torus (range ∘ waveFamily F v' γ')) x.1 x'.1) (μ k : ℤ),
    IsMaslovIndex (range ∘ F.lower) (range ∘ waveFamily F v' γ') φ μ →
      IsClassMultiplicity (range ∘ F.lower) (range ∘ waveFamily F v' γ') p φ k →
        M₁ x - M₁ x' = μ - 2 * k)
  (hM₂ : ∀ x x' (φ : WhitneyClass (torus (range ∘ F.lower))
    (torus (range ∘ waveFamily F v γ)) x.1 x'.1) (μ k : ℤ),
    IsMaslovIndex (range ∘ F.lower) (range ∘ waveFamily F v γ) φ μ →
      IsClassMultiplicity (range ∘ F.lower) (range ∘ waveFamily F v γ) p φ k →
        M₂ x - M₂ x' = μ - 2 * k)

include hband hHw hloops hM₁ hM₂

/-- **The degrees across a step.**  The rigid triangles at the corner `θ` move the residue of `q`
times the label by `d` and the grading by one number for each residue, plus twice their
multiplicity at `p`. -/
theorem exists_stepDegree :
    ∃ e : ZMod N.natAbs → ℤ, ∀ z
      (y : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ waveFamily F v γ)))
      (ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ waveFamily F v' γ'))
        (torus (range ∘ waveFamily F v γ)) z.1 θ.1 y.1) (l : ℤ),
      IsTriangleIndex (range ∘ F.lower) (range ∘ waveFamily F v' γ') (range ∘ waveFamily F v γ)
        ψ 0 →
      IsTriangleMultiplicity p ψ l →
      (q : ZMod N.natAbs) * surgeryLabel N.natAbs (waveFamily F v γ)
          (update (fun j s => M j (s, wave v s)) F.μ Hw) y.1 =
        (q : ZMod N.natAbs) * surgeryLabel N.natAbs (waveFamily F v' γ')
          (update (fun j s => M j (s, wave v' s)) F.μ Hw') z.1 + d ∧
      M₂ y = M₁ z + e ((q : ZMod N.natAbs) * surgeryLabel N.natAbs (waveFamily F v' γ')
        (update (fun j s => M j (s, wave v' s)) F.μ Hw') z.1) + 2 * l := by
  have hbc := D.isMovePair.crosses_families
  have hloop : ∀ n : ℤ, ∃ P Q, HasDiscArcs (waveFamily F v' γ') (waveFamily F v γ) p θ.1 θ.1 P Q
      0 ∧ P F.μ = (n : ℝ) * (2 * π) := fun n => by
    obtain ⟨c, g, hg, hμ, hg0, hj⟩ := hloops n
    exact exists_hasDiscArcs_loop D.isMovePair.isCurveFamily D.isMovePair.isCurveFamily' hbc
      (hp 1) (hp 2) (by rwa [hg0, mul_zero]) hg hj
  obtain ⟨e, he⟩ := exists_degree_of_label F.isOfType (Nat.eq_or_lt_of_le (by omega : 1 ≤ t + 1)
      |>.elim (fun h => Or.inr ⟨h.symm, h.symm.le⟩) fun h => Or.inl h)
    F.isCurveFamily_lower D.isMovePair.isCurveFamily D.isMovePair.isCurveFamily'
    (D.crosses 0 1 (by decide)) hbc (D.crosses 0 2 (by decide)) (hp 0) (hp 1) (hp 2) hM₁ hM₂ hloop
    (fun M' hM' => ⟨_, D.hasDiscArcs_tunnels (hp 1) (hp 2) hband θ.2.1 θ.2.2 M' hM'⟩)
    (D.whitneyClass_of_label_eq h hφ hH hoS hΦ hP hz hN hp hM hHw')
  refine ⟨e, fun z y ψ l hμ hl => ⟨D.surgeryLabel_of_triangle hM hHw' hHw θ.2 ψ, ?_⟩⟩
  simpa using he z y ψ 0 l hμ hl

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsStepSystem

end
