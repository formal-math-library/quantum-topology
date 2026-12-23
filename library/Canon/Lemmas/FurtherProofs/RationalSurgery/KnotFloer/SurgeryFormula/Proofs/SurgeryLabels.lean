/-
Every residue is the label of a generator of a surgery.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.AnalyticOfData
import Canon.Lemmas.Manifold3.SurgeryRationalHomologySphere
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingLevels
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.Proofs.SpinClassLabel
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalLarge
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedCrossings
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold3.RationalSurgeryHomology

/-!
# The labels of the `Spin^c` structures of a surgery

Whatever the profile and the sign of the slope `N / q`, the strands congruent to a given one
modulo `N` join consecutive slots, so one of them takes any given level off the slots.  Over a
generator of the knot's diagram there are thus generators with every residue of `q` times the
label modulo `N`, as many residues as elements of the first homology, and classes of disks keep
the residue.  So on the diagram of the surgery the residues name the `Spin^c` structures.

Ozsváth and Szabó, *Knot Floer homology and integer surgeries*, Section 4; *Knot Floer homology
and rational surgeries*, Section 4.

## Main results

* `KnotFloer.SurgeryFormula.IsBandStrands.exists_strand_eq_level`: a strand of every residue.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.exists_generator_label`: a generator of each.
* `KnotFloer.SurgeryFormula.IsFractionalLift.surgeryLabel_keep`: disks keep the residue.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_bijective_spinClass`: the structure of each
  residue on the first diagram of a twisted system.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 FurtherProofs.RationalSurgery.Manifold3
  Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- **A strand of every residue takes every level off the slots**, as the strands congruent to
one modulo `N` join consecutive slots. -/
theorem IsBandStrands.exists_strand_eq_level {q : ℕ} {N : ℤ} {ε b : ℝ} {L : ℤ → ℝ → ℝ}
    (hL : IsBandStrands q N ε b L) (hN : N ≠ 0) {x : ℝ}
    (hx : ∀ j : ℤ, x ≠ b + slotLevel q ε j) (r : ℤ) :
    ∃ j θ, |θ| < 3 / 4 ∧ L j θ = x ∧ N ∣ j - r := by
  set f : ℤ → ℝ := fun k => b + slotLevel q ε (r + N * k) with hf
  -- two consecutive slots of the residue are on either side
  obtain ⟨k, hk⟩ : ∃ k, x ∈ uIcc (f k) (f (k + 1)) := by
    by_contra h
    have hstep : ∀ k, x < f k ↔ x < f (k + 1) := fun k => by
      have hne : x ≠ f k ∧ x ≠ f (k + 1) := ⟨hx _, hx _⟩
      have hk : ¬ x ∈ uIcc (f k) (f (k + 1)) := fun hk => h ⟨k, hk⟩
      simp only [mem_uIcc, not_or, not_and, not_le] at hk
      constructor <;> intro hlt
      · rcases hne.2.lt_or_gt with h' | h'
        · exact h'
        · exact absurd (hk.2 h'.le) (not_lt.2 hlt.le)
      · rcases hne.1.lt_or_gt with h' | h'
        · exact h'
        · exact absurd (hk.1 h'.le) (not_lt.2 hlt.le)
    have hall : ∀ k, x < f k ↔ x < f 0 := fun k => by
      induction k using Int.induction_on with
      | zero => rfl
      | succ n ih => rw [← hstep, ih]
      | pred n ih => rw [hstep, sub_add_cancel, ih]
    have hper : ∀ l : ℤ, f (q * l) = f 0 + (N * l : ℤ) * (2 * π) := fun l => by
      simp only [hf, mul_zero, add_zero]
      rw [show r + N * (q * l) = r + N * l * q by ring, slotLevel_add_mul hL.pos, add_assoc]
    obtain ⟨K, hK⟩ := exists_nat_gt (|x - f 0| / (2 * π))
    rw [div_lt_iff₀ Real.two_pi_pos] at hK
    obtain ⟨h1, h2⟩ := abs_lt.1 hK
    -- far enough either way
    have hN' : (1 : ℝ) ≤ ((N * N : ℤ) : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.2 (mul_self_pos.2 hN)
    have hKN : (K : ℝ) * (2 * π) ≤ ((N * N : ℤ) : ℝ) * K * (2 * π) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg K) hN')
        Real.two_pi_pos.le
    have hu : x < f (q * (N * K)) := by
      rw [hper]
      push_cast at hKN ⊢
      linarith
    have hd : f (q * (-(N * K))) < x := by
      rw [hper]
      push_cast at hKN ⊢
      linarith
    exact hd.not_gt ((hall _).2 ((hall _).1 hu))
  set j := r + N * (k + 1) with hj
  have hl : L j (-(3 / 4)) = f (k + 1) := hL.left j _ le_rfl
  have hr : L j (3 / 4) = f k := by
    rw [hL.right j _ le_rfl, show j - N = r + N * k by rw [hj]; ring]
  rw [← hl, ← hr, uIcc_comm] at hk
  obtain ⟨θ, hθ, he⟩ := intermediate_value_uIcc (hL.contDiff j).continuous.continuousOn hk
  rw [uIcc_of_le (by norm_num)] at hθ
  refine ⟨j, θ, abs_lt.2 ⟨hθ.1.lt_of_ne ?_, hθ.2.lt_of_ne ?_⟩, he, ⟨k + 1, by rw [hj]; ring⟩⟩
  · rintro rfl
    exact hx _ (he.symm.trans hl)
  · rintro rfl
    exact hx _ (he.symm.trans hr)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace TunnelFilling.E3 Y] {K : Knot.Link (𝓡 3) Y
    1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → TunnelFilling.E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S} {h : ℝ → ℝ}
  {Hb : Fin (t + 1) → ℝ → ℝ} {M : Fin (t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hw : ℝ → ℝ}

namespace IsFractionalSystem

variable (D : IsFractionalSystem T φT ι F a₀ δ₀ σ q N ε b η L γ)
  (hhp : Periodic h (2 * π)) (hM : F.IsBandLifts Hb M)
  (hHw : IsFractionalLift F a₀ δ₀ q N ε b L γ (M F.μ) R Hw)

include D hhp hM hHw

omit [RiemannSurface S] in
/-- **A generator of every residue** over a generator of the knot's diagram, on the family of the
curve and graphs over the other cores. -/
theorem exists_generator_label (hN : N ≠ 0) (hh1 : ∀ s, |h s| < 1)
    (hne : ∀ i x, x ∈ F.level F.μ i → ∀ j, x ≠ b + slotLevel q ε j)
    {ρ : Fin (t + 1) → Circle} (hρ : IsCrossingTuple (range ∘ F.lower) F.core ρ)
    (i : ZMod N.natAbs) :
    ∃ τ, IsCrossingTuple (range ∘ F.lower)
        (update (fun j => graphCircle (F.band j) h) F.μ γ) τ ∧
      (q : ZMod N.natAbs) * ∑ j, turnLabel N.natAbs
        (update (fun j s => M j (s, h s)) F.μ Hw j) (τ j) = i := by
  obtain ⟨p, hp⟩ := hρ
  set x := coreLevel F.s₀ (ρ F.μ)
  have hx : x ∈ F.level F.μ (p F.μ) := by
    have hp' := hp F.μ
    rw [← exp_coreLevel F.s₀ (ρ F.μ), F.core_exp] at hp'
    exact ((F.isRadial F.μ).mem_iff (p F.μ) (x, 0) (by simp)).1 hp'
  set c : ZMod N.natAbs := (q : ZMod N.natAbs) * turns (fun s => M F.μ (s, 0)) x +
    (q : ZMod N.natAbs) * ∑ j ∈ Finset.univ.erase F.μ, turnLabel N.natAbs
      (update (fun j s => M j (s, h s)) F.μ Hw j) (ρ j) with hc
  obtain ⟨r, hr⟩ := ZMod.intCast_surjective (c - i)
  obtain ⟨j, θ, hθ, he, hdvd⟩ := D.strands.exists_strand_eq_level hN (hne _ x hx) r
  have hjr : (j : ZMod N.natAbs) = c - i := by
    rw [← hr, ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact (Int.natAbs_dvd.2 hdvd).neg_right.trans (dvd_of_eq (neg_sub _ _))
  refine ⟨update ρ F.μ (strandParam a₀ δ₀ q N j θ), ⟨p, fun k => ?_⟩, ?_⟩
  · rcases eq_or_ne k F.μ with rfl | hk
    · rw [update_self, update_self, comp_apply, D.apply_strandParam j hθ.le, he]
      exact ((F.isRadial F.μ).mem_iff _ (x, θ) (hθ.trans (by norm_num))).2 hx
    · obtain ⟨s, hs⟩ := Circle.exp_surjective (ρ k)
      have hk' := hp k
      rw [← hs, F.core_exp, comp_apply,
        (F.isRadial k).mem_iff (p k) (s, 0) (by simp)] at hk'
      rw [update_of_ne hk, update_of_ne hk, ← hs, graphCircle,
        Manifold.circleDescent_exp ((F.isBand k).periodic_graph hhp)]
      exact ((F.isRadial k).mem_iff (p k) (s, h s) (hh1 s)).2 hk'
  · have hμ := D.turnLabel_strandParam_natAbs (hM.continuous F.μ) (hM.exp_eq F.μ)
      (fun s u => by simp [hM.add_two_pi, WindingFrame.coreDegree]) hHw hx hθ.le he
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ F.μ), update_self, update_self, mul_add, hμ,
      Finset.sum_congr rfl fun k hk => by
        rw [update_of_ne (Finset.ne_of_mem_erase hk) (strandParam a₀ δ₀ q N j θ) ρ]]
    push_cast
    rw [hjr, hc]
    ring

end IsFractionalSystem

namespace IsFractionalLift

omit [RiemannSurface S] [TopologicalSpace Y] [ChartedSpace TunnelFilling.E3 Y] in
/-- The lifts along the family and their degrees. -/
theorem family_lifts (hhp : Periodic h (2 * π)) (hh : Continuous h) (hM : F.IsBandLifts Hb M)
    (hHw : IsFractionalLift F a₀ δ₀ q N ε b L γ (M F.μ) R Hw) (j : Fin (t + 1)) :
    IsCircleLift F.map (update (fun j => graphCircle (F.band j) h) F.μ γ j)
        (update (fun j s => M j (s, h s)) F.μ Hw j) ∧
      ∀ θ, update (fun j s => M j (s, h s)) F.μ Hw j (θ + 2 * π) =
        update (fun j s => M j (s, h s)) F.μ Hw j θ +
          (update (fun _ => (0 : ℤ)) F.μ N j : ℤ) * (2 * π) := by
  rcases eq_or_ne j F.μ with rfl | hj
  · simp only [update_self]
    exact ⟨hHw.isLift, hHw.degree⟩
  · simp only [update_of_ne hj]
    refine ⟨⟨(hM.continuous j).comp (continuous_id.prodMk hh), fun s => ?_⟩, fun θ => ?_⟩
    · rw [hM.exp_eq, graphCircle, Manifold.circleDescent_exp ((F.isBand j).periodic_graph hhp)]
    · simp [hhp θ, hM.add_two_pi, WindingFrame.coreDegree, hj]

omit [TopologicalSpace Y] [ChartedSpace TunnelFilling.E3 Y] in
/-- **Disks keep the residue.** -/
theorem surgeryLabel_keep (hhp : Periodic h (2 * π)) (hh : Continuous h)
    (hM : F.IsBandLifts Hb M) (hHw : IsFractionalLift F a₀ δ₀ q N ε b L γ (M F.μ) R Hw)
    (hfam : CurveFamily.IsCurveFamily (update (fun j => graphCircle (F.band j) h) F.μ γ))
    {x y : SymmetricProductSpace S (t + 1)}
    (ψ : WhitneyClass (torus (range ∘ F.lower))
      (torus (range ∘ update (fun j => graphCircle (F.band j) h) F.μ γ)) x y) :
    surgeryLabel N.natAbs (update (fun j => graphCircle (F.band j) h) F.μ γ)
        (update (fun j s => M j (s, h s)) F.μ Hw) y =
      surgeryLabel N.natAbs (update (fun j => graphCircle (F.band j) h) F.μ γ)
        (update (fun j s => M j (s, h s)) F.μ Hw) x := by
  refine surgeryLabel_eq_of_whitneyClass F.isCurveFamily_lower hfam F.map_lower
    (fun j => (family_lifts hhp hh hM hHw j).1) (fun j => (family_lifts hhp hh hM hHw j).2)
    (fun j => ?_) ψ
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [update_self, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natAbs_dvd_self
  · rw [update_of_ne hj, Int.cast_zero]

end IsFractionalLift

variable {K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T₁ : Knot.Tube K₁}
  {φ₁ : Fin t → TunnelFilling.E3 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {ι₁ : S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} [Nonempty S] {n : ℤ} {m a : ℕ} {c φ : ℝ}
  {δ : Circle → S}

/-- **The residues name the structures** of the surgery on the first diagram of a twisted system
with analytic data. -/
theorem IsTwistedSystem.exists_bijective_spinClass
    (D : IsTwistedSystem T₁ φ₁ ι₁ F a₀ δ₀ σ q n m a ε b c η φ γ δ)
    (hz : T₁.IsZeroFramed) (hn : n ≠ 0)
    {P : Type} [TopologicalSpace P] [T2Space P] [CompactSpace P] [ChartedSpace TunnelFilling.E3 P]
    [IsManifold (𝓡 3) ∞ P] {oP : Manifold.Orientation (𝓡 3) P}
    (hP : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T₁ (fun _ => n)
      (fun _ => (q : ℤ)) oP)
    (hM : F.IsBandLifts Hb M)
    (hHw : IsFractionalLift F a₀ δ₀ q n ε b (fun j θ => b + turnLevel q n ε j θ) γ (M F.μ) R Hw)
    (hρ : Nonempty ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)))
    {H₁ H₂ : Set P} {j : S → P} {p : S}
    (hc : IsComplexHeegaardDiagram oP (t + 1) 1 H₁ H₂ (fun i : Fin (t + 1 + 1 - 1) => j ∘ F.lower i)
      (fun i : Fin (t + 1 + 1 - 1) => j ∘ shiftedFamily F φ γ i) (fun _ => j p) j)
    (hs : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ F.lower) ∩ torus (range ∘ shiftedFamily F φ γ) → ∀ z, u z = u 0)
    {B : Set S} {V : Set (SymmetricProductSpace S (t + 1))}
    {ν : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (hJ : ∃ J, IsNearlySymmetric (range ∘ F.lower) (range ∘ shiftedFamily F φ γ) B V ν J)
    (hmeet : MeetsEveryRegion (range ∘ F.lower) (range ∘ shiftedFamily F φ γ) B) (hp : p ∈ B)
    (hV : Disjoint (closure V)
      (torus (range ∘ F.lower) ∪ torus (range ∘ shiftedFamily F φ γ))) :
    ∃ r : ZMod n.natAbs → Manifold.VectorFieldClass (𝓡 3) P, Bijective r ∧
      ∀ (x : (analyticDiagramOfData hc hs hJ hmeet hp hV).Generator) i,
        x ∈ (analyticDiagramOfData hc hs hJ hmeet hp hV).spinGenerators (r i) ↔
        (q : ZMod n.natAbs) * surgeryLabel n.natAbs (shiftedFamily F φ γ)
          (update (fun k s => M k (s, shiftHeight φ s)) F.μ Hw) x.1 = i := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.2 hn⟩
  obtain ⟨hh, hhp, hh1⟩ := shiftHeight_spec φ
  refine FloerAnalysis.SpinClass.exists_bijective_of_label (hP.isRationalHomologySphere hz hn)
    (analyticDiagramOfData hc hs hJ hmeet hp hV) t.succ_pos ?_ (fun i => ?_)
    fun x y ⟨ψ⟩ => congrArg _
      (IsFractionalLift.surgeryLabel_keep hhp hh.continuous hM hHw D.isCurveFamily_first ψ).symm
  · rw [hP.firstHomologyOrder_eq_natAbs_det, Matrix.det_fin_one, surgeryRelationMatrix_apply,
      if_pos rfl, Knot.Link.linkingMatrix_apply_self, T₁.isZeroFramed_iff_corePair.1 hz 0,
      mul_zero, add_zero, Nat.card_zmod]
  · obtain ⟨v⟩ := hρ
    have hne : ∀ k x, x ∈ F.level F.μ k → ∀ l, x ≠ b + slotLevel q ε l := fun k x hx l => by
      simpa using D.level_ne_slot hx (d := 0) ⟨D.neg.le, le_rfl⟩ l 0
    obtain ⟨τ, hτ, hlab⟩ := D.first.exists_generator_label hhp hM hHw hn
      (fun s => (hh1 s).trans_lt (by norm_num)) hne
      (mk_mem_torus_iff.1 (by rw [mk_torusParam v.2.2]; exact v.2.1)) i
    exact ⟨⟨_, mk_mem_torus_iff.2 hτ, mk_mem_torus _ τ⟩, by
      show (q : ZMod n.natAbs) * surgeryLabel n.natAbs (shiftedFamily F φ γ)
        (update (fun k s => M k (s, shiftHeight φ s)) F.μ Hw)
        (SymmetricProductSpace.mk fun k => shiftedFamily F φ γ k (τ k)) = i
      rw [surgeryLabel, torusParam_mk D.isCurveFamily_first]
      exact hlab⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
