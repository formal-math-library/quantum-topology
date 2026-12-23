/-
The index of a class of discs through the crossing values at its ends.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FloerAnalysis.IND.MaslovSplit
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.ArcShrink
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.TriangleIdentity

/-!
# The index identity for discs

A Whitney disc may be taken constant on a quarter of its second arc, and is then a triangle of the
first system and twice the second.  So for two tethered systems and data whose zeros are joined to
the basepoint off the circles, `μ - 2 n_z` of a class of discs from `x` to `y` is the crossing value
at `x` less that at `y`, at the angles of boundary lifts of a disc constant on a quarter.

## Main results

* `FloerTheory.AbsoluteGrading.degreeDrop_eq_of_lifts`: the identity.
-/

noncomputable section

open Set Metric FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField HeegaardFloer
  HeegaardFloer.ModelDisk HeegaardFloer.CurveFamily SymmetricProductSpace
open scoped Manifold ContDiff Topology Real

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {I : IndexData S} {W : Set S} {z : S} {a b : Fin d → Circle → S}
  {x y : SymmetricProductSpace S d}

/-- **The index identity for discs**, at the angles of boundary lifts of a disc that is constant
on a quarter. -/
theorem degreeDrop_eq_of_lifts (hI : IsIndexData I W z) (hA : IsSystemData I W z a)
    (hB : IsSystemData I W z b) (hab : Crosses a b) {τa τb : Tether S d}
    (hτa : IsTether I.push I.time W a z τa) (hτb : IsTether I.push I.time W b z τb)
    (hxW : ∀ p ∈ points x, p ∈ W) (hyW : ∀ p ∈ points y, p ∈ W)
    (hsum : ∑ q ∈ I.zeros, I.sign q = 4 * (2 - 2 * (d : ℤ)))
    (hconn : ∀ q ∈ I.zeros, ∃ δ : ℝ → S, Continuous δ ∧ δ 0 = z ∧ δ 1 = q ∧
      ∀ t, δ t ∉ (⋃ k, range (a k)) ∪ ⋃ k, range (b k))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (hconst : ∀ e : closedBall (0 : ℂ) 1, ‖(e : ℂ)‖ = 1 → (e : ℂ).re ≤ 0 → 0 ≤ (e : ℂ).im → u e = y)
    {va vb : Fin d → ℝ → ℝ} (hva : IsBoundaryLift a u (-(π / 2)) (π / 2) va)
    (hvb : IsBoundaryLift b u π (3 * π / 2) vb) {ax aY bY bx : Fin d → ℝ}
    (hax : ax = fun k => va k (-(π / 2))) (haY : aY = fun k => va k (π / 2))
    (hbY : bY = fun k => vb k π) (hbx : bx = fun k => vb k (3 * π / 2)) {μ m : ℤ}
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ b)
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) μ)
    (hm : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) z
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) m) :
    IsBoundaryLift b u (π / 2) π (fun k _ => bY k) ∧
      (∀ Q : Chain S, IsPushable I.push I.time W Q → (∀ f, chainBoundary f Q = 0) →
        pairing I.push I.time ((position τa a ax - position τb b bx) -
          (position τa a aY - position τb b bY)) Q = 0) ∧
      ((μ - 2 * m : ℤ) : ℚ) = crossingValue I τa τb a b ax bx - crossingValue I τa τb a b aY bY := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  subst hax haY hbY hbx
  -- the disc as a triangle
  have htri : IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (b k)) x y y u :=
    ⟨hu.1, fun e he => hconst e (by simp [he]) (by simp [he]) (by simp [he]), hu.2.1, hu.2.2.1,
      fun e hn hp _ => hu.2.2.2 e hn hp, fun e hn hp _ => hu.2.2.2 e hn hp⟩
  have hπ := Real.pi_pos
  obtain ⟨hfx, hfy, hfv⟩ := diskExtension_vertices htri
  have hax : mk (fun k => a k (Circle.exp (va k (-(π / 2))))) = x :=
    (hva.2 _ (left_mem_Icc.2 (neg_le_self (div_nonneg hπ.le zero_le_two)))).trans
      ((congrArg (diskExtension u) exp_neg_pi_div_two_mul_I).trans hfx)
  have hbY : mk (fun k => b k (Circle.exp (vb k π))) = y :=
    (hvb.2 _ (left_mem_Icc.2 (by linarith))).trans
      ((congrArg (diskExtension u) Complex.exp_pi_mul_I).trans hfy)
  have haY : mk (fun k => a k (Circle.exp (va k (π / 2)))) = y :=
    (hva.2 _ (right_mem_Icc.2 (neg_le_self (div_nonneg hπ.le zero_le_two)))).trans
      ((congrArg (diskExtension u) exp_pi_div_two_mul_I').trans hfv)
  have hvc : IsBoundaryLift b u (π / 2) π fun k _ => vb k π := by
    refine ⟨fun k => continuousOn_const, fun t ht => ?_⟩
    have hn : ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    rw [hbY, diskExtension, dif_pos (mem_closedBall_zero_iff.2 hn.le)]
    refine (hconst ⟨_, mem_closedBall_zero_iff.2 hn.le⟩ hn ?_ ?_).symm
    · rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1
          (le_add_of_le_of_nonneg ht.2 (div_nonneg hπ.le zero_le_two))
    · rw [Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi ((div_nonneg hπ.le zero_le_two).trans ht.1) ht.2
  -- its windings
  have hza : ∀ k, z ∉ range (a k) := fun k h => hA.basepoint_notMem (mem_iUnion.2 ⟨k, h⟩)
  have hzb : ∀ k, z ∉ range (b k) := fun k h => hB.basepoint_notMem (mem_iUnion.2 ⟨k, h⟩)
  classical
  set n : S → ℤ := fun w => if h : ∃ l, HasWindingAt w u l then h.choose else 0 with hndef
  have hn : ∀ w, (∀ k t, a k t ≠ w) → (∀ k t, b k t ≠ w) → (∀ k t, b k t ≠ w) →
      HasWindingAt w u (n w) := fun w h₁ h₂ _ => by
    have hwa : ∀ k, w ∉ (range ∘ a) k := fun k ⟨t, ht⟩ => h₁ k t ht
    have hwb : ∀ k, w ∉ (range ∘ b) k := fun k ⟨t, ht⟩ => h₂ k t ht
    obtain ⟨l, hl⟩ := CLS.exists_hasClassMultiplicity hwa hwb
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y)
    have hex : ∃ l, HasWindingAt w u l :=
      ⟨l, (CLS.hasClassMultiplicity_iff_hasWindingAt hwa hwb hu).1 hl⟩
    simp only [hndef, dif_pos hex]
    exact hex.choose_spec
  have hnz : m = n z :=
    ((CLS.hasClassMultiplicity_iff_hasWindingAt (a := range ∘ a) (b := range ∘ b) hza hzb hu).1
      hm).unique
      (hn z (fun k t e => hza k ⟨t, e⟩) (fun k t e => hzb k ⟨t, e⟩) fun k t e => hzb k ⟨t, e⟩)
  obtain ⟨FR, FH, sR, sH, nR, nH, ⟨hR, hRg, hFR, hnR⟩, hH, hHg, hFH, hnH⟩ :=
    exists_windings hA.family hB.family hI.field hA.field_ne_zero hB.field_ne_zero hu
  have hglue : IsGlued (closedBall 0 1) (diskExtension u) (diskExtension u)
      (fun φ e => selfIncidence I.field φ.1 (diskExtension u e)) FR :=
    ⟨sR, fun φ e he h => hR φ e he h.1, fun φ ψ e he h h' => hRg φ ψ e he h.1 h'.1,
      fun φ e he h => hFR φ e he h.1⟩
  obtain ⟨e₁, e₂⟩ := windings_eq_interiorValue hI hA hB hB hτa hτb hτb htri hxW hyW hyW hva hvc hvb
    hn hglue hH hHg hFH hnR hnH (bY := fun k => vb k π) rfl rfl rfl rfl rfl rfl
  -- the index of this representative
  obtain ⟨μ', hμ', -⟩ := ClassMaslov.exists_maslovIndex_family
    SymmetricProductSpace.contMDiff_mk SymmetricProductSpace.mk_eq_mk_iff
    (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp) hA.family hB.family
    (ContinuousMap.HomotopicWith.refl u hu)
  obtain rfl : μ = μ' := (DiagramClasses.existsUnique_hasClassMaslovIndex hA.family hB.family hab
    _).unique hμ ⟨u, hu, rfl, hμ'⟩
  have eμ := maslovIndex_eq hA.family hB.family hab hI.field hA.im_ne_zero hB.im_ne_zero hu hμ'
    hax haY hR hRg hFR hH hHg hFH hnR hnH
  have hW : ∀ k, b k (Circle.exp (vb k π)) ∈ W := fun k =>
    hyW _ (hbY ▸ mem_points_mk.2 ⟨k, rfl⟩)
  refine ⟨hvc, fun Q hQ hQ0 => ?_, ?_⟩
  · have h := e₂ Q hQ hQ0
    simpa only [sub_self, add_zero] using h
  rw [interiorValue_self hI hB hτb hW, sub_self, map_zero, add_zero, sub_zero] at e₁
  have hZ : ((∑ q ∈ I.zeros, I.sign q * n q : ℤ) : ℚ) = 4 * (2 - 2 * (d : ℚ)) * n z := by
    have hq' : ∀ q ∈ I.zeros, I.sign q * n q = I.sign q * n z := fun q hq => by
      obtain ⟨δ, hδ, hδ₀, hδ₁, hoff⟩ := hconn q hq
      rw [← hδ₀, ← hδ₁, winding_eq_of_path hA.family hB.family hB.family htri hn hδ fun t => by
        rw [union_self]
        exact hoff t]
    rw [Finset.sum_congr rfl hq', ← Finset.sum_mul, hsum]
    push_cast
    exact rfl
  rw [hnz, eμ]
  simp only [crossingValue]
  push_cast at e₁ hZ ⊢
  linarith

end FloerTheory.AbsoluteGrading
