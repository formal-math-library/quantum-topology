/-
Gauge transformations which are defined up to sign, and linearised equations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.FlatFamily
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.FormLimit
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumInsertions
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.SignedTransform

/-!
# Double-valued gauge transformations of linearised equations

A double-valued gauge transformation carries a connection with the linearised equation for one
perturbation to another connection with the linearised equation for another perturbation.  This
holds on a disjoint union if it holds on the parts, and on the product of the line with a
three-manifold if it holds on the slices.

## Main definition

* `FurtherProofs.PropertyP.IsLinearGauge P P' w A B`

## Main results

* `FurtherProofs.PropertyP.IsLinearGauge.of_sigma`: disjoint unions.
* `FurtherProofs.PropertyP.IsProductPart.isLinearGauge`: constant connections on a product.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Filter
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Sum

/-- The double-valued gauge transformation `w` carries the connection `A` to `B`, and the derivative
of the perturbation `P` at `A` to that of `P'` at `B`. -/
structure IsLinearGauge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
    (P P' : Perturbation (I := I) e q) (w : M → ℍ[ℝ]) (A B : Fin 4 → M → ℍ[ℝ]) : Prop where
  isDoubleGauge : IsDoubleGauge e q w A B
  deriv_eq {a : Fin 4 → M → ℍ[ℝ]} : IsConnection I q a → ∀ i x,
    P'.deriv B (fun k y => (w y)⁻¹ * a k y * w y) i x = (w x)⁻¹ * P.deriv A a i x * w x

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {α : Type*} [Fintype α] {M : α → Piece G q}
  {X : Piece G q} {j : ∀ a, M a → X} [∀ a, MeasurableSpace (M a)] [∀ a, BorelSpace (M a)]
  [MeasurableSpace X] [BorelSpace X] {P P' : Perturbation (I := 𝓡 4) X.frame q}
  {Q Q' : ∀ a, Perturbation (I := 𝓡 4) (M a).frame q} {w : X → ℍ[ℝ]} {A B : Fin 4 → X → ℍ[ℝ]}

/-- **Double-valued gauge transformations on disjoint unions.** -/
theorem IsLinearGauge.of_sigma (hj : ∀ a, Piece.IsEmbedding (j a))
    (hb : Bijective fun p : Σ a, M a => j p.1 p.2) (hP : P.IsSum Q j) (hP' : P'.IsSum Q' j)
    (h : ∀ a, IsLinearGauge (Q a) (Q' a) (fun x => w (j a x)) (fun i x => A i (j a x))
      fun i x => B i (j a x)) : IsLinearGauge P P' w A B where
  isDoubleGauge :=
    { norm_eq_one := fun z => by
        obtain ⟨a, x, rfl⟩ := Piece.exists_eq_of_sigma hb z
        exact (h a).isDoubleGauge.norm_eq_one x
      smul := fun g z => by
        obtain ⟨a, x, rfl⟩ := Piece.exists_eq_of_sigma hb z
        rw [← (hj a).map_smul]
        exact (h a).isDoubleGauge.smul g x
      exists_contMDiffAt := fun z => by
        obtain ⟨a, x, rfl⟩ := Piece.exists_eq_of_sigma hb z
        obtain ⟨u, hu, hwu, hB⟩ := (h a).isDoubleGauge.exists_contMDiffAt x
        have h1 : extend (j a) u 0 ∘ j a = u := funext fun y => (hj a).injective.extend_apply u 0 y
        have h2 : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ (extend (j a) u 0) (j a x) :=
          ((hj a).isLocalDiffeomorph x).contMDiffAt_comp_iff.1 (h1.symm ▸ hu)
        refine ⟨_, h2, ?_, fun i => ?_⟩
        · rw [← (hj a).isOpenEmbedding.map_nhds_eq, eventually_map]
          filter_upwards [hwu] with y hy
          rwa [(hj a).injective.extend_apply]
        · have h3 : frameDeriv (M a).frame i u x =
              frameDeriv X.frame i (extend (j a) u 0) (j a x) := by
            rw [frameDeriv, frameDeriv, ← (hj a).mfderiv_frame, ← mfderiv_comp_apply x
              (h2.mdifferentiableAt (by simp)) ((hj a).contMDiff.mdifferentiableAt (by simp)), h1]
          rw [hB, gaugeTransform, gaugeTransform, (hj a).injective.extend_apply, h3] }
  deriv_eq {a} ha i z := by
    obtain ⟨b, x, rfl⟩ := Piece.exists_eq_of_sigma hb z
    rw [hP'.deriv_eq, hP.deriv_eq]
    exact (h b).deriv_eq ((hj b).isConnection_comp ha) i x

end Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {hf : IsLocalFrameOn J E' ∞ f univ} {P P' : Perturbation (I := I) e q} {S S' : SliceTerm hf q}
  {ρ : ℝ → ℝ} {θ : N → ℍ[ℝ]} {x x' : Fin 3 → N → ℍ[ℝ]} {X X' : Fin 4 → M → ℍ[ℝ]}

/-- **Constant connections on a product** are carried to each other by a signed field on the
slices. -/
theorem IsProductPart.isLinearGauge (h : IsProductPart G f e univ τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f q)
    (hP : P.IsProductTerm S R j ρ) (hP' : P'.IsProductTerm S' R j ρ)
    (hθ : IsSignedField J q univ θ) (hx : signedTransform f θ x = x')
    (hS : ∀ a, IsConnection J q a → ∀ i y, S'.deriv x' (fun i y => (θ y)⁻¹ * a i y * θ y) i y =
      (θ y)⁻¹ * S.deriv x a i y * θ y)
    (hX : IsConnection I q X) (hX' : IsConnection I q X') (hXx : ∀ t, IsConstantAt R j X x t)
    (hXx' : ∀ t, IsConstantAt R j X' x' t) : IsLinearGauge P P' (fun z => θ (j.symm z).2) X X' := by
  have hj : ∀ p, j.symm (j p) = p := fun p => j.left_inv (h.mem_source (mem_univ _))
  have hmem : ∀ z, z ∈ j.target := fun z => h.target_eq.superset (mem_univ (τ z))
  have hπ : ContMDiff I J ∞ fun z => (j.symm z).2 := fun z =>
    contMDiffAt_snd.comp z (h.contMDiffOn_symm.contMDiffAt (j.open_target.mem_nhds (hmem z)))
  have hw : IsSignedField I q univ fun z => θ (j.symm z).2 := hθ.comp hπ (fun g z => by
    obtain ⟨p, rfl⟩ : ∃ p, j p = z := ⟨_, j.right_inv (hmem z)⟩
    rw [← h.smul g p.1 p.2 (mem_univ _), hj, hj]) (mapsTo_univ _ _)
  have h1 : ∀ t, IsConstantAt R j (signedTransform e (fun z => θ (j.symm z).2) X) x' t :=
    fun t y => by
      obtain ⟨u, hu, hu1, hθu, hx'⟩ := hθ.exists_eventuallyEq (e := f) y
      have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × N => u p.2) (t, y) :=
        (hu.comp contMDiff_snd).mdifferentiable (by simp) _
      have h2 : ∀ i, productForm R j (signedTransform e (fun z => θ (j.symm z).2) X) i (t, y) =
          gaugeTransform (cylinderFrame f) (fun p => u p.2) (productForm R j X) i (t, y) :=
        fun i => by
          have h3 := h.gaugeTransform_productForm hf (p := (t, y)) (mem_univ _)
            ((hu.comp hπ).mdifferentiable (by simp) _) X i
          simp only [comp_apply, hj] at h3
          rw [h3]
          refine Finset.sum_congr rfl fun k _ => congrArg _ (signedTransform_eq
            (hu.comp hπ).continuous.continuousAt (norm_ne_zero_iff.1 (by simp [hu1])) ?_ X k)
          have h4 : Tendsto (fun z => (j.symm z).2) (𝓝 (j (t, y))) (𝓝 y) := by
            simpa only [ContinuousAt, hj] using hπ.continuous.continuousAt (x := j (t, y))
          exact h4.eventually hθu
      refine ⟨?_, fun i => ?_⟩
      · rw [h2, gaugeTransform, frameDeriv_cylinderFrame_zero hd, (hXx t y).1]
        simp
      · rw [h2, gaugeTransform, frameDeriv_cylinderFrame_succ hd, (hXx t y).2, ← hx,
          (hx' x i).eq_of_nhds, gaugeTransform]
  have h2 : signedTransform e (fun z => θ (j.symm z).2) X = X' := by
    funext i z
    obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ z))
    rw [← hy, h.apply_eq_of_isConstantAt (h1 _), h.apply_eq_of_isConstantAt (hXx' _)]
  refine ⟨h2 ▸ hw.isDoubleGauge X, fun {a} ha i z => ?_⟩
  have hb : IsConnection I q fun k z => (θ (j.symm z).2)⁻¹ * a k z * θ (j.symm z).2 := by
    simpa using (hw.isDoubleGauge (e := e) X).inv.isConnection_conj ht.ne_zero ha
  obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ z))
  refine sub_eq_zero.1 (congrFun (eq_zero_of_sum_selfDualTurn (h.turn_mem y) (w := fun k =>
    P'.deriv X' (fun k z => (θ (j.symm z).2)⁻¹ * a k z * θ (j.symm z).2) k z -
      (θ (j.symm z).2)⁻¹ * P.deriv X a k z * θ (j.symm z).2) fun i => ?_) i)
  have hs : ∀ {X : Fin 4 → M → ℍ[ℝ]} {x}, (∀ t, IsConstantAt R j X x t) →
      sliceForm R j X (τ z) = x := fun h => funext₂ fun i y => (h _ y).2 i
  have h3 := hP.deriv_eq (τ z) i y hX ha
  have h4 := hP'.deriv_eq (τ z) i y hX' hb
  have h5 : sliceForm R j (fun k z => (θ (j.symm z).2)⁻¹ * a k z * θ (j.symm z).2) (τ z) =
      fun i y => (θ y)⁻¹ * sliceForm R j a (τ z) i y * θ y := by
    funext i y
    simp only [sliceForm, productForm, hj, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc]
  rw [hs hXx, hy] at h3
  rw [hs hXx', h5, hS (sliceForm R j a (τ z)) (((h.isConnectionOver he ht ht' ha).isConnectionPath
    (φ := fun _ => τ z) contDiff_const fun _ => mem_univ _).isConnection 0), hy] at h4
  have h6 : (j.symm z).2 = y := by rw [← hy, hj]
  simp only [h6, smul_sub, Finset.sum_sub_distrib, h4]
  rw [← smul_mul_assoc, ← mul_smul_comm, ← h3]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, sub_self]

end FurtherProofs.PropertyP
