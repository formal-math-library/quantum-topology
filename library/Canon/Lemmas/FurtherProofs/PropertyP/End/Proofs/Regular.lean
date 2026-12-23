/-
Regularity of the critical points on an odd covering of the closed manifold of a knot.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.Proofs.Uniqueness
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Multiplier
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Rigidity

/-!
# Regularity

On an odd covering of the closed manifold of a knot, the critical points of the Chern-Simons
function with a term which is supported near the loops of a layer and takes values along them are
flat, with holonomy `1` or `-1` round the loops. Such a connection is equivalent to its pull-backs
under the group of the covering, so it has a parallel frame. Let the one-form `a` solve the
linearised equation. The connection plus a multiple of the part of `a` along a function of the frame
still has this function, so its holonomy round the loops does not change and the term vanishes at
it. Hence the derivative of the term vanishes at `a`, these connections are flat and equivalent to
the first one, and `a = 0` by rigidity.

## Main definitions and results

* `FurtherProofs.PropertyP.IsLayerTerm`: terms which are supported near the loops of a layer.
* `FurtherProofs.PropertyP.IsLayerConnection.exists_layerHolonomy_eq`: a parallel function whose
  sign changes forces the holonomy `1` or `-1`.
* `FurtherProofs.PropertyP.IsLayerTerm.isRegular`: regularity.
-/

open Set Filter Topology GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior Gauge
open InstantonFloer.Closed FarTopology.InstantonClosed.Casson
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

attribute [local instance] finrank_real_complex_fact'

section Parallel

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {e : OrientedFrame o} {A : Form N}
  {X : Type} [TopologicalSpace X] {j : X → N} {w : X → unitary ℍ[ℝ]}

/-- Parallel functions with values in the unit quaternions intertwine the transport. -/
theorem IsTransportPotential.mul_eq (hA : InstantonFloer.Closed.IsConnection A) (hj : Continuous j)
    (hflat : ∀ x, j x ∈ flatPart e A) (hw : IsTransportPotential e A j w) {n : N → unitary ℍ[ℝ]}
    (hn : IsParallelFunction e.toFun A fun x => (n x : ℍ[ℝ])) {a b : X} (γ : Path a b) :
    (w a)⁻¹ * w b * n (j b) = n (j a) * ((w a)⁻¹ * w b) := by
  obtain ⟨τ, hτ, hτw⟩ := hw
  have h1 := hτ.gauge hA hj hflat (k := n) ⟨hn.contMDiff, fun x => by simp⟩
  have h2 : InstantonFloer.Closed.gaugeTransform e (fun y => (n y : ℍ[ℝ])) A = A := by
    funext i x
    have h0 : (n x : ℍ[ℝ]) ≠ 0 := norm_ne_zero_iff.1 (by simp)
    rw [InstantonFloer.Closed.gaugeTransform, OrientedFrame.deriv, hn.frameDeriv_eq, mul_sub,
      ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ h0, one_mul, add_sub_cancel]
  rw [h2] at h1
  have h3 := congrArg (fun σ => σ.toFun γ) (hτ.unique hA hj hflat h1)
  simp only [PathTransport.gauge_toFun, hτw γ fun _ => mem_univ _, Function.comp_apply] at h3
  nth_rewrite 2 [h3]
  group

end Parallel

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {e : OrientedFrame o} {A a : Form N}
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {π : N → Closed T} {g h : G}
  {K₁ K₂ : C(ℝ × ℝ, N)} {φ : C(ℝ × EuclideanSpace ℝ (Fin 2), N)} {R : C(K.complement, N)}
  {C : Set (ℝ × ℝ)} {k : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ} {c : ℕ →₀ ℝ}

/-- **The holonomy at the corner is central**, if there is a parallel function which changes its
sign along one of the two circles. -/
theorem IsLayerConnection.exists_layerHolonomy_eq (hA : IsLayerConnection e q φ C A)
    (hp : IsQuotientCoveringMap π G) (hco : IsCoordinates T π g h K₁ K₂ φ R)
    (ht : IsTwist e.toFun q) (hs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ)
    (hC : IsCompact C) (hC' : C ⊆ Ioo 0 1 ×ˢ Ioo (-(1 / 2)) (1 / 2)) {ε : G → ℝ} {n : N → ℍ[ℝ]}
    (hn : IsParallelLine e.toFun A q ε n) (hε : ε g = -1 ∨ ε h = -1) :
    ∃ z : ℍ[ℝ], (z = 1 ∨ z = -1) ∧ ∀ p, layerHolonomy e φ A (p, !₂[0, -(1 / 2)]) = z := by
  have hA' : InstantonFloer.Closed.IsConnection A :=
    fun a => ⟨(hA.isConnection a).1, (hA.isConnection a).2.1⟩
  obtain ⟨h₁, h₂, -⟩ := hA.apply_mem_flatPart hp hco hC hC'
  obtain ⟨w₁, hw₁, h10⟩ := exists_isTransportPotential hA' K₁.continuous h₁ (0, -1)
  obtain ⟨w₂, hw₂, h20⟩ := exists_isTransportPotential hA' K₂.continuous h₂ (0, -1)
  obtain ⟨u, hu⟩ := exists_unitary_eq (M := G) ht.norm_eq_one
  obtain ⟨ν, hν⟩ := exists_unitary_eq (M := N) hn.norm_eq_one
  obtain ⟨ha, hb⟩ := hco.commute ht hA.isConnection h₁ h₂ hw₁ hw₂ h10 h20 (hu g) (hu h)
  have hνp : IsParallelFunction e.toFun A fun x => (ν x : ℍ[ℝ]) := by
    simpa only [hν] using hn.isParallelFunction
  have hm : Commute (w₁ (2 * Real.pi, -1)) (ν (K₁ (0, -1))) := by
    have h1 := hw₁.mul_eq hA' K₁.continuous h₁ hνp (a := (0, -1)) (b := (2 * Real.pi, -1))
      ⟨⟨fun s => (2 * Real.pi * s, -1), by fun_prop⟩, by simp, by simp⟩
    have h2 := hco.fst_periodic 0 (-1)
    rw [zero_add] at h2
    rwa [h10, inv_one, one_mul, h2] at h1
  have hν' : ∀ {k : G}, ε k = -1 → ∀ x, u k * ν x = -(ν (k • x) * u k) := fun {k} hk x =>
    Subtype.ext (by
      rw [Unitary.coe_neg, Submonoid.coe_mul, Submonoid.coe_mul, hν, hν, hu, hn.smul_eq, hk,
        neg_one_smul, neg_mul, neg_neg, inv_mul_cancel_right₀ (ht.ne_zero k)])
  obtain ⟨P, hP, hPν⟩ : ∃ P, Commute (w₁ (2 * Real.pi, -1)) P ∧
      P * ν (K₁ (0, -1)) = -(ν (K₁ (0, -1)) * P) := by
    rcases hε with hε | hε
    · refine ⟨_, ha, ?_⟩
      have h1 := hw₁.mul_eq hA' K₁.continuous h₁ hνp (a := (0, -1)) (b := (0, 3))
        ⟨⟨fun s => (0, -1 + 4 * s), by fun_prop⟩, by simp, by norm_num⟩
      have h2 := hco.fst_add 0 (-1)
      norm_num [h10] at h1 h2
      rw [mul_assoc, hν' hε, mul_neg, ← mul_assoc, ← h2, h1, mul_assoc]
    · refine ⟨_, hb, ?_⟩
      have h1 := hw₂.mul_eq hA' K₂.continuous h₂ hνp (a := (0, -1)) (b := (0, 1))
        ⟨⟨fun s => (0, -1 + 2 * s), by fun_prop⟩, by simp, by norm_num⟩
      have h2 := hco.snd_add 0 (-1)
      norm_num [h20] at h1 h2
      rw [hco.fst_eq_snd, mul_assoc, hν' hε, mul_neg, ← mul_assoc, ← h2, h1, mul_assoc]
  have hm1 := (isUnitPair_of_mul_eq_neg hPν).eq_one_or_of_commute (v := w₁ (2 * Real.pi, -1))
    (by simp) fun k => by
      fin_cases k
      exacts [congrArg Subtype.val hP.eq, congrArg Subtype.val hm.eq]
  refine ⟨w₁ (2 * Real.pi, -1), hm1, fun p => ?_⟩
  rw [hco.layerHolonomy_eq hA' h₁ hw₁ h10 hs p]
  rcases hm1 with h1 | h1
  · rw [show w₁ (2 * Real.pi, -1) = 1 from Subtype.ext h1]
    simp
  · rw [show w₁ (2 * Real.pi, -1) = -1 from Subtype.ext h1]
    simp [Unitary.coe_neg]

/-- The holonomy round the loops from the time zero depends continuously on a parameter. -/
theorem continuous_layerHolonomy_line {φ : ℝ × EuclideanSpace ℝ (Fin 2) → N}
    (hs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ)
    (hA : InstantonFloer.Closed.IsConnection A) (ha : InstantonFloer.Closed.IsConnection a)
    (y : EuclideanSpace ℝ (Fin 2)) :
    Continuous fun s : ℝ => layerHolonomy e φ (A + s • a) (0, y) := by
  have h1 := (contDiff_loopHolonomy_line e 0 (q := fun _ : Fin 1 => φ) (fun _ => hs) hA
    ha).continuous
  refine ((continuous_apply 0).comp (h1.comp (continuous_id.prodMk
    (continuous_const (y := y))))).congr fun s => ?_
  have hAs : InstantonFloer.Closed.IsConnection (A + s • a) := fun i =>
    ⟨(hA i).1.add ((contDiff_const_smul s).comp_contMDiff (ha i).1), fun x => by
      simp [(hA i).2 x, (ha i).2 x]⟩
  rw [layerHolonomy_eq hs hAs 0, LinearTransport.transport_zero 0
    (contDiff_loopPullback e hs hAs) (re_loopPullback e (q := φ) hAs), star_one, mul_one, zero_add]
  rfl

section Flat

variable (hp : IsQuotientCoveringMap π G) (hco : IsCoordinates T π g h K₁ K₂ φ R)
  (hT : T.parallelClass 0 ∈ commutator (FundamentalGroup K.complement (T.basePoint 0)))
  (hq : q g * q h = -(q h * q g)) (ht : IsTwist e.toFun q)
  (hs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ) (hA : IsConnection (𝓡 3) q A)
  (hflat : ∀ x i, starCurvature e A i x = 0) {z : ℍ[ℝ]} (hz : z = 1 ∨ z = -1)
  (hm : layerHolonomy e φ A (0, !₂[0, -(1 / 2)]) = z)
include hp hco hT hq ht hs hA hflat hz hm

/-- Flat connections with the same holonomy `1` or `-1` round the loops are equivalent. -/
theorem isGaugeEquivalent_of_layerHolonomy {B : Form N} (hB : IsConnection (𝓡 3) q B)
    (hflat' : ∀ x i, starCurvature e B i x = 0)
    (hm' : layerHolonomy e φ B (0, !₂[0, -(1 / 2)]) = z) : IsGaugeEquivalent e.toFun q A B := by
  obtain ⟨ζ, hζ, rfl⟩ : ∃ ζ : unitary ℍ[ℝ], ζ ∈ Subgroup.center (unitary ℍ[ℝ]) ∧ ζ = z := by
    rcases hz with rfl | rfl
    · exact ⟨1, one_mem _, rfl⟩
    · exact ⟨-1, Subgroup.mem_center_iff.2 fun x => by simp, by simp [Unitary.coe_neg]⟩
  exact isGaugeEquivalent_of_isFlat hco hp hT hq ht hA hB hflat hflat' hs hζ hm hm'

/-- They are equivalent to their pull-backs under the group of the covering. -/
theorem isGaugeEquivalent_conj (hG : ∀ k l : G, k * l = l * k) (k : G) :
    IsGaugeEquivalent e.toFun q A fun i x => (q k)⁻¹ * A i x * q k := by
  have hA' : InstantonFloer.Closed.IsConnection A := fun i => ⟨(hA i).1, (hA i).2.1⟩
  have hg : (fun _ : N => q k) ∈ InstantonFloer.Closed.gaugeGroup N :=
    ⟨contMDiff_const, fun _ => ht.norm_eq_one k⟩
  have h1 : (fun i x => (q k)⁻¹ * A i x * q k) =
      InstantonFloer.Closed.gaugeTransform e (fun _ => q k) A := by
    funext i x
    rw [InstantonFloer.Closed.gaugeTransform, OrientedFrame.deriv, Manifold.frameDeriv_fun_const,
      mul_zero, add_zero]
  have h2 := isConnection_gaugeTransform e hg hA'
  rw [← h1] at h2
  refine isGaugeEquivalent_of_layerHolonomy hp hco hT hq ht hs hA hflat hz hm
    (fun i => ⟨(h2 i).1, (h2 i).2, (hA i).2.2.conj ht hG k⟩) (fun x i => ?_) ?_
  · rw [h1, starCurvature_gaugeTransform e hg hA', hflat, mul_zero, zero_mul]
  · have hzk : z * q k = q k * z := by rcases hz with rfl | rfl <;> simp
    rw [layerHolonomy] at hm ⊢
    rw [h1, holonomy_gaugeTransform e (fun i => (hA i).1.continuous) ?_ ?_ contMDiff_const
      fun _ => ht.ne_zero k, hm, mul_assoc, hzk, inv_mul_cancel_left₀ (ht.ne_zero k)]
    · refine (hs.comp (ContDiff.contMDiff ?_)).of_le (by simp)
      fun_prop
    · simpa using hco.rect_periodic 0 !₂[0, -(1 / 2)]

end Flat

variable [MeasurableSpace N] [BorelSpace N] {P : SliceTerm e.isFrame q}

/-- The slice term `P` vanishes off the translates of the part of the layer `φ` over `C`, and over
the rectangle it is minus `k` times the velocity of the loops times the odd function of the
holonomy. -/
structure IsLayerTerm (P : SliceTerm e.isFrame q) (φ : ℝ × EuclideanSpace ℝ (Fin 2) → N)
    (C : Set (ℝ × ℝ)) (k : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (c : ℕ →₀ ℝ) : Prop where
  toFun_eq_zero {A : Form N} (hA : IsConnection (𝓡 3) q A) (x : N) :
    (∀ (g : G) (p r s : ℝ), (r, s) ∈ C → g • φ (p, !₂[r, s]) ≠ x) → ∀ i, P.toFun A i x = 0
  toFun_apply {A : Form N} (hA : IsConnection (𝓡 3) q A) (p r s : ℝ) : r ∈ Icc (0 : ℝ) 1 →
    s ∈ Icc (-(1 / 2) : ℝ) (1 / 2) → ∀ i, P.toFun A i (φ (p, !₂[r, s])) =
      -((k (p, !₂[r, s]) * layerCoeff e φ (p, !₂[r, s]) (layerVec 0) i) •
        oddValue c (layerHolonomy e φ A (p, !₂[r, s])))

namespace IsLayerTerm

variable {φ' : ℝ × EuclideanSpace ℝ (Fin 2) → N}

/-- The critical points are the solutions of the equation of the layer. -/
theorem isLayerSolution (hP : IsLayerTerm P φ' C k c) (hA : P.IsCritical A) :
    IsLayerSolution e q φ' C k c A where
  isConnection := hA.1
  starCurvature_eq_zero x hx i := by
    have h1 := hA.2 i x
    rwa [hP.toFun_eq_zero hA.1 x hx, add_zero] at h1
  starCurvature_apply p r s hr hs i := by
    have h1 := hA.2 i (φ' (p, !₂[r, s]))
    rw [hP.toFun_apply hA.1 p r s hr hs, ← sub_eq_add_neg] at h1
    exact sub_eq_zero.1 h1

/-- The term vanishes at connections with holonomy `1` or `-1` round all loops. -/
theorem toFun_eq_zero_of_layerHolonomy (hP : IsLayerTerm P φ' C k c)
    (hC' : C ⊆ Ioo 0 1 ×ˢ Ioo (-(1 / 2)) (1 / 2)) (hA : IsConnection (𝓡 3) q A) {z : ℍ[ℝ]}
    (hz : z = 1 ∨ z = -1) (h : ∀ p r s : ℝ, r ∈ Icc (0 : ℝ) 1 → s ∈ Icc (-(1 / 2) : ℝ) (1 / 2) →
      layerHolonomy e φ' A (p, !₂[r, s]) = z) (i : Fin 3) (x : N) : P.toFun A i x = 0 := by
  by_cases hx : ∀ (g : G) (p r s : ℝ), (r, s) ∈ C → g • φ' (p, !₂[r, s]) ≠ x
  · exact hP.toFun_eq_zero hA x hx i
  push Not at hx
  obtain ⟨g, p, r, s, hrs, rfl⟩ := hx
  have hr := Ioo_subset_Icc_self (hC' hrs).1
  have hs := Ioo_subset_Icc_self (hC' hrs).2
  rw [(SliceTerm.isConnection (P := P) hA i).2.2, hP.toFun_apply hA p r s hr hs, h p r s hr hs,
    oddValue_eq_zero hz, smul_zero, neg_zero, mul_zero, zero_mul]

/-- The derivative of the term has the same direction. -/
theorem exists_deriv_eq (hP : IsLayerTerm P φ' C k c) (hA : IsConnection (𝓡 3) q A)
    (ha : IsConnection (𝓡 3) q a) :
    (∀ x, (∀ (g : G) (p r s : ℝ), (r, s) ∈ C → g • φ' (p, !₂[r, s]) ≠ x) →
      ∀ i, P.deriv A a i x = 0) ∧
    ∀ p r s : ℝ, r ∈ Icc (0 : ℝ) 1 → s ∈ Icc (-(1 / 2) : ℝ) (1 / 2) → ∃ D : ℍ[ℝ], ∀ i,
      P.deriv A a i (φ' (p, !₂[r, s])) =
        -((k (p, !₂[r, s]) * layerCoeff e φ' (p, !₂[r, s]) (layerVec 0) i) • D) := by
  have hd := P.hasDerivAt_line hA ha
  have hl := fun t => (hA.line ha).isConnection t
  have key : ∀ {W : ℝ → ℍ[ℝ]} {r : ℝ} {X : ℍ[ℝ]}, HasDerivAt (fun t => -(r • W t)) X 0 →
      X = -(r • _root_.deriv W 0) := fun {W r X} h1 => by
    by_cases h0 : r = 0
    · simp only [h0, zero_smul, neg_zero] at h1 ⊢
      exact h1.unique (hasDerivAt_const _ _)
    · have h2 := (h1.const_smul (-r⁻¹)).congr_of_eventuallyEq (f₁ := W) (Eventually.of_forall
        fun t => by simp [inv_smul_smul₀ h0])
      rw [h2.deriv, neg_smul, smul_neg, smul_inv_smul₀ h0, neg_neg]
  refine ⟨fun x hx i => (hd i x).unique ?_, fun p r s hr hs => ⟨_, fun i => key
    (W := fun t => oddValue c (layerHolonomy e φ' (A + t • a) (p, !₂[r, s]))) ?_⟩⟩
  · simpa only [hP.toFun_eq_zero (hl _) x hx i] using hasDerivAt_const (0 : ℝ) (0 : ℍ[ℝ])
  · exact (hd i (φ' (p, !₂[r, s]))).congr_of_eventuallyEq (Eventually.of_forall fun t =>
      (hP.toFun_apply (hl t) p r s hr hs i).symm)

section Regular

variable (hP : IsLayerTerm P φ C k c) (hp : IsQuotientCoveringMap π G)
  (hco : IsCoordinates T π g h K₁ K₂ φ R) (hq : q g * q h = -(q h * q g)) (ht : IsTwist e.toFun q)
  (hs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ) (hC : IsCompact C)
  (hC' : C ⊆ Ioo 0 1 ×ˢ Ioo (-(1 / 2)) (1 / 2))
include hP hp hco ht hs hC hC'

/-- **The term vanishes along the parts** of a solution of the linearised equation, and the holonomy
round the loops does not change. -/
theorem toFun_add_partAlong [Nonempty N] (hA : IsConnection (𝓡 3) q A)
    (hflat : ∀ x i, starCurvature e A i x = 0) {z : ℍ[ℝ]} (hz : z = 1 ∨ z = -1)
    (hm : layerHolonomy e φ A (0, !₂[0, -(1 / 2)]) = z) (ha : IsConnection (𝓡 3) q a)
    (heq : ∀ i x, covExtDeriv e.isFrame A a (i + 1) (i + 2) x = -P.deriv A a i x) {ε : G → ℝ}
    {n : N → ℍ[ℝ]} (hn : IsParallelLine e.toFun A q ε n) (hε : ε g = -1 ∨ ε h = -1) (s : ℝ) :
    layerHolonomy e φ (A + s • partAlong n a) (0, !₂[0, -(1 / 2)]) = z ∧
      ∀ i x, P.toFun (A + s • partAlong n a) i x = 0 := by
  have hb := hn.isConnection_partAlong ht ha
  have hB := fun s => (hA.line hb).isConnection s
  obtain ⟨hd0, hd⟩ := hP.exists_deriv_eq hA ha
  have hcurv : ∀ s i x, starCurvature e (A + s • partAlong n a) i x =
      (s * (-P.deriv A a i x * n x).re) • n x := fun s i x => by
    rw [← heq]
    refine (hn.curvature_eq e.isFrame hA ha s (i + 1) (i + 2) x).trans ?_
    rw [show curvature e.isFrame A (i + 1) (i + 2) x = 0 from hflat x i, zero_add]
  have hL : ∀ s, IsLayerConnection e q φ C (A + s • partAlong n a) := fun s =>
    .of_velocity hs (hB s) (fun x hx i => by
      rw [hcurv, hd0 x hx, neg_zero, zero_mul, Quaternion.re_zero, mul_zero, zero_smul])
      fun p r t hr ht' => by
        obtain ⟨D, hD⟩ := hd p r t hr ht'
        refine ⟨s * k (p, !₂[r, t]) * (D * n (φ (p, !₂[r, t]))).re, n (φ (p, !₂[r, t])),
          fun i => ?_⟩
        rw [hcurv, hD, neg_neg, smul_mul_assoc, Quaternion.re_smul, smul_eq_mul]
        congr 1
        ring
  choose ζ hζ hζm using fun s => (hL s).exists_layerHolonomy_eq hp hco ht hs hC hC'
    (hn.add_smul s) hε
  have hζ0 : ζ 0 = z := by rw [← hζm 0 0, ← hm, zero_smul, add_zero]
  have hζc : Continuous fun s => (ζ s).re := by
    simpa only [hζm, Function.comp_def] using Quaternion.continuous_re.comp
      (continuous_layerHolonomy_line (e := e) hs (fun i => ⟨(hA i).1, (hA i).2.1⟩)
        (fun i => ⟨(hb i).1, (hb i).2.1⟩) !₂[0, -(1 / 2)])
  have h1 := isPreconnected_univ.eq_of_sq_eq hζc.continuousOn
    (continuous_const (y := z.re)).continuousOn
    (fun s _ => by rcases hζ s with h1 | h1 <;> rcases hz with h2 | h2 <;> simp [h1, h2])
    (fun _ => by rcases hz with h2 | h2 <;> simp [h2]) (mem_univ 0)
    (congrArg QuaternionAlgebra.re hζ0) (mem_univ s)
  have hζz : ζ s = z := by
    rcases hζ s with h3 | h3 <;> rcases hz with h2 | h2 <;> simp [h3, h2] at h1 ⊢
    all_goals norm_num at h1
  exact ⟨(hζm s 0).trans hζz, hP.toFun_eq_zero_of_layerHolonomy hC' (hB s) hz fun p r t hr ht' =>
    (hL s).layerHolonomy_eq hco hs (fun x => by rcases hz with rfl | rfl <;> simp)
      (fun p => (hζm s p).trans hζz) hr ht' p⟩

variable [T2Space N] [CompactSpace N] [ConnectedSpace N]
  (hT : T.parallelClass 0 ∈ commutator (FundamentalGroup K.complement (T.basePoint 0)))
  (hG : ∀ k l : G, k * l = l * k)
include hT hG hq

/-- **Flat connections with holonomy `1` or `-1` round the loops are regular.** -/
theorem isRegular_of_layerHolonomy (hA : IsConnection (𝓡 3) q A)
    (hflat : ∀ x i, starCurvature e A i x = 0) {z : ℍ[ℝ]} (hz : z = 1 ∨ z = -1)
    (hm : ∀ p, layerHolonomy e φ A (p, !₂[0, -(1 / 2)]) = z) : P.IsRegular A := by
  intro f a hf hre hft ha hdiv heq
  have h₁ := isGaugeEquivalent_conj hp hco hT hq ht hs hA hflat hz (hm 0) hG
  have hP0 : ∀ i x, P.toFun A i x = 0 := by
    have h1 : IsLayerConnection e q φ C A := .of_velocity hs hA (fun x _ => hflat x)
      fun p r s _ _ => ⟨0, 0, fun i => by rw [hflat, smul_zero]⟩
    exact hP.toFun_eq_zero_of_layerHolonomy hC' hA hz fun p r s hr hs' =>
      h1.layerHolonomy_eq hco hs (fun x => by rcases hz with rfl | rfl <;> simp) hm hr hs' p
  have hf0 := SliceTerm.covDeriv_eq_zero ht hA hflat hP0 hf hre hft ha heq
  refine ⟨IsParallelFunction.eq_zero e.isFrame ht hG hq h₁ ⟨hf, hf0⟩ hre hft, ?_⟩
  replace heq : ∀ i x, covExtDeriv e.isFrame A a (i + 1) (i + 2) x = -P.deriv A a i x := fun i x =>
    eq_neg_of_add_eq_zero_left ((heq i x).trans (hf0 i x))
  have key := fun {ε : G → ℝ} {n : N → ℍ[ℝ]} => hP.toFun_add_partAlong hp hco ht hs hC hC' hA hflat
    hz (hm 0) ha heq (ε := ε) (n := n)
  -- the derivative of the term vanishes on the parts, hence on the form
  have hpart : ∀ {ε : G → ℝ} {n : N → ℍ[ℝ]}, IsParallelLine e.toFun A q ε n →
      ε g = -1 ∨ ε h = -1 → P.deriv A (partAlong n a) = 0 := fun {ε n} hn hε => by
    funext i x
    refine (P.hasDerivAt_line hA (hn.isConnection_partAlong ht ha) i x).unique ?_
    simp only [(key hn hε _).2]
    exact hasDerivAt_const _ _
  obtain ⟨ε, δ, n, m, hn, hm', hnm, εg, εh, δg⟩ := exists_isUnitPair e.isFrame ht hG hq h₁
  have hl := hn.mul ht hm' fun x => (hnm x).2
  have hsum : a = (-1 : ℝ) •
      (partAlong n a + partAlong m a + partAlong (fun x => n x * m x) a) := by
    funext i x
    conv_lhs => rw [(hnm x).eq_sum (a i x)]
    show (a i x).re • 1 - (a i x * n x).re • n x - (a i x * m x).re • m x -
      (a i x * (n x * m x)).re • (n x * m x) = (-1 : ℝ) • ((a i x * n x).re • n x +
        (a i x * m x).re • m x + (a i x * (n x * m x)).re • (n x * m x))
    rw [(ha i).2.1, zero_smul, neg_one_smul]
    abel
  have h1 := hn.isConnection_partAlong ht ha
  have h2 := hm'.isConnection_partAlong ht ha
  have h3 := hl.isConnection_partAlong ht ha
  have h4 : IsConnection (𝓡 3) q (partAlong n a + partAlong m a) := by
    simpa only [one_smul] using (h1.line h2).isConnection 1
  have h5 : IsConnection (𝓡 3) q
      (partAlong n a + partAlong m a + partAlong (fun x => n x * m x) a) := by
    simpa only [one_smul] using (h4.line h3).isConnection 1
  have hd0 : P.deriv A a = 0 := by
    rw [hsum, P.deriv_smul _ hA h5, P.deriv_add hA h4 h3, P.deriv_add hA h1 h2,
      hpart hn (Or.inr εh), hpart hm' (Or.inl δg), hpart hl (Or.inl (by rw [εg, δg, one_mul])),
      add_zero, add_zero, smul_zero]
  refine eq_zero_of_isGaugeEquivalent e.isFrame ht hA hG hq h₁ ha hdiv fun ε n hn hε s =>
    isGaugeEquivalent_of_layerHolonomy hp hco hT hq ht hs hA hflat hz (hm 0)
      ((hA.line (hn.isConnection_partAlong ht ha)).isConnection s) (fun x i => ?_) (key hn hε s).1
  refine (hn.curvature_eq e.isFrame hA ha s (i + 1) (i + 2) x).trans ?_
  rw [heq, hd0, show curvature e.isFrame A (i + 1) (i + 2) x = 0 from hflat x i, Pi.zero_apply,
    Pi.zero_apply, neg_zero, zero_mul, Quaternion.re_zero, mul_zero, zero_smul, add_zero]

/-- **Critical points are regular**, if no representation of the group of the knot lies on the graph
of the odd function. -/
theorem isRegular (hA : P.IsCritical A) {κ : ℝ × ℝ → ℝ} (hκ : Continuous κ)
    (hκ1 : ∫ s in (-(1 / 2) : ℝ)..(1 / 2), ∫ r in (0 : ℝ)..1, κ (r, s) = 1)
    (hk : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      k (0, !₂[r, s]) * layerJacobian e φ (0, !₂[r, s]) = κ (r, s))
    (H : ¬ ∃ (ρ : FundamentalGroup K.complement (T.basePoint 0) →*
        Matrix.specialUnitaryGroup (Fin 2) ℂ) (u : Matrix.specialUnitaryGroup (Fin 2) ℂ) (α : ℝ),
      u * ρ (T.meridianClass 0) * u⁻¹ = torusSU2 (Circle.exp α) ∧
        u * ρ (T.parallelClass 0) * u⁻¹ =
          torusSU2 (Circle.exp (Real.pi + c.sum fun k a => a * Real.sin (k * α)))) :
    P.IsRegular A := by
  have h1 := hP.isLayerSolution hA
  obtain ⟨z, hz, hm⟩ := h1.layerHolonomy_eq hp hco hq ht hs hC hC' hκ hκ1 hk H
  exact hP.isRegular_of_layerHolonomy hp hco hq ht hs hC hC' hT hG hA.1
    (h1.isFlat hco ht hs hC' hz hm) hz hm

end Regular

end IsLayerTerm

end FurtherProofs.PropertyP

end
