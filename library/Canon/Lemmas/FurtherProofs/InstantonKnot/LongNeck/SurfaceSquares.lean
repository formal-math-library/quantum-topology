/-
Two copies of a surface which crosses a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ClosedForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.HalfSurface
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ProductIntegrand

/-!
# Two copies of a surface which crosses a long neck

The square of the form of a surface on a closed four-manifold has the same integral over the
solutions for all fields of connections.  Let the manifold have a long neck and let the surface
cross it.  If it is cut off on the neck, the square consists of three parts: both copies of the
surface are in the left half, one is in each half, or both are in the right half.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.ConnectionField.integral_wedge_surfaceForm`: the
  integral for a field of connections.
* `FurtherProofs.InstantonKnot.LongNeck.integral_wedge_add`: squares of sums of forms on the
  halves.
* `FurtherProofs.InstantonKnot.LongNeck.IsJointField.integral_eq`: surfaces which cross a neck.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace halfCut)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

namespace SectionForm

variable {M V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The square of a sum of two forms of degree two. -/
private theorem add_wedge_add (Ω Ω' : SectionForm M V 2) : (Ω + Ω').wedge (Ω + Ω') =
    Ω.wedge Ω + Ω.wedge Ω' + (Ω.wedge Ω' + Ω'.wedge Ω') := by
  refine Eq.trans ?_ (congrArg (fun x => Ω.wedge Ω + Ω.wedge Ω' + (x + Ω'.wedge Ω'))
    (Ω'.wedge_comm Ω))
  refine funext fun A => AlternatingMap.ext fun a => ?_
  have h1 (Ω Ω' : SectionForm M V (2 + 2)) : (Ω + Ω') A a = Ω A a + Ω' A a := rfl
  have h2 (a : Fin 2 → M → V) : (Ω + Ω') A a = Ω A a + Ω' A a := rfl
  simp only [h1, wedge_apply, h2, WedgeAlgebra.altSum, add_mul, mul_add, Finset.sum_add_distrib]
  ring

/-- The value of a product depends only on the values of its factors. -/
private theorem wedge_congr {k j : ℕ} {Ω Ω₁ : SectionForm M V k} {Ω' Ω₁' : SectionForm M V j}
    {A : M → V} {S : Set (M → V)} (h : ∀ a, (∀ i, a i ∈ S) → Ω A a = Ω₁ A a)
    (h' : ∀ a, (∀ i, a i ∈ S) → Ω' A a = Ω₁' A a) {a : Fin (k + j) → M → V} (ha : ∀ i, a i ∈ S) :
    Ω.wedge Ω' A a = Ω₁.wedge Ω₁' A a := by
  rw [wedge_apply, wedge_apply]
  exact congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _
    (congrArg₂ (· * ·) (h _ fun i => ha _) (h' _ fun i => ha _)))

end SectionForm

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {x : ∀ k, (N k).CriticalClass} {P : Perturbation F}

/-- The integral of a form depends only on its values at the solutions. -/
theorem QuaternionBundle.Ends.integral_congr {o : (P.family Unit).Signs (W.withLimits x)} {k : ℕ}
    {Ω Ω₁ : SectionForm M FormSpace k} (h : ∀ {A a}, F.IsSolution P.toFun A →
      (∀ i, F.IsConnection (a i)) → Ω A a = Ω₁ A a) : W.integral o Ω = W.integral o Ω₁ :=
  congrArg Complex.ofReal (integral_congr_ae (ae_of_all _ fun q => congrArg (_ * ·)
    (h (Perturbation.isSolution_of_problem q.exists_mk_eq.choose.isSolution) fun i =>
      isConnection_toForm (MetricBundle.isJet_smoothJet (P.problem.frameAt _ k i).2).isSmooth)))

variable [CompactSpace M] {o : (P.family Unit).Signs univ} (hP : P.IsSmoothTerm)
  (hp : (P.family Unit).IsProperAt ()) (ho : o.IsInvariant) {𝒟 : Set (M → FormSpace)}
  (h𝒟 : ∀ A, F.IsSolution P.toFun A → A ∈ 𝒟)
include hP hp ho h𝒟

/-- **Integrals over a closed four-manifold** converge, and they do not depend on the ends, which
are empty. -/
theorem QuaternionBundle.Ends.integral_eq_and_integrable [IsEmpty κ] (W : F.Ends N ε)
    (x : ∀ k, (N k).CriticalClass) {k : ℕ}
    (hreg : ∀ A, F.IsSolution P.toFun A → P.IsRegularPoint (k + 1) A)
    {Ω : SectionForm M FormSpace (k + 1)} {Ω' : SectionForm M FormSpace (k + 2)}
    (hΩ : F.IsBasic 𝒟 Ω) (hd : F.forms.IsExtDeriv 𝒟 Ω Ω') :
    W.integral (P := P) (x := x) (o.mono fun _ _ => _root_.trivial) Ω =
        (P.problem.integral univ o.sgn (Ω.onPairs Unit) : ℝ) ∧
      Integrable (fun q => P.problem.value o.sgn (Ω.onPairs Unit)
        (q.exists_mk_eq.choose.parameter, q.exists_mk_eq.choose.field))
          (P.problem.volume univ (k + 1)) := by
  obtain ⟨C, hC⟩ := T.exists_isSobolevPiece_of_isCompact isCompact_univ
  have h1 (z : P.problem.SolutionSpace univ) : F.IsSolution P.toFun z.field :=
    Perturbation.isSolution_of_problem z.isSolution
  have hgap (z : P.problem.SolutionSpace univ) : ∃ D, F.HasGap z.field D :=
    (hreg _ (h1 z)).exists_hasGap z.isSolution.isField (F.imaginaryForms.isEmbedded hC)
  have hcov (z : P.problem.SolutionSpace univ) : ∃ V γ, o.IsPositiveFamily
      (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).toBasis V γ ∧ ∃ s ∈ V, γ s = z := by
    obtain ⟨D, hD⟩ := hgap z
    obtain ⟨L, hL, -, hi, hs⟩ := hreg _ (h1 z)
    exact Family.exists_isPositiveFamily o (fun _ _ => _root_.trivial) z hD hL hs _
      (mod_cast (LinearMap.index_of_surjective hs).symm.trans hi) hP Empty.rec
  exact ⟨W.integral_eq_of_isEmpty ho hreg hcov hgap (fun z => h𝒟 _ (h1 z)) hΩ x,
    Family.integrable_value ho hcov hgap (fun _ => _root_.trivial) hp (fun z => h𝒟 _ (h1 z)) hΩ hd⟩

variable (hreg : ∀ A, F.IsSolution P.toFun A → P.IsRegularPoint 4 A)
include hreg

/-- **Two copies of a surface** on a closed four-manifold, for any field of connections. -/
theorem QuaternionBundle.ConnectionField.integral_wedge_surfaceForm [IsEmpty κ] (W : F.Ends N ε)
    (x : ∀ k, (N k).CriticalClass)
    (h𝒟' : ∀ A ∈ 𝒟, ∀ u ∈ F.gaugeGroup, F.gaugeTransform u A ∈ 𝒟) (θ : F.ConnectionField 𝒟 univ)
    {β : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ} (hβ : IsClosedBivector T β) :
    W.integral (P := P) (x := x) (o.mono fun _ _ => _root_.trivial)
      ((θ.surfaceForm β).wedge (θ.surfaceForm β)) =
        (P.problem.integral univ o.sgn (((F.surfaceForm β).wedge (F.surfaceForm β)).onPairs
          Unit) : ℝ) := by
  have h1 := (isSurfacePrimitive_gaugePrimitive (F := F) hβ).mono
    (𝒟' := F.irreducibles ∩ 𝒟) inter_subset_left
  have h2 := (θ.isSurfacePrimitive isOpen_univ (subset_univ _) hβ).mono
    (𝒟' := F.irreducibles ∩ 𝒟) inter_subset_right
  have h3 := h1.isExtDeriv_sub h2 (ζ := 0) ⟨MetricBundle.isSmooth_zero, .zero, fun _ _ _ _ =>
    neg_zero.symm, fun _ _ _ _ => neg_zero.symm⟩ fun c _ => by
      simp [MetricBundle.divergence, MetricBundle.deriv_eq_zero_of_notMem_tsupport]
  have h4 : F.forms.IsExtDeriv (F.irreducibles ∩ 𝒟) (F.surfaceForm β) 0 :=
    (QuaternionBundle.isExtDeriv_surfaceForm hβ).mono inter_subset_left
  have h5 : F.IsBasic (F.irreducibles ∩ 𝒟) (F.surfaceForm β) :=
    (QuaternionBundle.isBasic_surfaceForm hβ).mono inter_subset_left
  have h6 : F.IsBasic (F.irreducibles ∩ 𝒟) (θ.surfaceForm β) :=
    (ConnectionField.isBasic_surfaceForm isOpen_univ (subset_univ _) h𝒟').mono inter_subset_right
  obtain ⟨γ, h7, h8⟩ := exists_isExtDeriv_wedge_sub h4 h5 h6 h3.1 h3.2 h3.1 h3.2
  have h9 (A) (hA : F.IsSolution P.toFun A) : A ∈ F.irreducibles ∩ 𝒟 :=
    ⟨(hreg A hA).mem_irreducibles hA.isConnection, h𝒟 A hA⟩
  exact W.integral_eq_of_isProperAt x hP hreg hp ho h9 h8 (h5.wedge h5) (h6.wedge h6) h7
    (h4.wedge h4)

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ}

/-- **The square of a sum of forms on the halves**: both in the left half, one in each half, or
both in the right half. -/
theorem LongNeck.integral_wedge_add [IsEmpty κ] (X : LongNeck T' s T'' s' T r) (W : F.Ends N ε)
    (x : ∀ k, (N k).CriticalClass) {σ σ₁ : SectionForm M FormSpace 2}
    {σ' σ₁' : SectionForm M FormSpace 3} (hσ : F.IsBasic 𝒟 σ) (hσ' : F.forms.IsExtDeriv 𝒟 σ σ')
    (hσ₁ : F.IsBasic 𝒟 σ₁) (hσ₁' : F.forms.IsExtDeriv 𝒟 σ₁ σ₁') {Ω : SectionForm L FormSpace 2}
    {Ω₁ : SectionForm R FormSpace 2} (h : ∀ {A a}, A ∈ 𝒟 → (∀ i, F.IsConnection (a i)) →
      σ A a = Ω.comap (X.leftSection FormSpace) A a ∧
        σ₁ A a = Ω₁.comap (X.swap.leftSection FormSpace) A a) :
    (P.problem.integral univ o.sgn (((σ + σ₁).wedge (σ + σ₁)).onPairs Unit) : ℝ) =
      W.integral (P := P) (x := x) (o.mono fun _ _ => trivial) (X.wedge (Ω.wedge Ω) fun _ =>
        AlternatingMap.constOfIsEmpty ℝ (R → FormSpace) (Fin 0) (1 : ℝ)) +
      2 * W.integral (P := P) (x := x) (o.mono fun _ _ => trivial) (X.wedge Ω Ω₁) +
      W.integral (P := P) (x := x) (o.mono fun _ _ => trivial) (X.wedge (fun _ =>
        AlternatingMap.constOfIsEmpty ℝ (L → FormSpace) (Fin 0) (1 : ℝ)) (Ω₁.wedge Ω₁)) := by
  set o₁ : (P.family Unit).Signs (W.withLimits x) := o.mono fun _ _ => trivial
  have h1 : W.integral o₁ (σ.wedge σ) =
      W.integral o₁ (X.wedge (Ω.wedge Ω) fun _ =>
        AlternatingMap.constOfIsEmpty ℝ (R → FormSpace) (Fin 0) (1 : ℝ)) := by
    refine Ends.integral_congr fun {A a} hA ha => ?_
    refine (SectionForm.wedge_congr (S := {a | F.IsConnection a}) (fun a ha => (h (h𝒟 A hA) ha).1)
      (fun a ha => (h (h𝒟 A hA) ha).1) ha).trans ?_
    have h2 : X.wedge (Ω.wedge Ω) (fun _ =>
        AlternatingMap.constOfIsEmpty ℝ (R → FormSpace) (Fin 0) (1 : ℝ)) A a =
          Ω.wedge Ω (X.leftSection FormSpace A) fun i => X.leftSection FormSpace (a i) :=
      (SectionForm.wedge_apply_of_eq_zero fun _ _ m => m.elim0).trans (mul_one _)
    rw [h2, SectionForm.wedge_apply, SectionForm.wedge_apply]
    rfl
  have h2 : W.integral o₁ (σ.wedge σ₁) =
      W.integral o₁ (X.wedge Ω Ω₁) :=
    Ends.integral_congr fun {A a} hA ha => SectionForm.wedge_congr
      (S := {a | F.IsConnection a}) (fun a ha => (h (h𝒟 A hA) ha).1)
      (fun a ha => (h (h𝒟 A hA) ha).2) ha
  have h3 : W.integral o₁ (σ₁.wedge σ₁) =
      W.integral o₁ (X.wedge (fun _ =>
        AlternatingMap.constOfIsEmpty ℝ (L → FormSpace) (Fin 0) (1 : ℝ)) (Ω₁.wedge Ω₁)) := by
    refine Ends.integral_congr (k := 2 + 2) fun {A a} hA ha => ?_
    refine (SectionForm.wedge_congr (S := {a | F.IsConnection a}) (fun a ha => (h (h𝒟 A hA) ha).2)
      (fun a ha => (h (h𝒟 A hA) ha).2) ha).trans ?_
    have h2 : a ∘ Fin.natAdd 0 = a := funext fun i => congrArg a (Fin.ext (zero_add _))
    refine Eq.trans ?_ (SectionForm.one_wedge_apply ((Ω₁.wedge Ω₁).comap
      (X.swap.leftSection FormSpace)) A a).symm
    have h3 : (Ω₁.wedge Ω₁).comap (X.swap.leftSection FormSpace) A a = Ω₁.wedge Ω₁
      (X.swap.leftSection FormSpace A) fun i => X.swap.leftSection FormSpace (a i) := rfl
    rw [h2, h3, SectionForm.wedge_apply, SectionForm.wedge_apply]
    rfl
  have h4 := W.integral_eq_and_integrable hP hp ho h𝒟 x hreg (hσ.wedge hσ) (hσ'.leibniz hσ')
  have h5 := W.integral_eq_and_integrable hP hp ho h𝒟 x hreg (hσ.wedge hσ₁) (hσ'.leibniz hσ₁')
  have h6 := W.integral_eq_and_integrable hP hp ho h𝒟 x hreg (hσ₁.wedge hσ₁) (hσ₁'.leibniz hσ₁')
  have h7 : P.problem.integral univ o.sgn (((σ + σ₁).wedge (σ + σ₁)).onPairs Unit) =
      P.problem.integral univ o.sgn ((σ.wedge σ).onPairs Unit) +
        P.problem.integral univ o.sgn ((σ.wedge σ₁).onPairs Unit) +
        (P.problem.integral univ o.sgn ((σ.wedge σ₁).onPairs Unit) +
          P.problem.integral univ o.sgn ((σ₁.wedge σ₁).onPairs Unit)) := by
    rw [SectionForm.add_wedge_add]
    refine (integral_congr_ae (ae_of_all _ fun _ => (mul_add _ _ _).trans
      (congrArg₂ (· + ·) (mul_add _ _ _) (mul_add _ _ _)))).trans
        ((integral_add (h4.2.add h5.2) (h5.2.add h6.2)).trans
          (congrArg₂ (· + ·) (integral_add h4.2 h5.2) (integral_add h5.2 h6.2)))
  rw [h7, ← h1, ← h2, ← h3, h4.1, h5.1, h6.1]
  push_cast
  ring

end Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {E₁ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁]
  [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [I₁.Boundaryless] {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L] [IsManifold I₁ ∞ L]
  [SigmaCompactSpace L] [MeasurableSpace L] [BorelSpace L] {E₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*}
  [TopologicalSpace R] [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] [SigmaCompactSpace R]
  [MeasurableSpace R] [BorelSpace R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' ν : Type*}
  [Finite η] [IsEmpty κ] [IsEmpty κ'] [IsEmpty ν] {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {N₀ : ν → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ} {ε₀ : ν → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {P : Perturbation F}
  {o : (P.family Unit).Signs univ}

/-- **Two copies of a surface which crosses a long neck.**  The first integral on the right belongs
to the part in the middle of the neck, the others to the parts up to the time `D` from both
sides. -/
theorem LongNeck.IsJointField.integral_eq (hP : P.IsSmoothTerm)
    (hp : (P.family Unit).IsProperAt ()) (ho : o.IsInvariant)
    (hreg : ∀ A, F.IsSolution P.toFun A → P.IsRegularPoint 4 A) {X : LongNeck T' s T'' s' T r}
    (hX : X.JoinsEnds F W' W'') {κ₀ : M → ℝ} {κ₁ : L → ℝ} {κ₂ : R → ℝ} (hT : T.HasPlaneFactor κ₀)
    (hT' : T'.HasPlaneFactor κ₁) (hT'' : T''.HasPlaneFactor κ₂) {a b : ℝ}
    {θ' : W'.SliceFields a b} {θ'' : W''.SliceFields a b}
    {θ : F.ConnectionField (X.sliceIrreducibles F W' a) univ} (h : X.IsJointField θ' θ'' θ)
    (hA : ∀ A, F.IsSolution P.toFun A → A ∈ X.sliceIrreducibles F W' a) (W : F.Ends N₀ ε₀)
    (x : ∀ k, (N₀ k).CriticalClass)
    (ha : 3 < a) (har : a + 1 ≤ r) {D : ℝ} (hD : 0 ≤ D) (hbD : b ≤ D + 5) (hDr : D + 2 ≤ r)
    (c : ℝ) :
    (P.problem.integral univ o.sgn
      (((F.surfaceForm fun _ => surfaceBivector c).wedge (F.surfaceForm fun _ =>
        surfaceBivector c)).onPairs Unit) : ℂ) =
      (P.problem.integral univ o.sgn
        (((θ.surfaceForm fun _ => surfaceBivector c).wedge (θ.surfaceForm fun _ =>
          surfaceBivector c) - (θ.surfaceForm fun x => surfaceBivector (c * X.sideCut D x)).wedge
            (θ.surfaceForm fun x => surfaceBivector (c * X.sideCut D x))).onPairs Unit) : ℝ) +
      (W.integral (P := P) (x := x) (o.mono fun _ _ => trivial) (X.wedge
          ((θ'.surfaceForm (fun x => surfaceBivector (c * halfCut (s x - D))) hbD).wedge
            (θ'.surfaceForm (fun x => surfaceBivector (c * halfCut (s x - D))) hbD)) fun _ =>
              AlternatingMap.constOfIsEmpty ℝ (R → FormSpace) (Fin 0) (1 : ℝ)) +
        2 * W.integral (P := P) (x := x) (o.mono fun _ _ => trivial) (X.wedge
          (θ'.surfaceForm (fun x => surfaceBivector (c * halfCut (s x - D))) hbD)
          (θ''.surfaceForm (fun x => surfaceBivector (c * halfCut (s' x - D))) hbD)) +
        W.integral (P := P) (x := x) (o.mono fun _ _ => trivial) (X.wedge (fun _ =>
          AlternatingMap.constOfIsEmpty ℝ (L → FormSpace) (Fin 0) (1 : ℝ))
            ((θ''.surfaceForm (fun x => surfaceBivector (c * halfCut (s' x - D))) hbD).wedge
              (θ''.surfaceForm (fun x => surfaceBivector (c * halfCut (s' x - D))) hbD)))) := by
  have h𝒟 (A) (hA : A ∈ X.sliceIrreducibles F W' a) (u) (hu : u ∈ F.gaugeGroup) :=
    hX.gaugeTransform_mem_sliceIrreducibles ha hA hu
  have hb (β : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ) :
      F.IsBasic (X.sliceIrreducibles F W' a) (θ.surfaceForm β) :=
    ConnectionField.isBasic_surfaceForm isOpen_univ (subset_univ _) h𝒟
  have hβ := hT.isClosedBivector c
  have h1 := θ.isExtDeriv_surfaceForm_of_isClosedBivector isOpen_univ (subset_univ _) hβ
  have h2 := W.integral_eq_and_integrable hP hp ho hA x hreg ((hb _).wedge (hb _)) (h1.wedge h1)
  have h3 (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) := θ.isExtDeriv_surfaceForm isOpen_univ
    (subset_univ _) (hT.isBivector_halfCut hf isCompact_univ isClosed_univ (D := D)
      (fun _ _ => mem_univ _) c)
  have h4 := h3 (fun x => r + X.time x) (contMDiff_const.add X.isNeckTime.contMDiff)
  have h5 := h3 (fun x => r + X.swap.time x) (contMDiff_const.add X.swap.isNeckTime.contMDiff)
  have h6 : (θ.surfaceForm fun x => surfaceBivector (c * X.sideCut D x)) =
      (θ.surfaceForm fun x => surfaceBivector (c * halfCut (r + X.time x - D))) +
        θ.surfaceForm fun x => surfaceBivector (c * halfCut (r + X.swap.time x - D)) := by
    rw [← θ.surfaceForm_add]
    refine congrArg _ (funext fun x => ?_)
    ext i j
    simp [sideCut, mul_add, add_mul]
  have h7 := X.integral_wedge_add hP hp ho hA hreg W x (hb _) h4 (hb _) h5 fun hA' ha' =>
    h.surfaceForm_eq hX hT hT' hT'' ha har hD hbD hDr hA' ha' c
  have h8 := W.integral_eq_and_integrable hP hp ho hA x hreg
    (((hb _).add (hb _)).wedge ((hb _).add (hb _))) ((h4.add h5).leibniz (h4.add h5))
  rw [← h7, h6, ← θ.integral_wedge_surfaceForm hP hp ho hA hreg W x h𝒟 hβ, h2.1,
    ← Complex.ofReal_add]
  refine congrArg _ (eq_add_of_sub_eq ((integral_sub h2.2 h8.2).symm.trans
    (integral_congr_ae (ae_of_all _ fun _ => (mul_sub _ _ _).symm))))

end FurtherProofs.InstantonKnot
