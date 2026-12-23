/-
The numbers of a point and of a surface on closed four-manifolds with longer and longer necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.OperatorMatrices
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ClosedForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.EndIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.IrreducibleNecks
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.RegularNecks
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ProperIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ClosedSums

/-!
# Numbers of closed manifolds with long necks

A closed four-manifold consists of two halves with long necks between them.  The limits of the
numbers of a point and of two surfaces are sums over the limits on the necks.  Their terms are
numbers of solutions on the halves, on which the matrices of the point and of the surface act.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.IsNeckSurface`: surfaces which are homologous to one in a
  neck.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_tendsto_numbers`
-/

open scoped Manifold ContDiff Quaternion Real Topology
open Set Filter Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Sums of products with signs, if the factors have limits. -/
private theorem tendsto_sub_finsum {ι U : Type*} {l : Filter ι} [Finite U] {f : ι → ℂ}
    {χ : ι → U → ℤ} (hχ : ∀ i u, |χ i u| ≤ 1) {a b : ℝ → U → ℂ} {A B : U → ℂ} (c : ℂ)
    (ha : ∀ u, Tendsto (fun t => a t u) atTop (𝓝 (A u)))
    (hb : ∀ u, Tendsto (fun t => b t u) atTop (𝓝 (B u)))
    (h : ∀ᶠ t in atTop, Tendsto (fun i => f i - c * ∑ᶠ u, χ i u * (a t u * b t u)) l (𝓝 0)) :
    Tendsto (fun i => f i - c * ∑ᶠ u, χ i u * (A u * B u)) l (𝓝 0) := by
  have := Fintype.ofFinite U
  simp only [finsum_eq_sum_of_fintype] at h ⊢
  have h1 : Tendsto (fun t => ‖c‖ * ∑ u, ‖a t u * b t u - A u * B u‖) atTop (𝓝 0) := by
    have h2 := (tendsto_finsetSum Finset.univ fun u _ =>
      (((ha u).mul (hb u)).sub_const (A u * B u)).norm).const_mul ‖c‖
    simpa using h2
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  obtain ⟨t, ht, ht'⟩ := ((h1.eventually_lt_const (half_pos hδ)).and h).exists
  filter_upwards [Metric.tendsto_nhds.1 ht' _ (half_pos hδ)] with i hi
  rw [dist_zero_right] at hi ⊢
  have h2 : f i - c * ∑ u, χ i u * (A u * B u) = (f i - c * ∑ u, χ i u * (a t u * b t u)) +
      c * ∑ u, χ i u * (a t u * b t u - A u * B u) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have h3 : ‖c * ∑ u, χ i u * (a t u * b t u - A u * B u)‖ ≤
      ‖c‖ * ∑ u, ‖a t u * b t u - A u * B u‖ := by
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_))
      (norm_nonneg c)
    rw [norm_mul, Complex.norm_intCast]
    exact mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast hχ i u)
  rw [h2]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- The limits of numbers with signs. -/
private theorem tendsto_units_mul {ι U : Type*} [Finite U] {l : Filter ι} {p : ι → ℝ}
    {σ z c : ℂ} (hz : z ≠ 0) {χ : ι → ℤˣ} {τ : U → ℤˣ} {a b a' b' : U → ℂ}
    (hab : ∀ u, a u * b u = z * (a' u * b' u))
    (h : Tendsto (fun i => σ * (z * p i) -
      c * ∑ᶠ u, ((χ i * τ u : ℤˣ) : ℤ) * (a u * b u)) l (𝓝 0)) :
    Tendsto (fun i => (χ i : ℤ) * σ * p i) l (𝓝 (c * ∑ᶠ u, (τ u : ℤ) * (a' u * b' u))) := by
  have := Fintype.ofFinite U
  simp only [finsum_eq_sum_of_fintype, hab] at h ⊢
  refine tendsto_sub_nhds_zero_iff.1 (tendsto_zero_iff_norm_tendsto_zero.2 ?_)
  have h1 := (h.const_mul z⁻¹).norm
  rw [mul_zero, norm_zero] at h1
  refine h1.congr fun i => ?_
  have h2 : ((χ i : ℤ) : ℂ) * (χ i : ℤ) = 1 := by exact_mod_cast Int.units_coe_mul_self (χ i)
  have h3 : ‖((χ i : ℤ) : ℂ)‖ = 1 := by rcases Int.units_eq_one_or (χ i) with h | h <;> simp [h]
  have h4 : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
  rw [← one_mul ‖_‖, ← h3, ← norm_mul]
  congr 1
  simp only [Units.val_mul, Int.cast_mul, mul_sub, Finset.mul_sum]
  refine congrArg₂ (· - ·) ?_ (Finset.sum_congr rfl fun u _ => ?_)
  · linear_combination ((χ i : ℤ) : ℂ) * σ * p i * h4
  · linear_combination (c * (τ u : ℤ) * a' u * b' u) * ((χ i : ℤ) : ℂ) ^ 2 * h4 +
      (c * (τ u : ℤ) * a' u * b' u) * h2

/-- Matrices act linearly. -/
private theorem act_mul_matrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)
    (r : κ → ℕ) (d : ∀ e, (N e).CriticalClass → ZMod 2) (e : κ) (c : ℂ)
    (A : (N e).CriticalClass → (N e).CriticalClass → ℂ) (φ : (∀ e, (N e).CriticalClass) → ℂ)
    (x : ∀ e, (N e).CriticalClass) :
    W.act r d e (fun s t => c * A s t) φ x = c * W.act r d e A φ x := by
  refine Eq.trans (finsum_congr fun s => ?_) (smul_finsum c _).symm
  rw [← mul_ite, mul_left_comm, mul_assoc]
  rfl

open QuaternionBundle

namespace LongNeck

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The surface dual to `β` is homologous to the surface dual to `β₀` in the slices of a neck, which
are at least `a` away from the ends of the neck. -/
structure IsNeckSurface (X : LongNeck T' s T'' s' T r)
    (W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)) (a : ℝ) {k : η}
    (β₀ : (K k).Slice → PiLp 2 fun _ : Fin 3 => PiLp 2 fun _ : Fin 3 => ℝ)
    (β : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ) : Prop where
  isClosedBivector : IsClosedBivector T β
  exists_isTrivector : ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
    tsupport ρ ⊆ Ioo a (2 * r + 6 - a) ∧ ∫ t, ρ t = 1 ∧
    ∃ ζ : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ,
      IsTrivector T ζ ∧ ∀ c, (MetricBundle.trivial T ℝ).forms.forms.IsSmooth c →
        ∫ t, ρ t * ∫ y, ∑ i, ∑ m, β₀ y i m * c (X.left ((W'.endAt (.inl k)).map (t, y)))
            i.succ m.succ ∂(K k).frame.volume =
          ∫ x, ∑ i, ∑ m, β x i m * c x i m ∂T.volume + ∫ x, ∑ i, ∑ m,
            (MetricBundle.trivial T ℝ).forms.forms.divergence ζ x i m * c x i m ∂T.volume

variable {k : η} {β₀ : (K k).Slice → PiLp 2 fun _ : Fin 3 => PiLp 2 fun _ : Fin 3 => ℝ}
  {β : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ} {X : LongNeck T' s T'' s' T r}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}

variable [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M] [J.Boundaryless]
  [ConnectedSpace (K k).Slice] [IsEmpty κ] [IsEmpty κ'] {P : Perturbation F} {p q : ℝ}

/-- **The numbers of a point and of two surfaces** as integrals of products of forms on the
halves. -/
private theorem JoinsEnds.exists_integral_eq (hX : X.JoinsEnds F W' W'')
    (W : F.Ends (Sum.elim N N') (Sum.elim ε ε')) (x : ∀ k, (Sum.elim N N' k).CriticalClass)
    (h : P.HasNumbers β p q) (hP : P.IsSmoothTerm) (hp : (P.family Unit).IsProperAt ()) :
    ∃ o : (P.family Unit).Signs univ, o.IsInvariant ∧ ∀ a > 3, a ≤ r + 2 →
      (∀ A, F.IsSolution P.toFun A → A ∈ X.sliceIrreducibles F W' a) → ∀ t ∈ Ioo a (r + 4),
      (let Ω := X.wedge ((K k).pointForm.comap (sliceForm (W'.endAt (.inl k)).map t)) fun _ =>
          AlternatingMap.constOfIsEmpty ℝ (R → FormSpace) (Fin 0) (1 : ℝ);
        W.IsIntegrable (P := P) (x := x) (o.mono fun _ _ => trivial) Ω ∧
          W.integral (P := P) (x := x) (o.mono fun _ _ => trivial) Ω = -(2 * π ^ 2) * p) ∧
      (X.IsNeckSurface W' a β₀ β → IsClosedBivector (K k).frame β₀ →
        let Ω := X.wedge (((K k).bundle.surfaceForm β₀).comap (sliceForm (W'.endAt (.inl k)).map t))
          (((K k).bundle.surfaceForm β₀).comap (sliceForm (W''.endAt (.inl k)).map (-t)));
        W.IsIntegrable (P := P) (x := x) (o.mono fun _ _ => trivial) Ω ∧
          W.integral (P := P) (x := x) (o.mono fun _ _ => trivial) Ω = (4 * π ^ 2) ^ 2 * q) := by
  obtain ⟨h1, o, ho, hop, hoq⟩ := h
  refine ⟨o, ho, fun a ha har hA t ht => ⟨⟨?_, ?_⟩, fun hβ hβ₀ => ⟨?_, ?_⟩⟩⟩
  · have h2 := (isExtDeriv_pointClassForm (F := (K k).bundle)).const_smul
      ((K k).frame.volume.real univ)⁻¹
    rw [smul_zero] at h2
    exact hX.isIntegrable_slice_wedge_one k W x hP (fun _ => h1) hp ho hA ha h2
      (isBasic_pointClassForm.const_smul _) ⟨ht.1.le, by linarith [ht.2]⟩ ht.2.le
  · refine (hX.integral_wedge_pointForm k W x hP (fun _ => h1) hp ho hA ha
      ⟨ht.1.le, by linarith [ht.2]⟩ ht.2.le).trans ?_
    have hv : T.volume.real univ ≠ 0 := (ENNReal.toReal_pos
      (isOpen_univ.measure_pos _ univ_nonempty).ne' (measure_ne_top _ _)).ne'
    rw [eq_div_of_mul_eq hv hop.symm]
    push_cast
    field_simp
  · exact hX.isIntegrable_wedge_slice k W x hP (fun _ => h1) hp ho hA ha rfl
      (isExtDeriv_surfaceForm hβ₀) (isBasic_surfaceForm hβ₀) (isExtDeriv_surfaceForm hβ₀)
        (isBasic_surfaceForm hβ₀) ht ht har
  · obtain ⟨hβ, ρ, hρ, hρ', hρa, hρ1, ζ, hζ, hβζ⟩ := hβ
    refine (hX.integral_wedge_surfaceForm k W x hP (fun _ => h1) hp ho hA ha hρ hρ' hρa hρ1 hβ hβ₀
      hζ hβζ ht ht har).trans ?_
    rw [← hoq]
    push_cast
    field_simp

end Closed

end LongNeck

section End

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {P : Perturbation F}

/-- **The integral of a form on a slice** far out on an end. -/
private theorem tendsto_integral_comap {l : ℕ} (hl : l ≤ 7) (hW : W.IsRegularUpTo P l)
    (hP : P.IsSmoothTerm) (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) {r : κ → ℕ}
    {d : ∀ e, (N e).CriticalClass → ZMod 2} {o₀ : ∀ e, (N e).Signs}
    {o : ∀ x, (P.family Unit).Signs (W.withLimits x)}
    (ho : W.IsCoherent r d o₀ (P.family Unit) o) {e : κ} (hN : (N e).perturbation.IsSmoothTerm)
    (ho₀ : ∀ x, (o₀ e x).IsInvariant) {Ψ : SectionForm (N e).Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) l}
    (hΨ : (N e).bundle.forms.IsExtDeriv (N e).bundle.irreducibles Ψ 0)
    (hΨb : (N e).bundle.IsBasic (N e).bundle.irreducibles Ψ) (x : ∀ e, (N e).CriticalClass) :
    Tendsto (fun t : ℝ => W.integral (o x) (Ψ.comap
      (QuaternionBundle.sliceForm (W.endAt e).map (ε e * t)))) atTop
        (𝓝 (W.act r d e (SliceDatum.integral (o₀ e) Ψ) (fun y => W.integral (o y) fun _ =>
          AlternatingMap.constOfIsEmpty ℝ (M → FormSpace) (Fin 0) (1 : ℝ)) x)) := by
  have h1 := ho.tendsto_integral_wedge (i := 0) (isIntegrand_one _) hΨ hΨb
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ hP hN ho₀ hM hE hE' x (by rwa [zero_add])
      ((zero_add l).trans_le hl)
  have h2 : (coordinateSign (0 + l) : ℂ) * coordinateSign 0 * coordinateSign l = 1 := by
    rw [zero_add, coordinateSign_zero, Int.cast_one, mul_one]
    exact_mod_cast coordinateSign_mul_self l
  rw [h2, zero_mul, pow_zero, ite_self, one_mul, one_mul] at h1
  exact h1.congr fun t => W.integral_one_wedge (o x) _

end End

section Limits

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [I₁.Boundaryless]
  [SigmaCompactSpace L] [T2Space L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [I₂.Boundaryless]
  [SigmaCompactSpace R] [T2Space R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ}
  {s' : R → ℝ} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {ι : Type*} {l : Filter ι}
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  [I.Boundaryless] [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} {η κ κ' : Type*} [Finite η] [IsEmpty κ] [IsEmpty κ']
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {P' : Perturbation F'}
  {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)}

namespace LongNeck

/-- **The numbers of a point and of two surfaces** on closed manifolds with longer and longer
necks. -/
theorem IsStretching.exists_tendsto_numbers [l.IsCountablyGenerated]
    (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
      (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y) (hE : finrank ℝ E = 4)
    (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4) (hE' : finrank ℝ E' = 3)
    (hP' : W'.IsRegularUpTo P' 4) (hP'' : W''.IsRegularUpTo P'' 4) (hs' : P'.IsSmoothTerm)
    (hs'' : P''.IsSmoothTerm)
    (hM : ∀ i, ∃ A, (F i).IsConnection A ∧ (P i).problem.HasDimension ((), A) 4)
    {r₁ r₂} {d₁ : ∀ e, (Sum.elim K N e).CriticalClass → ZMod 2}
    {d₂ : ∀ e, (Sum.elim K N' e).CriticalClass → ZMod 2} {o₁ : ∀ e, (Sum.elim K N e).Signs}
    {o₂ : ∀ e, (Sum.elim K N' e).Signs} {o' : ∀ x, (P'.family Unit).Signs (W'.withLimits x)}
    {o'' : ∀ x, (P''.family Unit).Signs (W''.withLimits x)}
    (ho' : W'.IsCoherent r₁ d₁ o₁ (P'.family Unit) o')
    (ho'' : W''.IsCoherent r₂ d₂ o₂ (P''.family Unit) o'')
    (hK : ∀ k, (K k).perturbation.IsSmoothTerm) (ho₁ : ∀ e x, (o₁ e x).IsInvariant)
    (ho₂ : ∀ e x, (o₂ e x).IsInvariant)
    {x : ∀ k, (N k).CriticalClass} {y : ∀ k, (N' k).CriticalClass}
    {𝒯 : Set ((∀ k, (K k).CriticalClass) → ℤˣ)}
    (hU : ∀ o : ∀ i, ((P i).family Unit).Signs univ, (∀ i, (o i).IsInvariant) →
      ∃ χ : ι → ℤˣ, ∃ τ ∈ 𝒯, ∀ (B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B})
      (B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}), (∀ k, B (.inl k) = B' (.inl k)) →
      (∀ k, (⟦B (.inr k)⟧ : (N k).CriticalClass) = x k) →
      (∀ k, (⟦B' (.inr k)⟧ : (N' k).CriticalClass) = y k) →
        Orientation.IsGlued l (fun i => (X i).pieces (ImaginaryForm 4)
          (h.isGluedProblem i).left.isIdentification_imaginaryForms
          (h.isGluedProblem i).right.isIdentification_imaginaryForms)
          (fun i _ _ => (χ i * τ fun k => ⟦B (.inl k)⟧ : ℤˣ))
          (fun i => (W i).nearSigns (fun _ => (o i).mono fun _ _ => trivial) univ
            (outerLimits B B'))
          (W'.nearSigns o' univ B) (W''.nearSigns o'' univ B'))
    {p q : ι → ℝ} {β : ∀ i, M i → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ}
    (hP : ∀ i, (P i).IsSmoothTerm) (hPp : ∀ i, ((P i).family Unit).IsProperAt ())
    (hPc : ∀ i, ((P i).family Unit).IsCylindrical (W i))
    (hpq : ∀ i, (P i).HasNumbers (β i) (p i) (q i)) (k : η)
    {β₀ : (K k).Slice → PiLp 2 fun _ : Fin 3 => PiLp 2 fun _ : Fin 3 => ℝ}
    (hβ₀ : IsClosedBivector (K k).frame β₀)
    (hβ : ∀ a, ∀ᶠ i in l, (X i).IsNeckSurface W' a β₀ (β i)) :
    ∃ χ : ι → ℤˣ, ∃ τ ∈ 𝒯,
      Tendsto (fun i => ((χ i : ℤ) * p i : ℂ)) l (𝓝 (Nat.card ((η → ℤˣ) ⧸ W'.neckSigns W'') *
        ∑ᶠ u : ∀ k, (K k).CriticalClass, (τ u : ℤ) *
          (W'.act r₁ d₁ (.inl k) (fun s t => pointFactor *
            SliceDatum.integral (N := K k) (o₁ (.inl k)) (K k).pointForm s t)
              (fun y => W'.integral (o' y) fun _ =>
                AlternatingMap.constOfIsEmpty ℝ (L → FormSpace) (Fin 0) (1 : ℝ)) (allLimits u x) *
            W''.integral (o'' (allLimits u y)) fun _ =>
                AlternatingMap.constOfIsEmpty ℝ (R → FormSpace) (Fin 0) (1 : ℝ)))) ∧
      Tendsto (fun i => ((χ i : ℤ) * q i : ℂ)) l (𝓝 (Nat.card ((η → ℤˣ) ⧸ W'.neckSigns W'') *
        ∑ᶠ u : ∀ k, (K k).CriticalClass, (τ u : ℤ) *
          (W'.act r₁ d₁ (.inl k) (fun s t => surfaceFactor *
            SliceDatum.integral (N := K k) (o₁ (.inl k)) ((K k).bundle.surfaceForm β₀) s t)
              (fun y => W'.integral (o' y) fun _ =>
                AlternatingMap.constOfIsEmpty ℝ (L → FormSpace) (Fin 0) (1 : ℝ)) (allLimits u x) *
          W''.act r₂ d₂ (.inl k) (fun s t => surfaceFactor *
            SliceDatum.integral (N := K k) (o₂ (.inl k)) ((K k).bundle.surfaceForm β₀) s t)
              (fun y => W''.integral (o'' y) fun _ =>
                AlternatingMap.constOfIsEmpty ℝ (R → FormSpace) (Fin 0) (1 : ℝ))
                  (allLimits u y)))) := by
  have hKc : ConnectedSpace (K k).Slice := (hP'.isMorse (.inl k)).connectedSpace
  have : ∀ k, Finite (K k).CriticalClass := fun k => (hP'.isMorse (.inl k)).finite
  have hb := isBasic_surfaceForm (F := (K k).bundle) hβ₀
  have hb' := (isBasic_pointClassForm (F := (K k).bundle)).const_smul
    ((K k).frame.volume.real univ)⁻¹
  have he := isExtDeriv_surfaceForm (F := (K k).bundle) hβ₀
  have he' := (isExtDeriv_pointClassForm (F := (K k).bundle)).const_smul
    ((K k).frame.volume.real univ)⁻¹
  rw [smul_zero] at he'
  have hz (n : ℕ) : (K k).bundle.IsBasic (K k).bundle.irreducibles
    (0 : SectionForm (K k).Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) n) :=
      ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  obtain ⟨a₀, ha₀⟩ := h.eventually_mem_sliceIrreducibles hL hR hE hE₁ hE₂ hE' (d := 4) (by norm_num)
    hP' hP''
  obtain ⟨R', hR'⟩ := hP'.exists_isNeighbourhood
  obtain ⟨R'', hR''⟩ := hP''.exists_isNeighbourhood
  choose o ho hi using fun i => (h.joinsEnds i).exists_integral_eq (β₀ := β₀) (W i) (allLimits x y)
    (hpq i) (hP i) (hPp i)
  obtain ⟨χ, τ, hτ𝒯, hχ⟩ := hU o ho
  have hreg := h.eventually_isRegularUpTo hL hR hE hE₁ hE₂ hE' hP' hP'' (by norm_num) (by norm_num)
    hPc
  -- the numbers are integrals
  have hi' (t : ℝ) (ht : max a₀ 3 + 1 < t) : ∀ᶠ i in l,
      (let Ω := (X i).wedge ((K k).pointForm.comap (sliceForm (W'.endAt (.inl k)).map (1 * t)))
          fun _ => AlternatingMap.constOfIsEmpty ℝ (R → FormSpace) (Fin 0) (1 : ℝ);
        (W i).IsIntegrable (P := P i) (x := allLimits x y) ((o i).mono fun _ _ => trivial) Ω ∧
          (W i).integral (P := P i) (x := allLimits x y) ((o i).mono fun _ _ => trivial) Ω =
            -(2 * π ^ 2) * p i) ∧
      (let Ω := (X i).wedge
          (((K k).bundle.surfaceForm β₀).comap (sliceForm (W'.endAt (.inl k)).map (1 * t)))
          (((K k).bundle.surfaceForm β₀).comap (sliceForm (W''.endAt (.inl k)).map (-1 * t)));
        (W i).IsIntegrable (P := P i) (x := allLimits x y) ((o i).mono fun _ _ => trivial) Ω ∧
          (W i).integral (P := P i) (x := allLimits x y) ((o i).mono fun _ _ => trivial) Ω =
            (4 * π ^ 2) ^ 2 * q i) := by
    have ha : max a₀ 3 < t - 1 := by linarith
    filter_upwards [ha₀ (t - 1) ((le_max_left _ _).trans_lt ha), hβ (t - 1),
      h.tendsto.eventually_gt_atTop t] with i h1 h2 h3
    have h4 := hi i (t - 1) ((le_max_right _ _).trans_lt ha) (by linarith) (fun A hA =>
      h1 (allLimits x y) A <| ((W i).solutions_ofDimension_eq (k := 4)
        (fun A hA => (hpq i).isRegularPoint hA) (allLimits x y)).ge
          ⟨Perturbation.isSolution_problem_iff.2 hA, trivial⟩) t ⟨by linarith, by linarith⟩
    rw [one_mul, neg_one_mul]
    exact ⟨h4.1, h4.2 h2 hβ₀⟩
  -- the forms on the halves can be integrated
  have hint' {m : ℕ} {Ψ : SectionForm (K k).Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) m}
      (hΨ : (K k).bundle.forms.IsExtDeriv (K k).bundle.irreducibles Ψ 0)
      (hΨb : (K k).bundle.IsBasic (K k).bundle.irreducibles Ψ) {t : ℝ} (ht : max R' 0 < t) :
      F'.IsIntegrand (W'.solutions P') (Ψ.comap (sliceForm (W'.endAt (.inl k)).map (1 * t)))
        ((0 : SectionForm (K k).Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (m + 1)).comap
          (sliceForm (W'.endAt (.inl k)).map (1 * t))) :=
    Ends.isIntegrand_comap_slice (W := W') (k := .inl k) ((le_max_right _ _).trans_lt ht)
      (hR' {t} isCompact_singleton (singleton_subset_iff.2 ((le_max_left _ _).trans_lt ht)))
        hΨ hΨb (hz _)
  have hint'' {m : ℕ} {Ψ : SectionForm (K k).Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) m}
      (hΨ : (K k).bundle.forms.IsExtDeriv (K k).bundle.irreducibles Ψ 0)
      (hΨb : (K k).bundle.IsBasic (K k).bundle.irreducibles Ψ) {t : ℝ} (ht : max R'' 0 < t) :
      F''.IsIntegrand (W''.solutions P'') (Ψ.comap (sliceForm (W''.endAt (.inl k)).map (-1 * t)))
        ((0 : SectionForm (K k).Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (m + 1)).comap
          (sliceForm (W''.endAt (.inl k)).map (-1 * t))) :=
    Ends.isIntegrand_comap_slice (W := W'') (k := .inl k) ((le_max_right _ _).trans_lt ht)
      (hR'' {t} isCompact_singleton (singleton_subset_iff.2 ((le_max_left _ _).trans_lt ht)))
        hΨ hΨb (hz _)
  -- their limits
  have hlim' {m : ℕ} (hm : m ≤ 4) {Ψ : SectionForm (K k).Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) m}
      (hΨ : (K k).bundle.forms.IsExtDeriv (K k).bundle.irreducibles Ψ 0)
      (hΨb : (K k).bundle.IsBasic (K k).bundle.irreducibles Ψ) (u : ∀ k, (K k).CriticalClass) :=
    (tendsto_integral_comap (hm.trans (by norm_num)) (hP'.of_le (by exact_mod_cast hm)) hs' hE₁ hE'
      hL ho' (e := .inl k) (hK k) (ho₁ (.inl k)) hΨ hΨb (allLimits u x)).const_mul
        (coordinateSign m : ℂ)
  have hlim'' {m : ℕ} (hm : m ≤ 4) {Ψ : SectionForm (K k).Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) m}
      (hΨ : (K k).bundle.forms.IsExtDeriv (K k).bundle.irreducibles Ψ 0)
      (hΨb : (K k).bundle.IsBasic (K k).bundle.irreducibles Ψ) (u : ∀ k, (K k).CriticalClass) :=
    (tendsto_integral_comap (hm.trans (by norm_num)) (hP''.of_le (by exact_mod_cast hm)) hs'' hE₂
      hE' hR ho'' (e := .inl k) (hK k) (ho₂ (.inl k)) hΨ hΨb (allLimits u y)).const_mul
        (coordinateSign m : ℂ)
  have hτ (i) (u : ∀ k, (K k).CriticalClass) : |((χ i * τ u : ℤˣ) : ℤ)| ≤ 1 := by
    rcases Int.units_eq_one_or (χ i * τ u) with h | h <;> simp [h]
  set C : ℂ := (Nat.card ((η → ℤˣ) ⧸ W'.neckSigns W'') : ℂ)
  have hp : Tendsto (fun i => coordinateSign 4 * (-(2 * π ^ 2) * p i) -
      C * ∑ᶠ u, ((χ i * τ u : ℤˣ) : ℤ) * (coordinateSign 4 * W'.act r₁ d₁ (.inl k)
        (SliceDatum.integral (N := K k) (o₁ (.inl k)) (K k).pointForm)
          (fun y => W'.integral (o' y) fun _ =>
            AlternatingMap.constOfIsEmpty ℝ (L → FormSpace) (Fin 0) (1 : ℝ)) (allLimits u x) *
        W''.integral (o'' (allLimits u y)) fun _ =>
          AlternatingMap.constOfIsEmpty ℝ (R → FormSpace) (Fin 0) (1 : ℝ))) l (𝓝 0) := by
    refine tendsto_sub_finsum hτ C (hlim' le_rfl he' hb') (fun _ => tendsto_const_nhds) ?_
    filter_upwards [eventually_gt_atTop (max (max a₀ 3 + 1) (max R' 0))] with t ht
    have ht' := max_lt_iff.1 ht
    have h1 := h.tendsto_integral_wedge_of_isEmpty (k := 4) (j := 0) hL hR hE hE₁ hE₂ hE'
      (by norm_num) hP' hP'' hreg hs' hs'' (hint' he' hb' ht'.2) (isIntegrand_one _)
      ho'.isInvariant ho''.isInvariant (o := fun i _ => (o i).mono fun _ _ => trivial) (x := x)
      (y := y) (fun i _ g z z' => ho i g ⟨z.1, trivial⟩ ⟨z'.1, trivial⟩)
      ((hi' t ht'.1).mono fun i hi => hi.1.1) (χ := fun i u => (χ i * τ u : ℤˣ))
      (fun i u => (χ i * τ u).isUnit) hχ (.of_forall hM)
    have h0 (z : ℂ) : coordinateSign 0 * z = z := by rw [coordinateSign_zero, Int.cast_one, one_mul]
    exact h1.congr' ((hi' t ht'.1).mono fun i hi => congrArg₂ (· - ·) (congrArg (_ * ·) hi.1.2)
      (congrArg (C * ·) (finsum_congr fun u => congrArg (fun z => _ * (_ * z)) (h0 _))))
  have hq : Tendsto (fun i => coordinateSign 4 * ((4 * π ^ 2) ^ 2 * q i) -
      C * ∑ᶠ u, ((χ i * τ u : ℤˣ) : ℤ) * (coordinateSign 2 * W'.act r₁ d₁ (.inl k)
        (SliceDatum.integral (N := K k) (o₁ (.inl k)) ((K k).bundle.surfaceForm β₀))
          (fun y => W'.integral (o' y) fun _ =>
            AlternatingMap.constOfIsEmpty ℝ (L → FormSpace) (Fin 0) (1 : ℝ)) (allLimits u x) *
        (coordinateSign 2 * W''.act r₂ d₂ (.inl k)
          (SliceDatum.integral (N := K k) (o₂ (.inl k)) ((K k).bundle.surfaceForm β₀))
            (fun y => W''.integral (o'' y) fun _ =>
              AlternatingMap.constOfIsEmpty ℝ (R → FormSpace) (Fin 0) (1 : ℝ))
                (allLimits u y)))) l (𝓝 0) := by
    refine tendsto_sub_finsum hτ C (hlim' (by norm_num) he hb) (hlim'' (by norm_num) he hb) ?_
    filter_upwards [eventually_gt_atTop (max (max a₀ 3 + 1) (max (max R' 0) (max R'' 0)))] with t ht
    have ht' := max_lt_iff.1 ht
    have ht'' := max_lt_iff.1 ht'.2
    have h1 := h.tendsto_integral_wedge_of_isEmpty (k := 2) (j := 2) hL hR hE hE₁ hE₂ hE'
      (by norm_num) hP' hP'' hreg hs' hs'' (hint' he hb ht''.1) (hint'' he hb ht''.2)
      ho'.isInvariant ho''.isInvariant (o := fun i _ => (o i).mono fun _ _ => trivial) (x := x)
      (y := y) (fun i _ g z z' => ho i g ⟨z.1, trivial⟩ ⟨z'.1, trivial⟩)
      ((hi' t ht'.1).mono fun i hi => hi.2.1) (χ := fun i u => (χ i * τ u : ℤˣ))
      (fun i u => (χ i * τ u).isUnit) hχ (.of_forall hM)
    exact h1.congr' ((hi' t ht'.1).mono fun i hi => congrArg (· - _) (congrArg (_ * ·) hi.2.2))
  let σ : ℤˣ := ⟨_, _, coordinateSign_mul_self 4, coordinateSign_mul_self 4⟩
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hσ (z : ℂ) (i : ι) : (((χ i * σ : ℤˣ) : ℤ) : ℂ) * z = (χ i : ℤ) * coordinateSign 4 * z := by
    rw [Units.val_mul, Int.cast_mul]
  refine ⟨fun i => χ i * σ, τ, hτ𝒯, ?_, ?_⟩
  · simp only [hσ]
    refine tendsto_units_mul (neg_ne_zero.2 (mul_ne_zero two_ne_zero (pow_ne_zero 2 hπ)))
      (fun u => ?_) hp
    refine Eq.trans ?_ (congrArg (fun z => _ * (z * _)) (act_mul_matrix W' r₁ d₁ (.inl k) _ _ _
      _)).symm
    rw [pointFactor]
    push_cast
    field_simp
  · simp only [hσ]
    refine tendsto_units_mul (pow_ne_zero 2 (mul_ne_zero (by norm_num) (pow_ne_zero 2 hπ)))
      (fun u => ?_) hq
    refine Eq.trans ?_ (congrArg₂ (fun z w => _ * (z * w)) (act_mul_matrix W' r₁ d₁ (.inl k) _ _ _
      _) (act_mul_matrix W'' r₂ d₂ (.inl k) _ _ _ _)).symm
    rw [surfaceFactor]
    push_cast
    field_simp

end LongNeck

end Limits

end FurtherProofs.InstantonKnot
