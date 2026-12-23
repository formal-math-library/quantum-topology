/-
The lines of the classes of flat connections, their frames and connection forms.
-/
import Canon.Lemmas.ChernSimons.LineOperations
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.Descent
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lines of classes of flat connections

The lines of gauge equivalent connections of `𝒜♭_*` are identified by the lifts of gauge
transformations, and a unit vector over a chosen representative makes them `ℂ`. A smooth family of
connections with a unit section of known transport gives a frame, and transports of any lifted
curve are parallel in it.

## Main definitions and results

* `ChernSimons.StarModuli.LineData`: what is used of transports and lifts.
* `ChernSimons.StarModuli.LineData.coeff`: the coefficient of a vector over its class.
* `ChernSimons.StarModuli.LineData.hasDerivAt_coeff_transport`,
  `ChernSimons.StarModuli.LineData.contDiffAt_coeff_transport`: transports are parallel and
  smooth.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace ChernSimons.StarModuli

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G} {n : ℕ} [TopologicalSpace (StarModuli D P)]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) (StarModuli D P)]
  [IsManifold (𝓡 n) ∞ (StarModuli D P)]

variable (D P) in
/-- The identifications `L` of the lines of gauge equivalent connections of `𝒜♭_*` by lifts of
gauge transformations, with what the descent uses of the transports. -/
structure LineData
    (L : ∀ A' A : flatStar D P, D.line (P.field A'.1).surface.orientation
        (P.field A'.1).connection →ₗ[ℂ] D.line (P.field A.1).surface.orientation
            (P.field A.1).connection) : Prop where
  isometry : ∀ A' A, StarModuli.mk D P A' = StarModuli.mk D P A → IsIsometry D (L A' A)
  refl : ∀ A, L A A = LinearMap.id
  trans : ∀ A'' A' A, StarModuli.mk D P A'' = StarModuli.mk D P A' →
    StarModuli.mk D P A' = StarModuli.mk D P A → (L A' A).comp (L A'' A') = L A'' A
  exists_transport : ∀ γ : ℝ → P.Connection, P.IsSmoothFamily γ → ∀ a b,
    ∃ T, IsTransport D P γ a b T ∧ IsIsometry D T
  transport_comp : ∀ γ : ℝ → P.Connection, P.IsSmoothFamily γ → ∀ a b c T T' T'',
    IsTransport D P γ a b T → IsTransport D P γ b c T' → IsTransport D P γ a c T'' →
      T'' = T'.comp T
  transport_reparam : ∀ γ : ℝ → P.Connection, P.IsSmoothFamily γ → ∀ r : ℝ → ℝ,
    ContDiff ℝ ∞ r → ∀ a b T T', IsTransport D P (fun t => γ (r t)) a b T →
      IsTransport D P γ (r a) (r b) T' → T = T'
  transport_lift : ∀ γ γ' : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) →
    P.IsSmoothFamily (fun t => (γ' t).1) →
    (∀ t, StarModuli.mk D P (γ' t) = StarModuli.mk D P (γ t)) → ∀ t₀, ∃ ε > (0 : ℝ),
      ∀ a ∈ Metric.ball t₀ ε, ∀ b ∈ Metric.ball t₀ ε, ∀ T T',
        IsTransport D P (fun t => (γ t).1) a b T → IsTransport D P (fun t => (γ' t).1) a b T' →
          T.comp (L (γ' a) (γ a)) = (L (γ' b) (γ b)).comp T'

variable {L : ∀ A' A : flatStar D P, D.line (P.field A'.1).surface.orientation
    (P.field A'.1).connection →ₗ[ℂ] D.line (P.field A.1).surface.orientation
        (P.field A.1).connection}

variable (D P) in
/-- The chosen representative of a class. -/
def ref (m : StarModuli D P) : flatStar D P := Quot.out m

omit [TopologicalSpace (StarModuli D P)]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) (StarModuli D P)]
  [IsManifold (𝓡 n) ∞ (StarModuli D P)] in
theorem mk_ref (m : StarModuli D P) : StarModuli.mk D P (ref D P m) = m :=
  Quot.out_eq m

/-- A chosen unit vector over the representative of a class. -/
def refVector (m : StarModuli D P) : D.line (P.field (ref D P m).1).surface.orientation (P.field
    (ref D P m).1).connection :=
  (exists_isUnitVector D (P.field (ref D P m).1)).choose

omit [TopologicalSpace (StarModuli D P)] in
theorem isUnitVector_refVector (m : StarModuli D P) : IsUnitVector D (refVector m) :=
  (exists_isUnitVector D (P.field (ref D P m).1)).choose_spec.1

/-- The coefficient with respect to the chosen unit vector. -/
def refCoeff (m : StarModuli D P) : D.line (P.field (ref D P m).1).surface.orientation (P.field
    (ref D P m).1).connection ≃ₗ[ℂ] ℂ :=
  (LinearEquiv.ofBijective ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (refVector m))
    ⟨fun c c' h => by
      obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D (P.field (ref D P m).1)
      have h' := congrArg (fun s : D.line (P.field (ref D P m).1).surface.orientation (P.field
          (ref D P m).1).connection => s.1 F y) h
      have h0 : (refVector m).1 F y ≠ 0 := fun e => by
        simpa [e] using isUnitVector_refVector m F y
      exact mul_right_cancel₀ h0 (show c * (refVector m).1 F y = c' * (refVector m).1 F y from h'),
    fun s => ((exists_isUnitVector D (P.field (ref D P m).1)).choose_spec.2 s).imp
      fun c hc => hc.symm⟩).symm

omit [TopologicalSpace (StarModuli D P)] in
theorem refCoeff_symm_apply (m : StarModuli D P) (c : ℂ) :
    (refCoeff m).symm c = c • refVector m :=
  rfl

omit [TopologicalSpace (StarModuli D P)] in
theorem norm_refCoeff (m : StarModuli D P) (s : D.line (P.field (ref D P m).1).surface.orientation
    (P.field (ref D P m).1).connection) (F y) :
    ‖refCoeff m s‖ = ‖s.1 F y‖ := by
  obtain ⟨c, rfl⟩ := (refCoeff m).symm.surjective s
  rw [LinearEquiv.apply_symm_apply, refCoeff_symm_apply]
  show ‖c‖ = ‖c * (refVector m).1 F y‖
  rw [norm_mul, isUnitVector_refVector m F y, mul_one]

namespace LineData

variable (hL : LineData D P L)

include hL

/-- The lift to the representative, as an equivalence. -/
def toRef (A : flatStar D P) :
    D.line (P.field A.1).surface.orientation (P.field A.1).connection ≃ₗ[ℂ] D.line (P.field
        (ref D P (StarModuli.mk D P A)).1).surface.orientation (P.field (ref D P
            (StarModuli.mk D P A)).1).connection :=
  LinearEquiv.ofBijective (L A _) (hL.isometry A _ (mk_ref _).symm).bijective

/-- The coefficient of a vector over its class. -/
def coeff (A : flatStar D P) : D.line (P.field A.1).surface.orientation
    (P.field A.1).connection ≃ₗ[ℂ] ℂ :=
  (hL.toRef A).trans (refCoeff (StarModuli.mk D P A))

omit [TopologicalSpace (StarModuli D P)] in
theorem norm_coeff (A : flatStar D P) (s : D.line (P.field A.1).surface.orientation
    (P.field A.1).connection) (F y) :
    ‖hL.coeff A s‖ = ‖s.1 F y‖ := by
  obtain ⟨⟨F'⟩, ⟨y'⟩⟩ :=
    exists_classifying_cycle D (P.field (ref D P (StarModuli.mk D P A)).1)
  exact (norm_refCoeff _ _ F' y').trans ((hL.isometry A _ (mk_ref _).symm).norm_eq s F' y' F y)

omit [TopologicalSpace (StarModuli D P)] in
theorem coeff_lift {A' A : flatStar D P} (h : StarModuli.mk D P A' = StarModuli.mk D P A)
    (s : D.line (P.field A'.1).surface.orientation (P.field A'.1).connection) : hL.coeff A
        (L A' A s) = hL.coeff A' s := by
  have key : ∀ m, StarModuli.mk D P A = m →
      refCoeff m (L A (ref D P m) (L A' A s)) = refCoeff m (L A' (ref D P m) s) := fun m hm => by
    rw [← hL.trans A' A (ref D P m) h (hm.trans (mk_ref m).symm)]
    rfl
  have e : ∀ m m', m = m' →
      refCoeff m (L A' (ref D P m) s) = refCoeff m' (L A' (ref D P m') s) := by
    rintro m _ rfl
    rfl
  exact (key _ rfl).trans (e _ _ h.symm)

omit hL in
/-- A vector of a line is a multiple of any unit vector. -/
theorem exists_eq_smul {S : SurfaceField I G} {u : D.line S.surface.orientation S.connection} (hu :
    IsUnitVector D u)
    (w : D.line S.surface.orientation S.connection) : ∃ k : ℂ, w = k • u := by
  obtain ⟨u', hu', hspan⟩ := exists_isUnitVector D S
  obtain ⟨c₁, rfl⟩ := hspan w
  obtain ⟨c₂, rfl⟩ := hspan u
  refine ⟨c₁ / c₂, ?_⟩
  have h0 : c₂ ≠ 0 := fun e => by
    obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
    simpa [e] using hu F y
  rw [smul_smul, div_mul_cancel₀ _ h0]

omit [TopologicalSpace (StarModuli D P)] in
/-- The coefficient of a unit vector has modulus one. -/
theorem conj_coeff_mul_coeff (A : flatStar D P) {u : D.line (P.field A.1).surface.orientation
    (P.field A.1).connection}
    (hu : IsUnitVector D u) : conj (hL.coeff A u) * hL.coeff A u = 1 := by
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D (P.field A.1)
  rw [mul_comm]
  exact mul_conj_eq_one ((hL.norm_coeff _ _ F y).trans (hu F y))

omit hL in
/-- Near `t₀` a point does not move under a smooth reparametrisation with values near `t₀`. -/
theorem exists_clamp (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ r t₀ = t₀ ∧ (∀ᶠ t in 𝓝 t₀, r t = t) ∧
      ∀ t, r t ∈ Metric.ball t₀ δ := by
  let f : ContDiffBump t₀ := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  refine ⟨fun t => t₀ + f t * (t - t₀),
    contDiff_const.add (f.contDiff.mul (contDiff_id.sub contDiff_const)), by simp, ?_, fun t => ?_⟩
  · filter_upwards [f.eventuallyEq_one] with t ht
    simp [ht]
  · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg f.nonneg]
    rcases lt_or_ge (dist t t₀) (δ / 2) with ht | ht
    · rw [Real.dist_eq] at ht
      nlinarith [f.le_one (x := t), f.nonneg (x := t), abs_nonneg (t - t₀)]
    · rw [f.zero_of_le_dist ht, zero_mul]
      exact hδ

omit [TopologicalSpace (StarModuli D P)] in
/-- The coefficients do not depend on equal parameters. -/
theorem coeff_transport_congr {γ : ℝ → flatStar D P}
    (hγ : P.IsSmoothFamily fun t => (γ t).1) {a a' b' t₀ t : ℝ} (ha : a' = t₀) (hb : b' = t)
    {Ta : D.line (P.field (γ a).1).surface.orientation (P.field (γ a).1).connection →ₗ[ℂ] D.line
        (P.field (γ t₀).1).surface.orientation (P.field (γ t₀).1).connection}
    (hTa : IsTransport D P (fun t => (γ t).1) a t₀ Ta)
    {Tb : D.line (P.field (γ a).1).surface.orientation (P.field (γ a).1).connection →ₗ[ℂ] D.line
        (P.field (γ t).1).surface.orientation (P.field (γ t).1).connection}
    (hTb : IsTransport D P (fun t => (γ t).1) a t Tb)
    {T₁ : D.line (P.field (γ a').1).surface.orientation (P.field (γ a').1).connection →ₗ[ℂ] D.line
        (P.field (γ b').1).surface.orientation (P.field (γ b').1).connection}
    (h1 : IsTransport D P (fun t => (γ t).1) a' b' T₁) {s : D.line (P.field
        (γ a).1).surface.orientation (P.field (γ a).1).connection}
    {U₀ : D.line (P.field (γ a').1).surface.orientation (P.field (γ a').1).connection} (hU : HEq U₀
        (Ta s)) :
    hL.coeff (γ b') (T₁ U₀) = hL.coeff (γ t) (Tb s) := by
  subst ha hb
  obtain rfl := eq_of_heq hU
  rw [hL.transport_comp _ hγ a a' b' Ta T₁ Tb hTa h1 hTb]
  rfl

omit hL [TopologicalSpace (StarModuli D P)] in
/-- Vectors of lines of equal connections. -/
theorem heq_lift {B A A' : flatStar D P} (h : A' = A) (u : D.line (P.field B.1).surface.orientation
    (P.field B.1).connection) :
    HEq (L B A' u) (L B A u) := by
  subst h
  rfl

omit [IsManifold (𝓡 n) ∞ (StarModuli D P)] in
/-- The coefficient of transported vectors, through a family of the same classes. -/
theorem coeff_transport_eq (p : Parametrisation D P n)
    {σ : ∀ v, D.line (P.field (p.family v).1).surface.orientation (P.field
        (p.family v).1).connection}
    {θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hlaw : ∀ c : ℝ → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ c → ∀ a b T,
      IsTransport D P (fun t => (p.family (c t)).1) a b T →
        T (σ (c a)) = Complex.exp (-Complex.I *
          ((∫ t in a..b, θ (c t) (deriv c t) : ℝ) : ℂ)) • σ (c b))
    {γ : ℝ → flatStar D P} (hγ : P.IsSmoothFamily fun t => (γ t).1) {r : ℝ → ℝ}
    (hrs : ContDiff ℝ ∞ r) {c : ℝ → EuclideanSpace ℝ (Fin n)} (hcs : ContDiff ℝ ∞ c)
    (hclass : ∀ t, StarModuli.mk D P (p.family (c t)) = StarModuli.mk D P (γ (r t)))
    {t₀ : ℝ} (hr0 : r t₀ = t₀) {O : Set ℝ}
    (hlift : ∀ t ∈ O, ∀ T₁ T₂, IsTransport D P (fun t => (γ (r t)).1) t₀ t T₁ →
      IsTransport D P (fun t => (p.family (c t)).1) t₀ t T₂ →
        T₁.comp (L (p.family (c t₀)) (γ (r t₀))) = (L (p.family (c t)) (γ (r t))).comp T₂)
    {a : ℝ} (s : D.line (P.field (γ a).1).surface.orientation (P.field (γ a).1).connection)
    (T : ∀ t, D.line (P.field (γ a).1).surface.orientation (P.field (γ a).1).connection →ₗ[ℂ]
        D.line (P.field (γ t).1).surface.orientation (P.field (γ t).1).connection)
    (hT : ∀ t, IsTransport D P (fun t => (γ t).1) a t (T t)) {k : ℂ}
    (hk : L (p.family (c t₀)) (γ t₀) (k • σ (c t₀)) = T t₀ s) {t : ℝ} (ht : t ∈ O)
    (htr : r t = t) :
    hL.coeff (γ t) (T t s) = k * Complex.exp (-Complex.I *
      ((∫ u in t₀..t, θ (c u) (deriv c u) : ℝ) : ℂ)) * hL.coeff (p.family (c t)) (σ (c t)) := by
  obtain ⟨T₁, hT₁, -⟩ := hL.exists_transport _ (hγ.comp hrs) t₀ t
  obtain ⟨T₂, hT₂, -⟩ := hL.exists_transport _ (p.isSmooth.comp hcs) t₀ t
  obtain ⟨T₃, hT₃, -⟩ := hL.exists_transport _ hγ (r t₀) (r t)
  have h13 : T₁ = T₃ := hL.transport_reparam _ hγ r hrs t₀ t T₁ T₃ hT₁ hT₃
  have hU : HEq (L (p.family (c t₀)) (γ (r t₀)) (k • σ (c t₀))) (T t₀ s) :=
    (heq_lift (congrArg γ hr0) _).trans (heq_of_eq hk)
  have h := hL.coeff_transport_congr hγ hr0 htr (hT t₀) (hT t) (h13 ▸ hT₃) hU
  have hkey : T₁ (L (p.family (c t₀)) (γ (r t₀)) (k • σ (c t₀))) =
      L (p.family (c t)) (γ (r t)) (T₂ (k • σ (c t₀))) :=
    LinearMap.congr_fun (hlift t ht T₁ T₂ hT₁ hT₂) _
  rw [← h, hkey, hL.coeff_lift (hclass t), map_smul, hlaw c hcs t₀ t T₂ hT₂, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

set_option maxHeartbeats 400000 in
omit [IsManifold (𝓡 n) ∞ (StarModuli D P)] in
/-- Near a time, the coefficient of transported vectors in the frame of a parametrisation is a
phase of the one-form along a smooth curve of parameters. -/
theorem exists_coeff_transport_eventuallyEq (p : Parametrisation D P n)
    (hmk : ∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) →
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ fun t => StarModuli.mk D P (γ t))
    {σ : ∀ v, D.line (P.field (p.family v).1).surface.orientation (P.field (p.family
        v).1).connection} (hσ : ∀ v, IsUnitVector D (σ v))
    {θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hlaw : ∀ c : ℝ → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ c → ∀ a b T,
      IsTransport D P (fun t => (p.family (c t)).1) a b T →
        T (σ (c a)) = Complex.exp (-Complex.I *
          ((∫ t in a..b, θ (c t) (deriv c t) : ℝ) : ℂ)) • σ (c b))
    {γ : ℝ → flatStar D P} (hγ : P.IsSmoothFamily fun t => (γ t).1) (a : ℝ)
    (s : D.line (P.field (γ a).1).surface.orientation (P.field (γ a).1).connection)
    (T : ∀ t, D.line (P.field (γ a).1).surface.orientation (P.field (γ a).1).connection →ₗ[ℂ]
        D.line (P.field (γ t).1).surface.orientation (P.field (γ t).1).connection)
    (hT : ∀ t, IsTransport D P (fun t => (γ t).1) a t (T t))
    {t₀ : ℝ} (ht₀ : StarModuli.mk D P (γ t₀) ∈ p.domain) :
    ∃ (c : ℝ → EuclideanSpace ℝ (Fin n)) (k : ℂ), ContDiff ℝ ∞ c ∧
      c t₀ = p.coord (StarModuli.mk D P (γ t₀)) ∧
      c =ᶠ[𝓝 t₀] (fun t => p.coord (StarModuli.mk D P (γ t))) ∧
      (fun t => conj (hL.coeff (p.family (p.coord (StarModuli.mk D P (γ t))))
        (σ (p.coord (StarModuli.mk D P (γ t))))) * hL.coeff (γ t) (T t s)) =ᶠ[𝓝 t₀]
          fun t => k * Complex.exp (-Complex.I *
            ((∫ u in t₀..t, θ (c u) (deriv c u) : ℝ) : ℂ)) := by
  let x : ℝ → StarModuli D P := fun t => StarModuli.mk D P (γ t)
  have hxs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ x := hmk γ hγ
  obtain ⟨δ, hδ, hδd⟩ := Metric.mem_nhds_iff.1
    (hxs.continuous.continuousAt.preimage_mem_nhds (p.mem_nhds ht₀))
  obtain ⟨r, hrs, hr0, hrid, hrd⟩ := exists_clamp t₀ hδ
  let c : ℝ → EuclideanSpace ℝ (Fin n) := fun t => p.coord (x (r t))
  have hcs : ContDiff ℝ ∞ c := contMDiff_iff_contDiff.1
    (p.contMDiffOn_coord.comp_contMDiff (hxs.comp hrs.contMDiff) fun t => hδd (hrd t))
  have hclass : ∀ t, StarModuli.mk D P (p.family (c t)) = StarModuli.mk D P (γ (r t)) :=
    fun t => p.point_coord (hδd (hrd t))
  obtain ⟨ε, hε, hlift⟩ := hL.transport_lift (fun t => γ (r t)) (fun t => p.family (c t))
    (hγ.comp hrs) (p.isSmooth.comp hcs) hclass t₀
  have hbij := hL.isometry (p.family (c t₀)) (γ t₀) (by rw [hclass, hr0])
  obtain ⟨w₀, hw₀⟩ := hbij.bijective.2 (T t₀ s)
  obtain ⟨k, hk⟩ := exists_eq_smul (hσ (c t₀)) w₀
  let J : ℝ → ℝ := fun t => ∫ s in t₀..t, θ (c s) (deriv c s)
  have hstep : ∀ t ∈ Metric.ball t₀ ε, r t = t →
      hL.coeff (γ t) (T t s) =
        k * Complex.exp (-Complex.I * (J t : ℂ)) * hL.coeff (p.family (c t)) (σ (c t)) :=
    fun t ht htr => hL.coeff_transport_eq p hlaw hγ hrs hcs hclass hr0
      (fun t ht T₁ T₂ h₁ h₂ => hlift t₀ (Metric.mem_ball_self hε) t ht T₁ T₂ h₁ h₂) s T hT
      (by rw [← hk]; exact hw₀) ht htr
  have hev : (fun t => conj (hL.coeff (p.family (p.coord (x t))) (σ (p.coord (x t)))) *
      hL.coeff (γ t) (T t s)) =ᶠ[𝓝 t₀] fun t => k * Complex.exp (-Complex.I * (J t : ℂ)) := by
    filter_upwards [Metric.ball_mem_nhds t₀ hε, hrid] with t ht htr
    rw [hstep t ht htr, show p.coord (x t) = c t by simp only [c, htr]]
    have h1 := hL.conj_coeff_mul_coeff _ (hσ (c t))
    linear_combination (k * Complex.exp (-Complex.I * (J t : ℂ))) * h1
  exact ⟨c, k, hcs, by simp only [c, hr0, x],
    hrid.mono fun t ht => by simp only [c, ht, x], hev⟩

omit [IsManifold (𝓡 n) ∞ (StarModuli D P)] in
/-- Along a smooth lift of a curve, the coefficient of transported vectors in the frame of a
parametrisation is smooth. -/
theorem contDiffAt_coeff_transport (p : Parametrisation D P n)
    (hmk : ∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) →
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ fun t => StarModuli.mk D P (γ t))
    {σ : ∀ v, D.line (P.field (p.family v).1).surface.orientation (P.field (p.family
        v).1).connection} (hσ : ∀ v, IsUnitVector D (σ v))
    {θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hlaw : ∀ c : ℝ → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ c → ∀ a b T,
      IsTransport D P (fun t => (p.family (c t)).1) a b T →
        T (σ (c a)) = Complex.exp (-Complex.I *
          ((∫ t in a..b, θ (c t) (deriv c t) : ℝ) : ℂ)) • σ (c b))
    {γ : ℝ → flatStar D P} (hγ : P.IsSmoothFamily fun t => (γ t).1) (a : ℝ)
    (s : D.line (P.field (γ a).1).surface.orientation (P.field (γ a).1).connection)
    (T : ∀ t, D.line (P.field (γ a).1).surface.orientation (P.field (γ a).1).connection →ₗ[ℂ] D.line
        (P.field (γ t).1).surface.orientation (P.field (γ t).1).connection)
    (hT : ∀ t, IsTransport D P (fun t => (γ t).1) a t (T t))
    {t₀ : ℝ} (ht₀ : StarModuli.mk D P (γ t₀) ∈ p.domain) :
    ContDiffAt ℝ ∞
      (fun t => conj (hL.coeff (p.family (p.coord (StarModuli.mk D P (γ t))))
        (σ (p.coord (StarModuli.mk D P (γ t))))) * hL.coeff (γ t) (T t s)) t₀ := by
  obtain ⟨c, k, hcs, -, -, hev⟩ :=
    hL.exists_coeff_transport_eventuallyEq p hmk hσ hlaw hγ a s T hT ht₀
  have hg : ContDiff ℝ ∞ fun u => θ (c u) (deriv c u) :=
    (hθ.comp hcs).clm_apply (contDiff_infty_iff_deriv.1 hcs).2
  have hJ : ∀ t, HasDerivAt (fun t => ∫ u in t₀..t, θ (c u) (deriv c u))
      (θ (c t) (deriv c t)) t := fun t =>
    (hg.continuous.integral_hasStrictDerivAt t₀ t).hasDerivAt
  have hJs : ContDiff ℝ ∞ fun t => ∫ u in t₀..t, θ (c u) (deriv c u) :=
    contDiff_infty_iff_deriv.2 ⟨fun t => (hJ t).differentiableAt, by rw [deriv_eq hJ]; exact hg⟩
  exact ((contDiff_const.mul
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hJs)).cexp)).contDiffAt
      ).congr_of_eventuallyEq hev

omit [IsManifold (𝓡 n) ∞ (StarModuli D P)] in
/-- Along a smooth lift of a curve, transported vectors are parallel in the frame of a
parametrisation with a unit section of known transport. -/
theorem hasDerivAt_coeff_transport (p : Parametrisation D P n)
    (hmk : ∀ γ : ℝ → flatStar D P, P.IsSmoothFamily (fun t => (γ t).1) →
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ fun t => StarModuli.mk D P (γ t))
    {σ : ∀ v, D.line (P.field (p.family v).1).surface.orientation (P.field (p.family
        v).1).connection} (hσ : ∀ v, IsUnitVector D (σ v))
    {θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} (hθ : Continuous θ)
    (hlaw : ∀ c : ℝ → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ c → ∀ a b T,
      IsTransport D P (fun t => (p.family (c t)).1) a b T →
        T (σ (c a)) = Complex.exp (-Complex.I *
          ((∫ t in a..b, θ (c t) (deriv c t) : ℝ) : ℂ)) • σ (c b))
    {γ : ℝ → flatStar D P} (hγ : P.IsSmoothFamily fun t => (γ t).1) (a : ℝ)
    (s : D.line (P.field (γ a).1).surface.orientation (P.field (γ a).1).connection)
    (T : ∀ t, D.line (P.field (γ a).1).surface.orientation (P.field (γ a).1).connection →ₗ[ℂ] D.line
        (P.field (γ t).1).surface.orientation (P.field (γ t).1).connection)
    (hT : ∀ t, IsTransport D P (fun t => (γ t).1) a t (T t))
    {t₀ : ℝ} (ht₀ : StarModuli.mk D P (γ t₀) ∈ p.domain) :
    HasDerivAt
      (fun t => conj (hL.coeff (p.family (p.coord (StarModuli.mk D P (γ t))))
        (σ (p.coord (StarModuli.mk D P (γ t))))) * hL.coeff (γ t) (T t s))
      (-Complex.I *
        (θ (p.coord (StarModuli.mk D P (γ t₀))) (@id (EuclideanSpace ℝ (Fin n))
          (mfderiv (𝓡 n) (𝓡 n) p.coord (StarModuli.mk D P (γ t₀))
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun t => StarModuli.mk D P (γ t)) t₀ (1 : ℝ)))) : ℂ) *
        (conj (hL.coeff (p.family (p.coord (StarModuli.mk D P (γ t₀))))
          (σ (p.coord (StarModuli.mk D P (γ t₀))))) * hL.coeff (γ t₀) (T t₀ s))) t₀ := by
  obtain ⟨c, k, hcs, hc0, he, hev⟩ :=
    hL.exists_coeff_transport_eventuallyEq p hmk hσ hlaw hγ a s T hT ht₀
  let x : ℝ → StarModuli D P := fun t => StarModuli.mk D P (γ t)
  have hxs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ x := hmk γ hγ
  let J : ℝ → ℝ := fun t => ∫ s in t₀..t, θ (c s) (deriv c s)
  have hint : Continuous fun s => θ (c s) (deriv c s) :=
    (hθ.comp hcs.continuous).clm_apply (hcs.continuous_deriv (by simp))
  have hJd : HasDerivAt (fun t => (J t : ℂ)) ((θ (c t₀) (deriv c t₀) : ℝ) : ℂ) t₀ :=
    (hint.integral_hasStrictDerivAt t₀ t₀).hasDerivAt.ofReal_comp
  have hd := ((hJd.const_mul (-Complex.I)).cexp.const_mul k).congr_of_eventuallyEq hev
  have hJ0 : J t₀ = 0 := by simp [J]
  have hval := hev.self_of_nhds
  simp only [intervalIntegral.integral_same] at hval
  refine hd.congr_deriv ?_
  have hcd : deriv c t₀ = @id (EuclideanSpace ℝ (Fin n))
      (mfderiv (𝓡 n) (𝓡 n) p.coord (x t₀) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) x t₀ (1 : ℝ))) := by
    rw [Filter.EventuallyEq.deriv_eq he, ← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
    exact mfderiv_comp_apply t₀
      ((p.contMDiffOn_coord.contMDiffAt (p.mem_nhds ht₀)).mdifferentiableAt (by simp))
      ((hxs t₀).mdifferentiableAt (by simp)) (1 : ℝ)
  rw [hcd, hc0]
  simp only [hJ0, x] at hval ⊢
  rw [hval]
  ring

end LineData

end ChernSimons.StarModuli
