/-
Families of solutions where the metrics and the perturbations stand still.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.FurtherParameter
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.PositiveFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BasisSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OtherParameters

/-!
# Families of solutions on an interval

A path of metrics and perturbations may stand still for some time.  A family of solutions for this
metric and this perturbation gives a family of solutions along the path, with the time as a further
parameter.  It is positive in a basis which depends on dimensions only.

## Main results

* `FurtherProofs.InstantonKnot.Family.linearization_comp_eq`: the linearised equation.
* `FurtherProofs.InstantonKnot.Family.exists_isPositiveFamily_prod`: the family is positive.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace
open Set Filter Manifold MeasureTheory Module Topology
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A basis of the product with a line. -/
private theorem exists_basis_prod {U : Type*} [AddCommGroup U] [Module ℝ U] {k : ℕ}
    (e : Basis (Fin k) ℝ U) {r : ℝ} (hr : r ≠ 0) : ∃ e' : Basis (Fin (k + 1)) ℝ (ℝ × U),
      e' 0 = (r, 0) ∧ ∀ i : Fin k, e' i.succ = (0, e i) := by
  let f : (ℝ × U) ≃ₗ[ℝ] (Fin (k + 1) → ℝ) :=
    ((LinearEquiv.smulOfNeZero ℝ ℝ r⁻¹ (inv_ne_zero hr)).prodCongr e.equivFun).trans
      (Fin.consLinearEquiv ℝ fun _ => ℝ)
  have hf (x : ℝ × U) : f x = Fin.cons (r⁻¹ * x.1) (e.equivFun x.2) := rfl
  refine ⟨.ofEquivFun f, ?_, fun i => ?_⟩
  · rw [Basis.coe_ofEquivFun, LinearEquiv.symm_apply_eq, hf]
    ext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [hr]
  · rw [Basis.coe_ofEquivFun, LinearEquiv.symm_apply_eq, hf]
    ext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [Pi.single_apply, Finsupp.single_apply, eq_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

section Orbits

variable [BoundarylessManifold I M] [T2Space M] {Φ Φ' : Type*} [Zero Φ] [Zero Φ']
  {Q : Problem F.theory Λ Φ} {Q₀ : Problem F.theory Unit Φ'} {K : Set (Λ × (M → FormSpace))}
  {K₀ : Set (Unit × (M → FormSpace))} [Q.IsInvariant K] [Q₀.IsInvariant K₀]

omit [NormedSpace ℝ Λ] in
/-- The distance of orbits belongs to the parameters and to the fields. -/
private theorem edist_mk_lt_iff {z w : Q.SolutionSpace K} {z₀ w₀ : Q₀.SolutionSpace K₀}
    (hz : z.field = z₀.field) (hw : w.field = w₀.field) {r : ℝ≥0∞} :
    edist (OrbitSpace.mk z : OrbitSpace F.boundedGaugeGroup _) (OrbitSpace.mk w) < r ↔
      edist z.parameter w.parameter < r ∧
        edist (OrbitSpace.mk z₀ : OrbitSpace F.boundedGaugeGroup _) (OrbitSpace.mk w₀) < r := by
  rw [OrbitSpace.edist_mk_lt_iff, OrbitSpace.edist_mk_lt_iff, ← exists_and_left]
  refine exists_congr fun g => ?_
  have h0 : edist (g • z₀).parameter w₀.parameter = 0 := edist_self _
  rw [Problem.SolutionSpace.edist_def, Problem.SolutionSpace.edist_def, h0,
    Problem.SolutionSpace.parameter_smul, Problem.SolutionSpace.field_smul,
    Problem.SolutionSpace.field_smul, hz, hw, max_lt_iff, max_eq_right zero_le]

omit [NormedSpace ℝ Λ] [NormedSpace ℝ U] in
/-- Pairs of a parameter in `J` and an orbit of a family of solutions. -/
private theorem isOpenEmbedding_prod {J : Set Λ} (hJ : IsOpen J) {V : Set U}
    {γ : U → Q₀.SolutionSpace K₀} {γ' : Λ × U → Q.SolutionSpace K}
    (hV : IsOpenEmbedding (V.domRestrict fun s =>
      (OrbitSpace.mk (γ s) : OrbitSpace F.boundedGaugeGroup _)))
    (h : ∀ p ∈ J ×ˢ V, (γ' p).parameter = p.1 ∧ (γ' p).field = (γ p.2).field)
    (hK : ∀ z : Q.SolutionSpace K, z.parameter ∈ J → ∃ z₀ : Q₀.SolutionSpace K₀,
      z.field = z₀.field) :
    IsOpenEmbedding ((J ×ˢ V).domRestrict fun p =>
      (OrbitSpace.mk (γ' p) : OrbitSpace F.boundedGaugeGroup _)) := by
  have hfst : Continuous fun p : ↥(J ×ˢ V) => p.1.1 := continuous_fst.comp continuous_subtype_val
  have hsnd : Continuous fun p : ↥(J ×ˢ V) => (⟨p.1.2, p.2.2⟩ : V) :=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  refine .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun p =>
    EMetric.tendsto_nhds.2 fun r hr => ?_) (fun p q hpq => ?_)
      (isOpenMap_iff_nhds_le.2 fun p A hA => ?_)
  · filter_upwards [EMetric.tendsto_nhds.1 (hfst.tendsto p) r hr,
      EMetric.tendsto_nhds.1 ((hV.continuous.comp hsnd).tendsto p) r hr] with q h1 h2
    refine (edist_mk_lt_iff (h q.1 q.2).2 (h p.1 p.2).2).2 ⟨?_, h2⟩
    rwa [(h q.1 q.2).1, (h p.1 p.2).1]
  · obtain ⟨h1, h2⟩ := Problem.SolutionSpace.exists_smul_eq_iff.1 (OrbitSpace.mk_eq_iff.1 hpq)
    rw [(h p.1 p.2).1, (h q.1 q.2).1] at h1
    rw [(h p.1 p.2).2, (h q.1 q.2).2] at h2
    have h3 := hV.injective (a₁ := ⟨p.1.2, p.2.2⟩) (a₂ := ⟨q.1.2, q.2.2⟩)
      (OrbitSpace.mk_eq_iff.2 (Problem.SolutionSpace.exists_smul_eq_iff.2 ⟨rfl, h2⟩))
    exact Subtype.ext (Prod.ext h1 (congrArg Subtype.val h3))
  · obtain ⟨N, hN, hNA⟩ := mem_nhds_subtype _ _ _ |>.1 hA
    obtain ⟨A₁, h1, A₂, h2, h12⟩ := mem_nhds_prod_iff.1 hN
    obtain ⟨r₁, hr₁, h3⟩ := EMetric.mem_nhds_iff.1 (inter_mem h1 (hJ.mem_nhds p.2.1))
    obtain ⟨r₂, hr₂, h4⟩ := EMetric.mem_nhds_iff.1 (hV.isOpenMap.image_mem_nhds
      (preimage_coe_mem_nhds_subtype.2 (mem_nhdsWithin_of_mem_nhds h2) :
        (Subtype.val ⁻¹' A₂ : Set V) ∈ 𝓝 ⟨p.1.2, p.2.2⟩))
    refine mem_of_superset (Metric.eball_mem_nhds _ (lt_min hr₁ hr₂)) fun ζ hζ => ?_
    obtain ⟨z, rfl⟩ := ζ.exists_mk_eq
    have h5 : z.parameter ∈ A₁ ∩ J := h3 (by
      obtain ⟨g, hg⟩ := OrbitSpace.edist_mk_lt_iff.1 hζ
      have h5 := ((le_max_left _ _).trans_lt hg).trans_le (min_le_left _ _)
      rwa [Problem.SolutionSpace.parameter_smul, (h p.1 p.2).1] at h5)
    obtain ⟨z₀, hz₀⟩ := hK z h5.2
    obtain ⟨v, hv, h6⟩ := h4 (((edist_mk_lt_iff hz₀ (h p.1 p.2).2).1 hζ).2.trans_le
      (min_le_right _ _))
    have h7 := (Problem.SolutionSpace.exists_smul_eq_iff.1 (OrbitSpace.mk_eq_iff.1 h6)).2
    have h8 := h (z.parameter, v.1) ⟨h5.2, v.2⟩
    have h9 : (OrbitSpace.mk (γ' (z.parameter, v.1)) : OrbitSpace F.boundedGaugeGroup _) =
        OrbitSpace.mk z := OrbitSpace.mk_eq_iff.2 (Problem.SolutionSpace.exists_smul_eq_iff.2
      ⟨h8.1, by rwa [h8.2, hz₀]⟩)
    rw [← h9]
    exact hNA (a := ⟨(z.parameter, v.1), h5.2, v.2⟩) (h12 ⟨h5.1, hv⟩)

end Orbits

/-- The derivative of a family with a further parameter. -/
private theorem velocity_prod {Φ Φ' : Type*} [Zero Φ] [Zero Φ'] {Q : Problem F.theory Λ Φ}
    {Q₀ : Problem F.theory Unit Φ'} {K : Set (Λ × (M → FormSpace))}
    {K₀ : Set (Unit × (M → FormSpace))} {γ : U → Q₀.SolutionSpace K₀}
    {γ' : Λ × U → Q.SolutionSpace K} {p : Λ × U}
    (h : ∀ᶠ q in 𝓝 p, (γ' q).parameter = q.1 ∧ (γ' q).field = (γ q.2).field)
    (hd : DifferentiableAt ℝ (fun v =>
      ((γ v).parameter, F.theory.difference (γ p.2).field (γ v).field)) p.2) (q : Λ × U) :
    Problem.SolutionSpace.velocity γ' p q =
      (q.1, (Problem.SolutionSpace.velocity γ p.2 q.2).2) := by
  have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
    (hd.hasFDerivAt.snd.comp p hasFDerivAt_snd)).congr_of_eventuallyEq
      (f₁ := fun q => ((γ' q).parameter, F.theory.difference (γ' p).field (γ' q).field))
      (h.mono fun q hq => Prod.ext hq.1 (congrArg₂ F.theory.difference h.self_of_nhds.2 hq.2))
  exact congrArg (· q) h1.fderiv

/-- One more condition. -/
private def consCondition (k : ℕ) :
    ((Unit × EuclideanSpace ℝ (Fin k)) × ℝ) ≃L[ℝ] Unit × EuclideanSpace ℝ (Fin (k + 1)) :=
  (((ContinuousLinearEquiv.uniqueProd ℝ _ Unit).prodCongr (.refl ℝ ℝ)).trans
    (.prodComm ℝ _ ℝ)).trans ((((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (EuclideanSpace.equiv (Fin k) ℝ)).trans ((Fin.consEquivL ℝ fun _ => ℝ).trans
        (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm)).trans
          (ContinuousLinearEquiv.uniqueProd ℝ _ Unit).symm)

/-- An operator with one more parameter and one more condition. -/
private def consOperator {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ}
    (L : Unit × X →L[ℝ] Y × (Unit × EuclideanSpace ℝ (Fin k))) (r : ℝ) :
    ℝ × X →L[ℝ] Y × (Unit × EuclideanSpace ℝ (Fin (k + 1))) :=
  (ContinuousLinearMap.id ℝ Y).prodMap (consCondition k : _ →L[ℝ] _) ∘L withParameter L r ∘L
    ((ContinuousLinearEquiv.uniqueProd ℝ ℝ Unit).symm : ℝ →L[ℝ] Unit × ℝ).prodMap (.id ℝ X)

/-- For a suitable condition on the further parameter the sign is the same. -/
private theorem exists_signOf_consOperator (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (k : ℕ) : ∃ δ : ℝ, δ ≠ 0 ∧
      ∀ {Z : Type*} [TopologicalSpace Z] {D : Z → X →L[ℝ] Y} (o : Orientation D) {z : Z}
        {L : Unit × X →L[ℝ] Y × (Unit × EuclideanSpace ℝ (Fin k))} {r : ℝ},
        .fst ℝ Y _ ∘L L ∘L .inr ℝ Unit X = D z → L.IsInvertible → 0 < r →
          (consOperator L (δ * r)).IsInvertible ∧
            o.signOf z (consOperator L (δ * r)) = o.signOf z L := by
  obtain ⟨s, hs, hsign⟩ := exists_signOf_withParameter X Y Unit (Unit × EuclideanSpace ℝ (Fin k))
  let e : ℝ ≃L[ℝ] Unit × ℝ := (ContinuousLinearEquiv.uniqueProd ℝ ℝ Unit).symm
  let δ : ℤ := basisSign e * basisSign (consCondition k) * s
  have hδ : δ * δ = 1 := by
    have h1 : s * s = 1 := by rcases hs with rfl | rfl <;> rfl
    have h2 : δ * δ = basisSign e * basisSign e * (basisSign (consCondition k) *
      basisSign (consCondition k)) * (s * s) := by ring
    rw [h2, basisSign_mul_self, basisSign_mul_self, h1, one_mul, one_mul]
  have hδ0 : (δ : ℝ) ≠ 0 := fun h => by
    rw [Int.cast_eq_zero.1 h] at hδ
    exact zero_ne_one hδ
  have hδ1 : (SignType.sign (δ : ℝ) : ℤ) = δ := by
    rcases mul_self_eq_one_iff.1 hδ with h | h <;> simp [h]
  refine ⟨δ, hδ0, fun {Z} _ {D} o {z L r} hz hL hr => ?_⟩
  have hr0 : δ * r ≠ 0 := mul_ne_zero hδ0 hr.ne'
  have h1 := (isInvertible_withParameter_iff hr0).2 hL
  refine ⟨.comp ⟨(ContinuousLinearEquiv.refl ℝ Y).prodCongr (consCondition k), rfl⟩
    (.comp h1 ⟨e.prodCongr (.refl ℝ X), rfl⟩), ?_⟩
  have h2 : .fst ℝ Y _ ∘L withParameter L (δ * r) ∘L .inr ℝ (Unit × ℝ) X = D z :=
    (ContinuousLinearMap.ext fun _ => rfl).trans hz
  refine (o.signOf_comp_equiv h2 h1 e (consCondition k)).trans ?_
  rw [hsign o hz hL hr0, sign_mul, sign_pos hr, mul_one, hδ1]
  calc _ = δ * δ * o.signOf z L := by ring
    _ = _ := by rw [hδ, one_mul]

namespace Family

variable [I.Boundaryless] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ Λ] {P : Family F Λ}
  {c : ℝ → Λ} {hc : ContDiff ℝ ∞ c} {l₀ : Λ} {J : Set ℝ} {t : ℝ} {A : M → FormSpace}

variable (P) in
/-- The equation for one parameter. -/
abbrev still (l₀ : Λ) : Family F Unit :=
  P.comp (contDiff_const (c := l₀) : ContDiff ℝ ∞ fun _ : Unit => l₀)

variable (hJ : IsOpen J) (hcJ : ∀ t ∈ J, c t = l₀) (ht : t ∈ J)
include hJ hcJ ht

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ Λ] in
private theorem agreesNear : (((P.still l₀).problem fun _ _ => ()).comp fun _ : ℝ => ()).AgreesNear
    ((P.comp hc).problem fun _ _ => ()) t := by
  filter_upwards [hJ.mem_nhds ht] with m hm
  have h1 : l₀ = c m := (hcJ m hm).symm
  exact ⟨congrArg P.metric h1, congrArg P.term h1, rfl⟩

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [FiniteDimensional ℝ Λ] in
/-- The solutions where the path stands still. -/
theorem isSolution_comp_iff : ((P.comp hc).problem fun _ _ => ()).IsSolution (t, A) ↔
    ((P.still l₀).problem fun _ _ => ()).IsSolution ((), A) := by
  refine ⟨fun h => ?_, fun h => (agreesNear hJ hcJ ht).isSolution ⟨h.1, h.2, h.3⟩⟩
  have h1 := (agreesNear hJ hcJ ht).symm.isSolution h
  exact ⟨h1.1, h1.2, h1.3⟩

omit [FiniteDimensional ℝ Λ] in
/-- The linearised equation where the path stands still. -/
theorem linearization_comp_eq (hA : F.theory.IsField A) :
    ((P.comp hc).problem fun _ _ => ()).linearization (t, A) =
      ((P.still l₀).problem fun _ _ => ()).linearization ((), A) ∘L
        (0 : ℝ →L[ℝ] Unit).prodMap (.id ℝ F.imaginaryForms.jets) := by
  obtain ⟨C, hC⟩ := T.exists_isSobolevPiece_of_isCompact isCompact_univ
  obtain ⟨L, hL⟩ := (P.still l₀).exists_isLinearization
    (F.theory.isCondition_of_subsingleton fun _ _ => ()) (z := ((), A)) hA
      (F.imaginaryForms.isEmbedded hC)
  rw [hL.linearization_eq]
  exact ((agreesNear hJ hcJ ht).isLinearization
    (hL.comp (f := fun _ : ℝ => ()) (π := 0) fun _ => rfl)).linearization_eq

omit [FiniteDimensional ℝ Λ] in
private theorem framedOperator_eq (hA : F.theory.IsField A) {k : ℕ}
    {b : Fin k → Unit × Lp (ImaginaryForm 4) 2 T.volume}
    {b' : Fin (k + 1) → ℝ × Lp (ImaginaryForm 4) 2 T.volume} {r : ℝ} (h0 : b' 0 = (r, 0))
    (hs : ∀ i : Fin k, b' i.succ = (0, (b i).2)) : (P.comp hc).framedOperator (t, A) b' =
      consOperator ((P.still l₀).framedOperator ((), A) b) (r * ‖toEuclidean (1 : ℝ)‖ ^ 2) := by
  refine ContinuousLinearMap.ext fun ⟨s, f⟩ => Prod.ext ?_ (Prod.ext rfl (PiLp.ext fun i => ?_))
  · exact congrArg (fun L => (L (s, f)).1) (linearization_comp_eq hJ hcJ ht hA)
  refine Fin.cases ?_ (fun i => ?_) i
  · show (P.comp hc).product t (s, F.imaginaryForms.jetValue f) (b' 0) =
      r * ‖toEuclidean (1 : ℝ)‖ ^ 2 * s
    have h1 (x : ℝ) : toEuclidean x = x • toEuclidean (1 : ℝ) := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [h0]
    show ⟪toEuclidean s, toEuclidean r⟫ + ⟪_, (P.comp hc).spaces.embedding t 0⟫ = _
    rw [map_zero, inner_zero_right, add_zero, h1 s, h1 r, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    ring
  · show (P.comp hc).product t (s, F.imaginaryForms.jetValue f) (b' i.succ) =
      (P.still l₀).product () ((), F.imaginaryForms.jetValue f) (b i)
    rw [hs]
    show ⟪toEuclidean s, toEuclidean 0⟫ + ⟪(P.comp hc).spaces.embedding t _,
      (P.comp hc).spaces.embedding t _⟫ = ⟪toEuclidean 0, toEuclidean (b i).1⟫ +
        ⟪(P.still l₀).spaces.embedding () _, (P.still l₀).spaces.embedding () _⟫
    rw [map_zero, map_zero, inner_zero_right, inner_zero_left]
    refine congrArg (0 + ·) ((F.inner_embedding _ _ _ t _ _).trans
      ((F.inner_embedding _ _ _ () _ _).trans ?_).symm)
    exact congrArg (fun l => ∫ x, ⟪(P.metric l).formMap x (F.imaginaryForms.jetValue f x),
      (P.metric l).formMap x ((b i).2 x)⟫ ∂(T.stretch (P.metric l)).volume) (hcJ t ht).symm

omit hJ hcJ ht

omit [T2Space M] in
/-- If the framed equation is an isomorphism, then the family is differentiable. -/
private theorem differentiableAt_of_isInvertible {P : Family F Λ} {K : Set (Λ × (M → FormSpace))}
    {γ : U → (P.problem fun _ _ => ()).SolutionSpace K} {k : ℕ} (e : Basis (Fin k) ℝ U) {u : U}
    {z : Λ × (M → FormSpace)} (h : (P.framedOperator z fun i =>
      Problem.SolutionSpace.velocity γ u (e i)).IsInvertible) : DifferentiableAt ℝ (fun v =>
        ((γ v).parameter, F.theory.difference (γ u).field (γ v).field)) u := by
  by_contra hd
  have h1 : Problem.SolutionSpace.velocity γ u = 0 := fderiv_zero_of_not_differentiableAt hd
  rcases k with - | k
  · have : Subsingleton U := e.equivFun.injective.subsingleton
    exact hd (differentiable_of_subsingleton u)
  · obtain ⟨x, hx⟩ := h.bijective.surjective (0, (), EuclideanSpace.single 0 1)
    have h2 : P.product z.1 (x.1, F.imaginaryForms.jetValue x.2)
        (Problem.SolutionSpace.velocity γ u (e 0)) = EuclideanSpace.single (0 : Fin (k + 1)) 1 0 :=
      congrArg (fun y => y.2.2 0) hx
    rw [h1] at h2
    simp at h2

/-- **Families of solutions on an interval.**  Where a path of metrics and perturbations stands
still, a positive family of solutions gives a positive family along the path, with the time as a
further parameter.  The basis `e'` is the same for all paths and families. -/
theorem exists_isPositiveFamily_prod {S : Set (M → FormSpace)} {o : P.Signs S}
    (hS : ∀ A, F.theory.IsField A → A ∈ S) {k : ℕ} (e : Basis (Fin k) ℝ U) :
    ∃ e' : Basis (Fin (k + 1)) ℝ (ℝ × U), ∀ {c : ℝ → Λ} (hc : ContDiff ℝ ∞ c) {l₀ : Λ}
      {J : Set ℝ}, IsOpen J → (∀ t ∈ J, c t = l₀) → ∀ {V : Set U}
        {γ : U → ((P.comp (contDiff_const (c := l₀) : ContDiff ℝ ∞ fun _ : Unit => l₀)).problem
          fun _ _ => ()).SolutionSpace univ},
        (o.comp (contDiff_const (c := l₀))).IsPositiveFamily e V γ →
          ∀ {γ' : ℝ × U → ((P.comp hc).problem fun _ _ => ()).SolutionSpace univ},
            (∀ p ∈ J ×ˢ V, (γ' p).parameter = p.1 ∧ (γ' p).field = (γ p.2).field) →
              (o.comp hc).IsPositiveFamily e' (J ×ˢ V) γ' := by
  obtain ⟨δ, hδ, hsign⟩ := exists_signOf_consOperator F.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 T.volume) k
  obtain ⟨e', he0, hes⟩ := exists_basis_prod e hδ
  refine ⟨e', fun {c} hc {l₀ J} hJ hcJ {V γ} hγ {γ'} hγ' => ?_⟩
  have hr : 0 < ‖toEuclidean (1 : ℝ)‖ ^ 2 := by
    have h1 : toEuclidean (1 : ℝ) ≠ 0 := toEuclidean.map_ne_zero_iff.2 one_ne_zero
    positivity
  have key (p : ℝ × U) (hp : p ∈ J ×ˢ V) : ((P.comp hc).framedOperator
      ((γ' p).parameter, (γ' p).field) fun i =>
        Problem.SolutionSpace.velocity γ' p (e' i)).IsInvertible ∧
      (o.comp hc).sgn ((γ' p).parameter, (γ' p).field) ((P.comp hc).framedOperator
        ((γ' p).parameter, (γ' p).field) fun i =>
          Problem.SolutionSpace.velocity γ' p (e' i)) = 1 := by
    have hA : F.theory.IsField (γ p.2).field := (γ p.2).isSolution.isField
    have h1 := velocity_prod (Λ := ℝ) (p := p) (mem_of_superset
      ((hJ.prod hγ.isOpen).mem_nhds hp) hγ')
        (differentiableAt_of_isInvertible e (hγ.isInvertible p.2 hp.2))
    rw [(hγ' p hp).1, (hγ' p hp).2, framedOperator_eq hJ hcJ hp.1 hA
      (b := fun i => Problem.SolutionSpace.velocity γ p.2 (e i)) (r := δ)
        (by rw [h1, he0, map_zero]; rfl) fun i => by rw [h1, hes]]
    have h2 : .fst ℝ _ _ ∘L (P.still l₀).framedOperator ((), (γ p.2).field)
        (fun i => Problem.SolutionSpace.velocity γ p.2 (e i)) ∘L .inr ℝ Unit _ =
          (P.problem fun _ _ => ()).fieldOperator (l₀, (γ p.2).field) :=
      ((P.fieldOperator_comp contDiff_const ((), (γ p.2).field)).trans (if_pos hA)).symm
    obtain ⟨h3, h4⟩ := hsign o (z := ⟨(l₀, (γ p.2).field), hS _ hA⟩) h2
      (hγ.isInvertible p.2 hp.2) hr
    refine ⟨h3, (Signs.sgn_comp o hc (z := (p.1, (γ p.2).field)) (hS _ hA) _).trans ?_⟩
    simp only [hcJ p.1 hp.1]
    exact h4.trans ((Signs.sgn_comp o (contDiff_const (c := l₀)) (z := ((), (γ p.2).field))
      (hS _ hA) _).symm.trans (hγ.sgn_eq_one p.2 hp.2))
  exact {
    isOpen := hJ.prod hγ.isOpen
    isOpenEmbedding := isOpenEmbedding_prod hJ hγ.isOpenEmbedding hγ' fun z hz =>
      ⟨⟨((), z.field), (isSolution_comp_iff hJ hcJ hz).1 z.isSolution, mem_univ _⟩, rfl⟩
    isSmoothFamily := (hγ.isSmoothFamily.comp_param contDiff_snd.contDiffOn fun p hp =>
      hp.2).congr fun p hp x => congrFun (hγ' p hp).2 x
    contDiffOn_parameter := contDiff_fst.contDiffOn.congr fun p hp => (hγ' p hp).1
    isInvertible := fun p hp => (key p hp).1
    sgn_eq_one := fun p hp => (key p hp).2 }

end Family

end FurtherProofs.InstantonKnot
