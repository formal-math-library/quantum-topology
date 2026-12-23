/-
Bundles of complex lines with given identifications of the fibres.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Agree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Line
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineMap

/-!
# Bundles of lines, with their fibres

The isomorphisms which identify the fibres of the bundle of a line with quaternions may be chosen in
such a way that they determine the smooth sections.  So two bundles of one line are isomorphic by
the identity wherever the identifications agree.  Bundles of different lines are isomorphic if a
fixed matrix does not map any of the lines to the complement of the corresponding one.

## Main definitions

* `FurtherProofs.InstantonKnot.unitVector P`: a unit vector of the line onto which `P` projects.
* `FurtherProofs.InstantonKnot.lineMap A P P'`: the isomorphism of the fibres of a matrix between
  two lines.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsLineBy F P U`: the bundle of the line, where the
  fibres are identified by `U`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOfLine.exists_isLineBy`: existence.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsLineBy.isCovered_lineMap`: isomorphisms.
* `FurtherProofs.InstantonKnot.IsLineField.exists_lineMap_trans_eq`: the bundle of a line with
  identifications which are prescribed along pieces.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {m : ℕ}

open Classical in
/-- A unit vector of the line onto which the matrix `P` projects. -/
def unitVector (P : Matrix (Fin m) (Fin m) ℂ) : Fin m → ℂ :=
  if h : ∃ a, P a a ≠ 0 then unitColumn P h.choose else 0

theorem ProjectsOnto.projectsOnto_unitVector {P : Matrix (Fin m) (Fin m) ℂ} {s : Fin m → ℂ}
    (h : ProjectsOnto P s) : ProjectsOnto P (unitVector P) := by
  rw [unitVector, dif_pos h.exists_ne_zero]
  exact h.projectsOnto_unitColumn h.exists_ne_zero.choose_spec

/-- The isomorphism of the fibres of the bundles of two lines which belongs to a matrix that does
not map the first line to the complement of the second one. -/
def lineMap {m' : ℕ} (A : Matrix (Fin m') (Fin m) ℂ) (P : Matrix (Fin m) (Fin m) ℂ)
    (P' : Matrix (Fin m') (Fin m') ℂ) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  lineTurn (direction (∑ a, ∑ b, conj (unitVector P' a) * A a b * unitVector P b))⁻¹

theorem ProjectsOnto.lineMap_one {P : Matrix (Fin m) (Fin m) ℂ} {s : Fin m → ℂ}
    (h : ProjectsOnto P s) : lineMap 1 P P = .refl ℝ ℍ[ℝ] := by
  have h1 : ∑ a, ∑ b, conj (unitVector P a) * (1 : Matrix (Fin m) (Fin m) ℂ) a b *
      unitVector P b = 1 := by
    refine Eq.trans ?_ h.projectsOnto_unitVector.sum_eq
    simp [Matrix.one_apply, mul_comm (conj _)]
  have h2 : direction 1 = 1 := by simpa using direction_real_mul one_pos 1
  rw [lineMap, h1, h2, inv_one]
  exact LinearIsometryEquiv.ext fun p => by ext <;> simp [lineTurn_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {P : M → Matrix (Fin m) (Fin m) ℂ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {T' : MetricFrame I' N n} {j : OpenPartialHomeomorph N M}

/-- The bundle consists of the complex numbers and the lines onto which `P` projects, and `U`
identifies its fibres with the quaternions. -/
structure QuaternionBundle.IsLineBy (F : QuaternionBundle T) (P : M → Matrix (Fin m) (Fin m) ℂ)
    (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  exists_projectsOnto (x : M) : ∃ s, ProjectsOnto (P x) s
  map_mul (x : M) (p q : ℍ[ℝ]) : U x (p * q) = U x p * U x q
  isSmooth_I : F.IsSmooth fun x => U x (ofPair Complex.I 0)
  isSmooth_vector (a : Fin m) : F.IsSmooth fun x => U x (ofPair 0 (conj (unitVector (P x) a)))

namespace QuaternionBundle

variable {F : QuaternionBundle T} {F' : QuaternionBundle T'} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {U' : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {P' : N → Matrix (Fin m) (Fin m) ℂ} {m' : ℕ}
  {Q : N → Matrix (Fin m') (Fin m') ℂ} {A : Matrix (Fin m') (Fin m) ℂ}

/-- **Bundles of lines have such identifications.** -/
theorem IsOfLine.exists_isLineBy (h : F.IsOfLine P) : ∃ U, F.IsLineBy P U := by
  obtain ⟨U, s, hU, hs, hi, hf⟩ := h
  choose c hc using fun x => (hs x).exists_eq_mul (hs x).projectsOnto_unitVector
  have h1 (x : M) : lineTurn (c x) (ofPair Complex.I 0) = ofPair Complex.I 0 := by
    rw [lineTurn_ofPair, mul_zero]
  have h2 (a : Fin m) (x : M) :
      lineTurn (c x) (ofPair 0 (conj (unitVector (P x) a))) = ofPair 0 (conj (s x a)) := by
    rw [lineTurn_ofPair, hc, map_mul]
    exact congrArg (ofPair 0) (by linear_combination conj (s x a) * conj_mul_circle (c x))
  refine ⟨fun x => (lineTurn (c x)).trans (U x), fun x => ⟨s x, hs x⟩, fun x p q => ?_, ?_,
    fun a => ?_⟩
  · simp only [LinearIsometryEquiv.trans_apply, lineTurn_mul, hU]
  · simpa only [LinearIsometryEquiv.trans_apply, h1] using hi
  · simpa only [LinearIsometryEquiv.trans_apply, h2] using hf a

namespace IsLineBy

theorem isOfLine (h : F.IsLineBy P U) : F.IsOfLine P :=
  ⟨U, fun x => unitVector (P x), h.map_mul, fun x =>
    (h.exists_projectsOnto x).choose_spec.projectsOnto_unitVector, h.isSmooth_I, h.isSmooth_vector⟩

/-- **Isomorphisms**: a matrix which compares two lines gives an isomorphism of the bundles. -/
theorem isCovered_lineMap (h' : F'.IsLineBy Q U') (h : F.IsLineBy P U)
    (hj : ContMDiffOn I' I ∞ j j.source) (hA : ∀ x ∈ j.source, Q x * A * P (j x) ≠ 0) :
    F'.IsCovered F.toMetricBundle j fun x =>
      (U' x).symm.trans ((lineMap A (P (j x)) (Q x)).trans (U (j x))) := by
  have h1 := h.isOfLine.isLineField
  have h1' := h'.isOfLine.isLineField
  have hs (x : M) := (h.exists_projectsOnto x).choose_spec.projectsOnto_unitVector
  have hs' (x : N) := (h'.exists_projectsOnto x).choose_spec.projectsOnto_unitVector
  refine isCovered_lineTurn h'.map_mul hs' h'.isSmooth_I h'.isSmooth_vector h.map_mul hs
    h.isSmooth_I h.isSmooth_vector hj (R := fun x => compression A (P (j x)) (Q x))
      (fun a b x hx => ?_) fun x hx a b => ?_
  · exact (contMDiffAt_compression (fun a b => (h1.contMDiff a b).contMDiffAt.comp x
      (hj.contMDiffAt (j.open_source.mem_nhds hx))) (fun a b => (h1'.contMDiff a b).contMDiffAt)
        (hA x hx) a b).contMDiffWithinAt
  · rw [(hs (j x)).compression_apply (hs' x) (hA x hx), ← mul_assoc, ← Circle.coe_mul,
      inv_mul_cancel, Circle.coe_one, one_mul]

theorem lineMap_trans_mul (h' : F'.IsLineBy Q U') (h : F.IsLineBy P U) (x : N) (p q : ℍ[ℝ]) :
    (U' x).symm.trans ((lineMap A (P (j x)) (Q x)).trans (U (j x))) (p * q) =
      (U' x).symm.trans ((lineMap A (P (j x)) (Q x)).trans (U (j x))) p *
        (U' x).symm.trans ((lineMap A (P (j x)) (Q x)).trans (U (j x))) q := by
  obtain ⟨p, rfl⟩ := (U' x).surjective p
  obtain ⟨q, rfl⟩ := (U' x).surjective q
  simp only [← h'.map_mul, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
    lineMap, lineTurn_mul, h.map_mul]

/-- Bundles of lines agree where a matrix compares the lines and the identifications of the
fibres. -/
theorem agreesAlong_of_lineMap (h' : F'.IsLineBy Q U') (h : F.IsLineBy P U)
    (hj : T'.IsPositive T j) (hA : ∀ x ∈ j.source, Q x * A * P (j x) ≠ 0)
    (hU : ∀ x ∈ j.source, (lineMap A (P (j x)) (Q x)).trans (U (j x)) = U' x) :
    F'.AgreesAlong F.toMetricBundle j :=
  ⟨hj, (h'.isCovered_lineMap h hj.contMDiffOn hA).congr fun x hx => by
    rw [hU x hx, LinearIsometryEquiv.symm_trans_self]⟩

/-- **Uniqueness**: bundles of one line are isomorphic by the identifications of their fibres. -/
theorem isCovered (h' : F'.IsLineBy P' U') (h : F.IsLineBy P U)
    (hj : ContMDiffOn I' I ∞ j j.source) (hP : ∀ x ∈ j.source, P' x = P (j x)) :
    F'.IsCovered F.toMetricBundle j fun x => (U' x).symm.trans (U (j x)) := by
  refine (h'.isCovered_lineMap h hj (A := 1) fun x hx => ?_).congr fun x hx => ?_
  · obtain ⟨s, hs⟩ := h'.exists_projectsOnto x
    exact hP x hx ▸ hs.mul_one_mul_ne_zero
  · obtain ⟨s, hs⟩ := h'.exists_projectsOnto x
    rw [← hP x hx, hs.lineMap_one, LinearIsometryEquiv.refl_trans]

/-- Bundles of one line agree where the identifications of the fibres do so. -/
theorem agreesAlong (h' : F'.IsLineBy P' U') (h : F.IsLineBy P U) (hj : T'.IsPositive T j)
    (hP : ∀ x ∈ j.source, P' x = P (j x)) (hU : ∀ x ∈ j.source, U' x = U (j x)) :
    F'.AgreesAlong F.toMetricBundle j :=
  ⟨hj, (h'.isCovered h hj.contMDiffOn hP).congr fun x hx => by
    rw [hU x hx, LinearIsometryEquiv.symm_trans_self]⟩

/-- An isomorphic bundle belongs to the same line. -/
theorem of_isCovered (h : F.IsLineBy P U) {W : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hW : ∀ x p q, W x (p * q) = W x p * W x q) (hs : j.source = univ) (hj : ContMDiff I' I ∞ j)
    (h' : F'.IsCovered F.toMetricBundle j W) :
    F'.IsLineBy (fun x => P (j x)) fun x => (U (j x)).trans (W x).symm := by
  have key {f : M → ℍ[ℝ]} (hf : F.IsSmooth f) : F'.IsSmooth fun x => (W x).symm (f (j x)) := by
    intro l x hl
    have hk := T.mem_source_index (j x)
    have h1 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) → ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (F'.readMap F.toMetricBundle j W (T.index (j x)) l x) := contDiffAt_map_inverse _
    refine (((h1.comp_contMDiffAt (h' _ l x (hs ▸ mem_univ x) hk hl)).clm_apply
      ((hf.contMDiffAt hk).comp x (hj x))).congr_of_eventuallyEq
        (.of_forall fun y => ?_)).contMDiffWithinAt
    show F'.turn l y ((W y).symm (f (j y))) =
      ContinuousLinearMap.inverse _ (F.turn _ (j y) (f (j y)))
    rw [MetricBundle.readMap, ContinuousLinearMap.inverse_equiv]
    simp
  refine ⟨fun x => h.exists_projectsOnto (j x), fun x p q => (W x).injective ?_, key h.isSmooth_I,
    fun a => key (h.isSmooth_vector a)⟩
  simp only [LinearIsometryEquiv.trans_apply, h.map_mul, hW, LinearIsometryEquiv.apply_symm_apply]

/-- A bundle which agrees with a part of that of a line. -/
theorem of_agreesAlong (h : F.IsLineBy P U) (hs : j.source = univ)
    (h' : F'.AgreesAlong F.toMetricBundle j) :
    F'.IsLineBy (fun x => P (j x)) fun x => U (j x) := by
  have h1 := h'.isPositive.contMDiffOn
  rw [hs, contMDiffOn_univ] at h1
  exact h.of_isCovered (fun _ _ _ => rfl) hs h1 h'.isCovered

/-- The bundle over the cylinder. -/
theorem cylinder (h : F.IsLineBy P U) :
    F.cylinder.IsLineBy (fun p => P p.2) fun p => U p.2 where
  exists_projectsOnto p := h.exists_projectsOnto p.2
  map_mul p := h.map_mul p.2
  isSmooth_I k := (h.isSmooth_I k).comp contMDiff_snd.contMDiffOn fun _ hp => hp
  isSmooth_vector a k := (h.isSmooth_vector a k).comp contMDiff_snd.contMDiffOn fun _ hp => hp

end IsLineBy

end QuaternionBundle

/-- **The bundle of a line** with identifications of the fibres which are prescribed along disjoint
pieces, on which a matrix compares the lines. -/
theorem IsLineField.exists_lineMap_trans_eq [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] (h : IsLineField I P) (T : MetricFrame I M n) {κ : Type*} [Finite κ]
    {N : κ → Type*} [∀ k, TopologicalSpace (N k)] [∀ k, ChartedSpace H' (N k)]
    [∀ k, IsManifold I' ∞ (N k)] {T' : ∀ k, MetricFrame I' (N k) n}
    {F' : ∀ k, QuaternionBundle (T' k)} {j : ∀ k, OpenPartialHomeomorph (N k) M}
    (hj : ∀ k, (T' k).IsPositive T (j k))
    (hd : Pairwise (Function.onFun Disjoint fun k => (j k).target)) {m' : ℕ}
    {P' : ∀ k, N k → Matrix (Fin m') (Fin m') ℂ} {U' : ∀ k, N k → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h' : ∀ k, (F' k).IsLineBy (P' k) (U' k)) {A : Matrix (Fin m') (Fin m) ℂ}
    (hA : ∀ k, ∀ x ∈ (j k).source, P' k x * A * P (j k x) ≠ 0) :
    ∃ (T₁ : MetricFrame I M n) (F₁ : QuaternionBundle T₁) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      T.IsPositive T₁ (.refl M) ∧ F₁.IsLineBy P U ∧ ∀ k, ∀ x ∈ (j k).source,
        (lineMap A (P (j k x)) (P' k x)).trans (U (j k x)) = U' k x := by
  classical
  have := Fintype.ofFinite κ
  suffices H : ∀ B : Finset κ, ∃ (T₁ : MetricFrame I M n) (F₁ : QuaternionBundle T₁)
      (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), T.IsPositive T₁ (.refl M) ∧ F₁.IsLineBy P U ∧
        ∀ k ∈ B, ∀ x ∈ (j k).source,
          (lineMap A (P (j k x)) (P' k x)).trans (U (j k x)) = U' k x by
    obtain ⟨T₁, F₁, U, h1, h2, h3⟩ := H Finset.univ
    exact ⟨T₁, F₁, U, h1, h2, fun k => h3 k (Finset.mem_univ k)⟩
  intro B
  induction B using Finset.cons_induction with
  | empty =>
    obtain ⟨T₀, F₀, hT₀, hF₀⟩ := h.exists_isOfLine T
    obtain ⟨U, hU⟩ := hF₀.exists_isLineBy
    exact ⟨T₀, F₀, U, hT₀.isPositive.symm, hU, fun k hk => absurd hk (Finset.notMem_empty k)⟩
  | cons l B hl ih =>
    obtain ⟨T₀, F₀, U₀, hT₀, hF₀, hB⟩ := ih
    have hj₀ := (hj l).trans hT₀
    rw [OpenPartialHomeomorph.trans_refl] at hj₀
    obtain ⟨F₁, U₁, hc₁, hm₁, hj₁, hn₁, -⟩ :=
      QuaternionBundle.exists_agreesAlong hj₀ ((h' l).lineMap_trans_mul hF₀)
        ((h' l).isCovered_lineMap hF₀ hj₀.contMDiffOn (hA l))
    refine ⟨T₀, F₁, fun x => (U₀ x).trans (U₁ x), hT₀, ?_, fun k hk x hx => ?_⟩
    · exact hF₀.of_isCovered (j := .refl M) (fun x p q => (U₁ x).injective (by simp [hm₁])) rfl
        contMDiff_id (hc₁.symm contMDiff_id.contMDiffOn)
    · rcases Finset.mem_cons.1 hk with rfl | hk
      · beta_reduce
        rw [hj₁ x hx]
        exact LinearIsometryEquiv.ext fun p => by simp
      · have hkl : k ≠ l := fun h => hl (h ▸ hk)
        beta_reduce
        rw [hn₁ _ (disjoint_left.1 (hd hkl) ((j k).map_source hx)), ← hB k hk x hx]
        rfl

/-- **The bundle of a line** with identifications of the fibres which are prescribed along disjoint
pieces. -/
theorem IsLineField.exists_isLineBy [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    (h : IsLineField I P) (T : MetricFrame I M n) {κ : Type*} [Finite κ] {N : κ → Type*}
    [∀ k, TopologicalSpace (N k)] [∀ k, ChartedSpace H' (N k)] [∀ k, IsManifold I' ∞ (N k)]
    {T' : ∀ k, MetricFrame I' (N k) n} {F' : ∀ k, QuaternionBundle (T' k)}
    {j : ∀ k, OpenPartialHomeomorph (N k) M} (hj : ∀ k, (T' k).IsPositive T (j k))
    (hd : Pairwise (Function.onFun Disjoint fun k => (j k).target))
    {P' : ∀ k, N k → Matrix (Fin m) (Fin m) ℂ} {U' : ∀ k, N k → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h' : ∀ k, (F' k).IsLineBy (P' k) (U' k)) (hP : ∀ k, ∀ x ∈ (j k).source, P' k x = P (j k x)) :
    ∃ (T₁ : MetricFrame I M n) (F₁ : QuaternionBundle T₁) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      T.IsPositive T₁ (.refl M) ∧ F₁.IsLineBy P U ∧
        ∀ k, ∀ x ∈ (j k).source, U (j k x) = U' k x := by
  obtain ⟨T₁, F₁, U, h1, h2, h3⟩ := h.exists_lineMap_trans_eq T hj hd h' (A := 1) fun k x hx => by
    obtain ⟨s, hs⟩ := (h' k).exists_projectsOnto x
    exact hP k x hx ▸ hs.mul_one_mul_ne_zero
  refine ⟨T₁, F₁, U, h1, h2, fun k x hx => ?_⟩
  obtain ⟨s, hs⟩ := (h' k).exists_projectsOnto x
  rw [← h3 k x hx, ← hP k x hx, hs.lineMap_one, LinearIsometryEquiv.refl_trans]

end FurtherProofs.InstantonKnot
