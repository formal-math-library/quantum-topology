/-
Isometries with disjoint images as identifications.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapChange
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExistsBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.MeasurableMap

/-!
# Frames and fibres which are carried over from several pieces

Several isometries with disjoint images, which are covered by isomorphisms of bundles, may be made
the identity on the frames and on the fibres at the same time.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_forall_isBundleMap`
-/

open scoped Manifold ContDiff Quaternion Topology MeasureTheory Matrix
open Set Manifold Function

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}

/-- A function which is measurable on disjoint sets, and constant off them, is measurable. -/
private theorem measurable_of_forall_eq {κ α V : Type*} [Fintype κ] [MeasurableSpace α]
    [AddCommGroup V] [MeasurableSpace V] [MeasurableAdd₂ V] [MeasurableSub₂ V] {s : κ → Set α}
    (hd : Pairwise (onFun Disjoint s)) {f : κ → α → V} {g : α → V} {c : V}
    (hm : ∀ k, Measurable (f k)) (hf : ∀ k, ∀ x ∉ s k, f k x = c) (hg : ∀ k, ∀ x ∈ s k, g x = f k x)
    (hg' : ∀ x, (∀ k, x ∉ s k) → g x = c) : Measurable g := by
  have h : g = fun x => c + ∑ k, (f k x - c) := funext fun x => by
    by_cases h : ∃ k, x ∈ s k
    · obtain ⟨k, hk⟩ := h
      rw [Fintype.sum_eq_single k fun l hl => sub_eq_zero.2
        (hf l x fun hx => (hd hl).le_bot ⟨hx, hk⟩), hg k x hk, add_sub_cancel]
    · rw [not_exists] at h
      rw [hg' x h, Fintype.sum_eq_zero _ fun k => sub_eq_zero.2 (hf k x (h k)), add_zero]
  rw [h]
  exact measurable_const.add (Finset.measurable_sum _ fun k _ => (hm k).sub measurable_const)

section One

variable {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {F : QuaternionBundle T} {T' : MetricFrame I' X' n} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X} {U U₁ : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {B B₁ : X' → Matrix (Fin n) (Fin n) ℝ} {b : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- The isomorphisms and the matrices of a map of bundles matter only on its domain. -/
theorem IsBundleMap.congr (h : F'.IsBundleMap F j U B b)
    (hU : ∀ x ∈ j.source, U₁ x = U x ∧ B₁ x = B x)
    (hmul : ∀ x p q, U₁ x (p * q) = U₁ x p * U₁ x q) : F'.IsBundleMap F j U₁ B₁ b where
  exists_lift {x} hx := by
    obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
    refine ⟨e, W, C, c, he.toIsLift, he.isBundleMap, fun {y} hy hy' => ?_⟩
    rw [(hU _ (he.proj_mem_source hy)).1, (hU _ (he.proj_mem_source hy)).2]
    exact he.apply_eq hy hy'
  map_mul := hmul
  re_eq_zero := h.re_eq_zero

end One

variable [I'.Boundaryless]
  {κ : Type*} [Finite κ] {X' : κ → Type*} [∀ k, TopologicalSpace (X' k)]
  [∀ k, OrbifoldSpace I' (X' k)] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
  {T' : ∀ k, MetricFrame I' (X' k) n} {F' : ∀ k, QuaternionBundle (T' k)}
  {j : ∀ k, OpenPartialHomeomorph (X' k) X} {U : ∀ k, X' k → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **Identifications of several pieces.**  After a change of the frames and of the fibres the
isometries `j k` are given by the identity of the frames and of the fibres.  At regular points the
change of the fibres is the inverse of the isomorphism `U k`. -/
theorem exists_forall_isBundleMap (hj : ∀ k, (T' k).IsIsometry T (j k))
    (hmul : ∀ k x p q, U k x (p * q) = U k x p * U k x q)
    (hU : ∀ k, (F' k).toMetricBundle.IsCovered F.toMetricBundle (j k) (U k))
    (hd : Pairwise (onFun Disjoint fun k => (j k).target)) :
    ∃ (S : X → Matrix (Fin n) (Fin n) ℝ)
      (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
      (hm : ∀ i l, Measurable[borel X] fun x => S x i l) (R : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (hR : ∀ k p, @Measurable (Cover I X) ℍ[ℝ] (borel _) (borel ℍ[ℝ]) fun y =>
        F.cover.turn k y ((R (proj y)).symm p))
      (hRm : ∀ x p q, R x (p * q) = R x p * R x q),
      (∀ k, ∃ b, (F' k).IsBundleMap (F.regauge hS hm R hR hRm) (j k) (fun _ => .refl ℝ ℍ[ℝ])
        (fun _ => 1) b) ∧
      (∀ k (z : Cover I' (X' k)), z ∈ regular → proj z ∈ (j k).source →
        R (j k (proj z)) = (U k (proj z)).symm) ∧
      ∀ x, (∀ k, x ∉ (j k).target) → S x = 1 ∧ R x = .refl ℝ ℍ[ℝ] := by
  classical
  cases nonempty_fintype κ
  choose S₀ R₀ hS₀ hR₀ hlift hreg hoff using fun k => (hU k).exists_measurable (hj k)
  -- the isomorphisms are multiplicative
  have hmul₀ (k : κ) (x : X) (p q : ℍ[ℝ]) : R₀ k x (p * q) = R₀ k x p * R₀ k x q := by
    by_cases hx : x ∈ (j k).target
    · obtain ⟨z, hz, rfl⟩ : ∃ z ∈ (j k).source, j k z = x :=
        ⟨(j k).symm x, (j k).map_target hx, (j k).right_inv hx⟩
      obtain ⟨e, W, he, -⟩ := hlift k z hz
      have h1 := map_mul_of_isCoveredLift he (fun y hy hr p q => by
        rw [comp_apply, hreg k y hr (he.proj_mem_source hy), hmul]) he.lift_mem_source p q
      rwa [he.apply_eq he.lift_mem_source (mem_insert _ _), proj_lift] at h1
    · rw [(hoff k x hx).2]
      rfl
  choose b hb using fun k => exists_isBundleMap_of_derivMatrix (U := R₀ k ∘ j k) (B := S₀ k ∘ j k)
    (hj k).isPositive (fun x => hmul₀ k (j k x)) (hlift k)
  let S (x : X) : Matrix (Fin n) (Fin n) ℝ :=
    if h : ∃ k, x ∈ (j k).target then S₀ h.choose x else 1
  let R (x : X) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
    if h : ∃ k, x ∈ (j k).target then (R₀ h.choose x).symm else .refl ℝ ℍ[ℝ]
  have h1 {k : κ} {x : X} (hx : x ∈ (j k).target) : S x = S₀ k x ∧ R x = (R₀ k x).symm := by
    have h : ∃ k, x ∈ (j k).target := ⟨k, hx⟩
    have hk : h.choose = k := by_contra fun hk => (hd hk).le_bot ⟨h.choose_spec, hx⟩
    simp only [S, R, dif_pos h, hk, and_self]
  have h2 {x : X} (hx : ∀ k, x ∉ (j k).target) : S x = 1 ∧ R x = .refl ℝ ℍ[ℝ] := by
    have h : ¬∃ k, x ∈ (j k).target := not_exists.2 hx
    simp only [S, R, dif_neg h, and_self]
  have hS (x : X) : S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
    by_cases h : ∃ k, x ∈ (j k).target
    · obtain ⟨k, hk⟩ := h
      exact (h1 hk).1 ▸ (hS₀ k).1 x
    · exact (h2 (not_exists.1 h)).1 ▸ one_mem _
  have hRm (x : X) (p q : ℍ[ℝ]) : R x (p * q) = R x p * R x q := by
    by_cases h : ∃ k, x ∈ (j k).target
    · obtain ⟨k, hk⟩ := h
      rw [(h1 hk).2]
      exact (R₀ k x).injective (by simp [hmul₀])
    · rw [(h2 (not_exists.1 h)).2]
      rfl
  borelize X ℍ[ℝ]
  have hm (i l : Fin n) : Measurable fun x => S x i l :=
    measurable_of_forall_eq hd (c := (1 : Matrix (Fin n) (Fin n) ℝ) i l) (fun k => (hS₀ k).2 i l)
      (fun k x hx => by rw [(hoff k x hx).1]) (fun k x hx => by rw [(h1 hx).1])
      fun x hx => by rw [(h2 hx).1]
  have hR (p : ℍ[ℝ]) : Measurable fun x => (R x).symm p :=
    measurable_of_forall_eq hd (c := p) (fun k => hR₀ k p)
      (fun k x hx => by rw [(hoff k x hx).2]; rfl) (fun k x hx => by rw [(h1 hx).2]; rfl)
      fun x hx => by rw [(h2 hx).2]; rfl
  borelize (Cover I X)
  refine ⟨S, hS, hm, R, fun k p => (F.cover.stronglyMeasurable_turn k
    ((hR p).comp continuous_proj.measurable).stronglyMeasurable).measurable, hRm, fun k =>
      ⟨b k, ((hb k).regauge hS hm _ hRm).congr (fun x hx => ?_) fun _ _ _ => rfl⟩,
    fun k z hz hx => ?_, fun x hx => h2 hx⟩
  · have h3 := (h1 ((j k).map_source hx))
    rw [h3.1, h3.2]
    exact ⟨(LinearIsometryEquiv.self_trans_symm _).symm, ((Matrix.mem_orthogonalGroup_iff _ _).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 ((hS₀ k).1 (j k x))).1).symm⟩
  · rw [(h1 ((j k).map_source hx)).2, hreg k z hz hx]

end FurtherProofs.Orbifold.QuaternionBundle
