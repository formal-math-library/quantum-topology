/-
Isomorphisms of glued bundles over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Reidentify
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CarriedChange
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.GluedConnections
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Isomorphic

/-!
# Isomorphisms of glued bundles

Two bundles over an orbifold are glued from the same two parts by different sections.  Sections over
the two parts which match are an isomorphism of the glued bundles.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.AreIsomorphicAlong.trans`: composites.
* `FurtherProofs.Orbifold.QuaternionBundle.AreIsomorphicAlong.symm`: inverses.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isBundleMap_conj`: conjugation with a section.
* `FurtherProofs.Orbifold.QuaternionBundle.IsGlued.areIsomorphicAlong`: **glued bundles**.
-/

open scoped Manifold Quaternion Topology
open Set Filter
open FarTopology.Excision.ParallelFrame (unit_mul_star)
open FurtherProofs.InstantonKnot.Official (conjugation)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T T₁ T₂ T₃ : MetricFrame I M 4} {F : QuaternionBundle T}
  {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂} {F₃ : QuaternionBundle T₃} {C : Set M}

/-- **Composites of isomorphisms** which are gauge transformations near `C`. -/
theorem AreIsomorphicAlong.trans (h : F.AreIsomorphicAlong C F₁ F₂)
    (h' : F.AreIsomorphicAlong C F₂ F₃) : F.AreIsomorphicAlong C F₁ F₃ := by
  obtain ⟨U, b, g, hU, hg⟩ := h
  obtain ⟨U', b', g', hU', hg'⟩ := h'
  have h1 := hU.trans hU'
  simp only [OpenPartialHomeomorph.refl_trans, mul_one] at h1
  refine ⟨_, _, g * g', h1, ?_⟩
  filter_upwards [hg, hg'] with x ⟨⟨h1, h2⟩, h3⟩ ⟨⟨h4, h5⟩, h6⟩
  refine ⟨⟨isSmoothAt_mul h1 h4, by simp [h2, h5]⟩, fun q => ?_⟩
  simp [h3, h6, mul_assoc]

variable [I.Boundaryless]

/-- **Inverses of isomorphisms** which are gauge transformations near `C`. -/
theorem AreIsomorphicAlong.symm (h : F.AreIsomorphicAlong C F₁ F₂) :
    F.AreIsomorphicAlong C F₂ F₁ := by
  obtain ⟨U, b, g, hU, hg⟩ := h
  have h1 := hU.symm hU.isPositive
  simp only [inv_one] at h1
  refine ⟨_, _, fun x => (g x)⁻¹, h1, ?_⟩
  filter_upwards [hg] with x ⟨⟨h1, h2⟩, h3⟩
  have h0 : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [h2])
  refine ⟨⟨isSmoothAt_inv h1 h0, by simp [h2]⟩, fun q => ?_⟩
  refine (LinearIsometryEquiv.symm_apply_eq _).2 ?_
  show q = U x _
  simp [h3, mul_assoc, h0]

/-- **Conjugation with a section over an open set** is a map of bundles there. -/
theorem exists_isBundleMap_conj {O : Set M} (hO : IsOpen O) {g : M → ℍ[ℝ]}
    (hg : ∀ x ∈ O, F.IsSmoothAt g x ∧ ‖g x‖ = 1) :
    ∃ (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b : M → FormSpace),
      F.IsBundleMap F (.ofSet O hO) U (fun _ => 1) b ∧ ∀ x ∈ O, ∀ q, U x q = (g x)⁻¹ * q * g x := by
  classical
  have h0 {x : M} (hx : x ∈ O) : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [(hg x hx).2])
  have hu (x : M) : ‖if x ∈ O then g x else 1‖ = 1 := by
    split_ifs with h
    exacts [(hg x h).2, norm_one]
  let U (x : M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := (conjugation _ (hu x)).symm
  have hU {x : M} (hx : x ∈ O) (q : ℍ[ℝ]) : U x q = (g x)⁻¹ * q * g x := by
    show star (if x ∈ O then g x else 1) * q * (if x ∈ O then g x else 1) = _
    rw [if_pos hx, inv_eq_of_mul_eq_one_right (unit_mul_star (hg x hx).2).1]
  have h1 (x : M) : T.cover.derivMatrix T.cover id (lift x) = 1 := by
    refine T.cover.eq_of_sum_smul_frame_eq (x := lift x) fun i => ?_
    have h2 : ∑ j, (1 : Matrix (Fin 4) (Fin 4) ℝ) i j • T.cover.frame j (lift x) =
      T.cover.frame i (lift x) := by simp [Matrix.one_apply]
    exact (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T.cover T.cover _ _ i).symm.trans
      ((congrArg (fun L : E →L[ℝ] E => L (T.cover.frame i (lift x))) mfderiv_id).trans h2.symm)
  have h2 : F.cover.IsCovered F.cover (.ofSet (proj ⁻¹' O) (hO.preimage continuous_proj))
      (U ∘ proj) := InstantonKnot.MetricBundle.isCovered_of_forall fun φ y hy hφ => by
    have h3 : F.onCover.IsSmoothAt (g ∘ proj) y := MetricBundle.isSmoothAt_proj.1 (hg _ hy).1
    have h4 := InstantonKnot.QuaternionBundle.isSmoothAt_inv h3 (h0 hy)
    refine (InstantonKnot.QuaternionBundle.isSmoothAt_mul
      (InstantonKnot.QuaternionBundle.isSmoothAt_mul h3 hφ) h4).congr_of_eventuallyEq ?_
    filter_upwards [(hO.preimage continuous_proj).mem_nhds hy] with z hz
    refine (LinearIsometryEquiv.symm_apply_eq _).2 ?_
    rw [Function.comp_apply, hU hz]
    simp [mul_assoc, h0 hz]
  obtain ⟨b, hb⟩ := exists_isBundleMap_of_derivMatrix (F := F) (F' := F) (j := .ofSet O hO) (U := U)
    (B := fun _ => 1) (MetricFrame.isPositive_of_det_pos fun x hx =>
      ⟨_, isLift_ofSet hO hx, by simp [h1]⟩) (fun x => InstantonKnot.conjugation_symm_mul _)
        fun x hx => ⟨_, U ∘ proj, ⟨isLift_ofSet hO hx, h2, fun _ _ => rfl⟩, h1 x⟩
  exact ⟨U, b, hb, fun x hx => hU hx⟩

/-- **Isomorphisms of glued bundles** come from sections over both parts which match. -/
theorem IsGlued.areIsomorphicAlong {O O' : Set M} {v v' : M → ℍ[ℝ]}
    {V V' : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b b' c c' : M → FormSpace} (h : F₁.IsGlued F O O' v V b b')
    (h' : F₂.IsGlued F O O' v' V' c c') {g g' : M → ℍ[ℝ]}
    (hg : ∀ x ∈ O, F.IsSmoothAt g x ∧ ‖g x‖ = 1) (hg' : ∀ x ∈ O', F.IsSmoothAt g' x ∧ ‖g' x‖ = 1)
    (hgg : ∀ x ∈ O ∩ O', g x * v' x = v x * g' x) (hC : C ⊆ O) : F.AreIsomorphicAlong C F₁ F₂ := by
  obtain ⟨U, a, hU, hUg⟩ := exists_isBundleMap_conj h.isOpen hg
  obtain ⟨U', a', hU', hUg'⟩ := exists_isBundleMap_conj h.isOpen' hg'
  have h1 := h.isBundleMap.trans (hU.trans (h'.isBundleMap.symm h'.isBundleMap.isPositive))
  have h2 := h.isBundleMap'.trans (hU'.trans (h'.isBundleMap'.symm h'.isBundleMap'.isPositive))
  have h3 {x : M} (hx : x ∈ O) (hx' : x ∈ O') : (V x).trans ((U' x).trans (V' x).symm) = U x := by
    refine LinearIsometryEquiv.ext fun q => (LinearIsometryEquiv.symm_apply_eq _).2 ?_
    have h4 := hgg x ⟨hx, hx'⟩
    show U' x (V x q) = V' x (U x q)
    rw [h'.apply_eq _ hx hx', hUg x hx, hUg' x hx', h.apply_eq _ hx hx']
    calc (g' x)⁻¹ * ((v x)⁻¹ * q * v x) * g' x = (v x * g' x)⁻¹ * q * (v x * g' x) := by
          simp only [mul_inv_rev, mul_assoc]
      _ = (v' x)⁻¹ * ((g x)⁻¹ * q * g x) * v' x := by
          rw [← h4]
          simp only [mul_inv_rev, mul_assoc]
  classical
  set Ψ : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := fun x => if x ∈ O then U x else
    (V x).trans ((U' x).trans (V' x).symm)
  have hΨ {x : M} (hx : x ∈ O) : Ψ x = U x := if_pos hx
  have h4 (x : M) : ∃ i W B b, F₁.IsBundleMap F₂ i W B b ∧ x ∈ i.source ∧ B x = 1 ∧
      ∀ y ∈ i.source, i y = y ∧ Ψ y = W y := by
    obtain hx | hx := h.union_eq.ge (mem_univ x)
    · exact ⟨_, _, _, _, h1, ⟨hx, hx, hx⟩, by simp, fun y hy => ⟨rfl, hΨ hy.1⟩⟩
    · refine ⟨_, _, _, _, h2, ⟨hx, hx, hx⟩, by simp, fun y hy => ⟨rfl, ?_⟩⟩
      by_cases hy' : y ∈ O
      exacts [(hΨ hy').trans (h3 hy' hy.1).symm, if_neg hy']
  obtain ⟨a, ha⟩ := exists_isBundleMap_of_forall (F := F₁) (G := F₂) (j := .refl M) (U := Ψ)
    (fun x p q => by
      obtain ⟨i, W, B, b, h5, hx, -, h6⟩ := h4 x
      simp only [(h6 x hx).2, h5.map_mul]) fun x _ => by
      obtain ⟨i, W, B, b, h5, hx, hB, h6⟩ := h4 x
      exact ⟨i, W, B, b, h5, hx, hB, fun y hy => ⟨mem_univ y, (h6 y hy).1.symm, (h6 y hy).2⟩⟩
  refine ⟨Ψ, a, g, ha, ?_⟩
  filter_upwards [h.isOpen.mem_nhdsSet.2 hC] with x hx
  exact ⟨hg x hx, fun q => by rw [hΨ hx, hUg x hx]⟩

end FurtherProofs.Orbifold.QuaternionBundle
