/-
Metrics and connections over orbifolds which are prescribed along a piece with other fibres.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Fibres
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PieceFibres
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Prescribed
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.RegaugeIdentification

/-!
# Prescribed metrics and connections, and isomorphisms of the fibres

Let a bundle over an orbifold be isomorphic to another one along an open piece.  Then there are a
metric and a connection on it which are those of the other bundle near a given closed part of the
piece, if the fibres are identified anew there.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isIdentification_restrOpen`.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isIdentification_restrOpen_of_trans`: nothing
  changes where the bundle is already that of the piece.
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X}

/-- **A metric and a connection which are prescribed along a piece**, where the fibres are
identified by the isometries `U`.  Nothing changes over `D`, where the bundle is already that of the
piece. -/
theorem QuaternionBundle.exists_isIdentification_restrOpen_of_trans
    {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hj : T'.IsPositive T j) (hU : ∀ x p q, U x (p * q) = U x p * U x q)
    (hF : F'.IsCovered F.toMetricBundle j U) {D : Set X} (hD : IsOpen D)
    (h : F'.toMetricBundle.IsIdentification F.toMetricBundle (j.trans (.ofSet D hD)))
    (hUD : ∀ x ∈ j.source, j x ∈ D → U x = .refl ℝ ℍ[ℝ]) {C : Set X} (hC : IsClosed C)
    (hCj : C ⊆ j.target) :
    ∃ (T₁ : MetricFrame I X n) (F₁ : QuaternionBundle T₁) (V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (s : Set X')
      (hs : IsOpen s), T₁.IsPositive T (.refl X) ∧ (∀ x p q, V x (p * q) = V x p * V x q) ∧
        F.IsCovered F₁.toMetricBundle (.refl X) V ∧ (∀ x ∈ D, V x = .refl ℝ ℍ[ℝ]) ∧
        EqOnRegular I' (fun x => V (j x)) (fun x => (U x).symm) j.source ∧
        C ⊆ (j.restrOpen s hs).target ∧
        F'.toMetricBundle.IsIdentification F₁.toMetricBundle (j.restrOpen s hs) ∧
        F.toMetricBundle.IsIdentification F₁.toMetricBundle (OpenPartialHomeomorph.ofSet D hD) := by
  obtain ⟨R, hR, hRm, h3, hRU, h4⟩ := exists_isCovered_regauge hU hF hD h.isCovered
    fun z _ hz hz' => hUD _ hz hz'
  have h5 := T.isPositive_regauge (S := fun _ => 1) (fun _ => one_mem _) fun _ _ => measurable_const
  have h6 := F.toMetricBundle.isIdentification_refl.isCovered.regauge (S := fun _ => 1)
    (fun _ => one_mem _) (fun _ _ => measurable_const) hR
  have h7 := MetricBundle.isIdentification_regauge (F := F.toMetricBundle) (S := fun _ => 1)
    (hS := fun _ => one_mem _) (hm := fun _ _ => measurable_const) (hU := hR) hD fun x hx =>
      ⟨rfl, h4 x hx⟩
  have h8 := hj.trans h5
  rw [OpenPartialHomeomorph.trans_refl] at h8
  obtain ⟨T₁, F₁, s, hs, D', hD', ⟨hT₁, hF₁⟩, hCs, -, hDD, h9, h10⟩ :=
    exists_isIdentification_of_trans h8 h3 hC hCj hD ((h.trans h7).of_eqOnSource
      ⟨(inter_eq_left.2 fun _ hx => hx.2).symm, fun _ _ => rfl⟩)
  have h11 := hT₁.trans h5.symm
  have h12 := h6.trans hF₁
  rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] at h11
  rw [OpenPartialHomeomorph.trans_refl] at h12
  refine ⟨T₁, F₁, R, s, hs, h11, hRm, h12, h4, hRU, hCs, h9, (h7.trans h10).of_eqOnSource ?_⟩
  rw [OpenPartialHomeomorph.ofSet_trans_ofSet]
  exact ⟨(inter_eq_left.2 hDD).symm, fun _ _ => rfl⟩

/-- **A metric and a connection which are prescribed along a piece**, where the fibres are
identified by the isometries `U`.  Far from the given closed part of the piece nothing changes. -/
theorem QuaternionBundle.exists_isIdentification_restrOpen {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hj : T'.IsPositive T j) (hU : ∀ x p q, U x (p * q) = U x p * U x q)
    (hF : F'.IsCovered F.toMetricBundle j U) {C : Set X} (hC : IsClosed C) (hCj : C ⊆ j.target) :
    ∃ (T₁ : MetricFrame I X n) (F₁ : QuaternionBundle T₁) (V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (s : Set X')
      (hs : IsOpen s) (D : Set X) (hD : IsOpen D), T₁.IsPositive T (.refl X) ∧
        (∀ x p q, V x (p * q) = V x p * V x q) ∧ F.IsCovered F₁.toMetricBundle (.refl X) V ∧
        (∀ x ∈ D, V x = .refl ℝ ℍ[ℝ]) ∧ EqOnRegular I' (fun x => V (j x)) (fun x => (U x).symm) s ∧
        C ⊆ (j.restrOpen s hs).target ∧ j.targetᶜ ⊆ D ∧
        F'.toMetricBundle.IsIdentification F₁.toMetricBundle (j.restrOpen s hs) ∧
        F.toMetricBundle.IsIdentification F₁.toMetricBundle (OpenPartialHomeomorph.ofSet D hD) := by
  obtain ⟨φ, hφ, h0, h1, -⟩ := exists_isSmoothFunction_zero_one_nhds I
    j.open_target.isClosed_compl hC (disjoint_compl_left_iff_subset.2 hCj)
  have hO : IsOpen {x | 1 / 2 < φ x} := isOpen_lt continuous_const hφ.continuous
  have hD : IsOpen {x | φ x < 1 / 2} := isOpen_lt hφ.continuous continuous_const
  set O := {x | 1 / 2 < φ x}
  set D := {x | φ x < 1 / 2}
  have hCO : C ⊆ O := fun x hx => by
    have h2 := h1.self_of_nhdsSet x hx
    show 1 / 2 < φ x
    rw [h2]
    norm_num
  have hDj : j.targetᶜ ⊆ D := fun x hx => by
    have h2 := h0.self_of_nhdsSet x hx
    show φ x < 1 / 2
    rw [h2]
    norm_num
  have hOs := j.isOpen_inter_preimage hO
  have h2 {x : X'} (hx : x ∈ (j.restrOpen _ hOs).source) : j x ∉ D := fun h =>
    lt_asymm (show φ (j x) < 1 / 2 from h) hx.2.2
  obtain ⟨T₁, F₁, V, s, hs, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    exists_isIdentification_restrOpen_of_trans (F := F) (F' := F') (hj.restrOpen hOs) hU
      (fun x hx => by
        obtain ⟨e, W, he⟩ := hF x hx.1
        exact ⟨_, W, he.toIsLift.restrOpen hOs hx.2, fun k l y hy => he.isCovered k l y hy.1,
          fun hy => he.apply_eq hy.1⟩) hD (fun x hx => absurd hx.2 (h2 hx.1))
      (fun x hx hx' => absurd hx' (h2 hx)) hC fun x hx => ⟨hCj hx, j.map_target (hCj hx), by
        rw [mem_preimage, j.right_inv (hCj hx)]
        exact hCO hx⟩
  exact ⟨T₁, F₁, V, _, hOs.inter hs, D, hD, h3, h4, h5, h6,
    fun z hz hx => h7 z hz ⟨hx.1.1, hx.1⟩,
    fun x hx => ⟨hCj hx, (h8 hx).1.2, (h8 hx).2⟩, hDj,
    h9.of_eqOnSource ⟨(inter_assoc ..).symm, fun _ _ => rfl⟩, h10⟩

end FurtherProofs.Orbifold
