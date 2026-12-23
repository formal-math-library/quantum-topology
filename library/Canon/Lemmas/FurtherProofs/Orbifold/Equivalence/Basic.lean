/-
Equivalences of bundles over orbifolds which are isometric far out.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapFields
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExistsBundleMap

/-!
# Equivalences of bundles over orbifolds

Two orbifolds with bundles of quaternion algebras are equivalent if there is a homeomorphism which
lifts to diffeomorphisms, keeps the orientation and is covered by an isomorphism of the bundles.  It
need not keep metrics and connections, but off a compact set it does.  Connections are carried back
along equivalences.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence F' F j U K`: the homeomorphism `j` and
  the isomorphisms `U` of the fibres are an equivalence, which is an isometry off `K`.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.matrix`: the derivative in the frames.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.shift`: the difference of the reference
  connections.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.carry`: the connections which correspond.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.isBundleMap`: equivalences are maps of
  bundles.
* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.carry_eq`: off `K` connections do not
  change.
-/

open scoped Quaternion
open Set
open FurtherProofs.InstantonKnot (formMap formMap_formMap formMap_one_id)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n}

/-- The homeomorphism `j` and the isomorphisms `U` of the fibres are an equivalence of the bundles.
Off the compact set `K` they keep the metric and the connection. -/
structure IsEquivalence (F' : QuaternionBundle T') (F : QuaternionBundle T)
    (j : OpenPartialHomeomorph X' X) (U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (K : Set X') : Prop where
  source_eq : j.source = univ
  target_eq : j.target = univ
  isPositive : T'.IsPositive T j
  isCovered : F'.toMetricBundle.IsCovered F.toMetricBundle j U
  map_mul (x : X') (p q : ℍ[ℝ]) : U x (p * q) = U x p * U x q
  isCompact : IsCompact K
  isIdentification : F'.toMetricBundle.IsIdentification F.toMetricBundle (j.restr Kᶜ)
  lift_eq {x : X'} : x ∉ K → U x = .refl ℝ ℍ[ℝ]

namespace IsEquivalence

variable {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph X' X}
  {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {K : Set X'} (h : F'.IsEquivalence F j U K) {x : X'}
include h

theorem mem_source (x : X') : x ∈ j.source := h.source_eq ▸ mem_univ x

theorem mem_target (y : X) : y ∈ j.target := h.target_eq ▸ mem_univ y

/-- The homeomorphism. -/
def homeomorph : X' ≃ₜ X where
  toFun := j
  invFun := j.symm
  left_inv x := j.left_inv (h.mem_source x)
  right_inv y := j.right_inv (h.mem_target y)
  continuous_toFun := continuousOn_univ.1 (h.source_eq ▸ j.continuousOn)
  continuous_invFun := continuousOn_univ.1 (h.target_eq ▸ j.symm.continuousOn)

theorem symm_apply_apply (x : X') : j.symm (j x) = x := h.homeomorph.symm_apply_apply x

theorem apply_symm_apply (y : X) : j (j.symm y) = y := h.homeomorph.apply_symm_apply y

theorem continuous : Continuous j := h.homeomorph.continuous

/-- **The inverse of an equivalence** is one. -/
theorem symm [T2Space X] [T2Space X'] :
    F.IsEquivalence F' j.symm (fun y => (U (j.symm y)).symm) (j '' K) where
  source_eq := h.target_eq
  target_eq := h.source_eq
  isPositive := h.isPositive.symm
  isCovered := h.isCovered.symm
  map_mul y p q := (U (j.symm y)).injective (by simp [h.map_mul])
  isCompact := h.isCompact.image h.continuous
  isIdentification := h.isIdentification.symm.of_eqOnSource
    ⟨by
      have h1 : IsOpen (j '' K)ᶜ := (h.isCompact.image h.continuous).isClosed.isOpen_compl
      have h2 : IsOpen Kᶜ := h.isCompact.isClosed.isOpen_compl
      ext y
      simp only [OpenPartialHomeomorph.restr_source, OpenPartialHomeomorph.symm_source,
        OpenPartialHomeomorph.restr_target, h1.interior_eq, h2.interior_eq, mem_inter_iff]
      refine and_congr_right fun hy => not_congr ?_
      exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (h.symm_apply_apply x).symm ▸ hx,
        fun hy' => ⟨_, hy', h.apply_symm_apply y⟩⟩, fun _ _ => rfl⟩
  lift_eq {y} hy := by
    rw [h.lift_eq fun hy' => hy ⟨_, hy', h.apply_symm_apply y⟩]
    rfl

private theorem exists_matrix [T2Space X'] [I'.Boundaryless] : ∃ B b, F'.IsBundleMap F j U B b ∧ ∀ x
    ∉ K, B x = 1
    ∧ b x = 0 := by
  obtain ⟨B, b, h1, h2⟩ := exists_isBundleMap h.isPositive h.map_mul h.isCovered
  have hK := h.isCompact.isClosed.isOpen_compl.interior_eq
  exact ⟨B, b, h1, fun x hx => h2 (interior Kᶜ) isOpen_interior h.isIdentification
    (fun x hx => h.lift_eq (interior_subset hx)) x ⟨h.mem_source x, hK.symm ▸ hx⟩⟩

/-- The matrices of the derivative in the frames. -/
def matrix [T2Space X'] [I'.Boundaryless] : X' → Matrix (Fin n) (Fin n) ℝ := h.exists_matrix.choose

/-- The difference of the reference connection and the one which is carried back. -/
def shift [T2Space X'] [I'.Boundaryless] : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
    h.exists_matrix.choose_spec.choose

/-- **Equivalences are maps of bundles.** -/
theorem isBundleMap [T2Space X'] [I'.Boundaryless] : F'.IsBundleMap F j U h.matrix h.shift :=
  h.exists_matrix.choose_spec.choose_spec.1

theorem matrix_eq_one [T2Space X'] [I'.Boundaryless] (hx : x ∉ K) : h.matrix x = 1 :=
  (h.exists_matrix.choose_spec.choose_spec.2 x hx).1

theorem shift_eq_zero [T2Space X'] [I'.Boundaryless] (hx : x ∉ K) : h.shift x = 0 :=
  (h.exists_matrix.choose_spec.choose_spec.2 x hx).2

/-- The derivatives keep the orientation. -/
theorem det_matrix_pos [T2Space X'] [I'.Boundaryless] (x : X') : 0 < (h.matrix x).det :=
  h.isBundleMap.det_pos h.isPositive (h.mem_source x)

/-- The connections which correspond. -/
def carry [T2Space X'] [I'.Boundaryless] : (X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) ≃
    (X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]) where
  toFun A x := formMap (h.matrix x) (U x).symm (A (j x)) + h.shift x
  invFun A y := formMap (h.matrix (j.symm y))⁻¹ (U (j.symm y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
    (A (j.symm y) - h.shift (j.symm y))
  left_inv A := funext fun y => by
    beta_reduce
    rw [add_sub_cancel_right, formMap_formMap,
      Matrix.nonsing_inv_mul _ (h.det_matrix_pos _).ne'.isUnit, h.apply_symm_apply]
    simp
  right_inv A := funext fun x => by
    beta_reduce
    rw [h.symm_apply_apply, formMap_formMap,
      Matrix.mul_nonsing_inv _ (h.det_matrix_pos _).ne'.isUnit]
    simp

theorem carry_apply [T2Space X'] [I'.Boundaryless] (A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : X') :
    h.carry A x = formMap (h.matrix x) (U x).symm (A (j x)) + h.shift x := rfl

variable {A A' : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **Off `K` connections do not change.** -/
theorem carry_eq [T2Space X'] [I'.Boundaryless] (hx : x ∉ K) : h.carry A x = A (j x) := by
  rw [carry_apply, h.shift_eq_zero hx, add_zero, h.lift_eq hx, h.matrix_eq_one hx]
  exact congrArg (fun L : _ →L[ℝ] _ => L (A (j x))) formMap_one_id

theorem isConnection_carry [I.Boundaryless] [T2Space X'] [I'.Boundaryless] : F'.IsConnection
    (h.carry A) ↔
    F.IsConnection A :=
  h.isBundleMap.isConnection_iff h.isPositive h.source_eq h.target_eq

theorem isGaugeEquivalent_carry [I.Boundaryless] [T2Space X'] [I'.Boundaryless] :
    F'.IsGaugeEquivalent (h.carry A) (h.carry A') ↔ F.IsGaugeEquivalent A A' :=
  h.isBundleMap.isGaugeEquivalent_iff h.isPositive h.source_eq h.target_eq

end IsEquivalence

end FurtherProofs.Orbifold.QuaternionBundle
