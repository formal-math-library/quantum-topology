/-
Bending a manifold along a surface with a product neighbourhood.
-/
import Canon.Lemmas.HandleCalculus.Corner.Bend
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Trisection.Manifold

/-!
# Bending a manifold along a core

Let `Φ : S × ℝ² → X` be a product neighbourhood of a compact core.  An angle family bends the
planes `x × ℝ²`; this gives a homeomorphism of `X` which is a diffeomorphism off the core and
fixes every point far from it.

* `HandleCalculus.planeEquiv`: the plane of complex numbers as `ℝ²`.
* `HandleCalculus.tubeBend`: the homeomorphism.
-/

open Set Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus

/-- The plane of complex numbers as `ℝ²`. -/
def planeEquiv : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr

theorem planeEquiv_exp (r θ : ℝ) :
    planeEquiv (r * Complex.exp (θ * Complex.I)) = Trisection.polar r θ := by
  ext i
  fin_cases i <;>
    simp [planeEquiv, Trisection.polar, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.mul_re, Complex.mul_im]

namespace AngleFamily

variable (P Q : AngleFamily)

/-- The bending of `ℝ²`. -/
def bendPlane (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planeEquiv (P.bend (planeEquiv.symm w))

theorem norm_bendPlane (w : EuclideanSpace ℝ (Fin 2)) : ‖P.bendPlane w‖ = ‖w‖ := by
  simp [bendPlane, P.norm_bend]

theorem bendPlane_bendPlane (w : EuclideanSpace ℝ (Fin 2)) :
    Q.bendPlane (P.bendPlane w) = (P.trans Q).bendPlane w := by
  simp [bendPlane, bend_bend]

theorem symm_bendPlane_bendPlane (w : EuclideanSpace ℝ (Fin 2)) :
    P.symm.bendPlane (P.bendPlane w) = w := by
  simp [bendPlane, P.symm_bend_bend]

theorem bendPlane_symm_bendPlane (w : EuclideanSpace ℝ (Fin 2)) :
    P.bendPlane (P.symm.bendPlane w) = w := by
  simp [bendPlane, P.bend_symm_bend]

theorem continuous_bendPlane : Continuous P.bendPlane :=
  planeEquiv.continuous.comp (P.continuous_bend.comp planeEquiv.symm.continuous)

theorem contDiffAt_bendPlane {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ P.bendPlane w :=
  planeEquiv.contDiff.contDiffAt.comp w ((P.contDiffAt_bend (by simpa using hw)).comp w
    planeEquiv.symm.contDiff.contDiffAt)

theorem bendPlane_polar {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    P.bendPlane (Trisection.polar r θ) = Trisection.polar r (P (Real.log r, θ)) := by
  rw [← planeEquiv_exp, bendPlane, LinearIsometryEquiv.symm_apply_apply, P.bend_polar hr,
    planeEquiv_exp]

theorem exists_bendPlane_eq_self :
    ∃ R > 0, ∀ w : EuclideanSpace ℝ (Fin 2), R ≤ ‖w‖ → P.bendPlane w = w := by
  obtain ⟨R, hR, h⟩ := P.exists_bend_eq_self
  exact ⟨R, hR, fun w hw => by
    rw [bendPlane, h _ (by simpa using hw), LinearIsometryEquiv.apply_symm_apply]⟩

end AngleFamily

variable {S X : Type*} {Φ : S × EuclideanSpace ℝ (Fin 2) → X} (P Q : AngleFamily)

/-- Bend the planes of the product neighbourhood `Φ`, fix all else. -/
def tubeBend (Φ : S × EuclideanSpace ℝ (Fin 2) → X) (P : AngleFamily) : X → X :=
  Function.extend Φ (Φ ∘ Prod.map id P.bendPlane) id

theorem tubeBend_apply (hΦ : Injective Φ) (q : S × EuclideanSpace ℝ (Fin 2)) :
    tubeBend Φ P (Φ q) = Φ (q.1, P.bendPlane q.2) :=
  hΦ.extend_apply _ _ q

theorem tubeBend_of_notMem {x : X} (hx : x ∉ range Φ) : tubeBend Φ P x = x :=
  Function.extend_apply' _ _ _ hx

theorem tubeBend_tubeBend (hΦ : Injective Φ) (x : X) :
    tubeBend Φ Q (tubeBend Φ P x) = tubeBend Φ (P.trans Q) x := by
  by_cases hx : x ∈ range Φ
  · obtain ⟨q, rfl⟩ := hx
    rw [tubeBend_apply P hΦ, tubeBend_apply Q hΦ, tubeBend_apply _ hΦ,
      P.bendPlane_bendPlane Q]
  · rw [tubeBend_of_notMem P hx, tubeBend_of_notMem Q hx, tubeBend_of_notMem _ hx]

theorem symm_tubeBend_tubeBend (hΦ : Injective Φ) (x : X) :
    tubeBend Φ P.symm (tubeBend Φ P x) = x := by
  by_cases hx : x ∈ range Φ
  · obtain ⟨q, rfl⟩ := hx
    rw [tubeBend_apply P hΦ, tubeBend_apply _ hΦ, P.symm_bendPlane_bendPlane]
  · rw [tubeBend_of_notMem P hx, tubeBend_of_notMem _ hx]

theorem tubeBend_symm_tubeBend (hΦ : Injective Φ) (x : X) :
    tubeBend Φ P (tubeBend Φ P.symm x) = x := by
  by_cases hx : x ∈ range Φ
  · obtain ⟨q, rfl⟩ := hx
    rw [tubeBend_apply _ hΦ, tubeBend_apply P hΦ, P.bendPlane_symm_bendPlane]
  · rw [tubeBend_of_notMem _ hx, tubeBend_of_notMem P hx]

theorem tubeBend_core (hΦ : Injective Φ) (x : S) : tubeBend Φ P (Φ (x, 0)) = Φ (x, 0) := by
  rw [tubeBend_apply P hΦ, show P.bendPlane 0 = 0 from norm_eq_zero.1 (by rw [P.norm_bendPlane,
    norm_zero])]

theorem tubeBend_mem_core_iff (hΦ : Injective Φ) {x : X} :
    tubeBend Φ P x ∈ Φ '' (univ ×ˢ {0}) ↔ x ∈ Φ '' (univ ×ˢ {0}) := by
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨⟨y, w⟩, ⟨-, rfl : w = 0⟩, e⟩ := hx
    exact ⟨(y, 0), ⟨mem_univ _, rfl⟩,
      by rw [← tubeBend_core P.symm hΦ y, e, symm_tubeBend_tubeBend P hΦ]⟩
  · rintro ⟨⟨y, w⟩, ⟨-, rfl : w = 0⟩, rfl⟩
    exact ⟨(y, 0), ⟨mem_univ _, rfl⟩, (tubeBend_core P hΦ y).symm⟩

/-- Outside a compact part of the tube nothing moves. -/
theorem exists_tubeBend_eq_self (hΦ : Injective Φ) :
    ∃ R > 0, ∀ x ∉ Φ '' (univ ×ˢ Metric.closedBall 0 R), tubeBend Φ P x = x := by
  obtain ⟨R, hR, h⟩ := P.exists_bendPlane_eq_self
  refine ⟨R, hR, fun x hx => ?_⟩
  by_cases hx' : x ∈ range Φ
  · obtain ⟨q, rfl⟩ := hx'
    rw [tubeBend_apply P hΦ, h q.2 (le_of_not_ge fun hq => hx ⟨q, ⟨mem_univ _, by simpa using hq⟩,
      rfl⟩)]
  · exact tubeBend_of_notMem P hx'

variable [TopologicalSpace S] [CompactSpace S] [TopologicalSpace X] [T2Space X]

theorem continuous_tubeBend (hΦ : IsOpenEmbedding Φ) : Continuous (tubeBend Φ P) := by
  obtain ⟨R, hR, h⟩ := exists_tubeBend_eq_self P hΦ.injective
  have hc : IsClosed (Φ '' (univ ×ˢ Metric.closedBall 0 R)) :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hΦ.continuous).isClosed
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ range Φ
  · obtain ⟨q, rfl⟩ := hx
    have : ContinuousAt (tubeBend Φ P ∘ Φ) q := by
      rw [show tubeBend Φ P ∘ Φ = Φ ∘ Prod.map id P.bendPlane from
        funext (tubeBend_apply P hΦ.injective)]
      exact (hΦ.continuous.comp (continuous_id.prodMap P.continuous_bendPlane)).continuousAt
    exact hΦ.continuousAt_iff.1 this
  · exact continuousAt_id.congr (Filter.eventuallyEq_of_mem
      (hc.isOpen_compl.mem_nhds fun h' => hx (image_subset_range _ _ h')) fun y hy => (h y hy).symm)

/-- The bending is a homeomorphism. -/
def tubeBendHomeomorph (hΦ : IsOpenEmbedding Φ) : X ≃ₜ X where
  toFun := tubeBend Φ P
  invFun := tubeBend Φ P.symm
  left_inv := symm_tubeBend_tubeBend P hΦ.injective
  right_inv := tubeBend_symm_tubeBend P hΦ.injective
  continuous_toFun := continuous_tubeBend P hΦ
  continuous_invFun := continuous_tubeBend P.symm hΦ

variable {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} [ChartedSpace HS S]
  {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} [ChartedSpace HX X]

/-- Off the core the bending is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_tubeBend (hΦ : IsOpenEmbedding Φ)
    (hΦ' : IsLocalDiffeomorph (IS.prod (𝓡 2)) IX ∞ Φ) {x : X}
    (hx : x ∉ Φ '' (univ ×ˢ {0})) : IsLocalDiffeomorphAt IX IX ∞ (tubeBend Φ P) x := by
  obtain ⟨R, hR, h⟩ := exists_tubeBend_eq_self P hΦ.injective
  have hc : IsClosed (Φ '' (univ ×ˢ Metric.closedBall 0 R)) :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hΦ.continuous).isClosed
  by_cases hx' : x ∈ range Φ
  · obtain ⟨⟨y, w⟩, rfl⟩ := hx'
    have hw : w ≠ 0 := fun h0 => hx ⟨(y, w), ⟨mem_univ _, h0⟩, rfl⟩
    have hne : ∀ (Q : AngleFamily) {v : EuclideanSpace ℝ (Fin 2)}, v ≠ 0 → Q.bendPlane v ≠ 0 :=
      fun Q v hv h0 => hv (norm_eq_zero.1 (by rw [← Q.norm_bendPlane, h0, norm_zero]))
    have hs : ∀ Q : AngleFamily, ContMDiffOn (IS.prod (𝓡 2)) (IS.prod (𝓡 2)) ∞
        (Prod.map id Q.bendPlane) ((univ : Set S) ×ˢ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2)))) :=
      fun Q => contMDiffOn_id.prodMap fun v hv =>
        (Q.contDiffAt_bendPlane hv).contMDiffAt.contMDiffWithinAt
    let ε : PartialDiffeomorph (IS.prod (𝓡 2)) (IS.prod (𝓡 2))
        (S × EuclideanSpace ℝ (Fin 2)) (S × EuclideanSpace ℝ (Fin 2)) ∞ :=
      { toFun := Prod.map id P.bendPlane
        invFun := Prod.map id P.symm.bendPlane
        source := univ ×ˢ {0}ᶜ
        target := univ ×ˢ {0}ᶜ
        map_source' := fun q hq => ⟨mem_univ _, hne P hq.2⟩
        map_target' := fun q hq => ⟨mem_univ _, hne P.symm hq.2⟩
        left_inv' := fun q _ => Prod.ext rfl (P.symm_bendPlane_bendPlane q.2)
        right_inv' := fun q _ => Prod.ext rfl (P.bendPlane_symm_bendPlane q.2)
        open_source := isOpen_univ.prod isClosed_singleton.isOpen_compl
        open_target := isOpen_univ.prod isClosed_singleton.isOpen_compl
        contMDiffOn_toFun := hs P
        contMDiffOn_invFun := hs P.symm }
    have h1 : IsLocalDiffeomorphAt (IS.prod (𝓡 2)) (IS.prod (𝓡 2)) ∞
        (Prod.map id P.bendPlane) (y, w) := ⟨ε, ⟨mem_univ _, hw⟩, fun _ _ => rfl⟩
    exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hΦ' (y, w))
      (IsLocalDiffeomorphAt.comp IX X h1 (hΦ' _))
      (Filter.Eventually.of_forall (tubeBend_apply P hΦ.injective))
  · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((Diffeomorph.refl IX X ∞).isLocalDiffeomorph x) (Filter.eventuallyEq_of_mem
      (hc.isOpen_compl.mem_nhds fun h' => hx' (image_subset_range _ _ h')) fun z hz => (h z hz).symm)

end HandleCalculus

end
