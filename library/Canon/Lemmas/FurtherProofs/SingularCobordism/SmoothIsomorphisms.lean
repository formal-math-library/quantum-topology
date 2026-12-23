/-
Isomorphisms of the bundles of two model connections near a point of the surface or the sheet.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Equations
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.LocalIsomorphisms
import Canon.Lemmas.FurtherProofs.SingularCobordism.GaugeMaps

/-!
# Isomorphisms near the surface and the sheet

Let a gauge transformation be given over the complement of surface and sheet, near a point of the
orbifold.  If it carries connections which are smooth near the point to each other, then it extends
to an isomorphism of the bundles of two model connections near the point, because the surface and
the sheet are thin.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.exists_isIsoOver`: isomorphisms over an
  open set which are given off a thin set.
* `FurtherProofs.Orbifold.IsCobordism.exists_isIsoOver`: gauge transformations.
-/

open scoped Manifold Quaternion Topology
open SingularInstanton Set Filter
open FurtherProofs.InstantonKnot (IsThin formMap readPath readPath_add)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
  {T₁ T₂ : MetricFrame I X 4} {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂}

/-- **Isomorphisms which keep the connections** off a thin set extend over it, in each open set. -/
theorem QuaternionBundle.IsBundleMap.exists_isIsoOver {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {B : X → Matrix (Fin 4) (Fin 4) ℝ} {b a₁ a₂ : X → FormSpace} {O S : Set X}
    (hT : T₁.IsIdentification T₂ (.refl X)) (hS : IsThin T₂.cover (proj ⁻¹' S)) (hO : IsOpen O)
    {hOS : IsOpen (O \ S)}
    (h : F₁.IsBundleMap F₂ ((OpenPartialHomeomorph.refl X).restrOpen (O \ S) hOS) U B b)
    (ha₂ : F₂.IsConnection a₂) (ha₁ : F₁.IsConnection a₁)
    (hb : ∀ x ∈ O \ S, formMap (B x) (U x).symm (a₂ x) + b x = a₁ x) :
    ∃ V, F₁.IsIsoOver F₂ O V ∧ ∀ x ∈ O \ S, lift x ∈ (regular : Set (Cover I X)) → V x = U x := by
  classical
  set D := {x : X | x ∉ S ∧ lift x ∈ (regular : Set (Cover I X))}
  have hD : Dense (proj ⁻¹' D : Set (Cover I X)) :=
    (hS.dense_compl.inter_of_isOpen_right dense_regular isOpen_regular).mono fun y hy =>
      ⟨hy.1, lift_mem_regular_iff.2 hy.2⟩
  obtain ⟨U₁, hU₁, h1⟩ := MetricBundle.exists_isCovered_of_dense (F := F₂.toMetricBundle)
    (F' := F₁.toMetricBundle) (j := .ofSet O hO) (U := U) hD fun x hx => by
      obtain ⟨s, hs, W, hxs, hW, h2⟩ := hS.exists_isCovered_of_notMem
        (F := (F₂.recentre ha₂.1).onCover) (F₁ := (F₁.recentre ha₁.1).onCover) dense_regular
        (V := fun z => U (proj z)) (c := lift x) <| eventually_of_mem
          ((hO.preimage continuous_proj).mem_nhds (by rwa [mem_preimage, proj_lift]))
            fun y hy hyS => h.exists_isBundleMap_ofSet ha₂ ha₁ hb ⟨hy, hyS⟩
      have hs' := hs.inter (hO.preimage (continuous_proj (I := I)))
      exact ⟨.ofSet _ hs', W, ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn,
        ⟨hxs, by rwa [mem_preimage, proj_lift]⟩, rfl, fun hy => hy.2, fun _ => rfl, fun _ => .rfl⟩,
        fun k l y hy => hW k l y hy.1,
        fun y hy hyD => h2 y hy.1 hyD.1 (lift_mem_regular_iff.1 hyD.2)⟩
  let U₂ (x : X) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := if x ∈ O then U₁ x else .refl ℝ ℍ[ℝ]
  have h2 {x : X} (hx : x ∈ O) : U₂ x = U₁ x := if_pos hx
  have h3 (x : X) (p q : ℍ[ℝ]) : U₂ x (p * q) = U₂ x p * U₂ x q := by
    by_cases hx : x ∈ O
    · rw [h2 hx]
      exact QuaternionBundle.map_mul_of_dense hD h1 (fun x hx hxD p q => by
        rw [hU₁ x hx hxD, h.map_mul]) hx p q
    · rw [show U₂ x = _ from if_neg hx]
      rfl
  have hTO : T₁.IsIdentification T₂ (.ofSet O hO) :=
    (hT.restrOpen hO).of_eqOnSource ⟨(univ_inter _).symm, fun _ _ => rfl⟩
  obtain ⟨V, c, hV, hVU⟩ := hTO.exists_isBundleMap (F := F₂) (F' := F₁) h3 fun x hx => by
    obtain ⟨e, W, he⟩ := h1 x hx
    exact ⟨e, W, he.congr fun y hy => ⟨he.proj_mem_source hy, rfl, h2 (he.proj_mem_source hy)⟩⟩
  exact ⟨V, ⟨hO, c, hV⟩, fun x hx hr =>
    (hVU x hx.1 hr).trans ((h2 hx.1).trans (hU₁ x hx.1 ⟨hx.2, hr⟩))⟩

variable {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {M₁ M₂ : PairPath} {r : X → ℝ × ℍ[ℝ]} {x : X}
  {a : X → FormSpace} {u : X → ℍ[ℝ]}

/-- **Gauge transformations near a point**, over the complement of surface and sheet, which carry
the one model connection with a smooth one-form to the other one extend to isomorphisms of the
bundles. -/
theorem IsCobordism.exists_isIsoOver [T2Space X]
    (hr : ∀ y : Cover I X, (r (proj y)).2 ∈ W (r (proj y)).1 → y ∈ regular)
    (hT : T₁.IsIdentification T₂ (.refl X)) (h₁ : IsCobordism W G M₁ R F₁ r)
    (h₂ : IsCobordism W G M₂ R F₂ r)
    (ha : ∀ᶠ y in 𝓝 x, F₁.forms.IsSmoothAt a y ∧ ∀ i, (a y i).re = 0)
    (hu : ∀ᶠ y in 𝓝 x, (r y).2 ∈ W (r y).1 → F₁.IsSmoothAt u y ∧ ‖u y‖ = 1 ∧
      readPath R r M₂ y = readPath R r M₁ y + F₁.gaugeTransform u a y) :
    ∃ O U, x ∈ O ∧ F₁.IsIsoOver F₂ O U ∧
      ∀ y ∈ O, (r y).2 ∈ W (r y).1 → ∀ q, U y q = (u y)⁻¹ * q * u y := by
  have : LocallyCompactSpace X := OrbifoldSpace.locallyCompactSpace_quotient I X
  set S := {x : X | (r x).2 ∉ W (r x).1}
  have hS : IsClosed S := isClosed_of_isThin h₁.isThin_complement
  obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1 (ha.and hu)
  obtain ⟨C, hCx, hC, hCN⟩ := exists_mem_nhds_isClosed_subset (hNo.mem_nhds hxN)
  obtain ⟨a₁, ha₁, haC⟩ := QuaternionBundle.exists_isConnection_eqOn hC hNo hCN
    fun y hy => (hN y hy).1
  have hO := isOpen_interior (s := C)
  have hOS : IsOpen (interior C \ S) := hO.sdiff hS
  have h1 (y : X) (hy : y ∈ interior C \ S) :=
    (hN y (hCN (interior_subset hy.1))).2 (not_not.1 hy.2)
  obtain ⟨U₁, b₁, hU₁, hU₁u⟩ := exists_isBundleMap_of_isOpen hr hT h₁ h₂ hOS
    (fun y hy => not_not.1 hy.2) fun y hy => ⟨(h1 y hy).1, (h1 y hy).2.1⟩
  obtain ⟨U, hU, hUU⟩ := hU₁.exists_isIsoOver (S := S) hT h₂.isThin_complement hO
    QuaternionBundle.isConnection_zero ha₁ fun y hy => by
      refine Eq.trans (congrArg (fun v => formMap 1 ((U₁ y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) v + b₁ y) ?_)
        (formMap_add_eq h₁ h₂ hU₁ (fun y hy => not_not.1 hy.2)
          (fun y hy => ⟨(h1 y hy).1, (h1 y hy).2.1⟩) hU₁u a₁ hy)
      have h2 : F₁.gaugeTransform u a₁ y = F₁.gaugeTransform u a y := PiLp.ext fun i => by
        rw [QuaternionBundle.gaugeTransform_apply, QuaternionBundle.gaugeTransform_apply,
          haC (interior_subset hy.1)]
      rw [Pi.zero_apply, eq_comm, sub_eq_zero, h2, ← add_right_inj (readPath R r M₁ y),
        ← (h1 y hy).2.2, ← readPath_add, add_sub_cancel]
  exact ⟨_, U, mem_interior_iff_mem_nhds.2 hCx, hU, fun y hy hyW q => by
    rw [hUU y ⟨hy, not_not.2 hyW⟩ (hr _ (by rwa [proj_lift])), hU₁u y ⟨hy, not_not.2 hyW⟩]⟩

end FurtherProofs.Orbifold
