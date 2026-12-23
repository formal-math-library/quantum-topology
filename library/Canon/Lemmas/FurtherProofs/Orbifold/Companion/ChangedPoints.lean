/-
Bundles over four-orbifolds which are changed in a compact set by automorphisms near this set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.ConformalChange
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SameFrames

/-!
# Bundles which are changed in a compact set

An automorphism of a bundle over a four-orbifold may be given near a compact set, but not on the set
itself.  Then the bundle over a neighbourhood of the set and the bundle off the set are glued by
means of this automorphism.  The new bundle is the same off the compact set, up to isomorphism, and
near the set it is isomorphic to the given one.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isRelative_of_isCovered`: the new bundle.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.exists_isConnection_nhdsSet`: connections
  which are carried over near a closed set.
-/

open scoped Manifold Quaternion Topology
open Set Filter
open FurtherProofs.InstantonKnot (formMap formMap_apply_eq re_apply_of_map_mul)
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X] {T : MetricFrame I X 4}
  {F : QuaternionBundle T} {V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **A bundle which is changed in a compact set** `S` by an automorphism `V` near this set.  It is
isomorphic to `F` off `S` by `w` and near `S` by `R`.  There `R` is `V`, and `w` is the identity. -/
theorem exists_isRelative_of_isCovered {S O : Set X} (hS : IsCompact S) (hO : IsOpen O)
    (hSO : S ⊆ O) (hmul : ∀ x p q, V x (p * q) = V x p * V x q)
    (hV : F.toMetricBundle.IsCovered F.toMetricBundle (.ofSet (O \ S) (hO.sdiff hS.isClosed)) V) :
    ∃ (T₁ : MetricFrame I X 4) (F₁ : QuaternionBundle T₁) (L O' : Set X) (hO' : IsOpen O')
      (w R : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (B : X → Matrix (Fin 4) (Fin 4) ℝ) (b c : X → FormSpace),
      L ⊆ O ∧ S ⊆ O' ∧ F₁.IsRelative F Lᶜ ∧
        F.IsBundleMap F₁ (.ofSet Sᶜ hS.isClosed.isOpen_compl) w B b ∧
        (∀ x ∉ L, w x = .refl ℝ ℍ[ℝ] ∧ B x = 1 ∧ b x = 0) ∧
        F₁.IsBundleMap F (.ofSet O' hO') R (fun _ => 1) c ∧
        ∀ x ∈ O' \ S, lift x ∈ (regular : Set (Cover I X)) → w x = .refl ℝ ℍ[ℝ] ∧ R x = V x := by
  classical
  have : LocallyCompactSpace X := locallyCompactSpace_quotient I X
  obtain ⟨L, hL, hSL, hLO⟩ := exists_compact_between hS hO hSO
  obtain ⟨L', hL', hLL, hLO'⟩ := exists_compact_between hL hO hLO
  have hP := hO.sdiff hS.isClosed
  have hT : T.IsIdentification T (.refl X) :=
    F.toMetricBundle.isIdentification_refl.toIsIdentification
  obtain ⟨T₃, F₃, R₀, D, hD, hT₃, hR₀, hFR, hRV, hCD, -, hid⟩ :=
    hT.exists_isIdentification hP hmul hV (hL'.isClosed.sdiff isOpen_interior) fun x hx =>
      ⟨hLO' hx.1, fun h => hx.2 (hSL h)⟩
  have hR₀' (x : X) (p q : ℍ[ℝ]) : (R₀ x).symm (p * q) = (R₀ x).symm p * (R₀ x).symm q :=
    (R₀ x).injective (by simp [hR₀])
  obtain ⟨U, c, hU, hUR⟩ := hT₃.exists_isBundleMap hR₀' hFR.symm
  have hO' : IsOpen (interior L') := isOpen_interior
  have hLc := hL.isClosed.isOpen_compl
  have hSc := hS.isClosed.isOpen_compl
  have hjL : OpenPartialHomeomorph.ofSet _ hO' '' L = L := image_id L
  have hLo : IsOpen (OpenPartialHomeomorph.ofSet _ hO' '' L)ᶜ := by rwa [hjL]
  obtain ⟨T₁, F₁, h1, h2⟩ := exists_isRelative_of_isIdentification F (F' := F₃)
    (j := .ofSet _ hO') hL hLL (hO := hLo) ((hid.symm.restrOpen (hO'.inter hLc)).of_eqOnSource
      ⟨ext fun x => ⟨fun hx => ⟨hCD ⟨interior_subset hx.1, fun h => hx.2
        ⟨x, interior_subset h, rfl⟩⟩, hx.1, fun h => hx.2 ⟨x, h, rfl⟩⟩, fun hx => ⟨hx.2.1, by
          show x ∈ (OpenPartialHomeomorph.ofSet _ hO' '' L)ᶜ
          rw [hjL]
          exact hx.2.2⟩⟩, fun _ _ => rfl⟩) fun y _ => ⟨univ, isOpen_univ, U, c, mem_univ y,
            (hU.restrOpen hO').of_eqOnSource ⟨ext fun x => ⟨fun hx => ⟨mem_univ _, hx.1⟩,
              fun hx => ⟨hx.2, mem_univ _⟩⟩, fun _ _ => rfl⟩⟩
  rw [hjL] at h1
  have h4 : F₁.toMetricBundle.IsIdentification F.toMetricBundle (.ofSet Lᶜ hLc) := by
    obtain ⟨K, hK, -, hKL, h3⟩ := h1.exists_isIdentification
    exact (h3.restrOpen hLc).of_eqOnSource ⟨(inter_eq_right.2
      (compl_subset_compl.2 (disjoint_compl_right_iff_subset.1 hKL))).symm, fun _ _ => rfl⟩
  -- the isomorphism off the compact set
  let w (x : X) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := if x ∈ L then (V x).trans (R₀ x) else .refl ℝ ℍ[ℝ]
  have hw (x : X) (hx : x ∈ O \ S) (hr : lift x ∈ (regular : Set (Cover I X))) :
      (V x).trans (R₀ x) = .refl ℝ ℍ[ℝ] := by
    rw [hRV x hx hr, LinearIsometryEquiv.self_trans_symm]
  have hw' (x : X) (hx : x ∈ Sᶜ) (hr : lift x ∈ (regular : Set (Cover I X))) :
      w x = .refl ℝ ℍ[ℝ] := by
    by_cases hxL : x ∈ L
    · exact (if_pos hxL).trans (hw x ⟨hLO hxL, hx⟩ hr)
    · exact if_neg hxL
  have hFw : F.toMetricBundle.IsCovered F₁.toMetricBundle (.ofSet Sᶜ hSc) w := fun x hx => by
    by_cases hxL : x ∈ L
    · have h3 := (hV.trans hFR).trans h2.isCovered
      obtain ⟨e, W, he⟩ := h3 x ⟨⟨⟨hLO hxL, hx⟩, mem_univ _⟩, hLL hxL⟩
      have h5 (z : Cover I X) (hz : z ∈ regular)
          (hzj : proj z ∈ (((OpenPartialHomeomorph.ofSet _ hP).trans (.refl X)).trans
            (.ofSet _ hO')).source) :
          w (proj z) = ((V (proj z)).trans (R₀ (proj z))).trans (.refl ℝ ℍ[ℝ]) := by
        rw [LinearIsometryEquiv.trans_refl, hw _ hzj.1.1 (lift_mem_regular_iff.2 hz)]
        exact hw' _ hzj.1.1.2 (lift_mem_regular_iff.2 hz)
      obtain ⟨e₁, W₁, he₁, -⟩ := he.exists_isCoveredLift (U₁ := w) he.lift_mem_source h5 (by
        rw [he.apply_eq he.lift_mem_source (mem_insert _ _), proj_lift]
        exact if_pos hxL)
      rw [proj_lift] at he₁
      exact ⟨e₁, W₁, he₁.congr fun y hy => ⟨(he₁.proj_mem_source hy).1.1.2, rfl, rfl⟩⟩
    · obtain ⟨e, W, he⟩ := h4.symm.isCovered x hxL
      exact ⟨e, W, he.congr fun y hy => ⟨fun h => he.proj_mem_source hy (interior_subset (hSL h)),
        rfl, if_neg (he.proj_mem_source hy)⟩⟩
  obtain ⟨B, b, hB, hBL⟩ := exists_isBundleMap (F := F₁) (F' := F) (j := .ofSet Sᶜ hSc)
    (((h1.isIdentification_frame.symm.restrOpen hSc).of_eqOnSource (i := .ofSet Sᶜ hSc)
      ⟨(univ_inter _).symm, fun _ _ => rfl⟩).isPositive) (fun x p q => by
        by_cases hx : x ∈ L
        · simp [w, hx, hmul, hR₀]
        · simp [w, hx]) hFw
  refine ⟨T₁, F₁, L, interior L', hO', w, U, B, b, c, hLO, hSL.trans (interior_subset.trans hLL),
    h1, hB, fun x hx => ⟨if_neg hx, hBL Lᶜ hLc (h4.symm.of_eqOnSource ⟨inter_eq_right.2
      (compl_subset_compl.2 (hSL.trans interior_subset)), fun _ _ => rfl⟩) (fun y hy => if_neg hy) x
        ⟨fun h => hx (interior_subset (hSL h)), hx⟩⟩,
    (hU.comp_isIdentification h2.symm).of_eqOnSource ⟨(inter_univ _).symm, fun _ _ => rfl⟩,
    fun x hx hr => ?_⟩
  have h3 : x ∈ O \ S := ⟨hLO' (interior_subset hx.1), hx.2⟩
  refine ⟨hw' x hx.2 hr, ?_⟩
  rw [hUR x (mem_univ x) hr, hRV x h3 hr, LinearIsometryEquiv.symm_symm]

/-- **Connections which are carried over near a closed set** by a map of bundles. -/
theorem IsBundleMap.exists_isConnection_nhdsSet {T₁ : MetricFrame I X 4}
    {F₁ : QuaternionBundle T₁} {S O : Set X} {hO : IsOpen O} {B : X → Matrix (Fin 4) (Fin 4) ℝ}
    {b A : X → FormSpace} (h : F₁.IsBundleMap F (.ofSet O hO) V B b) (hS : IsClosed S) (hSO : S ⊆ O)
    (hA : F.IsConnection A) : ∃ A₁, F₁.IsConnection A₁ ∧
      ∀ᶠ x in 𝓝ˢ S, A₁ x = formMap (B x) (V x).symm (A x) + b x := by
  obtain ⟨χ, hχ, h0, h1, -⟩ := exists_isSmoothFunction_zero_one_nhds I hO.isClosed_compl hS
    (disjoint_compl_left_iff_subset.2 hSO)
  refine ⟨fun x => χ x • (formMap (B x) (V x).symm (A x) + b x), ⟨MetricBundle.isSmooth_iff.2
    fun x => ?_, fun x i => ?_⟩, h1.mono fun x hx => by simp [hx]⟩
  · by_cases hx : x ∈ tsupport χ
    · have h2 : x ∈ O := by_contra fun h => notMem_tsupport_iff_eventuallyEq.2
        (eventually_nhdsSet_iff_forall.1 h0 x h) hx
      exact ((h.isSmoothAt_form h2 (hA.1.isSmoothAt _)).add (h.isSmoothAt_shift h2)).smul
        (hχ.isSmoothFunctionAt x)
    · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [hy]
  · have h2 (a b : ℍ[ℝ]) : (V x).symm (a * b) = (V x).symm a * (V x).symm b :=
      (V x).injective (by simp [h.map_mul])
    have h3 : (formMap (B x) ((V x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) i).re = 0 := by
      rw [formMap_apply_eq, re_apply_of_map_mul h2]
      exact InstantonKnot.QuaternionBundle.re_sum_eq_zero fun l => by simp [hA.2]
    rw [PiLp.smul_apply, PiLp.add_apply, Quaternion.re_smul, Quaternion.re_add, h3, h.re_eq_zero,
      add_zero, smul_zero]

end FurtherProofs.Orbifold.QuaternionBundle
