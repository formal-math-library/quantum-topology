/-
Data on a cobordism of links for all bundles which are changed between the ends.
-/
import Canon.Lemmas.InstantonFloer.ClosedPart
import Canon.Lemmas.InstantonFloer.CobordismEnds
import Canon.Lemmas.InstantonFloer.FlatModel
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.OneBundle
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.RegluedTwists
import Canon.Lemmas.FurtherProofs.SingularCobordism.ChangedBundles
import Canon.Lemmas.FurtherProofs.SingularCobordism.OpenComponents
import Canon.Lemmas.FurtherProofs.SingularCobordism.RelativeBundles
import Canon.Lemmas.FurtherProofs.SingularCobordism.RelativeTwists

/-!
# Data which differ along closed components of the surface

The singular bundle data on a cobordism of links may be changed along the closed components of the
surface.  If the model connection is reducible near a point of each of these components, then every
bundle over the orbifold of the cobordism which is changed between the ends comes from such data.
They may be chosen to agree with the given ones near the ends.

## Main definition

* `SingularInstanton.CobordismData.IsReducedAlong`: model connections which are reducible near a
  point of each component.

## Main results

* `SingularInstanton.CobordismData.bundles_eq`: one may start from each of the data.
* `SingularInstanton.CobordismData.isReducedAlong_of_forall_exists`: a criterion by the curvature.
* `SingularInstanton.CobordismData.exists_mem_bundles_of_isReglued`: **the data of changed
  bundles**.
* `SingularInstanton.CobordismData.exists_areIsomorphicAlong`: **data which agree near the ends**
  suffice, up to isomorphism.
-/

open scoped Manifold Quaternion Topology
open Filter Set SingularInstanton
open Metric (isOpen_thickening self_subset_thickening sphere thickening thickening_mono)
open FurtherProofs.InstantonKnot (component)

namespace SingularInstanton.CobordismData

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {S Y : Set (ℝ × ℍ[ℝ])} {c c' : CobordismData S a₁ a₀}

/-- **Data which differ from given ones along some components** of the surface: one may start from
each of them. -/
theorem bundles_eq (h : c' ∈ c.bundles Y) : c'.bundles Y = c.bundles Y := by
  obtain ⟨h1, h2, h3, h4, r, hr, h5⟩ := h
  have hrs {s : ℝ} (hs : S ∩ thickening s Y ⊆ Y) : S ∩ thickening (max r s) Y ⊆ Y := by
    rcases max_choice r s with h | h <;> rwa [h]
  have hn {s t : ℝ} {x : ℍ[ℝ]} (h : (t, x) ∉ thickening (max r s) Y) :
      (t, x) ∉ thickening r Y ∧ (t, x) ∉ thickening s Y :=
    ⟨fun h1 => h (thickening_mono (le_max_left r s) _ h1),
      fun h1 => h (thickening_mono (le_max_right r s) _ h1)⟩
  ext c''
  simp only [bundles, mem_ofPred_eq, h1, h2, h3, h4]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ⟨fun ⟨s, hs, h6⟩ => ⟨max r s, hrs hs, fun t x htx => ?_⟩,
      fun ⟨s, hs, h6⟩ => ⟨max r s, hrs hs, fun t x htx => ?_⟩⟩
  · exact ⟨(h6 t x (hn htx).2).1.trans (h5 t x (hn htx).1).1, fun k =>
      ((h6 t x (hn htx).2).2 k).trans ((h5 t x (hn htx).1).2 k)⟩
  · exact ⟨(h6 t x (hn htx).2).1.trans (h5 t x (hn htx).1).1.symm, fun k =>
      ((h6 t x (hn htx).2).2 k).trans ((h5 t x (hn htx).1).2 k).symm⟩

/-- On the ends all data have the same model connection. -/
theorem component_model_eq (c c' : CobordismData S a₁ a₀) {t : ℝ} (ht : t ∈ Iic (0 : ℝ) ∪ Ici 1)
    {x : ℍ[ℝ]} (hx : x ∈ c.complement t) (μ : Fin 4) :
    component c'.model μ t x = component c.model μ t x := by
  obtain ht | ht := ht
  · obtain ⟨h1, h2⟩ := c.model_ends.1 t ht x (c.complement_of_nonpos ht ▸ hx)
    obtain ⟨h3, h4⟩ := c'.model_ends.1 t ht x (c.complement_of_nonpos ht ▸ hx)
    exact μ.cases (h3.trans h1.symm) fun k => (h4 k).trans (h2 k).symm
  · obtain ⟨h1, h2⟩ := c.model_ends.2 t ht x (c.complement_of_one_le ht ▸ hx)
    obtain ⟨h3, h4⟩ := c'.model_ends.2 t ht x (c.complement_of_one_le ht ▸ hx)
    exact μ.cases (h3.trans h1.symm) fun k => (h4 k).trans (h2 k).symm

/-- On each component of the surface in `Y` there is a point off the sheet near which the model
connection is reducible. -/
def IsReducedAlong (c : CobordismData S a₁ a₀) (Y : Set (ℝ × ℍ[ℝ])) : Prop :=
  ∀ p ∈ Y, ∃ q ∈ connectedComponentIn S p, q ∉ c.sheet ∧
    ∃ U n, IsOpen U ∧ q ∈ U ∧ IsReducedOn S c.sheet U c.model n

/-- **Model connections which are reducible near a point of each component**: it suffices that the
curvature is zero near a point off the sheet or does not tend to zero at the point. -/
theorem isReducedAlong_of_forall_exists (h : ∀ p ∈ Y, ∃ q ∈ connectedComponentIn S p, q ∉ c.sheet ∧
    ((∀ᶠ y in 𝓝 q, y.2 ∈ c.complement y.1 → ∀ k, curvatureElectric c.model y.1 k y.2 = 0 ∧
        curvatureForm (c.model y.1).2 k y.2 = 0) ∨
      ∃ k, ¬Tendsto (fun y => (curvatureElectric c.model y.1 k y.2,
        curvatureForm (c.model y.1).2 k y.2)) (𝓝[{y | y.2 ∈ c.complement y.1}] q) (𝓝 0))) :
    c.IsReducedAlong Y := fun p hp =>
  have ⟨q, hq, hqP, h⟩ := h p hp
  have hqS := connectedComponentIn_subset _ _ hq
  ⟨q, hq, hqP, h.elim
    (c.isSingularModelAlong.exists_isReducedOn c.isSurface c.isSheet hqS hqP) fun ⟨_, hk⟩ =>
      c.isSingularModelAlong.exists_isReducedOn_of_not_tendsto c.isSurface hqS hk⟩

end SingularInstanton.CobordismData

namespace FurtherProofs.Orbifold

attribute [local instance] fact_finrank_four

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {S Y : Set (ℝ × ℍ[ℝ])} {c c' : CobordismData S a₁ a₀}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T T' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {R : Gram4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {C L : Set (ConeManifold D)}
  {κ α : Type*} {N : κ → SliceDatum (𝓡 3)} {ε : κ → ℝ}

/-- **The data of twisted bundles.** -/
private theorem exists_mem_bundles (hY : IsClosedPart S Y) (hc : c.IsReducedAlong Y)
    (hD : IsStructureOf D S c.metric) (h : IsCobordism c.complement c.metric c.model R F
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    (W : F.Ends N ε) (hC : IsClosed C) (hCt : ∀ q ∈ C, q.1 ∈ Iic 0 ∪ Ici 1)
    (hWC : ∀ x, 0 < W.time x → x ∈ C) {s : Option α → Set (ConeManifold D)}
    {v : Option α → ConeManifold D → ℍ[ℝ]} (hv : F'.IsTwist F s v) (hv1 : ∀ x, v none x = 1)
    (hsC : C ⊆ s none) (hL : IsOpen L) (hLS : ∀ q ∈ L, (q.1, toQuaternion q.2) ∉ S)
    (hvL : ∀ i, ∀ x ∈ s i, x ∈ L → F.IsSmoothAt (v i) x) :
    ∃ c' ∈ c.bundles Y,
      ∃ (T'' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
        (F'' : QuaternionBundle T''), IsCobordism c'.complement c'.metric c'.model R F''
          (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) ∧
        F''.IsRelative F {q | q.1 ∈ Iic 0 ∪ Ici 1} ∧ F.AreIsomorphicAlong (C ∪ L) F'' F' := by
  obtain ⟨-, hY1, r, hr, hrY⟩ := c.isCompact_of_isClosedPart hY
  obtain ⟨Z, hZ, hZY, hZS⟩ := c.exists_finite_of_isClosedPart hY hc
  have hYS {p : ℝ × ℍ[ℝ]} (hp : p ∈ Y) : p ∈ S := by
    rw [hY] at hp
    exact hp.1
  obtain ⟨A', hA', hAA, T'', F'', h'', hF'', hF⟩ := h.exists_isSingularModelAlong (Z := Z) hD
    c.isSurface c.isSheet c.isSingularModelAlong hZ
    (fun q hq => ⟨⟨hYS (hZY q hq).1, (hZY q hq).2.1⟩, (hZY q hq).2.2⟩)
    (isOpen_thickening.inter (isOpen_Ioo.preimage continuous_fst))
    (fun q hq => ⟨self_subset_thickening hr _ (hZY q hq).1, hY1 _ (hZY q hq).1⟩) hC
    (fun q hq hqC => (hCt q hqC).elim (fun h => hq.2.1.not_ge h) fun h => hq.2.2.not_ge h) hWC
    (hD.exists_isPreconnected (fun p hp => c.isSurface.1 p hp) W hZS) hv hv1 hsC hL
    (disjoint_left.2 fun q hq hqZ => hLS q hq (hYS (hZY q hqZ).1)) hvL
  have hends {t : ℝ} {x : ℍ[ℝ]} (ht : t ∈ Iic 0 ∪ Ici 1) : (A' t).1 x = (c.model t).1 x ∧
      ∀ k, (A' t).2 k x = (c.model t).2 k x := hAA t x fun h => ht.elim h.2.1.not_ge h.2.2.not_ge
  let c' : CobordismData S a₁ a₀ :=
    { c with
      model := A'
      isSingularModelAlong := hA'
      model_ends := ⟨fun t ht x hx => ⟨(hends (.inl ht)).1.trans (c.model_ends.1 t ht x hx).1,
          fun k => ((hends (.inl ht)).2 k).trans ((c.model_ends.1 t ht x hx).2 k)⟩,
        fun t ht x hx => ⟨(hends (.inr ht)).1.trans (c.model_ends.2 t ht x hx).1,
          fun k => ((hends (.inr ht)).2 k).trans ((c.model_ends.2 t ht x hx).2 k)⟩⟩ }
  exact ⟨c', ⟨rfl, rfl, rfl, rfl, r, hrY, fun t x htx => hAA t x fun h => htx h.1⟩, T'', F'', h'',
    hF''.mono fun q hq h => hq.elim h.2.1.not_ge h.2.2.not_ge, hF⟩

variable (hY : IsClosedPart S Y) (hc : c.IsReducedAlong Y) (hD : IsStructureOf D S c.metric)
  (h : IsCobordism c.complement c.metric c.model R F
    fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) (W : F.Ends N ε)
include hY hc hD h W

/-- **The data of changed bundles**: each bundle which is changed between the ends comes from data
which differ along the closed components. -/
theorem _root_.SingularInstanton.CobordismData.exists_mem_bundles_of_isReglued
    (hW : ∀ x, 0 < W.time x → x.1 ∈ Iic (0 : ℝ) ∪ Ici 1) (hc' : c' ∈ c.bundles Y)
    (h' : IsCobordism c'.complement c'.metric c'.model R F'
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    (hF : F'.IsRelative F {q | q.1 ∈ Iic 0 ∪ Ici 1})
    {T₁ : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
    {F₁ : QuaternionBundle T₁} {Q B : Set (ConeManifold D)}
    (hB : Disjoint B {q | q.1 ∈ Iic 0 ∪ Ici 1}) (hF₁ : F₁.IsReglued F' Q B) :
    ∃ c'' ∈ c'.bundles Y,
      ∃ (T'' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
        (F'' : QuaternionBundle T''), IsCobordism c''.complement c''.metric c''.model R F''
          (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) ∧
        F''.IsRelative F' {q | q.1 ∈ Iic 0 ∪ Ici 1} ∧
          F'.AreIsomorphicAlong {q | q.1 ∈ Iic 0 ∪ Ici 1} F'' F₁ := by
  have hC : IsClosed {q : ConeManifold D | q.1 ∈ Iic (0 : ℝ) ∪ Ici 1} :=
    (isClosed_Iic.union isClosed_Ici).preimage continuous_fst
  rw [CobordismData.bundles_eq hc']
  obtain ⟨_, s, v, hs, hv, hv1, -⟩ := h.exists_isTwist hD c.isSheet c.isSingularModelAlong
    (hc'.1 ▸ c'.isSingularModelAlong) (hc'.1 ▸ hc'.2.1 ▸ h') hF
  obtain ⟨_, s₁, v₁, hs₁, hv₁, hv₁1⟩ := hF₁.exists_isTwist hB hv hv1 hs
  obtain ⟨c'', hc'', T'', F'', h'', hF'', hi⟩ := exists_mem_bundles hY hc hD h W hC
    (fun _ h => h) hW hv₁ hv₁1 hs₁ isOpen_empty (by simp) (by simp)
  rw [union_empty] at hi
  exact ⟨c'', hc'', T'', F'', h'', hF''.trans hF.symm subset_rfl,
    hi.of_isRelative hF.symm subset_rfl⟩

/-- **Data which agree near the ends** suffice: the bundle of all other data is isomorphic to that
of such ones.  The isomorphism is a gauge transformation near the closed set `C`, which contains all
late points of the ends, and over the complement of the surface and the sheet. -/
theorem _root_.SingularInstanton.CobordismData.exists_areIsomorphicAlong
    (hR : IsCobordismFrame c.complement c.metric R) {ρ : ℝ} (hρ : 0 ≤ ρ) (hC : IsClosed C)
    (hCt : ∀ q ∈ C, q.1 ∈ Iio 0 ∪ Ioi 1) (hWC : ∀ x, ρ < W.time x → x ∈ C)
    (hc' : c' ∈ c.bundles Y) :
    ∃ (T' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
      (F' : QuaternionBundle T'), IsCobordism c'.complement c'.metric c'.model R F'
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) ∧
      F'.IsRelative F C ∧ ∃ c'' ∈ c.bundles Y,
        ∃ (T'' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
          (F'' : QuaternionBundle T''), IsCobordism c''.complement c''.metric c''.model R F''
            (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) ∧
          F''.IsRelative F {q | q.1 ∈ Iic 0 ∪ Ici 1} ∧
            F.AreIsomorphicAlong (C ∪ {q | toQuaternion q.2 ∈ c.complement q.1}) F' F'' := by
  have hA' : IsSingularModelAlong S c.sheet c'.model := hc'.1 ▸ c'.isSingularModelAlong
  have hK := isClosedEmbedding_cylinderPoint.isCompact_preimage
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_sphere (0 : ℍ[ℝ]) 1))
  obtain ⟨T', F', h', hF'⟩ := h.exists_isRelative hD c.isSheet c.isSingularModelAlong hA' hR hK
    (C := C) (disjoint_left.2 fun q hq hqC => (hCt q hqC).elim hq.1.1.not_gt hq.1.2.not_gt)
    fun q hq hqc => c.component_model_eq c' (by
      by_contra h1
      simp only [mem_union, mem_Iic, mem_Ici, not_or, not_le] at h1
      exact hq ⟨⟨h1.1.le, h1.2.le⟩, mem_sphere_zero_iff_norm.2 hqc.1⟩) hqc
  obtain ⟨_, s, v, hs, hv, hv1, hvL⟩ := h.exists_isTwist hD c.isSheet c.isSingularModelAlong hA' h'
    hF'
  obtain ⟨c'', hc'', T'', F'', h'', hF'', hi⟩ := exists_mem_bundles hY hc hD h (W.late hρ) hC
    (fun q hq => (hCt q hq).imp (fun h => (mem_Iio.1 h).le) fun h => (mem_Ioi.1 h).le)
    (fun x hx => hWC x (sub_pos.1 hx)) hv hv1 hs h.isOpen_complement (fun q hq => hq.2.1) hvL
  have hcc : c'.complement = c.complement := funext fun t => by rw [CobordismData.complement, hc'.1]
  exact ⟨T', F', by rwa [hcc, hc'.2.1], hF', c'', hc'', T'', F'', h'', hF'', hi.symm⟩

end FurtherProofs.Orbifold
