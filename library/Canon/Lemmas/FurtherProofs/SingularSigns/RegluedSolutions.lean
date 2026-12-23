/-
Regular data of a cobordism, on bundles which differ along closed components of the surface.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Cylindrical
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Dimensions
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.GluedIsomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.IsomorphicProblems
import Canon.Lemmas.FurtherProofs.SingularCobordism.CarriedTerm
import Canon.Lemmas.FurtherProofs.SingularSigns.RegularSolutions

/-!
# Regular data on all bundles of a cobordism

The data of a cobordism of links are regular if the linearised equations at all solutions are onto,
for all singular bundle data which differ along closed components of the surface.  If each bundle
over the orbifold of the cobordism which is changed between the ends comes from such data, then
there are no solutions of negative dimension on any of them.

## Main result

* `SingularInstanton.CobordismData.hasRegluedDimensions`: **regular data on all bundles**.
-/

open scoped Manifold ContDiff Quaternion
open Set SingularInstanton MeasureTheory
open Metric (sphere)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

variable {Z Y : Set (ℝ × ℍ[ℝ])}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}
  [MeasurableSpace (ConeManifold D)] [BorelSpace (ConeManifold D)] {N₁ N₀ : SliceDatum (𝓡 3)}
  [ConnectedSpace N₁.Slice] [ConnectedSpace N₀.Slice]
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₁.Slice)]
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₀.Slice)]
  {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {R₁ R₀ : Gram} {R : Gram4}
  {M₁ M₀ : Form} {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]} {n₁ n₀ : ℕ}
  {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {c : CobordismData Z a₁ a₀} {S₁ : SliceTerm N₁.bundle}
  {S₀ : SliceTerm N₀.bundle}

/-- **Regular data on all bundles**: there are no solutions of negative dimension on any bundle
which is changed between the ends, if these bundles come from regular data. -/
theorem _root_.SingularInstanton.CobordismData.hasRegluedDimensions
    (hc : ∀ c' ∈ c.bundles Y, c'.IsTransverse) (hD : IsStructureOf D Z c.metric)
    (h : IsCobordism c.complement c.metric c.model R F
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    (h₁ : IsSphere Γ₁.complement a₁.metric M₁ R₁ N₁.bundle r₁)
    (h₀ : IsSphere Γ₀.complement a₀.metric M₀ R₀ N₀.bundle r₀)
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) c.complement R
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
      Γ₁.complement R₁ r₁ 0)
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) c.complement R
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
      Γ₀.complement R₀ r₀ 1)
    (hf₁ : IsTermOf Γ₁.complement R₁ r₁ a₁.metric M₁ a₁.perturbation N₁.term)
    (hf₀ : IsTermOf Γ₀.complement R₀ r₀ a₀.metric M₀ a₀.perturbation N₀.term)
    (hS₁ : IsTermOf Γ₁.complement R₁ r₁ a₁.metric M₁ c.secondary₁ S₁)
    (hS₀ : IsTermOf Γ₀.complement R₀ r₀ a₀.metric M₀ c.secondary₀ S₀) {Q : Family F Unit}
    (hQ : Q.metric () = 1) (hQW : Q.IsCylindrical W)
    (hQC : ∀ C, {x | 1 / 4 ≤ W.time x} ⊆ C → Q.IsWithin C)
    (hQP : IsPathTermOf F c.complement R c.model
      (fun q : ConeManifold D => (q.1, toQuaternion q.2)) c.perturbation (Q.term ()))
    (hQt : ∀ ⦃A A' : ConeManifold D → FormSpace⦄, F.IsConnection A → F.IsConnection A' → ∀ ⦃x⦄,
      (∀ y : ConeManifold D, y.1 = x.1 → A y = A' y) → Q.term () A x = Q.term () A' x)
    (hC : ∀ {T' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
      {F' : QuaternionBundle T'} {N B : Set (ConeManifold D)},
      F'.IsRelative F {q | q.1 ∈ Iic 0 ∪ Ici 1} → Disjoint B {q | q.1 ∈ Iic 0 ∪ Ici 1} →
        F'.IsReglued F N B → ∃ c' ∈ c.bundles Y,
          ∃ (T'' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
            (F'' : QuaternionBundle T''), IsCobordism c'.complement c'.metric c'.model R F''
              (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2)) ∧
            F''.IsRelative F {q | q.1 ∈ Iic 0 ∪ Ici 1} ∧
              F.AreIsomorphicAlong {q | q.1 ∈ Iic 0 ∪ Ici 1} F'' F') :
    Q.HasRegluedDimensions W {q | q.1 ∈ Iic 0 ∪ Ici 1} univ 0 := by
  have hΘ : IsClosed {q : ConeManifold D | q.1 ∈ Iic (0 : ℝ) ∪ Ici 1} :=
    (isClosed_Iic.union isClosed_Ici).preimage continuous_fst
  have hW (x : ConeManifold D) (hx : 0 < W.time x) : x.1 ∈ Iic (0 : ℝ) ∪ Ici 1 := by
    obtain ⟨k | k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx <;>
      obtain rfl := Subsingleton.elim k 0
    · have hp : 0 < -1 * p.1 := ((W.endAt (.inl 0)).mem_source_map p).1 hp
      exact .inl ((congrArg Prod.fst (hk₁.map_eq p hp)).trans_le (by dsimp only; linarith))
    · have hp : 0 < 1 * p.1 := ((W.endAt (.inr 0)).mem_source_map p).1 hp
      exact .inr ((congrArg Prod.fst (hk₀.map_eq p hp)).ge.trans' (by dsimp only; linarith))
  have hWC : {x | 1 / 4 ≤ W.time x} ⊆ {q : ConeManifold D | q.1 ∈ Iic (0 : ℝ) ∪ Ici 1} :=
    fun x hx => hW x ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hx)
  refine ⟨hΘ, hW, hQC _ hWC, fun {T' F' N B} h' hB hF' x d z hz hzU => ?_⟩
  obtain ⟨c', hc', T'', F'', h'', hF, U, b, g, hU, hg⟩ := hC h' hB hF'
  have hreg := hc c' hc'
  obtain ⟨hs, hm, he₁, he₀, -⟩ := hc'
  have hcc : c'.complement = c.complement := funext fun t => by
    rw [CobordismData.complement, hs]
  have hcP : c'.perturbation = c.perturbation := by
    rw [CobordismData.perturbation, he₁, he₀]
  have hA : ∀ t ∈ Iic (0 : ℝ) ∪ Ici 1, ∀ x ∈ c.complement t, ∀ μ,
      InstantonKnot.component c'.model μ t x = InstantonKnot.component c.model μ t x := by
    rintro t (ht | ht) x hx μ
    · obtain ⟨h1, h2⟩ := c.model_ends.1 t ht x (c.complement_of_nonpos ht ▸ hx)
      obtain ⟨h3, h4⟩ := c'.model_ends.1 t ht x (c.complement_of_nonpos ht ▸ hx)
      exact μ.cases (h3.trans h1.symm) fun k => (h4 k).trans (h2 k).symm
    · obtain ⟨h1, h2⟩ := c.model_ends.2 t ht x (c.complement_of_one_le ht ▸ hx)
      obtain ⟨h3, h4⟩ := c'.model_ends.2 t ht x (c.complement_of_one_le ht ▸ hx)
      exact μ.cases (h3.trans h1.symm) fun k => (h4 k).trans (h2 k).symm
  have hP : ∀ t ∉ Iic (0 : ℝ) ∪ Ici 1, ∀ B, c.perturbation t B = 0 := fun t ht B => by
    rw [CobordismData.perturbation, endPerturbation, if_neg fun h : t ≤ 0 => ht (.inl h),
      if_neg fun h : 1 ≤ t => ht (.inr h)]
  have h1 := c'.isRegularTo (W := hF.ends W hW) (Q := hF.carryFamily hΘ (hQC _ hWC)) hreg (hm ▸ hD)
    h'' h₁ h₀ ⟨hk₁.map_eq, fun t ht => hcc ▸ hk₁.slice_eq t ht, hk₁.frame_eq⟩
    ⟨hk₀.map_eq, fun t ht => hcc ▸ hk₀.slice_eq t ht, hk₀.frame_eq⟩ hf₁ hf₀ (he₁ ▸ hS₁) (he₀ ▸ hS₀)
    ((congrArg hF.isIdentification_frame.carryMetric hQ).trans rfl)
    (hQW.carry_of_isRelative hF hΘ _ hW)
    (hcc ▸ hcP ▸ h.isPathTermOf_carryFamily (Θ := Iic 0 ∪ Ici 1) hF hΘ (hQC _ hWC) hA hP hQP)
    (hF.carryFamily_term_congr (r := fun q : ConeManifold D => (q.1, toQuaternion q.2))
      (Θ := Iic 0 ∪ Ici 1) hΘ (hQC _ hWC) hQt) x (-1)
  have h2 := QuaternionBundle.AreIsomorphicAlong.isRegularTo (r := 1 / 4) (K := univ) (k := -1)
    (QuaternionBundle.AreIsomorphicAlong.symm ⟨U, b, g, hU, hg.filter_mono (nhdsSet_mono hWC)⟩)
    (by norm_num) h' hF hΘ hW (hQC _ hWC) (hQC _ subset_rfl) (by simpa using h1)
  exact not_lt.1 fun hd => hd.not_ge (h2.nonneg ⟨hz.1, hz.2.1, hzU⟩ hz.2.2 (by omega))

end FurtherProofs.Orbifold
