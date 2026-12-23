import Canon.Lemmas.NegativeDefiniteFilling.ChernClass.Extension
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.ChernClass.Comparison
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.ChernClass.Removal
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.RelativeCohomology.Forget
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# The first Chern class of a `Spin^c` structure

Every almost complex pair of a compact four-manifold has exactly one first Chern class, and
pairs of one `Spin^c` structure have the same: an isotopy off a one-manifold `C` gives a family of
planes over `[0, 1] × (X ∖ C)`, and restriction to `X ∖ C` loses no class of degree two.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.AlmostComplexPair.existsUnique_isChernClass`.
* `FurtherProofs.DInvariant.FloerAnalysis.IsAlmostComplexFamilyOn.chernClass_planeFamily`.
* `FurtherProofs.DInvariant.FloerAnalysis.AlmostComplexPair.isChernClass_iff_of_spinC_eq`.
-/

open scoped Manifold ContDiff

open Set TopologicalSpace AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

/-- A family of planes is its assignment of planes. -/
theorem PlaneFamily.eq_of_plane {B : Type} [TopologicalSpace B] {N : ℕ} {T T' : PlaneFamily B N}
    (h : T.plane = T'.plane) : T = T' := by
  cases T
  cases T'
  cases h
  rfl

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}

namespace IsAlmostComplexFamilyOn

variable {U : Set X} {H : ℝ → ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
  (hH : IsAlmostComplexFamilyOn oX U H)

include hH in
/-- A family is continuous in time and on the vectors over its domain. -/
theorem continuousAt_apply {Z : Type} [TopologicalSpace Z] {t : Z → ℝ} (ht : Continuous t)
    (ht' : ∀ z, t z ∈ Icc (0 : ℝ) 1) {b : Z → X} (hb : ∀ z, b z ∈ U)
    {f : ∀ z, TangentSpace (𝓡∂ 4) (b z)} {z₀ : Z}
    (hf : ContinuousAt (fun z => (⟨b z, f z⟩ : TangentBundle (𝓡∂ 4) X)) z₀) :
    ContinuousAt (fun z => (⟨b z, H (t z) (b z) (f z)⟩ : TangentBundle (𝓡∂ 4) X)) z₀ :=
  have h2 : ∀ z, (t z, (⟨b z, f z⟩ : TangentBundle (𝓡∂ 4) X)) ∈
      Icc (0 : ℝ) 1 ×ˢ (Bundle.TotalSpace.proj ⁻¹' U) := fun z => ⟨ht' z, hb z⟩
  Filter.Tendsto.comp (hH.1 _ (h2 z₀)) (tendsto_nhdsWithin_iff.2
    ⟨(ht.continuousAt.prodMk hf).tendsto, Filter.Eventually.of_forall h2⟩)

/-- The planes of the structure at time `t` of a family. -/
def planeFamily (t : unitInterval) {n : ℕ} {ι : X → EuclideanSpace ℝ (Fin n)}
    (hι : ContMDiff (𝓡∂ 4) (𝓡 n) ∞ ι)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡∂ 4) (𝓡 n) ι x)) : PlaneFamily U n :=
  tangentPlanes (fun x : U => H t x) (fun x => (hH.2 t t.2 x x.2).1)
    (fun _ _ => hH.continuousAt_apply continuous_const (fun _ => t.2) fun x : U => x.2)
    continuous_subtype_val hι hinj

/-- **The first Chern class of the planes is the same at both ends of a family.** -/
theorem chernClass_planeFamily [SecondCountableTopology X] {n : ℕ}
    {ι : X → EuclideanSpace ℝ (Fin n)} (hι : ContMDiff (𝓡∂ 4) (𝓡 n) ∞ ι)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡∂ 4) (𝓡 n) ι x)) :
    (hH.planeFamily 0 hι hinj).chernClass ℤ = (hH.planeFamily 1 hι hinj).chernClass ℤ := by
  let T := tangentPlanes (b := fun z : unitInterval × U => (z.2 : X)) (fun z => H z.1 z.2)
    (fun z => (hH.2 z.1 z.1.2 z.2 z.2.2).1)
    (fun _ _ => hH.continuousAt_apply (continuous_subtype_val.comp continuous_fst)
      (fun z => z.1.2) fun z : unitInterval × U => z.2.2)
    (continuous_subtype_val.comp continuous_snd) hι hinj
  let i : unitInterval → C(U, unitInterval × U) := fun t =>
    (ContinuousMap.const _ t).prodMk (ContinuousMap.id _)
  have hi : (i 0).Homotopic (i 1) :=
    ⟨⟨⟨fun p => (p.1, p.2), by fun_prop⟩, fun _ => rfl, fun _ => rfl⟩⟩
  rw [show hH.planeFamily 0 hι hinj = T.comap (i 0) from PlaneFamily.eq_of_plane rfl,
    show hH.planeFamily 1 hι hinj = T.comap (i 1) from PlaneFamily.eq_of_plane rfl,
    PlaneFamily.chernClass_comap, PlaneFamily.chernClass_comap,
    singularCohomologyB.map_eq_of_homotopic ℤ ℤ 2 hi]

end IsAlmostComplexFamilyOn

variable [T2Space X] [CompactSpace X]

namespace AlmostComplexPair

open _root_.FloerAnalysis.AlmostComplexPair

/-- **The first Chern class of a pair exists and is unique.** -/
theorem existsUnique_isChernClass (S : AlmostComplexPair oX) : ∃! c, S.IsChernClass c := by
  have : SecondCountableTopology (EuclideanHalfSpace 4) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0})
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) X
  obtain ⟨n, ι, hι, -, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ 4) (M := X)
  simp only [S.isChernClass_iff hι hinj]
  obtain ⟨γ, hγ⟩ := surjective_restrict_compl_finset S.punctures S.isInterior
    ((S.planeFamily ι hι hinj).chernClass ℤ)
  obtain ⟨c, hc⟩ := (relativeCohomology.forget_empty_bijective ℤ ℤ (rfl : (∅ : Set X) = ∅) 2).2 γ
  refine ⟨c, ?_, fun c' hc' => ?_⟩
  · show singularCohomologyB.map ℤ ℤ 2 _ _ = _
    rw [hc]
    exact hγ
  · exact relativeCohomology.forget_injective_of_eq_empty ℤ ℤ rfl 2
      (injective_restrict_compl_finite (S.punctures.finite_toSet)
        (hc'.trans (by rw [hc]; exact hγ.symm)))

/-- Homologous pairs have the same first Chern class. -/
theorem eq_of_homologous {S S' : AlmostComplexPair oX} (h : S.Homologous S')
    {c c' : relativeCohomology ℤ X ℤ (∅ : Set X) 2} (hc : S.IsChernClass c)
    (hc' : S'.IsChernClass c') : c = c' := by
  have : SecondCountableTopology (EuclideanHalfSpace 4) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0})
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) X
  obtain ⟨n, ι, hι, -, hinj⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ 4) (M := X)
  rw [S.isChernClass_iff hι hinj] at hc
  rw [S'.isChernClass_iff hι hinj] at hc'
  obtain ⟨C, H, hC, hP, hH, hends⟩ := h
  let r : C(↥Cᶜ, ↥(S.punctures : Set X)ᶜ) :=
    inclusionMap (compl_subset_compl.2 ((subset_union_left).trans hP))
  let r' : C(↥Cᶜ, ↥(S'.punctures : Set X)ᶜ) :=
    inclusionMap (compl_subset_compl.2 ((subset_union_right).trans hP))
  have e0 : hH.planeFamily 0 hι hinj = (S.planeFamily ι hι hinj).comap r :=
    PlaneFamily.eq_of_plane (funext fun x => by
      show range (complexifiedDiff ι (H ((0 : unitInterval) : ℝ) x)) =
        range (complexifiedDiff ι (S.J x))
      rw [Icc.coe_zero, (hends x.1 x.2).1])
  have e1 : hH.planeFamily 1 hι hinj = (S'.planeFamily ι hι hinj).comap r' :=
    PlaneFamily.eq_of_plane (funext fun x => by
      show range (complexifiedDiff ι (H ((1 : unitInterval) : ℝ) x)) =
        range (complexifiedDiff ι (S'.J x))
      rw [Icc.coe_one, (hends x.1 x.2).2])
  have key : singularCohomologyB.map ℤ ℤ 2 r ((S.planeFamily ι hι hinj).chernClass ℤ) =
      singularCohomologyB.map ℤ ℤ 2 r' ((S'.planeFamily ι hι hinj).chernClass ℤ) := by
    rw [← PlaneFamily.chernClass_comap, ← PlaneFamily.chernClass_comap, ← e0, ← e1,
      hH.chernClass_planeFamily hι hinj]
  rw [← hc, ← hc', ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
    ← LinearMap.comp_apply (singularCohomologyB.map ℤ ℤ 2 r'),
    ← singularCohomologyB.map_comp] at key
  exact relativeCohomology.forget_injective_of_eq_empty ℤ ℤ rfl 2
    (injective_restrict_compl_oneManifold hC key)

/-- **Pairs of one `Spin^c` structure have the same first Chern class.** -/
theorem isChernClass_iff_of_spinC_eq {S S' : AlmostComplexPair oX} (h : S.spinC = S'.spinC)
    (c : relativeCohomology ℤ X ℤ (∅ : Set X) 2) : S.IsChernClass c ↔ S'.IsChernClass c := by
  suffices key : ∀ c c', S.IsChernClass c → S'.IsChernClass c' → c = c' by
    constructor <;> intro hc
    · obtain ⟨c', hc'⟩ := S'.existsUnique_isChernClass.exists
      rwa [key c c' hc hc']
    · obtain ⟨c', hc'⟩ := S.existsUnique_isChernClass.exists
      rwa [← key c' c hc' hc]
  have hr : Relation.EqvGen Homologous S S' := Quot.eqvGen_exact h
  clear h c
  induction hr with
  | rel S S' h => exact fun c c' hc hc' => eq_of_homologous h hc hc'
  | refl S => exact fun c c' hc hc' => S.existsUnique_isChernClass.unique hc hc'
  | symm S S' _ ih => exact fun c c' hc hc' => (ih c' c hc' hc).symm
  | trans S S' S'' _ _ ih ih' =>
    intro c c'' hc hc''
    obtain ⟨c', hc'⟩ := S'.existsUnique_isChernClass.exists
    exact (ih c c' hc hc').trans (ih' c' c'' hc' hc'')

end AlmostComplexPair

end FurtherProofs.DInvariant.FloerAnalysis

end
