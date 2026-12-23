import Canon.Bridge.Proofs.Surface.MappingClassPresentation.Isotopy
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.CutSystem.Action.Proofs.Homotopic
import Canon.Lemmas.Surface.Intersection

/-!
# Cut systems fixed by homeomorphisms

A homeomorphism that carries each curve of a cut system to a curve freely homotopic to one of
them, in either direction, fixes the cut system. Conversely a homeomorphism fixing the cut system
is isotopic to one that carries the union of the curves into itself and fixes a given point off
them.
-/

open Set Function

open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

omit [CompactSpace S] in
/-- Isotopic homeomorphisms have one mapping class. -/
theorem HomeoMod.mk_eq_mk_of_family {o : Manifold.Orientation (𝓡 2) S}
    {f f' : homeoGroup o (∅ : Set S)} {G : I → S ≃ₜ S}
    (hG : Continuous fun q : I × S => G q.1 q.2) (h0 : G 0 = Homeomorph.refl S)
    (h1 : ∀ z, G 1 ((f : S ≃ₜ S) z) = (f' : S ≃ₜ S) z) :
    (QuotientGroup.mk f : HomeoMod o (∅ : Set S)) = QuotientGroup.mk f' := by
  refine HomeoMod.mk_eq_mk_iff.2 (Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun q => G q.1 ((f : S ≃ₜ S) q.2), hG.comp (continuous_fst.prodMk
      ((f : S ≃ₜ S).continuous.comp continuous_snd))⟩, fun z => ?_, h1, fun t => ?_⟩)
  · show G 0 ((f : S ≃ₜ S) z) = (f : S ≃ₜ S) z
    rw [h0]
    rfl
  · have h : G t ∈ homeoGroup o (∅ : Set S) := mem_homeoGroup_empty <| by
      simpa using Manifold.Orientation.homeomorphPreserves_of_family (o := o)
        (F := fun s => G (s * t))
        (hG.comp (((continuous_fst).mul continuous_const).prodMk continuous_snd))
        (by simp [h0]; rfl)
    exact ⟨G t * f, mul_mem h f.2, fun z => rfl⟩

namespace CutSystem

/-- A smooth closed curve freely homotopic, in either direction, to a curve of a cut system is
isotopic to it. -/
theorem isotopicWithCompactSupport_of_loopHomotopic (o : Manifold.Orientation (𝓡 2) S) {n : ℕ}
    {x : Fin n → Canon.SimpleClosedCurve (𝓡 2) S} (hx : Canon.IsCutSystem x) (i : Fin n)
    {y : Canon.SimpleClosedCurve (𝓡 2) S} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (h : LoopHomotopic (x i).toFun fun s => y.toFun (ε * s)) :
    IsotopicWithCompactSupport (x i).range y.range := by
  have hdense : Dense (⋃ j, (x j).range)ᶜ := dense_compl_iUnion_range (by simp)
    (fun j => (x j).contMDiff_toFun) fun j => (x j).periodic
  have hx1 : Canon.IsCutSystem fun _ : Fin 1 => x i := by
    refine ⟨Subsingleton.pairwise, hx.2.subset_closure ?_ (hdense.closure_eq ▸ subset_univ _)⟩
    rw [iUnion_const]
    exact compl_subset_compl.2 (subset_iUnion (fun j => (x j).range) i)
  obtain ⟨F, hF, h0, h1⟩ := exists_isotopy_image_iUnion_eq o hx1
    (y := fun _ : Fin 1 => y) Subsingleton.pairwise (ε := fun _ => ε) (fun _ => hε) fun _ => h
  rw [iUnion_const, iUnion_const] at h1
  exact h1 ▸ IsotopicWithCompactSupport.of_family F hF h0 isCompact_univ
    (fun _ z hz => absurd trivial hz) _

end CutSystem

end FurtherProofs.DInvariant.Surface
