/-
The maps of a Dehn filling: the notion of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Manifold.DehnFilling
import Canon.Lemmas.Manifold3.DehnFillingBoundary
import Canon.Published2.DehnFilling

/-!
# The maps of a Dehn filling: the two notions agree

`Canon.IsDehnFillingBy e s j h` and the official `Published2.DehnFilling.IsFillingBy T c j g` both
say that maps of a space and of solid tori exhibit their target as a Dehn filling.  The first takes
parametrised tori `e i`, solid tori `S¹ × D²` and slopes `s i` as isotopy classes of curves, in any
space; the second takes components `T i` of the boundary of a 3-manifold, solid tori `D² × S¹` and
the curves `c i` themselves.

## Main results

* `Published2.Links.DehnFilling.isDehnFillingBy_iff`: for embedded tori in the boundary of a
  3-manifold the maps are the same, the curve `c i` being any one of the slope `s i`.
-/

open Set Metric Topology

noncomputable section

namespace Published2.Links.DehnFilling

variable {ι M N : Type*} [Finite ι] [TopologicalSpace M] [TopologicalSpace N]
  {e : ι → Canon.Torus → M} {s : ι → Canon.Slope} {j : M → N} {h : ι → Canon.SolidTorus → N}

/-- The meridians of the solid tori of a Dehn filling, read on the tori along which one fills. -/
theorem exists_curve (hf : Canon.IsDehnFillingBy e s j h) :
    ∃ k : ι → Circle → Canon.Torus,
      (∀ i, (s i).IsRepresentedBy (range (k i))) ∧
        ∀ i u, h i (Canon.SolidTorus.boundaryMap (1, u)) = j (e i (k i u)) := by
  have hk : ∀ i u, ∃ t, h i (Canon.SolidTorus.boundaryMap (1, u)) = j (e i t) := fun i u => by
    have hmem : h i (Canon.SolidTorus.boundaryMap (1, u)) ∈ j '' range (e i) := by
      rw [hf.image_torus i]
      exact ⟨_, ⟨(1, u), rfl⟩, rfl⟩
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hmem
    exact ⟨t, ht.symm⟩
  choose k hk using hk
  refine ⟨k, fun i => ?_, hk⟩
  convert hf.meridian_slope i using 1
  ext t
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨(1, u), rfl, hk i u⟩
  · rintro ⟨⟨a, u⟩, ha, hu⟩
    obtain rfl : a = 1 := ha
    exact ⟨u, (hf.isEmbedding i).injective
      (hf.isClosedEmbedding.injective ((hk i u).symm.trans hu))⟩

/-- **The maps of a Dehn filling.**  Let the tori `e i` be embedded in the boundary of a
3-manifold.  The maps `j` and `h i` exhibit their target as the Dehn filling along the slopes `s i`
in the sense of the proofs exactly if they do so officially, with the factors of the solid tori
exchanged, for some curves of these slopes. -/
theorem isDehnFillingBy_iff (hM : TopManifold.IsTopologicalManifold 3 M)
    (he : ∀ i, IsEmbedding (e i)) (hb : ∀ i, range (e i) ⊆ TopManifold.boundary 3 M) :
    Canon.IsDehnFillingBy e s j h ↔
      ∃ k : ι → Circle → Canon.Torus, (∀ i, (s i).IsRepresentedBy (range (k i))) ∧
        DehnFilling.IsFillingBy (fun i => range (e i)) (fun i u => e i (k i u)) j
          fun i => h i ∘ Homeomorph.prodComm (closedBall (0 : ℂ) 1) Circle := by
  set σ := Homeomorph.prodComm (closedBall (0 : ℂ) 1) Circle
  constructor
  · intro hf
    obtain ⟨k, hk, hm⟩ := exists_curve hf
    have hr : ∀ i, range (h i ∘ σ) = range (h i) := fun i => σ.surjective.range_comp _
    have hbd : ∀ i, (h i ∘ σ) '' {x : closedBall (0 : ℂ) 1 × Circle | ‖(x.1 : ℂ)‖ = 1} =
        j '' range (e i) := fun i => by
      rw [hf.image_torus i, ← Canon.prodComm_image_boundary, ← image_comp]
      rfl
    have hg : Manifold3.IsDehnFillingGluing j (fun i => h i ∘ σ) (fun i => range (e i))
        fun i u => e i (k i u) :=
      ⟨hf.isClosedEmbedding, fun i => (hf.isClosedEmbedding_solidTorus i).comp σ.isClosedEmbedding,
        fun i l hil => by simpa only [hr, Function.onFun] using hf.disjoint hil,
        by simpa only [hr] using hf.union_eq_univ,
        fun i => by rw [hr, hf.inter_eq i, hf.image_torus i], hbd, hm⟩
    have hd := hg.isDehnFilling_of_subset_boundary hM hb
    exact ⟨k, hk, hd.1, hd.2.1, hg⟩
  · rintro ⟨k, hk, -, -, hg⟩
    exact hg.isDehnFillingBy he (fun _ => rfl) (fun _ _ => rfl) hk

end Published2.Links.DehnFilling
