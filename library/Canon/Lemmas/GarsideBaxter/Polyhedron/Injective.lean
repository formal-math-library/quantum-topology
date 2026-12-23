import Canon.Lemmas.GarsideBaxter.Polyhedron.Contiguity

/-!
# Complexes carried along an injective map of vertices

A complex and its image under an injective map of vertices are finitely null together.

* `GarsideBaxter.Polyhedron.preimageComplex`: the sets whose image is a face.
* `GarsideBaxter.Polyhedron.IsFinitelyNull.map_injective`: the image of a finitely null complex
  under an injective map of vertices is finitely null.
* `GarsideBaxter.Polyhedron.IsFinitelyNull.of_map_injective`: the converse.
-/

open Set Topology

namespace GarsideBaxter.Polyhedron

variable {V W : Type*} [DecidableEq W] {K : PreAbstractSimplicialComplex V}
  {L : PreAbstractSimplicialComplex W} {f : V → W}

/-- Weights composed with an injective map lie in the simplex of the preimage. -/
theorem comp_mem_simplex (hf : Function.Injective f) {σ : Finset V} {z : W → ℝ}
    (hz : z ∈ simplex (σ.image f)) : z ∘ f ∈ simplex σ :=
  ⟨fun v => hz.1 (f v), fun v hv => hz.2.1 (f v) fun h => hv <| by
      obtain ⟨x, hx, hxv⟩ := Finset.mem_image.1 h
      exact hf hxv ▸ hx,
    by simpa [Finset.sum_image hf.injOn] using hz.2.2⟩

/-- The complex of the sets whose image is a face. -/
def preimageComplex (L : PreAbstractSimplicialComplex W) (f : V → W) :
    PreAbstractSimplicialComplex V where
  faces := {σ | σ.image f ∈ L.faces}
  isRelLowerSet_faces := fun _ hσ => ⟨Finset.image_nonempty.1 (L.isRelLowerSet_faces hσ).1,
    fun _ h hne => (L.isRelLowerSet_faces hσ).2 (Finset.image_subset_image h) (hne.image f)⟩

/-- Below the image of `K` the preimage lies in `K`. -/
theorem preimageComplex_le (hf : Function.Injective f) (hL : L ≤ K.map f) :
    preimageComplex L f ≤ K := fun σ hσ => by
  obtain ⟨τ, hτ, he⟩ := hL hσ
  exact Finset.image_injective hf he ▸ hτ

/-- The preimage of a finite complex is finite. -/
theorem finite_preimageComplex (hf : Function.Injective f) (hL : L.faces.Finite) :
    (preimageComplex L f).faces.Finite :=
  hL.preimage (Finset.image_injective hf).injOn

/-- On a subcomplex of the image of `K` weights composed with `f` lie in the preimage. -/
theorem comp_mem_carrier (hf : Function.Injective f) (hL : L ≤ K.map f) (z : carrier L) :
    (fun v => (z : W → ℝ) (f v)) ∈ carrier (preimageComplex L f) := by
  obtain ⟨σ, hσ, hz⟩ := mem_carrier.1 z.2
  obtain ⟨τ, -, rfl⟩ := hL hσ
  exact mem_carrier.2 ⟨τ, hσ, comp_mem_simplex hf hz⟩

/-- Composing weights with `f`, on a subcomplex of the image of `K`. -/
def pullMap (hf : Function.Injective f) (hL : L ≤ K.map f) :
    C(carrier L, carrier (preimageComplex L f)) :=
  ⟨fun z => ⟨_, comp_mem_carrier hf hL z⟩, Continuous.subtype_mk
    ((continuous_pi fun v => continuous_apply (f v)).comp continuous_subtype_val) _⟩

/-- **Transport.**  The image of a finitely null complex under an injective map of vertices is
finitely null. -/
theorem IsFinitelyNull.map_injective (hK : IsFinitelyNull K) (hf : Function.Injective f) :
    IsFinitelyNull (K.map f) := by
  classical
  refine ⟨hK.1.image _, fun Z _ _ _ L hL hLK g => ?_⟩
  obtain ⟨L₁, h₁, hL₁, hL₁K, hnull⟩ := hK.2 Z _ (finite_preimageComplex hf hL)
    (preimageComplex_le hf hLK) ((pullMap hf hLK).comp g)
  have hLL₁ : L ≤ L₁.map f := fun σ hσ => by
    obtain ⟨τ, hτ, rfl⟩ := hLK hσ
    exact ⟨τ, h₁ hσ, rfl⟩
  let s := hL₁.toFinset.biUnion id
  have hs : ∀ σ ∈ L₁.faces, σ ⊆ s := fun σ hσ =>
    Finset.subset_biUnion_of_mem id (hL₁.mem_toFinset.2 hσ)
  refine ⟨L₁.map f, hLL₁, hL₁.image _, ?_, ?_⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨σ, hL₁K hσ, rfl⟩
  have hcomp : (pushMap (K := L₁.map f) s hs f fun σ hσ => ⟨σ, hσ, rfl⟩).comp
      ((inclusion h₁).comp ((pullMap hf hLK).comp g)) = (inclusion hLL₁).comp g := by
    ext z : 2
    obtain ⟨σ, hσ, hz⟩ := mem_carrier.1 (g z).2
    obtain ⟨τ, hτ, rfl⟩ := hLK hσ
    funext w
    change ∑ v ∈ s with f v = w, (g z : W → ℝ) (f v) = (g z : W → ℝ) w
    by_cases hw : ∃ v ∈ s, f v = w
    · obtain ⟨v, hv, rfl⟩ := hw
      exact Finset.sum_eq_single_of_mem v (Finset.mem_filter.2 ⟨hv, rfl⟩)
        fun b hb hne => absurd (hf (Finset.mem_filter.1 hb).2) hne
    · rw [Finset.sum_eq_zero fun v hv =>
        absurd ⟨v, Finset.mem_filter.1 hv⟩ hw, hz.2.1 w fun h => ?_]
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h
      exact hw ⟨v, hs τ (h₁ hσ) hv, rfl⟩
  exact hcomp ▸ hnull.comp_right _

/-- A complex is finitely null when its image under an injective map of vertices is. -/
theorem IsFinitelyNull.of_map_injective (hf : Function.Injective f)
    (hK : IsFinitelyNull (K.map f)) : IsFinitelyNull K := by
  classical
  refine ⟨?_, fun Z _ _ _ L hL hLK g => ?_⟩
  · obtain ⟨_, σ, hσ, -⟩ := hK.1
    exact ⟨σ, hσ⟩
  let s := hL.toFinset.biUnion id
  have hs : ∀ σ ∈ L.faces, σ ⊆ s := fun σ hσ =>
    Finset.subset_biUnion_of_mem id (hL.mem_toFinset.2 hσ)
  let push : C(carrier L, carrier (L.map f)) := pushMap s hs f fun σ hσ => ⟨σ, hσ, rfl⟩
  obtain ⟨L', hle, hfin, hL'K, hnull⟩ := hK.2 Z (L.map f) (hL.image _)
    (by rintro _ ⟨σ, hσ, rfl⟩; exact ⟨σ, hLK hσ, rfl⟩) (push.comp g)
  have h₁ : L ≤ preimageComplex L' f := fun σ hσ => hle ⟨σ, hσ, rfl⟩
  refine ⟨_, h₁, finite_preimageComplex hf hfin, preimageComplex_le hf hL'K, ?_⟩
  have hcomp : (inclusion h₁).comp g =
      (pullMap hf hL'K).comp ((inclusion hle).comp (push.comp g)) := by
    ext z : 2
    obtain ⟨σ, hσ, hz⟩ := mem_carrier.1 (g z).2
    funext v
    change (g z : V → ℝ) v = ∑ u ∈ s with f u = f v, (g z : V → ℝ) u
    rw [Finset.sum_eq_single v (fun b hb hne => absurd (hf (Finset.mem_filter.1 hb).2) hne)
      fun hv => hz.2.1 v fun h => hv (Finset.mem_filter.2 ⟨hs σ hσ h, rfl⟩)]
  exact hcomp ▸ hnull.comp_right (pullMap hf hL'K)

end GarsideBaxter.Polyhedron
