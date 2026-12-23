import Canon.Bridge.Proofs.Clasper.Assemble.Carried
import Canon.Bridge.Proofs.Clasper.Models
import Canon.Lemmas.Links2.Clasper.SameShape
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Chord
import Canon.Published2.GraphClasper.Standard

/-!
# The standard graph claspers

The proofs have standard claspers in `ℝ³`: `Canon.ClasperModels.chord` with one edge, and
`Canon.ClasperModels.basicClasper`, its case with two disk-leaves.  The official clasper with one
edge, `Published2.GraphClasper.chord`, is flat and lies in `ℝ × ℂ`.

## Main results

* `Published2.Links.GraphClasper.exists_image`: every clasper of the proofs has the framed link of
  the image of an official clasper with the same incidences and without twists, if its edges end at
  leaves or disk-leaves.
* `Published2.Links.GraphClasper.exists_image_chord`: the standard clasper with one edge.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.GraphClasper

open _root_.Clasper

section

variable {M : Type*} [TopologicalSpace M] [T2Space M] [Nonempty M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {N E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N] {o' : Manifold.Orientation I N}

/-- **Claspers with given incidences.**  Let the second end of every edge of a clasper `P` of the
proofs lie at a leaf or a disk-leaf.  Every official clasper with the incidences of `P` that has an
atlas without twists has an image, under an embedding of a neighbourhood, in the region of `P`, and
an orientation-preserving diffeomorphism, the identity off this region, carries the framed link of
the image onto that of `P`. -/
theorem exists_image (P : Canon.GraphClasper o.toOther) {nl nd nn : ℕ}
    (f : Fin nl ⊕ Fin nd ⊕ Fin nn ≃ Fin P.numConstituents) (hf : ∀ c, P.kind (f c) = kindOf c)
    (hends : ∀ v, (StarModel.starEnds P f hf (.inr (.inr v))).2 = false)
    {leaf : Fin nl → Set N} {diskLeaf : Fin nd → Set N} {node : Fin nn → Set N}
    {edge : Fin P.numEdges → Set N} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → N}
    (h : IsAtlas o' ∅ leaf diskLeaf node edge (StarModel.starEnds P f hf) (fun _ => false) χ) :
    ∃ (φ : N → M) (hφ : _) (U : Set M) (τ : Fin P.numEdges × Bool → Circle × ℂ → M)
      (D : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M),
      (Published2.GraphClasper.image
        { numLeaves := nl
          numDiskLeaves := nd
          numNodes := nn
          numEdges := P.numEdges
          leaf := leaf
          diskLeaf := diskLeaf
          node := node
          edge := edge
          exists_atlas' := ⟨_, _, _, h⟩ } o ∅ φ hφ).IsSurgeryTube U
            (fun i => Canon.solidTorusCover (τ i)) ∧ (∀ i, range (τ i) ⊆ U) ∧ U ⊆ P.region ∧
        (∀ x ∉ P.region, D x = x) ∧ o.Preserves o D ∧ P.IsCarriedLink D (Equiv.refl _) τ := by
  obtain ⟨ψ, hψ⟩ := ModelBridge.exists_backModel_isCarrying
  set m := ModelBridge.backModel
  have hA := m.isAtlas_starChart P f hf
  obtain ⟨τ, D, hD, hDout, -, hτ, hsub, hcar⟩ := m.exists_carriedLink hψ f hf
  obtain ⟨S, hS⟩ := Published2.GraphClasper.exists_isAtlas_untwisted hA hends
  obtain ⟨φ, hφ, h1, h2, h3, h4⟩ := Published2.GraphClasper.exists_image_eq
    { numLeaves := nl
      numDiskLeaves := nd
      numNodes := nn
      numEdges := P.numEdges
      leaf := leaf
      diskLeaf := diskLeaf
      node := node
      edge := edge
      exists_atlas' := ⟨_, _, _, h⟩ } h hS fun _ _ _ => Iff.rfl
  refine ⟨φ, hφ, ⋃ c, m.starChart P f c '' chartDomain c, τ, D, ?_, hsub,
    iUnion_subset (m.image_starChart_subset P f hf), hDout,
    (Manifold.Orientation.preserves_toOther_iff _ _ _).1 hD, hcar⟩
  refine ⟨StarModel.starEnds P f hf, m.edgeTwist P, m.starChart P f, ?_, rfl, hτ⟩
  dsimp only [Published2.GraphClasper.image]
  rw [h1, h2, h3, h4]
  exact hA

end

open Canon.Clasper (Constituent)

/-- **The standard clasper with one edge.**  For all kinds `k` of its two ends, the clasper
`Canon.ClasperModels.chord` of the proofs is the official flat clasper with one edge and ends of the
same kinds, embedded in `ℝ³`: an orientation-preserving diffeomorphism of `ℝ³`, the identity off the
region of the former, carries the framed link of the latter onto that of the former.  With
disk-leaves at both ends the former is `Canon.ClasperModels.basicClasper`. -/
theorem exists_image_chord (k : Fin 2 → Constituent) (hk : ∀ v, k v ≠ .node) :
    ∃ (l d : ℕ) (e : Fin l ⊕ Fin d ≃ Bool) (φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (hφ : _)
      (U : Set (EuclideanSpace ℝ (Fin 3)))
      (τ : Fin 1 × Bool → Circle × ℂ → EuclideanSpace ℝ (Fin 3))
      (D : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)),
      (∀ i, k (cond (e (.inl i)) 1 0) = .leaf) ∧ (∀ i, k (cond (e (.inr i)) 1 0) = .diskLeaf) ∧
      (Published2.GraphClasper.image (Published2.GraphClasper.chord e ∅ (fun _ _ _ h => h)
        fun _ => ⟨∅, by simp, by simp⟩) (Manifold.Orientation.euclidean 3) ∅ φ hφ).IsSurgeryTube U
          (fun i => Canon.solidTorusCover (τ i)) ∧ (∀ i, range (τ i) ⊆ U) ∧
        U ⊆ (Canon.ClasperModels.chord k hk).region ∧
        (∀ x ∉ (Canon.ClasperModels.chord k hk).region, D x = x) ∧
        (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) D ∧
        (Canon.ClasperModels.chord k hk).IsCarriedLink D (Equiv.refl _) τ := by
  have ho : Manifold.Orientation.ofOther (Canon.standardOrientation 3) =
      Manifold.Orientation.euclidean 3 := by
    rw [← Manifold.Orientation.toOther_euclidean]
    rfl
  rw [← ho]
  let P : Canon.GraphClasper (Manifold.Orientation.ofOther (Canon.standardOrientation 3)).toOther :=
    Canon.ClasperModels.chord k hk
  obtain ⟨l, d, nn, f, hf⟩ := exists_kindEquiv P.kind
  obtain rfl : nn = 0 := by
    rcases nn with _ | n
    · rfl
    · exact absurd (hf (.inr (.inr 0))) (hk _)
  let ends : Fin l ⊕ Fin d ⊕ Fin 0 × Fin 3 ≃ Fin 1 × Bool := StarModel.starEnds P f hf
  have hv : ∀ v : Fin 2, (cond (v == 1) 1 0 : Fin 2) = v := by decide
  have hf' : ∀ x, (cond (ends x).2 1 0 : Fin 2) = f (endConstituent x) := fun x =>
    (hv (StarModel.endAt P f hf x).1).trans (StarModel.endAt_spec P f hf x).1
  let e : Fin l ⊕ Fin d ≃ Bool := Equiv.ofBijective (fun x => (ends (Sum.map id .inl x)).2)
    ⟨fun x y h => Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩
      (ends.injective (Prod.ext (Subsingleton.elim _ _) h)), fun b => by
      obtain ⟨x | x | x, hx⟩ := ends.surjective (0, b)
      · exact ⟨.inl x, congrArg Prod.snd hx⟩
      · exact ⟨.inr x, congrArg Prod.snd hx⟩
      · exact x.1.elim0⟩
  have he : Published2.GraphClasper.chordEnds e = ends := Equiv.ext fun x => by
    refine Prod.ext (Subsingleton.elim _ _) ?_
    rcases x with x | x | x
    · rfl
    · rfl
    · exact x.1.elim0
  have h := Published2.GraphClasper.isAtlas_chord e (γ := ∅) (fun _ _ _ h => h)
    fun _ => ⟨∅, by simp, by simp⟩
  rw [he] at h
  obtain ⟨φ, hφ, U, τ, D, h1⟩ := exists_image P f hf (fun v => v.1.elim0) h
  exact ⟨l, d, e, φ, hφ, U, τ, D, fun i => (congrArg k (hf' (.inl i))).trans (hf (.inl i)),
    fun i => (congrArg k (hf' (.inr (.inl i)))).trans (hf (.inr (.inl i))), h1⟩

end Published2.Links.GraphClasper
