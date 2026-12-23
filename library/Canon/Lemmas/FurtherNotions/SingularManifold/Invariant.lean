import Canon.Lemmas.FurtherNotions.SingularManifold.Collars
import Canon.Lemmas.Manifold.BumpEmbedding

/-!
# Embeddings constant along the collars

A manifold with commuting collars has a smooth map to a euclidean space that is constant along the
collars and, together with the distances, an embedding.
-/

open Real Set Function Filter Topology

open scoped ContDiff Manifold

namespace CobordismSingularities

variable {d : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin d)) S]
  {ι : Type*} {a : ℝ} {h : ι → S → ℝ} {σ : ι → ℝ × S → S}

namespace IsCollared

/-- A smooth map to a euclidean space that is constant along the collars and, with the levelled
heights, an embedding. -/
theorem exists_invariant [Finite ι] [T2Space S] [IsManifold (𝓡 d) ∞ S]
    (H : IsCollared d a h σ) :
    ∃ (N : ℕ) (α : S → Fin N → ℝ), ContMDiff (𝓡 d) 𝓘(ℝ, Fin N → ℝ) ∞ α ∧
      Bornology.IsBounded (range α) ∧
      (∀ i x r, h i x ≤ a → 0 < r → r ≤ a → α (σ i (r, x)) = α x) ∧
      (∀ x y, α x = α y → (∀ i, levelOff a (h i x) = levelOff a (h i y)) → x = y) ∧
      ∀ x (v : TangentSpace (𝓡 d) x), mfderiv (𝓡 d) 𝓘(ℝ, Fin N → ℝ) α x v = 0 →
        (∀ i, mfderiv (𝓡 d) 𝓘(ℝ) (fun y => levelOff a (h i y)) x v = 0) → v = 0 := by
  have := Fintype.ofFinite ι
  obtain ⟨κ, K⟩ := H.exists_isPush Finset.univ
  have hK : IsCompact {x : S | ∀ i, a ≤ h i x} := H.isCompact_le a H.pos
  obtain ⟨N, j, U, hj, -, hKU, hinj, himm, -⟩ := Manifold.exists_bumpMap_of_isCompact
    (I := 𝓡 d) hK fun x _ => BoundarylessManifold.isInteriorPoint
  have hκ : ∀ x, κ x ∈ {x : S | ∀ i, a ≤ h i x} := fun x i => by
    rw [K.height_mem i (Finset.mem_univ i)]
    exact le_pushIn H.pos
  let L : (Fin N → EuclideanSpace ℝ (Fin d) × ℝ) ≃L[ℝ]
      (Fin (Module.finrank ℝ (Fin N → EuclideanSpace ℝ (Fin d) × ℝ)) → ℝ) :=
    (Module.finBasis ℝ (Fin N → EuclideanSpace ℝ (Fin d) × ℝ)).equivFunL
  have hjκ : ContMDiff (𝓡 d) 𝓘(ℝ, Fin N → EuclideanSpace ℝ (Fin d) × ℝ) ∞ (j ∘ κ) :=
    hj.comp K.smooth
  refine ⟨_, fun x => L (j (κ x)), L.contDiff.contMDiff.comp hjκ, ?_, fun i x r hx h0 hr => ?_,
    fun x y he hl => ?_, fun x v hv hl => ?_⟩
  · refine ((hK.image hj.continuous).image L.continuous).isBounded.subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨_, hκ x, rfl⟩, rfl⟩
  · exact congrArg (fun y => L (j y)) (K.slide_mem i (Finset.mem_univ i) x r hx h0 hr)
  · exact K.injective x y (hinj _ (hKU (hκ y)) _ (L.injective he)) fun i _ => hl i
  · refine K.immersive x v (himm _ (hKU (hκ x)) ?_) fun i _ => hl i
    have h1 := mfderiv_comp_apply (I := 𝓡 d) (I' := 𝓘(ℝ, Fin N → EuclideanSpace ℝ (Fin d) × ℝ))
      (I'' := 𝓘(ℝ, Fin (Module.finrank ℝ (Fin N → EuclideanSpace ℝ (Fin d) × ℝ)) → ℝ)) x
      ((L.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
      ((hjκ x).mdifferentiableAt (by simp)) v
    have h2 := mfderiv_comp_apply (I := 𝓡 d) (I' := 𝓡 d)
      (I'' := 𝓘(ℝ, Fin N → EuclideanSpace ℝ (Fin d) × ℝ)) x
      ((hj (κ x)).mdifferentiableAt (by simp)) ((K.smooth x).mdifferentiableAt (by simp)) v
    rw [mfderiv_eq_fderiv, L.fderiv] at h1
    refine (h2.symm.trans (L.injective ((h1.symm.trans hv).trans (map_zero L).symm))).trans
      (map_zero _).symm

end IsCollared

end CobordismSingularities
