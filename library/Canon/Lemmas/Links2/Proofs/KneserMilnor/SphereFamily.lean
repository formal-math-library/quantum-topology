import Canon.Bridge.Proofs.KneserMilnor.Families
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Capping
import Canon.Lemmas.Links2.SphereSystem.Collars
import Canon.Lemmas.TopManifold.Closed
import Canon.Published2.SphereSystem.Basic

/-!
# Sphere systems and trivial pieces

The proofs about connected sums use families of collared spheres with disjoint shells and trivial
pieces, which are 3-spheres with finitely many points removed.  These are the official sphere
systems and thin pieces.

## Main results

* `Published2.Links.KneserMilnor.isSphereSystem_iff_exists_sphereFamily`: the middle spheres of the
  families are the sphere systems.
* `Published2.Links.KneserMilnor.exists_sphereFamily_chart_eq_iff`: which collars form a family.
* `Published2.Links.KneserMilnor.isTrivialPiece_iff`: a piece is trivial exactly when it is thin.
-/

open Set Topology Function

namespace Published2.Links.KneserMilnor

open _root_.KneserMilnor

variable {M : Type*} [TopologicalSpace M]

/-- In a Hausdorff space the sphere at any height of a collar is an embedded sphere. -/
theorem isEmbeddedSphere_level [T2Space M]
    {c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} (hc : IsOpenEmbedding c) (t : ℝ) :
    SphereSystem.IsEmbeddedSphere (range fun x => c (x, t)) :=
  ⟨(isCompact_range (hc.continuous.comp (continuous_id.prodMk continuous_const))).isClosed,
    fun p => c (p.1, p.2 + t),
    hc.comp ((Homeomorph.refl _).prodCongr (Homeomorph.addRight t)).isOpenEmbedding, by simp⟩

/-- **Sphere systems.** In a Hausdorff space, a collection of subsets is an official sphere system
exactly when it consists of the middle spheres of a family of collared spheres in the sense of the
proofs. -/
theorem isSphereSystem_iff_exists_sphereFamily [T2Space M] {𝒮 : Set (Set M)} :
    SphereSystem.IsSphereSystem 𝒮 ↔
      ∃ (m : ℕ) (F : SphereFamily M m), 𝒮 = range fun i => range fun x => F.chart i (x, 0) := by
  constructor
  · intro h
    have := h.finite.to_subtype
    choose c hc hcS using fun S : 𝒮 => (h.isEmbeddedSphere S S.2).2
    let g := (Finite.equivFin 𝒮).symm
    obtain ⟨c', hc', h0, hd⟩ := SphereSystem.exists_disjoint_collars (fun i => hc (g i))
      fun i j hij => by
        change Disjoint (range fun x => c (g i) (x, 0)) (range fun x => c (g j) (x, 0))
        rw [hcS, hcS]
        exact h.disjoint (g i).2 (g j).2 fun h => hij (g.injective (Subtype.ext h))
    refine ⟨_, ⟨c', hc', fun i j hij => (hd hij).mono (image_subset_range _ _)
      (image_subset_range _ _)⟩, ?_⟩
    simp only [h0, hcS]
    rw [range_comp' Subtype.val g, g.range_eq_univ, image_univ, Subtype.range_coe]
  · rintro ⟨n, F, rfl⟩
    refine ⟨finite_range _, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact isEmbeddedSphere_level (F.isOpenEmbedding i) 0
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      refine (F.disjoint fun h : i = j => hij (h ▸ rfl)).mono ?_ ?_ <;>
      · rintro _ ⟨x, rfl⟩
        exact mem_image_of_mem _ (by simp)

/-- **The collars of a family.** Given collars in a Hausdorff space form a family in the sense of
the proofs exactly when the spheres at any heights between `-1` and `1`, one in each collar, are an
official sphere system with one sphere for each collar. -/
theorem exists_sphereFamily_chart_eq_iff [T2Space M] {m : ℕ}
    {c : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M} :
    (∃ F : SphereFamily M m, F.chart = c) ↔ (∀ i, IsOpenEmbedding (c i)) ∧
      ∀ t : Fin m → ℝ, (∀ i, |t i| ≤ 1) →
        SphereSystem.IsSphereSystem (range fun i => range fun x => c i (x, t i)) ∧
          Injective fun i => range fun x => c i (x, t i) := by
  constructor
  · rintro ⟨F, rfl⟩
    refine ⟨F.isOpenEmbedding, fun t ht => ?_⟩
    have hd : Pairwise fun i j => Disjoint (range fun x => F.chart i (x, t i))
        (range fun x => F.chart j (x, t j)) := fun i j hij => (F.disjoint hij).mono
      (range_subset_iff.2 fun x => mem_image_of_mem _ (ht i))
      (range_subset_iff.2 fun x => mem_image_of_mem _ (ht j))
    have hi : Injective fun i => range fun x => F.chart i (x, t i) := fun i j e => by
      by_contra hij
      exact disjoint_left.1 ((hd hij).mono_right e.le)
        (mem_range_self ⟨EuclideanSpace.single 0 1, by simp⟩) (mem_range_self _)
    refine ⟨⟨finite_range _, ?_, ?_⟩, hi⟩
    · rintro _ ⟨i, rfl⟩
      exact isEmbeddedSphere_level (F.isOpenEmbedding i) (t i)
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      exact hd fun h => hij (h ▸ rfl)
  · rintro ⟨hc, h⟩
    refine ⟨⟨c, hc, fun i j hij => disjoint_left.2 ?_⟩, rfl⟩
    rintro _ ⟨⟨x, s⟩, hs, rfl⟩ ⟨⟨y, r⟩, hr, e⟩
    classical
    have key := h (fun k => if k = i then s else if k = j then r else 0) fun k => by
      split_ifs
      exacts [hs, hr, by simp]
    exact disjoint_left.1 (key.1.disjoint (mem_range_self i) (mem_range_self j) (key.2.ne hij))
      (show c i (x, s) ∈ _ from ⟨x, by simp⟩) ⟨y, by simpa [hij.symm] using e⟩

/-- **Trivial pieces.** A piece is trivial in the sense of the proofs exactly when it is thin. -/
theorem isTrivialPiece_iff {U : Set M} : IsTrivialPiece U ↔ SphereSystem.IsThin U := by
  constructor
  · rintro ⟨e, he, hF⟩
    refine ⟨TopManifold.isClosedManifold_sphere 3, _, hF,
      ⟨he.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr ?_)⟩⟩
    rw [range_domRestrict, compl_compl]
  · rintro ⟨-, F, hF, ⟨h⟩⟩
    classical
    let e : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun x =>
      if hx : x ∈ U then h ⟨x, hx⟩ else ⟨EuclideanSpace.single 0 1, by simp⟩
    have he : U.domRestrict e = fun x => (h x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      funext fun x => dif_pos x.2
    refine ⟨e, ?_, ?_⟩
    · rw [he]
      exact hF.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding
    · rw [← range_domRestrict, he, range_comp' Subtype.val h, h.range_coe, image_univ,
        Subtype.range_coe, compl_compl]
      exact hF

end Published2.Links.KneserMilnor
