/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Cover
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Signs

/-!
# The disc of the triangles at a vertex in a model

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.Star.onModel`: the disc in a model of the region.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Star.exists_faceMapping_onModel`: its triangles are free faces of
  a system, with the signs of the triangles at the vertex.
* `FurtherTheorems.GraphHQFT.Region.Star.faceMapping_onModel_cases`: the other free faces have no
  depth. -/

open Function Set DefectTQFT DefectTQFT.SurgeryHQFT FieldTheoryResults.DeltaSurface FieldTheoryResults.RimSystem
open FieldTheoryResults.Orbifold (faceMapping)
open scoped Manifold

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region.Star

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {w : P.around.W} {l : Fin 3}
  {ι α β : Type} (K : P.Star w l ι α β) [Fintype ι] {n : ℕ} {e : Fin n ≃ P.Index}
  {pos : Fin n → Bool} {mate : Fin n × Fin 3 → Fin n × Fin 3}
  (h : IsClosedPattern (fun i => P.rimFace (e i)) pos mate) (D : P.Model)

/-- The disc in a model. -/
def onModel : C(K.disc, D.cob.W) :=
  D.bordism.inEnd.comp (K.lensPlace h D)

theorem place_onModel (i : ι) (q : stdSimplex ℝ (Fin 3)) :
    D.place (K.onModel h D (K.discTri i q)) = P.face (K.tri i) q :=
  K.place_lensPlace h D i q

/-- Labels and states of a model on the triangles at the vertex. -/
theorem extend_onModel {A : Type*} (χ : D.cob.W → A) (χ₀ : P.around.W → A) (i : ι)
    (q : stdSimplex ℝ (Fin 3)) :
    extend D.place χ χ₀ (P.face (K.tri i) q) = χ (K.onModel h D (K.discTri i q)) := by
  rw [← K.place_onModel h D]
  exact D.injective_place.extend_apply _ _ _

variable {sgn : ι → Bool} {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G}
  (S : P.System φ)

/-- **The disc lies on the boundary of a model** with the signs of a system. -/
theorem exists_faceMapping_onModel (hP : P.IsRegular) (hp : K.HasSigns φ sgn) (i : ι) :
    ∃ a, (S.onModel D).mate a = none ∧
      (∀ q, faceMapping (S.onModel D) a q = K.onModel h D (K.discTri i q)) ∧
        (S.onModel D).outgoing a = sgn i := by
  obtain ⟨a, ha, hq⟩ := S.exists_faceMapping_eq hP.isProper (K.tri i)
  refine ⟨a, ha, fun q => D.injective_place ?_, hp S i a ha hq⟩
  rw [place_onModel]
  exact (S.place_toModel D _).trans (hq q)

variable (hs : ∀ i j, sgn (K.across h i j) = !sgn i)
  {δ : C((toClosedSurface D.bare.xBase₀).carrier, ℝ)}
  (hδ : IsLensDepth (fun _ : Unit => K.pattern h hs) (fun _ => K.lensPlace h D) (K.others D) δ)

include hδ

/-- **The sides opposite the vertex have no depth.** -/
theorem mem_lensRest_of_apply_eq_zero {i : ι} {q : stdSimplex ℝ (Fin 3)} (hq : q l = 0)
    {z : D.cob.W} (hz : D.place z = P.face (K.tri i) q) : z ∈ lensRest D.bordism δ :=
  .inl ⟨_, (hδ.eq () (K.discTri i q)).trans (by rw [moved_discTri, hq, zero_div]),
    D.injective_place ((K.place_onModel h D i q).trans hz.symm)⟩

/-- **The other triangles have no depth.** -/
theorem mem_lensRest {t : P.Index} (ht : t ∉ range K.tri) {q : stdSimplex ℝ (Fin 3)} {z : D.cob.W}
    (hz : D.place z = P.face t q) : z ∈ lensRest D.bordism δ := by
  refine .inl ⟨D.endHomeomorph.symm (P.rimFace t q), hδ.eq_zero _ ⟨t, ht, q, ?_⟩,
    D.injective_place (Eq.trans ?_ hz.symm)⟩
  · exact (congrArg Subtype.val (D.endHomeomorph.apply_symm_apply (P.rimFace t q))).symm
  · exact congrArg Subtype.val (D.endHomeomorph.apply_symm_apply (P.rimFace t q))

/-- Over the vertex the collar is thick. -/
theorem place_ne_of_depth [Nonempty ι] {y : (toClosedSurface D.bare.xBase₀).carrier}
    (hy : δ y = 0) : D.place (D.bordism.inEnd y) ≠ w := fun hw => by
  let i := Classical.arbitrary ι
  have hz : K.lensPlace h D (K.discTri i (stdSimplex.vertex l)) = y :=
    D.endHomeomorph.injective (Subtype.ext ((K.place_lensPlace h D i _).trans
      ((K.face_vertex i).trans hw.symm)))
  have := (hδ.eq () (K.discTri i (stdSimplex.vertex l))).symm.trans ((congrArg δ hz).trans hy)
  rw [moved_discTri, stdSimplex.vertex_coe, Pi.single_eq_same] at this
  norm_num at this

/-- **The free faces of a system**: the triangles of the disc, and others without depth. -/
theorem faceMapping_onModel_cases {a : Fin (S.onModel D).card × Fin 4}
    (ha : (S.onModel D).mate a = none) :
    (∀ q, faceMapping (S.onModel D) a q ∈ lensRest D.bordism δ) ∨
      ∃ i, ∀ q, faceMapping (S.onModel D) a q = K.onModel h D (K.discTri i q) := by
  obtain ⟨t, ht⟩ := (S.mem_freeFaces_onModel D _).1 ⟨a, ha, rfl⟩
  by_cases hi : t ∈ range K.tri
  · obtain ⟨i, rfl⟩ := hi
    exact .inr ⟨i, fun q => D.injective_place ((ht q).trans (K.place_onModel h D i q).symm)⟩
  · exact .inl fun q => K.mem_lensRest h D hs hδ hi (ht q)

end FurtherTheorems.GraphHQFT.Region.Star

end
