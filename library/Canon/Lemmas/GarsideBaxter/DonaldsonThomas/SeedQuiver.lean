import Canon.GarsideBaxter.SeedQuiver
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.SideIso

/-!
# The seed on all vertices, face by face

The exchange matrix of the seed with its frozen vertices is the matrix of the arrows inside the
faces, it is skew-symmetric, and its exchangeable vertices are the inner ones.

## Main statements

* `GarsideBaxter.DonaldsonThomas.seedExchange_eq_vertexExchange`: the matrix, face by face.
* `GarsideBaxter.DonaldsonThomas.seedExchange_skew`: it is skew-symmetric.
* `GarsideBaxter.DonaldsonThomas.seedExchange_submatrix`: its inner block.
-/

open Cluster

namespace GarsideBaxter.DonaldsonThomas

variable {S F E : Type*} [TopologicalSpace S] {T : Surface.IdealTriangulation S F E} {m : ℕ}

open Classical in
/-- The weight of a seed vertex at the point of a vertex of a face. -/
theorem seedVertex_weight_smallVertex (u : SeedVertex T.side m) (f : F) (p : TriangleVertex m) :
    u.weight T (T.smallVertex f p.toSmallVertex) =
      if Quot.mk _ (f, p) = u then 1 else 0 := by
  rw [SeedVertex.weight, Set.indicator_apply]
  refine if_congr ⟨?_, fun h => ⟨(f, p), h, rfl⟩⟩ rfl rfl
  rintro ⟨a, ha, h⟩
  exact ((mk_eq_mk_iff T).2
    ((smallVertex_eq_smallVertex_iff T (a := a) (b := (f, p))).1 h)).symm.trans ha

open Classical in
/-- **The exchange matrix of the seed is that of the arrows inside the faces.** -/
theorem seedExchange_eq_vertexExchange [Fintype F] (T : Surface.IdealTriangulation S F E) :
    seedExchange T m = vertexExchange T.side m := by
  ext u w
  refine Eq.trans ?_ (vertexExchange_apply T.side u w).symm
  simp only [seedExchange, Surface.IdealTriangulation.exchangeForm, Matrix.of_apply,
    AddMonoidHom.mk'_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← (toSmallVertexEquiv m).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← (toSmallVertexEquiv m).sum_comp]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [show toSmallVertexEquiv m p = p.toSmallVertex from rfl,
    show toSmallVertexEquiv m r = r.toSmallVertex from rfl, seedVertex_weight_smallVertex,
    seedVertex_weight_smallVertex]
  by_cases hu : Quot.mk _ (f, p) = u <;> by_cases hw : Quot.mk _ (f, r) = w
  · rw [if_pos hu, if_pos hw, mul_one, mul_one,
      if_pos (show Quot.mk _ (f, p) = u ∧ Quot.mk _ (f, r) = w from ⟨hu, hw⟩)]
    rfl
  all_goals simp [hu, hw]

/-- **The exchange matrix of the seed is skew-symmetric.** -/
theorem seedExchange_skew [Fintype F] (u w : SeedVertex T.side m) :
    seedExchange T m u w = -seedExchange T m w u := by
  classical
  rw [seedExchange_eq_vertexExchange]
  refine (vertexExchange_apply T.side u w).trans
    (Eq.trans ?_ (congrArg (fun z : ℤ => -z) (vertexExchange_apply T.side w u).symm))
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
  by_cases hp : Quot.mk _ (f, p) = w <;> by_cases hr : Quot.mk _ (f, r) = u
  · rw [if_pos ⟨hr, hp⟩, if_pos ⟨hp, hr⟩]
    simp [innerArrows, Surface.triangleExchange]
  all_goals simp [hp, hr]

variable [Fintype F]

/-- The exchangeable vertices are the inner ones. -/
theorem mem_innerSeedVertices {side : F → Fin 3 → E} {a : SeedVertex side m} :
    a ∈ innerSeedVertices side m ↔ ∃ u : InnerVertex side m, u.1 = a := by
  simp only [innerSeedVertices, Finset.mem_image, Finset.mem_univ, true_and]
  exact Iff.rfl

/-- The inner vertices among all vertices of the seed. -/
abbrev innerSeedEmbedding (side : F → Fin 3 → E) (m : ℕ) :
    InnerVertex side m ↪ SeedVertex side m :=
  ⟨SeedVertex.ofInner, fun _ _ h => Subtype.ext h⟩

/-- The inner block of the seed is the exchange matrix of the moduli space. -/
theorem seedExchange_submatrix (T : Surface.IdealTriangulation S F E) :
    (seedExchange T m).submatrix (innerSeedEmbedding T.side m) (innerSeedEmbedding T.side m) =
      mTriangulationExchange T m := by
  rw [seedExchange_eq_vertexExchange]
  exact (mTriangulationExchange_eq_submatrix T).symm

end GarsideBaxter.DonaldsonThomas
