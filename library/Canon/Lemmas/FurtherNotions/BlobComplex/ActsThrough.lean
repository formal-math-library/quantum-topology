/-
Families of homeomorphisms of intervals act through the blob complex.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.HeightFamilies
import Canon.Lemmas.StatementNotions.AInfinityCategory.Families
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Covers
import Canon.FurtherNotions.BlobComplex.HomeoActions

/-!
# Families of homeomorphisms of intervals act through the blob complex

Families of embeddings of the unit interval act on the blob complex of a cylinder `Y × [0, 1]`, or
of a manifold with such a collar, by `a`.  If the identity acts as the identity, then a family of
homeomorphisms acts, up to homotopy, as its product with `Y` does in every action of the chains on
homeomorphisms.

## Main results

* `FurtherNotions.BlobComplex.actsThrough_cylinder`, `FurtherNotions.BlobComplex.actsThrough_collar`.
-/

open CategoryTheory MonoidalCategory Opposite Set Simplicial Topology
open ChainFactorization PLBlob FurtherProofs.BlobGluing
open StatementNotions.SimplicialMonoid StatementNotions.ChainPairing

universe w

noncomputable section

namespace FurtherNotions.BlobComplex

variable {K : Type w} [CommRing K] {k : ℕ} {Y : Manifold k} {S : SystemOfFields (k + 1)}
  {U : LocalRelations S K} {T : Set (Icc (0 : ℝ) 1)}

/-- If the products move only the heights, then every action of the families of embeddings in which
the identity acts as the identity acts through the homeomorphisms. -/
theorem actsThrough_of_movesHeights {N : ℕ} {P : Set (Fin (N + 1) → ℝ)} (hP : IsVerticallyConvex P)
    (h01 : ∀ x ∈ P, x 0 ∈ Icc (0 : ℝ) 1) {hc : IsCompact P}
    {hl : ∀ x ∈ P, IsLocallyCube (k + 1) P x} {κ : Y.cylinder .unit → P}
    (h : ∀ (M : Set Y) (φ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (Φ : P ≃ₜ P),
      (∀ x ∈ range (Manifold.incl ⟨N + 1, P, hc, hl⟩), Φ x = x) →
        IsProductExcept (X := ⟨N + 1, P, hc, hl⟩) κ M φ Φ → MovesHeights Φ)
    {C : Set (S.Field (Manifold.boundary ⟨N + 1, P, hc, hl⟩))}
    {a : (embeddingChains K T).X ⊗ U.blobComplex C ⟶ U.blobComplex C}
    (hU : ∃ e, ExtendsHomeoAction (X := ⟨N + 1, P, hc, hl⟩) U (C := C) e)
    (ha : vertexChain K 1 ▷ U.blobComplex C ≫ a = (λ_ _).hom) :
    ActsThrough (X := ⟨N + 1, P, hc, hl⟩) U κ a := by
  refine ⟨hU, fun e he => .of_forall fun M L i j hij => ?_⟩
  have h1 := homotopyOfVertex (embeddingsContraction T) i a (g := 𝟙 _)
    (ha.trans (Category.comp_id _).symm)
  obtain ⟨h2⟩ := nonempty_homotopy_trivialAction_of_movesHeights hP h01 (j := j)
    (fun n s t => h M _ (homeoSimplices.toHomeomorph (j.app n s).down t)
      (fun x hx => homeoGroup.member_of_mem_range (j.app n s).down t hx) (hij n s t))
    ((extendsHomeoAction_iff.1 he 1).trans ((congrArg _ (map_one _)).trans (Category.comp_id _)))
  exact ⟨h1.trans ((Homotopy.ofEq (congrArg _ (Category.comp_id _))).trans h2.symm)⟩

/-- The families of embeddings act on a cylinder through the homeomorphisms. -/
theorem actsThrough_cylinder {C : Set (S.Field (Y.cylinder .unit).boundary)}
    {a : (embeddingChains K T).X ⊗ U.blobComplex C ⟶ U.blobComplex C}
    (hU : ∃ e, ExtendsHomeoAction (X := Y.cylinder .unit) U (C := C) e)
    (ha : vertexChain K 1 ▷ U.blobComplex C ≫ a = (λ_ _).hom) :
    ActsThrough (X := Y.cylinder .unit) U id a := by
  have hP : IsVerticallyConvex (N := Y.ambientDim) (Y.cylinder .unit).carrier :=
    fun x hx y hy _ r hr => ⟨⟨hx.1.1.trans hr.1, hr.2.trans hy.1.2⟩, hx.2⟩
  refine actsThrough_of_movesHeights hP (fun x hx => hx.1) (fun M φ Φ hΦ h => ?_) hU ha
  have ht (x : Y.cylinder .unit) : Fin.tail (Φ x).1 = Fin.tail x.1 := by
    obtain ⟨q, hq, hq', -⟩ := h.2 x
    exact (congrArg (fun z : Y.cylinder .unit => Fin.tail z.1) hq).trans (congrArg Subtype.val hq')
  refine ⟨ht, fun {x y} hxy h0 => ?_⟩
  let y₀ : Y := Y.cylinderProj .unit x
  refine lt_of_le_of_le (p := Y.cylinderStart .unit y₀) (q := Y.cylinderEnd .unit y₀) hP
    Φ.continuous Φ.injective ht rfl rfl hxy x.2.1.1 h0 y.2.1.2 ?_
  rw [hΦ _ (Y.mem_range_cylinder_incl.2 (.inl ⟨y₀, rfl⟩)),
    hΦ _ (Y.mem_range_cylinder_incl.2 (.inr (.inl ⟨y₀, rfl⟩)))]
  exact zero_le_one

/-- The families of embeddings act on a manifold with a collar through the homeomorphisms. -/
theorem actsThrough_collar {M : Manifold (k + 1)} (p : BoundaryPart M Y) {m : ℝ}
    (hm : m = OneBall.unit.1.fst ∨ m = OneBall.unit.1.snd)
    {C : Set (S.Field (p.collar .unit m hm).boundary)}
    {a : (embeddingChains K T).X ⊗ U.blobComplex C ⟶ U.blobComplex C}
    (hU : ∃ e, ExtendsHomeoAction U (C := C) e)
    (ha : vertexChain K 1 ▷ U.blobComplex C ≫ a = (λ_ _).hom) :
    ActsThrough U (p.collarCylinder .unit hm) a := by
  let P : Set (Fin (M.ambientDim + 1) → ℝ) := (p.collar .unit m hm).carrier
  have h01 (x) (hx : x ∈ P) : x 0 ∈ Icc (0 : ℝ) 1 := BoundaryPart.height_mem hx
  have hpart {x y} (hx : x ∈ P) (hy : y ∈ P) (h : Fin.tail x = Fin.tail y) (h0 : x 0 < y 0) :
      Fin.tail x ∈ p.partSet := by
    rcases hx with ⟨hx, -⟩ | hx
    · rcases hy with ⟨hy, -⟩ | hy
      · exact (h0.ne (hx.trans hy.symm)).elim
      · exact h ▸ hy.2
    · exact hx.2
  have hP : IsVerticallyConvex P := by
    intro x hx y hy h r hr
    rcases hr.1.eq_or_lt with rfl | h0
    · exact (Fin.cons_self_tail x).symm ▸ hx
    · have hx' := hpart hx hy h (h0.trans_le hr.2)
      exact .inr ⟨⟨(h01 x hx).1.trans hr.1, hr.2.trans (h01 y hy).2⟩, hx'⟩
  refine actsThrough_of_movesHeights hP h01 (fun N φ Φ hΦ h => ?_) hU ha
  have ht (x : P) : Fin.tail (Φ x).1 = Fin.tail x.1 := by
    by_cases hx : x ∈ range (p.collarCylinder .unit hm)
    · obtain ⟨r, rfl⟩ := hx
      obtain ⟨q, hq, hq', -⟩ := h.2 r
      exact (congrArg (fun z : P => Fin.tail z.1) hq).trans
        (congrArg (fun y => (M.incl (p.incl y)).1) hq')
    · exact congrArg (fun z : P => Fin.tail z.1) (h.1 x hx)
  refine ⟨ht, fun {x y} hxy h0 => ?_⟩
  obtain ⟨y₀, hy₀⟩ := hpart x.2 y.2 hxy h0
  refine lt_of_le_of_le (p := p.collarCylinder .unit hm (Y.cylinderStart .unit y₀))
    (q := p.collarCylinder .unit hm (Y.cylinderEnd .unit y₀)) hP Φ.continuous Φ.injective ht rfl
      hy₀ (hy₀.trans hxy) (h01 x.1 x.2).1 h0 (h01 y.1 y.2).2 ?_
  rcases hm with rfl | rfl
  · rw [hΦ (p.collarCylinder .unit _ (Y.cylinderEnd .unit y₀))
      (p.mem_range_collar_right_incl.2 (.inr (.inl ⟨y₀, rfl⟩)))]
    exact (h01 _ (Φ _).2).2
  · rw [hΦ (p.collarCylinder .unit _ (Y.cylinderStart .unit y₀))
      (p.mem_range_collar_left_incl.2 (.inr (.inl ⟨y₀, rfl⟩)))]
    exact (h01 _ (Φ _).2).1

end FurtherNotions.BlobComplex

end
