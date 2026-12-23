/-
The differentials of glued codes and of free modules.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Homology
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Free

/-!
# The glued complex at the level of chains

The hat differential of a glued code is the glued differential on pairs, and the values of
morphisms carry their differential to the glued differential of the free module.

## Main results

* `FloerTheory.BorderedUniqueness.Mirror.pairsEquiv_hatDifferential`: glued codes.
* `FloerTheory.BorderedUniqueness.Mirror.morphismValues_morphismDiff`: free modules.
-/

noncomputable section

namespace FloerTheory.BorderedUniqueness.Mirror

open Finset Function Matrix HeegaardFloer BorderedFloer BorderedFloer.CodeGluing
  BorderedFloer.CurveClassification BorderedFloer.CurveTwist BorderedFloer.CurvePairing
  BorderedFloer.CodeGluing.IsGluedCode BorderedFloer.TorusAlgebra

variable {m₁ m₂ n g₁ g₂ G : ℕ} {p₁ : Fin m₁} {edge₁ : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4}
  {low₁ : Fin m₁ → Fin g₁ ⊕ Fin 2} {up₁ : Fin m₁ → Fin (g₁ + 1)}
  {P₁ : Finset (Fin m₁ × ZMod 4)} {p₂ : Fin m₂} {edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4}
  {low₂ : Fin m₂ → Fin g₂ ⊕ Fin 2} {up₂ : Fin m₂ → Fin (g₂ + 1)}
  {P₂ : Finset (Fin m₂ × ZMod 4)} {e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n}
  {a : (Fin g₁ ⊕ Fin g₂) ⊕ Fin 2 ≃ Fin G} {b : Fin (g₁ + 1) ⊕ Fin (g₂ + 1) ≃ Fin G}
  {edge : Fin n × ZMod 4 → Fin n × ZMod 4} {circ : Fin n × Bool → Fin G}
  {P : Finset (Fin n × ZMod 4)} {N : TypeD (BorderedGenerators p₁ low₁ up₁)}
  {X : TypeD (BorderedGenerators p₂ low₂ up₂)}

/-- **The hat differential of a glued code is the differential of the glued complex.** -/
theorem pairsEquiv_hatDifferential
    (H : IsGluedCode p₁ edge₁ low₁ up₁ P₁ p₂ edge₂ low₂ up₂ P₂ e a b edge circ P)
    (h₁ : IsLoopCode p₁ edge₁ low₁ P₁) (h₂ : IsLoopCode p₂ edge₂ low₂ P₂)
    (hN : N.δ = typeDMatrix p₁ edge₁ low₁ up₁ P₁) (hX : X.δ = typeDMatrix p₂ edge₂ low₂ up₂ P₂)
    (hnice : CurvePairing.IsNice N) (hX02 : block X.δ 0 2 = 0) (hX13 : block X.δ 1 3 = 0)
    (hNi : ∀ x, N.idem x = generatorIdem low₁ x.1) (hXi : ∀ x, X.idem x = generatorIdem low₂ x.1)
    (w : {x : Finset (Fin n) // IsGenerator circ x} → ZMod 2) :
    (H.pairsEquiv (hatDifferential edge circ P w)).1 = glueTotal N X (H.pairsEquiv w).1 := by
  refine Matrix.ext fun y v => ?_
  show _ = glueTotal N X (H.pairsEquiv w).1 y v
  have hf := (H.pairsEquiv w).2
  rw [glueTotal_apply h₁ h₂ hN hX hnice hX02 hX13 _ (fun x u h => hf x u h) y v]
  have hpair : ∀ x u, (H.pairsEquiv w).1 x u =
      if h : generatorIdem low₁ x.1 = generatorIdem low₂ u.1 then
        w ⟨joinGenerator e x.1 u.1, H.isGenerator_joinGenerator x.2 u.2 h⟩ else 0 := fun _ _ => rfl
  show (if h : generatorIdem low₁ y.1 = generatorIdem low₂ v.1 then
      hatDifferential edge circ P w
        ⟨joinGenerator e y.1 v.1, H.isGenerator_joinGenerator y.2 v.2 h⟩ else 0) = _
  by_cases hyv : generatorIdem low₁ y.1 = generatorIdem low₂ v.1
  · rw [dif_pos hyv]
    simp only [hpair]
    -- sum over generators as pairs of one idempotent
    rw [hatDifferential, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      ← Fintype.sum_prod_type', ← Finset.sum_filter_of_ne
        (p := fun z : BorderedGenerators p₁ low₁ up₁ × BorderedGenerators p₂ low₂ up₂ =>
          generatorIdem low₁ z.1.1 = generatorIdem low₂ z.2.1)]
    · refine Finset.sum_bij'
        (fun z _ => (⟨firstPart e z.1, (H.isBorderedGenerator_firstPart z.2).1⟩,
          ⟨firstPart ((Equiv.sumComm _ _).trans e) z.1,
            (H.isBorderedGenerator_firstPart z.2).2.1⟩))
        (fun z hz => ⟨joinGenerator e z.1.1 z.2.1,
          H.isGenerator_joinGenerator z.1.2 z.2.2 (Finset.mem_filter.1 hz).2⟩)
        (fun z _ => Finset.mem_filter.2
          ⟨Finset.mem_univ _, (H.isBorderedGenerator_firstPart z.2).2.2⟩)
        (fun z _ => Finset.mem_univ _) (fun z _ => Subtype.ext (joinGenerator_parts z.1))
        (fun z _ => Prod.ext (Subtype.ext (firstPart_joinGenerator z.1.2.1))
          (Subtype.ext (secondPart_joinGenerator z.2.2.1))) fun z _ => ?_
      obtain ⟨hg₁, hg₂, hid⟩ := H.isBorderedGenerator_firstPart z.2
      rw [dif_pos hid, Matrix.of_apply]
      refine congrArg₂ (· * ·) ?_ (congrArg w (Subtype.ext (joinGenerator_parts z.1).symm))
      rw [← H.natCast_polygonCount h₁ h₂ hg₁ y.2 hg₂ v.2, joinGenerator_parts]
    · intro z _ hz
      by_contra h
      rw [dif_neg h, mul_zero] at hz
      exact hz rfl
  · rw [dif_neg hyv]
    refine (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun u _ => ?_).symm
    by_contra hne
    -- a nonzero coefficient joins pairs of one idempotent
    have hxu : generatorIdem low₁ x.1 = generatorIdem low₂ u.1 :=
      not_not.1 fun h => right_ne_zero_of_mul hne (hf x u h)
    have hK := left_ne_zero_of_mul hne
    rw [sum_labels_eq h₁ h₂ hN hX hnice hX02 hX13 x y u v hxu] at hK
    apply hyv
    rw [← hNi, ← hXi]
    by_contra hyv'
    apply hK
    have z : ∀ {k l k' l' : Fin 4}, sideIdem l = sideIdem l' →
        block N.δ k l x y * block X.δ k' l' u v = 0 := fun {k l k' l'} hl => by
      by_contra h
      exact hyv' (((idem_of_block_ne_zero isCompatible_δ (left_ne_zero_of_mul h)).2.trans hl).trans
        (idem_of_block_ne_zero isCompatible_δ (right_ne_zero_of_mul h)).2.symm)
    rw [z (by decide), z (by decide), z (by decide), z (by decide)]
    split_ifs with hu hx hx
    · rw [show u = v from Subtype.ext hu, show x = y from Subtype.ext hx] at hxu
      exact (hyv' (by rw [hNi, hXi, hxu])).elim
    · simp only [add_zero]
      by_contra hc
      rcases idem_of_labelCount_ne_zero h₁ x.2 y.2 hc with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact hyv' (by rw [hNi, hXi, ← h, hxu, hu])
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · simp only [zero_add, add_zero]
      by_contra hc
      rcases idem_of_labelCount_ne_zero h₂ u.2 v.2 hc with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact hyv' (by rw [hNi, hXi, ← h, ← hxu, hx])
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · simp

/-- **The values carry the differential of morphisms to that of the glued complex.** -/
theorem morphismValues_morphismDiff {G G' : Type*} [Fintype G] [DecidableEq G] [Fintype G']
    [DecidableEq G'] (U : TypeD G) (X : TypeD G') (F : morphisms U X) :
    morphismValues X (morphismDiff U X F) =
      glueDiff (freeModule U).typeD X (morphismValues X F) := by
  refine Subtype.ext ?_
  show _ = glueTotal (freeModule U).typeD X (morphismValues X F).1
  refine Matrix.ext fun z η => ?_
  show z.1.2.coeff ((U.δ * F.1 + F.1 * X.δ) z.1.1 η) = _
  set q := z.1.2
  set x := z.1.1
  set v := (morphismValues X F).1
  have term : ∀ (c : TorusAlgebra) (R : Matrix G' G' (ZMod 2)),
      ((freeRight U c)ᵀ * (v * R)) z η = ∑ ξ, q.coeff (F.1 x ξ * c) * R ξ η := fun c R => by
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun ξ _ => by rw [values_mul_elem]
  have unit : ∀ R : Matrix G' G' (ZMod 2), (v * R) z η = ∑ ξ, q.coeff (F.1 x ξ) * R ξ η :=
    fun R => Matrix.mul_apply
  have hX : ∀ ξ, q.coeff (F.1 x ξ * X.δ ξ η) =
      q.coeff (F.1 x ξ) * (block X.δ 0 0 + block X.δ 1 1) ξ η +
        q.coeff (F.1 x ξ * Path.elem ⟨(0, 1), by decide⟩) * block X.δ 0 1 ξ η +
        q.coeff (F.1 x ξ * Path.elem ⟨(1, 2), by decide⟩) * block X.δ 1 2 ξ η +
        q.coeff (F.1 x ξ * Path.elem ⟨(2, 3), by decide⟩) * block X.δ 2 3 ξ η +
        q.coeff (F.1 x ξ * Path.elem ⟨(0, 2), by decide⟩) * block X.δ 0 2 ξ η +
        q.coeff (F.1 x ξ * Path.elem ⟨(1, 3), by decide⟩) * block X.δ 1 3 ξ η +
        q.coeff (F.1 x ξ * Path.elem ⟨(0, 3), by decide⟩) * block X.δ 0 3 ξ η := fun ξ => by
    have e₀ : Path.elem ⟨(0, 0), by decide⟩ = ι 0 := by decide
    have e₁ : Path.elem ⟨(1, 1), by decide⟩ = ι 1 := by decide
    have hright : F.1 x ξ * ι (X.idem ξ) = F.1 x ξ := by
      rw [← F.2 x ξ, mul_assoc, CurveExistence.ι_mul_self]
    have hzero : ∀ k, X.idem ξ ≠ sideIdem k → block X.δ k k ξ η = 0 := fun k hk => by
      by_contra h
      exact hk (idem_of_block_ne_zero isCompatible_δ h).1
    rw [← Path.sum_coeff_mul_left (X.δ ξ η) (F.1 x ξ) q, Path.sum_univ, e₀, e₁]
    have hunit : Path.coeff ⟨(0, 0), by decide⟩ (X.δ ξ η) * q.coeff (F.1 x ξ * ι 0) +
        Path.coeff ⟨(1, 1), by decide⟩ (X.δ ξ η) * q.coeff (F.1 x ξ * ι 1) =
        q.coeff (F.1 x ξ) * (block X.δ 0 0 + block X.δ 1 1) ξ η := by
      change block X.δ 0 0 ξ η * _ + block X.δ 1 1 ξ η * _ =
        _ * (block X.δ 0 0 ξ η + block X.δ 1 1 ξ η)
      by_cases h : X.idem ξ = 0
      · rw [hzero 1 (by rw [h]; decide), show ι 0 = ι (X.idem ξ) by rw [h], hright]
        ring
      · have h1 : X.idem ξ = 1 := by
          revert h
          generalize X.idem ξ = i
          revert i
          decide
        rw [hzero 0 (by rw [h1]; decide), show ι 1 = ι (X.idem ξ) by rw [h1], hright]
        ring
    rw [hunit]
    simp only [mul_comm (Path.coeff _ (X.δ ξ η))]
    rfl
  calc z.1.2.coeff ((U.δ * F.1 + F.1 * X.δ) z.1.1 η) =
      ((freeLeft U)ᵀ * v) z η + ∑ ξ, q.coeff (F.1 x ξ * X.δ ξ η) := by
        rw [← values_δ_mul]
        simp [Path.coeff, Matrix.add_apply, Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum,
          Matrix.sum_apply, x, q]
    _ = _ := by
        simp only [hX, Finset.sum_add_distrib, ← term, ← unit]
        rw [TorusModule.glueTotal_typeD]
        have comp : ∀ c c' (Z : Matrix (FreeGen U) G' (ZMod 2)),
            (freeRight U c')ᵀ * ((freeRight U c)ᵀ * Z) = (freeRight U (c * c'))ᵀ * Z :=
          fun c c' Z => by rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, freeRight_mul]
        simp only [freeModule, comp, Matrix.add_apply,
          show Path.elem ⟨(0, 1), by decide⟩ * Path.elem ⟨(1, 2), by decide⟩ =
            Path.elem ⟨(0, 2), by decide⟩ by decide,
          show Path.elem ⟨(1, 2), by decide⟩ * Path.elem ⟨(2, 3), by decide⟩ =
            Path.elem ⟨(1, 3), by decide⟩ by decide,
          show Path.elem ⟨(0, 2), by decide⟩ * Path.elem ⟨(2, 3), by decide⟩ =
            Path.elem ⟨(0, 3), by decide⟩ by decide]

end FloerTheory.BorderedUniqueness.Mirror
