import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Coordinates
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Dense
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Saturation
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.WebGroup

/-!
# Equations for the closed substacks of a web

The translates of a function on the space of a web define the smallest open substack that contains
the points where the function does not vanish. So every open substack is the complement of
the common zeros of a family of functions and their translates.

## Main results

* `WebsterWilliamson.Web.exists_openPart_eq`: every open substack is the complement of a closed one.
-/

open CategoryTheory TensorProduct

noncomputable section

namespace WebsterWilliamson

open QuotientStack

namespace QuotientStack

variable {k : Type} [Field k] {S : QuotientStack k}

/-- The common solutions of several families of equations. -/
def Equations.iSup {ι : Type} (E : ι → Equations S) : Equations S where
  ideal x := ⨆ i, (E i).ideal x
  map_ideal f x := by rw [Ideal.map_iSup]; exact iSup_congr fun i ↦ (E i).map_ideal f x
  ideal_smul_le g x := iSup_mono fun i ↦ (E i).ideal_smul_le g x

end QuotientStack

namespace Web

variable {N : ℕ} {W : Web N} {k : Type} [Field k]

/-- An open substack contains the translates of every open part of the space that it contains. -/
theorem openPart_translateEquations_le [Fintype W.Edge] {U : OpenPart (W.stack k)}
    {f : SemiInvariant (W.stack k).spaceStack}
    (h : ∀ (K : Type) [Field K] [Algebra k K] (x : (W.stack k).Points K),
      f.value (S := (W.stack k).spaceStack) x ≠ 0 → x ∈ U.1 K) :
    (translateEquations (W.existsUnique_mapGroup k) f).openPart.1 ≤ U.1 := by
  refine fun A _ _ y hy ↦ OpenPart.mem_of_forall_field fun L _ _ g ↦ ?_
  let K := AlgebraicClosure L
  let j : L →ₐ[k] K := IsScalarTower.toAlgHom k L K
  obtain ⟨t, ht⟩ := exists_value_smul_notMem (W.existsUnique_mapGroup k) (F := K)
    (fun _ _ _ _ _ _ ↦ blockSubgroup.exists_productMap_ne_zero W.edge)
      (OpenPart.map (U := (translateEquations (W.existsUnique_mapGroup k) f).openPart)
        (j.comp g) hy) ⊥
  have h₁ : mapPoint (j.comp g) y ∈ U.1 K := ((U.1 K).smul_mem_iff' t).1 (h K _ ht)
  obtain ⟨I, hI⟩ := U.2 L (mapPoint g y)
  have h₂ : I.map j = ⊤ := (hI K j).1 (mapPoint_comp j g y ▸ h₁)
  rw [← mapPoint_id (mapPoint g y), hI]
  refine (Ideal.map_id I).trans ((Ideal.eq_bot_or_top I).resolve_left fun h ↦ ?_)
  rw [h, Ideal.map_bot] at h₂
  exact bot_ne_top h₂

/-- Every open substack of the quotient stack of a web is the complement of a closed one. -/
theorem exists_openPart_eq [Finite W.Vertex] [Finite W.Edge] (U : OpenPart (W.stack k)) :
    ∃ E : Equations (W.stack k), E.openPart = U := by
  have := Fintype.ofFinite W.Vertex
  have := Fintype.ofFinite W.Edge
  have hg := W.existsUnique_mapGroup k
  let E (p : W.complementIdeal U) := translateEquations hg (W.polynomialFunction k p)
  refine ⟨.iSup E, Subtype.ext (funext fun A ↦ funext fun _ ↦ funext fun _ ↦ SetLike.ext fun x ↦
    ⟨fun hx ↦ OpenPart.mem_of_forall_field fun L _ _ f ↦ ?_, fun hx ↦ ?_⟩)⟩
  · have h : ⨆ p, (E p).ideal (mapPoint f x) = ⊤ :=
      OpenPart.map (U := (Equations.iSup E).openPart) f hx
    obtain ⟨p, hp⟩ : ∃ p, (E p).ideal (mapPoint f x) ≠ ⊥ := by
      by_contra! h'
      exact bot_ne_top ((iSup_eq_bot.2 h').symm.trans h)
    refine openPart_translateEquations_le (f := W.polynomialFunction k p) (fun K _ _ y hy ↦ ?_) L
      _ _ ((Ideal.eq_bot_or_top _).resolve_left hp)
    by_contra hy'
    exact hy (p.2 K y hy')
  · refine top_le_iff.1 (((mem_iff_map_complementIdeal_eq_top x).1 hx).ge.trans
      (Ideal.map_le_iff_le_comap.2 fun p hp ↦ ?_))
    refine Ideal.mem_comap.2 (Ideal.mem_iSup_of_mem (⟨p, hp⟩ : W.complementIdeal U) ?_)
    exact value_mem_ideal_translateEquations hg x

end Web

end WebsterWilliamson
