/-
The complexes of a crossing and of the opposite crossing on `2, 0` compose to the identity.
-/
import Canon.Lemmas.FoamCategories.Complexes.InvertibleComplex
import Canon.Lemmas.FoamCategories.Complexes.TwoTerm
import Canon.Lemmas.FoamCategories.Sl2.LetterMoves
import Canon.Lemmas.FoamCategories.Sl2.RickardSingle
import Canon.Lemmas.FoamCategories.Sl2.WebComplex
import Canon.Lemmas.FoamCategories.Sl2.WebDecompositions

/-!
# Crossings that are single ladders

Between two uprights labelled `2` and `0` the complex of either crossing is the thick rung that
exchanges the labels, in degree `0`. The horizontal composite of one crossing and the opposite
one is therefore the ladder of a rung and the opposite rung, which is the identity web.

* `FoamCat.Sl2.nonempty_iso_single_of_isWebComplex`: a web complex with one summand.
* `FoamCat.Sl2.nonempty_hcompComplex_iso_identity`: single ladders inverse to each other.
* `FoamCat.Sl2.eq_double_of_act`: the ladders between `2, 0` and `0, 2` with at most one rung.
-/

open CategoryTheory Bicategory Limits PresentedBicategory MatrixFactorization HomologicalComplex

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ}

/-- A web complex with one summand, in degree zero, is its web in degree zero. -/
theorem nonempty_iso_single_of_isWebComplex {S : Type} [Fintype S] [Subsingleton S] (s₀ : S)
    {x y : Option (Labels m)} [HasZeroObject (FoamZero.obj m x ⟶ FoamZero.obj m y)]
    {K : CochainComplex (FoamZero.obj m x ⟶ FoamZero.obj m y) ℤ} {word : S → List (Rung m)}
    {deg : S → ℤ} {mat : S → S → Cell m} (h : IsWebComplex K word deg mat)
    (hdeg : deg s₀ = 0) :
    ∃ hw, Nonempty (K ≅ (single _ (ComplexShape.up ℤ) 0).obj
      (FoamZero.web (word s₀) 0 hw)) := by
  obtain ⟨A, hw, -, φ, hd, -⟩ := h
  have h0 : A.deg s₀ = 0 := by rw [hd, hdeg]
  let e : K.X 0 ≅ A.obj s₀ :=
    { hom := A.π 0 s₀
      inv := A.ι 0 s₀
      hom_inv_id := (Fintype.sum_subsingleton _ s₀).symm.trans (A.sum_π_ι 0)
      inv_hom_id := A.ι_π_self' h0.symm }
  refine ⟨hw s₀, nonempty_iso_single_of_isZero K 0
    (e ≪≫ φ s₀ ≪≫ eqToIso ?_) fun j hj => (IsZero.iff_id_eq_zero _).2 ?_⟩
  · congr 1
    rw [hdeg, neg_zero]
  · rw [← A.sum_π_ι j, Fintype.sum_subsingleton _ s₀, A.π_eq_zero j s₀ (by rw [h0]; exact hj),
      zero_comp]

/-- The composite of two complexes that are ladders inverse to each other in degree zero is the
identity. -/
theorem nonempty_hcompComplex_iso_identity {x y : Option (Labels m)} {u v : List (Rung m)}
    (hp : InversePair x y u v)
    {K : BoundedHomComplex (FoamZero.obj m x) (FoamZero.obj m y)}
    {L : BoundedHomComplex (FoamZero.obj m y) (FoamZero.obj m x)}
    (hu : wordAct Rung.act u x = y) (hv : wordAct Rung.act v y = x)
    [HasZeroObject (FoamZero.obj m x ⟶ FoamZero.obj m y)]
    [HasZeroObject (FoamZero.obj m y ⟶ FoamZero.obj m x)]
    (eK : K.1 ≅ (single _ (ComplexShape.up ℤ) 0).obj (FoamZero.web u 0 hu))
    (eL : L.1 ≅ (single _ (ComplexShape.up ℤ) 0).obj (FoamZero.web v 0 hv)) :
    Nonempty ((hcompComplex K L).1 ≅ (identityComplex (FoamZero.obj m x)).1) := by
  classical
  have : HasZeroObject (FoamZero.obj m x ⟶ FoamZero.obj m x) :=
    hasZeroObject_of_hasFiniteBiproducts _
  obtain ⟨hw, ⟨e⟩⟩ := nonempty_iso_single_of_isWebComplex (PUnit.unit, PUnit.unit)
    (((isWebComplex_single hu).of_iso eK.symm).hcomp ((isWebComplex_single hv).of_iso eL.symm))
    (by simp)
  obtain ⟨f⟩ := LadderIso.nonempty_webIso (hu := hw) (hv := (rfl : wordAct Rung.act [] x = x))
    hp.iso 0
  exact ⟨e ≪≫ (single _ (ComplexShape.up ℤ) 0).mapIso f⟩

/-- A ladder with at most one rung from `2, 0` to `0, 2` is the thick rung in the direction
`ε = -1`, and from `0, 2` to `2, 0` it is that in the direction `ε = 1`. -/
theorem eq_double_of_act {w : List (Rung 2)} (hlen : w.length ≤ 1) :
    (wordAct Rung.act w (some ![2, 0]) = some ![0, 2] → w = [.double (-1, 0)]) ∧
      (wordAct Rung.act w (some ![0, 2]) = some ![2, 0] → w = [.double (1, 0)]) := by
  rcases w with _ | ⟨l, _ | ⟨l', w'⟩⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  · rcases l with ⟨e, i⟩ | ⟨e, i⟩ <;> obtain rfl : i = 0 := Fin.ext (by omega) <;>
      rcases Int.units_eq_one_or e with rfl | rfl <;>
      exact ⟨fun h => by first | rfl | exact absurd h (by decide),
        fun h => by first | rfl | exact absurd h (by decide)⟩
  · simp at hlen

end FoamCat.Sl2

end
