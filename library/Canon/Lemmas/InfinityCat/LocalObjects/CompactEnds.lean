import Canon.Lemmas.InfinityCat.CompactObjects.CompactColimits
import Canon.InfinityCat.PresentableCategory
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Objects of presentable quasicategories are compact

A `κ`-compact object is `κ'`-compact for `κ ≤ κ'`, and in a presentable quasicategory a small
family of objects is `κ`-compact for one regular cardinal `κ`, as large as one likes: each of them
is the colimit of a small diagram of compact generators.

## Main results

* `InfinityCat.isCardinalCompact_of_le`: enlarging the cardinal.
* `InfinityCat.exists_cardinal_isCardinalCompact`: a common cardinal.
* `InfinityCat.IsPresentable.exists_cardinal_compactEnds`: the ends of a small set of edges.
-/

universe w u v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}}

/-- An object that is `κ`-compact is `κ'`-compact for every `κ'` above `κ`. -/
theorem isCardinalCompact_of_le {κ κ' : Cardinal.{w}} (h : κ ≤ κ') {x : C _⦋0⦌}
    (hx : SSet.IsCardinalCompact.{w} κ x) : SSet.IsCardinalCompact.{w} κ' x :=
  fun K hK p c hfil hc => hx K hK p c
    ⟨hfil.1, fun A q hA => hfil.2 A q (lt_of_lt_of_le hA (Cardinal.lift_le.2 h))⟩ hc

/-- **A small family of objects of a presentable quasicategory is compact** for one regular
cardinal above a given one. -/
theorem exists_cardinal_isCardinalCompact [Quasicategory C] (hC : SSet.IsPresentable.{w} C)
    {ι : Type v} [Small.{w} ι] (x : ι → C _⦋0⦌) (κ₀ : Cardinal.{w}) :
    ∃ κ : Cardinal.{w}, κ.IsRegular ∧ κ₀ ≤ κ ∧
      ∀ i, SSet.IsCardinalCompact.{w} κ (x i) := by
  obtain ⟨-, -, -, κg, S, hκg, -, hS, hgen⟩ := hC
  choose K hK p c hpS hc hcx using fun i => hgen (x i)
  obtain ⟨κ₁, hκ₁, hlt⟩ :=
    HasCardinalLT.exists_regular_cardinal_forall.{w} fun i => Σ n, (K i).nonDegenerate n
  obtain ⟨κ₂, hκ₂, hκ₂lt⟩ := HasCardinalLT.exists_regular_cardinal.{w} κ₀.out
  let κ : Cardinal.{w} := max κg (max κ₁ κ₂)
  have hκ : κ.IsRegular := by
    rcases max_choice κg (max κ₁ κ₂) with h | h
    · rwa [show κ = κg from h]
    · rcases max_choice κ₁ κ₂ with h' | h'
      · rwa [show κ = κ₁ from h.trans h' ]
      · rwa [show κ = κ₂ from h.trans h' ]
  have hκ₀ : κ₀ ≤ κ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_out] at hκ₂lt
    exact hκ₂lt.le.trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨κ, hκ, hκ₀, fun i => ?_⟩
  rw [← hcx i]
  refine (isColimitCocone_of_sset (hc i)).isCardinalCompact hκ
    ((hlt i).of_le ((le_max_left _ _).trans (le_max_right _ _))) fun k => ?_
  rw [ι₀_coconeCylinder]
  exact isCardinalCompact_of_le (le_max_left _ _) (hS _ (hpS i k))

/-- The ends of a small set of edges of a presentable quasicategory are compact for one regular
cardinal. -/
theorem IsPresentable.exists_cardinal_compactEnds [Quasicategory C] (hC : IsPresentable.{w} C)
    (S : Set (C _⦋1⦌)) [Small.{w} S] :
    ∃ κ : Cardinal.{w}, κ.IsRegular ∧ ∀ s ∈ S, ∀ j, SSet.IsCardinalCompact.{w} κ
      ((SSet.yonedaEquiv.symm s).app (op ⦋0⦌) j) := by
  obtain ⟨h₁, h₂, κ₀, G, hκ₀, hG, hGc, hgen⟩ := hC
  have hC' : SSet.IsPresentable.{w} C := ⟨inferInstance, h₁, h₂, κ₀, G, hκ₀, hG, hGc, fun a =>
    let ⟨K, hK, p, c, _, h⟩ := hgen a
    ⟨K, hK, p, c, h⟩⟩
  obtain ⟨κ, hκ, -, hκS⟩ := exists_cardinal_isCardinalCompact hC'
    (fun p : S × Fin 2 => (SSet.yonedaEquiv.symm p.1.1).app _
      (stdSimplex.obj₀Equiv.symm p.2)) Cardinal.aleph0.{w}
  refine ⟨κ, hκ, fun s hs j => ?_⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective j
  exact hκS (⟨s, hs⟩, i)

end InfinityCat
