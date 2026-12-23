/-
Malcev–Neumann series: the ring of the proofs and the official one.
-/
import Canon.Lemmas.GroupTheory.BiOrder.MalcevNeumann
import Canon.Published2.MalcevNeumann.Basic

/-!
# Malcev–Neumann series in two versions

For a linearly ordered group both versions of the ring of Malcev–Neumann series consist of the
functions with well-ordered support, with the same sum and product, the same constants and the same
copy of the group.

## Main results

* `Published2.Links.MalcevNeumann.seriesEquiv`: the rings are isomorphic, coefficient by
  coefficient.
* `Published2.Links.MalcevNeumann.seriesEquiv_constHom`,
  `Published2.Links.MalcevNeumann.seriesEquiv_ofGroup`: the constants and the group agree.
-/

noncomputable section

namespace Published2.Links.MalcevNeumann

/-- The coefficients of a series with one term. -/
theorem coeff_single {G K : Type*} [Preorder G] [AddCommGroup K] (g : G) (a : K) :
    (Group.BiOrder.Series.single g a).coeff = Set.indicator {g} fun _ => a := by
  funext b
  by_cases h : b = g <;> simp [h]

variable {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]

/-- The order of a linearly ordered group is a bi-ordering. -/
theorem isBiOrdering : Group.IsBiOrdering (fun a b : G => a < b) :=
  ⟨⟨inferInstance, fun f _ _ h => mul_lt_mul_right h f⟩, fun f _ _ h => mul_lt_mul_left h f⟩

variable (G) (K : Type*) [Ring K] [NoZeroDivisors K]

/-- The ring of Malcev–Neumann series of the proofs is the official one. -/
def seriesEquiv :
    Group.BiOrder.Series G K ≃+* Published2.MalcevNeumann.Series (isBiOrdering (G := G)) K where
  toFun x := ⟨x.coeff, x.isPWO_support.isWF⟩
  invFun x := ⟨x.coeff, Set.IsWF.isPWO x.wellFoundedOn_support⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- The constants are the same series in both versions. -/
theorem seriesEquiv_constHom (a : K) :
    seriesEquiv G K (Group.BiOrder.Series.constHom a) =
      Published2.MalcevNeumann.constant isBiOrdering K a :=
  Published2.MalcevNeumann.Series.ext (coeff_single 1 a)

/-- The elements of the group are the same series in both versions. -/
theorem seriesEquiv_ofGroup (g : G) :
    seriesEquiv G K (Group.BiOrder.Series.ofGroup g) =
      Published2.MalcevNeumann.ofGroup isBiOrdering K g :=
  Published2.MalcevNeumann.Series.ext (coeff_single g 1)

end Published2.Links.MalcevNeumann
