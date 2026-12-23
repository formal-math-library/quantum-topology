/-
The natural numbers under the maximum, localised at a proper class of weak equivalences.
-/
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic.Localization
import Canon.Lemmas.FoundationalLemmas.MaxOrder.Support

/-!
# Localizing `(ℕ, ≤, max)` at a proper class

Let `W` be the class of the inequalities `a ≤ b` of natural numbers with `a = 0` exactly when
`b = 0`.  The symmetric monoidal ∞-category of `(ℕ, ≤, max)` has that of `({false ≤ true}, or)` as
Dwyer–Kan localization at `W`.

## Main results

* `FoundationalLemmas.MaxOrder.supportLocalization`: the localization.
* `FoundationalLemmas.MaxOrder.isInvertibleEdge_loc_idHom_iff`: an edge over `id_⟨n⟩` is inverted
  exactly when all of its components lie in `W`.
* `FoundationalLemmas.MaxOrder.isLocalizationAt_underlyingMap_support`: the fibre over `⟨1⟩` of the
  localization is the localization of the fibre over `⟨1⟩` at `W`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite

noncomputable section

namespace FoundationalLemmas.MaxOrder

/-- `({false ≤ true}, or)^⊗` is the Dwyer–Kan localization of `(ℕ, ≤, max)^⊗` at `W`. -/
def supportLocalization : SymmetricMonoidalLocalization (proj ℕ) SameSupport where
  total := total Bool
  proj := proj Bool
  loc := supportMap
  loc_proj := supportMap_proj
  isIsofibration := isIsofibration_proj Bool
  isLocalization := by
    have := quasicategory_of_innerFibrations_finPointedNerve _ (innerFibrations_proj ℕ)
    have := quasicategory_of_innerFibrations_finPointedNerve _ (innerFibrations_proj Bool)
    refine isLocalizationAt_of_retraction supportMap indicatorMap indicatorMap_supportMap
      (fun _ he => isInvertibleEdge_supportMap he) indicatorHomotopy ι₀_indicatorHomotopy
      ι₁_indicatorHomotopy fun x => ?_
    obtain ⟨x⟩ := x
    obtain ⟨d, rfl⟩ := ComposableArrows.mk₀_surjective x
    exact (indicatorHomotopy_component d).symm ▸ isTensorWeakEquivalence_indicatorLE d

/-- An inequality of families over `id_⟨n⟩` is inverted in the localization exactly when each of
its components lies in `W`. -/
theorem isInvertibleEdge_loc_idHom_iff {n : ℕ} {a b : Fin n → ℕ} (h : a ≤ b) :
    (total Bool).IsInvertibleEdge (supportMap.app _ (edge (idHom h))) ↔
      ∀ i, (0 < a i ↔ 0 < b i) := by
  refine ⟨fun ⟨I⟩ i => ⟨fun ha => ha.trans_le (h i), fun hb => ?_⟩, fun hab =>
    isInvertibleEdge_supportMap ((isTensorWeakEquivalence_idHom_iff h).2 hab)⟩
  have hiso : IsIso (support.map (idHom h)) :=
    isIso_of_isInvertibleEdge_nerve_mk₁ _ ⟨(I.map (fromTotal Bool)).ofEq
      (nerveMap_app_mk₁ support (idHom h))⟩
  have hid : (inv (support.map (idHom h))).1 = 𝟙 _ := by
    have h1 := congrArg Subtype.val (IsIso.hom_inv_id (support.map (idHom h)))
    exact (Category.id_comp _).symm.trans h1
  have hle := (inv (support.map (idHom h))).2 i i (by rw [hid]; rfl)
  exact of_decide_eq_true (Bool.le_iff_imp.1 hle (decide_eq_true hb))

/-- The support inverts `W` in the fibres over `⟨1⟩`. -/
theorem isInvertibleEdge_underlyingMap_support (w : (underlyingCategory (proj ℕ)) _⦋1⦌)
    (hw : SameSupport w) :
    (underlyingCategory (proj Bool)).IsInvertibleEdge
      ((underlyingMap supportMap supportMap_proj).app _ w) := by
  have hp : (proj ℕ).app _ ((underlyingι (proj ℕ)).app _ w) =
      finStarEdge (𝟙 (FinPointed.of 1)) := by
    refine (congrArg (fun φ => φ.app _ w) (underlyingι_comp_eq (proj ℕ))).trans ?_
    exact ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  obtain ⟨a, b, f, hf, he⟩ := exists_edge_eq _ _ hp
  have h : a ≤ b := fun i => f.2 i i (by rw [hf]; rfl)
  obtain rfl : f = idHom h := Subtype.ext hf
  have hab : ∀ i, (0 < a i ↔ 0 < b i) := fun i => by
    have := hw
    unfold SameSupport at this
    rw [he] at this
    exact this i i
  obtain ⟨x, hx⟩ := supportMap_idHom_eq_degenerate h hab
  have hι : (underlyingι (proj Bool)).app _ ((underlyingMap supportMap supportMap_proj).app _ w) =
      (total Bool).σ 0 x := by
    refine (congrArg (fun (φ : underlyingCategory (proj ℕ) ⟶ total Bool) => φ.app (op ⦋1⦌) w)
      (underlyingMap_comp_underlyingι supportMap supportMap_proj)).trans ?_
    exact (congrArg (supportMap.app _) he).trans hx
  have hdeg : (underlyingMap supportMap supportMap_proj).app _ w =
      (underlyingCategory (proj Bool)).σ 0
        ((underlyingCategory (proj Bool)).δ 1
          ((underlyingMap supportMap supportMap_proj).app _ w)) := by
    refine underlyingι_app_injective ?_
    rw [σ_naturality_apply, δ_naturality_apply, hι]
    exact congrArg _ (δ_comp_σ_succ_apply (i := (0 : Fin 1)) x).symm
  rw [hdeg]
  exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩

/-- The fibre over `⟨1⟩` of the localization is the localization of the fibre over `⟨1⟩` at
`W`. -/
theorem isLocalizationAt_underlyingMap_support :
    IsLocalizationAt SameSupport (underlyingMap supportMap supportMap_proj) := by
  refine isLocalizationAt_underlyingMap_of_retraction (innerFibrations_proj ℕ)
    (innerFibrations_proj Bool) supportMap supportMap_proj indicatorMap indicatorMap_supportMap
    indicatorHomotopy ι₀_indicatorHomotopy ι₁_indicatorHomotopy indicatorHomotopy_proj SameSupport
    isInvertibleEdge_underlyingMap_support fun a w hw => ?_
  obtain ⟨⟨v⟩, hv⟩ : ∃ y, (underlyingι (proj ℕ)).app _ a = y := ⟨_, rfl⟩
  obtain ⟨⟨X, v⟩, rfl⟩ := ComposableArrows.mk₀_surjective v
  have hX : (proj ℕ).app (op ⦋0⦌) (ULift.up (ComposableArrows.mk₀ ⟨X, v⟩)) = finStarVertex 1 :=
    (congrArg ((proj ℕ).app _) hv).symm.trans
      (congrArg (fun (φ : underlyingCategory (proj ℕ) ⟶ finPointedNerve.{0}) => φ.app (op ⦋0⦌) a)
        (underlyingι_comp_eq (proj ℕ)))
  obtain rfl : X = FinPointed.of 1 :=
    congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => (z.down.obj 0 : ℕ)) hX
  rw [hv] at hw
  unfold SameSupport
  rw [hw.trans (indicatorHomotopy_component _)]
  intro i j
  obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
  change 0 < (decide (0 < v i)).toNat ↔ 0 < v i
  by_cases hi : 0 < v i <;> simp [hi]

end FoundationalLemmas.MaxOrder
