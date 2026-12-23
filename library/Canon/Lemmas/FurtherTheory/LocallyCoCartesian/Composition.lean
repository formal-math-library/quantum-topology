import Canon.Lemmas.FurtherTheory.LocallyCoCartesian.BaseChange
import Canon.Lemmas.Quasicategory.ChainColimit

/-!
# A coCartesian edge followed by a locally coCartesian one

In a triangle of an inner fibration whose first edge is coCartesian, the long edge is locally
coCartesian exactly when the last edge is: over the base change along the triangle both edges end
over the last vertex, where locally coCartesian edges are coCartesian.

See more: Lurie, *Higher topos theory*, Section 2.4.2.

## Main results

* `FurtherTheory.LocallyCoCartesian.iff_of_triangle`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat

namespace FurtherTheory.LocallyCoCartesian

variable {X S : SSet.{u}}

/-- Over a simplex, an edge that fills the horns over its image and ends over the last vertex is
coCartesian. -/
theorem isCoCartesianEdge_of_last {m : ℕ} {q : X ⟶ Δ[m]} {e : X _⦋1⦌}
    (h : FillsHornsOverEdge q e)
    (h₁ : (stdSimplex.objEquiv (q.app _ e)).toOrderHom 1 = Fin.last m) :
    IsCoCartesianEdge q e := by
  intro n σ₀ τ hσ₀ hd
  obtain ⟨φ, rfl⟩ : ∃ φ : (⦋n + 2⦌ : SimplexCategory) ⟶ ⦋m⦌, stdSimplex.map φ = τ :=
    stdSimplex.map_surjective τ
  have hv : ∀ i : Fin 2, φ.toOrderHom (![0, 1] i) =
      (stdSimplex.objEquiv (q.app _ e)).toOrderHom i := fun i => by
    rw [← hd]
    refine Eq.trans ?_ (congrArg (fun x : (Δ[m] : SSet.{u}) _⦋1⦌ =>
      (stdSimplex.objEquiv x).toOrderHom i)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hσ₀ _) (hornInitialEdge n))).symm
    fin_cases i <;> rfl
  have hτ : stdSimplex.map φ =
      stdSimplex.map (collapseFirst n) ≫ SSet.yonedaEquiv.symm (q.app _ e) := by
    ext j y
    refine stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))
    change φ.toOrderHom (stdSimplex.asOrderHom y k) = (stdSimplex.objEquiv (q.app _ e)).toOrderHom
      (if stdSimplex.asOrderHom y k = 0 then (0 : Fin 2) else 1)
    split_ifs with h0
    · rw [h0, ← hv 0]
      rfl
    · rw [h₁]
      refine le_antisymm (Fin.le_last _) (le_trans (le_of_eq (h₁.symm.trans (hv 1).symm)) ?_)
      exact φ.toOrderHom.monotone (Fin.one_le_of_ne_zero h0)
  rw [hτ] at hσ₀ ⊢
  exact h n σ₀ hσ₀ hd

/-- **In a triangle whose first edge is coCartesian the long edge is locally coCartesian exactly
when the last edge is.** -/
theorem iff_of_triangle {p : X ⟶ S} (hp : InnerFibration p) (t : X _⦋2⦌)
    (h : IsCoCartesianEdge p (X.δ 2 t)) :
    IsLocallyCoCartesianEdge p (X.δ 1 t) ↔ IsLocallyCoCartesianEdge p (X.δ 0 t) := by
  let a := SSet.yonedaEquiv.symm (p.app _ t)
  have sq := IsPullback.of_hasPullback p a
  let s : (pullback p a) _⦋2⦌ := SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm t) (𝟙 _)
    (by rw [Category.id_comp, SSet.yonedaEquiv_symm_comp]))
  have hs : (pullback.fst p a).app _ s = t := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hs' : (pullback.snd p a).app _ s = SSet.yonedaEquiv (𝟙 (Δ[2] : SSet.{u})) := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd]
  have := ChainColimit.quasicategory_stdSimplex.{u} 2
  have hq : InnerFibration (pullback.snd p a) :=
    ⟨innerHornInclusions.rlp.pullback_snd p a hp.mem⟩
  have key : ∀ i : Fin 3, i ≠ 2 → (IsLocallyCoCartesianEdge p (X.δ i t) ↔
      IsCoCartesianEdge (pullback.snd p a) ((pullback p a).δ i s)) := fun i hi => by
    have e : X.δ i t = (pullback.fst p a).app _ ((pullback p a).δ i s) := by
      rw [δ_naturality_apply, hs]
    rw [e, ← iff_of_isPullback sq, iff_fillsHornsOverEdge]
    refine ⟨fun h => isCoCartesianEdge_of_last h ?_, IsCoCartesianEdge.fillsHornsOverEdge⟩
    rw [δ_naturality_apply, hs']
    fin_cases i
    · rfl
    · rfl
    · exact absurd rfl hi
  have h₂ : IsCoCartesianEdge (pullback.snd p a) ((pullback p a).δ 2 s) :=
    IsCoCartesianEdge.of_isPullback sq (by rwa [δ_naturality_apply, hs])
  rw [key 1 (by decide), key 0 (by decide)]
  exact ⟨fun h₁ => IsCoCartesianEdge.second_of_triangle hq s h₂ h₁,
    fun h₀ => IsCoCartesianEdge.long_of_triangle hq s h₂ h₀⟩

end FurtherTheory.LocallyCoCartesian
