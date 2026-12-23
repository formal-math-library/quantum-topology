import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.Lemmas.InfinityCat.UniqueLiftsFromStart

/-!
# Unique lifts from the first vertex give left fibrations

The first vertex of a left horn is joined to every vertex of the horn by edges of the horn, so
over a given simplex the lift with the given first vertex restricts to the given horn.

## Main results

* `InfinityCat.IsDiscreteLeftFibration.leftFibrations`
-/

universe u

open CategoryTheory Simplicial Opposite Finset

namespace InfinityCat

variable {W S : SSet.{u}} {p : W ⟶ S}

/-- A map with unique lifts from the first vertex is a left fibration. -/
theorem IsDiscreteLeftFibration.leftFibrations (hp : IsDiscreteLeftFibration p) :
    SSet.leftFibrations p := by
  intro A B φ hφ
  obtain @⟨n, i, hi⟩ := hφ
  refine ⟨fun {σ τ} sq => ?_⟩
  have hvert : ∀ (c : Fin (n + 2)) (v : (Λ[n + 1, i] : SSet.{u}) _⦋0⦌),
      SSet.stdSimplex.asOrderHom v.1 0 = c → v.1 = SSet.stdSimplex.obj₀Equiv.symm c :=
    fun c v h => SSet.stdSimplex.ext _ _ fun l => by
      obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact h
  have h0 : SSet.stdSimplex.obj₀Equiv.symm (0 : Fin (n + 2)) ∈
      (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
    rw [SSet.mem_horn_iff_notMem_range]
    by_cases h : i = 0
    · subst h
      exact ⟨1, Fin.zero_ne_one.symm, fun ⟨l, hl⟩ => Fin.zero_ne_one hl⟩
    · refine ⟨Fin.last (n + 1), hi.ne', fun ⟨l, hl⟩ => ?_⟩
      exact (Fin.last_pos (n := n)).ne hl
  let v₀ : (Λ[n + 1, i] : SSet.{u}) _⦋0⦌ := ⟨_, h0⟩
  let w : S _⦋n + 1⦌ := SSet.yonedaEquiv τ
  have hv₀ : p.app _ (σ.app _ v₀) = vertexOf w 0 := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) v₀).trans ?_
    refine Eq.trans (congrArg (τ.app _) ?_)
      (NatTrans.naturality_apply τ (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)))
    exact SSet.stdSimplex.ext _ _ fun l => rfl
  obtain ⟨s, ⟨hs, hs₀⟩, -⟩ := hp (n + 1) w (σ.app _ v₀) hv₀
  let L : Δ[n + 1] ⟶ W := SSet.yonedaEquiv.symm s
  have hL : L ≫ p = τ := SSet.yonedaEquiv.injective
    ((SSet.yonedaEquiv_comp _ _).trans ((congrArg (p.app _) (Equiv.apply_symm_apply _ _)).trans hs))
  let f := (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι ≫ L
  have hfp : f ≫ p = σ ≫ p := by rw [Category.assoc, hL, sq.w]
  -- agreement at the start of an edge of the horn gives agreement at its end
  have step : ∀ e : (Λ[n + 1, i] : SSet.{u}) _⦋1⦌,
      f.app _ (vertexOf e (0 : Fin 2)) = σ.app _ (vertexOf e (0 : Fin 2)) →
      f.app _ (vertexOf e (1 : Fin 2)) = σ.app _ (vertexOf e (1 : Fin 2)) :=
    fun e h => by
      have he : f.app _ e = σ.app _ e := hp.simplex_ext
        (ConcreteCategory.congr_hom (NatTrans.congr_app hfp _) e)
        (by rw [vertexOf_app, vertexOf_app, h])
      rw [← vertexOf_app, ← vertexOf_app, he]
  have start : f.app _ v₀ = σ.app _ v₀ := by
    refine Eq.trans ?_ hs₀
    refine Eq.trans ?_ (congrArg (fun z => vertexOf z (0 : Fin (n + 2))) (SSet.yonedaEquiv.apply_symm_apply s))
    refine Eq.trans (congrArg (L.app _) ?_)
      (NatTrans.naturality_apply L (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)))
    exact SSet.stdSimplex.ext _ _ fun l => rfl
  have move : ∀ (a b : Fin (n + 2)) (hab : a ≤ b), #{i, a, b} ≤ n + 1 →
      (∀ v : (Λ[n + 1, i] : SSet.{u}) _⦋0⦌, SSet.stdSimplex.asOrderHom v.1 0 = a →
        f.app _ v = σ.app _ v) →
      ∀ v : (Λ[n + 1, i] : SSet.{u}) _⦋0⦌, SSet.stdSimplex.asOrderHom v.1 0 = b →
        f.app _ v = σ.app _ v := by
    intro a b hab H ha v hv
    have e1 : vertexOf (SSet.horn.edge (n + 1) i a b hab H) (1 : Fin 2) = v :=
      Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by
        obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact hv.symm)
    rw [← e1]
    exact step _ (ha _ rfl)
  have base : ∀ v : (Λ[n + 1, i] : SSet.{u}) _⦋0⦌, SSet.stdSimplex.asOrderHom v.1 0 = 0 →
      f.app _ v = σ.app _ v := fun v hv => by
    rw [show v = v₀ from Subtype.ext (hvert 0 v hv)]
    exact start
  have fac : f = σ := by
    refine hp.hom_ext hfp fun v => ?_
    generalize hc : SSet.stdSimplex.asOrderHom v.1 0 = c
    by_cases hcard : #{i, (0 : Fin (n + 2)), c} ≤ n + 1
    · exact move 0 c (Fin.zero_le c) hcard base v hc
    · -- only `Λ[1, 0]` and `Λ[2, 1]` have a vertex not joined to the first one
      have h3 : #{i, (0 : Fin (n + 2)), c} ≤ 3 := Finset.card_le_three
      have hn : n ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with rfl | rfl
      · obtain rfl : i = 0 := (by decide : ∀ i : Fin 2, i < Fin.last 1 → i = 0) i hi
        obtain ⟨j, hj, hjv⟩ := (SSet.mem_horn_iff_notMem_range v.1 _).1 v.2
        exact base v (hc.trans ((by decide : ∀ j c : Fin 2, j ≠ 0 → c ≠ j → c = 0) j c hj
          fun h => hjv ⟨0, hc.trans h⟩))
      · have h01 : i = 1 ∧ c = 2 := (by decide : ∀ i c : Fin 3, i < Fin.last 2 →
          ¬ #{i, (0 : Fin 3), c} ≤ 2 → i = 1 ∧ c = 2) i c hi hcard
        obtain ⟨rfl, rfl⟩ := h01
        exact move 1 2 (by decide) (by decide) (move 0 1 (by decide) (by decide) base) v hc
  exact ⟨⟨L, fac, hL⟩⟩

end InfinityCat
