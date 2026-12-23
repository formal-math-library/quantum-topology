import Canon.Lemmas.InfinityCat.LeftAnodyneDescent
import Canon.Lemmas.InfinityCat.MixedSections.Opposite
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.EdgePushout
import Canon.Lemmas.InfinityCat.PrLExchange.SquareCondition
import Canon.Lemmas.InfinityCat.Straightening.HomotopyEdges

/-!
# Right adjointable squares in the base of a fibration

Let `q` be a coCartesian and Cartesian fibration.  A square in its base is right adjointable if
pulling back along one direction commutes with pushing forward along the other.  This passes to
families of sections, in both forms.

## Main results

* `InfinityCat.IsRightAdjointableSquare.isCoCartesianEdge_start`: pulling back coCartesian edges.
* `InfinityCat.IsRightAdjointableSquare.isCartesianEdge_end`: pushing forward Cartesian edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S C : SSet.{u}} {q : X ⟶ S}

/-- The value of a map at the edge given by a map of the interval. -/
theorem yonedaEquiv_symm_comp_eq_app (a : C _⦋1⦌) (φ : C ⟶ X) :
    SSet.yonedaEquiv (SSet.yonedaEquiv.symm a ≫ φ) = φ.app _ a := by
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- An edge of the total space given by a map of the interval sends all edges of the interval to
coCartesian edges if it is one. -/
theorem isCoCartesianEdge_app_interval [Quasicategory S] (hq : InnerFibration q) {φ : Δ[1] ⟶ X}
    (h : IsCoCartesianEdge q (SSet.yonedaEquiv φ)) (e : (Δ[1] : SSet.{u}) _⦋1⦌) :
    IsCoCartesianEdge q (φ.app _ e) := by
  rcases Straightening.edge_interval_cases e with rfl | rfl | rfl
  · exact isCoCartesianEdge_app_σ hq φ (stdSimplex.obj₀Equiv.symm 0)
  · exact isCoCartesianEdge_app_σ hq φ (stdSimplex.obj₀Equiv.symm 1)
  · rwa [← SSet.yonedaEquiv_comp, Category.id_comp]

/-- A map sends degenerate edges to Cartesian ones. -/
theorem isCartesianEdge_app_σ [Quasicategory S] (hq : InnerFibration q) (φ : C ⟶ X)
    (c : C _⦋0⦌) : SSet.IsCartesianEdge q (φ.app _ (C.σ 0 c)) := by
  rw [σ_naturality_apply]
  exact isCartesianEdge_of_isInvertibleEdge hq (Edge.id (φ.app _ c)) (isInvertibleEdge_id _)

namespace IsRightAdjointableSquare

/-- **Pulling back coCartesian edges.**  If a homotopy has Cartesian values and its end is
coCartesian on an edge, so is its start, when the square is right adjointable. -/
theorem isCoCartesianEdge_start {u : C ⊗ Δ[1] ⟶ X} (a : C _⦋1⦌)
    (h : IsRightAdjointableSquare q
      (lift (snd _ _ ≫ SSet.yonedaEquiv.symm a) (fst _ _) ≫ u ≫ q))
    (hu : ∀ k : C _⦋0⦌, SSet.IsCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ u)))
    (h₁ : IsCoCartesianEdge q ((ι₁ ≫ u).app _ a)) : IsCoCartesianEdge q ((ι₀ ≫ u).app _ a) := by
  have side (i : Fin 2) : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫
      lift (snd Δ[1] Δ[1] ≫ SSet.yonedaEquiv.symm a) (fst _ _) ≫ u =
      SSet.yonedaEquiv.symm a ≫ lift (𝟙 C) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ u := by
    rw [comp_lift_assoc, lift_snd_assoc, Category.id_comp, lift_fst, comp_lift_assoc,
      Category.comp_id, comp_const]
  have key := h (lift (snd _ _ ≫ SSet.yonedaEquiv.symm a) (fst _ _) ≫ u) (Category.assoc _ _ _)
    (fun i => by
      rw [comp_lift_assoc, lift_snd_assoc, lift_fst, const_comp]
      exact hu _)
    (by
      rw [side, yonedaEquiv_symm_comp_eq_app]
      exact h₁)
  rw [side, yonedaEquiv_symm_comp_eq_app] at key
  exact key

/-- **Pushing forward Cartesian edges.**  If the sides of a square that are pushed forward along are
coCartesian and its first other side is Cartesian, so is its last. -/
theorem isCartesianEdge_end [Quasicategory S] (hq : IsCoCartesianFibration q)
    (hq' : IsCoCartesianFibration (opFunctor.map q)) {s : Δ[1] ⊗ Δ[1] ⟶ X}
    (h : IsRightAdjointableSquare q (s ≫ q))
    (hs : ∀ i : Fin 2, IsCoCartesianEdge q (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫ s)))
    (h₀ : SSet.IsCartesianEdge q (SSet.yonedaEquiv
      (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ s))) :
    SSet.IsCartesianEdge q (SSet.yonedaEquiv
      (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ s)) := by
  let f : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X := lift (snd _ _) (fst _ _) ≫ s
  have hval (z : (Δ[1] : SSet.{u}) _⦋0⦌) :
      lift (SSet.const z) (𝟙 Δ[1]) ≫ f = lift (𝟙 Δ[1]) (SSet.const z) ≫ s := by
    rw [comp_lift_assoc, lift_snd, lift_fst]
  have hval' (z : (Δ[1] : SSet.{u}) _⦋0⦌) :
      lift (𝟙 Δ[1]) (SSet.const z) ≫ f = lift (SSet.const z) (𝟙 Δ[1]) ≫ s := by
    rw [comp_lift_assoc, lift_snd, lift_fst]
  have hf : IsCoCartesianAlong q f := fun e w => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
    rw [← lift_id_const_app_one, ← NatTrans.comp_app_apply, hval']
    exact isCoCartesianEdge_app_interval hq.1 (hs i) e
  have key := isCartesianEdge_value_of_descends hq hq'
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) (𝟙 Δ[1]) hf
    (fun t => by
      have : Mono (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
        stdSimplex.isTerminalObj₀.mono_from _
      exact MarkedPair.descends_of_leftAnodyne hq leftAnodyne_start _)
    (fun t => MarkedPair.descends_id hq.1 _)
    (fun b => by
      rw [const_app_zero, hval]
      exact h₀)
    (fun u hu hu₁ hue a => by
      refine isCoCartesianEdge_app_interval hq.1 ?_ a
      rw [← Category.id_comp (ι₀ ≫ u), SSet.yonedaEquiv_comp]
      refine isCoCartesianEdge_start _ ?_ hue ?_
      · rw [hu, Equiv.symm_apply_apply, Category.comp_id, id_whiskerRight, Category.id_comp]
        refine (congrArg (IsRightAdjointableSquare q) ?_).mpr h
        rw [Category.assoc, comp_lift_assoc, lift_snd, lift_fst]
        exact (congrArg (· ≫ s ≫ q) lift_fst_snd).trans (Category.id_comp _)
      · rw [hu₁, Category.id_comp, ← SSet.yonedaEquiv_comp, Category.id_comp]
        exact (congrArg (fun φ => IsCoCartesianEdge q (SSet.yonedaEquiv φ)) (hval' _)).mpr (hs 1))
    (stdSimplex.obj₀Equiv.symm 1)
  rwa [NatTrans.id_app, ConcreteCategory.id_apply, hval] at key

/-- Pushing a Cartesian edge of a diagram forward along a homotopy with coCartesian values. -/
theorem isCartesianEdge_end_of_homotopy [Quasicategory S] (hq : IsCoCartesianFibration q)
    (hq' : IsCoCartesianFibration (opFunctor.map q)) {u : C ⊗ Δ[1] ⟶ X} (a : C _⦋1⦌)
    (h : IsRightAdjointableSquare q (SSet.yonedaEquiv.symm a ▷ Δ[1] ≫ u ≫ q))
    (hu : ∀ k : C _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ u)))
    (h₀ : SSet.IsCartesianEdge q ((ι₀ ≫ u).app _ a)) :
    SSet.IsCartesianEdge q ((ι₁ ≫ u).app _ a) := by
  have side (i : Fin 2) : lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
      SSet.yonedaEquiv.symm a ▷ Δ[1] ≫ u =
      SSet.yonedaEquiv.symm a ≫ lift (𝟙 C) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ u := by
    rw [lift_whiskerRight_assoc, Category.id_comp, comp_lift_assoc, Category.comp_id, comp_const]
  have key := isCartesianEdge_end hq hq' (s := SSet.yonedaEquiv.symm a ▷ Δ[1] ≫ u)
    (by rwa [Category.assoc])
    (fun i => by
      rw [lift_whiskerRight_assoc, const_comp]
      exact hu _)
    (by
      rw [side, yonedaEquiv_symm_comp_eq_app]
      exact h₀)
  rw [side, yonedaEquiv_symm_comp_eq_app] at key
  exact key

end IsRightAdjointableSquare

end InfinityCat
