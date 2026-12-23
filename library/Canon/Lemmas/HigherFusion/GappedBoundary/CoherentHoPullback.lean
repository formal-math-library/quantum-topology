import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.HigherCat.KanEdge

/-!
# Coherent transformations into levelwise homotopy fibre products

Coherent transformations into the two sides of a levelwise homotopy fibre product, with images in
the base that lie in one path component, are the sides of one into the fibre product: an edge
between the images is a family of paths.

## Main results

* `HigherCat.coherentNat.exists_lift_hoPullbackFunctor`
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

noncomputable section

namespace HigherCat

variable {D : Type} [SmallCategory D] {S A B Z : D ⥤ SSet.{u}}

/-- The exchange that puts the interval of a cylinder in the place of the parameters. -/
def coherentNat.cylinderSwap (P Q : SSet.{u}) : Δ[1] ⊗ (P ⊗ Q ⊗ Δ[0]) ⟶ P ⊗ Q ⊗ Δ[1] :=
  lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _ ≫ fst _ _) (fst _ _))

/-- The cylinder restricted to an end is restriction of the interval to a vertex. -/
theorem coherentNat.incl_cylinderSwap (P Q : SSet.{u}) (i : Fin 2) :
    pathSpace.incl (P ⊗ Q ⊗ Δ[0]) i ≫ coherentNat.cylinderSwap P Q =
      P ◁ (Q ◁ SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) := by
  ext : 1
  · simp [pathSpace.incl, cylinderSwap]
  · ext : 1
    · simp [pathSpace.incl, cylinderSwap]
    · simp [pathSpace.incl, cylinderSwap, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
/-- Coherent transformations into the sides of a homotopy fibre product with homotopic images in
the base lift to the fibre product. -/
theorem coherentNat.exists_lift_hoPullbackFunctor (f : A ⟶ Z) (g : B ⟶ Z)
    (kZ : ∀ d, SSet.KanComplex (Z.obj d)) (a : coherentNat S A _⦋0⦌) (b : coherentNat S B _⦋0⦌)
    (h : SSet.π₀.mk ((coherentNat.postcomp S f).app (op ⦋0⦌) a) =
      SSet.π₀.mk ((coherentNat.postcomp S g).app (op ⦋0⦌) b)) :
    ∃ l : coherentNat S (hoPullbackFunctor f g) _⦋0⦌,
      (coherentNat.postcomp S (hoPullbackFunctor.fst f g)).app (op ⦋0⦌) l = a := by
  have := coherentNat.kanComplex_of_kanComplex (F := S) kZ
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  have h₀ : ∀ n σ, S.obj σ.left ◁ (Δ[n] ◁ SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫
      e.edge.1 n σ = a.1 n σ ≫ f.app σ.right := fun n σ => by
    rw [← SSet.stdSimplex.δ_one_eq_const]
    exact congrFun (congrFun (congrArg Subtype.val e.src_eq) n) σ
  have h₁ : ∀ n σ, S.obj σ.left ◁ (Δ[n] ◁ SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫
      e.edge.1 n σ = b.1 n σ ≫ g.app σ.right := fun n σ => by
    rw [← SSet.stdSimplex.δ_zero_eq_const]
    exact congrFun (congrFun (congrArg Subtype.val e.tgt_eq) n) σ
  let p : ∀ n (σ : ComposableArrows D n),
      S.obj σ.left ⊗ Δ[n] ⊗ Δ[0] ⟶ pathSpace (Z.obj σ.right) :=
    fun n σ => MonoidalClosed.curry (cylinderSwap _ _ ≫ e.edge.1 n σ)
  let φ : CoherentFamily S (hoPullbackFunctor f g) Δ[0] := fun n σ =>
    hoPullback.mk (a.1 n σ) (b.1 n σ) (p n σ)
      (by
        rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, ← Category.assoc,
          coherentNat.incl_cylinderSwap, h₀])
      (by
        rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, ← Category.assoc,
          coherentNat.incl_cylinderSwap, h₁])
  have hφ : φ.IsCoherent := fun k n θ σ => by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · dsimp only [φ, hoPullbackFunctor]
      simp only [Category.assoc, hoPullback.map_fst, hoPullback.mk_fst_assoc]
      exact (a.2 k n θ σ).trans (congrArg _ (hoPullback.mk_fst _ _ _ _ _).symm)
    · dsimp only [φ, hoPullbackFunctor]
      simp only [Category.assoc, hoPullback.map_snd, hoPullback.mk_snd_assoc]
      exact (b.2 k n θ σ).trans (congrArg _ (hoPullback.mk_snd _ _ _ _ _).symm)
    · dsimp only [φ, hoPullbackFunctor]
      simp only [Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc, p]
      rw [← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left]
      refine Eq.trans ?_ (congrArg _ (hoPullback.mk_path _ _ _ _ _).symm)
      refine Eq.trans ?_ (MonoidalClosed.curry_natural_left _ _)
      refine congrArg _ ?_
      have he := e.edge.2 k n θ σ
      have hl : Δ[1] ◁ (S.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) ▷ (Δ[k] ⊗ Δ[0])) ≫
          cylinderSwap _ _ = cylinderSwap _ _ ≫
            S.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) ▷ (Δ[k] ⊗ Δ[1]) := by
        ext : 1 <;> simp [cylinderSwap]
      have hr : Δ[1] ◁ (S.obj σ.left ◁ (SSet.stdSimplex.map θ ▷ Δ[0])) ≫ cylinderSwap _ _ =
          cylinderSwap _ _ ≫ S.obj σ.left ◁ (SSet.stdSimplex.map θ ▷ Δ[1]) := by
        ext : 1
        · simp [cylinderSwap]
        · ext : 1 <;> simp [cylinderSwap]
      refine Eq.trans ?_ (Eq.trans (congrArg (cylinderSwap _ _ ≫ ·) he) ?_)
      · exact (congrArg (Δ[1] ◁ _ ≫ ·) (Category.assoc _ _ _)).trans
          ((reassoc_of% hl) _)
      · exact ((reassoc_of% hr) _).symm
  exact ⟨⟨φ, hφ⟩, Subtype.ext (funext fun n => funext fun σ =>
    hoPullback.mk_fst (a.1 n σ) (b.1 n σ) (p n σ)
      (by rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, ← Category.assoc,
        coherentNat.incl_cylinderSwap, h₀])
      (by rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, ← Category.assoc,
        coherentNat.incl_cylinderSwap, h₁]))⟩

end HigherCat
