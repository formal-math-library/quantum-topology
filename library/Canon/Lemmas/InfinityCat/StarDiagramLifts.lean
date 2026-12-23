import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.Monadicity.FinalObjects
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.InfinityCat.SelfTensored
import Canon.Lemmas.InfinityCat.StarDiagram

/-!
# Points over the apex of a diagram of the shape of a product

Let a left fibration `W` over `B` be local along the discrete part of the diagram of legs
`π i : a ⟶ A i`.  Points over the `A i` come from a point over `a`.  Two such points with the same
ends are joined by an edge commuting with their edges over the legs, and a loop over the
degenerate edge of `a` that commutes with the edges over the legs is trivial.

## Main results

* `SSet.IsLocalAlong.exists_legs`: the point over the apex.
* `SSet.IsLocalAlong.exists_edge_comp_legs`: the comparison of two of them.
* `SSet.IsLocalAlong.homMk_eq_id_of_legs`: loops at one of them.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace InfinityCat

variable {T : Type u} {B : SSet.{u}}

/-- Any vertices form a map out of the nerve of the opposite of a discrete category. -/
theorem exists_hom_discreteOp (z : T → B _⦋0⦌) :
    ∃ f : (nerve (Discrete T)ᵒᵖ : SSet.{u}) ⟶ B,
      ∀ i, f.app (op ⦋0⦌) (nerveEquiv.symm (op (Discrete.mk i))) = z i := by
  refine ⟨{ app := fun d => ↾fun s => B.map (d.unop.const ⦋0⦌ 0).op
              (z ((s : ComposableArrows (Discrete T)ᵒᵖ d.unop.len).obj 0).unop.as)
            naturality := fun d d' g => ?_ }, fun i => ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun s => ?_
    let c : ComposableArrows (Discrete T)ᵒᵖ d.unop.len := s
    change B.map _ (z (c.obj (g.unop.toOrderHom 0)).unop.as) =
      B.map g (B.map _ (z (c.obj 0).unop.as))
    rw [← Functor.map_comp_apply,
      Discrete.eq_of_hom (c.map (homOfLE (Fin.zero_le (g.unop.toOrderHom 0)))).unop]
    exact congrArg (fun α => B.map α (z (c.obj 0).unop.as))
      (Quiver.Hom.unop_inj (by ext j; rfl))
  · change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (z i) = z i
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      Functor.map_id_apply]

/-- The simplex of arrows of a map out of a product with the interval. -/
abbrev arrowSimplex {m : ℕ} (φ : (Δ[1] : SSet.{u}) ⊗ Δ[m] ⟶ B) :
    ((ihom (Δ[1] : SSet.{u})).obj B) _⦋m⦌ :=
  SSet.yonedaEquiv (MonoidalClosed.curry φ)

/-- The faces of a simplex of arrows. -/
theorem δ_arrowSimplex {m : ℕ} (φ : (Δ[1] : SSet.{u}) ⊗ Δ[m + 1] ⟶ B) (i : Fin (m + 2)) :
    ((ihom (Δ[1] : SSet.{u})).obj B).δ i (arrowSimplex φ) =
      arrowSimplex ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ i ≫ φ) := by
  rw [arrowSimplex, arrowSimplex, MonoidalClosed.curry_natural_left,
    stdSimplex.yonedaEquiv_δ_comp]

/-- The ends of a simplex of arrows. -/
theorem arrowEnd_app_arrowSimplex {m : ℕ} (φ : (Δ[1] : SSet.{u}) ⊗ Δ[m] ⟶ B) (j : Fin 2) :
    (arrowEnd B j).app _ (arrowSimplex φ) =
      SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 _) ≫ φ) := by
  rw [arrowSimplex, ← SSet.yonedaEquiv_comp, curry_arrowEnd]

/-- The square of a triangle, with its side at the end `1` degenerate, at its two ends and at the
end of its leg. -/
theorem squareToTopTriangle_ends :
    (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ squareToTopTriangle =
        (stdSimplex.δ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[2])) ∧
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ squareToTopTriangle =
        (stdSimplex.δ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[2])) ∧
      ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (0 : Fin 2) ≫ squareToTopTriangle =
        snd _ _ ≫ stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)) ∧
      ((Δ[1] : SSet.{u}) ◁ stdSimplex.δ (1 : Fin 2) ≫ squareToTopTriangle =
        fst _ _ ≫ stdSimplex.δ 2) ∧
      (squareToTopTriangle ≫ stdSimplex.σ 0 = snd (Δ[1] : SSet.{u}) Δ[1]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s => ?_
    obtain ⟨⟨m⟩⟩ := m
    refine SSet.stdSimplex.ext _ _ fun l => ?_
    exact (by decide : ∀ b : Fin 2, (if b = 0 then (0 : Fin 2).castSucc else (2 : Fin 3)) =
      (1 : Fin 3).succAbove b) (stdSimplex.asOrderHom s l)
  · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s => ?_
    obtain ⟨⟨m⟩⟩ := m
    refine SSet.stdSimplex.ext _ _ fun l => ?_
    exact (by decide : ∀ b : Fin 2, (if b = 0 then (1 : Fin 2).castSucc else (2 : Fin 3)) =
      (0 : Fin 3).succAbove b) (stdSimplex.asOrderHom s l)
  · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s => ?_
    obtain ⟨⟨m⟩⟩ := m
    refine SSet.stdSimplex.ext _ _ fun l => ?_
    exact (by decide : ∀ (a : Fin 2) (c : Fin 1),
      (if (0 : Fin 2).succAbove c = 0 then a.castSucc else (2 : Fin 3)) =
        (0 : Fin 3).succAbove ((0 : Fin 2).succAbove c))
        (stdSimplex.asOrderHom s.1 l) (stdSimplex.asOrderHom s.2 l)
  · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s => ?_
    obtain ⟨⟨m⟩⟩ := m
    refine SSet.stdSimplex.ext _ _ fun l => ?_
    exact (by decide : ∀ (a : Fin 2) (c : Fin 1),
      (if (1 : Fin 2).succAbove c = 0 then a.castSucc else (2 : Fin 3)) =
        (2 : Fin 3).succAbove a)
        (stdSimplex.asOrderHom s.1 l) (stdSimplex.asOrderHom s.2 l)
  · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s => ?_
    obtain ⟨⟨m⟩⟩ := m
    refine SSet.stdSimplex.ext _ _ fun l => ?_
    exact (by decide : ∀ a b : Fin 2,
      (0 : Fin 2).predAbove (if b = 0 then a.castSucc else (2 : Fin 3)) = b)
        (stdSimplex.asOrderHom s.1 l) (stdSimplex.asOrderHom s.2 l)

end InfinityCat

namespace SSet

open InfinityCat

variable {T : Type u} {B : SSet.{u}} {W : Over B} {a : B _⦋0⦌} {A : T → B _⦋0⦌}
  {π : ∀ i, Edge a (A i)}

/-- The inclusion of the discrete part is a monomorphism. -/
theorem mono_starInclusion (F : (nerve (WithTerminal (Discrete T))ᵒᵖ : SSet.{u}) ⟶ B) :
    Mono (starInclusion F).left :=
  mono_nerveMap_of_injective _ fun _ _ hpq =>
    unop_injective (WithTerminal.of.inj (congrArg unop hpq))

/-- Restriction to the discrete part lifts against monomorphisms. -/
theorem IsLocalAlong.hasLiftingProperty_starInclusion (hW : leftFibrations W.hom)
    (h : IsLocalAlong (starInclusion (starDiagram π)) W) {P Q : SSet.{u}} (j : P ⟶ Q) [Mono j] :
    HasLiftingProperty j (LeftLocalization.restr (starInclusion (starDiagram π)) W) :=
  have := mono_starInclusion (starDiagram π)
  (isLocalAlong_iff_restricts _ hW).1 h j inferInstance

/-- **Points over the factors come from a point over the apex.** -/
theorem IsLocalAlong.exists_legs (hW : leftFibrations W.hom)
    (h : IsLocalAlong (starInclusion (starDiagram π)) W) {z : T → W.left _⦋0⦌}
    (hz : ∀ i, W.hom.app _ (z i) = A i) :
    ∃ (y : W.left _⦋0⦌) (e : ∀ i, Edge y (z i)), W.hom.app _ y = a ∧
      ∀ i, W.hom.app _ (e i).edge = (π i).edge := by
  let K : SSet.{u} := nerve (WithTerminal (Discrete T))ᵒᵖ
  let incl := nerveMap (WithTerminal.incl (C := Discrete T)).op
  obtain ⟨D₀, hD₀⟩ := exists_hom_discreteOp z
  have hD₀W : D₀ ≫ W.hom = incl ≫ starDiagram π := hom_ext_discreteOp fun i => by
    change W.hom.app _ (D₀.app _ _) = _
    rw [hD₀, hz]
    exact (starDiagram_of π i).symm
  let P₀ : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
  let u₀ : K ⊗ P₀ ⟶ W.left :=
    { app := fun _ => ↾fun x => x.2.2.elim
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun x => x.2.2.elim }
  obtain ⟨w, hw, -, hwv⟩ := LeftLocalization.exists_extension
    (h.hasLiftingProperty_starInclusion hW (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι) u₀
    (fst _ _ ≫ D₀)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2.2.elim)
    (by rw [Category.assoc, hD₀W]; rfl)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2.2.elim)
  let F : K ⟶ W.left := lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ w
  have hF : F ≫ W.hom = starDiagram π := by
    change (lift (𝟙 K) _ ≫ w) ≫ W.hom = _
    rw [Category.assoc]
    exact (congrArg (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ ·) hw).trans
      ((lift_fst_assoc _ _ _).trans (Category.id_comp _))
  have hFincl : incl ≫ F = D₀ := by
    have e : incl ≫ lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) =
        lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ (incl ▷ Δ[0]) :=
      CartesianMonoidalCategory.hom_ext _ _
        (by rw [Category.assoc, lift_fst, Category.comp_id, Category.assoc, whiskerRight_fst,
          lift_fst_assoc, Category.id_comp])
        (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [reassoc_of% e]
    exact (congrArg (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ ·) hwv).trans
      ((lift_fst_assoc _ _ _).trans (Category.id_comp _))
  let leg (i : T) := nerve.edgeMk (Quiver.Hom.op (WithTerminal.starTerminal.from
    (WithTerminal.incl.obj (Discrete.mk i) : WithTerminal (Discrete T))))
  refine ⟨F.app _ (nerveEquiv.symm (op WithTerminal.star)),
    fun i => ((leg i).map F).ofEq rfl ((ConcreteCategory.congr_hom (NatTrans.congr_app hFincl
      (op ⦋0⦌)) (nerveEquiv.symm (op (Discrete.mk i)))).trans (hD₀ i)), ?_, fun i => ?_⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋0⦌)) _).trans
      (starDiagram_star π)
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋1⦌)) _).trans
      (starDiagram_leg π i _)

variable [Quasicategory W.left]

/-- **Two points over the apex with the same ends** are joined by an edge over the degenerate edge
that commutes with their edges over the legs. -/
theorem IsLocalAlong.exists_edge_comp_legs (hW : leftFibrations W.hom)
    (h : IsLocalAlong (starInclusion (starDiagram π)) W) {y y' : W.left _⦋0⦌}
    (hy : W.hom.app _ y = a) (hy' : W.hom.app _ y' = a) {z : T → W.left _⦋0⦌}
    (e : ∀ i, Edge y (z i)) (e' : ∀ i, Edge y' (z i))
    (he : ∀ i, W.hom.app _ (e i).edge = (π i).edge)
    (he' : ∀ i, W.hom.app _ (e' i).edge = (π i).edge) :
    ∃ l : Edge y y', W.hom.app _ l.edge = B.σ 0 a ∧
      ∀ i, homMk l.toTruncated ≫ homMk (e' i).toTruncated = homMk (e i).toTruncated := by
  let K : SSet.{u} := nerve (WithTerminal (Discrete T))ᵒᵖ
  let incl := nerveMap (WithTerminal.incl (C := Discrete T)).op
  have hb := starDiagram_comp e W.hom π hy he
  have hb' := starDiagram_comp e' W.hom π hy' he'
  have hres : incl ≫ starDiagram e = incl ≫ starDiagram e' :=
    hom_ext_discreteOp fun i => (starDiagram_of e i).trans (starDiagram_of e' i).symm
  obtain ⟨f, hf⟩ := exists_hom_boundaryInterval (starDiagram e) (starDiagram e')
  obtain ⟨w, hw, hwf, hwv⟩ := LeftLocalization.exists_extension
    (h.hasLiftingProperty_starInclusion hW (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) f
    (fst _ _ ≫ incl ≫ starDiagram e)
    (by
      ext m x
      change W.hom.app m (f.app m x) = _
      rw [hf]
      split_ifs
      · exact congrArg (fun φ => φ.app m x.1) hb
      · exact congrArg (fun φ => φ.app m x.1) hb')
    (by rw [Category.assoc, Category.assoc, hb]; rfl)
    (by
      ext m x
      change f.app m (incl.app m x.1, x.2) = _
      refine (hf m _).trans ?_
      split_ifs
      · rfl
      · exact congrArg (fun φ => φ.app m x.1) hres.symm)
  let c (j : Fin 2) : K ⟶ (∂Δ[1] : SSet.{u}) := SSet.const ⟨stdSimplex.obj₀Equiv.symm j, by
    rw [boundary_obj_eq_univ 0 1 one_pos]
    exact Set.mem_univ _⟩
  have h₀ : ι₀ ≫ w = starDiagram e := by
    have e₀ : (ι₀ : K ⟶ K ⊗ Δ[1]) = lift (𝟙 K) (c 0) ≫ K ◁ ∂Δ[1].ι := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [c]
        rfl
    refine ((congrArg (· ≫ w) e₀).trans ((Category.assoc _ _ _).trans
      (congrArg (lift (𝟙 K) (c 0) ≫ ·) hwf))).trans ?_
    ext m x
    exact (hf m _).trans (if_pos rfl)
  have h₁ : ι₁ ≫ w = starDiagram e' := by
    have e₁ : (ι₁ : K ⟶ K ⊗ Δ[1]) = lift (𝟙 K) (c 1) ≫ K ◁ ∂Δ[1].ι := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [c]
        rfl
    refine ((congrArg (· ≫ w) e₁).trans ((Category.assoc _ _ _).trans
      (congrArg (lift (𝟙 K) (c 1) ≫ ·) hwf))).trans ?_
    ext m x
    exact (hf m _).trans (if_neg (show ¬(1 : Fin 2) = 0 by decide))
  let s : K _⦋0⦌ := nerveEquiv.symm (op WithTerminal.star)
  let l : Edge y y' := (MapEdge.component w h₀ h₁ s).ofEq (starDiagram_star e) (starDiagram_star e')
  refine ⟨l, ?_, fun i => ?_⟩
  · change W.hom.app _ (SSet.yonedaEquiv (lift (SSet.const s) (𝟙 Δ[1]) ≫ w)) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hw]
    exact (component_fst_comp (starDiagram π) s).trans
      (congrArg (B.σ 0) (starDiagram_star π))
  let v : K _⦋0⦌ := nerveEquiv.symm (op (WithTerminal.incl.obj (Discrete.mk i)))
  let leg : Edge s v := nerve.edgeMk (Quiver.Hom.op (WithTerminal.starTerminal.from
    (WithTerminal.incl.obj (Discrete.mk i) : WithTerminal (Discrete T))))
  have hv : (MapEdge.component w h₀ h₁ v).edge = (Edge.id (z i)).edge := by
    let d : (nerve (Discrete T)ᵒᵖ : SSet.{u}) _⦋0⦌ := nerveEquiv.symm (op (Discrete.mk i))
    have hd : incl.app (op ⦋0⦌) d = v := ComposableArrows.ext₀ rfl
    change SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ w) = _
    have e₂ : lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) =
        lift (SSet.const d) (𝟙 _) ≫ (incl ▷ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, Category.assoc, whiskerRight_fst, lift_fst_assoc, const_comp, hd]
      · rw [lift_snd, Category.assoc, whiskerRight_snd, lift_snd]
    refine ((congrArg (fun φ => SSet.yonedaEquiv (φ ≫ w)) e₂).trans
      (congrArg (fun φ => SSet.yonedaEquiv (lift (SSet.const d) (𝟙 _) ≫ φ)) hwv)).trans ?_
    exact (component_fst_comp (incl ≫ starDiagram e) d).trans
      (congrArg (W.left.σ 0) (starDiagram_of e i))
  refine (HoCat.square_congr (homMk_component_square w h₀ h₁ leg) (a' := l) (b' := e' i)
    (c' := e i) (d' := Edge.id (z i)) rfl (starDiagram_leg e' i _) (starDiagram_leg e i _)
    hv).trans ?_
  exact (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _)

/-- **A loop at a point over the apex is trivial** when it commutes with the edges over the
legs by triangles over degenerate triangles of the legs. -/
theorem IsLocalAlong.homMk_eq_id_of_legs (hW : leftFibrations W.hom)
    (h : IsLocalAlong (starInclusion (starDiagram π)) W) {y : W.left _⦋0⦌}
    (hy : W.hom.app _ y = a) {z : T → W.left _⦋0⦌} (e : ∀ i, Edge y (z i))
    (he : ∀ i, W.hom.app _ (e i).edge = (π i).edge) (r : Edge y y)
    (hr : W.hom.app _ r.edge = B.σ 0 a) (S : T → W.left _⦋2⦌)
    (S₂ : ∀ i, W.left.δ 2 (S i) = r.edge) (S₀ : ∀ i, W.left.δ 0 (S i) = (e i).edge)
    (S₁ : ∀ i, W.left.δ 1 (S i) = (e i).edge)
    (hS : ∀ i, W.hom.app _ (S i) = B.σ 0 (π i).edge) :
    homMk r.toTruncated = 𝟙 _ := by
  let K : SSet.{u} := nerve (WithTerminal (Discrete T))ᵒᵖ
  let incl := nerveMap (WithTerminal.incl (C := Discrete T)).op
  let F : K ⟶ W.left := starDiagram e
  have hF : F ≫ W.hom = starDiagram π := starDiagram_comp e W.hom π hy he
  obtain ⟨sq₀, sq₁, sqt, sqs, sqσ⟩ := squareToTopTriangle_ends.{u}
  let σr : (Δ[1] : SSet.{u}) ⊗ Δ[0] ⟶ W.left := fst _ _ ≫ SSet.yonedaEquiv.symm r.edge
  let φ (i : T) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ W.left :=
    squareToTopTriangle ≫ SSet.yonedaEquiv.symm (S i)
  let cz (i : T) : (Δ[1] : SSet.{u}) ⊗ Δ[0] ⟶ W.left :=
    snd _ _ ≫ SSet.yonedaEquiv.symm (z i)
  let E (i : T) : Edge (X := (ihom (Δ[1] : SSet.{u})).obj W.left) (arrowSimplex σr)
      (arrowSimplex (cz i)) := Edge.mk (arrowSimplex (φ i))
    ((δ_arrowSimplex _ 1).trans (congrArg arrowSimplex (by
      rw [reassoc_of% sqs, stdSimplex.δ_comp_yonedaEquiv_symm, S₂])))
    ((δ_arrowSimplex _ 0).trans (congrArg arrowSimplex (by
      rw [reassoc_of% sqt, stdSimplex.δ_comp_yonedaEquiv_symm,
        stdSimplex.δ_comp_yonedaEquiv_symm, S₀, (e i).tgt_eq])))
  let Φ : K ⟶ (ihom (Δ[1] : SSet.{u})).obj W.left := starDiagram E
  let H : K ⊗ Δ[1] ⟶ W.left := (β_ K Δ[1]).hom ≫ MonoidalClosed.uncurry Φ
  have hend : ∀ j : Fin 2, lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ H =
      Φ ≫ arrowEnd W.left j := fun j => by
    rw [← InfinityCat.lift_const_uncurry Φ j]
    change _ ≫ (β_ K Δ[1]).hom ≫ _ = _
    rw [← Category.assoc]
    refine congrArg (· ≫ MonoidalClosed.uncurry Φ) ?_
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hΦend : ∀ j : Fin 2, Φ ≫ arrowEnd W.left j = F := by
    intro j
    refine starDiagram_comp E _ e ?_ fun i => ?_
    · rw [arrowEnd_app_arrowSimplex, lift_fst_assoc, const_comp, yonedaEquiv_const]
      fin_cases j
      · exact (InfinityCat.yonedaEquiv_symm_app_zero _).trans r.src_eq
      · exact (InfinityCat.yonedaEquiv_symm_app_one _).trans r.tgt_eq
    · change (arrowEnd W.left j).app _ (arrowSimplex (φ i)) = _
      rw [arrowEnd_app_arrowSimplex]
      fin_cases j
      · refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ SSet.yonedaEquiv.symm (S i)) sq₀))).trans ?_
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, S₁]
      · refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ SSet.yonedaEquiv.symm (S i)) sq₁))).trans ?_
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, S₀]
  have H₀ : ι₀ ≫ H = F := (hend 0).trans (hΦend 0)
  have H₁ : ι₁ ≫ H = F := (hend 1).trans (hΦend 1)
  have hH : H ≫ W.hom = fst _ _ ≫ starDiagram π := by
    let c : B ⟶ (ihom (Δ[1] : SSet.{u})).obj B := MonoidalClosed.curry (snd _ _)
    have hc : ∀ {m : ℕ} (x : B _⦋m⦌), c.app _ x =
        arrowSimplex (snd _ _ ≫ SSet.yonedaEquiv.symm x) := fun x => by
      rw [arrowSimplex, show snd (Δ[1] : SSet.{u}) _ ≫ SSet.yonedaEquiv.symm x =
        (Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm x ≫ snd _ _ from (whiskerLeft_snd _ _).symm,
        MonoidalClosed.curry_natural_left, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have key : Φ ≫ (ihom (Δ[1] : SSet.{u})).map W.hom = starDiagram π ≫ c := by
      have hπc := starDiagram_comp π c (fun i => (π i).map c) rfl fun _ => rfl
      refine (starDiagram_comp E _ (fun i => (π i).map c) ?_ fun i => ?_).trans hπc.symm
      · rw [arrowSimplex, ← SSet.yonedaEquiv_comp, ← MonoidalClosed.curry_natural_right, hc]
        refine congrArg arrowSimplex ?_
        change (fst _ _ ≫ SSet.yonedaEquiv.symm r.edge) ≫ W.hom = _
        rw [Category.assoc, SSet.yonedaEquiv_symm_comp, hr,
          ← stdSimplex.σ_comp_yonedaEquiv_symm]
        refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
        exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · change ((ihom (Δ[1] : SSet.{u})).map W.hom).app _ (arrowSimplex (φ i)) = c.app _ _
        refine Eq.trans ?_ (hc (π i).edge).symm
        rw [arrowSimplex, ← SSet.yonedaEquiv_comp, ← MonoidalClosed.curry_natural_right]
        refine congrArg arrowSimplex ?_
        change (squareToTopTriangle ≫ SSet.yonedaEquiv.symm (S i)) ≫ W.hom = _
        rw [Category.assoc, SSet.yonedaEquiv_symm_comp, hS, ← stdSimplex.σ_comp_yonedaEquiv_symm,
          reassoc_of% sqσ]
    simp only [H, Category.assoc]
    rw [← MonoidalClosed.uncurry_natural_right, key, MonoidalClosed.uncurry_natural_left]
    simp [c]
    rfl
  have hHincl : (incl ▷ Δ[1]) ≫ H = fst _ _ ≫ incl ≫ F := by
    let c' : W.left ⟶ (ihom (Δ[1] : SSet.{u})).obj W.left := MonoidalClosed.curry (snd _ _)
    have key : incl ≫ Φ = (incl ≫ F) ≫ c' := hom_ext_discreteOp fun i => by
      refine (starDiagram_of E i).trans ?_
      refine Eq.trans ?_ (congrArg (c'.app _) (starDiagram_of e i).symm)
      rw [arrowSimplex, ← Equiv.apply_symm_apply SSet.yonedaEquiv (z i), ← SSet.yonedaEquiv_comp,
        ← MonoidalClosed.curry_natural_left, whiskerLeft_snd]
    have hβ : (incl ▷ Δ[1]) ≫ (β_ K Δ[1]).hom =
        (β_ _ Δ[1]).hom ≫ ((Δ[1] : SSet.{u}) ◁ incl) :=
      BraidedCategory.braiding_naturality_left incl Δ[1]
    simp only [H, reassoc_of% hβ]
    rw [← MonoidalClosed.uncurry_natural_left, key, MonoidalClosed.uncurry_natural_left]
    simp [c']
  let M := mapOver (starDiagram π) W.hom
  let const₁ : M _⦋1⦌ := ⟨fst _ _ ≫ F, by rw [Category.assoc, hF]⟩
  let eH : M _⦋1⦌ := ⟨H, hH⟩
  let v₀ : M _⦋0⦌ := ⟨fst _ _ ≫ F, by rw [Category.assoc, hF]⟩
  have hδc : ∀ i, M.δ i const₁ = v₀ := fun i => Subtype.ext (whiskerLeft_fst_assoc _ _ _)
  have hδH : ∀ i, M.δ i eH = v₀ := fun i => Subtype.ext (by
    change (K ◁ stdSimplex.δ i) ≫ H = fst K Δ[0] ≫ F
    have e₁ : (K ◁ stdSimplex.δ i : K ⊗ Δ[0] ⟶ K ⊗ Δ[1]) = fst _ _ ≫
        lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm (i.succAbove 0))) := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      ext m x
      refine SSet.stdSimplex.ext _ _ fun l => ?_
      exact congrArg i.succAbove (Subsingleton.elim (α := Fin 1) _ _)
    rw [e₁, Category.assoc, hend, hΦend])
  obtain ⟨top, htop⟩ := boundary.exists_desc (X := M) (n := 0)
    ![SSet.yonedaEquiv.symm const₁, SSet.yonedaEquiv.symm const₁, SSet.yonedaEquiv.symm eH] (by
      intro j k _
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
      fin_cases j <;> fin_cases k <;> simp [hδc, hδH])
  let bot : Δ[2] ⟶ mapOver (incl ≫ starDiagram π) W.hom :=
    SSet.yonedaEquiv.symm ⟨fst _ _ ≫ incl ≫ F,
      by rw [Category.assoc, Category.assoc, hF]⟩
  have sq : CommSq top ∂Δ[2].ι
      (LeftLocalization.restr (starInclusion (starDiagram π)) W) bot := ⟨by
    refine boundary.hom_ext fun i => SSet.yonedaEquiv.injective ?_
    rw [← Category.assoc, htop, SSet.yonedaEquiv_comp, boundary.ι_ι_assoc,
      stdSimplex.yonedaEquiv_δ_comp]
    have hv : SSet.yonedaEquiv (![SSet.yonedaEquiv.symm const₁, SSet.yonedaEquiv.symm const₁,
        SSet.yonedaEquiv.symm eH] i) = ![const₁, const₁, eH] i := by
      fin_cases i <;> exact Equiv.apply_symm_apply _ _
    rw [hv]
    erw [Equiv.apply_symm_apply]
    have hc : (incl ▷ Δ[1]) ≫ fst K Δ[1] ≫ F = fst _ _ ≫ incl ≫ F :=
      whiskerRight_fst_assoc _ _ _
    refine Subtype.ext ?_
    change _ = ((nerve (Discrete T)ᵒᵖ : SSet.{u}) ◁ stdSimplex.δ i) ≫ fst _ _ ≫ incl ≫ F
    rw [whiskerLeft_fst_assoc]
    fin_cases i
    · exact hc
    · exact hc
    · exact hHincl⟩
  have := h.hasLiftingProperty_starInclusion hW (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).ι
  let g : M _⦋2⦌ := SSet.yonedaEquiv sq.lift
  have hg : ∀ i : Fin 3, M.δ i g = ![const₁, const₁, eH] i := fun i => by
    change M.δ i (SSet.yonedaEquiv sq.lift) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, sq.fac_left, htop]
    fin_cases i <;> exact Equiv.apply_symm_apply _ _
  let s : K _⦋0⦌ := nerveEquiv.symm (op WithTerminal.star)
  let t : W.left _⦋2⦌ := SSet.yonedaEquiv (lift (SSet.const s) (𝟙 Δ[2]) ≫ g.1)
  have hface : ∀ i, W.left.δ i t =
      SSet.yonedaEquiv (lift (SSet.const s) (𝟙 Δ[1]) ≫ (![const₁, const₁, eH] i).1) := fun i => by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← hg i]
    refine congrArg SSet.yonedaEquiv ?_
    change _ = lift (SSet.const s) (𝟙 Δ[1]) ≫ (K ◁ stdSimplex.δ i) ≫ g.1
    rw [← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ g.1) ?_
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hid : SSet.yonedaEquiv (lift (SSet.const s) (𝟙 Δ[1]) ≫ fst K Δ[1] ≫ F) =
      (Edge.id y).edge :=
    (component_fst_comp F s).trans (congrArg (W.left.σ 0) (starDiagram_star e))
  have hrH : SSet.yonedaEquiv (lift (SSet.const s) (𝟙 Δ[1]) ≫ H) = r.edge := by
    have e₁ : lift (SSet.const s) (𝟙 (Δ[1] : SSet.{u})) ≫ (β_ K Δ[1]).hom =
        lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
          ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm s) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [show SSet.yonedaEquiv.symm s = SSet.const s from SSet.yonedaEquiv.injective
          ((Equiv.apply_symm_apply _ _).trans (yonedaEquiv_const s).symm)]
    have e₂ : SSet.yonedaEquiv.symm s ≫ Φ = MonoidalClosed.curry σr := by
      rw [SSet.yonedaEquiv_symm_comp, show Φ.app _ s = _ from starDiagram_star E,
        arrowSimplex, Equiv.symm_apply_apply]
    simp only [H, reassoc_of% e₁]
    rw [← MonoidalClosed.uncurry_natural_left, e₂, MonoidalClosed.uncurry_curry, lift_fst_assoc,
      Category.id_comp, Equiv.apply_symm_apply]
  have key := (TwoCells.nonempty_compStruct_iff r (Edge.id y) (Edge.id y)).1
    ⟨Edge.CompStruct.mk t ((hface 2).trans hrH) ((hface 0).trans hid) ((hface 1).trans hid)⟩
  exact (((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
    (Category.comp_id _)).symm.trans key).trans (Truncated.HomotopyCategory.homMk_id _)

end SSet

end
