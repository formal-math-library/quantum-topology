import Canon.Lemmas.InfinityCat.CompactObjects.SquareTriangles
import Canon.Lemmas.InfinityCat.InitialOverEdge
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.Stable.ConeTransfer
import Canon.Lemmas.InfinityCat.Stable.SquareColimit
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.SSet.NerveSquare

/-!
# Transfer and existence of pushout squares

Pushout squares are stable under invertible edges of squares, and in a stable ∞-category every
edge is the upper edge of a pushout square with zero lower left corner.  Squares with the same
upper edge and zero lower left corners have equivalent spans.

## Main results

* `InfinityCat.isPushoutSquare_of_invertible`: invariance of pushout squares.
* `InfinityCat.exists_square_map`: a square from two triangles with the same diagonal.
* `InfinityCat.exists_nullPushout`: cofibres as squares.
* `InfinityCat.exists_invertible_span`: comparison of spans.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}}

/-- The cocone on the span of each square, as a map to the cones. -/
theorem exists_squareCones (C : SSet.{u}) :
    ∃ Θ : (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C ⟶
        relativeCones (terminal.from C) (squareSpan : SSet.{u}),
      ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
        relativeCones.coneAt (Θ.app _ (homVertexEquiv _ C z)) =
            squareSpan.ι ▷ Δ[1] ≫ squareCollapse ≫ z ∧
          relativeCones.apexAt (Θ.app _ (homVertexEquiv _ C z)) =
            z.app _ (unitSquareVertex 1 1) := by
  let T := (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C
  let r : ((squareSpan : SSet.{u}) ⊗ T) ⊗ Δ[1] ⟶ ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ T :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ squareSpan.ι ▷ Δ[1] ≫ squareCollapse)
      (fst _ _ ≫ snd _ _)
  obtain ⟨Θ, hΘ, hΘe⟩ := relativeCones.exists_hom (p := terminal.from C) (T := T)
    (L := (squareSpan : SSet.{u})) (r ≫ (ihom.ev _).app C)
    (SSet.evalAt C (unitSquareVertex 1 1))
    (by
      rw [SSet.evalAt, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ (ihom.ev _).app C) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, comp_const]
        refine Eq.trans ?_ ((congrArg ((fst (squareSpan : SSet.{u}) T ≫ squareSpan.ι) ≫ ·)
          ι₁_squareCollapse).trans (comp_const _ _))
        ext d x <;> rfl
      · ext d x
        rfl)
    (terminal.hom_ext _ _)
  refine ⟨Θ, fun z => ⟨?_, ?_⟩⟩
  · rw [relativeCones.coneAt_app, hΘ]
    ext d ⟨k, t⟩
    exact congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app d
      (squareCollapse.app d (k.1, t))) ((homVertexEquiv _ C).symm_apply_apply z)
  · exact (congrArg (fun φ => φ.app _ (homVertexEquiv _ C z)) hΘe).trans
      ((congrArg ((SSet.evalAt C _).app _) rfl).trans (evalAt_app_diagramVertex z _))

/-- **Pushout squares are stable under invertible edges of squares.** -/
theorem isPushoutSquare_of_invertible [Quasicategory C] {z z' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (e : Edge (homVertexEquiv _ C z) (homVertexEquiv _ C z'))
    (he : ((ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj C).IsInvertibleEdge e.edge)
    (h : IsPushoutSquare ((unitSquareTriangle 0 1).map z') ((unitSquareTriangle 1 0).map z')) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  obtain ⟨Θ, hΘ⟩ := exists_squareCones C
  rw [isPushoutSquare_iff_squareSpan, ← (hΘ z).1, ← (hΘ z).2, ← (e.map Θ).src_eq]
  rw [isPushoutSquare_iff_squareSpan, ← (hΘ z').1, ← (hΘ z').2, ← (e.map Θ).tgt_eq] at h
  obtain ⟨I⟩ := he
  exact relativeCones.isColimitCocone_of_invertible (e.map Θ).edge ⟨(I.map Θ).ofEq rfl⟩ h

/-- Two triangles with the same diagonal are the triangles of a square. -/
theorem exists_square_map {x'' x y'' y : C _⦋0⦌} {f'' : Edge x'' y''} {g : Edge y'' y}
    {g'' : Edge x'' x} {f : Edge x y} {h : Edge x'' y} (τ₁ : Edge.CompStruct f'' g h)
    (τ₂ : Edge.CompStruct g'' f h) :
    ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      z.app _ (unitSquareTriangle 0 1).simplex = τ₁.simplex ∧
        z.app _ (unitSquareTriangle 1 0).simplex = τ₂.simplex := by
  obtain ⟨Q, hl, hu⟩ := exists_square (T := Δ[0]) (snd _ _ ≫ SSet.yonedaEquiv.symm τ₂.simplex)
    (snd _ _ ≫ SSet.yonedaEquiv.symm τ₁.simplex) (by
      rw [whiskerLeft_snd_assoc, whiskerLeft_snd_assoc]
      refine congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv.injective ?_)
      rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        τ₁.d₁, τ₂.d₁])
  let p : (Δ[0] : SSet.{u}) _⦋2⦌ := (Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op
    (stdSimplex.obj₀Equiv.symm 0)
  refine ⟨lift (lift (SSet.stdSimplex.isTerminalObj₀.from _) (fst _ _)) (snd _ _) ≫ Q, ?_, ?_⟩
  · refine Eq.trans ?_ ((congrArg (fun φ : Δ[0] ⊗ Δ[2] ⟶ C =>
      φ.app _ (p, SSet.yonedaEquiv (𝟙 _))) hu).trans (SSet.yonedaEquiv_symm_app_id τ₁.simplex))
    refine congrArg (Q.app (op ⦋2⦌)) (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
      refine SSet.stdSimplex.ext _ _ fun l => ?_ <;>
      first
        | (exact Subsingleton.elim (α := Fin 1) _ _)
        | (fin_cases l <;> rfl)
  · refine Eq.trans ?_ ((congrArg (fun φ : Δ[0] ⊗ Δ[2] ⟶ C =>
      φ.app _ (p, SSet.yonedaEquiv (𝟙 _))) hl).trans (SSet.yonedaEquiv_symm_app_id τ₂.simplex))
    refine congrArg (Q.app (op ⦋2⦌)) (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
      refine SSet.stdSimplex.ext _ _ fun l => ?_ <;>
      first
        | (exact Subsingleton.elim (α := Fin 1) _ _)
        | (fin_cases l <;> rfl)

/-- Every edge of a stable ∞-category is the upper edge of a pushout square with zero lower left
corner. -/
theorem exists_nullPushout (hC : IsStableCategory C) {x'' x : C _⦋0⦌} (g : Edge x'' x) :
    ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      z.app _ (unitSquareEdge 0 0 1 0).edge = g.edge ∧
        IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) ∧
        IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  obtain ⟨y'', y, f'', g', f, h, τ₁, τ₂, hy, hpo⟩ := hC.exists_cofiber g
  obtain ⟨z, h₁, h₂⟩ := exists_square_map τ₁ τ₂
  obtain ⟨-, hv, hiff⟩ := NerveSquare.isPushoutSquare_congr
    (τ₁ := (unitSquareTriangle 0 1).map z) (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂
  refine ⟨z, ?_, ?_, hiff.2 hpo⟩
  · rw [← τ₂.d₂, ← h₂]
    exact ((unitSquareTriangle 1 0).map z).d₂.symm
  · exact hv.symm ▸ hy

variable [Quasicategory C]

/-- Squares with the same upper edge and zero lower left corners have equivalent spans. -/
theorem exists_invertible_span {z z₀ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hz : IsZeroVertex C (z.app _ (unitSquareVertex 0 1)))
    (hz₀ : IsZeroVertex C (z₀.app _ (unitSquareVertex 0 1)))
    (htop : z₀.app _ (unitSquareEdge 0 0 1 0).edge = z.app _ (unitSquareEdge 0 0 1 0).edge) :
    ∃ b : Edge (homVertexEquiv _ C (squareSpan.ι ≫ z)) (homVertexEquiv _ C (squareSpan.ι ≫ z₀)),
      ((ihom (squareSpan : SSet.{u})).obj C).IsInvertibleEdge b.edge := by
  let S : (squareSpan : SSet.{u}).Subcomplex :=
    { obj := fun d => {x | ∀ l, SSet.stdSimplex.asOrderHom x.1.2 l = 0}
      map := fun φ _ hx l => hx (φ.unop.toOrderHom l) }
  have hS : S.ι ≫ squareSpan.ι ≫ z₀ = S.ι ≫ squareSpan.ι ≫ z := by
    ext d ⟨⟨⟨a, c⟩, hm⟩, hc⟩
    have e : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).map (stdSimplex.objEquiv a).op
        (unitSquareEdge 0 0 1 0).edge = (a, c) :=
      Prod.ext (SSet.stdSimplex.ext _ _ fun l => (by decide : ∀ i : Fin 2, ![0, 1] i = i) _)
        (SSet.stdSimplex.ext _ _ fun l => Eq.trans
          ((by decide : ∀ i : Fin 2, ![0, 0] i = (0 : Fin 2)) _) (hc l).symm)
    change z₀.app d (a, c) = z.app d (a, c)
    rw [← e]
    exact (NatTrans.naturality_apply z₀ _ _).trans
      ((congrArg (C.map _) htop).trans (NatTrans.naturality_apply z _ _).symm)
  obtain ⟨f, hf₀, hf₁, hfS⟩ := exists_glueEnds S (fst _ _ ≫ S.ι ≫ squareSpan.ι ≫ z)
    (squareSpan.ι ≫ z) (squareSpan.ι ≫ z₀) (by rw [ι₀_fst_assoc]) (by rw [ι₁_fst_assoc, hS])
  have hA : ∀ y : ((squareSpan : SSet.{u}) ⊗ Δ[1]) _⦋0⦌,
      y ∈ (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj (op ⦋0⦌) := fun y =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))
  obtain ⟨W, hW, -⟩ := IsFinalOver.exists_extension (π := SSet.stdSimplex.isTerminalObj₀.from C)
    _ hA f (SSet.stdSimplex.isTerminalObj₀.from _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (fun m y _ hy => by
      intro n σ τ _ hσ
      obtain ⟨hyE, hyS⟩ := not_or.1 fun e => hy ((Subcomplex.mem_unionProd_iff _ _ y).2 e)
      obtain ⟨i, hi⟩ := not_forall.1 hyS
      obtain ⟨j, hj⟩ := not_not.1 hyE 1
      have key : ∀ a a' : Fin 2, a ≠ 0 → a ≤ a' → a' = 1 := by decide
      have h₂ := key _ _ hi ((SSet.stdSimplex.asOrderHom y.1.1.2).monotone (Fin.le_last i))
      have h₁ : SSet.stdSimplex.asOrderHom y.1.1.1 (Fin.last (m + 1)) = 0 :=
        y.1.2.elim (fun h => h _) fun h => absurd (h i) hi
      have ht : SSet.stdSimplex.asOrderHom y.2 (Fin.last (m + 1)) = 1 :=
        le_antisymm (Fin.le_last _)
          (hj.ge.trans ((SSet.stdSimplex.asOrderHom y.2).monotone (Fin.le_last j)))
      have hval : f.app _ ⟨_, hA (((squareSpan : SSet.{u}) ⊗ Δ[1]).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op y)⟩ =
            z₀.app _ (unitSquareVertex 0 1) := by
        refine (hf₁ _ _ (SSet.stdSimplex.ext _ _ fun _ => ht)).trans ?_
        exact congrArg (z₀.app (op ⦋0⦌)) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => h₁)
          (SSet.stdSimplex.ext _ _ fun _ => h₂))
      obtain ⟨F, hF⟩ := (isStronglyFinal_iff_isHomTerminal _).2 hz₀.2 n σ (hσ.trans hval)
      exact ⟨F, hF, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
  have hend : ∀ (i : Fin 2) d (p : (squareSpan : SSet.{u}).obj d),
      ((p, endSimplex d i) : ((squareSpan : SSet.{u}) ⊗ Δ[1]).obj d) ∈
        (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d := fun i d p =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  have hW₀ : ι₀ ≫ W = squareSpan.ι ≫ z := by
    ext d p
    exact (congrArg (fun φ => φ.app d ⟨_, hend 0 d p⟩) hW).trans (hf₀ d _ rfl)
  have hW₁ : ι₁ ≫ W = squareSpan.ι ≫ z₀ := by
    ext d p
    exact (congrArg (fun φ => φ.app d ⟨_, hend 1 d p⟩) hW).trans (hf₁ d _ rfl)
  let b : Edge (homVertexEquiv _ C (squareSpan.ι ≫ z)) (homVertexEquiv _ C (squareSpan.ι ≫ z₀)) :=
    Edge.mk (SSet.yonedaEquiv (MonoidalClosed.curry W))
      (by
        rw [δ_one_yonedaEquiv, ← (homVertexEquiv _ C).symm.injective.eq_iff,
          homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry,
          Equiv.symm_apply_apply]
        exact hW₀)
      (by
        rw [δ_zero_yonedaEquiv, ← (homVertexEquiv _ C).symm.injective.eq_iff,
          homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry,
          Equiv.symm_apply_apply]
        exact hW₁)
  refine ⟨b, isInvertibleEdge_curry_of_components W fun k => ?_⟩
  by_cases hk : k ∈ S.obj (op ⦋0⦌)
  · have e : lift (const k) (𝟙 Δ[1]) ≫ W = const (z.app _ k.1) := by
      ext d t
      let q : (squareSpan : SSet.{u}).obj d :=
        (squareSpan : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op k
      have hq : q ∈ S.obj d := fun _ => hk 0
      have hm : ((q, t) : ((squareSpan : SSet.{u}) ⊗ Δ[1]).obj d) ∈
          (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d :=
        (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hq)
      exact (congrArg (fun φ => φ.app d ⟨(q, t), hm⟩) hW).trans
        ((hfS d ⟨(q, t), hm⟩ hq).trans (NatTrans.naturality_apply (squareSpan.ι ≫ z) _ k))
    rw [e]
    exact isInvertibleEdge_map_const _
  · let E := edgeOfHom (lift (const k) (𝟙 (Δ[1] : SSet.{u})) ≫ W)
    have hk₂ : k.1 = unitSquareVertex 0 1 := by
      obtain ⟨i, hi⟩ := not_forall.1 hk
      obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      have h₁ : SSet.stdSimplex.asOrderHom k.1.1 0 = 0 :=
        k.2.elim (fun h => h 0) fun h => absurd (h 0) hi
      refine Prod.ext ?_ ?_ <;> refine SSet.stdSimplex.ext _ _ fun l => ?_ <;>
        obtain rfl := Subsingleton.elim (α := Fin 1) l 0
      · exact h₁
      · exact (by decide : ∀ a : Fin 2, a ≠ 0 → a = 1) _ hi
    have hs : ∀ (i : Fin 2) (g : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C), ι₀ ≫ W = squareSpan.ι ≫ g ∧ i = 0 ∨
        ι₁ ≫ W = squareSpan.ι ≫ g ∧ i = 1 →
          (lift (const k) (𝟙 (Δ[1] : SSet.{u})) ≫ W).app _ (stdSimplex.obj₀Equiv.symm i) =
            g.app _ (unitSquareVertex 0 1) := by
      intro i g h
      rw [← hk₂]
      have e : (lift (const k) (𝟙 (Δ[1] : SSet.{u})) ≫ W).app _ (stdSimplex.obj₀Equiv.symm i) =
          W.app _ (k, stdSimplex.obj₀Equiv.symm i) :=
        congrArg (W.app _) (Prod.ext (const_app_vertex k (stdSimplex.obj₀Equiv.symm i)) rfl)
      rw [e]
      rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · exact Eq.trans (congrArg (W.app _) (Prod.ext rfl
          (const_app_vertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) k).symm))
          (congrArg (fun φ => φ.app (op ⦋0⦌) k) h)
      · exact Eq.trans (congrArg (W.app _) (Prod.ext rfl
          (const_app_vertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) k).symm))
          (congrArg (fun φ => φ.app (op ⦋0⦌) k) h)
    obtain ⟨I⟩ := (IsStronglyInitial.isInvertibleEdge
      (by rw [hs 0 z (Or.inl ⟨hW₀, rfl⟩)]; exact isStronglyInitial_of_isHomInitial hz.1)
      (by rw [hs 1 z₀ (Or.inr ⟨hW₁, rfl⟩)]; exact isStronglyInitial_of_isHomInitial hz₀.1)
      E).nonempty_invStruct
    exact ⟨I.ofEq rfl⟩

end InfinityCat
