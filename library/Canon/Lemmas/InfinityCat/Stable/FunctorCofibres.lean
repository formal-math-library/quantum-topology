import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.RestrictionInvertibleLift
import Canon.Lemmas.InfinityCat.Stable.CofibreExistence
import Canon.Lemmas.InfinityCat.Stable.SquareTransfer

/-!
# Cofibres in functor categories into stable categories

In a stable ∞-category every span with zero lower left corner extends to a pushout square.  So in
the ∞-category of maps from a simplicial set to a stable ∞-category a null square is a pushout
square exactly when it is one at every vertex, and cofibres exist.

## Main results

* `InfinityCat.exists_pushoutSquare_of_isZeroVertex`: pushouts of null spans.
* `InfinityCat.isPushoutSquare_iff_evalAt`: null pushout squares of maps are pointwise.
* `InfinityCat.exists_cofiber_ihom`: cofibres of maps.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {K C : SSet.{u}}

/-- A span extends to a square as soon as there is a terminal vertex. -/
theorem exists_squareSpan_extension [Quasicategory C] {t : C _⦋0⦌} (ht : IsHomTerminal C t)
    (q : (squareSpan : SSet.{u}) ⟶ C) :
    ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, squareSpan.ι ≫ z = q := by
  obtain ⟨G, hG, hGc⟩ := exists_spanAndCorner_desc (fst _ _ ≫ q) t
  obtain ⟨F, hF, -⟩ := IsFinalOver.exists_extension (π := stdSimplex.isTerminalObj₀.from C)
    spanAndCorner mem_spanAndCorner (ι₀ ≫ G) (stdSimplex.isTerminalObj₀.from _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (fun m b _ hb => by
      intro n σ τ _ hσ
      obtain ⟨h₁, h₂⟩ := not_or.1 fun e => hb (Or.inl e)
      obtain ⟨i, hi⟩ := not_forall.1 h₁
      obtain ⟨j, hj⟩ := not_forall.1 h₂
      have key : ∀ a a' : Fin 2, a ≠ 0 → a ≤ a' → a' = 1 := by decide
      have hval : (ι₀ ≫ G).app _ ⟨_, mem_spanAndCorner (((Δ[1] : SSet.{u}) ⊗ Δ[1]).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b)⟩ = t :=
        (hGc _ _ _ (not_mem_squareSpan_of_corner fun _ =>
          ⟨key _ _ hi ((stdSimplex.asOrderHom b.1).monotone (Fin.le_last i)),
            key _ _ hj ((stdSimplex.asOrderHom b.2).monotone (Fin.le_last j))⟩)).trans
          (SSet.const_app_vertex _ _)
      obtain ⟨l, hl⟩ := (isStronglyFinal_iff_isHomTerminal _).2 ht n σ (hσ.trans hval)
      exact ⟨l, hl, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
  refine ⟨F, ?_⟩
  have hι : squareSpan.{u}.ι = Subcomplex.homOfLE squareSpan_le_spanAndCorner ≫ spanAndCorner.ι :=
    rfl
  rw [hι, Category.assoc, hF, ← ι₀_comp_assoc, hG, ι₀_fst_assoc]

/-- **In a stable ∞-category a span with zero lower left corner extends to a pushout square.** -/
theorem exists_pushoutSquare_of_isZeroVertex (hC : IsStableCategory C)
    (q : (squareSpan : SSet.{u}) ⟶ C)
    (hq : IsZeroVertex C (q.app _ spanLowerVertex)) :
    ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, squareSpan.ι ≫ z = q ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  have := hC.quasicategory
  obtain ⟨c, hc⟩ := hC.exists_zero
  obtain ⟨w, rfl⟩ := exists_squareSpan_extension hc.2 q
  obtain ⟨z₀, htop, hz₀, hpo⟩ := exists_nullPushout hC ((unitSquareEdge 0 0 1 0).map w)
  obtain ⟨b, hb⟩ := exists_invertible_span (z := w) hq hz₀ htop
  obtain ⟨I⟩ := hb
  have : Mono squareSpan.{u}.ι := inferInstance
  obtain ⟨x, e, ⟨J⟩, he⟩ := (isIsofibration_pre squareSpan.{u}.ι (Y := C)).2.2.2
    (homVertexEquiv _ C z₀) (homVertexEquiv _ C (squareSpan.ι ≫ w))
    (I.inv.ofEq (b.tgt_eq.trans (pre_app_homVertexEquiv _ _).symm) b.src_eq)
    ⟨(Edge.InvStruct.invStructInv I).ofEq rfl⟩
  obtain ⟨z, rfl⟩ := (homVertexEquiv _ C).surjective x
  refine ⟨z, (homVertexEquiv _ C).injective ?_,
    isPushoutSquare_of_invertible J.inv ⟨(Edge.InvStruct.invStructInv J).ofEq rfl⟩ hpo⟩
  exact (pre_app_homVertexEquiv _ _).symm.trans ((Edge.tgt_eq (e.map _)).symm.trans
    ((congrArg (((ihom _).obj C).δ 0) he).trans (Edge.tgt_eq _)))

/-- Null spans in a stable ∞-category have colimit cocones. -/
theorem exists_isColimitCocone_of_isZeroVertex (hC : IsStableCategory C)
    (q : (squareSpan : SSet.{u}) ⟶ C)
    (hq : IsZeroVertex C (q.app _ spanLowerVertex)) :
    ∃ (c : (squareSpan : SSet.{u}) ⊗ Δ[1] ⟶ C) (y : C _⦋0⦌),
      ι₀ ≫ c = q ∧ IsColimitCocone c y := by
  have := hC.quasicategory
  obtain ⟨z, hz, hpo⟩ := exists_pushoutSquare_of_isZeroVertex hC q hq
  exact ⟨_, _, by rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_squareCollapse, Category.id_comp, hz],
    (isPushoutSquare_iff_squareSpan z).1 hpo⟩

/-- **A square of maps that is null at every vertex is a pushout square exactly when it is one at
every vertex.** -/
theorem isPushoutSquare_iff_evalAt [Quasicategory ((ihom K).obj C)] (hC : IsStableCategory C)
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom K).obj C)
    (hz : ∀ k, IsZeroVertex C ((SSet.evalAt C k).app _ (z.app _ (unitSquareVertex 0 1)))) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ↔
      ∀ k : K _⦋0⦌, IsPushoutSquare ((unitSquareTriangle 0 1).map (z ≫ SSet.evalAt C k))
        ((unitSquareTriangle 1 0).map (z ≫ SSet.evalAt C k)) := by
  have := hC.quasicategory
  simp only [isPushoutSquare_iff_squareSpan]
  refine ⟨fun h k => ?_, fun h => isColimitCocone_of_evalAt ?_ fun k => ?_⟩
  · simpa only [Category.assoc, comp_app, ConcreteCategory.comp_apply] using
      h.evalAt (fun l => exists_isColimitCocone_of_isZeroVertex hC _ (by
        simp only [Category.assoc, ι₀_comp_assoc, reassoc_of% ι₀_squareCollapse]
        exact hz l)) k
  · rw [ι₁_comp_assoc, ← Category.assoc ι₁, ι₁_squareCollapse, const_comp, comp_const]
  · simpa only [Category.assoc, comp_app, ConcreteCategory.comp_apply] using h k

/-- A map that is terminal at every vertex is terminal among the maps. -/
theorem isHomTerminal_of_evalAt [Quasicategory C] {v : ((ihom K).obj C) _⦋0⦌}
    (hv : ∀ k, IsHomTerminal C ((SSet.evalAt C k).app _ v)) :
    IsHomTerminal ((ihom K).obj C) v := by
  refine (isStronglyFinal_iff_isHomTerminal _).1 fun n σ hσ => ?_
  let A : (K ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
    (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).preimage (snd K Δ[n + 1])
  let e : (A : SSet.{u}) ⟶ K ⊗ (∂Δ[n + 1] : SSet.{u}) :=
    lift (A.ι ≫ fst _ _) (Subcomplex.lift (A.ι ≫ snd _ _) (by
      rintro d _ ⟨q, rfl⟩
      exact q.2))
  have hA : ∀ b : (K ⊗ Δ[n + 1] : SSet.{u}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => by
    change b.2 ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌)
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  obtain ⟨F, hF, -⟩ := IsFinalOver.exists_extension (π := stdSimplex.isTerminalObj₀.from C) A hA
    (e ≫ MonoidalClosed.uncurry σ) (stdSimplex.isTerminalObj₀.from _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) fun m b hb hbA => by
      intro p g τ _ hg
      have h₀ : (((K ⊗ Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b).2) =
          (boundaryVertex.{u} n (Fin.last (n + 1))).1 := by
        have hs : Function.Surjective (stdSimplex.asOrderHom b.2) := by
          by_contra h
          exact hbA h
        obtain ⟨l, hl⟩ := hs (Fin.last _)
        refine SSet.stdSimplex.ext _ _ fun i => le_antisymm (Fin.le_last _) ?_
        exact hl.ge.trans ((stdSimplex.asOrderHom b.2).monotone (Fin.le_last l))
      have hval : (e ≫ MonoidalClosed.uncurry σ).app _ ⟨_, hA ((K ⊗ Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b)⟩ =
          (SSet.evalAt C ((K ⊗ Δ[n + 1] : SSet.{u}).map
            (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b).1).app _ v := by
        rw [← hσ, ← ConcreteCategory.comp_apply, ← comp_app, comp_evalAt]
        exact congrArg ((MonoidalClosed.uncurry σ).app _)
          (Prod.ext (SSet.const_app_vertex _ (boundaryVertex.{u} n (Fin.last (n + 1)))).symm (Subtype.ext h₀))
      obtain ⟨l, hl⟩ := (isStronglyFinal_iff_isHomTerminal _).2 (hv _) p g (hg.trans hval)
      exact ⟨l, hl, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  refine ⟨MonoidalClosed.curry F, MonoidalClosed.uncurry_injective ?_⟩
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  ext d ⟨k, y⟩
  exact congrArg (fun φ : (A : SSet.{u}) ⟶ C => φ.app d ⟨(k, y.1), y.2⟩) hF

/-- **Cofibres of maps into a stable ∞-category exist and are computed vertex by vertex.** -/
theorem exists_cofiber_ihom [Quasicategory ((ihom K).obj C)] (hC : IsStableCategory C)
    {a b : ((ihom K).obj C) _⦋0⦌} (g : Edge a b) (v : ((ihom K).obj C) _⦋0⦌)
    (hv : ∀ k, IsZeroVertex C ((SSet.evalAt C k).app _ v)) :
    ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom K).obj C,
      z.app _ (unitSquareEdge 0 0 1 0).edge = g.edge ∧ z.app _ (unitSquareVertex 0 1) = v ∧
        IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  have := hC.quasicategory
  obtain ⟨e⟩ := ((isStronglyFinal_iff_isHomTerminal _).2
    (isHomTerminal_of_evalAt fun k => (hv k).2)).nonempty_edge a
  let q : (squareSpan : SSet.{u}) ⟶ (ihom K).obj C := squareSpanIsoHorn.hom ≫
    horn₂₀.isPushout.desc (SSet.yonedaEquiv.symm g.edge) (SSet.yonedaEquiv.symm e.edge) (by
      refine SSet.yonedaEquiv.injective ?_
      rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        g.src_eq, e.src_eq])
  have hqv : q.app _ spanLowerVertex = v := by
    refine (congrArg ((horn₂₀.isPushout.desc _ _ _).app _) spanToHorn_spanLowerVertex).trans ?_
    rw [← ConcreteCategory.comp_apply, ← comp_app, IsPushout.inr_desc, ← δ_zero_yonedaEquiv,
      Equiv.apply_symm_apply, e.tgt_eq]
  obtain ⟨h, x, h₀, hh, -⟩ := exists_isColimitCocone_evalAt q fun k =>
    exists_isColimitCocone_of_isZeroVertex hC (q ≫ SSet.evalAt C k) (by
      rw [comp_app, ConcreteCategory.comp_apply, hqv]
      exact hv k)
  obtain ⟨z, hz, -, hpo⟩ := exists_pushoutSquare hh
  rw [h₀] at hz
  refine ⟨z, ?_, ?_, hpo⟩
  · refine (congrArg (fun φ => φ.app _ spanUpperEdge) hz).trans
      ((congrArg ((horn₂₀.isPushout.desc _ _ _).app _) spanToHorn_spanUpperEdge).trans ?_)
    rw [← ConcreteCategory.comp_apply, ← comp_app, IsPushout.inl_desc]
    exact SSet.yonedaEquiv_symm_app_id g.edge
  · exact (congrArg (fun φ => φ.app _ spanLowerVertex) hz).trans hqv

end InfinityCat
