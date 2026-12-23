import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFaces
import Canon.Lemmas.InfinityCat.RelativeNerveCartesian

/-!
# Squares in a relative nerve

A triangle of a relative nerve is given by three edges and a triangle of their pushed values.  So
a terminal arrow that stays terminal along a commutative square of the index category gives a
square of the relative nerve with Cartesian vertical and coCartesian horizontal edges.

## Main results

* `InfinityCat.Monadicity.nonempty_compStruct_of_pushedEdge`: triangles.
* `InfinityCat.Monadicity.exists_exchangeSquare`: squares.
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat.Monadicity

open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}

/-- The morphism to the last object at a top simplex is an identity. -/
theorem toLast_topSimplex {n : ℕ} (b : stdSimplex.obj ⦋n⦌ ⟶ nerve I) :
    toLast b (topSimplex ⦋n⦌) = 𝟙 _ :=
  (toLast_eq_eqToHom b (topSimplex ⦋n⦌) rfl rfl).trans (eqToHom_refl _ rfl)

/-- The pushed edge is the last value. -/
theorem pushedEdge_eq_lastValue {X Y : I} (f : X ⟶ Y) (e : (relativeNerve F) _⦋1⦌)
    (he : (Export.relativeNerve.proj F).app _ e = homEdge f)
    (h : (show RelativeNerveSimplex F ⦋1⦌ from e).chain.obj (Fin.last 1) = Y) :
    pushedEdge f e he = lastValue (show RelativeNerveSimplex F ⦋1⦌ from e) h := by
  refine (pushLast_app (SSet.yonedaEquiv.symm (homEdge f)) (𝟙 Δ[1]) (SSet.yonedaEquiv.symm e)
    (by rw [SSet.yonedaEquiv_symm_comp, he, Category.id_comp]) ⦋1⦌ (topSimplex ⦋1⦌)).trans ?_
  change (F.map (toLast _ (topSimplex ⦋1⦌))).app _ _ = _
  rw [toLast_topSimplex]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id _) _) _).trans ?_
  exact lastValue_congr (show simplexAt (SSet.yonedaEquiv.symm e) (topSimplex ⦋1⦌) = _ from
    SSet.yonedaEquiv.apply_symm_apply e) _ h

/-- An edge whose pushed value is degenerate is coCartesian. -/
theorem isCoCartesianEdge_of_pushedEdge (hF : ∀ i, Quasicategory (F.obj i)) {X Y : I} (f : X ⟶ Y)
    (e : (relativeNerve F) _⦋1⦌) (he : (Export.relativeNerve.proj F).app _ e = homEdge f)
    {y : (F.obj Y) _⦋0⦌} (h : pushedEdge f e he = (F.obj Y).σ 0 y) :
    IsCoCartesianEdge (Export.relativeNerve.proj F) e := by
  have hY : (show RelativeNerveSimplex F ⦋1⦌ from e).chain.obj (Fin.last 1) = Y :=
    congrArg (fun c : ComposableArrows I 1 => c.obj (Fin.last 1)) he
  have := hF Y
  refine isCoCartesianEdge_proj hF e (isInvertibleEdge_lastValue_congr hY rfl ?_)
  rw [← pushedEdge_eq_lastValue f e he hY, h]
  exact ⟨(Edge.InvStruct.invStructId y).ofEq rfl⟩

variable {X Y Z : I} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}

/-- **Triangles from triangles of pushed values.** -/
theorem nonempty_compStruct_of_pushedEdge (w : f ≫ g = h) {a b c : (relativeNerve F) _⦋0⦌}
    (e₂ : Edge a b) (e₀ : Edge b c) (e₁ : Edge a c)
    (he₂ : (Export.relativeNerve.proj F).app _ e₂.edge = homEdge f)
    (he₀ : (Export.relativeNerve.proj F).app _ e₀.edge = homEdge g)
    (he₁ : (Export.relativeNerve.proj F).app _ e₁.edge = homEdge h) (τ : (F.obj Z) _⦋2⦌)
    (hτ₂ : (F.obj Z).δ 2 τ = (F.map g).app _ (pushedEdge f e₂.edge he₂))
    (hτ₀ : (F.obj Z).δ 0 τ = pushedEdge g e₀.edge he₀)
    (hτ₁ : (F.obj Z).δ 1 τ = pushedEdge h e₁.edge he₁) :
    Nonempty (Edge.CompStruct e₂ e₀ e₁) := by
  subst w
  let t : (nerve I) _⦋2⦌ := ComposableArrows.mk₂ f g
  let β : (Δ[2] : SSet.{u}) ⟶ nerve I := SSet.yonedaEquiv.symm t
  obtain ⟨σ, hσ⟩ := boundary.exists_desc (X := relativeNerve F) (n := 0)
    ![SSet.yonedaEquiv.symm e₀.edge, SSet.yonedaEquiv.symm e₁.edge,
      SSet.yonedaEquiv.symm e₂.edge] (by
    intro j k hjk
    apply SSet.yonedaEquiv.injective
    rw [InfinityCat.yonedaEquiv_δ_comp, InfinityCat.yonedaEquiv_δ_comp]
    fin_cases j <;> fin_cases k <;> first
      | exact absurd hjk (by decide)
      | exact e₀.src_eq.trans e₂.tgt_eq.symm
      | exact e₁.src_eq.trans e₂.src_eq.symm
      | exact e₀.tgt_eq.trans e₁.tgt_eq.symm)
  have hface : ∀ i : Fin 3, (nerve I).δ i t =
      ![homEdge g, homEdge (f ≫ g), homEdge f] i := fun i => by
    fin_cases i
    · exact nerve.δ₀_mk₂_eq _ _
    · exact nerve.δ₁_mk₂_eq _ _
    · exact nerve.δ₂_mk₂_eq _ _
  have hσβ : σ ≫ Export.relativeNerve.proj F = ∂Δ[2].ι ≫ β := by
    refine boundary.hom_ext fun j => ?_
    rw [reassoc_of% hσ, boundary.ι_ι_assoc]
    refine SSet.yonedaEquiv.injective ?_
    rw [InfinityCat.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hface]
    fin_cases j <;>
      refine ((SSet.yonedaEquiv_comp _ _).trans
        (congrArg _ (Equiv.apply_symm_apply _ _))).trans ?_
    · exact he₀
    · exact he₁
    · exact he₂
  let l : (Δ[2] : SSet.{u}) ⟶ F.obj Z := SSet.yonedaEquiv.symm τ
  have hl : ∂Δ[2].ι ≫ l = pushLast β ∂Δ[2].ι σ hσβ := by
    refine boundary.hom_ext fun j => ?_
    have hj : (boundary.ι j ≫ σ) ≫ Export.relativeNerve.proj F =
        (boundary.ι j ≫ ∂Δ[2].ι) ≫ β := by rw [Category.assoc, hσβ, Category.assoc]
    refine Eq.trans ?_ (comp_pushLast β (boundary.ι j) _ σ hσβ hj)
    rw [boundary.ι_ι_assoc]
    have key : ∀ (e : (relativeNerve F) _⦋1⦌) (_ : boundary.ι j ≫ σ = SSet.yonedaEquiv.symm e)
        {A B : I} (u : A ⟶ B) (he : (Export.relativeNerve.proj F).app _ e = homEdge u)
        (_ : (stdSimplex.δ j : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ β =
          SSet.yonedaEquiv.symm (homEdge u)) (v : B ⟶ Z)
        (_ : ∀ (hB : lastObj β ((stdSimplex.δ j : (Δ[1] : SSet.{u}) ⟶ Δ[2]).app _
            (topSimplex ⦋1⦌)) = B),
          toLast β ((stdSimplex.δ j : (Δ[1] : SSet.{u}) ⟶ Δ[2]).app _ (topSimplex ⦋1⦌)) =
            eqToHom hB ≫ v),
        pushLast β (boundary.ι j ≫ ∂Δ[2].ι) (boundary.ι j ≫ σ) hj =
          SSet.yonedaEquiv.symm ((F.map v).app _ (pushedEdge u e he)) := by
      intro e hes A B u he hu v hv
      have he' : SSet.yonedaEquiv.symm e ≫ Export.relativeNerve.proj F =
          (𝟙 Δ[1] ≫ (stdSimplex.δ j : (Δ[1] : SSet.{u}) ⟶ Δ[2])) ≫ β := by
        rw [Category.id_comp, hu, SSet.yonedaEquiv_symm_comp, he]
      have he'' : SSet.yonedaEquiv.symm e ≫ Export.relativeNerve.proj F =
          𝟙 Δ[1] ≫ (stdSimplex.δ j : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ β :=
        he'.trans (Category.assoc _ _ _)
      refine (pushLast_congr β ((boundary.ι_ι j).trans (Category.id_comp _).symm) hes hj he').trans
        ((pushLast_comp_chain β (stdSimplex.δ j) (𝟙 _) _ he'' he').trans ?_)
      refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
      refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm
      have key' : ∀ (γ : (Δ[1] : SSet.{u}) ⟶ nerve I) (_ : γ = SSet.yonedaEquiv.symm (homEdge u))
          (hγ : SSet.yonedaEquiv.symm e ≫ Export.relativeNerve.proj F = 𝟙 Δ[1] ≫ γ)
          (s : lastObj γ (topSimplex ⦋1⦌) ⟶ Z)
          (_ : ∀ hB : lastObj γ (topSimplex ⦋1⦌) = B, s = eqToHom hB ≫ v),
          (F.map s).app _ (SSet.yonedaEquiv (pushLast γ (𝟙 _) (SSet.yonedaEquiv.symm e) hγ)) =
            (F.map v).app _ (pushedEdge u e he) := by
        rintro _ rfl hγ s hs
        exact congrArg (fun w => (F.map w).app _ _) ((hs rfl).trans (Category.id_comp v))
      exact key' _ hu he'' _ hv
    have hδ : ∀ i : Fin 3, (stdSimplex.δ i : (Δ[1] : SSet.{u}) ⟶ Δ[2]) ≫ β =
        SSet.yonedaEquiv.symm (![homEdge g, homEdge (f ≫ g), homEdge f] i) := fun i => by
      refine SSet.yonedaEquiv.injective ?_
      rw [InfinityCat.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hface]
    have hlast : ∀ i : Fin 3, i ≠ 2 →
        (stdSimplex.objEquiv ((stdSimplex.δ i : (Δ[1] : SSet.{u}) ⟶ Δ[2]).app _
          (topSimplex ⦋1⦌))).toOrderHom (Fin.last 1) = Fin.last 2 := by
      intro i hi
      fin_cases i
      · rfl
      · rfl
      · exact absurd rfl hi
    refine SSet.yonedaEquiv.injective ?_
    rw [InfinityCat.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    fin_cases j
    · refine Eq.trans ?_ (congrArg SSet.yonedaEquiv
        (key e₀.edge (hσ 0) g he₀ (hδ 0) (𝟙 Z) fun hB =>
          (toLast_eq_eqToHom β _ (hlast 0 (by decide)) hB).trans
            (Category.comp_id (eqToHom hB)).symm)).symm
      refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm
      exact hτ₀.trans (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id Z) _) _).symm
    · refine Eq.trans ?_ (congrArg SSet.yonedaEquiv
        (key e₁.edge (hσ 1) (f ≫ g) he₁ (hδ 1) (𝟙 Z) fun hB =>
          (toLast_eq_eqToHom β _ (hlast 1 (by decide)) hB).trans
            (Category.comp_id (eqToHom hB)).symm)).symm
      refine Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm
      exact hτ₁.trans (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id Z) _) _).symm
    · refine Eq.trans ?_ (congrArg SSet.yonedaEquiv
        (key e₂.edge (hσ 2) f he₂ (hδ 2) g fun hB => ?_)).symm
      · exact Eq.trans hτ₂ (SSet.yonedaEquiv.apply_symm_apply _).symm
      · have hmap : ∀ (c : ComposableArrows I 2), c = ComposableArrows.mk₂ f g →
            ∀ (i : Fin 3) (_ : i = 1) (hi : i ≤ Fin.last 2) {A : I} (q : A = c.obj i) (hA : A = Y)
              (hZ : c.obj (Fin.last 2) = Z),
            eqToHom q ≫ c.map (homOfLE hi) ≫ eqToHom hZ = eqToHom hA ≫ g := by
          rintro _ rfl _ rfl hi A q hA hZ
          cases q
          cases hA
          exact (Category.id_comp _).trans ((Category.comp_id _).trans (Category.id_comp g).symm)
        have hchain : chainAt β (topSimplex ⦋2⦌) = ComposableArrows.mk₂ f g :=
          SSet.yonedaEquiv.apply_symm_apply t
        refine ((congrArg (_ ≫ ·) (Category.comp_id _).symm).trans ?_)
        simp only [lastTransition, Category.assoc, eqToHom_trans_assoc]
        exact hmap _ hchain _ rfl _ _ hB rfl
  obtain ⟨L, hL, hLσ, -⟩ := exists_extension_of_last β last_mem_of_notMem_boundary σ hσβ l hl
  have hd := (boundary_ι_comp_eq_iff σ L).1 hLσ
  refine ⟨Edge.CompStruct.mk (SSet.yonedaEquiv L) ?_ ?_ ?_⟩
  · exact ((hd 2).trans (congrArg _ (hσ 2))).trans (Equiv.apply_symm_apply _ _)
  · exact ((hd 0).trans (congrArg _ (hσ 0))).trans (Equiv.apply_symm_apply _ _)
  · exact ((hd 1).trans (congrArg _ (hσ 1))).trans (Equiv.apply_symm_apply _ _)

/-- An edge with given ends and pushed value. -/
theorem exists_edge_of_pushed {X Y : I} (f : X ⟶ Y) (x : (F.obj X) _⦋0⦌) (y : (F.obj Y) _⦋0⦌)
    (α : (F.obj Y) _⦋1⦌) (h₁ : (F.obj Y).δ 1 α = (F.map f).app _ x)
    (h₀ : (F.obj Y).δ 0 α = y) :
    ∃ (e : Edge ((valueIncl F X).app _ x) ((valueIncl F Y).app _ y))
      (he : (Export.relativeNerve.proj F).app _ e.edge = homEdge f),
      pushedEdge f e.edge he = α := by
  obtain ⟨e, he, hx, hy, hα⟩ := exists_edge_pushedEdge f x y α h₁ h₀
  exact ⟨Edge.mk e hx hy, he, hα⟩

/-- **The square of a terminal arrow that stays terminal.** -/
theorem exists_exchangeSquare (hF : ∀ i, Quasicategory (F.obj i)) {X X' Y Y' : I} (b : X ⟶ X')
    (b' : Y ⟶ Y') (f : X ⟶ Y) (f' : X' ⟶ Y') (w : b ≫ f' = f ≫ b')
    (hex : HasTerminalArrows (F.map b))
    (hexchange : ∀ (c : (F.obj X) _⦋0⦌) (α : (F.obj X') _⦋1⦌),
      (F.obj X').δ 1 α = (F.map b).app _ c → IsTerminalArrow (F.map b) c α →
      IsTerminalArrow (F.map b') ((F.map f).app _ c) ((F.map f').app _ α))
    (t : (F.obj X') _⦋0⦌) :
    ∃ (x : (F.obj X) _⦋0⦌) (y : (F.obj Y) _⦋0⦌) (y' : (F.obj Y') _⦋0⦌)
      (e : Edge ((valueIncl F X).app _ x) ((valueIncl F X').app _ t))
      (φ : Edge ((valueIncl F X).app _ x) ((valueIncl F Y).app _ y))
      (φ' : Edge ((valueIncl F X').app _ t) ((valueIncl F Y').app _ y'))
      (g : Edge ((valueIncl F Y).app _ y) ((valueIncl F Y').app _ y')),
      (HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk φ'.toTruncated =
        HomotopyCategory.homMk φ.toTruncated ≫ HomotopyCategory.homMk g.toTruncated) ∧
      SSet.IsCartesianEdge (Export.relativeNerve.proj F) e.edge ∧
      IsCoCartesianEdge (Export.relativeNerve.proj F) φ.edge ∧
      IsCoCartesianEdge (Export.relativeNerve.proj F) φ'.edge ∧
      SSet.IsCartesianEdge (Export.relativeNerve.proj F) g.edge := by
  obtain ⟨c, α, h₁, h₀, ht⟩ := hex t
  have hb : (F.obj Y').δ 1 ((F.map f').app _ α) =
      (F.map b').app _ ((F.map f).app _ c) := by
    rw [← δ_naturality_apply, h₁, map_map_apply, map_map_apply, w]
  have hb₀ : (F.obj Y').δ 0 ((F.map f').app _ α) = (F.map f').app _ t := by
    rw [← δ_naturality_apply, h₀]
  obtain ⟨e, he, heα⟩ := exists_edge_of_pushed b c t α h₁ h₀
  obtain ⟨g, hg, hgα⟩ := exists_edge_of_pushed b' ((F.map f).app _ c) ((F.map f').app _ t)
    ((F.map f').app _ α) hb hb₀
  obtain ⟨φ, hφ, hφd⟩ := exists_edge_of_pushed f c ((F.map f).app _ c)
    ((F.obj Y).σ 0 ((F.map f).app _ c)) (δ_comp_σ_succ_apply 0 _) (δ_comp_σ_self_apply 0 _)
  obtain ⟨φ', hφ', hφ'd⟩ := exists_edge_of_pushed f' t ((F.map f').app _ t)
    ((F.obj Y').σ 0 ((F.map f').app _ t)) (δ_comp_σ_succ_apply 0 _) (δ_comp_σ_self_apply 0 _)
  obtain ⟨d, hd, hdα⟩ := exists_edge_of_pushed (b ≫ f') c ((F.map f').app _ t)
    ((F.map f').app _ α) (by rw [hb, map_map_apply, w]) hb₀
  obtain ⟨s₁⟩ := nonempty_compStruct_of_pushedEdge rfl e φ' d he hφ' hd
    ((F.obj Y').σ 1 ((F.map f').app _ α))
    (by rw [heα]; exact δ_comp_σ_succ_apply 1 _)
    (by
      rw [hφ'd]
      refine (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _).trans ?_
      rw [hb₀])
    (by rw [hdα]; exact δ_comp_σ_self_apply 1 _)
  obtain ⟨s₂⟩ := nonempty_compStruct_of_pushedEdge w.symm φ g d hφ hg hd
    ((F.obj Y').σ 0 ((F.map f').app _ α))
    (by
      rw [hφd]
      refine (δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) (by decide) _).trans ?_
      exact (congrArg ((F.obj Y').σ 0) hb).trans (σ_naturality_apply (F.map b') 0 _).symm)
    (by rw [hgα]; exact δ_comp_σ_self_apply 0 _)
    (by rw [hdα]; exact δ_comp_σ_succ_apply 0 _)
  refine ⟨c, _, _, e, φ, φ', g, ?_,
    isCartesianEdge_proj hF b c e.edge he e.src_eq (heα.symm ▸ ht),
    isCoCartesianEdge_of_pushedEdge hF f φ.edge hφ hφd,
    isCoCartesianEdge_of_pushedEdge hF f' φ'.edge hφ' hφ'd,
    isCartesianEdge_proj hF b' _ g.edge hg g.src_eq (hgα.symm ▸ hexchange c α h₁ ht)⟩
  exact (HomotopyCategory.homMk_comp_homMk s₁.toTruncated).trans
    (HomotopyCategory.homMk_comp_homMk s₂.toTruncated).symm

end

end InfinityCat.Monadicity
