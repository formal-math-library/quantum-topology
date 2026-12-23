import Canon.Lemmas.InfinityCat.PrLDuality.Contraction

/-!
# Terminal arrows out of the values of a family of functors

An arrow `α : f c ⟶ d` is terminal when the pairs of an object `c'` and an arrow `f c' ⟶ d` have
it as a strongly final object: `c` is then a value at `d` of a right adjoint of `f`.  For a family
`F : C ⊗ K ⟶ D` of functors whose edges in the direction of `K` are invertible, terminal arrows
extend: a family of arrows given on a boundary over simplices of `D` and of `K`, terminal at the
last vertex, extends to the simplex (Lurie, *Higher topos theory*, Proposition 2.4.4.9).  So right
adjoints exist in families, uniquely.

## Main results

* `InfinityCat.IsTerminalArrow`.
* `InfinityCat.exists_terminal_arrow_boundary`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D K : SSet.{u}}

/-- The edge of a map on a cylinder at a vertex. -/
noncomputable def arrowAt {B X : SSet.{u}} (a : Δ[1] ⊗ B ⟶ X) (b : B _⦋0⦌) : X _⦋1⦌ :=
  SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const b) ≫ a)

/-- The value of the edge at a vertex. -/
theorem arrowAt_eq {B X : SSet.{u}} (a : Δ[1] ⊗ B ⟶ X) (b : B _⦋0⦌) :
    arrowAt a b = a.app _ (SSet.yonedaEquiv (𝟙 Δ[1]),
      B.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op b) := rfl

/-- The edge at a vertex of a restricted cylinder. -/
theorem arrowAt_whiskerLeft {B B' X : SSet.{u}} (i : B' ⟶ B) (a : Δ[1] ⊗ B ⟶ X)
    (b : B' _⦋0⦌) : arrowAt (Δ[1] ◁ i ≫ a) b = arrowAt a (i.app _ b) := by
  rw [arrowAt_eq, arrowAt_eq]
  exact congrArg (fun y => a.app _ (SSet.yonedaEquiv (𝟙 Δ[1]), y))
    (NatTrans.naturality_apply i _ b)

/-- The arrow `α : f c ⟶ d` is *terminal*: a family of arrows `f σ ⟶ d` on a boundary `σ` whose
last value is `α` extends to the simplex. -/
def IsTerminalArrow (f : C ⟶ D) (c : C _⦋0⦌) (α : D _⦋1⦌) : Prop :=
  ∀ (n : ℕ) (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ C) (a : Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ D),
    HomInitial.endMap 0 _ ≫ a = σ ≫ f → HomInitial.endMap 1 _ ≫ a = const (D.δ 0 α) →
    σ.app _ (boundaryVertex n (Fin.last (n + 1))) = c →
    arrowAt a (boundaryVertex n (Fin.last (n + 1))) = α →
    ∃ (τ : Δ[n + 1] ⟶ C) (l : Δ[1] ⊗ Δ[n + 1] ⟶ D), ∂Δ[n + 1].ι ≫ τ = σ ∧
      Δ[1] ◁ ∂Δ[n + 1].ι ≫ l = a ∧ HomInitial.endMap 0 _ ≫ l = τ ≫ f ∧
        HomInitial.endMap 1 _ ≫ l = const (D.δ 0 α)

/-- The member at a vertex of the parameter of a family of functors. -/
noncomputable abbrev memberAt (F : C ⊗ K ⟶ D) (k : K _⦋0⦌) : C ⟶ D :=
  lift (𝟙 C) (const k) ≫ F

/-- The edges of a family of functors in the direction of the parameter are invertible. -/
def IsInvertibleFamily (F : C ⊗ K ⟶ D) : Prop :=
  ∀ (c : C _⦋0⦌) (e : K _⦋1⦌),
    D.IsInvertibleEdge (F.app _ (C.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op c, e))

/-- A family of arrows from the values of `F` given on a boundary over simplices of `D` and `K`,
terminal at the last vertex, extends to the simplex. -/
theorem exists_terminal_arrow_boundary [Quasicategory D] {F : C ⊗ K ⟶ D}
    (hF : IsInvertibleFamily F) {n : ℕ} (τd : Δ[n + 1] ⟶ D) (τk : Δ[n + 1] ⟶ K)
    (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ C) (a : Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ D)
    (ha₀ : HomInitial.endMap 0 _ ≫ a = lift σ (∂Δ[n + 1].ι ≫ τk) ≫ F)
    (ha₁ : HomInitial.endMap 1 _ ≫ a = ∂Δ[n + 1].ι ≫ τd)
    (hlast : IsTerminalArrow (memberAt F (τk.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)))))
      (σ.app _ (boundaryVertex n (Fin.last (n + 1))))
      (arrowAt a (boundaryVertex n (Fin.last (n + 1))))) :
    ∃ (τ : Δ[n + 1] ⟶ C) (l : Δ[1] ⊗ Δ[n + 1] ⟶ D), ∂Δ[n + 1].ι ≫ τ = σ ∧
      Δ[1] ◁ ∂Δ[n + 1].ι ≫ l = a ∧ HomInitial.endMap 0 _ ≫ l = lift τ τk ≫ F ∧
        HomInitial.endMap 1 _ ≫ l = τd := by
  let B : SSet.{u} := (∂Δ[n + 1] : SSet.{u})
  let top : (Δ[n + 1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))
  let last : B _⦋0⦌ := boundaryVertex n (Fin.last (n + 1))
  let cn : (Δ[1] ⊗ B : SSet.{u}) ⟶ Δ[n + 1] := Δ[1] ◁ ∂Δ[n + 1].ι ≫ contractLast _
  -- the part over the last vertex
  let V : B.Subcomplex := Subcomplex.ofSimplex last
  let Q : (Δ[1] ⊗ B : SSet.{u}).Subcomplex := V.preimage (snd _ _)
  have hV : ∀ {d} {x : B.obj d}, x ∈ V.obj d →
      x = B.map (SimplexCategory.const d.unop ⦋0⦌ 0).op last := by
    rintro d x ⟨φ, rfl⟩
    exact congrArg (fun ψ => B.map (Quiver.Hom.op ψ) last) (Subsingleton.elim _ _)
  have hVh : ∀ {d} (s : (Δ[1] : SSet.{u}).obj d) {x : B.obj d}, x ∈ V.obj d →
      cn.app d (s, x) = x.1 := by
    intro d s x hx
    rw [hV hx]
    exact contractLast_last d s
  obtain ⟨gE, hgE₀, hgE₁⟩ := exists_cylinder_ends
    (lift (snd _ _ ≫ σ) (cn ≫ τk) ≫ F) (cn ≫ τd)
  obtain ⟨g, hgl, hgr⟩ := exists_cylinder_sup (A := endsSub B) (B := Q) gE
    (snd _ _ ≫ Q.ι ≫ a) (fun d s x hx hq => by
      obtain ⟨t, x⟩ := x
      obtain ⟨i, rfl⟩ : ∃ i, t = endSimplex d i := exists_eq_of_mem_endsSub hx
      obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
      · refine (hgE₀ d s x hx).trans (Eq.trans ?_
          (ConcreteCategory.congr_hom (NatTrans.congr_app ha₀ d) x).symm)
        exact congrArg (fun p => F.app d (σ.app d x, τk.app d p)) (hVh s hq)
      · refine (hgE₁ d s x hx).trans (Eq.trans ?_
          (ConcreteCategory.congr_hom (NatTrans.congr_app ha₁ d) x).symm)
        exact congrArg (τd.app d) (hVh s hq))
  have hzero : ∀ {d} (x : B.obj d), cn.app d (endSimplex d 0, x) = x.1 :=
    fun {d} x => contractLast_zero d x.1
  have hone : ∀ {d} (x : B.obj d), cn.app d (endSimplex d 1, x) =
      (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op top :=
    fun {d} x => contractLast_one d x.1
  obtain ⟨G, hG, hG₀⟩ := exists_extension_zero_of_invertible (endsSub B ⊔ Q)
    (fun b => Or.inl (vertex_mem_endsSub b)) g a (by
      ext d ⟨⟨t, x⟩, hx | hx⟩
      · obtain ⟨i, rfl⟩ : ∃ i, t = endSimplex d i := exists_eq_of_mem_endsSub hx
        refine (hgl d (endSimplex d 0) _ hx).trans ?_
        obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        · refine (hgE₀ d _ x hx).trans (Eq.trans ?_
            (ConcreteCategory.congr_hom (NatTrans.congr_app ha₀ d) x).symm)
          exact congrArg (fun p => F.app d (σ.app d x, τk.app d p)) (hzero x)
        · refine (hgE₁ d _ x hx).trans (Eq.trans ?_
            (ConcreteCategory.congr_hom (NatTrans.congr_app ha₁ d) x).symm)
          exact congrArg (τd.app d) (hzero x)
      · exact hgr d (endSimplex d 0) _ hx)
    (fun m b hb hbA => by
      have hends := ends_of_notMem_endsSub fun h => hbA (Or.inl h)
      let b₀ := (Δ[1] ⊗ B : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b
      have hb₀ : b₀ = (endSimplex (op ⦋0⦌) 0, b₀.2) :=
        Prod.ext (stdSimplex.ext _ _ fun _ => hends.1) rfl
      have hinv := hF (σ.app _ b₀.2) (τk.app _ (cn.app _ (SSet.yonedaEquiv (𝟙 Δ[1]),
        B.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op b₀.2)))
      refine cast (congrArg D.IsInvertibleEdge ?_) hinv
      have hmem : ((endSimplex (op ⦋1⦌) 0, B.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op b₀.2) :
          (Δ[1] ⊗ B : SSet.{u}).obj _) ∈ (endsSub B).obj _ := endSimplex_mem_endsSub _ _
      symm
      refine Eq.trans ?_ (((hgl _ (SSet.yonedaEquiv (𝟙 Δ[1])) _ hmem).trans
        (hgE₀ _ _ _ hmem)).trans ?_)
      · refine congrArg (g.app _) (Prod.ext rfl (Subtype.ext ?_))
        change (Δ[1] ⊗ B : SSet.{u}).map _ b₀ = _
        conv_lhs => rw [hb₀]
        exact Prod.ext (map_endSimplex _ _) rfl
      · exact congrArg (fun p => F.app _ (p, τk.app _ (cn.app _ (SSet.yonedaEquiv (𝟙 Δ[1]),
          B.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op b₀.2))))
          (NatTrans.naturality_apply σ _ b₀.2))
  have hGE : ∀ d s x (h : x ∈ (endsSub B).obj d),
      G.app d (s, x) = gE.app d (s, ⟨x, h⟩) := fun d s x h =>
    (congr_cylinder hG d s ⟨x, Or.inl h⟩).trans (hgl d s x h)
  have hGQ : ∀ d s x (h : x ∈ Q.obj d), G.app d (s, x) = a.app d x := fun d s x h =>
    (congr_cylinder hG d s ⟨x, Or.inr h⟩).trans (hgr d s x h)
  -- filling over the last vertex
  let a' : Δ[1] ⊗ B ⟶ D := HomInitial.endMap 1 _ ≫ G
  have hconst : ∀ {Y : SSet.{u}} (f : (Δ[n + 1] : SSet.{u}) ⟶ Y) (d : SimplexCategoryᵒᵖ),
      f.app d ((Δ[n + 1] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op top) =
        Y.map (SimplexCategory.const d.unop ⦋0⦌ 0).op (f.app _ top) :=
    fun f d => NatTrans.naturality_apply f _ top
  have hδ : D.δ 0 (arrowAt a last) = τd.app _ top := by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app ha₁ (op ⦋0⦌)) last)
    rw [arrowAt_eq]
    refine (SSet.δ_naturality_apply a 0 _).symm.trans (congrArg (a.app _) (Prod.ext
      (stdSimplex.ext _ _ fun i => by fin_cases i; rfl) ?_))
    change B.map _ (B.map _ last) = last
    rw [← Functor.map_comp_apply]
    exact (congrArg (fun ψ => B.map ψ last) (Subsingleton.elim _ (𝟙 _))).trans
      (Functor.map_id_apply B _ last)
  obtain ⟨τ, K', hτ, hK', hK₀, hK₁⟩ := hlast n σ a' (by
      ext d x
      refine (hGE d _ _ (endSimplex_mem_endsSub 0 x)).trans ((hgE₀ d _ _ _).trans ?_)
      refine congrArg (fun p => F.app d (σ.app d x, p)) ?_
      exact (congrArg (τk.app d) (hone x)).trans (hconst τk d))
    (by
      rw [hδ]
      ext d x
      refine (hGE d _ _ (endSimplex_mem_endsSub 1 x)).trans ((hgE₁ d _ _ _).trans ?_)
      exact (congrArg (τd.app d) (hone x)).trans (hconst τd d))
    rfl (by
      rw [arrowAt_eq, arrowAt_eq]
      exact hGQ _ _ _ ((Subcomplex.ofSimplex last).map _ (Subcomplex.mem_ofSimplex_obj last)))
  rw [hδ] at hK₁
  -- moving back
  let E : (Δ[1] ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
    (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).preimage (snd _ _)
  obtain ⟨gE', hgE'₀, hgE'₁⟩ := exists_cylinder_ends
    (lift (snd _ _ ≫ τ) (contractLast _ ≫ τk) ≫ F) (contractLast _ ≫ τd)
  let gB : Δ[1] ⊗ (E : SSet.{u}) ⟶ D :=
    Δ[1] ◁ lift (E.ι ≫ fst _ _) (Subcomplex.lift (E.ι ≫ snd _ _) (by
      rintro d _ ⟨z, rfl⟩
      exact z.2)) ≫ G
  obtain ⟨g', hg'l, hg'r⟩ := exists_cylinder_sup (A := endsSub Δ[n + 1]) (B := E) gE' gB
    (fun d s x hx hq => by
      obtain ⟨t, x⟩ := x
      obtain ⟨i, rfl⟩ : ∃ i, t = endSimplex d i := exists_eq_of_mem_endsSub hx
      obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
      · refine (hgE'₀ d s x hx).trans (Eq.trans ?_ ((hGE d s
          ((endSimplex d 0, ⟨x, hq⟩) : (Δ[1] ⊗ B : SSet.{u}).obj d)
          (endSimplex_mem_endsSub 0 _)).trans (hgE₀ d s ⟨x, hq⟩ _)).symm)
        exact congrArg (fun p => F.app d (p, τk.app d ((contractLast _).app d (s, x))))
          (congrArg (fun φ : B ⟶ C => φ.app d ⟨x, hq⟩) hτ)
      · refine (hgE'₁ d s x hx).trans (Eq.trans ?_ ((hGE d s
          ((endSimplex d 1, ⟨x, hq⟩) : (Δ[1] ⊗ B : SSet.{u}).obj d)
          (endSimplex_mem_endsSub 1 _)).trans (hgE₁ d s ⟨x, hq⟩ _)).symm)
        rfl)
  obtain ⟨L, hL, -⟩ := exists_extension_one_of_invertible (endsSub Δ[n + 1] ⊔ E)
    (fun b => Or.inl (vertex_mem_endsSub b)) g' K' (by
      ext d ⟨⟨t, x⟩, hx | hx⟩
      · obtain ⟨i, rfl⟩ : ∃ i, t = endSimplex d i := exists_eq_of_mem_endsSub hx
        refine (hg'l d (endSimplex d 1) _ hx).trans ?_
        obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        · refine (hgE'₀ d _ x hx).trans (Eq.trans ?_
            (ConcreteCategory.congr_hom (NatTrans.congr_app hK₀ d) x).symm)
          refine congrArg (fun p => F.app d (τ.app d x, p)) ?_
          exact (congrArg (τk.app d) (contractLast_one d x)).trans (hconst τk d)
        · refine (hgE'₁ d _ x hx).trans (Eq.trans ?_
            (ConcreteCategory.congr_hom (NatTrans.congr_app hK₁ d) x).symm)
          exact (congrArg (τd.app d) (contractLast_one d x)).trans (hconst τd d)
      · refine (hg'r d (endSimplex d 1) _ hx).trans ?_
        exact (congr_cylinder hK' d t ⟨x, hx⟩).symm)
    (fun m b hb hbA => by
      have hb' := fun h => hbA (Or.inl h)
      have hends := ends_of_notMem_endsSub hb'
      have hs : Function.Surjective (stdSimplex.asOrderHom b.2) :=
        not_not.1 fun h => hbA (Or.inr h)
      let bl := (Δ[1] ⊗ Δ[n + 1] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b
      have hbl : bl = (endSimplex (op ⦋0⦌) 1, top) := by
        refine Prod.ext (stdSimplex.ext _ _ fun _ => hends.2) (stdSimplex.ext _ _ fun _ => ?_)
        obtain ⟨j, hj⟩ := hs (Fin.last (n + 1))
        exact le_antisymm (Fin.le_last _)
          (hj.symm.le.trans ((stdSimplex.asOrderHom b.2).monotone (Fin.le_last j)))
      refine cast (congrArg D.IsInvertibleEdge ?_) (isInvertibleEdge_map_const (τd.app _ top))
      have hmem : ((endSimplex (op ⦋1⦌) 1,
          (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op top) :
          (Δ[1] ⊗ Δ[n + 1] : SSet.{u}).obj _) ∈ (endsSub _).obj _ := endSimplex_mem_endsSub _ _
      symm
      refine Eq.trans ?_ (((hg'l _ (SSet.yonedaEquiv (𝟙 Δ[1])) _ hmem).trans
        (hgE'₁ _ _ _ hmem)).trans ?_)
      · refine congrArg (g'.app _) (Prod.ext rfl (Subtype.ext ?_))
        change (Δ[1] ⊗ Δ[n + 1] : SSet.{u}).map _ bl = _
        rw [hbl]
        exact Prod.ext (map_endSimplex _ _) rfl
      · change τd.app _ ((contractLast _).app _ _) = _
        rw [contractLast_last]
        exact hconst τd (op ⦋1⦌))
  refine ⟨τ, HomInitial.endMap 0 _ ≫ L, hτ, ?_, ?_, ?_⟩
  · ext d ⟨t, x⟩
    refine (congr_cylinder hL d (endSimplex d 0) ⟨(t, x.1), Or.inr x.2⟩).trans
      ((hg'r d _ _ x.2).trans ?_)
    exact congr_cylinder hG₀ d t x |>.symm.symm
  · ext d x
    have hm := endSimplex_mem_endsSub (T := (Δ[n + 1] : SSet.{u})) (d := d) 0 x
    refine (congr_cylinder hL d (endSimplex d 0) ⟨(endSimplex d 0, x), Or.inl hm⟩).trans
      (((hg'l d _ _ hm).trans (hgE'₀ d _ _ hm)).trans ?_)
    exact congrArg (fun p => F.app d (τ.app d x, τk.app d p)) (contractLast_zero d x)
  · ext d x
    have hm := endSimplex_mem_endsSub (T := (Δ[n + 1] : SSet.{u})) (d := d) 1 x
    refine (congr_cylinder hL d (endSimplex d 0) ⟨(endSimplex d 1, x), Or.inl hm⟩).trans
      (((hg'l d _ _ hm).trans (hgE'₁ d _ _ hm)).trans ?_)
    exact congrArg (τd.app d) (contractLast_zero d x)

end InfinityCat
