import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.OperadicNervePostcomp

/-!
# Colimits of diagrams on an edge

In a quasicategory a cocone on an edge, whose component at the end of the edge is degenerate, is a
colimit cocone: the colimit of a diagram on an edge is its value at the end.  So restriction to
the end carries colimit cocones to colimit cocones (Lurie, *Higher topos theory*, Example 4.3.2.4
and Proposition 4.1.1.8).

## Main results

* `InfinityCat.isColimitCocone_const_stdSimplex_zero`: constant cocones on the point.
* `InfinityCat.isColimitCocone_of_end_degenerate`: cocones on an edge with degenerate end.
* `InfinityCat.IsColimitCocone.whiskerRight_of_colimit`: if restriction along a map keeps one
  colimit cocone on a diagram it keeps all.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X : SSet.{u}} [Quasicategory X]

/-- A constant cocone on the point is a colimit cocone. -/
theorem isColimitCocone_const_stdSimplex_zero (x : X _⦋0⦌) :
    IsColimitCocone (SSet.const x : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X) x :=
  (isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ x (comp_const _ _) (comp_const _ _)).2
    (HomInitial.isStronglyInitial_identity x)

open HomInitial (endMap exists_extension_zero exists_extension_one) in
/-- A cocone on an edge whose component at the end of the edge is degenerate is a colimit
cocone. -/
theorem isColimitCocone_of_end_degenerate (h : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌)
    (hx : ι₁ ≫ h = SSet.const x)
    (hend : endMap 1 (Δ[1] : SSet.{u}) ≫ h = SSet.const x) : IsColimitCocone h x := by
  refine (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x rfl hx).2 ?_
  intro n σ hσ
  obtain ⟨G, v, hG₀, hG₁, rfl⟩ := altSlice.exists_lift_eq σ
  have hp : ∀ d, (ι₀ ≫ h).app d (endSimplex d 1) =
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X).app d
        (stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)) := fun d ↦ by
    have := congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ X ↦ φ.app d (endSimplex d 0)) hend
    exact this
  let atEnd : Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ (Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u})) ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift (snd _ _ ≫ endMap 1 _) (fst _ _)
  obtain ⟨l, hl, hl₀⟩ := exists_extension_zero (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)
    (fun b => by simp [boundary_obj_eq_univ]) (atEnd ≫ G) (SSet.const x)
    (by
      ext d z
      refine (congrArg (fun φ : (Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u})) ⟶ X ↦
        φ.app d (endSimplex d 1, z)) hG₀).trans ?_
      exact hp d)
    (fun k b hb hbA => by
      refine ⟨x, Eq.trans ?_ (congrArg (fun φ => X.map φ x) (congrArg Quiver.Hom.op
        (Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0))))⟩
      have hb0 : (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0).op b =
          stdSimplex.obj₀Equiv.symm 0 := by
        obtain ⟨i, hi⟩ := not_not.1 hbA 0
        exact SSet.stdSimplex.ext _ _ fun o => le_antisymm
          (hi ▸ (stdSimplex.asOrderHom b).monotone (Fin.zero_le i)) (Fin.zero_le _)
      have hG := congrArg (fun t : (altSlice (ι₀ ≫ h)) _⦋0⦌ =>
        t.1.1.app (op ⦋1⦌) ((endSimplex (op ⦋1⦌) 1,
          (Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0)),
            SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) hσ
      refine Eq.trans (Eq.trans ?_ hG) ?_
      · exact congrArg (G.app (op ⦋1⦌)) (Prod.ext (Prod.ext rfl
          (Subtype.ext (SSet.stdSimplex.ext _ _ fun o => congrArg (fun t => t 0) hb0))) rfl)
      · exact congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ X ↦ φ.app (op ⦋1⦌)
          (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) hend)
  let T : SSet.{u} := Δ[1] ⊗ Δ[n + 1]
  let S : T.Subcomplex := (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).preimage (snd _ _)
  let e : (S : SSet.{u}) ⟶ Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) :=
    CartesianMonoidalCategory.lift (S.ι ≫ fst _ _) (Subcomplex.lift (S.ι ≫ snd _ _) (by
      rintro d _ ⟨q, rfl⟩
      exact q.2))
  let v' : Δ[n + 1] ⟶ X := endMap 1 _ ≫ l
  have hl' : ∀ d (s : (Δ[1] : SSet.{u}).obj d) (y : (∂Δ[n + 1] : SSet.{u}).obj d),
      l.app d (s, y.1) = G.app d ((endSimplex d 1, y), s) :=
    fun d s y => congrArg (fun φ => φ.app d (s, y)) hl
  have hv' : ∂Δ[n + 1].ι ≫ v' = v := by
    ext d y
    refine (hl' d (endSimplex d 1) y).trans ?_
    exact congrArg (fun φ : (Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u})) ⟶ X ↦
      φ.app d (endSimplex d 1, y)) hG₁
  obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glueEnds S ((e ▷ Δ[1]) ≫ G) (fst _ _ ≫ ι₀ ≫ h)
    (snd _ _ ≫ v') (by rw [ι₀_comp_assoc, hG₀]; rfl) (by rw [ι₁_comp_assoc, hG₁, ← hv']; rfl)
  let B : SSet.{u} := Δ[n + 1] ⊗ Δ[1]
  let A : B.Subcomplex := (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).unionProd
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let r : Δ[1] ⊗ B ⟶ T ⊗ Δ[1] := (α_ Δ[1] Δ[n + 1] Δ[1]).inv
  have hr : Subcomplex.range ((Δ[1] : SSet.{u}) ◁ A.ι ≫ r) ≤
      S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) := by
    rintro d _ ⟨⟨s, ⟨y, t⟩, hy⟩, rfl⟩
    exact (Subcomplex.mem_unionProd_iff _ _ _).2 ((Subcomplex.mem_unionProd_iff _ _ _).1 hy)
  have hends : ∀ (d : SimplexCategoryᵒᵖ) (j : Fin 2),
      endSimplex d j ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d := fun d j =>
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])
  have hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (by simp [boundary_obj_eq_univ]))
  obtain ⟨L, hL, hL₁⟩ := exists_extension_one A hA (Subcomplex.lift _ hr ≫ f)
    (CartesianMonoidalCategory.lift (snd _ _) (fst _ _) ≫ l)
    (by
      ext d ⟨⟨y, t⟩, hy⟩
      change f.app d ⟨((endSimplex d 1, y), t), _⟩ = l.app d (t, y)
      by_cases hyS : y ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj d
      · refine (hfG d _ ?_).trans (hl' d t ⟨y, hyS⟩).symm
        exact hyS
      · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary
          (((Subcomplex.mem_unionProd_iff _ _ _).1 hy).resolve_right hyS)
        fin_cases i
        · refine (hf₀ d _ rfl).trans ((hp d).trans ?_)
          exact (congrArg (fun φ : (Δ[n + 1] : SSet.{u}) ⟶ X ↦ φ.app d y) hl₀).symm
        · exact (hf₁ d _ rfl).trans rfl)
    (fun k b hb hbA => by
      refine ⟨v'.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))), ?_⟩
      have hb₁ : b.1 ∉ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj _ := fun hm =>
        hbA ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hm))
      have hb₂ : b.2 ∉ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj _ := fun hm =>
        hbA ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hm))
      have top : ∀ {m : ℕ} (z : (Δ[m] : SSet.{u}) _⦋k + 1⦌),
          z ∉ (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).obj _ →
            (Δ[m] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ (Fin.last _)).op z =
              stdSimplex.obj₀Equiv.symm (Fin.last m) := fun {m} z hz => by
        obtain ⟨i, hi⟩ := not_not.1 hz (Fin.last m)
        exact SSet.stdSimplex.ext _ _ fun o => le_antisymm (Fin.le_last _)
          (hi ▸ (stdSimplex.asOrderHom z).monotone (Fin.le_last i))
      refine (hf₁ _ _ ?_).trans ?_
      · exact SSet.stdSimplex.ext _ _ fun o => congrArg (fun t => t 0) (top b.2 hb₂)
      · refine Eq.trans ?_ (NatTrans.naturality_apply v' (SimplexCategory.σ (0 : Fin 1)).op _)
        refine congrArg (v'.app _) ?_
        exact SSet.stdSimplex.ext _ _ fun o => congrArg (fun t => t 0) (top b.1 hb₁))
  let G' : (Δ[1] ⊗ Δ[n + 1]) ⊗ Δ[1] ⟶ X := (α_ _ _ _).hom ≫ L
  have hG' : ∀ d (s : (Δ[1] : SSet.{u}).obj d) (y : (Δ[n + 1] : SSet.{u}).obj d)
      (t : (Δ[1] : SSet.{u}).obj d) (hm : ((y, t) : B.obj d) ∈ A.obj d),
      G'.app d ((s, y), t) = f.app d (⟨((s, y), t), hr d ⟨(s, ⟨(y, t), hm⟩), rfl⟩⟩) :=
    fun d s y t hm => congrArg (fun φ => φ.app d (s, ⟨(y, t), hm⟩)) hL
  refine ⟨altSlice.lift G' v' ?_ ?_, ?_⟩
  · ext d ⟨s, y⟩
    exact (hG' d s y _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hends d 0)))).trans
      (hf₀ d _ rfl)
  · ext d ⟨s, y⟩
    exact (hG' d s y _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hends d 1)))).trans
      (hf₁ d _ rfl)
  · rw [altSlice.comp_lift]
    congr 1
    ext d ⟨⟨s, y⟩, t⟩
    refine (hG' d s y.1 t ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr y.2))).trans
      ((hfG d _ ?_).trans rfl)
    exact y.2

/-- If restriction along `j` keeps one colimit cocone on a diagram a colimit cocone, it keeps
every one. -/
theorem IsColimitCocone.whiskerRight_of_colimit {K K' : SSet.{u}} (j : K' ⟶ K)
    {h₀ h : K ⊗ Δ[1] ⟶ X} {x₀ x : X _⦋0⦌} (hh₀ : IsColimitCocone h₀ x₀)
    (hj : IsColimitCocone ((j ▷ Δ[1]) ≫ h₀) x₀) (hh : IsColimitCocone h x)
    (hp : ι₀ ≫ h = ι₀ ≫ h₀) : IsColimitCocone ((j ▷ Δ[1]) ≫ h) x := by
  obtain ⟨hx, -⟩ := id hh
  obtain ⟨hx₀, ⟨e⟩⟩ := hh₀.exists_edge_coconeVertexOf hp hx
  have hi := (hh₀.iff_isInvertibleEdge hx₀ hp hx e).1 hh
  have hq : j ≫ ι₀ ≫ h₀ = ι₀ ≫ (j ▷ Δ[1]) ≫ h₀ := (ι₀_comp_assoc j h₀).symm
  have hx' : ι₁ ≫ (j ▷ Δ[1]) ≫ h = SSet.const x := by rw [ι₁_comp_assoc, hx, comp_const]
  have hx₀' : ι₁ ≫ (j ▷ Δ[1]) ≫ h₀ = SSet.const x₀ := by rw [ι₁_comp_assoc, hx₀, comp_const]
  have hp' : ι₀ ≫ (j ▷ Δ[1]) ≫ h = ι₀ ≫ (j ▷ Δ[1]) ≫ h₀ := by
    rw [ι₀_comp_assoc, hp, ι₀_comp_assoc]
  have key : ∀ (c : K ⊗ Δ[1] ⟶ X) (y : X _⦋0⦌) (hc : ι₀ ≫ c = ι₀ ≫ h₀)
      (hy : ι₁ ≫ c = SSet.const y) (hc' : ι₀ ≫ (j ▷ Δ[1]) ≫ c = ι₀ ≫ (j ▷ Δ[1]) ≫ h₀)
      (hy' : ι₁ ≫ (j ▷ Δ[1]) ≫ c = SSet.const y),
      (altSlice.precompOf j hq).app _ (altSlice.coconeVertexOf c y hc hy) =
        altSlice.coconeVertexOf ((j ▷ Δ[1]) ≫ c) y hc' hy' := by
    intro c y hc hy hc' hy'
    refine Subtype.ext (Prod.ext ?_ rfl)
    change ((j ▷ Δ[0]) ▷ Δ[1]) ≫ (fst K Δ[0] ▷ Δ[1]) ≫ c =
      (fst K' Δ[0] ▷ Δ[1]) ≫ (j ▷ Δ[1]) ≫ c
    simp only [← comp_whiskerRight_assoc, whiskerRight_fst]
  refine (hj.iff_isInvertibleEdge hx₀' hp' hx'
    ((e.map (altSlice.precompOf j hq)).ofEq (key h₀ x₀ rfl hx₀ rfl hx₀')
      (key h x hp hx hp' hx'))).2 (isInvertibleEdge_of_edge_eq ?_ hi)
  rfl

end InfinityCat
