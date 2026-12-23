import Canon.LanglandsStatement.TwistedCohomology
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.PresentableAlgebras.OverObjects
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp

/-!
# Values of a right adjoint are unique

A functor that gives the values of a right adjoint of `π` at the values of a functor `T` is the
same as a lift of `T` to arrows out of values of `π` whose objects are final over the target.
Lifts of this kind extend over homotopies, so naturally equivalent functors have naturally
equivalent values, and no right adjoint of `π` need exist for this.

See more: Lurie, *Higher topos theory*, Proposition 4.3.2.15.

## Main results

* `LanglandsTheory.exists_isFinalOver_of_isRightAdjointOn`: the values as final arrows.
* `LanglandsTheory.areNaturallyEquivalent_of_isRightAdjointOn`: uniqueness of the values.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace LanglandsTheory

section FinalOver

variable {Z S : SSet.{u}} {p : Z ⟶ S}

/-- An edge of the base into the image of a vertex final over it lifts with any given start. -/
theorem exists_edge_of_isFinalOver {y : Z _⦋0⦌} (hy : IsFinalOver p y) (x : Z _⦋0⦌)
    (g : Edge (p.app _ x) (p.app _ y)) : ∃ e : Edge x y, (e.map p).edge = g.edge := by
  obtain ⟨σ, h₀, h₁⟩ := exists_boundary_one (X := Z) x y
  obtain ⟨l, hl, hlp⟩ := hy 0 σ (SSet.yonedaEquiv.symm g.edge) (by
    refine ((boundary_ι_comp_eq_iff _ _).2 fun i => ?_).symm
    rw [Equiv.apply_symm_apply, yonedaEquiv_zero, comp_app, ConcreteCategory.comp_apply,
      boundary_ι_app_vertex, comp_app, ConcreteCategory.comp_apply]
    fin_cases i
    · exact g.tgt_eq.trans (congrArg (p.app _) h₁).symm
    · exact g.src_eq.trans (congrArg (p.app _) h₀).symm) h₁
  subst hl
  exact ⟨Edge.mk (SSet.yonedaEquiv l) ((δ_one_yonedaEquiv l).trans h₀)
      ((δ_zero_yonedaEquiv l).trans h₁),
    (SSet.yonedaEquiv_comp l p).symm.trans
      ((congrArg SSet.yonedaEquiv hlp).trans (Equiv.apply_symm_apply _ _))⟩

/-- A triangle over a triangle of the base fills when its last vertex is final over the base. -/
theorem nonempty_compStruct_of_isFinalOver {x₀ x₁ x₂ : Z _⦋0⦌} (hx : IsFinalOver p x₂)
    (e₀₁ : Edge x₀ x₁) (e₁₂ : Edge x₁ x₂) (e₀₂ : Edge x₀ x₂)
    (c : Edge.CompStruct (e₀₁.map p) (e₁₂.map p) (e₀₂.map p)) :
    Nonempty (Edge.CompStruct e₀₁ e₁₂ e₀₂) := by
  obtain ⟨σ, hσ⟩ := boundary.exists_desc (X := Z) (n := 0)
    ![SSet.yonedaEquiv.symm e₁₂.edge, SSet.yonedaEquiv.symm e₀₂.edge,
      SSet.yonedaEquiv.symm e₀₁.edge] (by
    intro j k hjk
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp]
    fin_cases j <;> fin_cases k <;>
      first
      | exact absurd hjk (of_decide_eq_false rfl)
      | simp)
  have face : ∀ i, SSet.yonedaEquiv (boundary.ι i ≫ σ) = ![e₁₂.edge, e₀₂.edge, e₀₁.edge] i :=
    fun i => by rw [hσ]; fin_cases i <;> exact Equiv.apply_symm_apply _ _
  obtain ⟨τ, hτ, -⟩ := hx 1 σ (SSet.yonedaEquiv.symm c.simplex) (by
    refine ((boundary_ι_comp_eq_iff _ _).2 fun i => ?_).symm
    rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp, face]
    fin_cases i
    exacts [c.d₀, c.d₁, c.d₂]) (by
    have h := boundary_two_tgt σ 1
    rw [face, Matrix.cons_val_one, Matrix.cons_val_zero, e₀₂.tgt_eq] at h
    exact h.symm)
  have h := (boundary_ι_comp_eq_iff σ τ).1 hτ
  exact ⟨Edge.CompStruct.mk (SSet.yonedaEquiv τ) ((h 2).trans (face 2)) ((h 0).trans (face 0))
    ((h 1).trans (face 1))⟩

/-- **An edge between vertices final over the base is invertible when its image is.** -/
theorem isInvertibleEdge_of_isFinalOver {x y : Z _⦋0⦌} (hx : IsFinalOver p x)
    (hy : IsFinalOver p y) (e : Edge x y) (he : IsInvertibleEdge (e.map p)) :
    IsInvertibleEdge e := by
  obtain ⟨g₀, l₀, ⟨c⟩, ⟨d⟩⟩ := he
  obtain ⟨g, hg⟩ := exists_edge_of_isFinalOver hx y g₀
  obtain ⟨l, hl⟩ := exists_edge_of_isFinalOver hx y l₀
  exact ⟨g, l,
    nonempty_compStruct_of_isFinalOver hx e g (Edge.id x)
      (c.ofEq rfl hg.symm (Edge.ext_iff.mp (Edge.map_id _ _)).symm),
    nonempty_compStruct_of_isFinalOver hy l e (Edge.id y)
      (d.ofEq hl.symm rfl (Edge.ext_iff.mp (Edge.map_id _ _)).symm)⟩

/-- A homotopy in the base between two lifts with values final over it lifts to a homotopy
between them, invertible if the given one is. -/
theorem areNaturallyEquivalent_of_isFinalOver {X : SSet.{u}} {s₀ s₁ : X ⟶ Z}
    (h : AreNaturallyEquivalent (s₀ ≫ p) (s₁ ≫ p)) (hs₀ : ∀ x, IsFinalOver p (s₀.app _ x))
    (hs₁ : ∀ x, IsFinalOver p (s₁.app _ x)) : AreNaturallyEquivalent s₀ s₁ := by
  obtain ⟨v, hv₀, hv₁, hv⟩ := h
  let A : (X ⊗ Δ[1] : SSet.{u}).Subcomplex := (⊥ : X.Subcomplex).unionProd ∂Δ[1]
  let empty : ((⊥ : X.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ Z :=
    { app := fun d => ↾fun y => False.elim (Set.notMem_empty _ y.1.2)
      naturality := fun d d' φ => ConcreteCategory.hom_ext _ _ fun y =>
        False.elim (Set.notMem_empty _ y.1.2) }
  obtain ⟨f, hf₀, hf₁, -⟩ := exists_glueEnds (⊥ : X.Subcomplex) empty s₀ s₁
    (by ext d y; exact False.elim (Set.notMem_empty _ y.2))
    (by ext d y; exact False.elim (Set.notMem_empty _ y.2))
  have ends : ∀ d (y : (A : SSet.{u}).obj d), ∃ i, y.1.2 = endSimplex d i := fun d y =>
    exists_eq_endSimplex_of_mem_boundary
      (((Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2).resolve_right (Set.notMem_empty _))
  have hA : ∀ b : (X ⊗ Δ[1] : SSet.{u}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))
  obtain ⟨F, hF, hFp⟩ := IsFinalOver.exists_extension A hA f v (by
      ext d y
      obtain ⟨i, hi⟩ := ends d y
      have hy : y.1 = (y.1.1, endSimplex d i) := Prod.ext rfl hi
      change p.app d (f.app d y) = v.app d y.1
      fin_cases i
      · rw [hf₀ d y hi, hy]
        exact (congrArg (fun φ => φ.app d y.1.1) hv₀).symm
      · rw [hf₁ d y hi, hy]
        exact (congrArg (fun φ => φ.app d y.1.1) hv₁).symm)
    fun n b _ _ => by
      obtain ⟨i, hi⟩ := ends _ ⟨_, hA _⟩
      fin_cases i
      · rw [hf₀ _ _ hi]; exact hs₀ _
      · rw [hf₁ _ _ hi]; exact hs₁ _
  have hmem : ∀ d (x : X.obj d) (i : Fin 2), ((x, endSimplex d i) : (X ⊗ Δ[1] : SSet.{u}).obj d) ∈
      A.obj d := fun d x i => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
    ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  have hF' : ∀ d (x : X.obj d) i, F.app d (x, endSimplex d i) = f.app d ⟨_, hmem d x i⟩ :=
    fun d x i => congrArg (fun φ => φ.app d ⟨_, hmem d x i⟩) hF
  have F₀ : ι₀ ≫ F = s₀ := by
    ext d x
    exact (hF' d x 0).trans (hf₀ d _ rfl)
  have F₁ : ι₁ ≫ F = s₁ := by
    ext d x
    exact (hF' d x 1).trans (hf₁ d _ rfl)
  refine ⟨F, F₀, F₁, fun x => ?_⟩
  refine isInvertibleEdge_of_edge_eq (f := MapEdge.component F F₀ F₁ x) rfl
    (isInvertibleEdge_of_isFinalOver (hs₀ x) (hs₁ x) _ (isInvertibleEdge_of_edge_eq ?_ (hv x)))
  change SSet.yonedaEquiv _ = p.app _ (SSet.yonedaEquiv _)
  rw [← hFp, ← Category.assoc, SSet.yonedaEquiv_comp]

end FinalOver

/-- **Values of a right adjoint are sources of final arrows**: of a family of arrows out of values
of `π` that are final over their targets, the values of `T`. -/
theorem exists_isFinalOver_of_isRightAdjointOn {X C D : SSet.{u}} [Quasicategory C]
    [Quasicategory D] {π : C ⟶ D} {T : X ⟶ D} {R : X ⟶ C}
    (h : LanglandsStatement.IsRightAdjointOn π T R) :
    ∃ s : X ⟶ arrowsFrom π, s ≫ arrowsFrom.base π = R ∧ s ≫ arrowsFrom.π π = T ∧
      ∀ x, IsFinalOver (arrowsFrom.π π) (s.app _ x) := by
  obtain ⟨ε, ε₀, ε₁, hε⟩ := h
  let s : X ⟶ arrowsFrom π := arrowsFrom.mk R ε ε₀
  have hsπ : s ≫ arrowsFrom.π π = T := by
    rw [← arrowsFrom.ι₁_homotopy, arrowsFrom.homotopy_mk, ε₁]
  refine ⟨s, arrowsFrom.mk_base _ _ _, hsπ, fun x => arrowsFrom.isFinalOver_π _ ?_⟩
  have hd : (arrowsFrom.π π).app _ (s.app _ x) = T.app _ x :=
    congrArg (fun φ => φ.app _ x) hsπ
  have hx := hε x
  rw [← hd] at hx
  obtain ⟨v, hv, hbase, hhom⟩ := hx
  have := quasicategory_overObjects π ((arrowsFrom.π π).app _ (s.app _ x))
  have hsx : SSet.yonedaEquiv.symm (s.app _ x) = SSet.const x ≫ s :=
    SSet.yonedaEquiv.injective (by simp)
  have : overObjects.ofArrow (s.app _ x) = v := by
    rw [overObjects.ofArrow, ← SSet.yonedaEquiv.eq_symm_apply]
    refine overObjects.hom_ext ?_ ?_
    · rw [overObjects.mk_base, hsx, Category.assoc, arrowsFrom.mk_base,
        SSet.yonedaEquiv_symm_comp, hbase]
      exact SSet.yonedaEquiv.injective (by simp)
    · rw [overObjects.homotopy_mk, hsx, arrowsFrom.homotopy_comp, arrowsFrom.homotopy_mk, hhom]
  exact this ▸ (isStronglyFinal_iff_isHomTerminal v).2 hv

/-- **Values of a right adjoint are unique**: two functors that give the values of a right
adjoint of `π` at naturally equivalent functors are naturally equivalent. -/
theorem areNaturallyEquivalent_of_isRightAdjointOn {X C D : SSet.{u}} [Quasicategory C]
    [Quasicategory D] {π : C ⟶ D} {T T' : X ⟶ D} {R R' : X ⟶ C}
    (hT : AreNaturallyEquivalent T T') (h : LanglandsStatement.IsRightAdjointOn π T R)
    (h' : LanglandsStatement.IsRightAdjointOn π T' R') : AreNaturallyEquivalent R R' := by
  obtain ⟨s, hsb, hsπ, hs⟩ := exists_isFinalOver_of_isRightAdjointOn h
  obtain ⟨s', hsb', hsπ', hs'⟩ := exists_isFinalOver_of_isRightAdjointOn h'
  rw [← hsπ, ← hsπ'] at hT
  rw [← hsb, ← hsb']
  exact (areNaturallyEquivalent_of_isFinalOver hT hs hs').comp_right _

end LanglandsTheory

end
