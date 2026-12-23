import Canon.Lemmas.InfinityCat.IdempotentColimitRetract

/-!
# A colimit of an idempotent splits it

Let `h` be a colimit cocone with vertex `x` on a diagram of shape `Idem` in a quasicategory, `y`
the object of the idempotent and `e` its edge.  Collapsing `Idem` by the idempotent gives a cocone
at `y`, hence a map `x ⟶ y`; followed by the coprojection `y ⟶ x` it is the identity of `x`, and
preceded by it, it is `e` (Lurie, *Higher topos theory*, 4.4.5.14).  So a colimit of an idempotent
is a splitting of it in the homotopy category: a full subcategory that has no object splitting
`e` has no colimit of the diagram.

`InfinityCat.nonempty_retract_of_isColimitCocone_idem` gives only the retract; the splitting adds
that the composite through the colimit is the idempotent.

## Main results

* `FoundationalLemmas.StableSpectra.idemEdge`: the idempotent edge of `Idem`.
* `FoundationalLemmas.StableSpectra.exists_retract_comp_eq_idempotent`: the splitting.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace FoundationalLemmas.StableSpectra

/-- The vertex of the shape of an idempotent. -/
abbrev idemVertex : idemShape.{u} _⦋0⦌ :=
  nerveEquiv.symm (SingleObj.star (ULift.{u} (ZMod 2)))

/-- The idempotent edge of the shape of an idempotent. -/
def idemEdge : Edge idemVertex.{u} idemVertex :=
  Edge.mk (ComposableArrows.mk₁ (X₀ := SingleObj.star (ULift.{u} (ZMod 2)))
      (X₁ := SingleObj.star (ULift.{u} (ZMod 2))) (0 : ULift.{u} (ZMod 2)))
    (nerveEquiv.injective rfl) (nerveEquiv.injective rfl)

/-- The collapse carries the degenerate edge followed by the interval to the idempotent. -/
theorem idemCollapse_idemVertex_edge :
    idemCollapse.app (op ⦋1⦌)
        (idemShape.{u}.σ 0 idemVertex, stdSimplex.edge 1 0 1 (Fin.zero_le _)) =
      idemEdge.edge := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  rfl

/-- The square of an edge of cocones at the vertex of the shape: the coprojection of the first
cocone followed by the map of vertices is the coprojection of the second. -/
theorem homMk_comp_homMk_of_sliceEdge {C : SSet.{u}} [Quasicategory C] {p : idemShape.{u} ⟶ C}
    {c d : (altSlice p) _⦋0⦌} (e : Edge c d) {y a b : C _⦋0⦌}
    (l : Edge y a) (i : Edge a b) (m : Edge y b) (hy : p.app _ idemVertex = y)
    (hl : c.1.1.app _ ((idemShape.σ 0 idemVertex, (Δ[0] : SSet.{u}).σ 0
      (stdSimplex.obj₀Equiv.symm 0)), stdSimplex.edge 1 0 1 (Fin.zero_le _)) = l.edge)
    (hm : d.1.1.app _ ((idemShape.σ 0 idemVertex, (Δ[0] : SSet.{u}).σ 0
      (stdSimplex.obj₀Equiv.symm 0)), stdSimplex.edge 1 0 1 (Fin.zero_le _)) = m.edge)
    (hi : SSet.yonedaEquiv e.edge.1.2 = i.edge) :
    Truncated.HomotopyCategory.homMk l.toTruncated ≫
        Truncated.HomotopyCategory.homMk i.toTruncated =
      Truncated.HomotopyCategory.homMk m.toTruncated := by
  let φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    lift (lift (SSet.const idemVertex) (fst _ _)) (snd _ _) ≫ e.edge.1.1
  let v : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.edge 1 0 1 (Fin.zero_le _)
  have hv₀ : ∀ t : (Δ[1] : SSet.{u}) _⦋0⦌, (SSet.const idemVertex : (Δ[1] : SSet.{u}) ⟶ _).app _ t =
      idemVertex := fun t => InfinityCat.const_app_vertex _ t
  have hv₁ : ∀ t : (Δ[1] : SSet.{u}) _⦋1⦌, (SSet.const idemVertex : (Δ[1] : SSet.{u}) ⟶ _).app _ t =
      idemShape.σ 0 idemVertex := fun t => InfinityCat.const_app_edge _ t
  have hφ₀ : ∀ s r : Fin 2, φ.app _ (squareVertex s r) =
      e.edge.1.1.app _ ((idemVertex, stdSimplex.obj₀Equiv.symm s), stdSimplex.obj₀Equiv.symm r) :=
    fun s r => congrArg (fun k => e.edge.1.1.app (op ⦋0⦌)
      ((k, stdSimplex.obj₀Equiv.symm s), stdSimplex.obj₀Equiv.symm r))
      (hv₀ (stdSimplex.obj₀Equiv.symm s))
  have hφ₁ : ∀ (s r : (Δ[1] : SSet.{u}) _⦋1⦌), φ.app _ (s, r) =
      e.edge.1.1.app _ ((idemShape.σ 0 idemVertex, s), r) :=
    fun s r => congrArg (fun k => e.edge.1.1.app (op ⦋1⦌) ((k, s), r)) (hv₁ s)
  -- the side at the start of the cylinder is constant
  have bottom : φ.app _ (squareEdge 0 0 1 0 (Fin.zero_le _) le_rfl).edge = C.σ 0 y := by
    refine (hφ₁ _ _).trans ?_
    refine Eq.trans ?_ ((congrArg (fun f : (idemShape.{u} ⊗ Δ[1] : SSet.{u}) ⟶ C =>
      f.app (op ⦋1⦌) (idemShape.σ 0 idemVertex, v)) e.edge.2.1).trans ?_)
    · refine congrArg (fun t => e.edge.1.1.app (op ⦋1⦌) ((idemShape.σ 0 idemVertex, v), t)) ?_
      exact SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl
    · exact (SSet.σ_naturality_apply p 0 idemVertex).trans (congrArg (C.σ 0) hy)
  have top : φ.app _ (squareEdge 0 1 1 1 (Fin.zero_le _) le_rfl).edge = i.edge := by
    refine (hφ₁ _ _).trans (Eq.trans ?_ ((congrArg (fun f : (idemShape.{u} ⊗ Δ[1] : SSet.{u}) ⟶ C =>
      f.app (op ⦋1⦌) (idemShape.σ 0 idemVertex, v)) e.edge.2.2).trans ?_))
    · refine congrArg (fun t => e.edge.1.1.app (op ⦋1⦌) ((idemShape.σ 0 idemVertex, v), t)) ?_
      exact SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl
    · refine Eq.trans ?_ hi
      exact congrArg (e.edge.1.2.app (op ⦋1⦌))
        (SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl)
  have left : φ.app _ (squareEdge 0 0 0 1 le_rfl (Fin.zero_le _)).edge = l.edge := by
    refine (hφ₁ _ _).trans (Eq.trans ?_ ((congrArg (fun w : (altSlice p) _⦋0⦌ => w.1.1.app (op ⦋1⦌)
      ((idemShape.σ 0 idemVertex, (Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0)), v))
        e.src_eq).trans hl))
    refine congrArg (fun s => e.edge.1.1.app (op ⦋1⦌) ((idemShape.σ 0 idemVertex, s), v)) ?_
    exact SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl
  have right : φ.app _ (squareEdge 1 0 1 1 le_rfl (Fin.zero_le _)).edge = m.edge := by
    refine (hφ₁ _ _).trans (Eq.trans ?_ ((congrArg (fun w : (altSlice p) _⦋0⦌ => w.1.1.app (op ⦋1⦌)
      ((idemShape.σ 0 idemVertex, (Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0)), v))
        e.tgt_eq).trans hm))
    refine congrArg (fun s => e.edge.1.1.app (op ⦋1⦌) ((idemShape.σ 0 idemVertex, s), v)) ?_
    exact SSet.stdSimplex.ext _ _ fun a => by fin_cases a <;> rfl
  have h₀₀ : φ.app _ (squareVertex 0 0) = y := (hφ₀ 0 0).trans
    ((congrArg (fun f : (idemShape.{u} ⊗ Δ[1] : SSet.{u}) ⟶ C =>
      f.app (op ⦋0⦌) (idemVertex, stdSimplex.obj₀Equiv.symm 0)) e.edge.2.1).trans hy)
  have h₁₁ : φ.app _ (squareVertex 1 1) = b := by
    have := congrArg (C.δ 0) top
    rwa [i.tgt_eq, ← SSet.δ_naturality_apply, SSet.Edge.tgt_eq] at this
  let d : Edge y b := ((squareEdge 0 0 1 1 (Fin.zero_le _) (Fin.zero_le _)).map φ).ofEq h₀₀ h₁₁
  have upper : SSet.Edge.CompStruct (SSet.Edge.id y) m d :=
    ((squareComp.{u} 1 0).map φ).ofEq bottom right rfl
  have lower : SSet.Edge.CompStruct l i d := ((squareComp.{u} 0 1).map φ).ofEq left top rfl
  refine (Truncated.HomotopyCategory.homMk_comp_homMk lower.toTruncated).trans ?_
  rw [← Truncated.HomotopyCategory.homMk_comp_homMk upper.toTruncated]
  exact (congrArg (fun f => f ≫ _) (Truncated.HomotopyCategory.homMk_id
    (V := (truncation 2).obj C) y)).trans (Category.id_comp _)

/-- **A colimit of an idempotent splits it.**  The vertex of a colimit cocone on a diagram of
shape `Idem` is a retract of the object of the idempotent, and the retraction followed by the
section is the idempotent. -/
theorem exists_retract_comp_eq_idempotent {C : SSet.{u}} [Quasicategory C]
    {h : idemShape.{u} ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} (hh : IsColimitCocone h x) :
    ∃ r : Retract (hoObj x) (hoObj ((ι₀ ≫ h).app _ idemVertex)),
      r.r ≫ r.i = Truncated.HomotopyCategory.homMk (idemEdge.map (ι₀ ≫ h)).toTruncated := by
  obtain ⟨hx, hs⟩ := hh
  let mins : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] :=
    mapOfPair ⟨fun q => min q.1 q.2, fun q q' hq => min_le_min hq.1 hq.2⟩
  -- the collapsed cocone at the object followed by the coprojection, and the collapse of `h`
  let a : (Δ[1] : SSet.{u}) ⟶ C := lift (SSet.const idemVertex) (𝟙 _) ≫ h
  let G₂ : (idemShape.{u} ⊗ Δ[1]) ⊗ Δ[1] ⟶ C :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ idemCollapse)
      (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ mins) ≫ h
  let G₃ : (idemShape.{u} ⊗ Δ[1]) ⊗ Δ[1] ⟶ C :=
    lift (lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ mins) ≫ idemCollapse)
      (snd _ _) ≫ h
  have hmin₀ : ∀ {d : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{u}).obj d),
      mins.app d (s, endSimplex d 0) = endSimplex d 0 := fun s =>
    SSet.stdSimplex.ext _ _ fun l => min_eq_right (Fin.zero_le _)
  have hmin₁ : ∀ {d : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{u}).obj d),
      mins.app d (s, endSimplex d 1) = s := fun s =>
    SSet.stdSimplex.ext _ _ fun l => min_eq_left (Fin.le_last _)
  have hG₂₀ : ι₀ ≫ G₂ = fst _ _ ≫ ι₀ ≫ h := by
    ext d ⟨g, s⟩
    exact congrArg (h.app d) (Prod.ext (idemCollapse_app_zero g _ fun l => rfl) (hmin₀ s))
  have hG₂₁ : ι₁ ≫ G₂ = snd _ _ ≫ a := by
    ext d ⟨g, s⟩
    exact congrArg (h.app d) (Prod.ext (idemCollapse_app_one g _ fun l => rfl) (hmin₁ s))
  have hG₃₀ : ι₀ ≫ G₃ = fst _ _ ≫ ι₀ ≫ h := by
    ext d ⟨g, s⟩
    refine congrArg (h.app d) (Prod.ext (idemCollapse_app_zero g _ fun l => ?_) rfl)
    exact congrArg (fun t => stdSimplex.asOrderHom t l) (hmin₀ s)
  have hG₃₁ : ι₁ ≫ G₃ = snd _ _ ≫ SSet.const x := by
    ext d ⟨g, s⟩
    exact congrArg (fun φ : idemShape.{u} ⟶ C => φ.app d _) hx
  let e₂ : (altSlice (ι₀ ≫ h)) _⦋1⦌ := ⟨⟨G₂, a⟩, hG₂₀, hG₂₁⟩
  let e₃ : (altSlice (ι₀ ≫ h)) _⦋1⦌ := ⟨⟨G₃, SSet.const x⟩, hG₃₀, hG₃₁⟩
  have h₀ : (altSlice (ι₀ ≫ h)).δ 1 e₃ = altSlice.coconeVertex h x hx := by
    refine Subtype.ext (Prod.ext ?_ (comp_const _ _))
    ext d ⟨⟨g, s⟩, r⟩
    refine congrArg (h.app d) (Prod.ext (idemCollapse_app_zero g _ fun l => ?_) rfl)
    exact (by decide : ∀ (z : Fin 1) (b : Fin 2), min ((1 : Fin 2).succAbove z) b = 0)
      (stdSimplex.asOrderHom s l) (stdSimplex.asOrderHom r l)
  have h₁ : (altSlice (ι₀ ≫ h)).δ 0 e₃ = (altSlice (ι₀ ≫ h)).δ 0 e₂ := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · ext d ⟨⟨g, s⟩, r⟩
      have hr : mins.app d ((stdSimplex.δ (0 : Fin 2)).app d s, r) = r :=
        SSet.stdSimplex.ext _ _ fun l =>
          (by decide : ∀ (z : Fin 1) (b : Fin 2), min ((0 : Fin 2).succAbove z) b = b)
            (stdSimplex.asOrderHom s l) (stdSimplex.asOrderHom r l)
      exact congrArg (h.app d) (Prod.ext (congrArg (fun t => idemCollapse.app d (g, t)) hr) hr.symm)
    · ext d s
      have key : (stdSimplex.δ (0 : Fin 2)).app d s = endSimplex d 1 :=
        SSet.stdSimplex.ext _ _ fun l =>
          (by decide : ∀ z : Fin 1, (0 : Fin 2).succAbove z = 1) (stdSimplex.asOrderHom s l)
      let g := idemShape.{u}.map (SimplexCategory.const d.unop ⦋0⦌ 0).op idemVertex
      exact ((congrArg (fun w => h.app d (g, w)) key).trans
        (congrArg (fun φ : idemShape.{u} ⟶ C => φ.app d g) hx)).symm
  obtain ⟨σ, σ₀, σ₁⟩ := exists_boundary_one (altSlice.coconeVertex h x hx)
    ((altSlice (ι₀ ≫ h)).δ 1 e₂)
  obtain ⟨e₁⟩ := (boundary_one_extension_iff σ).1 (hs 0 σ σ₀)
  rw [σ₀, σ₁] at e₁
  let E₂ : Edge ((altSlice (ι₀ ≫ h)).δ 1 e₂) ((altSlice (ι₀ ≫ h)).δ 0 e₂) := Edge.mk e₂ rfl rfl
  let E₃ : Edge (altSlice.coconeVertex h x hx) ((altSlice (ι₀ ≫ h)).δ 0 e₂) := Edge.mk e₃ h₀ h₁
  obtain ⟨τ, hτ₀, hτ⟩ := exists_boundary_two e₁ E₂ E₃
  obtain ⟨t⟩ := hτ.1 (hs 1 τ hτ₀)
  let F := altSlice.forget (ι₀ ≫ h)
  have hc : F.app _ (altSlice.coconeVertex h x hx) = x := yonedaEquiv_const x
  have hm : F.app _ ((altSlice (ι₀ ≫ h)).δ 1 e₂) = (ι₀ ≫ h).app _ idemVertex := by
    refine (SSet.δ_naturality_apply F (1 : Fin 2) e₂).trans ?_
    change C.δ 1 (SSet.yonedaEquiv a) = _
    refine (SSet.δ_naturality_apply _ _ _).symm.trans ?_
    exact congrArg (h.app _) (Prod.ext (InfinityCat.const_app_vertex idemVertex
        ((Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))))
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  have hr : F.app _ ((altSlice (ι₀ ≫ h)).δ 0 e₂) = x := by
    rw [← h₁]
    refine (SSet.δ_naturality_apply F (0 : Fin 2) e₃).trans ?_
    change C.δ 0 (SSet.yonedaEquiv (SSet.const x)) = _
    exact (SSet.δ_naturality_apply (SSet.const x : (Δ[1] : SSet.{u}) ⟶ C) (0 : Fin 2)
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm.trans (InfinityCat.const_app_vertex x _)
  refine ⟨{ i := Truncated.HomotopyCategory.homMk ((e₁.map F).ofEq hc hm).toTruncated
            r := Truncated.HomotopyCategory.homMk ((E₂.map F).ofEq hm hr).toTruncated
            retract := ?_ }, ?_⟩
  · refine (Truncated.HomotopyCategory.homMk_comp_homMk (((t.map F).ofEq rfl rfl rfl :
        Edge.CompStruct ((e₁.map F).ofEq hc hm) ((E₂.map F).ofEq hm hr)
          ((E₃.map F).ofEq hc hr))).toTruncated
      (e₀₂ := ((E₃.map F).ofEq hc hr).toTruncated)).trans ?_
    refine Eq.trans ?_ (Truncated.HomotopyCategory.homMk_id _)
    refine congrArg (fun e : Edge x x => Truncated.HomotopyCategory.homMk e.toTruncated)
      (Edge.ext ?_ : (E₃.map F).ofEq hc hr = Edge.id x)
    exact InfinityCat.const_app_edge x (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  · refine homMk_comp_homMk_of_sliceEdge e₁ _ _ _ rfl ?_ ?_ rfl
    · change h.app (op ⦋1⦌) _ = h.app (op ⦋1⦌) _
      exact congrArg (h.app (op ⦋1⦌)) (Prod.ext
        (InfinityCat.const_app_edge idemVertex (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
    · change h.app (op ⦋1⦌) _ = h.app (op ⦋1⦌) _
      refine congrArg (h.app (op ⦋1⦌)) (Prod.ext idemCollapse_idemVertex_edge ?_)
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

end FoundationalLemmas.StableSpectra
