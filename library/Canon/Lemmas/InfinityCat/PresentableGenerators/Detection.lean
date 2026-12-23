import Canon.Lemmas.InfinityCat.CompactObjects.CommaComponents
import Canon.Lemmas.InfinityCat.CompactObjects.SquareLinks
import Canon.Lemmas.InfinityCat.GenerationDetects.Colimits
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.OverSliceColimit
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Sets of objects that detect invertible edges

A set of objects of a quasicategory detects invertible edges if an edge with which composition
is an equivalence on the mapping spaces out of each of them is invertible.  If composition with
an edge is an equivalence on the maps out of both its ends, the edge is invertible, so a set
that generates the quasicategory under colimits detects invertible edges.

## Main definitions and results

* `InfinityCat.DetectsInvertible`: the property.
* `InfinityCat.isInvertibleEdge_of_solvesBoxes`: the criterion at the two ends.
* `InfinityCat.DetectsInvertible.of_closure`, `InfinityCat.DetectsInvertible.of_generates`,
  `InfinityCat.IsPresentable.exists_detecting`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open HomInitial (endMap)

variable {C : SSet.{u}}

/-- A set of objects detects invertible edges: an edge over which the slices under all its
members have extensions of sections is invertible. -/
def DetectsInvertible (S : Set (C _⦋0⦌)) : Prop :=
  ∀ ⦃a b : C _⦋0⦌⦄ (e : Edge a b),
    (∀ s ∈ S, SolvesBoxes (altSlice.forget (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C))
      (SSet.yonedaEquiv.symm e.edge)) → IsInvertibleEdge e

variable [Quasicategory C]

omit [Quasicategory C] in
/-- A vertex of the slice under an object, as the vertex of an edge out of it. -/
theorem exists_eq_coconeVertexOf_constEdge {d : C _⦋0⦌}
    (s : (altSlice (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    ∃ (x : C _⦋0⦌) (a : Edge d x),
      s = altSlice.coconeVertexOf (constEdge Δ[0] a) x (ι₀_constEdge a) (ι₁_constEdge a) := by
  obtain ⟨h, x, hp, hx, rfl⟩ := altSlice.exists_eq_coconeVertexOf s
  let a : Edge d x := (MapEdge.component h hp hx (stdSimplex.obj₀Equiv.symm 0)).ofEq
    (const_app_zero d _) (const_app_zero x _)
  refine ⟨x, a, ?_⟩
  congr 1
  exact eq_constEdge h a rfl

/-- Morphisms out of `d` lift along an edge that has the extension property at `d`. -/
theorem exists_lift_of_solvesBoxes {d x y : C _⦋0⦌} (e : Edge x y)
    (hd : SolvesBoxes (altSlice.forget (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C))
      (SSet.yonedaEquiv.symm e.edge)) (b : Edge d y) :
    ∃ a : Edge d x, edgeClass a ≫ edgeClass e = edgeClass b := by
  let π := altSlice.forget (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)
  let t := altSlice.coconeVertexOf (constEdge Δ[0] b) y (ι₀_constEdge b)
    (ι₁_constEdge b)
  have ht : π.app _ t = y := SSet.yonedaEquiv_const _
  let none_ : Δ[1] ⊗ ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶
      altSlice (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) :=
    { app := fun d => ↾fun z => z.2.2.elim
      naturality := fun _ _ _ => by ext z; exact z.2.2.elim }
  obtain ⟨l, -, hlb, hl⟩ := hd (⊥ : (Δ[0] : SSet.{u}).Subcomplex) none_ (SSet.const t)
    (by ext d z; exact z.2.2.elim)
    (by
      rw [const_comp, lift_fst_assoc, const_comp, SSet.Edge.yonedaEquiv_symm_app_one]
      exact congrArg SSet.const ht)
    (by ext d z; exact z.2.elim)
  let σ : Δ[1] ⟶ altSlice (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C) :=
    CartesianMonoidalCategory.lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ l
  have hσ : σ ≫ π = SSet.yonedaEquiv.symm e.edge := by
    rw [Category.assoc, hl, lift_fst_assoc, Category.id_comp]
  let E₀ := SSet.Edge.mk' (SSet.yonedaEquiv σ)
  have hE₀ : SSet.yonedaEquiv.symm E₀.edge = σ := Equiv.symm_apply_apply _ _
  have h₀ := SSet.Edge.yonedaEquiv_symm_app_zero E₀
  have h₁ := SSet.Edge.yonedaEquiv_symm_app_one E₀
  rw [hE₀] at h₀ h₁
  have hend : σ.app _ (stdSimplex.obj₀Equiv.symm 1) = t := by
    refine Eq.trans ?_ ((congrArg (fun ψ : Δ[0] ⟶ _ => ψ.app _ (stdSimplex.obj₀Equiv.symm 0))
      hlb).trans (const_app_zero _ _))
    exact congrArg (l.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)
      (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _))
  obtain ⟨x', a, ha⟩ := exists_eq_coconeVertexOf_constEdge (σ.app _ (stdSimplex.obj₀Equiv.symm 0))
  obtain rfl : x' = x := by
    refine Eq.trans ?_ ((congrArg (fun ψ : Δ[1] ⟶ C => ψ.app _ (stdSimplex.obj₀Equiv.symm 0))
      hσ).trans (SSet.Edge.yonedaEquiv_symm_app_zero e))
    exact ((congrArg (π.app _) ha).trans (SSet.yonedaEquiv_const _)).symm
  let E : Edge (altSlice.coconeVertexOf (constEdge Δ[0] a) _ (ι₀_constEdge a) (ι₁_constEdge a)) t :=
    E₀.ofEq (h₀.symm.trans ha) (h₁.symm.trans hend)
  refine ⟨a, (constCls_comp_iff a e b).1 ?_⟩
  exact altSlice.cls_comp_constCls_eq_of_edge (ι₀_constEdge a) (ι₁_constEdge a)
    (ι₀_constEdge b) (ι₁_constEdge b) E e
    ((congrArg SSet.yonedaEquiv hσ).trans (Equiv.apply_symm_apply _ _))

/-- An edge with the extension property at its target has a right inverse. -/
theorem exists_rightInverse_of_solvesBoxes {x y : C _⦋0⦌} (e : Edge x y)
    (hy : SolvesBoxes (altSlice.forget (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C))
      (SSet.yonedaEquiv.symm e.edge)) :
    ∃ a : Edge y x, edgeClass a ≫ edgeClass e = edgeClass (Edge.id y) :=
  exists_lift_of_solvesBoxes e hy (Edge.id y)

/-- Composition with an edge that has the extension property at `d` is injective on the
morphisms out of `d`. -/
theorem edgeClass_eq_of_solvesBoxes {d x y : C _⦋0⦌} (e : Edge x y)
    (hd : SolvesBoxes (altSlice.forget (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C))
      (SSet.yonedaEquiv.symm e.edge)) (a₁ a₂ : Edge d x)
    (h : edgeClass a₁ ≫ edgeClass e = edgeClass a₂ ≫ edgeClass e) :
    edgeClass a₁ = edgeClass a₂ := by
  let S := altSlice (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)
  let π := altSlice.forget (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C)
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq (edgeClass a₁ ≫ edgeClass e)
  let v : ∀ {z : C _⦋0⦌}, Edge d z → S _⦋0⦌ := fun {z} a =>
    altSlice.coconeVertexOf (constEdge Δ[0] a) z (ι₀_constEdge a) (ι₁_constEdge a)
  obtain ⟨E₁, hE₁⟩ := altSlice.exists_edge_of_cls_comp_constCls_eq (ι₀_constEdge a₁)
    (ι₁_constEdge a₁) (ι₀_constEdge f) (ι₁_constEdge f) e ((constCls_comp_iff a₁ e f).2 hf.symm)
  obtain ⟨E₂, hE₂⟩ := altSlice.exists_edge_of_cls_comp_constCls_eq (ι₀_constEdge a₂)
    (ι₁_constEdge a₂) (ι₀_constEdge f) (ι₁_constEdge f) e
    ((constCls_comp_iff a₂ e f).2 (h.symm.trans hf.symm))
  let σ₁ : Δ[1] ⟶ S := SSet.yonedaEquiv.symm E₁.edge
  let σ₂ : Δ[1] ⟶ S := SSet.yonedaEquiv.symm E₂.edge
  have hπ : ∀ E : S _⦋1⦌, SSet.yonedaEquiv E.1.2 = e.edge →
      SSet.yonedaEquiv.symm E ≫ π = SSet.yonedaEquiv.symm e.edge := fun E hE => by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hE
  obtain ⟨G, hG₀, hG₁, -⟩ := exists_glueEnds (⊥ : (Δ[1] : SSet.{u}).Subcomplex)
    (fst _ Δ[1] ≫ Subcomplex.isInitialBot.to S) σ₁ σ₂
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
  have hr : Subcomplex.range ((Δ[1] : SSet.{u}) ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) ≤
      (⊥ : (Δ[1] : SSet.{u}).Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) := by
    rintro m _ ⟨⟨t, ⟨z, hz⟩⟩, rfl⟩
    exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hz)
  let A : Δ[1] ⊗ ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ S :=
    Subcomplex.lift _ hr ≫ G
  obtain ⟨l, hla, hlb, hl⟩ := hd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) A (SSet.const (v f)) (by
      ext m ⟨t, ⟨z, hz⟩⟩
      obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary hz
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact (congrArg (π.app m) (hG₀ m _ rfl)).trans
          (congrArg (fun ψ : Δ[1] ⟶ C => ψ.app m t) (hπ _ hE₁))
      · exact (congrArg (π.app m) (hG₁ m _ rfl)).trans
          (congrArg (fun ψ : Δ[1] ⟶ C => ψ.app m t) (hπ _ hE₂)))
    (by
      rw [const_comp, lift_fst_assoc, const_comp, SSet.Edge.yonedaEquiv_symm_app_one]
      exact congrArg SSet.const (SSet.yonedaEquiv_const _))
    (by
      ext m ⟨z, hz⟩
      obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary hz
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact (hG₀ m _ rfl).trans ((app_endSimplex σ₁ m 1 (endSimplex m 0)).trans
          (congrArg (fun q : S _⦋0⦌ => (SSet.const q : Δ[1] ⟶ S).app m (endSimplex m 0))
            (SSet.Edge.yonedaEquiv_symm_app_one E₁)))
      · exact (hG₁ m _ rfl).trans ((app_endSimplex σ₂ m 1 (endSimplex m 1)).trans
          (congrArg (fun q : S _⦋0⦌ => (SSet.const q : Δ[1] ⟶ S).app m (endSimplex m 1))
            (SSet.Edge.yonedaEquiv_symm_app_one E₂))))
  let τ : Δ[1] ⟶ S := endMap 0 Δ[1] ≫ l
  let E₀ := SSet.Edge.mk' (SSet.yonedaEquiv τ)
  have hE₀ : SSet.yonedaEquiv.symm E₀.edge = τ := Equiv.symm_apply_apply _ _
  have h₀ := SSet.Edge.yonedaEquiv_symm_app_zero E₀
  have h₁ := SSet.Edge.yonedaEquiv_symm_app_one E₀
  rw [hE₀] at h₀ h₁
  have hτ : ∀ i : Fin 2, τ.app _ (stdSimplex.obj₀Equiv.symm i) =
      A.app _ (stdSimplex.obj₀Equiv.symm 0, ⟨stdSimplex.obj₀Equiv.symm i,
        by simp [boundary_obj_eq_univ]⟩) := fun i => by
    refine Eq.trans (congrArg (l.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) rfl))
      (congrArg (fun ψ => ψ.app (op ⦋0⦌) ((stdSimplex.obj₀Equiv.symm 0,
        ⟨stdSimplex.obj₀Equiv.symm i, by simp [boundary_obj_eq_univ]⟩) :
          (Δ[1] ⊗ ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u})) _⦋0⦌)) hla)
  have e₀ : τ.app _ (stdSimplex.obj₀Equiv.symm 0) = v a₁ := (hτ 0).trans
    ((hG₀ _ _ (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans
      (SSet.Edge.yonedaEquiv_symm_app_zero E₁))
  have e₁ : τ.app _ (stdSimplex.obj₀Equiv.symm 1) = v a₂ := (hτ 1).trans
    ((hG₁ _ _ (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans
      (SSet.Edge.yonedaEquiv_symm_app_zero E₂))
  have hτπ : τ ≫ π = SSet.const x := by
    rw [Category.assoc, hl, lift_fst_assoc, const_comp, SSet.Edge.yonedaEquiv_symm_app_zero]
  have key := altSlice.cls_comp_constCls_eq_of_edge (ι₀_constEdge a₁) (ι₁_constEdge a₁)
    (ι₀_constEdge a₂) (ι₁_constEdge a₂) (E₀.ofEq (h₀.symm.trans e₀) (h₁.symm.trans e₁))
    (Edge.id x) ((congrArg SSet.yonedaEquiv hτπ).trans (SSet.yonedaEquiv_const_one x))
  have := (constCls_comp_iff a₁ (Edge.id x) a₂).1 key
  rw [← this]
  exact (Category.comp_id _).symm.trans
    (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _).symm)

/-- **An edge with the extension property at both ends is invertible.** -/
theorem isInvertibleEdge_of_solvesBoxes {x y : C _⦋0⦌} (e : Edge x y)
    (hx : SolvesBoxes (altSlice.forget (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
      (SSet.yonedaEquiv.symm e.edge))
    (hy : SolvesBoxes (altSlice.forget (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C))
      (SSet.yonedaEquiv.symm e.edge)) : IsInvertibleEdge e := by
  obtain ⟨a, ha⟩ := exists_rightInverse_of_solvesBoxes e hy
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (edgeClass e ≫ edgeClass a)
  have hid : ∀ z : C _⦋0⦌, edgeClass (Edge.id z) = 𝟙 _ := fun z =>
    Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj C) z
  rw [hid] at ha
  have hce : edgeClass c = edgeClass (Edge.id x) := by
    refine edgeClass_eq_of_solvesBoxes e hx c (Edge.id x) ?_
    rw [hid, Category.id_comp, show edgeClass c = _ from hc, Category.assoc, ha, Category.comp_id]
  have : IsIso (edgeClass e) := ⟨⟨edgeClass a, hc.symm.trans (hce.trans (hid x)), ha⟩⟩
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk e this
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- A set detects invertible edges if every set of objects that contains it and is closed under
colimits of the shapes with the property `W` contains every object. -/
theorem DetectsInvertible.of_closure {S : Set (C _⦋0⦌)} (W : SSet.{u} → Prop)
    (hgen : ∀ P : Set (C _⦋0⦌), S ⊆ P →
      (∀ K, W K → ∀ (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌), IsColimitCocone h x →
        (∀ k, (ι₀ ≫ h).app _ k ∈ P) → x ∈ P) → ∀ x, x ∈ P) :
    DetectsInvertible S := fun a b e he => by
  have h := hgen {d | SolvesBoxes (altSlice.forget (SSet.const d : (Δ[0] : SSet.{u}) ⟶ C))
      (SSet.yonedaEquiv.symm e.edge)} he
    fun K _ h x hh hk => solvesBoxes_of_isColimitCocone hh hk
  exact isInvertibleEdge_of_solvesBoxes e (h a) (h b)

/-- A set that generates under colimits detects invertible edges. -/
theorem DetectsInvertible.of_generates {S : Set (C _⦋0⦌)}
    (hgen : ∀ x : C _⦋0⦌, ∃ (K : SSet.{u}) (h : K ⊗ Δ[1] ⟶ C),
      IsColimitCocone h x ∧ ∀ k, (ι₀ ≫ h).app _ k ∈ S) : DetectsInvertible S :=
  DetectsInvertible.of_closure (fun _ => True) fun _ hSP hP x =>
    let ⟨K, h, hh, hk⟩ := hgen x
    hP K trivial h x hh fun k => hSP (hk k)

/-- A presentable quasicategory has a small set of compact objects that detects invertible
edges. -/
theorem IsPresentable.exists_detecting (hC : SSet.IsPresentable.{w} C) :
    ∃ (κ : Cardinal.{w}) (S : Set (C _⦋0⦌)), κ.IsRegular ∧ Small.{w} S ∧
      (∀ s ∈ S, SSet.IsCardinalCompact.{w} κ s) ∧ DetectsInvertible S := by
  obtain ⟨κ, S, hκ, hS, hcpt, hgen⟩ := hC.2.2.2
  refine ⟨κ, S, hκ, hS, hcpt, DetectsInvertible.of_generates fun x => ?_⟩
  obtain ⟨K, -, p, c, hp, hc, hx⟩ := hgen x
  refine ⟨K, coconeCylinder c, hx ▸ isColimitCocone_of_sset hc, fun k => ?_⟩
  rw [ι₀_coconeCylinder]
  exact hp k

end InfinityCat
