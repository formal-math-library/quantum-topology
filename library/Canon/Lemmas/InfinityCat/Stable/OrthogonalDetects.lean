import Canon.Lemmas.InfinityCat.Limits.LimitHomotopyCategory
import Canon.Lemmas.InfinityCat.Limits.PullbackSquareFactor
import Canon.Lemmas.InfinityCat.PresentableGenerators.Detection
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.Stable.SquareCylinder
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner
import Canon.Lemmas.InfinityCat.Stable.SquareTransfer
import Canon.Lemmas.InfinityCat.Stable.ZeroSuspension
import Canon.Lemmas.InfinityCat.Stable.FibreSuspension
import Canon.Lemmas.InfinityCat.WeakPushout
import Canon.Lemmas.Quasicategory.SliceUnderApex
import Canon.Lemmas.SSet.HomSpaceKanComplex

/-!
# Orthogonality detects invertible edges in a stable ∞-category

If composition with an edge `a ⟶ b` is an equivalence on the maps out of `s`, the maps from `s`
into the limit of a cospan `a ⟶ b ⟵ t` with `t` final are unique up to homotopy.  So, in a stable
∞-category, objects out of whose reach only zero objects lie detect invertible edges: the fibre of
such an edge is zero, and then so is its cofibre.

See more: Lurie, *Higher algebra*, Section 1.1.2.

## Main results

* `InfinityCat.subsingleton_hom_of_solvesBoxes`: maps into the limit of such a cospan.
* `InfinityCat.exists_comp_top_eq_id`, `InfinityCat.exists_right_comp_eq_id`: one-sided inverses
  from pullback and pushout squares with zero corners.
* `InfinityCat.detectsInvertible_of_orthogonal`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open MapEdge (cls component)
open HomInitial (endMap)
open Truncated.HomotopyCategory (homMk)

variable {C : SSet.{u}} [Quasicategory C]

/-- Over a cospan `a ⟶ b ⟵ t` with `t` final, cones out of an object at which composition with
`a ⟶ b` is an equivalence have equal classes. -/
theorem cls_eq_of_solvesBoxes {s a b t : C _⦋0⦌} {e : Edge a b} {g : Edge t b}
    (ht : IsStronglyFinal t)
    (hs : SolvesBoxes (altSlice.forget (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C))
      (SSet.yonedaEquiv.symm e.edge))
    (d₁ d₂ : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ C) (k₁ : ι₀ ≫ d₁ = SSet.const s)
    (l₁ : ι₁ ≫ d₁ = hornCospan e g) (k₂ : ι₀ ≫ d₂ = SSet.const s)
    (l₂ : ι₁ ≫ d₂ = hornCospan e g) : cls d₁ k₁ l₁ = cls d₂ k₂ l₂ := by
  let K : SSet.{u} := (Λ[2, 2] : SSet.{u})
  let p : K ⟶ C := hornCospan e g
  let S := altSlice (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)
  let π := altSlice.forget (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)
  have hpe : horn₂₂.ι₀₂ ≫ p = SSet.yonedaEquiv.symm e.edge := horn₂₂.isPushout.inl_desc _ _ _
  have hpg : horn₂₂.ι₁₂ ≫ p = SSet.yonedaEquiv.symm g.edge := horn₂₂.isPushout.inr_desc _ _ _
  let f₁ : K ⟶ S := altSlice.lift (snd Δ[0] K ▷ Δ[1] ≫ d₁) p
    (by rw [ι₀_comp_assoc, k₁, comp_const, comp_const]) (by rw [ι₁_comp_assoc, l₁])
  let f₂ : K ⟶ S := altSlice.lift (snd Δ[0] K ▷ Δ[1] ≫ d₂) p
    (by rw [ι₀_comp_assoc, k₂, comp_const, comp_const]) (by rw [ι₁_comp_assoc, l₂])
  have hf₁ : f₁ ≫ π = p := altSlice.lift_forget' _ _ _ _
  have hf₂ : f₂ ≫ π = p := altSlice.lift_forget' _ _ _ _
  let u₁ : Δ[1] ⟶ S := horn₂₂.ι₁₂ ≫ f₁
  let u₂ : Δ[1] ⟶ S := horn₂₂.ι₁₂ ≫ f₂
  have hu₁ : u₁ ≫ π = SSet.yonedaEquiv.symm g.edge := by rw [Category.assoc, hf₁, hpg]
  have hu₂ : u₂ ≫ π = SSet.yonedaEquiv.symm g.edge := by rw [Category.assoc, hf₂, hpg]
  -- an edge between the starts over the degenerate edge at `t`
  obtain ⟨α, hα, hα₀, hα₁⟩ : ∃ α : Δ[1] ⟶ S, α ≫ π = SSet.const t ∧
      α.app _ (stdSimplex.obj₀Equiv.symm 0) = u₁.app _ (stdSimplex.obj₀Equiv.symm 0) ∧
      α.app _ (stdSimplex.obj₀Equiv.symm 1) = u₂.app _ (stdSimplex.obj₀Equiv.symm 0) := by
    have hzero : ∀ u : Δ[1] ⟶ S, u ≫ π = SSet.yonedaEquiv.symm g.edge →
        ∃ a : Edge s t, u.app _ (stdSimplex.obj₀Equiv.symm 0) =
          altSlice.coconeVertexOf (constEdge Δ[0] a) t (ι₀_constEdge a) (ι₁_constEdge a) :=
      fun u hu => by
        obtain ⟨x', a, ha⟩ :=
          exists_eq_coconeVertexOf_constEdge (u.app _ (stdSimplex.obj₀Equiv.symm 0))
        obtain rfl : x' = t := by
          refine Eq.trans ?_ ((congrArg (fun ψ : Δ[1] ⟶ C =>
            ψ.app _ (stdSimplex.obj₀Equiv.symm 0)) hu).trans
              (SSet.Edge.yonedaEquiv_symm_app_zero g))
          exact ((congrArg (π.app _) ha).trans (SSet.yonedaEquiv_const _)).symm
        exact ⟨a, ha⟩
    obtain ⟨a₁, ha₁⟩ := hzero u₁ hu₁
    obtain ⟨a₂, ha₂⟩ := hzero u₂ hu₂
    obtain ⟨σ⟩ := ht.nonempty_compStruct a₁ (Edge.id t) a₂
    obtain ⟨E, hE⟩ := altSlice.exists_edge_of_cls_comp_constCls_eq (ι₀_constEdge a₁)
      (ι₁_constEdge a₁) (ι₀_constEdge a₂) (ι₁_constEdge a₂) (Edge.id t) (constCls_comp σ)
    refine ⟨SSet.yonedaEquiv.symm E.edge, ?_, ?_, ?_⟩
    · refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hE.trans (SSet.yonedaEquiv_const_one t).symm
    · exact (SSet.Edge.yonedaEquiv_symm_app_zero E).trans ha₁.symm
    · exact (SSet.Edge.yonedaEquiv_symm_app_one E).trans ha₂.symm
  have bdry : ∀ {m : SimplexCategoryᵒᵖ} (z : (∂Δ[1] : SSet.{u}).obj m),
      z.1 = endSimplex m 0 ∨ z.1 = endSimplex m 1 := fun z => by
    obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary z.2
    fin_cases i
    exacts [Or.inl hi, Or.inr hi]
  have ends₀ : ∀ {Z : SSet.{u}} (v₁ v₂ : Z ⟶ S) {m : SimplexCategoryᵒᵖ}
      (z : (∂Δ[1] : SSet.{u}).obj m) (w : Z.obj m), z.1 = endSimplex m 0 →
      (SSet.HomSpaceKan.ends v₁ v₂).app m (z, w) = v₁.app m w := fun v₁ v₂ m z w h =>
    if_pos ((congrArg (fun q => stdSimplex.asOrderHom q 0) h).trans rfl)
  have ends₁ : ∀ {Z : SSet.{u}} (v₁ v₂ : Z ⟶ S) {m : SimplexCategoryᵒᵖ}
      (z : (∂Δ[1] : SSet.{u}).obj m) (w : Z.obj m), z.1 = endSimplex m 1 →
      (SSet.HomSpaceKan.ends v₁ v₂).app m (z, w) = v₂.app m w := fun v₁ v₂ m z w h =>
    if_neg fun h' => absurd (((congrArg (fun q => stdSimplex.asOrderHom q 0) h).trans rfl :
      stdSimplex.asOrderHom z.1 0 = (1 : Fin 2)).symm.trans h') (by decide)
  -- the homotopy over the edge out of `t`
  obtain ⟨L, hLπ, hLu, hLv⟩ := (altSlice.leftFibrations_forget
      (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C)).exists_homotopy_lift
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι (snd _ _ ≫ SSet.yonedaEquiv.symm g.edge)
    (SSet.HomSpaceKan.ends u₁ u₂) α
    (by
      ext m ⟨z, w⟩
      rcases bdry z with h | h
      · exact (congrArg (π.app m) (ends₀ u₁ u₂ z w h)).trans
          (congrArg (fun ψ : Δ[1] ⟶ C => ψ.app m w) hu₁)
      · exact (congrArg (π.app m) (ends₁ u₁ u₂ z w h)).trans
          (congrArg (fun ψ : Δ[1] ⟶ C => ψ.app m w) hu₂))
    (by
      rw [hα, ι₀_snd_assoc, const_comp, SSet.Edge.yonedaEquiv_symm_app_zero])
    (by
      ext m z
      rcases bdry z with h | h
      · refine ((congrArg (α.app m) h).trans ?_).trans
          (ends₀ u₁ u₂ z ((ι₀ : (∂Δ[1] : SSet.{u}) ⟶ _).app m z).2 h).symm
        exact ((app_endSimplex α m 0 (endSimplex m 0)).trans
          (congrArg (fun q : S _⦋0⦌ => (SSet.const q : Δ[1] ⟶ S).app m (endSimplex m 0))
            hα₀)).trans (app_endSimplex u₁ m 0 (endSimplex m 0)).symm
      · refine ((congrArg (α.app m) h).trans ?_).trans
          (ends₁ u₁ u₂ z ((ι₀ : (∂Δ[1] : SSet.{u}) ⟶ _).app m z).2 h).symm
        exact ((app_endSimplex α m 1 (endSimplex m 0)).trans
          (congrArg (fun q : S _⦋0⦌ => (SSet.const q : Δ[1] ⟶ S).app m (endSimplex m 0))
            hα₁)).trans (app_endSimplex u₂ m 0 (endSimplex m 0)).symm)
  let β : Δ[1] ⟶ S := ι₁ ≫ L
  -- the homotopy over `e`
  let σ : ∀ Z W : SSet.{u}, Z ⊗ W ⟶ W ⊗ Z := fun Z W => lift (snd _ _) (fst _ _)
  obtain ⟨l, hla, hlb, hlπ⟩ := hs (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
    (σ _ _ ≫ SSet.HomSpaceKan.ends (horn₂₂.ι₀₂ ≫ f₁) (horn₂₂.ι₀₂ ≫ f₂)) β
    (by
      ext m ⟨w, z⟩
      rcases bdry z with h | h
      · exact (congrArg (π.app m) (ends₀ _ _ z w h)).trans
          (congrArg (fun ψ : Δ[1] ⟶ C => ψ.app m w)
            ((congrArg (horn₂₂.ι₀₂ ≫ ·) hf₁).trans hpe))
      · exact (congrArg (π.app m) (ends₁ _ _ z w h)).trans
          (congrArg (fun ψ : Δ[1] ⟶ C => ψ.app m w)
            ((congrArg (horn₂₂.ι₀₂ ≫ ·) hf₂).trans hpe)))
    (by
      rw [Category.assoc, hLπ, ι₁_snd_assoc, lift_fst_assoc, const_comp, const_comp,
        SSet.Edge.yonedaEquiv_symm_app_one, SSet.Edge.yonedaEquiv_symm_app_one])
    (by
      ext m z
      have hc : ∀ φ : K ⟶ S, (horn₂₂.ι₀₂ ≫ φ).app m
          ((SSet.const (stdSimplex.obj₀Equiv.symm 1) : (∂Δ[1] : SSet.{u}) ⟶ Δ[1]).app m z) =
          (horn₂₂.ι₁₂ ≫ φ).app m
            ((SSet.const (stdSimplex.obj₀Equiv.symm 1) : (∂Δ[1] : SSet.{u}) ⟶ Δ[1]).app m z) :=
        fun φ => congrArg (φ.app m) (Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => rfl))
      rcases bdry z with h | h
      · exact (ends₀ _ _ z _ h).trans ((hc f₁).trans
          ((ends₀ u₁ u₂ z _ h).symm.trans
            (congrArg (fun ψ => ψ.app m (ι₁.app m z)) hLu).symm))
      · exact (ends₁ _ _ z _ h).trans ((hc f₂).trans
          ((ends₁ u₁ u₂ z _ h).symm.trans
            (congrArg (fun ψ => ψ.app m (ι₁.app m z)) hLu).symm)))
  -- gluing over the cospan
  have hpo := horn₂₂.isPushout.{u}.map (tensorRight (Δ[1] : SSet.{u}))
  have hagree : stdSimplex.δ.{u} 0 ▷ Δ[1] ≫ l = stdSimplex.δ.{u} 0 ▷ Δ[1] ≫ σ _ _ ≫ L := by
    ext m ⟨o, w⟩
    have e₁ : (stdSimplex.δ.{u} (0 : Fin 2)).app m o =
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[1] ⟶ (Δ[1] : SSet.{u})).app m w :=
      SSet.stdSimplex.ext _ _ fun i => (congrArg (0 : Fin 2).succAbove
        (Subsingleton.elim (α := Fin 1) (stdSimplex.asOrderHom o i) 0))
    refine (congrArg (fun q => l.app m (q, w)) e₁).trans
      ((congrArg (fun ψ : Δ[1] ⟶ S => ψ.app m w) hlb).trans ?_)
    exact (congrArg (fun q => L.app m (w, q)) e₁).symm
  let H : K ⊗ Δ[1] ⟶ S := hpo.desc l (σ _ _ ≫ L) hagree
  have H₀₂ : horn₂₂.ι₀₂ ▷ Δ[1] ≫ H = l := hpo.inl_desc _ _ _
  have H₁₂ : horn₂₂.ι₁₂ ▷ Δ[1] ≫ H = σ _ _ ≫ L := hpo.inr_desc _ _ _
  have hH : H ≫ π = fst _ _ ≫ p := by
    refine hpo.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ π) H₀₂).trans
        (hlπ.trans ((congrArg (fst _ _ ≫ ·) hpe.symm).trans
          (whiskerRight_fst_assoc _ _ _).symm)))
    · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ π) H₁₂).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (σ _ _ ≫ ·) hLπ).trans
        ((lift_snd_assoc _ _ _).trans ((congrArg (fst _ _ ≫ ·) hpg.symm).trans
          (whiskerRight_fst_assoc _ _ _).symm)))
  have hside : ∀ (i : Fin 2) (f : K ⟶ S),
      (∀ m (w : (Δ[1] : SSet.{u}).obj m), l.app m (w, endSimplex m i) =
        (horn₂₂.ι₀₂ ≫ f).app m w) →
      (∀ m (w : (Δ[1] : SSet.{u}).obj m), L.app m (endSimplex m i, w) =
        (horn₂₂.ι₁₂ ≫ f).app m w) →
      CartesianMonoidalCategory.lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H = f := by
    intro i f hl hL
    refine horn₂₂.isPushout.hom_ext ?_ ?_
    · ext m w
      exact (congrArg (fun ψ => ψ.app m (w, endSimplex m i)) H₀₂).trans (hl m w)
    · ext m w
      exact (congrArg (fun ψ => ψ.app m (w, endSimplex m i)) H₁₂).trans (hL m w)
  have mem : ∀ m (i : Fin 2), endSimplex m i ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj m :=
    fun m i => (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])
  have H₀ : ι₀ ≫ H = f₁ := hside 0 f₁
    (fun m w => (congrArg (fun ψ => ψ.app m (w, ⟨_, mem m 0⟩)) hla).trans
      (ends₀ (horn₂₂.ι₀₂ ≫ f₁) (horn₂₂.ι₀₂ ≫ f₂) ⟨_, mem m 0⟩ w rfl))
    (fun m w => (congrArg (fun ψ => ψ.app m (⟨_, mem m 0⟩, w)) hLu).trans
      (ends₀ _ _ ⟨_, mem m 0⟩ w rfl))
  have H₁ : ι₁ ≫ H = f₂ := hside 1 f₂
    (fun m w => (congrArg (fun ψ => ψ.app m (w, ⟨_, mem m 1⟩)) hla).trans
      (ends₁ (horn₂₂.ι₀₂ ≫ f₁) (horn₂₂.ι₀₂ ≫ f₂) ⟨_, mem m 1⟩ w rfl))
    (fun m w => (congrArg (fun ψ => ψ.app m (⟨_, mem m 1⟩, w)) hLu).trans
      (ends₁ _ _ ⟨_, mem m 1⟩ w rfl))
  -- reading the homotopy as a square of classes
  obtain ⟨G, v, hG₀, hG₁, hG⟩ := altSlice.exists_lift_eq H
  obtain rfl : v = fst _ _ ≫ p := by
    rw [← hH, ← hG, altSlice.lift_forget']
  rw [← hG, altSlice.comp_lift] at H₀ H₁
  obtain ⟨e₀, -⟩ := altSlice.eq_of_lift_eq H₀
  obtain ⟨e₁, -⟩ := altSlice.eq_of_lift_eq H₁
  let τ : ∀ Z : SSet.{u}, Z ⟶ (Δ[0] : SSet.{u}) ⊗ Z := fun Z =>
    lift (stdSimplex.isTerminalObj₀.from Z) (𝟙 Z)
  let φ : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ C := τ _ ▷ Δ[1] ≫ G
  have hτ : ∀ (i : K ⟶ K ⊗ Δ[1]) (d : K ⊗ Δ[1] ⟶ C),
      ((Δ[0] : SSet.{u}) ◁ i) ▷ Δ[1] ≫ G = snd Δ[0] K ▷ Δ[1] ≫ d →
      i ▷ Δ[1] ≫ φ = d := fun i d hd => by
    have e : i ≫ τ _ = τ _ ≫ (Δ[0] : SSet.{u}) ◁ i :=
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [τ])
    rw [← comp_whiskerRight_assoc, e, comp_whiskerRight_assoc, hd, ← comp_whiskerRight_assoc,
      lift_snd, id_whiskerRight, Category.id_comp]
  have sq := MapEdge.cls_square φ (fst K Δ[1] ≫ SSet.const s) d₂ d₁ (fst K Δ[1] ≫ p)
    (f := SSet.const s) (g := SSet.const s) (g' := p) (k := p)
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) k₂ l₂ k₁ l₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
    (by rw [ι₀_comp_assoc, hG₀, comp_const, comp_const, comp_const])
    (hτ _ _ e₁) (hτ _ _ e₀)
    (by rw [ι₁_comp_assoc, hG₁, lift_snd_assoc, Category.id_comp])
  rw [MapEdge.cls_fst, MapEdge.cls_fst, Category.id_comp, Category.comp_id] at sq
  exact sq.symm

/-- **Maps into the limit of a cospan.**  If composition with `e : a ⟶ b` is an equivalence on the
maps out of `s` and `t` is final, the maps from `s` to the limit of `a ⟶ b ⟵ t` agree in the
homotopy category. -/
theorem subsingleton_hom_of_solvesBoxes {s a b t x : C _⦋0⦌} {e : Edge a b} {g : Edge t b}
    {h : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hh : IsFinalCone h x) (h₀ : ι₀ ≫ h = SSet.const x)
    (h₁ : ι₁ ≫ h = hornCospan e g) (ht : IsStronglyFinal t)
    (hs : SolvesBoxes (altSlice.forget (SSet.const s : (Δ[0] : SSet.{u}) ⟶ C))
      (SSet.yonedaEquiv.symm e.edge)) : Subsingleton (hoObj s ⟶ hoObj x) := by
  refine ⟨fun c₁ c₂ => ?_⟩
  obtain ⟨u₁, rfl⟩ := TwoCells.exists_homMk_eq c₁
  obtain ⟨u₂, rfl⟩ := TwoCells.exists_homMk_eq c₂
  obtain ⟨d₁, k₁, l₁, hd₁⟩ := MapEdge.exists_cls_eq (constCls _ u₁ ≫ cls h h₀ h₁)
  obtain ⟨d₂, k₂, l₂, hd₂⟩ := MapEdge.exists_cls_eq (constCls _ u₂ ≫ cls h h₀ h₁)
  exact hh.homMk_eq_of_constCls_comp_eq h₀ h₁ u₁ u₂
    (hd₁.symm.trans ((cls_eq_of_solvesBoxes ht hs d₁ d₂ k₁ l₁ k₂ l₂).trans hd₂))

/-- The upper edge of a pullback square with final lower right corner has a right inverse in the
homotopy category. -/
theorem exists_comp_top_eq_id {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hz : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (h₁₁ : IsHomTerminal C (z.app _ (unitSquareVertex 1 1)))
    (hz₀₁ : IsHomTerminal C (z.app _ (unitSquareVertex 0 1))) {a b : C _⦋0⦌} (e : Edge a b)
    (he : z.app _ (unitSquareEdge 0 0 1 0).edge = e.edge) :
    ∃ k : hoObj b ⟶ hoObj a, k ≫ homMk e.toTruncated = 𝟙 _ := by
  have ha : z.app _ (unitSquareVertex 0 0) = a :=
    ((unitSquareEdge 0 0 1 0).map z).src_eq.symm.trans ((congrArg (C.δ 1) he).trans e.src_eq)
  have hb : z.app _ (unitSquareVertex 1 0) = b :=
    ((unitSquareEdge 0 0 1 0).map z).tgt_eq.symm.trans ((congrArg (C.δ 0) he).trans e.tgt_eq)
  subst ha hb
  obtain rfl : e = (unitSquareEdge 0 0 1 0).map z := Edge.ext he.symm
  have h₁₁' := (isStronglyFinal_iff_isHomTerminal _).2 h₁₁
  obtain ⟨d⟩ := h₁₁'.nonempty_edge (z.app _ (unitSquareVertex 1 0))
  obtain ⟨n⟩ := ((isStronglyFinal_iff_isHomTerminal _).2 hz₀₁).nonempty_edge
    (z.app _ (unitSquareVertex 1 0))
  obtain ⟨k, hk, -⟩ := exists_comp_top_eq_and_comp_left_eq hz (𝟙 _) (homMk n.toTruncated) (by
    obtain ⟨p, hp⟩ := TwoCells.exists_homMk_eq (E := C)
      (homMk n.toTruncated ≫ homMk ((unitSquareEdge 0 1 1 1).map z).toTruncated)
    obtain ⟨σ⟩ := h₁₁'.nonempty_compStruct ((unitSquareEdge 1 0 1 1).map z)
      (Edge.id _) p
    refine (Category.id_comp _).trans (Eq.trans ?_ hp)
    refine Eq.trans ?_ (Truncated.HomotopyCategory.homMk_comp_homMk σ.toTruncated)
    exact (Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _).symm))
  exact ⟨k, hk⟩

/-- The right edge of a pushout square with initial left corners has a left inverse in the
homotopy category. -/
theorem exists_right_comp_eq_id {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hz : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (h₀₀ : IsHomInitial C (z.app _ (unitSquareVertex 0 0)))
    (h₀₁ : IsHomInitial C (z.app _ (unitSquareVertex 0 1))) :
    ∃ m, homMk ((unitSquareEdge 1 0 1 1).map z).toTruncated ≫ m = 𝟙 _ := by
  obtain ⟨n⟩ := h₀₁.nonempty_edge (z.app _ (unitSquareVertex 1 0))
  let top := (unitSquareEdge 0 0 1 0).map z
  let left := (unitSquareEdge 0 0 0 1).map z
  have := subsingleton_hom_of_isHomInitial h₀₀ (z.app _ (unitSquareVertex 1 0))
  obtain ⟨τ₁⟩ := (TwoCells.nonempty_compStruct_iff left n top).2 (this.elim _ _)
  obtain ⟨τ₂⟩ := (TwoCells.nonempty_compStruct_iff top (Edge.id _) top).2 (this.elim _ _)
  obtain ⟨z', h₁, h₂⟩ := exists_square_map τ₁ τ₂
  have etop : ((unitSquareEdge 0 0 1 0).map z').edge = top.edge :=
    ((unitSquareTriangle 1 0).map z').d₂.symm.trans ((congrArg (C.δ 2) h₂).trans τ₂.d₂)
  have eleft : ((unitSquareEdge 0 0 0 1).map z').edge = left.edge :=
    ((unitSquareTriangle 0 1).map z').d₂.symm.trans ((congrArg (C.δ 2) h₁).trans τ₁.d₂)
  have eright : ((unitSquareEdge 1 0 1 1).map z').edge =
      (Edge.id (z.app _ (unitSquareVertex 1 0))).edge :=
    ((unitSquareTriangle 1 0).map z').d₀.symm.trans ((congrArg (C.δ 0) h₂).trans τ₂.d₀)
  have hx : z'.app _ (unitSquareVertex 1 1) = z.app _ (unitSquareVertex 1 0) :=
    ((unitSquareEdge 1 0 1 1).map z').tgt_eq.symm.trans
      ((congrArg (C.δ 0) eright).trans (Edge.id _).tgt_eq)
  have hp : ι₀ ≫ spanCollapse ≫ z' = ι₀ ≫ spanCollapse ≫ z := by
    rw [ι₀_spanCollapse_comp, ι₀_spanCollapse_comp]
    refine horn₂₀.isPushout.hom_ext ?_ ?_
    · rw [hornSpan, hornSpan, horn₂₀.isPushout.inl_desc, horn₂₀.isPushout.inl_desc, etop]
    · rw [hornSpan, hornSpan, horn₂₀.isPushout.inr_desc, horn₂₀.isPushout.inr_desc, eleft]
  have c₁ : ι₁ ≫ spanCollapse ≫ z' = SSet.const (z.app _ (unitSquareVertex 1 0)) :=
    (ι₁_spanCollapse_comp z').trans (congrArg SSet.const hx)
  obtain ⟨u, hu⟩ := ((isPushoutSquare_iff_isColimitCocone z).1 hz).exists_cls_comp_constCls_eq
    rfl (ι₁_spanCollapse_comp z) (cls (spanCollapse ≫ z') hp c₁)
  let v : (Λ[2, 0] : SSet.{u}) _⦋0⦌ := horn₂₀.ι₀₁.app _ (stdSimplex.obj₀Equiv.symm 1)
  have leg : ∀ w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ spanCollapse ≫ w) =
        ((unitSquareEdge 1 0 1 1).map w).edge := fun w => by
    have e : lift (SSet.const v) (𝟙 Δ[1]) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ horn₂₀.ι₀₁ ▷ Δ[1] := by
      rw [lift_whiskerRight, SSet.const_comp]
    rw [e, Category.assoc, ← Category.assoc (horn₂₀.ι₀₁ ▷ _), ι₀₁_spanCollapse,
      ← Category.assoc, SSet.yonedaEquiv_comp]
    refine congrArg (w.app _) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  have key : ∀ {a : C _⦋0⦌} (ea : (ι₀ ≫ spanCollapse ≫ z).app _ v = a)
      (P : Edge a (z.app _ (unitSquareVertex 1 0))),
      SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ spanCollapse ≫ z') = P.edge →
      homMk ((component (spanCollapse ≫ z) rfl (ι₁_spanCollapse_comp z) v).ofEq ea
        (const_app_vertex _ v)).toTruncated ≫ homMk u.toTruncated = homMk P.toTruncated := by
    intro a ea P hP
    subst ea
    exact homMk_leg_comp _ rfl (ι₁_spanCollapse_comp z) _ hp c₁ hu v P hP
  have ea : (ι₀ ≫ spanCollapse ≫ z).app _ v = z.app _ (unitSquareVertex 1 0) :=
    ((component (spanCollapse ≫ z) rfl (ι₁_spanCollapse_comp z) v).src_eq.symm.trans
      (congrArg (C.δ 1) (leg z))).trans ((unitSquareEdge 1 0 1 1).map z).src_eq
  refine ⟨homMk u.toTruncated, Eq.trans ?_ ((key ea (Edge.id _) ((leg z').trans eright)).trans
    (Truncated.HomotopyCategory.homMk_id _))⟩
  exact congrArg (fun q : Edge _ _ => homMk q.toTruncated ≫ homMk u.toTruncated)
    (Edge.ext (leg z).symm)

omit [Quasicategory C] in
/-- Objects out of whose reach only zero objects lie detect invertible edges in a stable
∞-category. -/
theorem detectsInvertible_of_orthogonal (hC : IsStableCategory C) (S : Set (C _⦋0⦌))
    (horth : ∀ Z : C _⦋0⦌, (∀ s ∈ S, Subsingleton (hoObj s ⟶ hoObj Z)) → IsZeroVertex C Z) :
    DetectsInvertible S := by
  have := hC.quasicategory
  intro a b e he
  obtain ⟨x, y, f'', g, g'', c, τ₁, τ₂, hy, hpb⟩ := hC.exists_fiber e
  obtain ⟨z, h₁, h₂⟩ := exists_square_map τ₁ τ₂
  obtain ⟨-, hv, -⟩ := NerveSquare.isPushoutSquare_congr
    (τ₁ := (unitSquareTriangle 0 1).map z) (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂
  have hz : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) :=
    (NerveSquare.isPullbackSquare_congr (τ₁ := (unitSquareTriangle 0 1).map z)
      (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂).2 hpb
  have eright : ((unitSquareEdge 1 0 1 1).map z).edge = e.edge :=
    ((unitSquareTriangle 1 0).map z).d₀.symm.trans ((congrArg (C.δ 0) h₂).trans τ₂.d₀)
  have h₁₀ : z.app _ (unitSquareVertex 1 0) = a :=
    ((unitSquareEdge 1 0 1 1).map z).src_eq.symm.trans ((congrArg (C.δ 1) eright).trans e.src_eq)
  have h₁₁ : z.app _ (unitSquareVertex 1 1) = b :=
    ((unitSquareEdge 1 0 1 1).map z).tgt_eq.symm.trans ((congrArg (C.δ 0) eright).trans e.tgt_eq)
  subst h₁₀ h₁₁
  obtain rfl : e = (unitSquareEdge 1 0 1 1).map z := Edge.ext eright.symm
  have hy' : IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) := hv.symm ▸ hy
  have hF : IsZeroVertex C (z.app _ (unitSquareVertex 0 0)) := horth _ fun s hs =>
    subsingleton_hom_of_solvesBoxes ((isPullbackSquare_iff_isFinalCone z).1 hz)
      (ι₀_cospanCollapse_comp z) (ι₁_cospanCollapse_comp z)
      ((isStronglyFinal_iff_isHomTerminal _).2 hy'.2) (he s hs)
  have hpo := (hC.pullback_iff_pushout _ _ hy').1 hz
  -- a right inverse, from the cofibre, which is the suspension of the fibre
  obtain ⟨r, hr, hr₀, hrp⟩ := exists_nullPushout hC ((unitSquareEdge 1 0 1 1).map z)
  obtain ⟨w, hmem, hw₀₀, hw₁₁⟩ :=
    exists_suspensionSquare_of_nullPushouts hy' hpo hr hr₀ hrp
  have hW : IsZeroVertex C (r.app _ (unitSquareVertex 1 1)) :=
    isZeroVertex_of_isSuspension hF ⟨diagramVertex w, hmem,
      by rw [squareCorner, homOfVertex_diagramVertex_eq]; exact hw₀₀,
      by rw [squareCorner, homOfVertex_diagramVertex_eq]; exact hw₁₁⟩
  let η : hoObj (z.app _ (unitSquareVertex 1 0)) ⟶ hoObj (z.app _ (unitSquareVertex 1 1)) :=
    homMk ((unitSquareEdge 1 0 1 1).map z).toTruncated
  obtain ⟨k, hk⟩ := exists_comp_top_eq_id ((hC.pullback_iff_pushout _ _ hr₀).2 hrp) hW.2 hr₀.2
    ((unitSquareEdge 1 0 1 1).map z) hr
  obtain ⟨m, hm⟩ := exists_right_comp_eq_id hpo hF.1 hy'.1
  have : IsIso η := ⟨⟨k, ?_, hk⟩⟩
  · obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk ((unitSquareEdge 1 0 1 1).map z) this
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  · have h : m = k := (Category.id_comp m).symm.trans ((congrArg (· ≫ m) hk.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (k ≫ ·) hm).trans (Category.comp_id k))))
    exact h ▸ hm

end InfinityCat
