import Canon.Lemmas.InfinityCat.CoreflectionFibre
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Edges between objects under a vertex

The vertices of `c / G` are the edges from `c` to values of `G`, and an edge `a : t ⟶ d` of `D`
with `e = G a ∘ g` in the homotopy category gives an edge of `c / G` from `g` to `e`.

## Main results

* `InfinityCat.underObjects.exists_ofEdge_eq`: every vertex comes from an edge.
* `InfinityCat.underObjects.nonempty_edge_ofEdge`: the edge.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.underObjects

open SSet.Truncated (HomotopyCategory)

variable {C D : SSet.{u}} {G : D ⟶ C} {c : C _⦋0⦌}

/-- Every vertex of `c / G` is the vertex of an edge. -/
theorem exists_ofEdge_eq (x : (underObjects G c) _⦋0⦌) :
    ∃ (d : D _⦋0⦌) (e : Edge c (G.app _ d)), ofEdge e = x := by
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let fx : Δ[0] ⟶ underObjects G c := SSet.yonedaEquiv.symm x
  let d : D _⦋0⦌ := (base G c).app _ x
  have hfd : fx ≫ base G c = SSet.const d := by
    rw [← SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv.eq_symm_apply, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
  let r : Δ[1] ⟶ C := lift (SSet.const pt) (𝟙 Δ[1]) ≫ homotopy fx
  have hr : homotopy fx = snd _ _ ≫ r := by
    ext ⟨⟨q⟩⟩ ⟨z, t⟩
    exact congrArg (fun z => (homotopy fx).app _ (z, t))
      (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
  have hend : ∀ i : Fin 2, r.app _ (stdSimplex.obj₀Equiv.symm i) =
      (homotopy fx).app _ (pt, stdSimplex.obj₀Equiv.symm i) := fun i =>
    congrArg (fun z => (homotopy fx).app _ (z, stdSimplex.obj₀Equiv.symm i))
      (InitialVertex.const_app_zero pt (stdSimplex.obj₀Equiv.symm i))
  obtain ⟨h₀, h₁⟩ := homotopy_ends fx
  rw [hfd, const_comp] at h₁
  let e : Edge c (G.app _ d) := Edge.mk (SSet.yonedaEquiv r)
    ((δ_yonedaEquiv_eq_app r 1).trans ((hend 0).trans
      ((congrArg (fun φ : Δ[0] ⟶ C => φ.app _ pt) h₀).trans
        (InitialVertex.const_app_zero c pt))))
    ((δ_yonedaEquiv_eq_app r 0).trans ((hend 1).trans
      ((congrArg (fun φ : Δ[0] ⟶ C => φ.app _ pt) h₁).trans
        (InitialVertex.const_app_zero _ pt))))
  refine ⟨d, e, SSet.yonedaEquiv.symm.injective ?_⟩
  refine hom_ext ?_ ?_
  · rw [hfd, ofEdge, Equiv.symm_apply_apply, mk_base]
  · rw [ofEdge, Equiv.symm_apply_apply, homotopy_mk, hr]
    exact congrArg (snd _ _ ≫ ·) (Equiv.symm_apply_apply _ _)

/-- An edge of `D` whose image carries one edge out of `c` to another in the homotopy category
gives an edge between their vertices in `c / G`. -/
theorem nonempty_edge_ofEdge [Quasicategory C] {t d : D _⦋0⦌} (g : Edge c (G.app _ t))
    (e : Edge c (G.app _ d)) (a : Edge t d)
    (h : HomotopyCategory.homMk g.toTruncated ≫ HomotopyCategory.homMk (a.map G).toTruncated =
      HomotopyCategory.homMk e.toTruncated) :
    Nonempty (Edge (ofEdge g) (ofEdge e)) := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff g (a.map G) e).2 h
  let τ : Δ[2] ⟶ C := SSet.yonedaEquiv.symm s.simplex
  let col : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] :=
    mapOfPair ⟨fun x => if x.2 = 0 then 0 else if x.1 = 0 then 1 else 2, by
      have : ∀ a b a' b' : Fin 2, a ≤ a' → b ≤ b' →
          (if b = 0 then (0 : Fin 3) else if a = 0 then 1 else 2) ≤
            (if b' = 0 then (0 : Fin 3) else if a' = 0 then 1 else 2) := by decide
      exact fun x y h => this _ _ _ _ h.1 h.2⟩
  have c₀ : ι₀ ≫ col = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    refine SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun l => ?_)
    fin_cases l <;> rfl
  have c₁ : ι₁ ≫ col = SSet.stdSimplex.δ 0 := by
    refine SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun l => ?_)
    fin_cases l <;> rfl
  have cδ : ∀ i : Fin 2, (SSet.stdSimplex.δ (n := 0) i ▷ Δ[1]) ≫ col =
      snd _ _ ≫ SSet.stdSimplex.δ i.succ := fun i => by
    refine SSet.hom_ext fun ⟨⟨q⟩⟩ => ConcreteCategory.hom_ext _ _ fun ⟨z, t⟩ =>
      SSet.stdSimplex.ext _ _ fun l => ?_
    exact (by decide : ∀ (i : Fin 2) (z : Fin 1) (b : Fin 2),
      (if b = 0 then (0 : Fin 3) else if i.succAbove z = 0 then 1 else 2) =
        i.succ.succAbove b) i (z l) (t l)
  let f : Δ[1] ⟶ underObjects G c := mk (SSet.yonedaEquiv.symm a.edge) (col ≫ τ)
    (by
      rw [← Category.assoc, c₀, const_comp]
      refine congrArg SSet.const ?_
      have h₂ : SSet.stdSimplex.δ (n := 1) 2 ≫ τ = SSet.yonedaEquiv.symm g.edge := by
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₂]
      have hv : (SSet.stdSimplex.δ (n := 1) 2).app _ (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) =
          (stdSimplex.obj₀Equiv.symm 0 : (Δ[2] : SSet.{u}) _⦋0⦌) :=
        SSet.stdSimplex.ext _ _ fun _ => rfl
      rw [← hv]
      refine (congrArg (fun φ : Δ[1] ⟶ C => φ.app _ (stdSimplex.obj₀Equiv.symm 0)) h₂).trans ?_
      refine Eq.trans ?_ g.src_eq
      exact ((δ_yonedaEquiv_eq_app (SSet.yonedaEquiv.symm g.edge) 1).symm.trans
        (congrArg (C.δ 1) (Equiv.apply_symm_apply _ _))))
    (by
      rw [← Category.assoc, c₁, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₀]
      exact (SSet.yonedaEquiv_symm_comp _ _).symm)
  have hf : ∀ i : Fin 2, (underObjects G c).δ i (SSet.yonedaEquiv f) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (n := 0) i ≫ f) := fun i => by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine ⟨Edge.mk (SSet.yonedaEquiv f) ?_ ?_⟩
  · rw [hf, ofEdge]
    refine congrArg SSet.yonedaEquiv (hom_ext ?_ ?_)
    · rw [Category.assoc, mk_base, mk_base, stdSimplex.δ_comp_yonedaEquiv_symm, a.src_eq,
        SSet.yonedaEquiv_symm_zero]
    · rw [homotopy_comp, homotopy_mk, homotopy_mk, reassoc_of% (cδ 1)]
      change snd _ _ ≫ SSet.stdSimplex.δ 2 ≫ τ = _
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₂]
  · rw [hf, ofEdge]
    refine congrArg SSet.yonedaEquiv (hom_ext ?_ ?_)
    · rw [Category.assoc, mk_base, mk_base, stdSimplex.δ_comp_yonedaEquiv_symm, a.tgt_eq,
        SSet.yonedaEquiv_symm_zero]
    · rw [homotopy_comp, homotopy_mk, homotopy_mk, reassoc_of% (cδ 0)]
      change snd _ _ ≫ SSet.stdSimplex.δ 1 ≫ τ = _
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₁]

end InfinityCat.underObjects
