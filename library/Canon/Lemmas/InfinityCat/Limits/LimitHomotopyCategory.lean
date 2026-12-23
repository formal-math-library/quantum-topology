import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.Limits.ConeSpace

/-!
# Limits in the homotopy category

A final cone `h` over a diagram `p : K ⟶ C` with apex `x` in a quasicategory has the universal
property of a limit read in homotopy categories: every morphism from a constant diagram to `p`, in
the homotopy category of the maps from `K` to `C`, factors through `h` by exactly one morphism of
the homotopy category of `C` into `x`.

## Main results

* `InfinityCat.IsFinalCone.exists_constCls_comp_cls_eq`: existence of the factorisation.
* `InfinityCat.IsFinalCone.homMk_eq_of_constCls_comp_eq`: its uniqueness.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open MapEdge (cls mapVertex)

variable {K C : SSet.{u}}

/-- The map from the square onto the triangle that collapses the side over the last vertex of the
second factor. -/
def squareToTriangleLast : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] where
  app m := ↾fun st => stdSimplex.objMk
    ⟨fun l => (![![0, 2], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) (stdSimplex.asOrderHom st.1 l)
      (stdSimplex.asOrderHom st.2 l), fun i j hij => by
      have hQ : ∀ a a' b b' : Fin 2, a ≤ a' → b ≤ b' →
          (![![0, 2], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) a b ≤ ![![0, 2], ![1, 2]] a' b' := by
        decide
      exact hQ _ _ _ _ ((stdSimplex.asOrderHom st.1).monotone hij)
        ((stdSimplex.asOrderHom st.2).monotone hij)⟩
  naturality _ _ _ := rfl

variable {p : K ⟶ C}

/-- A vertex of the cone space is determined by its cylinder and its apex. -/
theorem coneCylinder_injective {c c' : (coneSpace p) _⦋0⦌}
    (hc : coneCylinder c = coneCylinder c') (ha : coneApex c = coneApex c') : c = c' := by
  refine SSet.yonedaEquiv.symm.injective (coneSpace_hom_ext ?_ ?_)
  · have hcyl : ∀ w : (coneSpace p) _⦋0⦌, coneSpaceCylinder (SSet.yonedaEquiv.symm w) =
        fst K Δ[0] ▷ Δ[1] ≫ coneCylinder w := fun w => by
      rw [coneCylinder, ← comp_whiskerRight_assoc]
      have : fst K (Δ[0] : SSet.{u}) ≫ lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm 0)) =
          𝟙 _ := CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [this, id_whiskerRight, Category.id_comp]
    rw [hcyl, hcyl, hc]
  · refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact ha

variable [Quasicategory C]

/-- An edge of the cone space gives a factorisation of cones in the homotopy category. -/
theorem constCls_comp_cls_eq_of_edge {c c' : (coneSpace p) _⦋0⦌} {z x : C _⦋0⦌}
    (hz : coneApex c = z) (hx : coneApex c' = x) (e : Edge c c') :
    ∃ u : Edge z x,
      (pullback.snd _ _ : coneSpace p ⟶ C).app _ e.edge = u.edge ∧
      constCls K u ≫ cls (coneCylinder c') ((ι₀_coneCylinder c').trans (congrArg const hx))
          (ι₁_coneCylinder c') =
        cls (coneCylinder c) ((ι₀_coneCylinder c).trans (congrArg const hz))
          (ι₁_coneCylinder c) := by
  let f := SSet.yonedaEquiv.symm e.edge
  have hf₀ : f.app _ (stdSimplex.obj₀Equiv.symm 0) = c :=
    (δ_one_yonedaEquiv f).symm.trans
      ((congrArg _ (Equiv.apply_symm_apply _ _)).trans e.src_eq)
  have hf₁ : f.app _ (stdSimplex.obj₀Equiv.symm 1) = c' :=
    (δ_zero_yonedaEquiv f).symm.trans
      ((congrArg _ (Equiv.apply_symm_apply _ _)).trans e.tgt_eq)
  let u : Edge z x := (e.map (pullback.snd _ _ : coneSpace p ⟶ C)).ofEq hz hx
  refine ⟨u, rfl, ?_⟩
  have hu : f ≫ pullback.snd _ _ = SSet.yonedaEquiv.symm u.edge :=
    SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      ((congrArg _ (Equiv.apply_symm_apply _ _)).trans (Equiv.apply_symm_apply _ _).symm))
  have ends : ∀ (i : Fin 2) (w : (coneSpace p) _⦋0⦌),
      f.app _ (stdSimplex.obj₀Equiv.symm i) = w →
      lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm i)) ▷ Δ[1] ≫ coneSpaceCylinder f =
        coneCylinder w := fun i w hw => by rw [← coneCylinder_app, hw]
  have sq := MapEdge.cls_square (coneSpaceCylinder f) (constEdge K u) (coneCylinder c')
    (coneCylinder c) (fst K Δ[1] ≫ p) (f := SSet.const z) (g := SSet.const x) (g' := p) (k := p)
    (ι₀_constEdge u) (ι₁_constEdge u)
    ((ι₀_coneCylinder c').trans (congrArg const hx)) (ι₁_coneCylinder c')
    ((ι₀_coneCylinder c).trans (congrArg const hz)) (ι₁_coneCylinder c)
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
    (by rw [ι₀_coneSpaceCylinder, hu]; rfl) (ends 1 c' hf₁) (ends 0 c hf₀)
    (ι₁_coneSpaceCylinder f)
  rwa [MapEdge.cls_fst, Category.comp_id] at sq

/-- A factorisation of cones in the homotopy category gives an edge of the cone space. -/
theorem exists_edge_of_constCls_comp_cls_eq {c c' : (coneSpace p) _⦋0⦌} {z x : C _⦋0⦌}
    (hz : coneApex c = z) (hx : coneApex c' = x) (u : Edge z x)
    (hu : constCls K u ≫ cls (coneCylinder c') ((ι₀_coneCylinder c').trans (congrArg const hx))
        (ι₁_coneCylinder c') =
      cls (coneCylinder c) ((ι₀_coneCylinder c).trans (congrArg const hz))
        (ι₁_coneCylinder c)) :
    ∃ e : Edge c c', (pullback.snd _ _ : coneSpace p ⟶ C).app _ e.edge = u.edge := by
  obtain ⟨σ, s₂, s₀, s₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hu
  let G : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ C := (α_ K Δ[1] Δ[1]).hom ≫ (K ◁ squareToTriangleLast) ≫ σ
  have hG₀ : ι₀ ≫ G = snd K Δ[1] ≫ SSet.yonedaEquiv.symm u.edge := by
    refine Eq.trans ?_ s₂
    ext m q
    exact congrArg (σ.app m) (Prod.ext rfl (stdSimplex.ext _ _ fun l =>
      (by decide : ∀ a : Fin 2, (![![0, 2], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) a 0 =
        (2 : Fin 3).succAbove a) (stdSimplex.asOrderHom q.2 l)))
  have hG₁ : ι₁ ≫ G = fst K Δ[1] ≫ p := by
    rw [← ι₁_coneCylinder c', ← s₀]
    ext m q
    exact congrArg (σ.app m) (Prod.ext rfl (stdSimplex.ext _ _ fun l =>
      (by decide : ∀ a : Fin 2, (![![0, 2], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) a 1 =
        (0 : Fin 3).succAbove 1) (stdSimplex.asOrderHom q.2 l)))
  obtain ⟨f, hf, hfv⟩ := exists_coneSpaceCylinder_eq (p := p) G _ hG₀ hG₁
  have hend : ∀ (i : Fin 2) (j : Fin 3),
      (∀ b : Fin 2, (![![0, 2], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) i b = j.succAbove b) →
      coneCylinder (f.app _ (stdSimplex.obj₀Equiv.symm i)) = (K ◁ stdSimplex.δ j) ≫ σ := by
    intro i j hij
    rw [coneCylinder_app, hf]
    ext m q
    exact congrArg (σ.app m) (Prod.ext rfl (stdSimplex.ext _ _ fun l =>
      hij (stdSimplex.asOrderHom q.2 l)))
  have hap : ∀ i : Fin 2, coneApex (f.app _ (stdSimplex.obj₀Equiv.symm i)) =
      (SSet.yonedaEquiv.symm u.edge).app _ (stdSimplex.obj₀Equiv.symm i) := fun i =>
    congrArg (fun φ : Δ[1] ⟶ C => φ.app _ (stdSimplex.obj₀Equiv.symm i)) hfv
  have hf₀ : f.app _ (stdSimplex.obj₀Equiv.symm 0) = c := by
    refine coneCylinder_injective ((hend 0 1 (by decide)).trans s₁) ((hap 0).trans ?_)
    rw [← δ_one_yonedaEquiv, Equiv.apply_symm_apply, u.src_eq, hz]
  have hf₁ : f.app _ (stdSimplex.obj₀Equiv.symm 1) = c' := by
    refine coneCylinder_injective ((hend 1 0 (by decide)).trans s₀) ((hap 1).trans ?_)
    rw [← δ_zero_yonedaEquiv, Equiv.apply_symm_apply, u.tgt_eq, hx]
  refine ⟨Edge.mk (SSet.yonedaEquiv f) ((δ_one_yonedaEquiv f).trans hf₀)
    ((δ_zero_yonedaEquiv f).trans hf₁), ?_⟩
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv hfv).trans (Equiv.apply_symm_apply _ _))

namespace IsFinalCone

variable {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌}

omit [Quasicategory C] in
/-- A final cone is a strongly final vertex of the cone space. -/
theorem exists_isStronglyFinal (hh : IsFinalCone h x) (h₀ : ι₀ ≫ h = SSet.const x)
    (h₁ : ι₁ ≫ h = p) :
    ∃ c : (coneSpace p) _⦋0⦌, coneCylinder c = h ∧ coneApex c = x ∧ IsStronglyFinal c := by
  obtain ⟨c, hc, hx⟩ := exists_coneCylinder_eq h x h₀ h₁
  exact ⟨c, hc, hx, (isStronglyFinal_iff_isFinalCone c).2 (by rwa [hc, hx])⟩

/-- Every morphism from a constant diagram factors through a final cone in the homotopy
category. -/
theorem exists_constCls_comp_cls_eq (hh : IsFinalCone h x) (h₀ : ι₀ ≫ h = SSet.const x)
    (h₁ : ι₁ ≫ h = p) {z : C _⦋0⦌}
    (m : Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (SimplicialCategory.sHom K C)) (mapVertex (SSet.const z)) ⟶
      Truncated.HomotopyCategory.mk (mapVertex p)) :
    ∃ u : Edge z x, constCls K u ≫ cls h h₀ h₁ = m := by
  obtain ⟨d, d₀, d₁, rfl⟩ := MapEdge.exists_cls_eq m
  obtain ⟨c', rfl, hx, hfin⟩ := hh.exists_isStronglyFinal h₀ h₁
  obtain ⟨c, rfl, hz⟩ := exists_coneCylinder_eq d z d₀ d₁
  obtain ⟨e⟩ := hfin.nonempty_edge c
  obtain ⟨u, -, hu⟩ := constCls_comp_cls_eq_of_edge hz hx e
  exact ⟨u, hu⟩

/-- Two morphisms into the apex of a final cone that agree after the cone are equal in the
homotopy category. -/
theorem homMk_eq_of_constCls_comp_eq (hh : IsFinalCone h x) (h₀ : ι₀ ≫ h = SSet.const x)
    (h₁ : ι₁ ≫ h = p) {z : C _⦋0⦌} (u₁ u₂ : Edge z x)
    (hu : constCls K u₁ ≫ cls h h₀ h₁ = constCls K u₂ ≫ cls h h₀ h₁) :
    Truncated.HomotopyCategory.homMk u₁.toTruncated =
      Truncated.HomotopyCategory.homMk u₂.toTruncated := by
  obtain ⟨d, d₀, d₁, hd⟩ := MapEdge.exists_cls_eq (constCls K u₁ ≫ cls h h₀ h₁)
  obtain ⟨c', rfl, hx, hfin⟩ := hh.exists_isStronglyFinal h₀ h₁
  obtain ⟨c, rfl, hz⟩ := exists_coneCylinder_eq d z d₀ d₁
  obtain ⟨e₁, he₁⟩ := exists_edge_of_constCls_comp_cls_eq hz hx u₁ hd.symm
  obtain ⟨e₂, he₂⟩ := exists_edge_of_constCls_comp_cls_eq hz hx u₂ (hu.symm.trans hd.symm)
  obtain ⟨s⟩ := hfin.nonempty_compStruct e₁ (Edge.id c') e₂
  have t : Edge.CompStruct u₁ (Edge.id x) u₂ :=
    (s.map (pullback.snd _ _ : coneSpace p ⟶ C)).ofEq (f₀₁ := u₁) (f₁₂ := Edge.id x) (f₀₂ := u₂)
      he₁ ((SSet.σ_naturality_apply (pullback.snd _ _ : coneSpace p ⟶ C) 0 _).trans
        (congrArg (C.σ 0) hx)) he₂
  refine Eq.trans ?_ (Truncated.HomotopyCategory.homMk_comp_homMk t.toTruncated)
  exact (Category.comp_id _).symm.trans
    (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _).symm)

end IsFinalCone

end InfinityCat
