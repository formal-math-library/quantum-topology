import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion
import Canon.HigherCat.CoherentNat

/-!
# Coherent transformations into a union of path components

A natural transformation `β` that includes at every object a union of path components induces an
inclusion of path components on spaces of homotopy coherent transformations out of `F`.  It is an
isomorphism as soon as every such transformation takes its values at the vertices of `F` in these
components.

## Main results

* `HigherCat.coherentNat.isComponentInclusion_postcomp`
* `HigherCat.coherentNat.isIso_postcomp_of_isComponentInclusion`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open CobordismLow.DualLink (IsComponentInclusion)

namespace HigherCat.coherentNat

variable {D : Type} [SmallCategory D] {F G₀ G : D ⥤ SSet.{u}} {β : G₀ ⟶ G}

/-- The values of a vertex of coherent transformations on all chains lie in chosen components as
soon as its values at the vertices of the objects do. -/
theorem app_mem_range_of_evalAt {φ : (coherentNat F G) _⦋0⦌}
    (h : ∀ (d : D) (x : (F.obj d) _⦋0⦌),
      (coherentNat.evalAt d x).app (op ⦋0⦌) φ ∈ Set.range ((β.app d).app (op ⦋0⦌)))
    (n : ℕ) (σ : ComposableArrows D n)
    (z : (F.obj σ.left ⊗ Δ[n] ⊗ Δ[0]) _⦋0⦌) :
    (φ.1 n σ).app (op ⦋0⦌) z ∈ Set.range ((β.app σ.right).app (op ⦋0⦌)) := by
  obtain ⟨x, t, e⟩ := z
  obtain ⟨θ, rfl⟩ : ∃ θ : ⦋0⦌ ⟶ ⦋n⦌, SSet.stdSimplex.objEquiv.symm θ = t :=
    ⟨SSet.stdSimplex.objEquiv t, Equiv.symm_apply_apply _ _⟩
  let u : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have hco := congrArg (fun g => (ConcreteCategory.hom (g.app (op ⦋0⦌))) (x, u, e)) (φ.2 0 n θ σ)
  have h₀ : ∀ a b : (Δ[0] : SSet.{u}) _⦋0⦌, a = b := fun a b =>
    SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  have key : ∀ (τ : ComposableArrows D 0) (y : (F.obj τ.left ⊗ Δ[0] ⊗ Δ[0]) _⦋0⦌),
      (φ.1 0 τ).app (op ⦋0⦌) y ∈ Set.range ((β.app τ.right).app (op ⦋0⦌)) := by
    intro τ
    obtain ⟨d, rfl⟩ := ComposableArrows.mk₀_surjective τ
    rintro ⟨a, b, c⟩
    obtain ⟨g, hg⟩ := h d a
    refine ⟨g, hg.trans ?_⟩
    refine congrArg ((φ.1 0 (ComposableArrows.mk₀ d)).app (op ⦋0⦌))
      (Prod.ext ?_ (Prod.ext (h₀ _ _) (h₀ _ _)))
    change ((F.obj d).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op) a = a
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌)]
    exact ConcreteCategory.congr_hom ((F.obj d).map_id (op ⦋0⦌)) a
  obtain ⟨g, hg⟩ := key ((nerve D).map θ.op σ)
    (((F.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).app (op ⦋0⦌) x, u, e) :
      (F.obj (σ.obj (θ.toOrderHom 0)) ⊗ Δ[0] ⊗ Δ[0]) _⦋0⦌)
  refine ⟨(G₀.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last 0)))))).app (op ⦋0⦌) g,
    ?_⟩
  have hn := congrArg (fun k => k.app (op ⦋0⦌))
    (β.naturality (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last 0))))))
  refine (ConcreteCategory.congr_hom hn g).trans ?_
  refine Eq.trans (congrArg (fun z => (G.map (σ.map (homOfLE
    (Fin.le_last (θ.toOrderHom (Fin.last 0)))))).app (op ⦋0⦌) z) hg) (hco.trans ?_)
  refine congrArg ((φ.1 n σ).app (op ⦋0⦌)) (Prod.ext rfl (Prod.ext ?_ rfl))
  change SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv u ≫ θ) = _
  rw [Subsingleton.elim (SSet.stdSimplex.objEquiv u) (𝟙 _), Category.id_comp]

section Components

variable (hβ : ∀ d, IsComponentInclusion (β.app d))
include hβ

/-- Maps to chosen components are determined by their composites with the inclusion. -/
private theorem hom_ext {T : SSet.{u}} (d : D) {a b : T ⟶ G₀.obj d}
    (e : a ≫ β.app d = b ≫ β.app d) : a = b :=
  have := (hβ d).mono
  (cancel_mono _).1 e

/-- A simplex of coherent transformations with its vertices in chosen components has all its values
there. -/
theorem app_mem_range {l : ℕ} {φ : (coherentNat F G) _⦋l⦌}
    (h : ∀ (w : ⦋0⦌ ⟶ ⦋l⦌) (d : D) (x : (F.obj d) _⦋0⦌),
      (coherentNat.evalAt d x).app (op ⦋0⦌) ((coherentNat F G).map w.op φ) ∈
        Set.range ((β.app d).app (op ⦋0⦌)))
    (n : ℕ) (σ : ComposableArrows D n) (Δ : SimplexCategoryᵒᵖ)
    (s : (F.obj σ.left ⊗ Δ[n] ⊗ Δ[l]).obj Δ) :
    (φ.1 n σ).app Δ s ∈ Set.range ((β.app σ.right).app Δ) := by
  obtain ⟨⟨m⟩⟩ := Δ
  let v : ⦋0⦌ ⟶ ⦋m⦌ := SimplexCategory.const _ _ 0
  refine (hβ σ.right).mem_range _ v ?_
  rw [← NatTrans.naturality_apply (φ.1 n σ) v.op s]
  obtain ⟨w, hw⟩ : ∃ w : ⦋0⦌ ⟶ ⦋l⦌, SSet.stdSimplex.objEquiv.symm w =
      ((F.obj σ.left ⊗ Δ[n] ⊗ Δ[l]).map v.op s).2.2 :=
    ⟨SSet.stdSimplex.objEquiv _, Equiv.symm_apply_apply _ _⟩
  obtain ⟨g, hg⟩ := app_mem_range_of_evalAt (h w) n σ
    (((F.obj σ.left ⊗ Δ[n] ⊗ Δ[l]).map v.op s).1,
      ((F.obj σ.left ⊗ Δ[n] ⊗ Δ[l]).map v.op s).2.1, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
  refine ⟨g, hg.trans ?_⟩
  refine congrArg ((φ.1 n σ).app (op ⦋0⦌)) (Prod.ext rfl (Prod.ext rfl ?_))
  refine Eq.trans ?_ hw
  exact (SSet.stdSimplex.objEquiv_symm_comp (𝟙 _) w).symm.trans (congrArg _ (Category.id_comp w))

/-- A simplex of coherent transformations with its vertices in chosen components comes from one
into these. -/
theorem mem_range_postcomp {l : ℕ} {φ : (coherentNat F G) _⦋l⦌}
    (h : ∀ (w : ⦋0⦌ ⟶ ⦋l⦌) (d : D) (x : (F.obj d) _⦋0⦌),
      (coherentNat.evalAt d x).app (op ⦋0⦌) ((coherentNat F G).map w.op φ) ∈
        Set.range ((β.app d).app (op ⦋0⦌))) :
    φ ∈ Set.range ((coherentNat.postcomp F β).app (op ⦋l⦌)) := by
  choose f hf using app_mem_range hβ h
  let ψ : CoherentFamily F G₀ Δ[l] := fun n σ =>
    { app := fun Δ => ↾f n σ Δ
      naturality := fun Δ Δ' a => ConcreteCategory.hom_ext _ _ fun s =>
        (hβ σ.right).injective Δ' (by
          refine (hf n σ Δ' _).trans ?_
          refine (NatTrans.naturality_apply (φ.1 n σ) a s).trans ?_
          rw [← hf n σ Δ s]
          exact (NatTrans.naturality_apply (β.app σ.right) a (f n σ Δ s)).symm) }
  have hψ : ∀ n σ, ψ n σ ≫ β.app σ.right = φ.1 n σ := fun n σ =>
    SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun s => hf n σ Δ s
  refine ⟨⟨ψ, fun k n θ σ => hom_ext hβ _ ?_⟩, Subtype.ext (funext fun n => funext (hψ n))⟩
  let g₀ := σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))
  let g₁ := σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))
  let τ := (nerve D).map θ.op σ
  have hn : (ψ k τ ≫ G₀.map g₁) ≫ β.app σ.right = φ.1 k τ ≫ G.map g₁ :=
    (Category.assoc _ _ _).trans ((congrArg (ψ k τ ≫ ·) (β.naturality g₁).symm).symm.trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ G.map g₁) (hψ k τ))))
  exact (Category.assoc _ _ _).trans ((congrArg (F.map g₀ ▷ _ ≫ ·) hn).trans
    ((φ.2 k n θ σ).trans ((congrArg (F.obj σ.left ◁ _ ≫ ·) (hψ n σ).symm).trans
      (Category.assoc _ _ _).symm)))

/-- **Coherent transformations into a union of path components are a union of path
components.** -/
theorem isComponentInclusion_postcomp : IsComponentInclusion (coherentNat.postcomp F β) where
  injective l φ ψ e := Subtype.ext <| funext fun n => funext fun σ =>
    hom_ext hβ _ (congrFun (congrFun (congrArg Subtype.val e) n) σ)
  mem_range {m} φ v := by
    rintro ⟨ψ, hψ⟩
    refine mem_range_postcomp hβ fun w d x => ?_
    obtain ⟨g, hg⟩ := (hβ d).mem_range ((coherentNat.evalAt d x).app _ φ) v
      ⟨(coherentNat.evalAt d x).app _ ψ, by
        rw [← NatTrans.naturality_apply, ← hψ]
        rfl⟩
    exact ⟨(G₀.obj d).map w.op g, by
      rw [NatTrans.naturality_apply, hg, NatTrans.naturality_apply]⟩

/-- Coherent transformations into chosen components are all coherent transformations when all
values lie in the components: composition with the inclusion is an isomorphism. -/
theorem isIso_postcomp_of_isComponentInclusion
    (h : ∀ (φ : (coherentNat F G) _⦋0⦌) (d : D) (x : (F.obj d) _⦋0⦌),
      (coherentNat.evalAt d x).app (op ⦋0⦌) φ ∈ Set.range ((β.app d).app (op ⦋0⦌))) :
    IsIso (coherentNat.postcomp F β) :=
  (isComponentInclusion_postcomp hβ).isIso fun _ => mem_range_postcomp hβ fun _ => h _

end Components

end HigherCat.coherentNat
