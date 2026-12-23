import Canon.Lemmas.InfinityCat.LeftModuleFamily.AddedSteps
import Canon.Lemmas.InfinityCat.LeftModuleFamily.Arrows
import Canon.Lemmas.InfinityCat.LeftModuleFamily.CoCartesianCriterion
import Canon.Lemmas.InfinityCat.LeftModuleFamily.Squares
import Canon.Lemmas.InfinityCat.LeftModuleFamily.StepExtension
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# The parts of an arrow of left modules that forgets a set

An arrow of left modules in a module over the map that forgets `{1, …, n}` is to be built from its
end and from the object of `q` at its start, relative to a simplicial subset of the parameters.
Its objects of `q` come from the contractibility of the space over `{*}`, and its values with the
arrows at the start that forget the steps come from the trivial fibration of step arrows.

## Main results

* `InfinityCat.IsSymmetricMonoidal.exists_arrows_to_empty`
* `InfinityCat.leftModuleFamily.exists_steps_part`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)
open InfinityCat.HomInitial (endMap exists_glue_ends)

namespace InfinityCat

/-- The map of the interval that forgets `{1, …, n}`. -/
noncomputable abbrev forgetMap (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ NMarked.{u} Unit :=
  SSet.yonedaEquiv.symm (NMarked.forgetEdge.{u} Unit n).edge

variable {K : SSet.{u}}

/-- The start of the map that forgets a set. -/
theorem endMap_zero_forgetMap (n : ℕ) :
    endMap 0 K ≫ fst _ _ ≫ forgetMap.{u} n = SSet.const (NMarked.pt n) := by
  rw [lift_fst_assoc, const_comp]
  exact congrArg SSet.const ((yonedaEquiv_symm_app_zero _).trans (Edge.src_eq _))

/-- The end of the map that forgets a set. -/
theorem endMap_one_forgetMap (n : ℕ) :
    endMap 1 K ≫ fst _ _ ≫ forgetMap.{u} n = SSet.const (NMarked.pt 0) := by
  rw [lift_fst_assoc, const_comp]
  exact congrArg SSet.const ((yonedaEquiv_symm_app_one _).trans (Edge.tgt_eq _))

/-- The pointed set of a marked one with no marked points. -/
theorem const_pt_collapse (n : ℕ) :
    (SSet.const (NMarked.pt n) : K ⟶ NMarked.{u} Unit) ≫ NMarked.collapse =
      SSet.const (NFin.pt n) := by
  rw [const_comp]
  exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- Arrows over the map that forgets `{1, …, n}` extend from both ends and a simplicial subset. -/
theorem IsSymmetricMonoidal.exists_arrows_to_empty (hq : IsSymmetricMonoidal q)
    (C : K.Subcomplex) (n : ℕ) (a : Δ[1] ⊗ (C : SSet.{u}) ⟶ V) (c₀ c₁ : K ⟶ V)
    (ha : a ≫ q = fst _ _ ≫ forgetMap n ≫ NMarked.collapse)
    (hc₀ : c₀ ≫ q = SSet.const (NFin.pt n)) (hc₁ : c₁ ≫ q = SSet.const (NFin.pt 0))
    (h₀ : endMap 0 (C : SSet.{u}) ≫ a = C.ι ≫ c₀) (h₁ : endMap 1 (C : SSet.{u}) ≫ a = C.ι ≫ c₁) :
    ∃ l : Δ[1] ⊗ K ⟶ V, l ≫ q = fst _ _ ≫ forgetMap n ≫ NMarked.collapse ∧
      Δ[1] ◁ C.ι ≫ l = a ∧ endMap 0 K ≫ l = c₀ ∧ endMap 1 K ≫ l = c₁ ∧
      ∀ k : K _⦋0⦌, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ l)) := by
  let U : (Δ[1] ⊗ K : SSet.{u}).Subcomplex := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd C
  let ends : ∀ j, K ⟶ (U : SSet.{u}) := fun j =>
    Subcomplex.lift (endMap j K) (endMap_mem_unionProd C j)
  have hends : ∀ j, ends j ≫ U.ι = endMap j K := fun j => Subcomplex.lift_ι _ _
  obtain ⟨g, hg₀, hg₁, hgC⟩ := exists_glue_ends C a c₀ c₁ h₀ h₁
  have he₀ : ends 0 ≫ g = c₀ := by
    ext d k
    exact hg₀ d _ rfl
  have he₁ : ends 1 ≫ g = c₁ := by
    ext d k
    exact hg₁ d _ rfl
  have hgι : Subcomplex.unionProd.ι₁ _ C ≫ g = a := by
    ext d ⟨t, k⟩
    exact hgC d _ k.2
  let v : Δ[1] ⊗ K ⟶ NFin.{u} := fst _ _ ≫ forgetMap n ≫ NMarked.collapse
  have hv₀ : endMap 0 K ≫ v = SSet.const (NFin.pt n) := by
    rw [← const_pt_collapse, ← endMap_zero_forgetMap n]
    simp only [v, Category.assoc]
  have hv₁ : endMap 1 K ≫ v = SSet.const (NFin.pt 0) := by
    rw [← const_pt_collapse, ← endMap_one_forgetMap n]
    simp only [v, Category.assoc]
  obtain ⟨l, hl, hlq⟩ := hq.exists_extension_over_zero U g v (by
      refine hom_ext_of_ends C ?_ fun j => ?_
      · rw [reassoc_of% hgι, ← Category.assoc, Subcomplex.unionProd.ι₁_ι, ha,
          whiskerLeft_fst_assoc]
      · fin_cases j
        · exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) he₀).trans
            (hc₀.trans hv₀.symm))).trans ((congrArg (· ≫ v) (hends 0)).symm.trans
              (Category.assoc _ _ _))
        · exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) he₁).trans
            (hc₁.trans hv₁.symm))).trans ((congrArg (· ≫ v) (hends 1)).symm.trans
              (Category.assoc _ _ _)))
    fun m b hb => by
      rw [last_eq_endMap_one b (fst_last_eq_one C b hb)]
      exact (congrArg (fun φ : K ⟶ NFin.{u} => φ.app _ _) hv₁).trans (const_app_zero _ _)
  refine ⟨l, hlq, ?_, ?_, ?_, fun k => hq.isCoCartesianEdge_of_tgt_zero _ ?_⟩
  · rw [← Subcomplex.unionProd.ι₁_ι_assoc, hl, hgι]
  · rw [← hends, Category.assoc, hl, he₀]
  · rw [← hends, Category.assoc, hl, he₁]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp]
    have e : stdSimplex.δ (0 : Fin 2) ≫ lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const k) =
        SSet.const k ≫ endMap 1 K := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · exact SSet.yonedaEquiv.injective (stdSimplex.obj₀Equiv.injective rfl)
      · ext d x
        rfl
    simp only [Category.assoc]
    rw [reassoc_of% e, hlq]
    refine (congrArg (fun φ => SSet.yonedaEquiv (SSet.const k ≫ φ)) hv₁).trans ?_
    exact (congrArg SSet.yonedaEquiv (comp_const _ _)).trans (SSet.yonedaEquiv_const _)

namespace leftModuleFamily

variable {M : SSet.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌)

/-- The values of an arrow of left modules that forgets `{1, …, n}`, with its arrows at the start
that forget the steps, extend from the end, the object of `q` at the start and a simplicial
subset. -/
theorem exists_steps_part (h : IsCommutativeModule q s r) (C : K.Subcomplex) (n : ℕ)
    (hA : Δ[1] ⊗ (C : SSet.{u}) ⟶ leftModuleFamily q s r A)
    (hAb : hA ≫ toBase q s r A = fst _ _ ≫ forgetMap n)
    (hAc : ∀ x : (C : SSet.{u}) _⦋0⦌, IsCoCartesianEdge (toBase q s r A)
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const x) ≫ hA)))
    (c₀ : K ⟶ V) (hc₀ : c₀ ≫ q = SSet.const (NFin.pt n))
    (b : K ⟶ leftModuleFamily q s r A) (hb : b ≫ toBase q s r A = SSet.const (NMarked.pt 0))
    (h₀ : endMap 0 (C : SSet.{u}) ≫ hA ≫ toAlgebra q s r A = C.ι ≫ c₀)
    (h₁ : endMap 1 (C : SSet.{u}) ≫ hA = C.ι ≫ b) :
    ∃ (G : NDelta.{u} 1 ⊗ (Δ[1] ⊗ K) ⟶ M)
      (β : NDelta.{u} 1 ⊗ K ⟶ (coCartesianArrows q : SSet.{u})),
      G ≫ s = (NDelta.{u} 1 ◁ (fst _ _ ≫ forgetMap n)) ≫ uncurry (NMarked.addSteps ()) ∧
      (NDelta.{u} 1 ◁ (Δ[1] ◁ C.ι)) ≫ G = (NDelta.{u} 1 ◁ hA) ≫ value q s r A ∧
      (NDelta.{u} 1 ◁ endMap 1 K) ≫ G = (NDelta.{u} 1 ◁ b) ≫ value q s r A ∧
      (∀ (k : K _⦋0⦌) e, NDelta.IsLastVertexEdge e → IsCoCartesianEdge s
        (((NDelta.{u} 1 ◁ endMap 0 K) ≫ G).app _ (e, K.σ 0 k))) ∧
      (∀ x : (NDelta.{u} 1 ⊗ K) _⦋0⦌, IsCoCartesianEdge s
        (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const x) ≫
          swapOuter Δ[1] (NDelta.{u} 1) K ≫ G))) ∧
      β ≫ (coCartesianArrows q).ι ≫ arrowEnd V 0 = (NDelta.{u} 1 ◁ endMap 0 K) ≫ G ≫ r ∧
      β ≫ (coCartesianArrows q).ι ≫ arrowEnd V 1 = snd _ _ ≫ c₀ ∧
      β ≫ (coCartesianArrows q).ι ≫ (ihom (Δ[1] : SSet.{u})).map q =
        (NDelta.{u} 1 ◁ (SSet.const (NMarked.pt n) : K ⟶ _)) ≫
          nervePairArrow (MarkedFin.forgetSteps ()) ∧
      (NDelta.{u} 1 ◁ C.ι) ≫ β =
        (NDelta.{u} 1 ◁ (endMap 0 (C : SSet.{u}) ≫ hA)) ≫ objectEdges q s r A := by
  let mid : ∀ Y : SSet.{u}, ((NDelta.{u} 1) ⊗ Y) ⊗ Δ[1] ⟶ (NDelta.{u} 1) ⊗ (Δ[1] ⊗ Y) := fun Y =>
    lift (snd _ _) (fst _ _) ≫ swapOuter _ _ Y
  let out : ∀ Y : SSet.{u}, (NDelta.{u} 1) ⊗ (Δ[1] ⊗ Y) ⟶ ((NDelta.{u} 1) ⊗ Y) ⊗ Δ[1] := fun Y =>
    swapOuter _ _ Y ≫ lift (snd _ _) (fst _ _)
  let v : ((NDelta.{u} 1) ⊗ (C : SSet.{u})) ⊗ Δ[1] ⟶ M :=
    mid _ ≫ ((NDelta.{u} 1) ◁ hA) ≫ value q s r A
  have hv₀ : ι₀ ≫ v = ((NDelta.{u} 1) ◁ (endMap 0 (C : SSet.{u}) ≫ hA)) ≫ value q s r A := rfl
  have hv₁ : ι₁ ≫ v = ((NDelta.{u} 1) ◁ (endMap 1 (C : SSet.{u}) ≫ hA)) ≫ value q s r A := rfl
  have hv : v ≫ s =
      (((NDelta.{u} 1) ◁ C.ι) ≫ fst _ _) ▷ Δ[1] ≫ nerveHomotopy (MarkedFin.forgetSet.{u} n) := by
    have hvA : ((NDelta.{u} 1) ◁ hA) ≫ value q s r A ≫ s =
        ((NDelta.{u} 1) ◁ fst _ _) ≫ nerveHomotopy (MarkedFin.forgetSet.{u} n) := by
      rw [value_comp, ← MonoidalCategory.whiskerLeft_comp_assoc, hAb,
        MonoidalCategory.whiskerLeft_comp_assoc, addSteps_forgetEdge]
      rfl
    exact (congrArg (mid _ ≫ ·) hvA).trans rfl
  have : Mono ((NDelta.{u} 1) ◁ C.ι) := ⟨fun φ ψ hφψ => CartesianMonoidalCategory.hom_ext _ _
    (by simpa using hφψ =≫ fst _ _)
    ((cancel_mono C.ι).1 (by simpa using hφψ =≫ snd _ _))⟩
  have hb' : (((NDelta.{u} 1) ◁ b) ≫ value q s r A) ≫ s =
      fst _ _ ≫ nerveMap (MarkedFin.stepsOver.{u} 0) := by
    rw [Category.assoc, value_comp, ← MonoidalCategory.whiskerLeft_comp_assoc, hb]
    exact addSteps_const 0
  obtain ⟨G, β, hGs, hGi, hG₁, hGc, hGz, hβ₀, hβ₁, hβq, hβi⟩ :=
    StepArrows.exists_extension h.comp_eq n h ((NDelta.{u} 1) ◁ C.ι) (fst (NDelta.{u} 1) K) v hv
      (fun y => by
        refine (congrArg (IsCoCartesianEdge s) ?_).mpr
          (isCoCartesianEdge_value A h _ (hAc y.2) y.1)
        have e : lift (SSet.const y) (𝟙 (Δ[1] : SSet.{u})) ≫ mid _ ≫ ((NDelta.{u} 1) ◁ hA) =
            lift (SSet.const y.1) (lift (𝟙 _) (SSet.const y.2) ≫ hA) := rfl
        rw [reassoc_of% e, SSet.yonedaEquiv_comp]
        exact congrArg ((value q s r A).app _) (Prod.ext (SSet.yonedaEquiv_const_one y.1) rfl))
      (((NDelta.{u} 1) ◁ (endMap 0 (C : SSet.{u}) ≫ hA)) ≫ objectEdges q s r A)
      ((congrArg (((NDelta.{u} 1) ◁ (endMap 0 (C : SSet.{u}) ≫ hA)) ≫ ·)
        ((congrArg (· ≫ arrowEnd V 0) (Subcomplex.lift_ι _ (range_objectArrows_le A))).trans
          (objectArrows_sides A).1)).trans rfl)
      ((congrArg (((NDelta.{u} 1) ◁ (endMap 0 (C : SSet.{u}) ≫ hA)) ≫ ·)
        ((congrArg (· ≫ (ihom (Δ[1] : SSet.{u})).map q)
          (Subcomplex.lift_ι _ (range_objectArrows_le A))).trans
            (objectArrows_sides A).2.2)).trans
              ((congrArg (fun φ : (C : SSet.{u}) ⟶ NMarked.{u} Unit =>
                (NDelta.{u} 1 ◁ φ) ≫ nervePairArrow (MarkedFin.forgetSteps.{u} ()))
                ((congrArg (endMap 0 (C : SSet.{u}) ≫ ·) hAb).trans
                  (endMap_zero_forgetMap n))).trans
                (nervePairArrow_const (MarkedFin.forgetSteps ()) n)))
      (snd _ _ ≫ c₀) ((congrArg (snd (NDelta.{u} 1) K ≫ ·) hc₀).trans (comp_const _ _))
      ((congrArg (((NDelta.{u} 1) ◁ (endMap 0 (C : SSet.{u}) ≫ hA)) ≫ ·)
        ((congrArg (· ≫ arrowEnd V 1) (Subcomplex.lift_ι _ (range_objectArrows_le A))).trans
          (objectArrows_sides A).2.1)).trans
            ((congrArg (snd (NDelta.{u} 1) (C : SSet.{u}) ≫ ·) h₀).trans rfl))
      (((NDelta.{u} 1) ◁ b) ≫ value q s r A) hb'
      (by rw [hv₁, h₁, MonoidalCategory.whiskerLeft_comp_assoc])
  have hG₀' : ((NDelta.{u} 1) ◁ endMap 0 K) ≫ out K ≫ G = ι₀ ≫ G := rfl
  refine ⟨out K ≫ G, β, ?_, ?_, ?_, fun k e he => ?_, fun x => ?_, ?_, hβ₁, ?_, hβi⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (out K ≫ ·) hGs).trans ?_)
    rw [MonoidalCategory.whiskerLeft_comp_assoc, addSteps_forgetEdge]
    rfl
  · exact congrArg (out _ ≫ ·) hGi
  · exact hG₁
  · rw [hG₀']
    refine hGz (e, K.σ 0 k) ?_ ?_
    · change c₀.app _ (K.σ 0 k) = V.σ 0 (c₀.app _ (K.δ 1 (K.σ 0 k)))
      rw [σ_naturality_apply]
      exact congrArg (fun y => V.σ 0 (c₀.app _ y)) (δ_comp_σ_succ_apply (0 : Fin 1) k).symm
    · refine (congrArg (IsCoCartesianEdge s) ?_).mpr
        (isCoCartesianEdge_value_lastVertex A (b.app _ k) e he)
      exact congrArg ((value q s r A).app _) (Prod.ext rfl (σ_naturality_apply b 0 k))
  · exact hGc x
  · exact hβ₀
  · exact hβq.trans (nervePairArrow_const (MarkedFin.forgetSteps ()) n).symm

end leftModuleFamily

end InfinityCat
