import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.FinalOfHomotopyBijective
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExchangeFinal

/-!
# Final objects over an object in the homotopy category

A strongly final object of `F / d` is an arrow `ε : F a ⟶ d` through which every arrow from a
value of `F` to `d` factors in exactly one way in the homotopy category.

## Main results

* `InfinityCat.overObjects.exists_edge_of_homMk_comp_eq`: commutative triangles give edges.
* `InfinityCat.overObjects.bijective_map_comp_of_isStronglyFinal`: unique factorisation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace InfinityCat.overObjects

variable {C D : SSet.{u}} {F : C ⟶ D} {d : D _⦋0⦌} [Quasicategory D] {x a : C _⦋0⦌}
  {δ : Edge (F.app _ x) d} {ε : Edge (F.app _ a) d}

/-- A triangle that commutes in the homotopy category is an edge over `d`. -/
theorem exists_edge_of_homMk_comp_eq (f : Edge x a)
    (h : HomotopyCategory.homMk (f.map F).toTruncated ≫ HomotopyCategory.homMk ε.toTruncated =
      HomotopyCategory.homMk δ.toTruncated) :
    ∃ e : Edge (SSet.yonedaEquiv (pointOfEdge δ)) (SSet.yonedaEquiv (pointOfEdge ε)),
      (base F d).app _ e.edge = f.edge := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (f.map F) ε δ).2 h
  let τ : Δ[2] ⟶ D := SSet.yonedaEquiv.symm s.simplex
  have c₀ : ι₀ ≫ collapse = SSet.stdSimplex.δ 2 := by
    refine SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun l => ?_)
    fin_cases l <;> rfl
  have c₁ : ι₁ ≫ collapse = SSet.const (stdSimplex.obj₀Equiv.symm 2) := by
    refine SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun l => ?_)
    fin_cases l <;> rfl
  have cδ : ∀ i : Fin 2, (SSet.stdSimplex.δ (n := 0) i ▷ Δ[1]) ≫ collapse =
      snd _ _ ≫ SSet.stdSimplex.δ i.castSucc := fun i => by
    refine SSet.hom_ext fun ⟨⟨q⟩⟩ => ConcreteCategory.hom_ext _ _ fun ⟨z, t⟩ =>
      SSet.stdSimplex.ext _ _ fun l => ?_
    exact (by decide : ∀ (i : Fin 2) (z : Fin 1) (b : Fin 2),
      (if b = 0 then (if i.succAbove z = 0 then (0 : Fin 3) else 1) else 2) =
        i.castSucc.succAbove b) i (z l) (t l)
  let g : Δ[1] ⟶ overObjects F d := mk (SSet.yonedaEquiv.symm f.edge) (collapse ≫ τ)
    (by
      rw [← Category.assoc, c₀, stdSimplex.δ_comp_yonedaEquiv_symm, s.d₂]
      exact (SSet.yonedaEquiv_symm_comp _ _).symm)
    (by
      rw [← Category.assoc, c₁, const_comp]
      refine congrArg SSet.const ?_
      rw [← ε.tgt_eq, ← yonedaEquiv_symm_app_rev ε.edge 0, ← s.d₀,
        ← stdSimplex.δ_comp_yonedaEquiv_symm]
      exact congrArg (τ.app _) (SSet.stdSimplex.ext _ _ fun _ => rfl))
  have hg : ∀ i : Fin 2, (overObjects F d).δ i (SSet.yonedaEquiv g) =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (n := 0) i ≫ g) := fun i => by
    apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine ⟨Edge.mk (SSet.yonedaEquiv g) ?_ ?_, ?_⟩
  · rw [hg]
    refine congrArg SSet.yonedaEquiv (hom_ext ?_ ?_)
    · rw [Category.assoc, mk_base, pointOfEdge_base, stdSimplex.δ_comp_yonedaEquiv_symm, f.src_eq]
    · rw [homotopy_comp, homotopy_mk, homotopy_pointOfEdge, reassoc_of% (cδ 1)]
      change snd _ _ ≫ SSet.stdSimplex.δ 1 ≫ τ = _
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₁]
  · rw [hg]
    refine congrArg SSet.yonedaEquiv (hom_ext ?_ ?_)
    · rw [Category.assoc, mk_base, pointOfEdge_base, stdSimplex.δ_comp_yonedaEquiv_symm, f.tgt_eq]
    · rw [homotopy_comp, homotopy_mk, homotopy_pointOfEdge, reassoc_of% (cδ 0)]
      change snd _ _ ≫ SSet.stdSimplex.δ 0 ≫ τ = _
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, s.d₀]
  · change (base F d).app _ (SSet.yonedaEquiv g) = _
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (mk_base _ _ _ _)).trans (Equiv.apply_symm_apply _ _))

/-- **Every arrow to `d` factors through a final one uniquely in the homotopy category.** -/
theorem bijective_map_comp_of_isStronglyFinal [Quasicategory C]
    (hε : IsStronglyFinal (SSet.yonedaEquiv (pointOfEdge ε))) (x : C _⦋0⦌) :
    Function.Bijective fun g : HomotopyCategory.mk (V := (truncation 2).obj C) x ⟶
        HomotopyCategory.mk a =>
      (mapHomotopyCategory ((truncation 2).map F)).map g ≫
        HomotopyCategory.homMk ε.toTruncated := by
  have := quasicategory_overObjects F d
  refine ⟨fun g g' hg => ?_, fun w => ?_⟩
  · obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq g
    obtain ⟨f', rfl⟩ := TwoCells.exists_homMk_eq g'
    obtain ⟨δ, hδ⟩ := TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk (f.map F).toTruncated ≫ HomotopyCategory.homMk ε.toTruncated)
    obtain ⟨e, he⟩ := exists_edge_of_homMk_comp_eq f hδ.symm
    obtain ⟨e', he'⟩ := exists_edge_of_homMk_comp_eq f' (hg.symm.trans hδ.symm)
    obtain ⟨s⟩ := hε.nonempty_compStruct (Edge.id _) e e'
    have key : ∀ {p q : C _⦋0⦌}, p = x → q = a → ∀ (i : Edge p p) (u v : Edge p q),
        i.edge = C.σ 0 p → Edge.CompStruct i u v → u.edge = f.edge → v.edge = f'.edge →
        HomotopyCategory.homMk f.toTruncated = HomotopyCategory.homMk f'.toTruncated := by
      rintro p q rfl rfl i u v hi c hu hv
      obtain rfl : u = f := Edge.ext hu
      obtain rfl : v = f' := Edge.ext hv
      obtain rfl : i = Edge.id _ := Edge.ext hi
      rw [← HomotopyCategory.homMk_comp_homMk c.toTruncated]
      exact ((congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans (Category.id_comp _)).symm
    exact key (base_app_pointOfEdge δ) (base_app_pointOfEdge ε) _ _ _
      (SSet.σ_naturality_apply (base F d) 0 _) (s.map (base F d)) he he'
  · obtain ⟨δ, rfl⟩ := TwoCells.exists_homMk_eq w
    obtain ⟨e⟩ := hε.nonempty_edge (SSet.yonedaEquiv (pointOfEdge δ))
    obtain ⟨f, -, hf⟩ := exists_comp_eq_of_edge e
    exact ⟨HomotopyCategory.homMk f.toTruncated, hf⟩

end InfinityCat.overObjects
