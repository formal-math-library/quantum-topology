/-
Fibres of discrete left fibrations.
-/
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.DiscreteLeftFibration

/-!
# Fibres of discrete left fibrations

The fibre of a map of simplicial sets over a vertex is a pullback.  For a discrete left fibration it
is a discrete simplicial set, on the vertices over the vertex.

## Main results

* `InfinityCat.isPullback_fibre_const`: the pullback.
* `InfinityCat.IsDiscreteLeftFibration.nonempty_discrete_iso_fibre`: discreteness.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

variable {X T : SSet.{u}}

/-- The fibre over a vertex is a pullback. -/
theorem isPullback_fibre_const (q : X ⟶ T) (t : T _⦋0⦌) :
    IsPullback (fibre q t).ι (stdSimplex.isTerminalObj₀.from _) q
      (SSet.const (X := (Δ[0] : SSet.{u})) t) := by
  refine ⟨⟨(fibre_ι_comp q t).trans (SSet.comp_const _ _).symm⟩,
    ⟨Limits.PullbackCone.IsLimit.mk _ (fun s => Subcomplex.lift s.fst (range_le_fibre _ _ _
      (s.condition.trans (SSet.comp_const _ _)))) (fun s => rfl)
      (fun s => stdSimplex.isTerminalObj₀.hom_ext _ _) fun s m h₁ _ =>
        (cancel_mono (fibre q t).ι).1 h₁⟩⟩

/-- **The fibres of a discrete left fibration are discrete.** -/
theorem IsDiscreteLeftFibration.nonempty_discrete_iso_fibre {q : X ⟶ T}
    (hq : IsDiscreteLeftFibration q) (t : T _⦋0⦌) :
    Nonempty (HigherCat.discrete.obj {x : X _⦋0⦌ // q.app _ x = t} ≅
      (fibre q t : SSet.{u})) := by
  have hc : ∀ {d : SimplexCategoryᵒᵖ} (x : {x : X _⦋0⦌ // q.app _ x = t}),
      X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x.1 ∈ (fibre q t).obj d := fun {d} x =>
    (Subcomplex.mem_ofSimplex_obj_iff t _).2 ⟨SimplexCategory.const _ _ 0, by
      rw [NatTrans.naturality_apply, x.2]⟩
  let h : HigherCat.discrete.obj {x : X _⦋0⦌ // q.app _ x = t} ⟶ (fibre q t : SSet.{u}) :=
    { app d := ↾fun x => ⟨_, hc x⟩
      naturality d d' θ := by
        ext x
        exact Subtype.ext ((congrArg (fun f : d'.unop ⟶ ⦋0⦌ => X.map f.op x.1)
          (Subsingleton.elim _ (θ.unop ≫ SimplexCategory.const _ _ 0))).trans
            (ConcreteCategory.congr_hom (X.map_comp (SimplexCategory.const d.unop ⦋0⦌ 0).op θ)
              x.1)) }
  have hv : ∀ {n : ℕ} (x : X _⦋0⦌),
      vertexOf (X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x) 0 = x := fun {n} x =>
    (vertexOf_map _ _ _).trans (by
      refine (congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ => X.map f.op x)
        (Subsingleton.elim _ (𝟙 _))).trans ?_
      exact ConcreteCategory.congr_hom (X.map_id _) x)
  have : ∀ d, IsIso (h.app d) := by
    rintro ⟨⟨n⟩⟩
    refine (isIso_iff_bijective _).2 ⟨fun x y e => Subtype.ext ?_, fun ⟨y, hy⟩ => ?_⟩
    · exact (hv x.1).symm.trans ((congrArg (fun z => vertexOf z.1 0) e).trans (hv y.1))
    · have hz : q.app _ (vertexOf y 0) = t := (vertex_mem_fibre_iff q t _).1
        ((fibre q t).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op hy)
      refine ⟨⟨vertexOf y 0, hz⟩, Subtype.ext (hq.eq_of_app_eq ?_ (hv _))⟩
      have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp q t) (op ⦋n⦌)) ⟨y, hy⟩
      refine Eq.trans ?_ h₁.symm
      exact (NatTrans.naturality_apply q _ _).trans (congrArg (T.map _) hz)
  have : IsIso h := NatIso.isIso_of_isIso_app h
  exact ⟨asIso h⟩

end InfinityCat

end
