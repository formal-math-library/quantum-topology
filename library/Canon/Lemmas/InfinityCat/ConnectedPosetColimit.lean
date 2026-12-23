import Canon.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.LastVertex
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Colimits of connected shape in the nerve of a partial order

If any two vertices of `K` are joined by edges in both directions, a `K`-indexed diagram in
the nerve of a partial order is constant.  So it has its value as colimit, and every map
between two such nerves preserves it.

## Main results

* `InfinityCat.hasColimitsOfShape_nerve_of_joined`
* `InfinityCat.preservesColimitsOfShape_nerve_of_joined`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K : SSet.{u}} (hK : ∀ a b : K _⦋0⦌, Nonempty (Edge a b)) {P : Type u} [PartialOrder P]

include hK

/-- A diagram in the nerve of a partial order, on a shape whose vertices are joined in both
directions, takes one value. -/
theorem eq_const_nerve_of_joined (k₀ : K _⦋0⦌) (p : K ⟶ nerve P) :
    p = SSet.const (p.app _ k₀) := by
  refine nerve_hom_ext_of_isThin fun k => ?_
  obtain ⟨e⟩ := hK k k₀
  obtain ⟨e'⟩ := hK k₀ k
  rw [const_app_vertex]
  exact nerveEquiv.injective (le_antisymm (leOfHom (nerve.homEquiv (e.map p)))
    (leOfHom (nerve.homEquiv (e'.map p))))

/-- The nerve of a partial order has the colimits of a shape with a vertex whose vertices are
joined in both directions. -/
theorem hasColimitsOfShape_nerve_of_joined (k₀ : K _⦋0⦌) : HasColimitsOfShape K (nerve P) := by
  intro p
  obtain ⟨x, hx⟩ := nerveEquiv.symm.surjective (p.app _ k₀)
  have hp : p = SSet.const (nerveEquiv.symm x) :=
    (eq_const_nerve_of_joined hK k₀ p).trans (congrArg SSet.const hx.symm)
  refine ⟨SSet.const (nerveEquiv.symm x), nerveEquiv.symm x, (comp_const _ _).trans hp.symm,
    (isColimitCocone_nerve_iff _ x).2 ⟨comp_const _ _, ?_⟩⟩
  have : Nonempty (K _⦋0⦌) := ⟨k₀⟩
  have hval : (fun k : K _⦋0⦌ => nerveEquiv ((ι₀ ≫ (SSet.const (nerveEquiv.symm x) :
      K ⊗ Δ[1] ⟶ nerve P)).app _ k)) = fun _ => x := funext fun k => by
    have e : (ι₀ ≫ (SSet.const (nerveEquiv.symm x) : K ⊗ Δ[1] ⟶ nerve P)) =
        SSet.const (nerveEquiv.symm x) := comp_const _ _
    exact (congrArg nerveEquiv ((congrArg (fun φ : K ⟶ nerve P => φ.app (op ⦋0⦌) k) e).trans
      (const_app_vertex _ k))).trans (nerveEquiv.apply_symm_apply x)
  rw [hval, Set.range_const]
  exact isLUB_singleton

/-- Every map between nerves of partial orders preserves the colimits of a shape with a vertex
whose vertices are joined in both directions. -/
theorem preservesColimitsOfShape_nerve_of_joined (k₀ : K _⦋0⦌) {P' : Type u} [PartialOrder P']
    (G : nerve P ⟶ nerve P') : PreservesColimitsOfShape K G := by
  intro h x hx
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨h₁, hlub⟩ := (isColimitCocone_nerve_iff h a).1 hx
  obtain ⟨b, hb⟩ := nerveEquiv.symm.surjective
    (G.app (op ⦋0⦌) (nerveEquiv.symm a : (nerve P) _⦋0⦌))
  refine hb ▸ (isColimitCocone_nerve_iff (h ≫ G) b).2 ⟨?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) h₁).trans
      ((const_comp _ G).trans (congrArg SSet.const hb.symm)))
  · have : Nonempty (K _⦋0⦌) := ⟨k₀⟩
    obtain ⟨c, hc⟩ := nerveEquiv.symm.surjective ((ι₀ ≫ h).app _ k₀)
    have hp : ι₀ ≫ h = SSet.const (nerveEquiv.symm c) :=
      (eq_const_nerve_of_joined hK k₀ _).trans (congrArg SSet.const hc.symm)
    have hc' : c = a := by
      have hval : (fun k : K _⦋0⦌ => nerveEquiv ((ι₀ ≫ h).app _ k)) = fun _ => c :=
        funext fun k => (congrArg nerveEquiv ((congrArg (fun φ : K ⟶ nerve P => φ.app (op ⦋0⦌) k)
          hp).trans (const_app_vertex _ k))).trans (nerveEquiv.apply_symm_apply c)
      rw [hval, Set.range_const] at hlub
      exact isLUB_singleton.unique hlub
    have hval : (fun k : K _⦋0⦌ => nerveEquiv ((ι₀ ≫ h ≫ G).app _ k)) = fun _ => b :=
      funext fun k => by
        have e : ι₀ ≫ h ≫ G = SSet.const (nerveEquiv.symm b) :=
          (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) hp).trans
            ((const_comp _ G).trans (congrArg SSet.const (by rw [hb, hc']))))
        exact (congrArg nerveEquiv ((congrArg (fun φ : K ⟶ nerve P' => φ.app (op ⦋0⦌) k) e).trans
          (const_app_vertex _ k))).trans (nerveEquiv.apply_symm_apply b)
    rw [hval, Set.range_const]
    exact isLUB_singleton

end InfinityCat
