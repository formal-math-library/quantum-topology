import Canon.Lemmas.InfinityCat.LocalObjects.Reflection

/-!
# Local objects under filtered colimits

An edge that is orthogonal to the fat slices over the values of a diagram is orthogonal to the fat
slice over an object under the diagram, as soon as the extension problems at this object factor
through the diagram: so the local objects are closed under `κ`-filtered colimits when the sources
and targets of the edges are `κ`-compact (Lurie, *Higher topos theory*, proof of Proposition
5.5.4.15).

## Main results

* `InfinityCat.IsOrth.exists_extension`: extensions from the rims of prisms.
* `InfinityCat.isOrth_of_values`: the closure property.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {R C : SSet.{u}} {π : R ⟶ C}

/-- Along an orthogonal edge lifts on the rim of a prism extend to the prism. -/
theorem IsOrth.exists_extension {e : Δ[1] ⟶ C}
    (h : IsOrth π e (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])) (n : ℕ)
    (g : (prismRim n : SSet.{u}) ⟶ R) (hg : g ≫ π = (prismRim n).ι ≫ snd _ _ ≫ e) :
    ∃ g' : Δ[n] ⊗ Δ[1] ⟶ R, (prismRim n).ι ≫ g' = g ∧ g' ≫ π = snd _ _ ≫ e := by
  let M : (Δ[n] : SSet.{u}).Subcomplex := ∂Δ[n]
  let Λ : (Δ[1] : SSet.{u}).Subcomplex := Λ[1, 0]
  obtain ⟨g', hg₁, hg₂, hg'⟩ := h M
    ((Δ[n] : SSet.{u}) ◁ (SSet.const hornZeroVertex : Δ[0] ⟶ (Λ : SSet.{u})) ≫
      Subcomplex.unionProd.ι₁ M Λ ≫ g)
    (Subcomplex.unionProd.ι₂ M Λ ≫ g)
    (by
      rw [Category.assoc, Category.assoc, hg, Subcomplex.unionProd.ι₁_ι_assoc,
        whiskerLeft_snd_assoc, whiskerLeft_snd_assoc]
      rfl)
    (by rw [Category.assoc, hg, Subcomplex.unionProd.ι₂_ι_assoc, whiskerRight_snd_assoc])
    (by
      ext d ⟨m, o⟩
      exact congrArg (g.app d) (Subtype.ext (Prod.ext rfl rfl)))
  refine ⟨g', (Subcomplex.unionProd.isPushout M Λ).hom_ext ?_ ?_, hg'⟩
  · ext d ⟨b, t⟩
    have ht : t.1 = endSimplex d 0 :=
      congrArg (fun ψ : (Λ[1, 0] : SSet.{u}) ⟶ Δ[1] => ψ.app d t) horn_one_zero_ι
    refine Eq.trans (congrArg (fun r => g'.app d (b, r)) ht) ?_
    refine (congrArg (fun φ : Δ[n] ⊗ Δ[0] ⟶ R => φ.app d
      (b, (stdSimplex.isTerminalObj₀.from Δ[n]).app d b)) hg₁).trans ?_
    exact congrArg (g.app d) (Subtype.ext (Prod.ext rfl ht.symm))
  · rw [Subcomplex.unionProd.ι₂_ι_assoc]
    exact hg₂

/-- An edge orthogonal to the fat slices over the values of a diagram is orthogonal to the fat
slice over an object under it when the extension problems there factor through the diagram. -/
theorem isOrth_of_values [Quasicategory C] {J : SSet.{u}} {y : C _⦋0⦌}
    (l : J ⟶ altSliceOver (SSet.yonedaEquiv.symm y)) (s : C _⦋1⦌)
    (hfac : ∀ (n : ℕ) (g : (prismRim n : SSet.{u}) ⟶ altSliceOver (SSet.yonedaEquiv.symm y)),
      g ≫ altSliceOver.forget _ = (prismRim n).ι ≫ snd _ _ ≫ SSet.yonedaEquiv.symm s →
        ∃ (k : J _⦋0⦌) (G : (prismRim n : SSet.{u}) ⊗ Δ[1] ⟶
          altSliceOver (SSet.yonedaEquiv.symm y)),
          ι₀ ≫ G = g ∧ ι₁ ≫ G = SSet.const (l.app _ k))
    (hloc : ∀ k : J _⦋0⦌, IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm
      ((l ≫ altSliceOver.forget _).app _ k) : Δ[0] ⟶ C)) (SSet.yonedaEquiv.symm s)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])) :
    IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm y : Δ[0] ⟶ C)) (SSet.yonedaEquiv.symm s)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) := by
  refine isOrth_of_solved l s hfac fun k n c =>
    ⟨SSet.const k, const_app_vertex k _, ?_⟩
  obtain ⟨g, hg, hgp⟩ := exists_lift_of_cocone _ c.1 c.2.2 c.2.1
  obtain ⟨g', hg'g, hg'p⟩ := (hloc k).exists_extension n g hgp
  refine SolvesProblem.of_extension (g' ▷ Δ[1] ≫ altSliceOver.cocone _) ?_ ?_ ?_ _
  · rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone, hg'p]
  · rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]
  · rw [← comp_whiskerRight_assoc, hg'g, hg]

end InfinityCat
