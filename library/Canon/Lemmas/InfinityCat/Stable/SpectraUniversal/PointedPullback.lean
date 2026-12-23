import Canon.Lemmas.InfinityCat.Limits.FinalConeUnique
import Canon.Lemmas.InfinityCat.Limits.FunctorLimit
import Canon.Lemmas.InfinityCat.Stable.SquareCylinder
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant
import Canon.Lemmas.InfinityCat.TerminalSquare

/-!
# Zero objects and pullback squares of pointed objects

The functor that forgets the base point of pointed objects reflects and detects zero objects:
a pointed object is a zero object exactly when its underlying object is terminal.  It reflects
pullback squares, limits of arrows being computed at the two ends, and when the underlying
quasicategory has pullbacks it also preserves them (Lurie, *Higher algebra*, Remark 1.4.2.24 and
Lemma 1.4.2.19).

## Main results

* `InfinityCat.isZeroVertex_pointedObject_iff`: zero objects of pointed objects.
* `InfinityCat.isPullbackSquare_pointedObject_iff`: pullback squares of pointed objects.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C X L : SSet.{u}}

/-- A diagram all of whose values are strongly final is strongly final among the diagrams. -/
theorem isStronglyFinal_of_evalAt {x : ((ihom X).obj C) _⦋0⦌}
    (hx : ∀ k : X _⦋0⦌, IsStronglyFinal ((SSet.evalAt C k).app _ x)) : IsStronglyFinal x := by
  intro n σ hσ
  let A : (X ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
    (∂Δ[n + 1] : Subcomplex.{u} _).preimage (snd X Δ[n + 1])
  have hA : ∀ b : (X ⊗ Δ[n + 1] : SSet.{u}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => by
    change b.2 ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌)
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  let e : (A : SSet.{u}) ⟶ X ⊗ (∂Δ[n + 1] : SSet.{u}) :=
    lift (A.ι ≫ fst _ _) (Subcomplex.lift (A.ι ≫ snd _ _) (by
      rintro d _ ⟨w, rfl⟩
      exact w.2))
  obtain ⟨F, hF⟩ := exists_extension_of_isStronglyFinal A hA
    (e ≫ MonoidalClosed.uncurry σ) fun m b _ hbA => by
    let v := (X ⊗ Δ[n + 1] : SSet.{u}).map
      (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b
    have hv : e.app _ ⟨v, hA v⟩ =
        ((v.1, boundaryVertex n (Fin.last (n + 1))) : (X ⊗ (∂Δ[n + 1] : SSet.{u})) _⦋0⦌) :=
      Prod.ext rfl (Subtype.ext (SSet.stdSimplex.ext _ _ fun _ =>
        last_of_notMem_boundary b.2 hbA))
    change IsStronglyFinal ((MonoidalClosed.uncurry σ).app _ (e.app _ ⟨v, hA v⟩))
    rw [hv, MonoidalClosed.uncurry_eq]
    change IsStronglyFinal (((ihom.ev X).app C).app _
      (v.1, σ.app _ (boundaryVertex n (Fin.last (n + 1)))))
    rw [hσ, ev_app_vertex, ← evalAt_app_eq_homOfVertex_app]
    exact hx _
  refine ⟨MonoidalClosed.curry F, MonoidalClosed.uncurry_injective ?_⟩
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  ext d ⟨k, z⟩
  exact congrArg (fun φ : (A : SSet.{u}) ⟶ C => φ.app d ⟨(k, z.1), z.2⟩) hF

variable [Quasicategory C]

/-- The target of a zero object of pointed objects is terminal, and conversely. -/
theorem isZeroVertex_pointedObject_iff (f : (pointedObjectCategory C : SSet.{u}) _⦋0⦌) :
    IsZeroVertex (pointedObjectCategory C : SSet.{u}) f ↔
      IsHomTerminal C ((pointedObjectCategory.forget C).app _ f) := by
  have : Quasicategory (pointedObjectCategory C : SSet.{u}) := fullSubcomplex_isQuasicategory _
  have ht := isHomTerminal_evalAt_zero f
  have hz := isZeroVertex_constPointedObject ht
  have hforget : (pointedObjectCategory.forget C).app _ (constPointedObject ht) =
      (evalAt C (SSet.stdSimplex.obj₀Equiv.symm 0)).app _ f.1 := by
    refine (evalAt_app_diagramVertex (SSet.const ((evalAt C (SSet.stdSimplex.obj₀Equiv.symm 0)).app
      _ f.1) : (Δ[1] : SSet.{u}) ⟶ C) (SSet.stdSimplex.obj₀Equiv.symm 1)).trans ?_
    exact InitialVertex.const_app_zero _ _
  constructor
  · intro h
    obtain ⟨e⟩ := ((isStronglyFinal_iff_isHomTerminal f).2 h.2).nonempty_edge
      (constPointedObject ht)
    have he := (((isStronglyFinal_iff_isHomTerminal _).2 hz.2).isInvertibleEdge
      ((isStronglyFinal_iff_isHomTerminal f).2 h.2) e).map (pointedObjectCategory.forget C)
    exact (isStronglyFinal_iff_isHomTerminal _).1 (((isStronglyFinal_iff_isHomTerminal _).2
      (hforget.symm ▸ ht)).of_edge_from he)
  · intro h
    have hf : IsStronglyFinal f.1 := isStronglyFinal_of_evalAt fun k => by
      obtain ⟨j, rfl⟩ := (SSet.stdSimplex.obj₀Equiv (n := 1)).symm.surjective k
      refine (isStronglyFinal_iff_isHomTerminal _).2 ?_
      fin_cases j
      exacts [ht, h]
    have hT : IsHomTerminal (pointedObjectCategory C : SSet.{u}) f :=
      (SSet.isFullInclusion_fullSubcomplex _).isHomTerminal_of_app
        ((isStronglyFinal_iff_isHomTerminal _).1 hf)
    refine ⟨IsStronglyInitial.isHomInitial ?_, hT⟩
    obtain ⟨e⟩ := ((isStronglyFinal_iff_isHomTerminal f).2 hT).nonempty_edge
      (constPointedObject ht)
    obtain ⟨I⟩ := (((isStronglyFinal_iff_isHomTerminal _).2 hz.2).isInvertibleEdge
      ((isStronglyFinal_iff_isHomTerminal f).2 hT) e).nonempty_invStruct
    exact (isStronglyInitial_of_isHomInitial hz.1).of_invStruct I

/-- A final cone over a diagram of terminal objects has a terminal apex. -/
theorem IsFinalCone.isHomTerminal_apex {h : L ⊗ Δ[1] ⟶ C} {x t : C _⦋0⦌}
    (hh : IsFinalCone h x) (h₀ : ι₀ ≫ h = const x) (ht : IsHomTerminal C t)
    (hl : ∀ l, IsHomTerminal C ((ι₁ ≫ h).app (op ⦋0⦌) l)) : IsHomTerminal C x := by
  obtain ⟨H, hH₀, hH₁⟩ := exists_transformation_const_of_isHomTerminal ht (ι₁ ≫ h) hl
  have hH : IsFinalCone H t := isFinalCone_of_isHomTerminal H t ht (by rw [hH₁]; exact hl)
  obtain ⟨c, c', e, -, hc, -, hc', he⟩ := hh.exists_comparison rfl hH₁ h₀ hH₀ hH
  subst hc hc'
  exact (isStronglyFinal_iff_isHomTerminal _).1
    (((isStronglyFinal_iff_isHomTerminal _).2 ht).of_edge_to he)

/-- A cone of pointed objects is final when the cone under the forgetful functor is. -/
theorem isFinalCone_pointedObject_of_forget
    {h : L ⊗ Δ[1] ⟶ (pointedObjectCategory C : SSet.{u})}
    {x : (pointedObjectCategory C : SSet.{u}) _⦋0⦌}
    (hh : IsFinalCone (h ≫ pointedObjectCategory.forget C)
      ((pointedObjectCategory.forget C).app _ x)) :
    IsFinalCone h x := by
  refine IsFinalCone.of_isFullInclusion (SSet.isFullInclusion_fullSubcomplex _)
    (isFinalCone_of_evalAt fun k => ?_)
  obtain ⟨j, rfl⟩ := (SSet.stdSimplex.obj₀Equiv (n := 1)).symm.surjective k
  fin_cases j
  · exact isFinalCone_of_isHomTerminal _ _ (isHomTerminal_evalAt_zero x) fun l =>
      isHomTerminal_evalAt_zero ((ι₁ ≫ h).app _ l)
  · exact hh

/-- In a quasicategory with the limits of a shape, a cone of pointed objects of that shape is
final exactly when the cone under the forgetful functor is. -/
theorem isFinalCone_pointedObject_iff
    (hC : ∀ p : L ⟶ C, ∃ (c : L ⊗ Δ[1] ⟶ C) (y : C _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y)
    {h : L ⊗ Δ[1] ⟶ (pointedObjectCategory C : SSet.{u})}
    {x : (pointedObjectCategory C : SSet.{u}) _⦋0⦌} (h₀ : ι₀ ≫ h = const x) :
    IsFinalCone h x ↔ IsFinalCone (h ≫ pointedObjectCategory.forget C)
      ((pointedObjectCategory.forget C).app _ x) := by
  refine ⟨fun hh => ?_, isFinalCone_pointedObject_of_forget⟩
  let P := pointedObjectCategory C
  have : Quasicategory (P : SSet.{u}) := fullSubcomplex_isQuasicategory _
  obtain ⟨h', x', h'₁, h'₀, -, hk⟩ := exists_isFinalCone_evalAt (ι₁ ≫ h ≫ P.ι) hC
  have hx' : x' ∈ P.obj (op ⦋0⦌) := by
    apply (mem_pointedObjectCategory_iff x').2
    rw [← evalAt_app_eq_homOfVertex_app]
    refine (hk _).isHomTerminal_apex ?_ (isHomTerminal_evalAt_zero x) fun l => ?_
    · rw [reassoc_of% h'₀, const_comp]
    · rw [reassoc_of% h'₁]
      exact isHomTerminal_evalAt_zero ((ι₁ ≫ h).app _ l)
  obtain ⟨g, rfl⟩ := (SSet.isFullInclusion_fullSubcomplex _).exists_lift h' (i := P.ι) fun y => by
    obtain ⟨l, t⟩ := y
    obtain ⟨j, rfl⟩ := (SSet.stdSimplex.obj₀Equiv (n := 1)).symm.surjective t
    fin_cases j
    · refine ⟨⟨x', hx'⟩, ?_⟩
      exact ((congrArg (fun φ : L ⟶ (ihom Δ[1]).obj C => φ.app _ l) h'₀).trans
        (const_app_vertex x' l)).symm.trans
        (congrArg (h'.app (op ⦋0⦌)) (Prod.ext rfl (const_app_vertex (X := L)
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) l)))
    · refine ⟨(ι₁ ≫ h).app _ l, ?_⟩
      exact (congrArg (fun φ : L ⟶ (ihom Δ[1]).obj C => φ.app _ l) h'₁).symm.trans
        (congrArg (h'.app (op ⦋0⦌)) (Prod.ext rfl (const_app_vertex (X := L)
          (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) l)))
  have hg₀ : ι₀ ≫ g = const (⟨x', hx'⟩ : (P : SSet.{u}) _⦋0⦌) := by
    rw [← cancel_mono P.ι, Category.assoc, h'₀]
    exact (const_comp (⟨x', hx'⟩ : (P : SSet.{u}) _⦋0⦌) P.ι).symm
  have hg₁ : ι₁ ≫ h = ι₁ ≫ g := by
    rw [← cancel_mono P.ι, Category.assoc, Category.assoc, h'₁]
  have hF : IsFinalCone (g ≫ pointedObjectCategory.forget C)
      ((pointedObjectCategory.forget C).app _ ⟨x', hx'⟩) :=
    (Category.assoc g P.ι _) ▸ hk (SSet.stdSimplex.obj₀Equiv.symm 1)
  exact hh.comp_of_comp _ hg₁ h₀ hg₀ (isFinalCone_pointedObject_of_forget hF) hF

/-- **In a quasicategory with pullbacks a square of pointed objects is a pullback square exactly
when the square under the forgetful functor is.** -/
theorem isPullbackSquare_pointedObject_iff
    (hC : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ (c : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ C) (y : C _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y)
    (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (pointedObjectCategory C : SSet.{u})) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s) ↔
      IsPullbackSquare ((unitSquareTriangle 0 1).map (s ≫ pointedObjectCategory.forget C))
        ((unitSquareTriangle 1 0).map (s ≫ pointedObjectCategory.forget C)) := by
  have : Quasicategory (pointedObjectCategory C : SSet.{u}) := fullSubcomplex_isQuasicategory _
  rw [isPullbackSquare_iff_isFinalCone, isPullbackSquare_iff_isFinalCone,
    isFinalCone_pointedObject_iff hC (ι₀_cospanCollapse_comp s), Category.assoc]
  rfl

end InfinityCat
