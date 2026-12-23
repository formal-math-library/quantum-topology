import Canon.Lemmas.InfinityCat.LocalObjects.Cells
import Canon.Lemmas.InfinityCat.LocalObjects.Cone

/-!
# Orthogonal components of a transformation are closed under colimits

Let `T : C ⊗ Δ[1] ⟶ M` be a transformation and let `π` lift homotopies from the end `1`.  If a
cocone in `C` has both images orthogonal at the base of the cone and the components of `T` at the
values of its diagram are orthogonal edges, then the component at its vertex is orthogonal.  So
the objects whose component is a local equivalence are closed under colimits that both ends of
`T` preserve (compare Lurie, *Higher topos theory*, Proposition 5.5.4.15).

## Main results

* `InfinityCat.LiftsHomotopiesFromOne.isOrth_component_of_cocone`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {R M C U : SSet.{u}} {π : R ⟶ M}

open Classical in
/-- The inclusion of the base in the cone is a monomorphism. -/
theorem mono_coneBase (U : SSet.{u}) : Mono (coneBase U) := by
  have : ∀ d, Mono ((coneBase U).app d) := fun d => by
    rw [mono_iff_injective]
    intro a b hab
    have sq : IsPushout ((ι₁ : U ⟶ U ⊗ Δ[1]).app d) ((stdSimplex.isTerminalObj₀.from U).app d)
        ((pushout.inl (ι₁ : U ⟶ U ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from U)).app d)
        ((pushout.inr (ι₁ : U ⟶ U ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from U)).app d) :=
      (IsPushout.of_hasPushout (ι₁ : U ⟶ U ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from U)).map
        ((CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj d)
    let f : (U ⊗ Δ[1] : SSet.{u}).obj d ⟶ Option (U.obj d) :=
      ↾fun z => if z.2 = endSimplex d 1 then none else some z.1
    let ψ := sq.desc f (↾fun _ => none) (ConcreteCategory.hom_ext _ _ fun x => if_pos rfl)
    have hψ : ∀ x : U.obj d, ψ ((coneBase U).app d x) = some x := fun x =>
      (ConcreteCategory.congr_hom (sq.inl_desc f _ _)
        ((x, endSimplex d 0) : (U ⊗ Δ[1] : SSet.{u}).obj d)).trans
        (if_neg fun (h : endSimplex d 0 = endSimplex d 1) =>
          (show (0 : Fin 2) ≠ 1 by decide)
            (congrArg (fun t : (Δ[1] : SSet.{u}).obj d => stdSimplex.asOrderHom t 0) h :))
    exact Option.some_injective _ ((hψ a).symm.trans ((congrArg ψ hab).trans (hψ b)))
  exact NatTrans.mono_of_mono_app _

/-- The cylinder on a monomorphism is a monomorphism. -/
theorem mono_whiskerRight_interval {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
    Mono (i ▷ (Δ[1] : SSet.{u})) := by
  have : ∀ d, Mono ((i ▷ (Δ[1] : SSet.{u})).app d) := fun d => by
    rw [mono_iff_injective]
    intro a b hab
    have hi := (mono_iff_injective (i.app d)).1 inferInstance
    exact Prod.ext (hi (congrArg (fun z : (Y ⊗ Δ[1] : SSet.{u}).obj d => z.1) hab))
      (congrArg (fun z : (Y ⊗ Δ[1] : SSet.{u}).obj d => z.2) hab :)
  exact NatTrans.mono_of_mono_app _

/-- The component at the vertex of a cocone is orthogonal when those at the values of its diagram
are, and the bases of the cones of the two images of the cocone are. -/
theorem LiftsHomotopiesFromOne.isOrth_component_of_cocone (hπ : LiftsHomotopiesFromOne π)
    (T : C ⊗ Δ[1] ⟶ M) (h : U ⊗ Δ[1] ⟶ C) {x : C _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    (h₀ : IsOrth π (coneDesc h x hx ≫ ι₀ ≫ T) (coneBase U))
    (h₁ : IsOrth π (coneDesc h x hx ≫ ι₁ ≫ T) (coneBase U))
    (hU : ∀ k : U _⦋0⦌, IsOrth π (lift (SSet.const ((ι₀ ≫ h).app _ k)) (𝟙 Δ[1]) ≫ T)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])) :
    IsOrth π (lift (SSet.const x) (𝟙 Δ[1]) ≫ T)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) := by
  let P : cone U ⊗ Δ[1] ⟶ M := coneDesc h x hx ▷ Δ[1] ≫ T
  have := mono_coneBase U
  have := mono_whiskerRight_interval (coneBase U)
  -- the cylinder on the base
  have hb₀ : IsOrth π (coneBase U ▷ Δ[1] ≫ P) (ι₀ : U ⟶ U ⊗ Δ[1]) :=
    hπ.isOrth_ι₀ _ fun k => by
      have e : lift (SSet.const k) (𝟙 Δ[1]) ≫ coneBase U ▷ Δ[1] ≫ P =
          lift (SSet.const ((ι₀ ≫ h).app _ k)) (𝟙 Δ[1]) ≫ T := by
        rw [lift_whiskerRight_assoc, lift_whiskerRight_assoc, const_comp, const_comp,
          ← coneBase_coneDesc h x hx]
        rfl
      rw [e]
      exact hU k
  have hjU : IsOrth π P (coneBase U ▷ (Δ[1] : SSet.{u})) := by
    refine IsOrth.of_comp_left hπ (hπ.isOrth_ι₁ _) ?_
    rw [ι₁_comp]
    exact IsOrth.comp (by rwa [ι₁_comp_assoc]) (hπ.isOrth_ι₁ P)
  -- the end `0` of the cylinder on the cone
  have hι₀ : IsOrth π P (ι₀ : cone U ⟶ cone U ⊗ Δ[1]) := by
    have : Mono (ι₀ : cone U ⟶ cone U ⊗ Δ[1]) := mono_of_mono_fac (ι₀_fst _)
    refine IsOrth.of_comp_left hπ (i := coneBase U) (by rwa [ι₀_comp_assoc]) ?_
    rw [← ι₀_comp]
    exact IsOrth.comp hb₀ hjU
  -- the component at the cone point
  let o : Δ[0] ⟶ Δ[0] ⊗ Δ[1] := ι₀
  have : Mono (conePoint U) := ⟨fun _ _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have := mono_whiskerRight_interval (conePoint U)
  have hj : IsOrth π P (conePoint U ▷ (Δ[1] : SSet.{u})) := by
    refine IsOrth.of_comp_left hπ (hπ.isOrth_ι₁ _) ?_
    rw [ι₁_comp]
    exact IsOrth.comp (hπ.isOrth_conePoint _) (hπ.isOrth_ι₁ P)
  have hpt : IsOrth π (conePoint U ▷ Δ[1] ≫ P) o := by
    refine IsOrth.of_comp_right ?_ hj
    rw [ι₀_comp]
    exact IsOrth.comp (hπ.isOrth_conePoint _) hι₀
  refine IsOrth.of_retract (i' := o) (sA := 𝟙 _) (rA := 𝟙 _)
    (sW := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)) (rW := snd _ _) (Category.id_comp _)
    (lift_snd _ _) (CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl) (by rw [Category.id_comp]; rfl) ?_
  have e : snd (Δ[0] : SSet.{u}) Δ[1] ≫ lift (SSet.const x) (𝟙 Δ[1]) ≫ T =
      conePoint U ▷ Δ[1] ≫ P := by
    simp only [P]
    rw [← comp_whiskerRight_assoc, conePoint, coneDesc, pushout.inr_desc, ← Category.assoc,
      comp_lift, comp_const, Category.comp_id]
    rfl
  rw [e]
  exact hpt

end InfinityCat
