import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.ModuleUnit.CylinderEnds
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# Transformations between the ends of coCartesian homotopies

Let `G` and `G'` be homotopies with coCartesian components over the same homotopy of the base of a
coCartesian fibration.  A natural equivalence over the base between their starts extends to one
between their ends: the components of `G` and `G'` form commutative squares with it.

See more: Lurie, *Higher topos theory*, Proposition 3.1.2.1.

## Main results

* `FurtherNotions.exists_transformation_ends`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component)
open InfinityCat.LocalizationExistence (pairEdge)

namespace FurtherNotions

variable {X T S : SSet.{u}} {p : T ⟶ S}

/-- **Transformations of ends.**  Two homotopies with coCartesian components over one homotopy of
the base and a natural equivalence over the base of their starts give a natural equivalence of
their ends that makes the components commute. -/
theorem exists_transformation_ends [Quasicategory S] [Quasicategory T]
    (hp : IsCoCartesianFibration p) {f f' g g' : X ⟶ T} {G G' : X ⊗ Δ[1] ⟶ T}
    (hG₀ : ι₀ ≫ G = f) (hG₁ : ι₁ ≫ G = g) (hG₀' : ι₀ ≫ G' = f') (hG₁' : ι₁ ≫ G' = g')
    (hGG' : G ≫ p = G' ≫ p)
    (hG : ∀ x : X _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ G)))
    (hG' : ∀ x : X _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ G')))
    {θ : X ⊗ Δ[1] ⟶ T} (hθ₀ : ι₀ ≫ θ = f) (hθ₁ : ι₁ ≫ θ = f') (hθ : θ ≫ p = fst _ _ ≫ f ≫ p)
    (hθi : IsInvertibleTransformation θ) :
    ∃ (θ' : X ⊗ Δ[1] ⟶ T) (h₀ : ι₀ ≫ θ' = g) (h₁ : ι₁ ≫ θ' = g'),
      θ' ≫ p = fst _ _ ≫ g ≫ p ∧ IsInvertibleTransformation θ' ∧
      ∀ x : X _⦋0⦌,
        HomotopyCategory.homMk (component G hG₀ hG₁ x).toTruncated ≫
            HomotopyCategory.homMk (component θ' h₀ h₁ x).toTruncated =
          HomotopyCategory.homMk (component θ hθ₀ hθ₁ x).toTruncated ≫
            HomotopyCategory.homMk (component G' hG₀' hG₁' x).toTruncated := by
  subst hG₀ hG₁ hG₀' hG₁'
  have := hp.1
  let A := cylinderEnds X
  let c : (A : SSet.{u}) ⊗ Δ[1] ⟶ T := cylinderEnds.desc ![G, G']
  have hj : ∀ (j : Fin 2) {Y : SSet.{u}}, cylinderEnds.incl X j ▷ Y ≫ A.ι ▷ Y ≫
      fst X Δ[1] ▷ Y = 𝟙 (X ⊗ Y) := fun j Y => by
    rw [← comp_whiskerRight, ← comp_whiskerRight, cylinderEnds.incl_ι_assoc, lift_fst,
      id_whiskerRight]
  obtain ⟨L, hL₁, hL₃, hL₄, hL₅⟩ := hp.exists_coCartesian_homotopy_of_mono A.ι θ
    (fst X Δ[1] ▷ Δ[1] ≫ G ≫ p) c (by rw [ι₀_comp_assoc, hθ, Category.assoc])
    (cylinderEnds.hom_ext fun j => by
      rw [cylinderEnds.incl_desc_assoc, reassoc_of% hj j]
      fin_cases j
      · rfl
      · exact hGG'.symm)
    (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
      rw [cylinderEnds.eq_incl z]
      generalize stdSimplex.asOrderHom z.1.2 0 = j
      refine Eq.trans (congrArg (fun ψ : X ⟶ T => ψ.app d z.1.1)
        (show cylinderEnds.incl X j ≫ ι₀ ≫ c = cylinderEnds.incl X j ≫ A.ι ≫ θ from ?_)) rfl
      rw [← ι₀_comp_assoc, cylinderEnds.incl_desc, cylinderEnds.incl_ι_assoc]
      fin_cases j
      · exact hθ₀.symm
      · exact hθ₁.symm)
    (fun k => by
      rw [cylinderEnds.eq_incl k]
      generalize stdSimplex.asOrderHom k.1.2 0 = j
      rw [← const_comp, ← lift_whiskerRight_assoc, cylinderEnds.incl_desc]
      fin_cases j
      · exact hG _
      · exact hG' _)
  have hend : ∀ j : Fin 2, lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ ι₁ ≫ L =
      ι₁ ≫ ![G, G'] j := fun j => by
    rw [← cylinderEnds.incl_ι_assoc, ← ι₁_comp_assoc A.ι, hL₃, ← ι₁_comp_assoc,
      cylinderEnds.incl_desc]
  refine ⟨ι₁ ≫ L, hend 0, hend 1, ?_, fun k => ?_, fun k => ?_⟩
  · rw [Category.assoc, hL₁, ι₁_comp_assoc, Category.assoc]
  · -- the component is coCartesian over a degenerate edge
    let e : (X ⊗ Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]))
    have h₁ : IsCoCartesianEdge p ((ι₁ ≫ L).app _ e) := by
      refine isCoCartesianEdge_app_end hp.1 L e ?_ hL₅
      rw [hL₄]
      obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct (hθi k)
      have ht := isCoCartesianEdge_of_isInvertibleEdge hp.1
        (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ θ)))
        ⟨I.ofEq rfl⟩
      exact (congrArg (IsCoCartesianEdge p) (SSet.yonedaEquiv_comp _ _)).mp ht
    have h₂ : p.app _ ((ι₁ ≫ L).app _ e) = S.σ 0 ((ι₁ ≫ G ≫ p).app _ k) := by
      rw [← component_fst_comp (ι₁ ≫ G ≫ p) k, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp,
        Category.assoc]
      refine congrArg (fun ψ : X ⊗ Δ[1] ⟶ _ => SSet.yonedaEquiv (lift (SSet.const k) _ ≫ ψ)) ?_
      rw [Category.assoc, hL₁, ι₁_comp_assoc]
    obtain ⟨I⟩ := h₁.invStruct_of_degenerate h₂
    have e' : (ι₁ ≫ L).app _ e =
        SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ ι₁ ≫ L) :=
      (SSet.yonedaEquiv_comp _ _).symm
    exact e' ▸ ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  · -- the square is the edge of the cylinder at `k`
    let ek : Edge (X := X ⊗ Δ[1]) (k, stdSimplex.obj₀Equiv.symm 0)
        (k, stdSimplex.obj₀Equiv.symm 1) :=
      pairEdge (Edge.id k) (Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
        (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl))
    have he : ∀ φ : X ⊗ Δ[1] ⟶ T,
        SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ φ) = φ.app _ ek.edge := fun φ => by
      rw [SSet.yonedaEquiv_comp]
      exact congrArg (φ.app _) (Prod.ext
        (const_app_one (A := (Δ[1] : SSet.{u})) k (SSet.yonedaEquiv (𝟙 _))) rfl)
    have hk : ∀ j : Fin 2, SSet.yonedaEquiv
        (lift (SSet.const ((k, stdSimplex.obj₀Equiv.symm j) : (X ⊗ Δ[1] : SSet.{u}) _⦋0⦌))
          (𝟙 Δ[1]) ≫ L) = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ ![G, G'] j) :=
      fun j => congrArg SSet.yonedaEquiv (by
        rw [← cylinderEnds.incl_desc ![G, G'] j]
        refine Eq.trans ?_ (congrArg
          (fun ψ => lift (SSet.const k) (𝟙 Δ[1]) ≫ cylinderEnds.incl X j ▷ Δ[1] ≫ ψ) hL₃)
        rw [← comp_whiskerRight_assoc, cylinderEnds.incl_ι, lift_whiskerRight_assoc, comp_lift,
          comp_const, Category.comp_id]
        rfl)
    refine homMk_comp_eq_of_edge_eq ((homMk_component_square L rfl rfl ek).trans rfl) ?_ ?_ ?_ ?_
    · exact (hk 0).symm
    · exact he (ι₁ ≫ L)
    · exact (he θ).trans (congrArg (fun ψ : X ⊗ Δ[1] ⟶ T => ψ.app _ ek.edge) hL₄.symm)
    · exact (hk 1).symm

end FurtherNotions
