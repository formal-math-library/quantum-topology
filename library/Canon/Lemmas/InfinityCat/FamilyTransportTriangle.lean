import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.FamilyTransport
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Transports along inverse edges of a family

In a coCartesian fibration over `S × N(Fin_*)` let a triangle of `S` have sides `f` and `g`
and a degenerate long edge.  If `h` is a transformation over `f` from `a` to `b`, constant in
`N(Fin_*)` and with coCartesian components, then `a` is equivalent over `N(Fin_*)` to `b`
followed by transport along `g`.

## Main results

* `InfinityCat.IsCoCartesianFibration.areNaturallyEquivalentOver_comp_transport`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet (yonedaEquiv yonedaEquiv_comp)

namespace InfinityCat

variable {X S C : SSet.{u}} {q₁ : X ⟶ S} {q₂ : X ⟶ NFin.{u}}

/-- Along a triangle with a degenerate long edge, a map is the transport of its transport. -/
theorem IsCoCartesianFibration.areNaturallyEquivalentOver_comp_transport [Quasicategory S]
    (hq : IsCoCartesianFibration (lift q₁ q₂)) {s t : S _⦋0⦌} {f : Edge t s} {g : Edge s t}
    (x : S _⦋2⦌) (x₂ : S.δ 2 x = f.edge) (x₀ : S.δ 0 x = g.edge) (x₁ : S.δ 1 x = S.σ 0 t)
    {a : C ⟶ (fibre q₁ t : SSet.{u})} {b : C ⟶ (fibre q₁ s : SSet.{u})} (h : C ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ h = a ≫ (fibre q₁ t).ι) (h₁ : ι₁ ≫ h = b ≫ (fibre q₁ s).ι)
    (hh₁ : h ≫ q₁ = snd _ _ ≫ yonedaEquiv.symm f.edge)
    (hh₂ : h ≫ q₂ = fst _ _ ≫ a ≫ (fibre q₁ t).ι ≫ q₂)
    (hc : ∀ z, IsCoCartesianEdge (lift q₁ q₂) (yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ h)))
    {G : (fibre q₁ s : SSet.{u}) ⊗ Δ[1] ⟶ X} {B : (fibre q₁ s : SSet.{u}) ⟶ fibre q₁ t}
    (hG₁ : G ≫ q₁ = snd _ _ ≫ yonedaEquiv.symm g.edge)
    (hG₂ : G ≫ q₂ = fst _ _ ≫ (fibre q₁ s).ι ≫ q₂) (hG₀ : ι₀ ≫ G = (fibre q₁ s).ι)
    (hB : ι₁ ≫ G = B ≫ (fibre q₁ t).ι)
    (hGc : ∀ z, IsCoCartesianEdge (lift q₁ q₂)
      (yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ G))) :
    AreNaturallyEquivalentOver ((fibre q₁ t).ι ≫ q₂) a (b ≫ B) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory (S ⊗ NFin.{u}) :=
    have := innerFibration_fst S NFin.{u}
    quasicategory_of_innerFibration (fst S NFin.{u})
  have := hq.1
  let π : C ⊗ Δ[2] ⟶ S ⊗ NFin.{u} :=
    lift (snd _ _ ≫ yonedaEquiv.symm x) (fst _ _ ≫ a ≫ (fibre q₁ t).ι ≫ q₂)
  have hpos : b ≫ (fibre q₁ s).ι ≫ q₂ = a ≫ (fibre q₁ t).ι ≫ q₂ := by
    rw [← reassoc_of% h₁, hh₂, ι₁_fst_assoc]
  have hface : ∀ i, C ◁ stdSimplex.δ i ≫ π =
      lift (snd _ _ ≫ yonedaEquiv.symm (S.δ i x)) (fst _ _ ≫ a ≫ (fibre q₁ t).ι ≫ q₂) := fun i => by
    rw [comp_lift, whiskerLeft_snd_assoc, whiskerLeft_fst_assoc, δ_comp_yonedaEquiv_symm]
  obtain ⟨σ, hσ₂, hσ₀, hσπ⟩ := exists_prism_over (q := lift q₁ q₂) h (b ▷ Δ[1] ≫ G)
    (by rw [h₁, ι₀_comp_assoc, hG₀]) π
    (by rw [hface, x₂, comp_lift, hh₁, hh₂])
    (by rw [hface, x₀, comp_lift, Category.assoc, Category.assoc, hG₁, hG₂,
      whiskerRight_snd_assoc, whiskerRight_fst_assoc, hpos])
  let L : C ⊗ Δ[1] ⟶ X := C ◁ stdSimplex.δ 1 ≫ σ
  have hL : L ≫ lift q₁ q₂ = lift (SSet.const t) (fst _ _ ≫ a ≫ (fibre q₁ t).ι ≫ q₂) := by
    rw [Category.assoc, hσπ, hface, x₁]
    refine congrArg (fun c => lift c _) ?_
    rw [show yonedaEquiv.symm (S.σ 0 t) = (SSet.const t : Δ[1] ⟶ S) from
      (Equiv.symm_apply_eq _).2 (yonedaEquiv_const_one t).symm, comp_const]
  have hL₁ : L ≫ q₁ = SSet.const t := by
    have e := hL =≫ fst _ _
    rwa [Category.assoc, lift_fst, lift_fst] at e
  have hLc : ∀ z, IsCoCartesianEdge (lift q₁ q₂)
      (yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ L)) := fun z => by
    let y : X _⦋2⦌ := yonedaEquiv (lift (SSet.const z) (𝟙 Δ[2]) ≫ σ)
    have face : ∀ i : Fin 3,
        X.δ i y = yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ C ◁ stdSimplex.δ i ≫ σ) :=
      fun i => by
      rw [reassoc_of% (lift_const_comp_whiskerLeft_δ z i), stdSimplex.yonedaEquiv_δ_comp]
    have hlong := IsCoCartesianEdge.long_of_triangle hq.1 y
      (by rw [face, hσ₂]; exact hc z)
      (by rw [face, hσ₀, lift_whiskerRight_assoc, const_comp]; exact hGc _)
    rwa [face] at hlong
  let L' : C ⊗ Δ[1] ⟶ (fibre q₁ t : SSet.{u}) :=
    Subcomplex.lift L (range_le_fibre _ _ _ hL₁)
  have hL' : L' ≫ (fibre q₁ t).ι = L := Subcomplex.lift_ι _ _
  refine (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy
    (hq.of_isPullback (isPullback_fibre_lift q₁ q₂ t))).2 ⟨L', ⟨?_, fun z => ?_⟩, ?_, ?_⟩
  · have e := hL =≫ snd _ _
    rw [Category.assoc, lift_snd, lift_snd] at e
    rw [← Category.assoc, hL', e]
  · refine IsCoCartesianEdge.of_isPullback (isPullback_fibre_lift q₁ q₂ t) ?_
    rw [← yonedaEquiv_comp, Category.assoc, hL']
    exact hLc z
  · refine (cancel_mono (fibre q₁ t).ι).1 ?_
    rw [Category.assoc, hL', ← h₀, ← hσ₂, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext d y
    exact SSet.stdSimplex.ext _ _ fun l => rfl
  · refine (cancel_mono (fibre q₁ t).ι).1 ?_
    rw [Category.assoc, hL', Category.assoc, ← hB, ← ι₁_comp_assoc, ← hσ₀, ← Category.assoc,
      ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext d y
    exact SSet.stdSimplex.ext _ _ fun l => rfl

end InfinityCat
