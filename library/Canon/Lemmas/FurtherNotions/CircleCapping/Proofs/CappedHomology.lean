/-
The surfaces with annuli at given boundaries have the homology of all surfaces.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.CappedPart
import Canon.Lemmas.FurtherNotions.CircleCapping.CoverPart
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.HolomorphicAnnuli
import Canon.Lemmas.FurtherNotions.CircleCapping.Transport
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Homology
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Proofs.Comparison

/-!
# The homology of the moduli of surfaces with annuli

The families of thick surfaces are covered by Teichmüller spaces. The part of a Teichmüller space
over the families with annuli at the boundaries that are alone on their circles is trivially
fibrant, as the whole is, so these families have the homology of all.

## Main results

* `FurtherNotions.CircleCapping.isHomologyIso_cappedSurfaces`
-/

open Set Function Manifold StatementNotions.OpenModuli ChainFactorization
open CategoryTheory CartesianMonoidalCategory Simplicial Opposite
open StableMappingClass.Classifying

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

attribute [local instance] inhabitedExtendedSimplex

open OrientedSimplicialSet SurfaceFamily

section Points

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ} {Y : SurfaceFamily α β 0} {κ : Type}
  {s : κ → Fin α.numOpen ⊕ Fin β.numOpen}

/-- The complex structures that make a surface isomorphic to a family with annuli have annuli up to
isotopy. -/
theorem mk_mem_capped {J : Y.Structures n} {X : SurfaceFamily α β n} (hX : IsCapped X s)
    {φ : ExtendedSimplex n → Y.carrier → X.carrier} (h : IsIso (family J) X φ) :
    (Quotient.mk _ J : Y.teichmuller.obj (op ⦋n⦌)) ∈ (capped Y s).obj (op ⦋n⦌) := by
  obtain ⟨φ', hφ', -⟩ := h.exists_symm
  have h1 : IsSmoothIso Y (X.comap fun _ : Fin 1 => 0) _ :=
    (((isSmoothIso_family_default Y).symm (ψ := fun _ x => x) fun _ _ => rfl).trans
      (isSmoothIso_family default (J.comap fun _ : Fin 1 => 0))).trans
        (h.isSmoothIso.comap fun _ : Fin 1 => 0)
  obtain ⟨J', hJ'⟩ := hX.isThick.exists_isIso h1
  obtain ⟨γ, -, -, -, hγ⟩ := (hJ'.trans hφ').exists_map
  obtain ⟨χ, -, hχ, -⟩ := hJ'.exists_symm
  exact ⟨J'.map γ, hX.of_isIso ((hJ'.symm (ψ := fun _ => χ ((ExtendedSimplex.chart n).symm 0))
    fun _ => hχ _).trans (isIso_map γ J')), Quotient.sound hγ⟩

end Points

section Parts

variable {X : OrientedSimplicialSet.{u}} {A A' : X.simplices.Subcomplex}
  {hA : ∀ ⦃n : ℕ⦄, ∀ σ ∈ A.obj (op ⦋n⦌), X.reverse σ ∈ A.obj (op ⦋n⦌)}
  {hA' : ∀ ⦃n : ℕ⦄, ∀ σ ∈ A'.obj (op ⦋n⦌), X.reverse σ ∈ A'.obj (op ⦋n⦌)}

/-- A part of a part has the homology of the whole, if both inclusions preserve homology. -/
theorem isHomologyIso_inclusion_of_le (K : Type u) [Field K] (d : ℤ) (h : A ≤ A')
    (h1 : IsHomologyIso
      (boundary K d ((X.restrict A' hA').restrict (A.preimage A'.ι) fun _ σ hσ => hA σ.1 hσ))
      (boundary K d (X.restrict A' hA')) (inclusion.mapChains K d))
    (h2 : IsHomologyIso (boundary K d (X.restrict A' hA')) (boundary K d X)
      (inclusion.mapChains K d)) :
    IsHomologyIso (boundary K d (X.restrict A hA)) (boundary K d X) (inclusion.mapChains K d) := by
  let e : (X.restrict A hA).Hom
      ((X.restrict A' hA').restrict (A.preimage A'.ι) fun _ σ hσ => hA σ.1 hσ) :=
    ⟨fun n σ => ⟨⟨σ.1, h _ σ.2⟩, σ.2⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  let e' : ((X.restrict A' hA').restrict (A.preimage A'.ι) fun _ σ hσ => hA σ.1 hσ).Hom
      (X.restrict A hA) :=
    ⟨fun n σ => ⟨σ.1.1, σ.2⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have he : IsHomologyIso (boundary K d _) (boundary K d _) (e.mapChains K d) :=
    .of_bijective (LinearMap.ext fun x => (e.boundary_mapChains x).symm)
      (bijective_iff_has_inverse.2 ⟨e'.mapChains K d, fun x => ?_, fun x => ?_⟩)
  · convert he.comp (h1.comp h2) using 1
    refine chains_ext fun σ => ?_
    simp only [LinearMap.comp_apply, Hom.mapChains_chain]
    rfl
  · refine LinearMap.congr_fun (f := e'.mapChains K d ∘ₗ e.mapChains K d) (g := .id)
      (chains_ext fun σ => ?_) x
    simp only [LinearMap.comp_apply, Hom.mapChains_chain]
    rfl
  · refine LinearMap.congr_fun (f := e.mapChains K d ∘ₗ e'.mapChains K d) (g := .id)
      (chains_ext fun σ => ?_) x
    simp only [LinearMap.comp_apply, Hom.mapChains_chain]
    rfl

end Parts

/-- A simplicial set in bijection with a trivially fibrant one is trivially fibrant. -/
theorem trivialFibrations_toUnit_of_bijective {E Q : SSet.{u}} (p : E ⟶ Q)
    (hp : ∀ d, Bijective (p.app d)) (hE : SSet.trivialFibrations (toUnit E)) :
    SSet.trivialFibrations (toUnit Q) := by
  have : CategoryTheory.IsIso p :=
    (NatTrans.isIso_iff_isIso_app p).2 fun d => (isIso_iff_bijective _).2 (hp d)
  exact trivialFibrations_toUnit_of_trivialFibrations
    (show (MorphismProperty.monomorphisms SSet).rlp _ from MorphismProperty.of_isIso _ p) hE

section Cover

variable {L : Type u} {T : OrientationTheory L} {α β : OpenBoundary L} {n : ℕ} {κ : Type}
  {s : κ → Fin α.1.numOpen ⊕ Fin β.1.numOpen} (hT : T.IsSmooth)
  (o : ∀ i : ThickType α.1 β.1, T.Or i.surface)

/-- The points of a Teichmüller space over the families with annuli. -/
theorem thickProj_mem_iff (i : ThickType α.1 β.1) (x : i.surface.teichmuller _⦋n⦌) :
    (thickProj hT o i x).1 ∈ (cappedPart T s).obj (op ⦋n⦌) ↔
      ((∀ k, i.surface.next (s k) = s k) → x ∈ (capped i.surface s).obj (op ⦋n⦌)) := by
  have hr : ∀ J : i.surface.Structures n, (family J).next = i.surface.next := fun J =>
    (isSmoothIso_comap J).next_eq.trans (i.surface.next_comap fun _ => 0)
  constructor
  · intro h hi
    induction x using Quotient.inductionOn with
    | h J =>
      obtain ⟨⟨X, a⟩, ⟨-, hX⟩, h⟩ := h
      obtain ⟨φ, hφ, -⟩ := (orientedSystem T).cls_eq_cls.1 h
      obtain ⟨φ', hφ', -⟩ := hφ.exists_symm
      exact mk_mem_capped (hX fun k => hφ.isSmoothIso.next_eq ▸ (hr J).symm ▸ hi k) hφ'
  · intro h
    by_cases hi : ∀ k, i.surface.next (s k) = s k
    · obtain ⟨J, hJ, rfl⟩ := h hi
      exact ⟨⟨family J, _⟩, ⟨i.isThick_surface.family J, fun _ => hJ⟩, rfl⟩
    · induction x using Quotient.inductionOn with
      | h J =>
        exact ⟨⟨family J, _⟩, ⟨i.isThick_surface.family J, fun h => absurd (hr J ▸ h) hi⟩, rfl⟩

/-- The points of the Teichmüller spaces over the families with annuli are trivially fibrant. -/
theorem trivialFibrations_preimage (hs : Function.Injective s) (i : ThickType α.1 β.1)
    {B : (thickSurfaces T α β).simplices.Subcomplex}
    (hB : ∀ {n : ℕ} (σ : (thickSurfaces T α β).simplices _⦋n⦌),
      σ ∈ B.obj (op ⦋n⦌) ↔ σ.1 ∈ (cappedPart T s).obj (op ⦋n⦌)) :
    SSet.trivialFibrations (toUnit (preimage (coverThickSurfaces hT o) B i : SSet.{u})) := by
  have hmem : ∀ {n : ℕ} (x : i.surface.teichmullerLift.V _⦋n⦌),
      x ∈ (preimage (coverThickSurfaces hT o) B i).obj (op ⦋n⦌) ↔
        ((∀ k, i.surface.next (s k) = s k) → x.down ∈ (capped i.surface s).obj (op ⦋n⦌)) := fun x =>
    (hB _).trans (thickProj_mem_iff hT o i x.down)
  by_cases hi : ∀ k, i.surface.next (s k) = s k
  · exact trivialFibrations_toUnit_of_bijective
      (E := SSet.uliftFunctor.{u, 0}.obj (capped i.surface s : SSet.{0}))
      { app d := ↾fun x => ⟨⟨x.down.1⟩, (hmem (n := d.unop.len) _).2 fun _ => x.down.2⟩ }
      (fun d => ⟨fun x y h => ULift.ext _ _ (Subtype.ext (congrArg (fun z => z.1.down) h)),
        fun x => ⟨⟨x.1.down, (hmem (n := d.unop.len) x.1).1 x.2 hi⟩, rfl⟩⟩)
      (trivialFibrations_toUnit_uliftFunctor (trivialFibrations_capped i.isThick_surface hs hi))
  · exact trivialFibrations_toUnit_of_bijective (E := i.surface.teichmullerLift.V)
      { app d := ↾fun x => ⟨x, (hmem (n := d.unop.len) _).2 fun h => absurd h hi⟩ }
      (fun d => ⟨fun x y h => congrArg Subtype.val h, fun x => ⟨x.1, rfl⟩⟩)
      i.isThick_surface.trivialFibrations_teichmullerLift

include hT in
/-- **Surfaces with annuli at given boundaries**, if these are alone on their boundary circles, have
the homology of all surfaces. -/
theorem isHomologyIso_cappedSurfaces (hs : Function.Injective s) (K : Type u) [Field K] [CharZero K]
    (d : ℤ) :
    IsHomologyIso (boundary K d (cappedSurfaces T s)) (boundary K d ((orientedSystem T).hom α β))
      (inclusion.mapChains K d) := by
  let o : ∀ i : ThickType α.1 β.1, T.Or i.surface := fun i => (hT.nonempty i.surface).some
  refine isHomologyIso_inclusion_of_le K d ?_ (isHomologyIso_inclusion (coverThickSurfaces hT o) K d
    (fun i n x => (finite_setOf_app_eq x.down).subset fun g hg => congrArg ULift.down hg)
    (fun i => i.isThick_surface.trivialFibrations_teichmullerLift)
    fun i => trivialFibrations_preimage hT o hs i fun σ => Iff.rfl)
      (isHomologyIso_thickSurfaces hT K d)
  rintro d _ ⟨x, hx, rfl⟩
  exact ⟨x, hx.1, rfl⟩

end Cover

end FurtherNotions.CircleCapping
