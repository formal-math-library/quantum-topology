/-
The homology of links in foam theories, by cycles of labelled states, and the maps of shells.
-/
import Canon.Bridge.Proofs.KhRTwo.Naturality
import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.FoamClasses
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.SameCarrier
import Canon.Lemmas.FoamCategories.Lasagna.ShellOrientation

/-!
# The homology of links by labelled states

In functorial `gl₂` homology over a field the homology of a link has the classes of the cycles of
labelled states of its mirror image, and a cobordism in a shell acts by every formal value of its
mirror image, up to a sign.

## Main definitions

* `KhRTwo.linkClass`: the classes of the homology of a link.
* `KhRTwo.ActsByMovies`: shells act by the maps of movies.

## Main results

* `KhRTwo.linkClass_injective`, `KhRTwo.range_linkClass`: it is the homology of one bidegree.
* `KhRTwo.exists_sign_linkClass`: the maps of shells.
-/

noncomputable section

open CategoryTheory FoamCat GlFoam
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkCobordism (drawnBracket)
open Canon.LinkHomology
open FoamCat.KirbyColour (IsShellImage)
open scoped DirectSum
open Lasagna (IsVerticalLink SphereLink)
open FurtherProofs.LasagnaAlgebra (mirrorCobordism)

namespace KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

section Foams

variable (k : Type) [Field k] (X : DrawnLink)

/-- The classes of foams of all bidegrees as classes of labelled states. -/
def foamClass : KhR 2 k X.diagram →ₗ[k] StateClasses k (mirrorDrawn X).diagram :=
  KhR.lift fun i j => partClass k (isComparison_comparison X) i j

variable {X}

theorem foamClass_of (i j : ℤ) (ξ : (X.diagram.specialHomology 2 ℤ k i j : Type)) :
    foamClass k X (KhR.of 2 k X.diagram i j ξ) = partClass k (isComparison_comparison X) i j ξ :=
  KhR.lift_of _ i j ξ

variable {Y : DrawnLink} {d : ℤ} {S : Knot.LinkCobordism X.link Y.link}
  {F : GradedChainMap 2 X.diagram Y.diagram d}

/-- Foam maps that agree with a cobordism act on classes by every formal value of its mirror image,
up to one sign. -/
theorem exists_sign_foamClass [CharZero k] (hF : Agrees S F)
    {ψ : drawnBracket (mirrorDrawn X) ⟶ drawnBracket (mirrorDrawn Y)}
    (hψ : (mirrorCobordism S).toSlab.IsFormalValue (mirrorRecord X).frame.toDrawing
      (mirrorRecord Y).frame.toDrawing ((toKobUpToSign ℤ).map ψ)) :
    ∃ ε : ℤˣ, foamClass k Y ∘ₗ F.homologyMap k =
      (ε : ℤ) • (formalClassMap k ψ ∘ₗ foamClass k X) := by
  obtain ⟨ε, h⟩ := exists_sign_partClass k (hφ := isComparison_comparison X) hF
    (isComparison_comparison Y) hψ
  refine ⟨ε, KhR.hom_ext fun i j ξ => ?_⟩
  exact (congrArg (foamClass k Y) (F.homologyMap_of i j ξ)).trans
    ((foamClass_of k i (j + d) (F.bidegreeMap k i j ξ)).trans ((LinearMap.congr_fun (h i j) ξ).trans
      (congrArg (fun u => (ε : ℤ) • formalClassMap k ψ u) (foamClass_of k i j ξ).symm)))

end Foams

variable {k : Type} [Field k] {A : Lasagna.Theory.{0} k 2}
  (e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link → ∀ p,
    A.space K p ≃ₗ[k] KhR.part 2 k X.diagram (framedDegree 2 X p))

/-- **The classes of the homology of a link** as classes of labelled states. -/
def linkClass (X : DrawnLink) {K : SphereLink} (hK : IsVerticalLink K X.link) (p : ℤ × ℤ) :
    A.space K p →ₗ[k] StateClasses k (mirrorDrawn X).diagram :=
  foamClass k X ∘ₗ Submodule.subtype _ ∘ₗ (e X K hK p).toLinearMap

variable {X Y : DrawnLink} {K K' : SphereLink} (hK : IsVerticalLink K X.link)
  (hK' : IsVerticalLink K' Y.link)

/-- The classes are those of the cycles of one bidegree. -/
theorem range_linkClass [CharZero k] (p : ℤ × ℤ) : LinearMap.range (linkClass e X hK p) =
    cycleClasses k (mirrorDrawn X).diagram p.1 (-(framedDegree 2 X p).2) := by
  rw [← range_partClass k (isComparison_comparison X)]
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨ξ, hξ⟩ := (e X K hK p x).2
    exact ⟨ξ, (foamClass_of k _ _ ξ).symm.trans (congrArg (foamClass k X) hξ)⟩
  · rintro ⟨ξ, rfl⟩
    refine ⟨(e X K hK p).symm ⟨KhR.of 2 k X.diagram _ _ ξ, ξ, rfl⟩, ?_⟩
    exact (congrArg (fun u => foamClass k X u.1) ((e X K hK p).apply_symm_apply
      ⟨KhR.of 2 k X.diagram _ _ ξ, ξ, rfl⟩)).trans (foamClass_of k _ _ ξ)

/-- Different elements have different classes. -/
theorem linkClass_injective [CharZero k] (p : ℤ × ℤ) :
    Function.Injective (linkClass e X hK p) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨ξ, hξ⟩ := (e X K hK p x).2
  have h0 : partClass k (isComparison_comparison X) _ _ ξ = 0 :=
    (foamClass_of k _ _ ξ).symm.trans ((congrArg (foamClass k X) hξ).trans hx)
  have hξ0 : ξ = 0 := partClass_injective k _ _ _ (h0.trans (map_zero _).symm)
  refine (e X K hK p).injective (Subtype.ext ?_)
  rw [← hξ, hξ0, map_zero, map_zero]
  rfl

/-- Shells act on the homologies of drawn links by the maps of movies. -/
def ActsByMovies : Prop :=
  ∀ (X Y : DrawnLink) (K K' : SphereLink) (hK : IsVerticalLink K X.link)
    (hK' : IsVerticalLink K' Y.link) (S : Knot.LinkCobordism X.link Y.link)
    (f : KhR 2 k X.diagram →ₗ[k] KhR 2 k Y.diagram) (E : Lasagna.Diagram (fun _ : Unit => K) K'),
    IsOrientedShellOver E S → IsMovieMap 2 k X Y S f → ∀ p (x : A.space K p),
      (e Y K' hK' _ (A.evaluate E (fun _ => p) fun _ => x)).1 = f (e X K hK p x).1

variable {e} {S : Knot.LinkCobordism X.link Y.link} {E : Lasagna.Diagram (fun _ : Unit => K) K'}

/-- **Cobordisms in shells act on classes by the formal values** of their mirror images, up to one
sign. -/
theorem exists_sign_linkClass [CharZero k] (he : ActsByMovies e) (hE : E.IsShellOver S)
    {ψ : drawnBracket (mirrorDrawn X) ⟶ drawnBracket (mirrorDrawn Y)}
    (hψ : (mirrorCobordism S).toSlab.IsFormalValue (mirrorRecord X).frame.toDrawing
      (mirrorRecord Y).frame.toDrawing ((toKobUpToSign ℤ).map ψ)) :
    ∃ ε : ℤˣ, ∀ p q (x : A.space K p) (y : A.space K' q), IsShellImage E x y →
      linkClass e Y hK' q y = (ε : ℤ) • formalClassMap k ψ (linkClass e X hK p x) := by
  obtain ⟨T, hT, hET⟩ := exists_isOrientedShellOver hK hK' hE
  obtain ⟨d, F, n, hF, hag⟩ := hasAgreeingMap T
  obtain ⟨ε, hε⟩ := exists_sign_foamClass k (hag.of_carrier_eq hT) hψ
  refine ⟨n * ε, fun p q x y hxy => ?_⟩
  have h₁ := he X Y K K' hK hK' T _ E hET (hF k) p x
  let G : (⨁ r, A.space K' r) →ₗ[k] StateClasses k (mirrorDrawn Y).diagram :=
    DirectSum.toModule k _ _ fun r => linkClass e Y hK' r
  have hG : ∀ r z, G (DirectSum.of (fun r => A.space K' r) r z) = linkClass e Y hK' r z :=
    fun r z => DirectSum.toModule_lof k (M := fun r => A.space K' r) r z
  have h₂ : linkClass e Y hK' q y = foamClass k Y ((n • F.homologyMap k) (e X K hK p x).1) :=
    (hG q y).symm.trans ((congrArg G hxy).symm.trans ((hG _ _).trans
      (congrArg (foamClass k Y) h₁)))
  have h₃ : foamClass k Y ((n • F.homologyMap k) (e X K hK p x).1) =
      (n : ℤ) • foamClass k Y (F.homologyMap k (e X K hK p x).1) :=
    map_zsmul (foamClass k Y) (n : ℤ) _
  rw [h₂, h₃, Units.val_mul, mul_smul]
  exact congrArg ((n : ℤ) • ·) (LinearMap.congr_fun hε (e X K hK p x).1)

end KhRTwo

end
