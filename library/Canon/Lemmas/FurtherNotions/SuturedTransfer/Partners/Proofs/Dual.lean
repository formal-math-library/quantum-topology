/-
Twisted groups of a based diagram with its families of circles interchanged.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.HatSquareZero
import Canon.Lemmas.FloerTheory.SuturedRefined.Dual.Proofs.Selected
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.Twist

/-!
# Interchanged families and twisted groups

Turning the discs takes systems of orientations of the interchanged diagram to systems of the
diagram.  This keeps their ratios and their groups, so twisted groups of the interchanged diagram
are twisted groups of the diagram.

## Main results

* `FurtherNotions.SuturedTransfer.exists_turnedSystems`: the systems.
* `FurtherNotions.SuturedTransfer.HasTwistedGroups.of_dual`: the groups.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Based FarFloer.Sutured
open FarFloer.Signs (restrictPaths revPath revPath_revPath swapPoint turnedOrientation turnSign
  isNearlySymmetricPathFor_revPath)

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {D : BasedDiagram}

/-- The generators of the interchanged diagram that lie in the set. -/
abbrev dualSet (S : Set D.Generator) : Set D.dual.Generator := (swapPoint _ _).symm ⁻¹' S

/-- **The group of a turned system** at the reversed path, on a closed set. -/
theorem nonempty_hatGroupOn_turned_equiv {A : AnalyticData D} (o : Systems (dualData A))
    {F : FramedTori (d := D.d) (torus (range ∘ D.dual.lower)) (torus (range ∘ D.dual.upper))}
    (hF : F.ExtendsLocally)
    (h𝒥 : ∀ K ∈ {K | (dualData A).IsPath K}, IsTamedPath (torus (range ∘ D.dual.lower))
      (torus (range ∘ D.dual.upper)) K)
    (h' : MapsTo revPath {K | A.IsPath K} {K | (dualData A).IsPath K})
    {S : Set D.Generator} (hS : IsClassClosed S)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hsq : hatSigned o (revPath J) ∘ₗ hatSigned o (revPath J) = 0) :
    Nonempty (hatGroupOn (turnedOrientation o hF h𝒥 h' : Systems A) J S ≃+
      hatGroupOn o (revPath J) (dualSet S)) := by
  obtain ⟨s, hs⟩ := FarFloer.Signs.exists_signs_signedCount_turnedOrientation o hF h𝒥 h'
  obtain ⟨a⟩ := nonempty_hatGroupOn_equiv_part (turnedOrientation o hF h𝒥 h' : Systems A) J S
  obtain ⟨b⟩ := nonempty_hatGroupOn_equiv_part o (revPath J) (dualSet S)
  have := D.dual.finite_generator
  have hrev : revPath (revPath J) = J := revPath_revPath J
  let T : Set ↥(univ : Set D.Generator) := Subtype.val ⁻¹' S
  let T' : Set ↥(univ : Set D.dual.Generator) := Subtype.val ⁻¹' dualSet S
  let g : ↥T ≃ ↥T' :=
    { toFun := fun x => ⟨⟨swapPoint _ _ x.1.1, trivial⟩, x.2⟩
      invFun := fun x => ⟨⟨(swapPoint _ _).symm x.1.1, trivial⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hent := fun x y : D.dual.Generator =>
    hs (revPath J) (h' hJ) (hrev.symm ▸ hJ) x y (IsHatClass D.dual x y)
      (IsHatClass D (swapPoint _ _ y) (swapPoint _ _ x))
      fun φ => isHatClass_classEquiv_iff (D := D.dual) φ
  have hc := hS.swap.isClosedUnder_hatSigned o (revPath J)
  have hsq' : restrictMap T' T' (hatSigned o (revPath J)) ∘ₗ
      restrictMap T' T' (hatSigned o (revPath J)) = 0 := by
    rw [← restrictMap_comp _ _ fun x hx y _ _ hy _ => (hc x y hy).1 hx, hsq]
    ext
    simp [restrictMap]
  obtain ⟨c⟩ := FarFloer.Signs.nonempty_homology_addEquiv_of_transpose g (fun x => s x.1.1)
    (d' := restrictMap T T (hatSigned (turnedOrientation o hF h𝒥 h' : Systems A) J))
    (LinearMap.congr_fun hsq')
    (fun x y hne => (hent x.1.1 y.1.1).2 (by rwa [restrictMap_single, hatSigned_single] at hne))
    fun x y => by
      have h := (hent (g x).1.1 (g y).1.1).1
      rw [hrev] at h
      rw [restrictMap_single, restrictMap_single, hatSigned_single, hatSigned_single]
      exact h
  exact ⟨(a.trans c).trans b.symm⟩

/-- **Turned systems.**  A map of the systems of the interchanged diagram to those of the diagram
that keeps the ratios and the groups. -/
theorem exists_turnedSystems (hD : D.IsAdmissible) :
    ∃ turn : TamedSystems D.dual → TamedSystems D,
      (∀ (o o' : TamedSystems D.dual) (x y : D.Generator) (φ : DiskClass D x y) (ε : ℤˣ),
        HasSignRatio (x := swapPoint _ _ y) (y := swapPoint _ _ x) o o' (Duality.classEquiv φ) ε →
          HasSignRatio (x := x) (y := y) (turn o) (turn o') φ ε) ∧
      ∀ (o : TamedSystems D.dual) (S : Set D.Generator), IsClassClosed S →
        KeepsGroup (P := D.dual) o (dualSet S) (turn o) S := by
  obtain ⟨F, hF⟩ := exists_framedTori D.dual.isCurveFamily_lower D.dual.isCurveFamily_upper
    D.dual.transverse (fun k => contMDiff_circle_angle (D.dual.lower_isSmoothEmbedding k))
    (fun k => contMDiff_circle_angle (D.dual.upper_isSmoothEmbedding k))
  have h' : MapsTo (revPath (d := D.d))
      {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}
      {J | IsTamedPath (torus (range ∘ D.dual.lower)) (torus (range ∘ D.dual.upper)) J} :=
    fun _ hJ => ⟨Duality.isAlmostComplexPath_reversePath _ hJ.1, fun x => by
      obtain ⟨β, hβ, hpos, hα, hb⟩ := hJ.2 x
      exact ⟨β, hβ, fun s hs => hpos (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩, hb, hα⟩⟩
  refine ⟨fun o => turnedOrientation o hF (fun _ h => h) h',
    fun o o' x y φ ε h J r hJ hr b hb => ?_, fun o S hS G _ hG => ?_⟩
  · have hi := FarFloer.Signs.intertwines_turnRep_swap (φ := φ) hF (h' hJ) hr
    have key := h (revPath J) _ (h' hJ) (FarFloer.Signs.isOver_turnRep hr) _
      ((FarFloer.Signs.turnChange D.d).isFraming hi hb)
    change turnSign _ _ * _ = (ε : ℤ) * (turnSign _ _ * _)
    rw [mul_left_comm]
    exact congrArg (turnSign _ _ * ·) key
  obtain ⟨A⟩ := nonempty_analyticData D
  have hgen := NearlySymmetricData.HoldsForGenericPath.and_isPath
    (NearlySymmetricData.HoldsForGenericPath.and
      (A.holdsForGenericPath_isHatRegular two_lt_four four_ne_top)
      (show A.HoldsForGenericPath _ from Duality.holdsForGenericPath_reverse
        (NearlySymmetricData.HoldsForGenericPath.and
          ((dualData A).holdsForGenericPath_isHatRegular two_lt_four four_ne_top)
          (hasHatSquareZero (BasedDiagram.isAdmissible_dual hD) (dualData A)))))
  obtain ⟨J, ⟨⟨hr, hr', hsq⟩, hJ⟩, -⟩ := A.exists_of_holdsForGenericPath hgen hgen
  have hK : (dualData A).IsPath (revPath J) := isNearlySymmetricPathFor_revPath hJ
  let o₀ : Systems (dualData A) := restrictPaths o (paths_subset_tamed (dualData A))
  let o₁ : Systems A := turnedOrientation o₀ hF (fun _ hK => isTamedPath_of_isPath hK)
    fun _ hK => isNearlySymmetricPathFor_revPath hK
  obtain ⟨a⟩ := hG (dualData A) (revPath J) hK hr'
  obtain ⟨b⟩ := nonempty_hatGroupOn_equiv_of_diskSign_eq o₀ o (revPath J) (dualSet S)
    (diskSign_restrictPaths (dualData A) hK)
  obtain ⟨c⟩ := nonempty_hatGroupOn_turned_equiv o₀ hF (fun _ hK => isTamedPath_of_isPath hK)
    (fun _ hK => isNearlySymmetricPathFor_revPath hK) hS hJ (hsq o₀)
  obtain ⟨e⟩ := nonempty_hatGroupOn_equiv_of_diskSign_eq o₁
    (turnedOrientation o hF (fun _ h => h) h') J S fun _ _ _ =>
      FarFloer.Signs.diskSign_eq_of_sign_eq hJ (paths_subset_tamed A hJ) fun _ _ _ _ => rfl
  exact hasGroup_of_regular hD hS A hJ hr ⟨((e.symm.trans c).trans b).trans a⟩

/-- **Interchanged families.**  Twisted groups of the interchanged diagram are twisted groups of the
diagram. -/
theorem HasTwistedGroups.of_dual {Λ : Type*} (hD : D.IsAdmissible) {S : Set D.Generator}
    (hS : IsClassClosed S) {R : Λ → SignRule D} (htot : ∀ l, IsTotalOn (R l) S)
    (htw : ∀ l p, ∃ p₁, IsTwist (D := D.dual) (R l) (dualSet S) p p₁) {G : Λ → ModuleCat.{0} ℤ}
    (hG : HasTwistedGroups (D := D.dual) R (dualSet S) G) : HasTwistedGroups R S G := by
  obtain ⟨turn, hratio, hgroup⟩ := exists_turnedSystems hD
  refine hG.of_pairs htot fun p => ⟨turn p, fun l => ?_⟩
  obtain ⟨p₁, hp₁⟩ := htw l p
  refine ⟨p₁, turn p₁, hp₁, fun x hx φ F ε hF h0 hε => hratio _ _ _ _ _ _ ?_, hgroup p₁ S hS⟩
  exact hp₁ _ hx _ F ε (fun q hq n => (Duality.hasClassMultiplicity_classEquiv_iff φ n).trans
    (hF q (offCurves_swap ▸ hq) n)) h0 hε

end FurtherNotions.SuturedTransfer

end
