/-
Resolutions of singular knots: those of the proofs and the official ones.
-/
import Canon.Bridge.Proofs.Knot.VassilievOrder
import Canon.Lemmas.Links2.FiniteType.ResolutionUnique
import Canon.Lemmas.Links2.Proofs.Clasper.KnotAsLink
import Canon.Lemmas.Links2.Proofs.Clasper.Resolution

/-!
# Resolutions of singular knots

The singular knots of the proofs are closed curves of period one in `ℝ³`.  Officially singular
knots are singular links with one circle, of period `2π`, and no arc.  The resolving families of
the proofs are restricted at the times in `[0, 1]` only, the official ones at all times; these
further conditions are the only difference, and the resolutions are the same.

## Main results

* `Published2.Links.SingularKnot.exists_singularLink`: every singular knot is an official one.
* `Published2.Links.SingularKnot.isResolvingFamily_iff`: resolving families.
* `Published2.Links.SingularKnot.isResolution_iff`: resolutions.
-/

open Clasper Published2.ProperLink
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SingularKnot

variable {P : Fin 0 × Bool → EuclideanSpace ℝ (Fin 3)}
  {γ : SingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P 1} {S : Canon.SingularKnot}
  {ε : γ.doublePoints → ℤˣ} {ε' : S.doublePoints → ℤˣ}

/-- Every singular knot of the proofs is an official singular link with one circle. -/
theorem exists_singularLink (S : Canon.SingularKnot) :
    ∃ γ : SingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P 1,
      ∀ t, S.toFun t = γ.curves (Sum.inr (0, 2 * Real.pi * t)) := by
  obtain ⟨k, K, rfl⟩ := Knot.MarkedSingularLink.exists_toPeriodOneSingularKnot_eq S
  exact ⟨.ofKnot K, fun t => (SingularLink.curves_ofKnot K 0 _).symm⟩

/-- A singular knot that is an official singular link is the same singular link with one circle. -/
private theorem isSame (h : ∀ t, S.toFun t = γ.curves (Sum.inr (0, 2 * Real.pi * t))) :
    SingularProperLink.IsSame γ S.toSingularProperLink :=
  ⟨fun j t => Subsingleton.elim 0 j ▸ h t, fun i => i.elim0⟩

/-- The double points of a singular knot, seen as those of a singular link. -/
private def signs (ε' : S.doublePoints → ℤˣ) : S.toSingularProperLink.doublePoints → ℤˣ := fun x =>
  ε' ⟨x, S.toSingularProperLink.doublePoints_toSingularKnot.symm ▸ x.2⟩

/-- **The two notions of a resolving family.**  Let an official singular link `γ` with one circle be
the singular knot `S` of the proofs, with corresponding signs at the double points.  A family of
closed curves is an official resolving family of `γ` exactly when it is one of `S` in the sense of
the proofs, which only restrict the times in `[0, 1]`, and moreover consists of closed curves at all
times and of knots at the times after `1`. -/
theorem isResolvingFamily_iff (h : ∀ t, S.toFun t = γ.curves (Sum.inr (0, 2 * Real.pi * t)))
    (hε : ∀ x (hx : x ∈ γ.doublePoints) (hx' : x ∈ S.doublePoints), ε' ⟨x, hx'⟩ = ε ⟨x, hx⟩)
    (F : ℝ → CurveParam 0 1 → EuclideanSpace ℝ (Fin 3)) :
    FiniteType.IsResolvingFamily (Manifold.Orientation.euclidean 3) γ ε F ↔
      S.IsResolvingFamily ε' (fun u t => F u (Sum.inr (0, 2 * Real.pi * t))) ∧
        (∀ u x y, SameParam x y → F u x = F u y) ∧
          ∀ u, 1 < u → ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P 1, L.curves = F u := by
  refine (SingularProperLink.isResolvingFamily_iff (ε' := signs ε') (isSame h)
    (fun x hx hx' => hε x hx _) (Φ := fun j p => F p.1 (Sum.inr (j, 2 * Real.pi * p.2)))
    (Ψ := Fin.elim0) fun u => ⟨fun _ _ => rfl, fun i => i.elim0⟩).trans (and_congr_left fun _ => ?_)
  rw [Manifold.Orientation.toOther_euclidean]
  exact S.toSingularProperLink.isResolvingFamily_iff_space (signs ε') _ _

/-- Knots of one type are links without arcs of one class. -/
private theorem toProperLink_type_eq {K K' : Canon.Knot} (h : K.type = K'.type) :
    K.toProperLink.type = K'.toProperLink.type := by
  obtain ⟨L, hL, hK⟩ := ProperLink.exists_isSame_ofLink K fun _ => 0
  obtain ⟨L', hL', hK'⟩ := ProperLink.exists_isSame_ofLink K' fun _ => 0
  have e : L.toPeriodOneKnot.type = L'.toPeriodOneKnot.type :=
    (Canon.Knot.type_eq_of_curve_eq (K := L.toPeriodOneKnot) (K' := K)
      (funext fun t => ((ProperLink.isSame_ofLink_iff hL).1 hK t).symm)).trans
      (h.trans (Canon.Knot.type_eq_of_curve_eq (K' := L'.toPeriodOneKnot)
        (funext ((ProperLink.isSame_ofLink_iff hL').1 hK'))))
  obtain ⟨F, hF, h0, h1⟩ := Knot.Link.type_toPeriodOneKnot_eq_iff.1 e
  refine (ProperLink.type_eq_type_iff hK hK').2 (FiniteType.equivalent_of_path
    (F := fun u j t => F u j t) (fun j => ?_) (fun u _ => (F u).periodic)
    (fun u _ => (F u).deriv_ne_zero) (fun u _ i j s t => (F u).injective)
    (fun j t => ?_) fun j t => ?_)
  · have h := hF j
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiff_iff_contDiff.1 h
  · rw [h0]; rfl
  · rw [h1]; rfl

/-- **The two notions of a resolution.**  Let an official singular link `γ` with one circle be the
singular knot `S` of the proofs, with corresponding signs at the double points, and an official link
`L` with one circle be the knot `K` of the proofs.  Then `L` is an official resolution of `γ`
exactly when the type of `K` is a resolution of `S` in the sense of the proofs. -/
theorem isResolution_iff (h : ∀ t, S.toFun t = γ.curves (Sum.inr (0, 2 * Real.pi * t)))
    (hε : ∀ x (hx : x ∈ γ.doublePoints) (hx' : x ∈ S.doublePoints), ε' ⟨x, hx'⟩ = ε ⟨x, hx⟩)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) P 1} {K : Canon.Knot}
    (hK : ∀ t, K.curve t = L.toFun 0 (2 * Real.pi * t)) :
    FiniteType.IsResolution (Manifold.Orientation.euclidean 3) γ ε L ↔
      S.IsResolution ε' K.type := by
  rw [SingularProperLink.isResolution_iff (ε' := signs ε') (isSame h) (fun x hx hx' => hε x hx _)
    (L := L) (K := K.toProperLink) ⟨fun j t => Subsingleton.elim 0 j ▸ hK t, fun i => i.elim0⟩,
    Manifold.Orientation.toOther_euclidean]
  refine ⟨fun H => (S.toSingularProperLink.isResolution_space (signs ε') K.type).2
    ⟨_, H, Canon.ProperLinkType.knotType_type rfl⟩, ?_⟩
  rintro ⟨H, hH, K', hK', e⟩
  exact ⟨fun _ p => H p.1 p.2, Fin.elim0,
    (S.toSingularProperLink.isResolvingFamily_iff_space _ _ _).2 hH, K'.toProperLink,
    fun _ t => congrFun hK' t, fun i => i.elim0, toProperLink_type_eq e⟩

end Published2.Links.SingularKnot
