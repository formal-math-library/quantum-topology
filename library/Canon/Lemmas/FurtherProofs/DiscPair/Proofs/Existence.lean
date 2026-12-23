/-
The pair of discs of Hayden and Sundberg exists.
-/
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.BandSaddles
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.BandUnlink
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.CappingDeaths
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.RibbonBall
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.BandSurface

/-!
# The discs `D` and `D'` exist and are ribbon

On one frame of the diagram of `J` each of the two saddles is followed by an isotopy of the unlink
to two round circles, which die.  The time on this surface is a Morse function without local minima.

## Main results

* `FurtherProofs.DiscPair.exists_isBandDisc`.
* `FurtherProofs.DiscPair.exists_isDiscPair_isRibbonDisc`.
-/

noncomputable section

open Diagram hiding roundCircle
open Canon (LinkDiagram)
open Knot Knot.HaydenSundberg FarFloer.HaydenSundberg Set Metric
open scoped Manifold ContDiff

namespace FurtherProofs.DiscPair

/-- Every frame of the diagram after a band move is capped off by a surface on which the time is
ribbon. -/
theorem exists_cappingMovie (i : Fin 2) (G : Frame (bandCode i)) :
    ∃ (Z : Frame emptyCode) (J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y))
      (m : Knot.Movie (bandCode i) emptyCode) (D : LinkCobordism G.link Z.link),
      Z.n = 0 ∧ IsCappingMovie m ∧ m.Represents G J Z D ∧ IsRibbonTime D.carrier := by
  obtain ⟨R, e, hiso, hR⟩ := exists_isotopicB_roundCircles i G
  obtain ⟨Φ, hΦ⟩ := hiso.exists_isIsotopyPath
  have hc : ∀ j k, j ≠ k → 4 ≤ |circleCentre (e j) 0 - circleCentre (e k) 0| := by
    have : ∀ a b : Fin 2, a ≠ b → 4 ≤ |circleCentre a 0 - circleCentre b 0| := by
      intro a b h
      fin_cases a <;> fin_cases b <;> simp [circleCentre] at h ⊢
    exact fun j k h => this _ _ (e.injective.ne h)
  obtain ⟨himm, hinj⟩ := roundCircle_projection (c := fun j => circleCentre (e j))
    (σ := fun _ => 1) one_pos (fun _ => .inl rfl) (by simpa using hc)
  have hR' : ∀ j, R j = roundCircle (circleCentre (e j)) 1 1 := fun j => funext (hR j)
  have himm' : ∀ j t, vertProj (deriv (R j) t) ≠ 0 := fun j t => by
    rw [hR']
    exact himm j t
  have hinj' : ∀ j k s t, vertProj (R j s) = vertProj (R k t) → SameParam j k s t :=
    fun j k s t h => hinj j k s t (by rwa [hR', hR'] at h)
  obtain ⟨P, o, comp, par, hm⟩ := PD.exists_presents (PlaneDiagram.ofLinkInjective R himm' hinj')
  let H : Frame ⟨P, o⟩ := ⟨G.n, R, _, PlaneDiagram.isProjectionOf_ofLink _ _ _ _, comp, par, hm,
    (Finite.equivFinOfCardEq hm.2.2.2.2.2.2.symm).symm⟩
  obtain ⟨J₁, m₁, hm₁, h₁⟩ := isTrackClosed_isCapped.track hΦ G.isProjectionOf H.isProjectionOf
    (bandCode i) ⟨P, o⟩ G.diagram H.diagram G.isProjectionOf H.isProjectionOf G.comp G.par
    G.isMarking G.loop H.comp H.par H.isMarking H.loop
  have hn : H.n = 1 + 1 := Fin.equiv_iff_eq.1 ⟨e⟩
  obtain ⟨Z, J₂, m₂, D, hZ, hm₂, h₂, hD⟩ := exists_cappingDeaths 1 H hn _ hc hR
  obtain ⟨J, h⟩ := Movie.Represents.comp (F := G) (G := H) h₁ m₂ h₂
  exact ⟨Z, J, _, _, hZ, isCappingMovie_comp hm₁ m₂ hm₂, h,
    isRibbonTime_stack (isRibbonTime_track hΦ) hD⟩

/-- The link of every frame of the diagram of `J` is a knot. -/
theorem n_eq_one (F : Frame knotCode) : F.n = 1 := by
  obtain ⟨o, L, P, par, ho, hm, ⟨L', -, hP⟩, -⟩ := draws_knotPD.exists_marking one_pos
  obtain rfl : o = knotCode.2 := by
    have hd : ∀ d : Fin 17 × ZMod 4, decide (IntPolygons.direction knotPoint knotUnder knotOver
        knotSign d = 1) = knotOut d.1 d.2 := by decide +kernel
    have hout : o.out = knotCode.2.out := funext fun d => (ho d).trans (hd d)
    obtain ⟨out, he, hop, dir⟩ := o
    cases hout
    congr 1
    exact funext fun l => l.elim0
  exact (LinkDiagram.IsProjectionOf.numComponents_eq
    (D := knotCode.1.toLinkDiagram knotCode.2) (L := F.link.toPeriodOne)
    ⟨F.toDrawing.generic, F.toDrawing.strand,
      F.isMarking.isProjectionVia_markingStrand F.isProjectionOf⟩).symm.trans
    (LinkDiagram.IsProjectionOf.numComponents_eq
      (D := knotCode.1.toLinkDiagram knotCode.2) (L := L'.toPeriodOne)
      ⟨hP.isGeneric_toPeriodOne, _, hm.isProjectionVia_markingStrand hP⟩)

/-- **A band move that is a saddle on a frame describes a disc**, and a ribbon disc if the time is
ribbon on the saddle. -/
theorem exists_isBandDisc {i : Fin 2} {F : Frame knotCode} {G : Frame (bandCode i)}
    {E : LinkCobordism F.link G.link} (hE : IsSaddleStep F G E (bandStep i)) :
    ∃ D, IsBandDisc i F D ∧ (IsRibbonTime E.carrier →
      ∀ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        K.carrier = stereoInv '' F.link.carrier → IsRibbonDisc K D) := by
  obtain ⟨Z, J, m, D, hZ, hm, hr, hD⟩ := exists_cappingMovie i G
  have hs : ((Movie.nil knotCode).snoc (bandStep i)).Represents F [] G E :=
    (Movie.represents_single _ _ _ _ _).2 ⟨rfl, MovieStep.isShownBy_of_isRealizedBy hE⟩
  obtain ⟨J', h⟩ := hs.comp m hr
  obtain ⟨C, hC⟩ := exists_cobordism_reindexed (E.stack D) (Equiv.refl _) (fun _ _ => rfl)
    (K₁ := Knot.unlink 0) (finCongr hZ.symm) fun j => j.elim0
  have hdisc : IsBandDisc i F C.ballSurface := ⟨Z, J', m, _, _, C, hm, h, hC, rfl⟩
  exact ⟨_, hdisc, fun hR K hK => isRibbonDisc_ballSurface (n_eq_one F)
    (FurtherProofs.HaydenSundberg.isProperBallSurface_of_isBandDisc hK hdisc)
    (hC ▸ isRibbonTime_stack hR hD)⟩

/-- **The knot `J` and the discs `D`, `D'` exist, as ribbon discs.** -/
theorem exists_isDiscPair_isRibbonDisc :
    ∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D D' : Set (EuclideanSpace ℝ (Fin 4))),
      IsDiscPair K D D' ∧ IsRibbonDisc K D ∧ IsRibbonDisc K D' := by
  obtain ⟨F, h⟩ := exists_bandSaddles
  obtain ⟨G₀, E₀, L₀, e₀, z₀, c₀, h₀, hL₀, -, hE₀⟩ := h 0
  obtain ⟨G₁, E₁, L₁, e₁, z₁, c₁, h₁, hL₁, -, hE₁⟩ := h 1
  obtain ⟨D, hD, hR⟩ := exists_isBandDisc h₀
  obtain ⟨D', hD', hR'⟩ := exists_isBandDisc h₁
  have key : ∀ {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n), n = 1 →
      ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        K.carrier = stereoInv '' L.carrier := by
    rintro _ L rfl
    exact ⟨L.toSphere, L.carrier_toSphere⟩
  obtain ⟨K, hK⟩ := key F.link (n_eq_one F)
  exact ⟨K, D, D', ⟨F, hK, hD, hD'⟩, hR ((isRibbonTime_window hL₀).place _ hE₀) K hK,
    hR' ((isRibbonTime_window hL₁).place _ hE₁) K hK⟩

/-- The knot `J` and the discs `D`, `D'` exist. -/
theorem exists_isDiscPair :
    ∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D D' : Set (EuclideanSpace ℝ (Fin 4))), IsDiscPair K D D' :=
  have ⟨K, D, D', h, _⟩ := exists_isDiscPair_isRibbonDisc
  ⟨K, D, D', h⟩

end FurtherProofs.DiscPair

end
