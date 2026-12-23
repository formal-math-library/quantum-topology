/-
Lemmas only: diffeomorphic marked diagrams have the same groups of the bidegrees.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.LocalConstancy
import Canon.Lemmas.FloerAnalysis.MINUS.SpannedMoves
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.SamePathBidegrees

/-!
# Diffeomorphisms and the groups of the bidegrees

A biholomorphism of marked diagrams and, near each parameter, a deformation of the complex structure
match the generators with their degrees and levels and the signed counts of the discs.  So the
groups of all pairs of a degree and a level are the same along biholomorphisms and along
deformations, and with them for any two diffeomorphic rigid diagrams.

## Main results

* `FurtherNotions.SignedKnotFloer.carriesBidegrees_of_areDiffeomorphic`,
  `FurtherNotions.SignedKnotFloer.hasSameBidegreeGroups_of_areDiffeomorphic`: diffeomorphic diagrams.
-/

open Set Function Filter HeegaardFloer FloerAnalysis FloerAnalysis.BP FloerAnalysis.Orientation
open FarFloer.Signs
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherNotions.SignedKnotFloer

/-- Having the same groups of all pairs composes. -/
theorem CarriesBidegrees.trans {P Q R : MarkedDiagram} (h : CarriesBidegrees P Q)
    (h' : CarriesBidegrees Q R) : CarriesBidegrees P R := fun A A'' => by
  obtain ⟨A'⟩ := Diag.nonempty_analyticData Q.1
  obtain ⟨Good, G₁, hG, hG₁, hiso⟩ := h A A'
  obtain ⟨G₂, Good'', hG₂, hG'', hiso'⟩ := h' A' A''
  obtain ⟨I, hI₁, hI₂⟩ := Grid.exists_and_of_holdsForGenericPath A'.toNearlySymmetricData hG₁ hG₂
  refine ⟨Good, Good'', hG, hG'', fun J J'' hJ hJ'' o'' N'' hN'' => ?_⟩
  obtain ⟨o', N', hN', e'⟩ := hiso' I J'' hI₂ hJ'' o'' N'' hN''
  obtain ⟨o, N, hN, e⟩ := hiso J I hJ hI₁ o' N' hN'
  exact ⟨o, N, hN, fun b => ⟨(e b).some.trans (e' b).some⟩⟩

/-- A bijection of the generators that carries levels and degrees to levels and degrees carries
bigradings back. -/
theorem IsBigrading.comp_equiv {D E : PointedDiagram} {z : Finset D.Surface}
    {zE : Finset E.Surface} {N : D.Generator → ℤ × ℤ} (hN : IsBigrading D z N)
    (g : E.Generator ≃ D.Generator)
    (hlev : ∀ L : D.Generator → ℤ, D.IsLevel z L → E.IsLevel zE (L ∘ g))
    (hdeg : ∀ x y m, E.HasDegreeDifference x y m → D.HasDegreeDifference (g x) (g y) m) :
    IsBigrading E zE (N ∘ g) :=
  ⟨fun x y m hm => hN.degree _ _ m (hdeg x y m hm), hlev _ hN.level⟩

/-- **A biholomorphic diagram has the same groups of all pairs.** -/
theorem carriesBidegrees_of_biholomorph {E D : PointedDiagram}
    {σ : E.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D.Surface}
    (hl : range (fun i => range (σ ∘ E.lower i)) = range (range ∘ D.lower))
    (hu : range (fun i => range (σ ∘ E.upper i)) = range (range ∘ D.upper))
    (hw : σ '' range E.w = range D.w) {zE : Finset E.Surface} {z : Finset D.Surface}
    (hσ : zE.map σ.toEquiv.toEmbedding = z) (hsame : CarriesBidegrees ⟨D, z⟩ ⟨D, z⟩) :
    CarriesBidegrees ⟨E, zE⟩ ⟨D, z⟩ := fun A A' => by
  obtain ⟨A₁, hA₁⟩ := exists_biholomorph_counts hl hu hw hσ A
  obtain ⟨Good₁, Good', hG₁, hG', hiso⟩ := hsame A₁ A'
  refine ⟨_, Good', hA₁ Good₁ hG₁, hG', fun J J' ⟨J₁, hJ₁, hJ⟩ hJ' o' N' hN' => ?_⟩
  obtain ⟨o₁, N₁, hN₁, e⟩ := hiso J₁ J' hJ₁ hJ' o' N' hN'
  obtain ⟨o, g, hlev, hdeg, hcount⟩ := hJ o₁
  have hN : IsBigrading E zE (N₁ ∘ g) := hN₁.comp_equiv g hlev hdeg
  exact ⟨o, N₁ ∘ g, hN, fun b => ⟨(nonempty_bidegreeGroup_addEquiv_of_entries (P := ⟨E, zE⟩)
    (Q := ⟨D, z⟩) (o := o) (o' := o₁) (J := J) (J' := J₁) hN hN₁ g (fun _ => 1) (fun _ => rfl)
    (fun x y => by simpa using hcount x y) b).some.trans (e b).some⟩⟩

/-- **One pair of paths is enough.**  Let each of two diagrams have the same groups as itself for
any two data and paths.  The first has the groups of the second if, for some data, every two generic
sets of paths contain a pair over which every system and bigrading of the second have counterparts
on the first. -/
theorem carriesBidegrees_of_generic_pair {P Q : MarkedDiagram} (hP : CarriesBidegrees P P)
    (hQ : CarriesBidegrees Q Q) (A : AnalyticData P.1) (A' : AnalyticData Q.1)
    (h : ∀ Good Good', A.HoldsForGenericPath Good → A'.HoldsForGenericPath Good' →
      ∃ J J', Good J ∧ Good' J' ∧
        ∀ (o' : CoherentOrientation {K | A'.IsPath K} (torus (range ∘ Q.1.lower))
            (torus (range ∘ Q.1.upper))) (N' : Q.1.Generator → ℤ × ℤ), IsBigrading Q.1 Q.2 N' →
          ∃ (o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ P.1.lower))
              (torus (range ∘ P.1.upper))) (N : P.1.Generator → ℤ × ℤ), IsBigrading P.1 P.2 N ∧
            ∀ b, Nonempty (bidegreeGroup P.1 P.2 o J N b ≃+ bidegreeGroup Q.1 Q.2 o' J' N' b)) :
    CarriesBidegrees P Q := fun B B' => by
  obtain ⟨G₀, G, hG₀, hG, hiso₀⟩ := hP B A
  obtain ⟨G', G₁, hG', hG₁, hiso₁⟩ := hQ A' B'
  obtain ⟨J, J', hJ, hJ', hiso⟩ := h G G' hG hG'
  refine ⟨G₀, G₁, hG₀, hG₁, fun I I' hI hI' o₁ N₁ hN₁ => ?_⟩
  obtain ⟨o', N', hN', e₁⟩ := hiso₁ J' I' hJ' hI' o₁ N₁ hN₁
  obtain ⟨o, N, hN, e⟩ := hiso o' N' hN'
  obtain ⟨o₀, N₀, hN₀, e₀⟩ := hiso₀ I J hI hJ o N hN
  exact ⟨o₀, N₀, hN₀, fun b => ⟨((e₀ b).some.trans (e b).some).trans (e₁ b).some⟩⟩

/-- **Local independence of the parameter.**  Along a deformation of a rigid marked diagram the
diagrams at parameters near a given one have the groups of all pairs of that one, in both
directions. -/
theorem eventually_carriesBidegrees_diagramAt {D₀ : PointedDiagram} {S' : Type*}
    [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    (F : Beltrami.Deformation D₀.Surface S') {z : Finset D₀.Surface} (hR : IsRigid D₀ z)
    (t₀ : ℝ) :
    ∀ᶠ t in 𝓝 t₀,
      CarriesBidegrees ⟨F.diagramAt t₀, F.pointsAt z t₀⟩ ⟨F.diagramAt t, F.pointsAt z t⟩ ∧
        CarriesBidegrees ⟨F.diagramAt t, F.pointsAt z t⟩ ⟨F.diagramAt t₀, F.pointsAt z t₀⟩ := by
  have : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨A₀⟩ := Diag.nonempty_analyticData D₀
  set A := F.dataAt A₀ t₀
  obtain ⟨J₀, hJ₀, hr₀⟩ := Grid.exists_of_holdsForGenericPath A.toNearlySymmetricData
    (A.holdsForGenericPath_isMinusRegular two_lt_four four_ne_top (p := 4))
  obtain ⟨G, hG⟩ := exists_framedTori (F.diagramAt t₀).isCurveFamily_lower
    (F.diagramAt t₀).isCurveFamily_upper (F.diagramAt t₀).crosses
    (F.diagramAt t₀).contMDiff_lower (F.diagramAt t₀).contMDiff_upper
  obtain ⟨õ⟩ := nonempty_coherentOrientation hG
    (P := {J | IsTamedPath (torus (range ∘ (F.diagramAt t₀).lower))
      (torus (range ∘ (F.diagramAt t₀).upper)) J}) fun _ hJ => hJ
  filter_upwards [eventually_exists_pushed_counts F A₀ hR t₀ hJ₀ hr₀ õ] with t ht
  have hRt := isRigid_diagramAt F hR t₀
  have hRa := isRigid_diagramAt F hR t
  set P : MarkedDiagram := ⟨F.diagramAt t₀, F.pointsAt z t₀⟩
  set Q : MarkedDiagram := ⟨F.diagramAt t, F.pointsAt z t⟩
  set A' := F.dataAt A₀ t
  obtain ⟨K, o', e, hK, hKr, hlev, hdeg, hcount⟩ := ht
  let o₀ : CoherentOrientation {J | A.IsPath J} (torus (range ∘ P.1.lower))
    (torus (range ∘ P.1.upper)) := restrictPaths õ fun _ hJ => isTamedPath_of_isPath hJ
  have hentries : ∀ x y, o'.signedCount K (e x) (e y) (IsBlockedClass Q.1 Q.2 (e x) (e y)) =
      o₀.signedCount J₀ x y (IsBlockedClass P.1 P.2 x y) := fun x y => by
    refine (hcount x y).trans ?_
    have hsign : ∀ φ O, o₀.diskSign (x := x) (y := y) J₀ φ O = õ.diskSign J₀ φ O := fun φ O =>
      diskSign_eq_of_sign_eq (o := õ) (o' := o₀) (isTamedPath_of_isPath hJ₀) hJ₀
        (fun _ _ _ _ => rfl) O
    simp only [CoherentOrientation.signedCount, hsign]
    rfl
  have hback : ∀ {N' : Q.1.Generator → ℤ × ℤ}, IsBigrading Q.1 Q.2 N' →
      IsBigrading P.1 P.2 (N' ∘ e) := fun hN' =>
    hN'.comp_equiv (D := Q.1) (E := P.1) e (fun L => (hlev L).1) fun x y m => (hdeg x y m).2
  have hforth : ∀ {N : P.1.Generator → ℤ × ℤ}, IsBigrading P.1 P.2 N →
      IsBigrading Q.1 Q.2 (N ∘ e.symm) := fun {N} hN =>
    hN.comp_equiv (D := P.1) (E := Q.1) e.symm
      (fun L hL => (hlev _).2 (by rwa [show (L ∘ e.symm) ∘ e = L from funext fun x => by simp]))
      fun x y m hm => (hdeg _ _ m).1 (by rwa [e.apply_symm_apply, e.apply_symm_apply])
  -- all regular paths and all systems of either diagram give the groups of `J₀` and of `K`
  have main : ∀ J J', A.IsPath J → P.1.IsMinusRegular 4 J → A'.IsPath J' →
      Q.1.IsMinusRegular 4 J' → ∀ (o : CoherentOrientation {K | A.IsPath K}
        (torus (range ∘ P.1.lower)) (torus (range ∘ P.1.upper)))
        (o₁ : CoherentOrientation {K | A'.IsPath K}
          (torus (range ∘ Q.1.lower)) (torus (range ∘ Q.1.upper)))
        (N' : Q.1.Generator → ℤ × ℤ), IsBigrading Q.1 Q.2 N' → ∀ b,
          Nonempty (bidegreeGroup P.1 P.2 o J (N' ∘ e) b ≃+ bidegreeGroup Q.1 Q.2 o₁ J' N' b) := by
    intro J J' hJ hJr hJ' hJ'r o o₁ N' hN' b
    have hN := hback hN'
    have h₁ := nonempty_bidegreeGroup_addEquiv_of_isRigid (P := P) hRt two_lt_four four_ne_top o
      hJ hJr.isHatRegular hJ₀ hr₀.isHatRegular hN b
    have h₂ := nonempty_bidegreeGroup_addEquiv_system (P := P) hRt o o₀ J₀ hN b
    have h₃ := nonempty_bidegreeGroup_addEquiv_of_entries (P := P) (Q := Q) (o := o₀) (o' := o')
      (J := J₀) (J' := K) hN hN' e (fun _ => 1) (fun _ => rfl)
      (fun x y => by simpa using hentries x y) b
    have h₄ := nonempty_bidegreeGroup_addEquiv_system (P := Q) hRa o' o₁ K hN' b
    have h₅ := nonempty_bidegreeGroup_addEquiv_of_isRigid (P := Q) hRa two_lt_four four_ne_top o₁
      hK hKr.isHatRegular hJ' hJ'r.isHatRegular hN' b
    exact ⟨(((h₁.some.trans h₂.some).trans h₃.some).trans h₄.some).trans h₅.some⟩
  have hP := carriesBidegrees_self P hRt
  have hQ := carriesBidegrees_self Q hRa
  have hgenA := A.holdsForGenericPath_isMinusRegular two_lt_four four_ne_top (p := 4)
  have hgenA' := A'.holdsForGenericPath_isMinusRegular two_lt_four four_ne_top (p := 4)
  refine ⟨carriesBidegrees_of_generic_pair hP hQ A A' fun Good Good' hGood hGood' => ?_,
    carriesBidegrees_of_generic_pair hQ hP A' A fun Good' Good hGood' hGood => ?_⟩
  all_goals
    obtain ⟨J, hJg, hJ, hJr⟩ :=
      Grid.exists_and_of_holdsForGenericPath A.toNearlySymmetricData hGood hgenA
    obtain ⟨J', hJ'g, hJ', hJ'r⟩ :=
      Grid.exists_and_of_holdsForGenericPath A'.toNearlySymmetricData hGood' hgenA'
  · obtain ⟨o⟩ := nonempty_pointedOrientation A
    exact ⟨J, J', hJg, hJ'g, fun o₁ N' hN' =>
      ⟨o, N' ∘ e, hback hN', main J J' hJ hJr hJ' hJ'r o o₁ N' hN'⟩⟩
  · obtain ⟨o₁⟩ := nonempty_pointedOrientation A'
    refine ⟨J', J, hJ'g, hJg, fun o N hN => ⟨o₁, N ∘ e.symm, hforth hN, fun b => ?_⟩⟩
    have h := main J J' hJ hJr hJ' hJ'r o o₁ _ (hforth hN) b
    rw [show (N ∘ e.symm) ∘ e = N from funext fun x => by simp] at h
    exact ⟨h.some.symm⟩

/-- **Diffeomorphic rigid diagrams have the same groups of all pairs.** -/
theorem carriesBidegrees_of_areDiffeomorphic (P Q : MarkedDiagram) (hP : IsRigid P.1 P.2)
    (hQ : IsRigid Q.1 Q.2) (h : PointedDiagram.AreDiffeomorphic P.1 (P.2 : Set P.1.Surface) Q.1
      (Q.2 : Set Q.1.Surface)) : CarriesBidegrees P Q :=
  rel_of_areDiffeomorphic (Same := CarriesBidegrees) CarriesBidegrees.trans
    carriesBidegrees_of_biholomorph carriesBidegrees_self
    (fun _ _ _ F hR t₀ => eventually_carriesBidegrees_diagramAt F hR t₀) P Q hP hQ h

/-- **Diffeomorphic rigid diagrams have the same groups of all pairs**, and the circles of one span
if those of the other do. -/
theorem hasSameBidegreeGroups_of_areDiffeomorphic (P Q : MarkedDiagram) (hP : IsRigid P.1 P.2)
    (hQ : IsRigid Q.1 Q.2) (h : PointedDiagram.AreDiffeomorphic P.1 (P.2 : Set P.1.Surface) Q.1
      (Q.2 : Set Q.1.Surface)) : HasSameBidegreeGroups P Q := fun hspan =>
  ⟨PointedDiagram.IsMove.isSpanned (Or.inl h) hspan,
    carriesBidegrees_of_areDiffeomorphic P Q hP hQ h⟩

end FurtherNotions.SignedKnotFloer

end
