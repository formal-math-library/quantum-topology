/-
The lasagna machine over a commutative ring: sphere congr (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.SphereCongr
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Evaluation.AgreeAt
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Evaluation.SphereValue

/-!
# Over a commutative ring: sphere congr

The statements of
`Canon.Lemmas.Lasagna.GlTwo.Evaluation.SphereCongr`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `SphereTheory.transport_relabel_congr`: diffeomorphisms that agree round a level link give one
  class for all parametrisations of it.
* `CappedSystem.SphereEnds.sectMap_sectClass`: where the diffeomorphisms of sections agree the
  classes of the sphere do.
* `CappedSystem.SphereEnds.topClass_linkMap`: where the diffeomorphisms of the top agree the
  classes in the sphere do.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

/-- Diffeomorphisms that agree round a level link give one class for all parametrisations of it. -/
theorem SphereTheory.transport_relabel_congr {k : Type} [CommRing k] {A : SpaceTheory k}
    (B : SphereTheory A) {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q}
    {q : Q} (hq : W.IsRegular q) {g g' : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hg' : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g')
    (hag : AgreeRound g g' (Knot.stereoInv '' {x | (q, x) ∈ W.carrier})) {L M : SpaceLink}
    (hL : W.IsLevelLink q L) (hM : W.IsLevelLink q M) {K : RoundLink}
    (iL : RoundLink.IsImage g L.round K) (iM : RoundLink.IsImage g' M.round K) (n : ℤ)
    (y : A.space L n) :
    B.transport g' hg' M.round K iM n ((B.chart M n).symm (A.relabel hq hL hM n y)) =
      B.transport g hg L.round K iL n ((B.chart L n).symm y) := by
  have hsub : ∀ N, W.IsLevelLink q N → ∀ z ∈ N.2.carrier,
      Knot.stereoInv z ∈ Knot.stereoInv '' {x | (q, x) ∈ W.carrier} := fun N hN z hz =>
    ⟨z, hN.1 ▸ hz, rfl⟩
  have iM' : RoundLink.IsImage g M.round K := by
    obtain ⟨e, θ, hθ⟩ := iM
    refine ⟨e, θ, fun i => ⟨(hθ i).1, (hθ i).2.1, (hθ i).2.2.1, fun t => ?_⟩⟩
    rw [← (hθ i).2.2.2 t, round_apply]
    exact hag.eq_on (hsub M hM _ (mem_iUnion.2 ⟨i, t, rfl⟩))
  obtain ⟨φ, hφ, hS, he⟩ := hag
  rw [← B.transport_congr_side hg hg' hφ he (fun z hz => hS _ (hsub M hM z hz)) iM' iM n _]
  exact B.transport_pathMap hq.isTransversal_const (φ := fun _ => g)
    (g.symm.contMDiff.comp contMDiff_snd) (K := K) (fun _ => ⟨L, hL, iL⟩) hL hM rfl rfl hg hg iL iM'
        n y

namespace CappedSystem.SphereEnds

open Lasagna.GlTwo.CappedSystem
open Lasagna.GlTwo.CappedSystem.SphereEnds

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] {ι : Type} [DecidableEq ι] {X : CappedSystem P ι} {Y : CappedSystem P' ι}
  {τ : ℝ} {K : ι → RoundLink} {R : RoundLink} (E : X.SphereEnds τ K R) (E' : Y.SphereEnds τ K R)
  {k : Type} [CommRing k] {A : SpaceTheory k} (B : SphereTheory A) {p : P} {p' : P'}

/-- Where the diffeomorphisms of sections agree the classes of the sphere do. -/
theorem sectMap_sectClass (h : X.AgreeAt Y p p') {i : ι} {a : ℝ} (ha : (p, a) ∈ (X.sect i).dom)
    (hb : (p', a) ∈ (Y.sect i).dom)
    (hag : AgreeRound (E.input i (p, a)) (E'.input i (p', a))
      (Knot.stereoInv '' {x | ((p', a), x) ∈ (Y.sect i).carrier})) (n : ℤ)
    (x : B.space (K i) n) :
    CappedSystem.AgreeAt.sectMap h A ha hb n (CappedSystem.SphereEnds.sectClass E B ha n x) =
        CappedSystem.SphereEnds.sectClass E' B hb n x := by
  refine (B.chart (Y.sectLink hb) n).symm.injective ?_
  refine (B.transport (E'.input i (p', a)) (E'.input_preserves' i _ hb) (Y.sectLink hb).round (K i)
    (E'.input_image' i _ hb _ (Y.isLevelLink_sectLink hb)) n).injective ?_
  refine (B.transport_relabel_congr (Y.sect_regular' i _ hb) (E.input_preserves' i _ ha)
    (E'.input_preserves' i _ hb) hag _ _
    (E.input_image' i _ ha _ (X.isLevelLink_sectLink ha)) _ n _).trans ?_
  simp [sectClass]

/-- Where the diffeomorphisms of the top agree the classes in the sphere do. -/
theorem topClass_linkMap (h : X.AgreeAt Y p p')
    (hag : AgreeRound (E.output p) (E'.output p')
      (Knot.stereoInv '' {x | ((p', τ), x) ∈ (Y.family ∅).carrier})) (n : ℤ)
    (y : A.space (X.link (E.isLevel' p)) n) :
    CappedSystem.SphereEnds.topClass E' B p' n (CappedSystem.AgreeAt.linkMap h A (E.isLevel' p)
        (E'.isLevel' p') n y) = CappedSystem.SphereEnds.topClass E B p n y :=
  B.transport_relabel_congr (E'.isLevel' p').isRegular (E.output_preserves' p)
    (E'.output_preserves' p') hag _ _
    (E.output_image' p _ (X.isLevelLink_link (E.isLevel' p))) _ n y

end CappedSystem.SphereEnds

end KhovanovStudies.RingMachine

end
