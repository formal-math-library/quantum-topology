import Canon.GukovManolescu.PlumbedKnot
import Canon.Lemmas.FurtherTheory.PlumbedComplement.Linking
import Canon.Lemmas.GukovManolescu.TorusPlumbing.MeridianSplit
import Canon.Lemmas.Knot.SmoothIsotopyExtension

/-!
# A meridian added to a chained link

A meridian circle of one component, added to the chained link of unknots of a tree, gives the
chained link of the tree with one more leaf.

## Main results

* `FurtherTheorems.PlumbedSurgery.isChainedLink_withMeridianLink`
-/

open Metric Knot
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.PlumbedSurgery

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **A leaf more.**  The meridian of a component added to a chained link. -/
theorem isChainedLink_withMeridianLink {G : SimpleGraph (Fin n)} {G' : SimpleGraph (Fin (n + 1))}
    (hL : Plumbing.IsChainedLink G L) (T : Tube L) (j : Fin n) (hG' : G'.IsTree)
    (hadj : ∀ a b, G.Adj a b → G'.Adj a.castSucc b.castSucc)
    (hj : G'.Adj j.castSucc (Fin.last n)) :
    Plumbing.IsChainedLink G' (T.withMeridianLink j) := by
  obtain ⟨-, L', σ, hiso, hstep⟩ := hL
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hiso.exists_diffeomorph_family_sphere
  set Φ := ψ 1
  let σ' : Equiv.Perm (Fin (n + 1)) :=
    (finSuccEquivLast.trans (Equiv.optionCongr σ)).trans finSuccEquivLast.symm
  have hσc : ∀ a : Fin n, σ' a.castSucc = (σ a).castSucc := fun a => by simp [σ']
  have hσl : σ' (Fin.last n) = Fin.last n := by simp [σ']
  refine ⟨hG', (T.withMeridianLink j).mapDiffeo Φ, σ',
    ⟨fun u => (T.withMeridianLink j).mapDiffeo (ψ u), fun i => hψ.comp
      (contMDiff_fst.prodMk (((T.withMeridianLink j).contMDiff i).comp contMDiff_snd)),
      Link.ext fun i t => congrArg (fun e => e (T.withMeridianLink j i t)) hψ0, rfl⟩, fun i => ?_⟩
  have hcomp : ∀ (a : Fin n) (t : ℝ),
      (T.withMeridianLink j).mapDiffeo Φ (σ' a.castSucc) t = L' (σ a) t := fun a t => by
    rw [hσc, Link.mapDiffeo_apply, T.withMeridianLink_castSucc, hψ1]
  induction i using Fin.lastCases with
  | last =>
    refine ⟨fun h0 => ?_, fun _ => ?_⟩
    · exact (Fin.cast (show n = 0 from h0) j).elim0
    · refine ⟨((T.mapDiffeo Φ).sublink σ.toEmbedding).copy _ fun b t => ?_, σ.symm j, ?_, ?_⟩
      · exact (hcomp b t).trans (hψ1 _ _).symm
      · rw [hσl]
        have : σ' (Fin.castLE (Fin.last n).isLt.le (σ.symm j)) = j.castSucc :=
          (hσc (σ.symm j)).trans (congrArg Fin.castSucc (σ.apply_symm_apply j))
        rwa [this]
      · rw [FurtherTheory.carrier_knot, FurtherTheory.carrier_knot]
        refine congrArg Set.range (funext fun t => ?_)
        show Φ (T.withMeridianLink j (σ' (Fin.last n)) t) =
          Φ (T (σ (σ.symm j)) (0, Complex.exp (t * Complex.I)))
        rw [hσl, T.withMeridianLink_last, Equiv.apply_symm_apply]
  | cast a =>
    obtain ⟨h1, h2⟩ := hstep a
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · refine (Link.IsotopicB.of_eq (Link.ext fun _ t => ?_)).trans (h1 h0)
      exact hcomp a t
    · obtain ⟨U, b, hab, hU⟩ := h2 h0
      refine ⟨U.copy _ fun c t => ?_, b, ?_, ?_⟩
      · exact hcomp (Fin.castLE a.isLt.le c) t
      · have := hadj _ _ hab
        rw [← hσc, ← hσc] at this
        exact this
      · refine Eq.trans ?_ hU
        rw [FurtherTheory.carrier_knot, FurtherTheory.carrier_knot]
        exact congrArg Set.range (funext fun t => hcomp a t)

end FurtherTheorems.PlumbedSurgery

end
