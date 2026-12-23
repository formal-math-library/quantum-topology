import Canon.Lemmas.Links3.Proofs.Braid.Track
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Cabled
import Canon.Published3.Braid.GeometricCable

/-!
# Parallels of tracks are cables of braids

Some proofs replace every strand of a track by `q` parallels.  The geometric braid of the resulting
track is the official `q`-cable of the geometric braid of the track.

## Main results

* `Published3.Links.Tracks.hasDisjointBands_iff`: the strands of a track leave room for parallels
  exactly when those of its geometric braid do.
* `Published3.Links.Tracks.braid_cabled`: the parallels are the cable.
-/

open Canon.StrandSystem unitInterval

namespace Published3.Links.Tracks

variable {n : ℕ} (T : Track n) {L : ℝ} (h : T.len ≤ L)

/-- The strands of a track leave room for parallels exactly when those of its geometric braid do. -/
theorem hasDisjointBands_iff (hL : 0 < L) : HasDisjointBands (braid T L h) ↔ T.IsSpread := by
  have e (t : I) (p : Fin n) : (braid T L h).strand p t = T.point p (t * L) - (1, 0) := rfl
  have hbase (p p' : Fin n) (hp : p ≠ p') : 1 ≤ |(base p).1 - (base p').1| := by
    have : (1 : ℤ) ≤ |(p : ℤ) - p'| := Int.one_le_abs (sub_ne_zero.2 (by
      exact_mod_cast fun e => hp (Fin.ext e)))
    simp only [base, add_sub_add_right_eq_sub]
    exact_mod_cast this
  constructor
  · intro hb t p p' hp hlt heq
    refine absurd hlt (not_lt.2 ?_)
    rcases le_or_gt t 0 with h0 | h0
    · rw [T.before p t h0, T.before p' t h0]
      exact hbase p p' hp
    rcases le_or_gt L t with h1 | h1
    · rw [T.after p t (h.trans h1), T.after p' t (h.trans h1)]
      exact hbase _ _ (T.perm.injective.ne hp)
    · have := hb ⟨t / L, by positivity, (div_le_one hL).2 h1.le⟩ p p' hp
      simp only [e, div_mul_cancel₀ t hL.ne'] at this
      simpa [heq] using this
  · intro hT t p p' hp heq
    simp only [e, Prod.snd_sub, sub_zero, Prod.fst_sub, sub_sub_sub_cancel_right] at heq ⊢
    exact not_lt.1 fun hlt => hT _ p p' hp hlt heq

/-- **The parallels of a track are the official cable.** -/
theorem braid_cabled (hT : T.IsSpread) (hL : 0 < L) (q : ℕ) :
    braid (T.cabled hT q) L h =
      cableBraid (braid T L h) ((hasDisjointBands_iff T h hL).2 hT) q := by
  refine (GeometricBraid.mk.injEq ..).mpr ⟨rfl, heq_of_eq (funext fun k => Path.ext (funext fun t =>
    Prod.ext ?_ ?_))⟩
  · change (q : ℝ) * ((T.point k.divNat (t * L)).1 - 1) + ((k.modNat : ℕ) + 1) - 1 =
      q * ((T.point k.divNat (t * L)).1 - 1) + (k.modNat : ℕ)
    ring
  · change (q : ℝ) * (T.point k.divNat (t * L)).2 - 0 = q * ((T.point k.divNat (t * L)).2 - 0)
    ring

end Published3.Links.Tracks
