/-
Links with two components merged through a half-twisted band.
-/
import Canon.Knot.OrientedSkeinTriple
import Canon.Lemmas.Knot.CrossingBand.Links
import Canon.Lemmas.Knot.OrientedSkeinTriple
import Canon.Lemmas.Knot.SkeinTripleSphere

/-!
# Links with two components merged through a half-twisted band

The proofs on Seifert surfaces merge two components of a link `L` through a half-twisted band.  The
link with the twist `1` is the link `L₊`, and the link with the twist `-1` is the link `L₋`, of an
oriented skein triple with `L₀ = L`.

## Main results

* `Published3.Links.isOrientedSkeinTriple_of_isBandLink`: the links of both bands.
* `Published3.Links.exists_isOrientedSkeinTriple_of_isBandLink`: the link of one band.
-/

open Knot Set
open scoped Manifold ContDiff

namespace Published3.Links

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 2)} {i j : Fin (n + 2)}
  {e : Fin n → Fin (n + 2)} {a c b d v σ : ℝ}
  {K Kp Km : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)} {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- **The two half-twisted bands.** The links in which two components of `L` are merged through the
bands with the twists `1` and `-1` form an oriented skein triple with `L`. -/
theorem isOrientedSkeinTriple_of_isBandLink (hpos : IsBandPosition L F i j)
    (hp : IsBandLink L i j e a c b d v 1 Kp) (hm : IsBandLink L i j e a c b d v (-1) Km) :
    IsOrientedSkeinTriple Kp.toSphere Km.toSphere L.toSphere :=
  ⟨_, _, .refl _, .refl _, (hp.isSkeinTriple hpos hm).toSphere⟩

/-- The components may be merged with any other twist as well. -/
private theorem exists_isBandLink (hpos : IsBandPosition L F i j)
    (h : IsBandLink L i j e a c b d v σ K) {σ' : ℝ} (h0 : σ' ≠ 0) (h1 : |σ'| ≤ 1) :
    ∃ K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1), IsBandLink L i j e a c b d v σ' K' := by
  have hc := h.pos_left
  have hd := h.pos_right
  have hv := h.pos
  have hij : i ≠ j := by
    rintro rfl
    refine h.merge.ne ((b - a) / c) 0 ?_
    rw [mul_div_cancel₀ _ hc.ne']
    simp
  obtain ⟨G, hG⟩ := hpos.exists_isBandMerge hij hc hd h.merge.lineA h.merge.lineB h0 h1
  have hper : 2 * Real.pi / v = 2 * Real.pi / c + 2 * Real.pi / d := by
    rw [div_eq_iff hv.ne', mul_comm _ v, h.mul_add]
  have hne (s t : ℝ) (k : Fin n) : G s ≠ K k.succ t := fun hs => by
    have hek := (h.mem_range (e k)).2 ⟨k, rfl⟩
    refine hG.notMem_of_subset (T := range (L (e k))) ?_ (fun u ⟨w, hw⟩ => hek.1 (L.injective hw).1)
      (fun u ⟨w, hw⟩ => hek.2 (L.injective hw).1) s ⟨t, (hs.trans (h.succ k t)).symm⟩
    rintro - ⟨u, rfl⟩
    exact mem_iUnion.2 ⟨e k, u, rfl⟩
  let γ : Fin (n + 1) → ℝ → EuclideanSpace ℝ (Fin 3) :=
    Fin.cases (fun θ => G (θ / v)) fun k => K k.succ
  let K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1) := Link.ofContDiff γ
    (Fin.cases (hG.contDiff.comp (contDiff_id.div_const v)) fun k => K.contDiff k.succ)
    (Fin.cases (fun θ => by
      change G ((θ + 2 * Real.pi) / v) = G (θ / v)
      rw [add_div, hper, hG.periodic]) fun k => K.periodic k.succ)
    (Fin.cases (fun θ => by
      have hd' := (((hG.contDiff.differentiable (by simp) (θ / v)).hasDerivAt).scomp θ
        ((hasDerivAt_id θ).div_const v)).deriv
      change deriv (fun θ => G (θ / v)) θ ≠ 0
      refine hd'.trans_ne (smul_ne_zero (one_div_ne_zero hv.ne') (hG.deriv_ne_zero
        (fun t => ?_) (fun t => ?_) _))
      · rw [L.deriv_comp_affine]
        exact smul_ne_zero hc.ne' (L.deriv_ne_zero i _)
      · rw [L.deriv_comp_affine]
        exact smul_ne_zero hd.ne' (L.deriv_ne_zero j _)) fun k => K.deriv_ne_zero k.succ)
    (fun k l => by
      refine Fin.cases (Fin.cases (fun s t hs => ?_) (fun l s t hs => ?_) l)
        (fun k => Fin.cases (fun s t hs => ?_) (fun l s t hs => K.injective hs) l) k
      · obtain ⟨m, hm⟩ := hG.exists_int_of_eq hs
        refine ⟨rfl, m, ?_⟩
        rw [← hper] at hm
        field_simp at hm
        linarith
      · exact (hne _ _ _ hs).elim
      · exact (hne _ _ _ hs.symm).elim)
  refine ⟨K', hc, hd, hv, h.mul_add, h.injective, h.mem_range, h.succ, ?_⟩
  rwa [show (fun t => K' 0 (v * t)) = G from funext fun t =>
    congrArg G (mul_div_cancel_left₀ t hv.ne')]

/-- **One half-twisted band.** The link in which two components of `L` are merged through the band
with the twist `1` is the link `L₊` of an oriented skein triple with `L₀ = L`, and the link of the
band with the twist `-1` is the link `L₋` of one. -/
theorem exists_isOrientedSkeinTriple_of_isBandLink (hpos : IsBandPosition L F i j)
    (h : IsBandLink L i j e a c b d v σ K) :
    (σ = 1 → ∃ Km, IsOrientedSkeinTriple K.toSphere Km L.toSphere) ∧
      (σ = -1 → ∃ Kp, IsOrientedSkeinTriple Kp K.toSphere L.toSphere) := by
  constructor
  · rintro rfl
    obtain ⟨Km, hm⟩ := exists_isBandLink hpos h (σ' := -1) (by norm_num) (by simp)
    exact ⟨_, isOrientedSkeinTriple_of_isBandLink hpos h hm⟩
  · rintro rfl
    obtain ⟨Kp, hp⟩ := exists_isBandLink hpos h one_ne_zero (by simp)
    exact ⟨_, isOrientedSkeinTriple_of_isBandLink hpos hp h⟩

end Published3.Links
