/-
The link of a closed torus braid.
-/
import Canon.Lemmas.Checks.TorusLinkBraids
import Canon.Lemmas.Knot.Sphere
import Canon.Published3.Braid.ClosedBraidLink
import Canon.Published3.Braid.ClosedTorusBraid
import Canon.Published3.Knot.TorusLink

/-!
# The link of a closed torus braid

The points of the closed torus braid `Published3.ClosedBraid.torus p q` run through a curve around
the axis that is deformed into the section of the stereographic image of the Clifford torus.  So the
link of the closed braid is a torus link.

## Main results

* `Published3.ClosedBraid.exists_isBraidOf_torus`: the link of the closed torus braid.
-/

open scoped Manifold ContDiff
open Real Braid Braid.ClosedBraid Checks.TorusLinkBraids

namespace Published3.ClosedBraid

variable {p q : ℕ}

/-- The points of the closed torus braid in the half-planes about the axis. -/
theorem page_torus (k : Fin p) (s : ℝ) : (torus p q).page k s =
    (exp (-cos (torusAngle p q 0 k s)), sin (torusAngle p q 0 k s)) := by
  have h : (torus p q).strand k s = Complex.exp ((torusAngle p q 0 k s : ℝ) * Complex.I) := by
    show Complex.exp _ = _
    unfold torusAngle
    push_cast
    rw [add_zero]
  rw [page, h, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- After one turn the points of the closed torus braid have moved on by `q` places. -/
theorem page_torus_add_two_pi (k : Fin p) (s : ℝ) :
    (torus p q).page k (s + 2 * π) = (torus p q).page ((finRotate p ^ q) k) s :=
  ((torus p q).page_add_two_pi k s).trans
    (congrArg (fun ρ : Equiv.Perm (Fin p) => (torus p q).page (ρ k) s)
      (zpow_natCast (finRotate p) q))

/-- The points of the closed torus braid are deformed into those of a torus link on the Clifford
torus. -/
theorem confHomotopic_page_torus (hp : 0 < p) (hq : 0 < q) :
    ConfHomotopic (finRotate p ^ q) (fun k s => ((torus p q).page k s).1)
      (fun k s => ((torus p q).page k s).2) (torusRadius p q 0 0) (torusHeight p q 0 0) := by
  have h1 := ConfHomotopic.comp_reparam (isConfLoop_torus hp hq (le_refl (0 : ℝ)) zero_lt_one 0)
    (φ := fun θ => θ - p * π / (2 * q)) (by fun_prop) (fun θ => by ring)
  have hA (k : Fin p) (θ : ℝ) : torusAngle p q 0 k (θ - p * π / (2 * q)) =
      torusAngle p q 0 k θ - π / 2 := by
    have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
    unfold torusAngle
    field_simp
    ring
  have hr (k : Fin p) (θ : ℝ) : torusRadius p q 0 0 k (θ - p * π / (2 * q)) =
      1 / (√2 + cos (torusAngle p q 0 k θ)) := by
    rw [torusRadius, hA, trackRadius, trackU_zero, sin_sub_pi_div_two, sub_neg_eq_add]
  have hz (k : Fin p) (θ : ℝ) : torusHeight p q 0 0 k (θ - p * π / (2 * q)) =
      sin (torusAngle p q 0 k θ) / (√2 + cos (torusAngle p q 0 k θ)) := by
    rw [torusHeight, hA, trackHeight, trackU_zero, trackV_zero, sin_sub_pi_div_two,
      cos_sub_pi_div_two, sub_neg_eq_add]
  have hpos (x : ℝ) : 0 < √2 + cos x := by
    have := one_lt_sqrt_two
    linarith [neg_one_le_cos x]
  refine (h1.trans (ConfHomotopic.of_pattern h1.isConfLoop_right
    (fun k => ((torus p q).contDiff_page k).fst) (fun k => ((torus p q).contDiff_page k).snd)
    (torus p q).page_fst_pos (fun k θ => congrArg Prod.fst (page_torus_add_two_pi k θ))
    (fun k θ => congrArg Prod.snd (page_torus_add_two_pi k θ)) fun θ k l hkl => ?_)).symm
  simp only [hr, hz, page_torus]
  have hinj := h1.isConfLoop_right.inj θ k l
  simp only [hr, hz] at hinj
  generalize torusAngle p q 0 k θ = a at hinj ⊢
  generalize torusAngle p q 0 l θ = b at hinj ⊢
  rcases lt_trichotomy (cos a) (cos b) with h | h | h
  · exact .inl (mul_pos (sub_pos.2 (one_div_lt_one_div_of_lt (hpos a) (by linarith)))
      (sub_pos.2 (exp_lt_exp.2 (neg_lt_neg h))))
  · rw [h] at hinj ⊢
    have hab : sin a - sin b ≠ 0 := fun h0 => hkl (hinj rfl (by rw [sub_eq_zero.1 h0]))
    refine .inr ?_
    rw [← sub_div, div_mul_eq_mul_div]
    exact div_pos (mul_self_pos.2 hab) (hpos b)
  · exact .inl (mul_pos_of_neg_of_neg
      (sub_neg.2 (one_div_lt_one_div_of_lt (hpos b) (by linarith)))
      (sub_neg.2 (exp_lt_exp.2 (neg_lt_neg h))))

/-- **The link of the closed torus braid** with `p` strands and `q` steps is the torus link. -/
theorem exists_isBraidOf_torus (hp : 0 < p) (hq : 0 < q) :
    ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Int.gcd q p),
      (torus p q).IsBraidOf K ∧ K.toSphere.IsotopicB (torusLink q p) := by
  obtain ⟨K', hK', hS⟩ := exists_isClosure_torusBraid hp hq
  obtain ⟨r, z, W, hhom, hread, hconj⟩ := exists_readsOn_torusBraid hp hq
  obtain ⟨γ, hγ⟩ := isConj_iff.1 hconj
  let f : Fin (Int.gcd q p) → Fin p := fun c => ⟨(p - c) % p, Nat.mod_lt _ hp⟩
  have hf : ∀ k : Fin p, ∃! c, (finRotate p ^ q).SameCycle (f c) k := existsUnique_sameCycle hp
  let K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Int.gcd q p) :=
    strandLink (finRotate p ^ q) (torus p q).page f hf (torus p q).contDiff_page
      page_torus_add_two_pi (torus p q).injective_page (torus p q).page_fst_pos
  have hK : IsClosure (torusBraid p q) K := hγ ▸ (isClosure_conj_iff γ).2
    (isClosure_of_confHomotopic_readsOn ((confHomotopic_page_torus hp hq).trans hhom) hread f hf K
      fun _ _ => rfl)
  obtain ⟨σ, hσ⟩ := hK.equivalent hK'
  have hb : IsBraided K := isBraided_of_strands (finRotate p ^ q) (torus p q).page
    (torus p q).contDiff_page (torus p q).page_fst_pos f K fun _ _ => rfl
  refine ⟨K.reindex σ, ⟨fun i t => hb (σ i) t, ?_⟩, ?_⟩
  · exact (σ.surjective.iUnion_comp fun i => Set.range (K i)).trans
      (carrier_eq_of_strands (finRotate p ^ q) (torus p q).page page_torus_add_two_pi hf K
        fun _ _ => rfl)
  · rw [torusLink, ← hS]
    exact Knot.Link.IsotopicB.toSphere hσ

end Published3.ClosedBraid
