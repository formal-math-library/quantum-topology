/-
Maps of the torus from commuting elements of a fundamental group.
-/
import Canon.Lemmas.FundamentalGroup.TorusHom

/-!
# Maps of the torus from commuting loops

Two commuting classes of loops at a point are the images of the two generators of the group of
the torus under a map of the torus.

## Main results

* `FundamentalGroup.exists_torus_map_of_homotopic`: from a homotopy between the two products.
* `FundamentalGroup.exists_torus_map_of_commute`: from commuting classes.
-/

open Set Filter Topology unitInterval
open scoped Real

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- Two loops whose products in the two orders are homotopic extend to a map of the torus, on
whose two coordinate circles they lie. -/
theorem exists_torus_map_of_homotopic {x : X} (p q : Path x x)
    (h : (p.trans q).Homotopic (q.trans p)) :
    ∃ f : C(Circle × Circle, X), ∀ s : I, f (Circle.exp (s * (2 * π)), 1) = p s ∧
      f (1, Circle.exp (s * (2 * π))) = q s := by
  obtain ⟨H⟩ := h
  -- the square is swept by the homotopy along its antidiagonals
  let lam : I × I → I := fun z =>
    projIcc 0 1 zero_le_one
      ((1 + ((z.2 : ℝ) - z.1) / min ((z.1 : ℝ) + z.2) (2 - z.1 - z.2)) / 2)
  let u : I × I → I := fun z => ⟨((z.1 : ℝ) + z.2) / 2,
    by constructor <;> linarith [z.1.2.1, z.1.2.2, z.2.2.1, z.2.2.2]⟩
  let G : I × I → X := fun z => H (lam z, u z)
  have hu : Continuous u := by fun_prop
  have hd : ∀ z : I × I, min ((z.1 : ℝ) + z.2) (2 - z.1 - z.2) = 0 → u z = 0 ∨ u z = 1 := by
    intro z hz
    rcases min_cases ((z.1 : ℝ) + z.2) (2 - z.1 - z.2) with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at hz
    · exact Or.inl (Subtype.ext (by show ((z.1 : ℝ) + z.2) / 2 = 0; linarith))
    · exact Or.inr (Subtype.ext (by show ((z.1 : ℝ) + z.2) / 2 = 1; linarith))
  have hG : Continuous G := continuous_iff_continuousAt.2 fun z => by
    by_cases hz : min ((z.1 : ℝ) + z.2) (2 - z.1 - z.2) = 0
    · have hx : ∀ l, H (l, u z) = x := fun l => by
        rcases hd z hz with h0 | h1
        · rw [h0]; exact H.source l
        · rw [h1]; exact H.target l
      refine tendsto_def.2 fun U hU => ?_
      have hU' : U ∈ 𝓝 x := by simpa only [G, hx] using hU
      have hev : ∀ᶠ v in 𝓝 (u z), ∀ l ∈ (univ : Set I), H (l, v) ∈ U :=
        isCompact_univ.eventually_forall_of_forall_eventually fun l _ =>
          Filter.Tendsto.eventually_mem (f := fun w : I × I => H (w.2, w.1))
            ((H.continuous.comp continuous_swap).tendsto' (u z, l) x (hx l)) hU'
      filter_upwards [hu.continuousAt.eventually hev] with w hw using hw _ trivial
    · exact (map_continuous H).continuousAt.comp
        ((continuous_projIcc.continuousAt.comp ((continuousAt_const.add
          ((by fun_prop : Continuous fun z : I × I => (z.2 : ℝ) - z.1).continuousAt.div
            (by fun_prop) hz)).div_const 2)).prodMk hu.continuousAt)
  have hbot : ∀ s : I, G (s, 0) = p s := by
    intro s
    by_cases hs : (s : ℝ) = 0
    · have hs' : s = 0 := Subtype.ext hs
      have hu0 : u (s, 0) = 0 := Subtype.ext (by simp [u, hs'])
      show H (lam (s, 0), u (s, 0)) = p s
      rw [hu0, H.source, hs', p.source]
    · have hm : min ((s : ℝ) + (0 : I)) (2 - s - (0 : I)) = s := by
        rw [min_eq_left (by simp; linarith [s.2.2])]; simp
      have hl : lam (s, 0) = 0 := by
        simp only [lam, hm]
        simp [hs]
      have := s.2
      simp only [G, hl, H.apply_zero, Path.coe_toContinuousMap, Path.trans_apply]
      rw [dif_pos (by simp [u]; linarith [s.2.2])]
      exact congrArg p (Subtype.ext (by simp [u]; ring))
  have hleft : ∀ t : I, G (0, t) = q t := by
    intro t
    by_cases ht : (t : ℝ) = 0
    · have ht' : t = 0 := Subtype.ext ht
      have hu0 : u (0, t) = 0 := Subtype.ext (by simp [u, ht'])
      show H (lam (0, t), u (0, t)) = q t
      rw [hu0, H.source, ht', q.source]
    · have hm : min (((0 : I) : ℝ) + t) (2 - (0 : I) - t) = t := by
        rw [min_eq_left (by simp; linarith [t.2.2])]; simp
      have hl : lam (0, t) = 1 := by
        simp only [lam, hm]
        simp [ht]
      simp only [G, hl, H.apply_one, Path.coe_toContinuousMap, Path.trans_apply]
      rw [dif_pos (by simp [u]; linarith [t.2.2])]
      exact congrArg q (Subtype.ext (by simp [u]; ring))
  have htop : ∀ s : I, G (s, 1) = p s := by
    intro s
    by_cases hs : (s : ℝ) = 1
    · have hs' : s = 1 := Subtype.ext hs
      have hu1 : u (s, 1) = 1 := Subtype.ext (by simp [u, hs'])
      show H (lam (s, 1), u (s, 1)) = p s
      rw [hu1, H.target, hs', p.target]
    · have hm : min ((s : ℝ) + (1 : I)) (2 - s - (1 : I)) = 1 - s := by
        rw [min_eq_right (by simp; linarith [s.2.1])]; simp; ring
      have hl : lam (s, 1) = 1 := by
        have : (1 : ℝ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
        simp only [lam, hm]
        simp [this]
      simp only [G, hl, H.apply_one, Path.coe_toContinuousMap, Path.trans_apply]
      split_ifs with hle
      · have hs0 : (s : ℝ) = 0 := by simp [u] at hle; linarith [s.2.1]
        have : s = 0 := Subtype.ext hs0
        subst this
        simp [u]
      · exact congrArg p (Subtype.ext (by simp [u]; ring))
  have hright : ∀ t : I, G (1, t) = q t := by
    intro t
    by_cases ht : (t : ℝ) = 1
    · have ht' : t = 1 := Subtype.ext ht
      have hu1 : u (1, t) = 1 := Subtype.ext (by simp [u, ht'])
      show H (lam (1, t), u (1, t)) = q t
      rw [hu1, H.target, ht', q.target]
    · have hm : min (((1 : I) : ℝ) + t) (2 - (1 : I) - t) = 1 - t := by
        rw [min_eq_right (by simp; linarith [t.2.1])]; simp; ring
      have hl : lam (1, t) = 0 := by
        have : (1 : ℝ) - t ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
        have h2 : ((t : ℝ) - 1) / (1 - t) = -1 := by field_simp; ring
        simp only [lam, hm]
        simp [h2]
      simp only [G, hl, H.apply_zero, Path.coe_toContinuousMap, Path.trans_apply]
      split_ifs with hle
      · have ht0 : (t : ℝ) = 0 := by simp [u] at hle; linarith [t.2.1]
        have : t = 0 := Subtype.ext ht0
        subst this
        simp [u]
      · exact congrArg q (Subtype.ext (by simp [u]; ring))
  -- the square closes up to the torus
  let E : C(I × I, Circle × Circle) := ⟨fun z =>
    (Circle.exp ((z.1 : ℝ) * (2 * π)), Circle.exp ((z.2 : ℝ) * (2 * π))), by fun_prop⟩
  have hex : ∀ z : Circle, ∃ s : I, Circle.exp ((s : ℝ) * (2 * π)) = z := fun z => by
    obtain ⟨v, rfl⟩ := Circle.exp_surjective z
    refine ⟨⟨Int.fract (v / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    refine Circle.exp_eq_exp.2 ⟨-⌊v / (2 * π)⌋, ?_⟩
    simp only [Int.fract]
    field_simp
    push_cast
    ring
  have hE : IsQuotientMap E := E.continuous.isClosedMap.isQuotientMap E.continuous fun z => by
    obtain ⟨s, hs⟩ := hex z.1
    obtain ⟨t, ht⟩ := hex z.2
    exact ⟨(s, t), Prod.ext hs ht⟩
  have hpt : ∀ a b : I, Circle.exp ((a : ℝ) * (2 * π)) = Circle.exp ((b : ℝ) * (2 * π)) →
      a = b ∨ a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by
    intro a b hab
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hab
    have hm' : (a : ℝ) = b + m := mul_right_cancel₀ Real.two_pi_pos.ne' (by linarith)
    have h1 : m ≤ 1 := by exact_mod_cast (by linarith [a.2.2, b.2.1] : (m : ℝ) ≤ 1)
    have h2 : -1 ≤ m := by exact_mod_cast (by linarith [a.2.1, b.2.2] : (-1 : ℝ) ≤ m)
    interval_cases m <;> simp at hm'
    · exact Or.inr (Or.inl ⟨Subtype.ext (show (a : ℝ) = 0 by linarith [a.2.1, b.2.2]),
        Subtype.ext (show (b : ℝ) = 1 by linarith [a.2.1, b.2.2])⟩)
    · exact Or.inl (Subtype.ext hm')
    · exact Or.inr (Or.inr ⟨Subtype.ext (show (a : ℝ) = 1 by linarith [a.2.2, b.2.1]),
        Subtype.ext (show (b : ℝ) = 0 by linarith [a.2.2, b.2.1])⟩)
  have hwd : ∀ z z' : I × I, E z = E z' → G z = G z' := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ hz
    have h1 : G (a, b) = G (a', b) := by
      rcases hpt a a' (congrArg Prod.fst hz) with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [hleft, hright]
    have h2 : G (a', b) = G (a', b') := by
      rcases hpt b b' (congrArg Prod.snd hz) with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [hbot, htop]
    exact h1.trans h2
  let Gc : C(I × I, X) := ⟨G, hG⟩
  have hwd' : Function.FactorsThrough Gc E := fun z z' hz => hwd z z' hz
  refine ⟨hE.lift Gc hwd', fun s => ?_⟩
  have hl : ∀ z, hE.lift Gc hwd' (E z) = G z := fun z =>
    congrArg (fun g : C(I × I, X) => g z) (hE.lift_comp Gc hwd')
  refine ⟨?_, ?_⟩
  · simpa [E] using (hl (s, 0)).trans (hbot s)
  · simpa [E] using (hl (0, s)).trans (hleft s)

/-- Two commuting classes of loops at a point are the images of the generators of the group of
the torus under a map of the torus. -/
theorem exists_torus_map_of_commute {x : X} {a b : FundamentalGroup X x} (h : Commute a b) :
    ∃ (f : C(Circle × Circle, X)) (w : Path (f (Circle.exp 0, Circle.exp 0)) x),
      ∀ α, fundamentalGroupMulEquivOfPath w (map f (Circle.exp 0, Circle.exp 0) α) =
        torusHom a b h (Circle.exp 0, Circle.exp 0) α := by
  obtain ⟨p, rfl⟩ : ∃ p : Path x x, fromPath (Path.Homotopic.Quotient.mk p) = a :=
    Quotient.inductionOn a fun p => ⟨p, rfl⟩
  obtain ⟨q, rfl⟩ : ∃ q : Path x x, fromPath (Path.Homotopic.Quotient.mk q) = b :=
    Quotient.inductionOn b fun q => ⟨q, rfl⟩
  obtain ⟨f, hf⟩ := exists_torus_map_of_homotopic p q (Quotient.exact h.eq.symm)
  have h0 : f (Circle.exp 0, Circle.exp 0) = x := by simpa using (hf 0).1
  refine ⟨f, (Path.refl x).cast h0 rfl, fun α => ?_⟩
  subst h0
  rw [show (Path.refl (f (Circle.exp 0, Circle.exp 0))).cast rfl rfl =
    Path.refl _ from rfl, fundamentalGroupMulEquivOfPath_refl]
  obtain ⟨u, v, huv, hρ⟩ := exists_eq_torusHom (Circle.exp 0, Circle.exp 0)
    (map f (Circle.exp 0, Circle.exp 0))
  have hp : ∀ (m n : ℤ) (r : Path _ _),
      (∀ t : I, r t = f (torusLoop 0 0 m n t)) →
      fromPath (Path.Homotopic.Quotient.mk r) = u ^ m * v ^ n := fun m n r hr => by
    rw [← torusHom_torusLoop u v huv 0 0 m n, ← hρ]
    refine congrArg (fun r => fromPath (Path.Homotopic.Quotient.mk r)) (Path.ext (funext ?_))
    exact hr
  have hu : fromPath (Path.Homotopic.Quotient.mk p) = u := by
    simpa using hp 1 0 p fun t => by simpa [torusLoop_apply] using (hf t).1.symm
  have hv : fromPath (Path.Homotopic.Quotient.mk q) = v := by
    simpa using hp 0 1 q fun t => by simpa [torusLoop_apply] using (hf t).2.symm
  rw [hρ]
  simp only [hu, hv]

end FundamentalGroup
