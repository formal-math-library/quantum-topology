/-
Braids of equally directed parallels in half of the disc.
-/
import Canon.Lasagna.CabledKhR
import Canon.Lemmas.FloerLinks.CabledHomology.PermBraids
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidFrames
import Canon.FurtherNotions.CableColimit

/-!
# Braids in half of the disc

When the parallels of each component have one direction, a braid of them can be squeezed into the
half of the disc in which they start and end.  So the braids that keep to this half act on the
homology of the cable like all cable braids.

## Main results

* `FurtherNotions.exists_keepsSides_homotopic`: every braid of such a cable is homotopic to one in which
  the parallels keep to their half of the disc.
* `FurtherNotions.exists_keepsSides_evaluate_eq`: their cobordisms have equal maps.
* `FurtherNotions.inTheory_iff_braidsActBy`: the action of these braids is that of all braids.
-/

open scoped Manifold ContDiff DirectSum
open Metric Lasagna FurtherTheory

noncomputable section

namespace FurtherNotions

open IsParallelAction (KeepsSides)

universe v w

/-- The disc squeezed into its right half. -/
def toHalf (z : ℂ) : ℂ := ⟨max z.re ((z.re + 1) / 3), z.im / 2⟩

theorem continuous_toHalf : Continuous toHalf := by
  have h : toHalf = fun z : ℂ => ((max z.re ((z.re + 1) / 3) : ℝ) : ℂ) +
      ((z.im / 2 : ℝ) : ℂ) * Complex.I := funext fun z => by simp [toHalf, Complex.ext_iff]
  rw [h]
  fun_prop

theorem toHalf_ofReal {x : ℝ} (hx : 1 / 2 ≤ x) : toHalf x = x := by
  refine Complex.ext (max_eq_left ?_) ?_
  · simp only [Complex.ofReal_re]; linarith
  · simp [toHalf]

theorem re_toHalf_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (toHalf z).re :=
  lt_max_of_lt_right (by linarith [(abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)).1])

theorem norm_toHalf_lt {z : ℂ} (hz : ‖z‖ < 1) : ‖toHalf z‖ < 1 := by
  have h1 : z.re * z.re + z.im * z.im < 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    exact pow_lt_one₀ (norm_nonneg z) hz two_ne_zero
  have h2 := (abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)).1
  rw [← sq_lt_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rcases le_total (1 / 2) z.re with h | h
  · simp only [toHalf, max_eq_left (show (z.re + 1) / 3 ≤ z.re by linarith)]
    nlinarith [mul_self_nonneg z.im]
  · simp only [toHalf, max_eq_right (show z.re ≤ (z.re + 1) / 3 by linarith)]
    nlinarith [mul_self_nonneg z.re]

/-- On the way into the half disc no two points meet. -/
theorem injective_segment_toHalf {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Function.Injective fun z => z + (s : ℂ) * (toHalf z - z) := by
  have hmono : StrictMono fun x : ℝ => x + s * (max x ((x + 1) / 3) - x) := fun x y h => by
    have h1 : max x ((x + 1) / 3) < max y ((y + 1) / 3) :=
      max_lt_max h (by linarith)
    rcases hs.1.eq_or_lt with rfl | h0
    · simpa using h
    · have := mul_lt_mul_of_pos_left h1 h0
      have := mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 hs.2)
      show x + s * (max x ((x + 1) / 3) - x) < y + s * (max y ((y + 1) / 3) - y)
      linarith
  intro z w h
  refine Complex.ext (hmono.injective ?_) ?_
  · simpa [toHalf] using congrArg Complex.re h
  · have h2 : z.im + s * (z.im / 2 - z.im) = w.im + s * (w.im / 2 - w.im) := by
      simpa [toHalf] using congrArg Complex.im h
    have h3 : (1 - s / 2) * (z.im - w.im) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (by linarith [hs.2]))

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The half disc of a parallel contains its place, which stays. -/
theorem direction_mul_toHalf_point (a : Strand k) :
    (a.direction : ℂ) * toHalf (a.direction * a.point) = a.point := by
  have h : ∀ j : ℕ, 1 / 2 ≤ copyRadius j := fun j => by
    rw [copyRadius, div_le_div_iff₀ two_pos (by positivity)]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  obtain ⟨i, j | j⟩ := a <;> simp [Strand.direction, Strand.point, toHalf_ofReal (h j)]

/-- When the parallels of each component have one direction, every braid is homotopic to one in
which they keep to their half of the disc. -/
theorem exists_keepsSides_homotopic (hk : ∀ i, k.1 i = 0 ∨ k.2 i = 0) (b : CableBraid k) :
    ∃ (γ : Strand k → ℝ → ℂ) (h : IsBraidPath b.perm γ), KeepsSides ⟨b.perm, γ, h⟩ ∧
      Path.Homotopic.Quotient.mk b.isBraidPath.toPath = Path.Homotopic.Quotient.mk h.toPath := by
  have hdir : ∀ a c : Strand k, a.1 = c.1 → a.direction = c.direction := by
    rintro ⟨i, j | j⟩ ⟨_, j' | j'⟩ (rfl : i = _)
    exacts [rfl, by have := hk i; have := j.2; have := j'.2; omega,
      by have := hk i; have := j.2; have := j'.2; omega, rfl]
  have hsq : ∀ a : Strand k, (a.direction : ℂ) * a.direction = 1 := fun a => by
    rcases a.direction_eq with h | h <;> simp [h]
  have hnorm : ∀ (a : Strand k) (z : ℂ), ‖(a.direction : ℂ) * z‖ = ‖z‖ := fun a z => by
    rcases a.direction_eq with h | h <;> simp [h]
  -- the squeezed configurations and the segments to them
  let F : Strand k → ℂ → ℂ := fun a z => a.direction * toHalf (a.direction * z)
  have hseg : ∀ Q ∈ strandConfigurations k, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (fun a => Q a + s • (F a (Q a) - Q a)) ∈ strandConfigurations k := fun Q hQ s hs => by
    have e : ∀ a, Q a + s • (F a (Q a) - Q a) = a.direction *
        (a.direction * Q a + s * (toHalf (a.direction * Q a) - a.direction * Q a)) := fun a => by
      rw [Complex.real_smul]
      linear_combination (s - 1) * Q a * hsq a
    refine ⟨fun a => ?_, fun a c hac h => hQ.2 a c hac ?_⟩
    · have h1 : Q a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hQ.1 a)
      have h2 : F a (Q a) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2
        ((hnorm a _).trans_lt (norm_toHalf_lt ((hnorm a _).trans_lt (hQ.1 a))))
      exact mem_ball_zero_iff.1 ((convex_ball (0 : ℂ) 1).add_smul_sub_mem h1 h2 hs)
    · simp only [e, hdir a c hac] at h
      have h0 : (c.direction : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 c.direction_ne_zero
      exact mul_left_cancel₀ h0 (injective_segment_toHalf hs (mul_left_cancel₀ h0 h))
  have hplace : ∀ (σ : CablePerm k) a, F a (σ.conf.1 a) = σ.conf.1 a := fun σ a => by
    have h := direction_mul_toHalf_point (σ.onStrands a)
    rwa [show (σ.onStrands a).direction = a.direction by obtain ⟨i, j | j⟩ := a <;> rfl] at h
  have hb : ∀ u : unitInterval, (fun a => b.path a ((1 + u) / 2)) ∈ strandConfigurations k :=
    fun u => (b.isBraidPath.toPath u).2
  have hF : ∀ u : unitInterval, (fun a => F a (b.path a ((1 + u) / 2))) ∈ strandConfigurations k :=
    fun u => by simpa using hseg _ (hb u) 1 (Set.right_mem_Icc.2 zero_le_one)
  have hc : Continuous fun (u : unitInterval) a => F a (b.path a ((1 + u) / 2)) :=
    continuous_pi fun a => continuous_const.mul (continuous_toHalf.comp (continuous_const.mul
      ((b.isBraidPath.1 a).continuous.comp
        ((continuous_const.add continuous_subtype_val).div_const 2))))
  let p : Path (1 : CablePerm k).conf b.perm.conf := {
    toFun := fun u => ⟨_, hF u⟩
    continuous_toFun := hc.subtype_mk hF
    source' := Subtype.ext (funext fun a => (congrArg (F a) (congrFun (congrArg Subtype.val
      b.isBraidPath.toPath.source) a)).trans (hplace 1 a))
    target' := Subtype.ext (funext fun a => (congrArg (F a) (congrFun (congrArg Subtype.val
      b.isBraidPath.toPath.target) a)).trans (hplace b.perm a)) }
  let U : Set (Strand k → ℂ) := {Q | ∀ a, 0 < a.direction * (Q a).re}
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun a => isOpen_lt continuous_const
      (continuous_const.mul (Complex.continuous_re.comp (continuous_apply a)))
  have hp : ∀ u, (p u).1 ∈ U := fun u a => by
    have h1 := re_toHalf_pos ((hnorm a _).trans_lt ((hb u).1 a))
    show 0 < a.direction * (F a (b.path a ((1 + u) / 2))).re
    rcases a.direction_eq with h | h <;> simpa [F, h] using h1
  obtain ⟨γ, hγ, h⟩ := exists_isBraidPath_segments_mem p hU hp
  refine ⟨γ, hγ, fun a ρ hρ => ?_, ?_⟩
  · have h1 := (h ⟨2 * ρ - 1, by linarith [hρ.1], by linarith [hρ.2]⟩ 0).1 a
    simpa [show (1 + (2 * ρ - 1)) / 2 = ρ by ring] using h1
  · exact (b.isBraidPath.mk_eq_of_segments (p := p) fun u s => hseg _ (hb u) s s.2).trans
      (hγ.mk_eq_of_segments fun u s => (h u s).2).symm

/-- When the parallels of each component have one direction, the cobordism of every braid acts like
that of a braid in which they keep to their half of the disc. -/
theorem exists_keepsSides_evaluate_eq (hk : ∀ i, k.1 i = 0 ∨ k.2 i = 0) (b : CableBraid k) :
    ∃ b' : CableBraid k, KeepsSides b' ∧ b'.perm = b.perm ∧
      ∀ {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)
        {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
        (E E' : Diagram (fun _ : Unit => cable T k) (cable T k)),
        E.IsBraid T b → E'.IsBraid T b' → ∀ (d : ℤ × ℤ) (v : A.space (cable T k) d),
          DirectSum.of (fun p => A.space (cable T k) p) (E.surface.degree N fun _ => d)
              (A.evaluate E (fun _ => d) fun _ => v) =
            DirectSum.of (fun p => A.space (cable T k) p) (E'.surface.degree N fun _ => d)
              (A.evaluate E' (fun _ => d) fun _ => v) := by
  obtain ⟨γ, hγ, hs, h⟩ := exists_keepsSides_homotopic hk b
  exact ⟨⟨b.perm, γ, hγ⟩, hs, rfl, fun A L T E E' hE hE' d v => congrFun (congrFun
    (Theory.sameBraidValue_of_mk_eq b.isBraidPath hγ h E E' hE.isBraidDiagram
      hE'.isBraidDiagram) d) v⟩

/-- When the parallels of each component have one direction, the action of their permutations by the
braids in which they keep to their half of the disc is the action by all braids. -/
theorem inTheory_iff_braidsActBy (hk : ∀ i, k.1 i = 0 ∨ k.2 i = 0) {R : Type w} [CommRing R]
    {N : ℕ} {A : Theory.{v} R N} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {T : Knot.Tube L}
    {ρ : (∀ i, Equiv.Perm (Fin (k.1 i)) × Equiv.Perm (Fin (k.2 i))) →*
      ∀ d : ℤ × ℤ, A.space (cable T k) d ≃ₗ[R] A.space (cable T k) d} :
    IsParallelAction.InTheory A T k ρ ↔ BraidsActBy A T k ρ := by
  have hE : ∀ b : CableBraid k, ∃ E : Diagram (fun _ : Unit => cable T k) (cable T k),
      E.IsBraid T b := fun b =>
    let ⟨E, hE⟩ := b.isBraidPath.exists_isBraidDiagram T
    ⟨E, hE.isBraid⟩
  refine ⟨fun h b E hb d v => ?_, fun h σ => ⟨?_, fun b _ hb => ⟨hE b, hb ▸ h b⟩⟩⟩
  · obtain ⟨b', hs, hp, he⟩ := exists_keepsSides_evaluate_eq hk b
    obtain ⟨E', hE'⟩ := hE b'
    exact (he A T E E' hb hE' d v).trans (((h b.perm).2 b' hs hp).2 E' hE' d v)
  · obtain ⟨b, -, -, hb⟩ := FloerLinks.CabledHomology.exists_isBraid_perm T σ
    obtain ⟨b', hs, hp, -⟩ := exists_keepsSides_evaluate_eq.{v, w} hk b
    exact ⟨b', hs, hp.trans hb⟩

end FurtherNotions

end
