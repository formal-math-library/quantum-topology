/-
Pieces of the growth of a finger.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.DrawnFinger
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.OutsideValue
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.RegularPath
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.RegularPath

/-!
# Pieces of the growth of a finger

While the end of a thin finger moves in a disc, the value of its growth keeps what lies off the
disc.  So does the value of several pieces one after the other, and of the finger that shrinks back.

## Main definitions

* `FoamCat.KirbyColour.timePath a b`: the path of the parameters between two times.
* `FoamCat.KirbyColour.IsThin.Keeps h hy T θ₀ S a b`: from the time `a` to the time `b` what lies
  over `S` is kept.

## Main results

* `FoamCat.KirbyColour.IsThin.keeps_of_still`, `FoamCat.KirbyColour.IsThin.Keeps.trans`.
-/

open scoped Manifold ContDiff Topology
open Canon (roundDisc)
open Diagram Set Filter
open KhRTwo (IsKeptOver isKeptOver_of_isOutsideEquiv)
open Lasagna.GlTwo

noncomputable section

namespace FoamCat.KirbyColour

/-- The path of the parameters of a growing finger between two times. -/
def timePath (a b t : ℝ) : ℝ × ℝ := (0, a + restProfile t * (b - a))

theorem timePath_zero (a b : ℝ) : timePath a b 0 = (0, a) := by
  simp [timePath, restProfile_of_le]

theorem timePath_one (a b : ℝ) : timePath a b 1 = (0, b) := by
  rw [timePath, restProfile_of_ge (by norm_num)]
  simp

theorem restProfile_one_sub (t : ℝ) : restProfile (1 - t) = 1 - restProfile t := by
  simp only [restProfile, sub_sub_cancel]
  ring

theorem timePath_one_sub (a b t : ℝ) : timePath a b (1 - t) = timePath b a t := by
  simp only [timePath, restProfile_one_sub]
  ring_nf

theorem contDiff_timePath (a b : ℝ) : ContDiff ℝ ∞ (timePath a b) :=
  contDiff_const.prodMk (contDiff_const.add (contDiff_restProfile.mul contDiff_const))

theorem timePath_rest (a b : ℝ) : ∃ ε > 0, (∀ t < ε, timePath a b t = timePath a b 0) ∧
    ∀ t > 1 - ε, timePath a b t = timePath a b 1 := by
  refine ⟨1 / 8, by norm_num, fun t ht => ?_, fun t ht => ?_⟩
  · simp only [timePath, restProfile_of_le ht.le,
      restProfile_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num)]
  · simp only [timePath, restProfile_of_ge (show 7 / 8 ≤ t by linarith),
      restProfile_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num)]

variable {a b c lo hi : ℝ}

theorem timePath_mem (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi) (t : ℝ) :
    (timePath a b t).2 ∈ Icc lo hi := by
  obtain ⟨h0, h1⟩ := restProfile_mem_Icc t
  have := convex_Icc lo hi ha hb (sub_nonneg.2 h1) h0 (by ring)
  rwa [smul_eq_mul, smul_eq_mul, show (1 - restProfile t) * a + restProfile t * b =
    (timePath a b t).2 by simp only [timePath]; ring] at this

theorem monotone_fingerEnd {δ : ℝ} (hδ' : δ ≤ 1 / 6) : Monotone (fingerEnd δ) := fun a b hab =>
  add_le_add_right (mul_le_mul_of_nonneg_left (monotone_restProfile (by linarith))
    (by linarith [Real.pi_gt_three])) _

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {m : Fin n → ℕ} {i : Fin n}
  {y : Parallel m → ℝ} {ε r : ℝ}

namespace IsThin

variable (h : IsThin ε r i y) (hy : ArePlaces y) (T : Knot.Tube L) {θ₀ : ℝ}

/-- From the time `a` to the time `b` the finger, which may also shrink, **keeps what lies over**
the part `S` of the plane. -/
def Keeps (θ₀ : ℝ) (S : Set (ℝ × ℝ)) (a b : ℝ) : Prop :=
  ∀ {X Y : DrawnLink} {E : Knot.LinkCobordism X.link Y.link},
    (h.family hy T θ₀).IsPathCobordism (timePath a b) (L := ⟨_, X.link⟩) (M := ⟨_, Y.link⟩) E →
      IsKeptOver S E

variable (hlo : 7 / 8 ≤ 3 * lo) (hhi : hi < 2)
  (hend : fingerEnd (2 * ε * r) hi ≤ 2 * Real.pi - 2 * (2 * ε * r))
include hlo hhi hend

theorem isRegular_of_mem {s : ℝ} (hs : s ∈ Icc lo hi) : (h.family hy T θ₀).IsRegular (0, s) :=
  h.isRegular hy T (by linarith [hs.1]) (hs.2.trans_lt hhi)
    ((monotone_fingerEnd h.short hs.2).trans hend)

variable (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi) (hc : c ∈ Icc lo hi)
include ha hb

theorem isTransversal_timePath : (h.family hy T θ₀).IsTransversal (timePath a b) :=
  LevelFamily.isTransversal_of_isRegular (contDiff_timePath a b) (timePath_rest a b) fun t =>
    h.isRegular_of_mem hy T hlo hhi hend (timePath_mem ha hb t)

/-- **A piece of the growth** keeps what lies off a disc in which the end of the finger moves. -/
theorem keeps_of_still {θ₁ η : ℝ} {o : ℝ × ℝ} {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 ≤ ρ₀) (hρ : ρ₀ < ρ₁)
    (hdisc : ∀ θ x : ℝ, |θ - θ₁| ≤ η → |Real.arctan x| ≤ r →
      planeProj (T i (θ, (x : ℂ))) ∈ roundDisc o ρ₀)
    (hstill : ∀ s ∈ Icc lo hi, ∀ θ, (∀ k : ℤ, η < |θ - θ₁ - k * (2 * Real.pi)|) →
      fingerHeight ε r θ₀ (s, θ) = fingerHeight ε r θ₀ (lo, θ) ∨
        fingerHeight ε r θ₀ (s, θ) < 0 ∧ fingerHeight ε r θ₀ (lo, θ) < 0) :
    h.Keeps hy T θ₀ (roundDisc o ρ₁)ᶜ a b := by
  intro X Y E hE
  have hW := h.isTransversal_timePath hy T (θ₀ := θ₀) hlo hhi hend ha hb
  suffices hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, planeProj p ∉ roundDisc o ρ₀ →
      ((p, t) ∈ E.carrier ↔ p ∈ X.link.carrier) from
    isKeptOver_of_isOutsideEquiv hρ₀ hρ hrest (LevelFamily.exists_isOutsideEquiv_of_isRegular hW
      (fun t => h.isRegular_of_mem hy T hlo hhi hend (timePath_mem ha hb t)) hE hρ₀ hρ hrest)
  intro t ht p hp
  have hX := hE.isLevelLink_zero hW
  rw [timePath_zero] at hX
  have key : ∀ s ∈ Icc lo hi, ∀ s' ∈ Icc lo hi,
      p ∈ fingerSet T i y (fun θ => fingerHeight ε r θ₀ (s, θ)) →
        p ∈ fingerSet T i y fun θ => fingerHeight ε r θ₀ (s', θ) := fun s hs s' hs' =>
    mem_fingerSet_of_still (K := {p | planeProj p ∈ roundDisc o ρ₀}) h.pos.le
      ((h.isGrowth θ₀).le_sq s) (fun θ hθ => by
        rcases hstill s hs θ hθ with h1 | h1
        · rcases hstill s' hs' θ hθ with h2 | h2
          exacts [.inl (h1.trans h2.symm), .inr (h1.trans_lt h2.2)]
        · exact .inr h1.1) hdisc hp
  have h1 := timePath_mem ha hb t
  rw [hE.1, hX.1]
  refine Iff.trans ?_ (Iff.trans ⟨key _ h1 _ ha, key _ ha _ h1⟩ (h.mem_family_iff hy T).symm)
  exact h.mem_family_iff hy T

include hc in
/-- **Pieces of the growth one after the other.** -/
theorem Keeps.trans {S : Set (ℝ × ℝ)} (hk : h.Keeps hy T θ₀ S a b) (hk' : h.Keeps hy T θ₀ S b c)
    {Z : DrawnLink} (hZ : (h.family hy T θ₀).IsLevelLink (0, b) ⟨_, Z.link⟩) :
    h.Keeps hy T θ₀ S a c := by
  intro X Y E hE
  have hW := h.isTransversal_timePath hy T (θ₀ := θ₀) hlo hhi hend ha hb
  have hW' := h.isTransversal_timePath hy T (θ₀ := θ₀) hlo hhi hend hb hc
  have hW'' := h.isTransversal_timePath hy T (θ₀ := θ₀) hlo hhi hend ha hc
  have hX := hE.isLevelLink_zero hW''
  have hY := hE.isLevelLink_one hW''
  rw [timePath_zero] at hX
  rw [timePath_one] at hY
  obtain ⟨E₁, hE₁⟩ := LevelFamily.exists_pathCobordism hW (L := ⟨_, X.link⟩) (M := ⟨_, Z.link⟩)
    (by rwa [timePath_zero]) (by rwa [timePath_one])
  obtain ⟨E₂, hE₂⟩ := LevelFamily.exists_pathCobordism hW' (L := ⟨_, Z.link⟩) (M := ⟨_, Y.link⟩)
    (by rwa [timePath_zero]) (by rwa [timePath_one])
  have e : timePath a b 1 = timePath b c 0 := (timePath_one a b).trans (timePath_zero b c).symm
  have hj := hE₁.stack hE₂ hW hW' e
  have hmem : ∀ t, (pathJoin (timePath a b) (timePath b c) t).2 ∈ Icc lo hi ∧
      (pathJoin (timePath a b) (timePath b c) t).1 = 0 := fun t => by
    unfold pathJoin
    split_ifs
    exacts [⟨timePath_mem ha hb _, rfl⟩, ⟨timePath_mem hb hc _, rfl⟩]
  refine ((hk hE₁).stack (hk' hE₂)).of_isotopicB (LevelFamily.isotopicB_of_isRegular hW''
    (hW.join hW' e) ?_ ?_ (fun u hu t => ?_) hE hj)
  · simp [pathJoin, timePath_zero]
  · rw [pathJoin, if_neg (by norm_num), timePath_one, show (2 : ℝ) * 1 - 1 = 1 by norm_num,
      timePath_one]
  · obtain ⟨h1, h2⟩ := hmem t
    have h4 : (1 - u) • timePath a c t + u • pathJoin (timePath a b) (timePath b c) t =
        (0, (1 - u) * (timePath a c t).2 + u * (pathJoin (timePath a b) (timePath b c) t).2) :=
      Prod.ext (by simp [timePath, h2]) (by simp)
    rw [h4]
    exact h.isRegular_of_mem hy T hlo hhi hend
      (convex_Icc lo hi (timePath_mem ha hc t) h1 (sub_nonneg.2 hu.2) hu.1 (by ring))

end IsThin

end FoamCat.KirbyColour

end
