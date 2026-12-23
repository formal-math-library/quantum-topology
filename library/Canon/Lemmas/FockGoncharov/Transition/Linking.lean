/-
The sides of a second triangulation do not cross in the developing disc.
-/
import Canon.Lemmas.FockGoncharov.Transition.Develop
import Mathlib.Topology.Order.ExtendFrom

/-!
# Sides do not link

The developing map takes the sides of a second triangulation to arcs of the disc between the
points of the flags at their ends.  Two arcs that meet come from one side, so no two sides have
ends that separate each other on the circle.

## Main statements

* `FockGoncharov.not_linked`: the ends of two sides do not separate each other.
-/

open Surface Filter Topology Set
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {F E : Type}
  {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E} {σ : E → F × Fin 3} {q₀ : F × Fin 3}
  {mate : F × Fin 3 → F × Fin 3} (hmate : ∀ q, T.IsMate q (mate q))
  {L : FramedLocalSystem ℝ 2 P} {G : F → Fin 3 → Flag ℝ 2} [T2Space M]
  (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i))
  {F' E' : Type} {T' : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F' E'}
  {G' : F' → Fin 3 → Flag ℝ 2} (hG' : ∀ f i, IsCornerFlag T' L f i triangleCentre (G' f i))

/-- The point of the side `a` at the parameter `t`. -/
def sidePt (a : Fin 3) (t : ℝ) : idealTriangle :=
  if h : 0 < t ∧ t < 1 then ⟨sideAt a t, sideAt_mem a h.1 h.2⟩ else triangleMid a

theorem sidePt_apply_add_two (a : Fin 3) (t : ℝ) : (sidePt a t : Fin 3 → ℝ) (a + 2) = 0 := by
  unfold sidePt
  split_ifs
  · exact sideAt_add_two a t
  · exact sideAt_add_two a (1 / 2)

theorem sidePt_tendsto (a : Fin 3) : ContinuousOn (sidePt a) (Ioo 0 1) ∧
    Tendsto (sidePt a) (𝓝[>] 0) (comap Subtype.val (𝓝 (Pi.single a 1 : Fin 3 → ℝ))) ∧
    Tendsto (sidePt a) (𝓝[<] 1) (comap Subtype.val (𝓝 (Pi.single (a + 1) 1 : Fin 3 → ℝ))) := by
  have hcont : Continuous fun t : ℝ => sideAt a t :=
    continuous_pi fun i => by unfold sideAt; split_ifs <;> fun_prop
  have hval : ∀ t ∈ Ioo (0 : ℝ) 1, (sidePt a t : Fin 3 → ℝ) = sideAt a t := fun t ht => by
    simp [sidePt, ht.1, ht.2]
  refine ⟨?_, tendsto_comap_iff.2 ?_, tendsto_comap_iff.2 ?_⟩
  · rw [IsInducing.subtypeVal.continuousOn_iff]
    exact hcont.continuousOn.congr hval
  · refine Tendsto.congr' (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos)
      fun t ht => (hval t ht).symm) ?_
    have h0 : sideAt a (0 : ℝ) = Pi.single a 1 := fin3_ext_cyclic a (by simp)
      (by simp) (by simp)
    exact h0 ▸ (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · refine Tendsto.congr' (Filter.mem_of_superset (Ioo_mem_nhdsLT one_pos)
      fun t ht => (hval t ht).symm) ?_
    have h0 : sideAt a (1 : ℝ) = Pi.single (a + 1) 1 := fin3_ext_cyclic a
      (by simp) (by simp) (by simp)
    exact h0 ▸ (hcont.tendsto 1).mono_left nhdsWithin_le_nhds

include hG hG' in
/-- The arc of a side in the disc. -/
theorem exists_side_arc [CompactSpace M] (hc : HasConvexPolygons L G σ q₀ hmate) {f : F'}
    {y : idealTriangle} (c : Path.Homotopic.Quotient (T.sideMid q₀) (T'.faceMap f y)) (a : Fin 3) :
    ∃ p : ℝ → ℝ × ℝ, ContinuousOn p (Icc 0 1) ∧
      p 0 = flagPoint (coverFlag L G' f y c a) ∧
      p 1 = flagPoint (coverFlag L G' f y c (a + 1)) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, (p t).1 ^ 2 + (p t).2 ^ 2 < 1 ∧
        ∃ (g : F) (x : idealTriangle) (h : T.faceMap g x = T'.faceMap f (sidePt a t)),
          p t = developPoint L G g x ((c.trans (T'.faceClass f y (sidePt a t))).cast rfl h) := by
  obtain ⟨Ψ, hΨc, hΨ, hΨl⟩ := exists_develop_path (T := T) hG hG' c
  obtain ⟨h1, h2, h3⟩ := sidePt_tendsto a
  refine ⟨extendFrom (Ioo 0 1) (Ψ ∘ sidePt a), ?_, ?_, ?_, fun t ht => ?_⟩
  · exact continuousOn_Icc_extendFrom_Ioo (hΨc.comp_continuousOn h1) ((hΨl a).comp h2)
      ((hΨl (a + 1)).comp h3)
  · exact eq_lim_at_left_extendFrom_Ioo zero_lt_one ((hΨl a).comp h2)
  · exact eq_lim_at_right_extendFrom_Ioo zero_lt_one ((hΨl (a + 1)).comp h3)
  have hval : extendFrom (Ioo 0 1) (Ψ ∘ sidePt a) t = Ψ (sidePt a t) :=
    extendFrom_eq (subset_closure ht) ((hΨc.comp_continuousOn h1) t ht)
  obtain ⟨g, x, hx⟩ := T.exists_faceMap_eq (T'.faceMap f (sidePt a t))
  rw [hval, hΨ _ g x hx]
  exact ⟨sq_add_sq_developPoint_lt hmate hG hc g x _, g, x, hx, rfl⟩

include hG hG' in
/-- **The ends of two sides do not separate each other.** -/
theorem not_linked [CompactSpace M] (hc : HasConvexPolygons L G σ q₀ hmate) {f g : F'}
    {y y' : idealTriangle} (c : Path.Homotopic.Quotient (T.sideMid q₀) (T'.faceMap f y))
    (d : Path.Homotopic.Quotient (T.sideMid q₀) (T'.faceMap g y')) (a b : Fin 3) :
    0 ≤ orient (flagPoint (coverFlag L G' f y c a))
        (flagPoint (coverFlag L G' f y c (a + 1))) (flagPoint (coverFlag L G' g y' d b)) *
      orient (flagPoint (coverFlag L G' f y c a))
        (flagPoint (coverFlag L G' f y c (a + 1)))
        (flagPoint (coverFlag L G' g y' d (b + 1))) := by
  by_contra hneg
  obtain ⟨p, hp, p0, p1, hpi⟩ := exists_side_arc hmate hG hG' hc c a
  obtain ⟨q, hq, q0, q1, hqi⟩ := exists_side_arc hmate hG hG' hc d b
  rw [← p0, ← p1, ← q0, ← q1, not_le] at hneg
  obtain ⟨s, hs, t, ht, e⟩ := exists_eq_of_linked hp hq (fun t ht => (hpi t ht).1)
    (fun t ht => (hqi t ht).1) (p0 ▸ sq_add_sq_flagPoint _) (p1 ▸ sq_add_sq_flagPoint _)
    (q0 ▸ sq_add_sq_flagPoint _) (q1 ▸ sq_add_sq_flagPoint _) hneg
  obtain ⟨-, f₁, x₁, h₁, e₁⟩ := hpi s hs
  obtain ⟨-, f₂, x₂, h₂, e₂⟩ := hqi t ht
  set u := sidePt a s
  set w := sidePt b t
  have hsig : (⟨T'.faceMap f u, c.trans (T'.faceClass f y u)⟩ :
      Σ z : ↥((P : Set M)ᶜ), Path.Homotopic.Quotient (T.sideMid q₀) z) =
        ⟨T'.faceMap g w, d.trans (T'.faceClass g y' w)⟩ :=
    (sigma_cast _ h₁).symm.trans
      ((developPoint_inj hmate hG hc (e₁.symm.trans (e.trans e₂))).trans (sigma_cast _ h₂))
  have hz : T'.faceMap f u = T'.faceMap g w := congrArg Sigma.fst hsig
  have hcl : c.trans (T'.faceClass f y u) = (d.trans (T'.faceClass g y' w)).cast rfl hz := by
    have gen : ∀ (z z' : ↥((P : Set M)ᶜ)) (A : Path.Homotopic.Quotient (T.sideMid q₀) z)
        (B : Path.Homotopic.Quotient (T.sideMid q₀) z'),
        (⟨z, A⟩ : Σ z : ↥((P : Set M)ᶜ), Path.Homotopic.Quotient (T.sideMid q₀) z) = ⟨z', B⟩ →
          ∀ hz : z = z', A = B.cast rfl hz := by
      intro z z' A B h hz
      cases h
      simp
    exact gen _ _ _ _ hsig hz
  have hu : (u : Fin 3 → ℝ) (a + 2) = 0 := sidePt_apply_add_two a s
  have hw : (w : Fin 3 → ℝ) (b + 2) = 0 := sidePt_apply_add_two b t
  clear_value u w
  have hflags : (coverFlag L G' f y c a = coverFlag L G' g y' d b ∧
      coverFlag L G' f y c (a + 1) = coverFlag L G' g y' d (b + 1)) ∨
      (coverFlag L G' f y c a = coverFlag L G' g y' d (b + 1) ∧
        coverFlag L G' f y c (a + 1) = coverFlag L G' g y' d b) := by
    simp only [← coverFlag_move f y u c, ← coverFlag_move g y' w d, hcl]
    rcases T'.faceMap_eq_faceMap_iff.1 hz with ⟨hfg, huw⟩ | ⟨k, l, hne, hside, hk, hl, -, -⟩
    · left
      subst hfg
      have huw' : (u : Fin 3 → ℝ) = w := congrArg Subtype.val huw
      obtain rfl : a = b := side_unique u.2 hu (by rw [huw']; exact hw)
      subst huw
      simp
    · right
      obtain rfl := side_unique u.2 hk hu
      obtain rfl := side_unique w.2 hl hw
      have h := coverFlag_glue hG' ⟨hne, hside⟩ hk hl hz rfl (d.trans (T'.faceClass g y' w))
      simpa using h
  rw [p0, p1, q0, q1] at hneg
  rcases hflags with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rw [ha, (orient_self _ _).1] at hneg <;>
    simp at hneg

end FockGoncharov
