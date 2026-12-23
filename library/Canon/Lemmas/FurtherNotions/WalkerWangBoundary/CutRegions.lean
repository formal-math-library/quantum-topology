/-
The regions and the faces of the surface cut along any plaquette curves.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetJunctionSum

/-!
# Regions and faces of the cut surface

The chords divide each hexagon into one region more than there are chords, and the faces of the
cut surface are the rims and the two sides of each curve. For the curves of a cellulation of a
closed manifold this follows from the Euler relation; here it is shown for all plaquette curves,
so also for those of a manifold with boundary.

## Main results

* `FurtherNotions.WalkerWang.bijective_regionGap`: all regions.
* `FurtherNotions.WalkerWang.bijective_faceGap`: all faces.
-/

namespace FurtherNotions.WalkerWang

open CombinatorialMapB LatticeConjectures Equiv

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- On one side of a hexagon the places are ordered by their numbers. -/
theorem placeKey_lt {r d : D} {c : Bool} {m n : ℕ} (h : m < n) :
    placeKey Γ r d c m < placeKey Γ r d c n :=
  Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, h⟩)⟩)

/-- The gap before a point comes before the point, and the gap after it later. -/
theorem gapKey_lt (r : D) (x : Γ.SidePoint L.mid L.corner) :
    gapKey L r (gapBefore L x) < pointKey L r x ∧ pointKey L r x < gapKey L r (gapAfter L x) := by
  obtain ⟨d, c, t, i⟩ := x
  exact ⟨placeKey_lt (Nat.lt_succ_self _), placeKey_lt (Nat.lt_succ_self (2 * i + 1))⟩

/-- Each region of a hexagon is that of its first gap or follows an inner end. -/
theorem exists_regionGap (r : D) (t : Bool) (base : V → Bool → L.Gap)
    (hbase : base (Γ.vert r) t = ⟨r, false, t, 0⟩) (g : L.Gap) (hg : Γ.vert g.1 = Γ.vert r)
    (ht : g.2.2.1 = t) : ∃ k, (cutTurn L).SameCycle (regionGap L base k) g := by
  have hΓ := L.trivalent
  induction h : gapKey L r g using WellFoundedLT.induction generalizing g with
  | ind n ih =>
    subst h
    have step : ∀ g', gapNext L g' = g → gapKey L r g' < gapKey L r g →
        ∃ k, (cutTurn L).SameCycle (regionGap L base k) g := by
      rintro g' rfl hlt
      obtain ⟨k, hk⟩ := ih _ hlt g' ((vert_gapNext L g').symm.trans hg)
        ((sheet_gapNext L g').symm.trans ht) rfl
      exact ⟨k, hk.trans (sameCycle_gapNext L g')⟩
    rcases eq_gapAfter_or_zero L g with ⟨x, rfl⟩ | h0
    · by_cases hx : IsInnerEnd L base x
      · exact ⟨Sum.inr ⟨x, hx⟩, Perm.SameCycle.refl _ _⟩
      · refine step (gapBefore L (L.chord x)) (by rw [gapNext_gapBefore, L.chord_chord]) ?_
        have hv : Γ.vert x.1 = Γ.vert r := hg
        have hs : x.2.2.1 = t := ht
        unfold IsInnerEnd at hx
        rw [not_not, hv, hs, hbase, isInside_iff_cyclic L r x _ hv hv.symm hs.symm] at hx
        have h1 := (gapKey_lt L r x).2
        have h2 := (gapKey_lt L r (L.chord x)).1
        refine (h2.trans ?_).trans h1
        have h3 : ∀ k : ℕ ×ₗ (Bool ×ₗ ℕ), ¬ k < gapKey L r ⟨r, false, t, 0⟩ := by
          intro k
          rw [gapKey, placeKey, if_pos rfl, ← toLex_ofLex k, Prod.Lex.toLex_lt_toLex,
            ← toLex_ofLex (ofLex k).2, Prod.Lex.toLex_lt_toLex]
          simp
        unfold CyclicOrdered SBtw.sbtw LT.toSBtw at hx
        dsimp only at hx
        rcases hx with h | h | h
        · exact absurd h.1 (h3 _)
        · exact h.2
        · exact absurd h.2 (h3 _)
    · obtain ⟨d, c, s, i⟩ := g
      dsimp only at h0 hg ht
      subst ht
      obtain rfl : i = 0 := by simpa using h0
      have h1 := hΓ.rot_ne r
      have h2 := hΓ.rot_rot_ne r
      have h3 := hΓ.rot_rot_ne_rot r
      cases c
      · by_cases hd : d = r
        · subst hd
          exact ⟨Sum.inl (Γ.vert d, s), by rw [regionGap, Sum.elim_inl, hbase]⟩
        · refine step (lastOfPrevSide L d false s) ?_ ?_
          · rw [lastOfPrevSide, gapNext_last]
            exact gap_ext L (Γ.rot.apply_symm_apply d) rfl
          · rcases hΓ.eq_or_eq_or_eq_of_vert_eq hg with e | e | e <;> subst e
            · exact absurd rfl hd
            · refine Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)
              simp [lastOfPrevSide, h1]
            · refine Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)
              simp [lastOfPrevSide, h1, h2, Ne.symm h3]
      · refine step (lastOfPrevSide L d true s) (gapNext_last L d false s) ?_
        exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.2
          (Or.inl (by simp [lastOfPrevSide]))⟩)

/-- All regions are found, whatever gaps are chosen. -/
theorem bijective_regionGap [Finite V] (base : V → Bool → L.Gap)
    (hbase : ∀ v t, Γ.vert (base v t).1 = v ∧ (base v t).2.2.1 = t) :
    Function.Bijective fun k =>
      Quotient.mk (Perm.SameCycle.setoid (cutTurn L)) (regionGap L base k) := by
  have hr := Function.surjInv_eq Γ.vert_surjective
  let base₀ : V → Bool → L.Gap := fun v t => ⟨Function.surjInv Γ.vert_surjective v, false, t, 0⟩
  have hbase₀ : ∀ v t, Γ.vert (base₀ v t).1 = v ∧ (base₀ v t).2.2.1 = t := fun v t => ⟨hr v, rfl⟩
  have h₀ : Function.Bijective fun k =>
      Quotient.mk (Perm.SameCycle.setoid (cutTurn L)) (regionGap L base₀ k) := by
    refine ⟨regionGap_injective L base₀ hbase₀, fun q => ?_⟩
    induction q using Quotient.inductionOn with
    | h g =>
      obtain ⟨k, hk⟩ := exists_regionGap L (Function.surjInv Γ.vert_surjective (Γ.vert g.1))
        g.2.2.1 base₀ (by rw [hr]) g (hr _).symm rfl
      exact ⟨k, Quotient.sound hk⟩
  refine (Nat.bijective_iff_injective_and_card _).2 ⟨regionGap_injective L base hbase, ?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ h₀), Nat.card_sum, Nat.card_sum]
  have h1 := two_mul_card_innerEnd L base hbase
  have h2 := two_mul_card_innerEnd L base₀ hbase₀
  omega

/-- The gaps along one side of a curve are on one face. -/
theorem sameCycle_sideGap (x : Γ.SidePoint L.mid L.corner) :
    (cutTurn L * joinGapPerm L).SameCycle (faceGap L (Sum.inr (sideFace L x))) (sideGap L x) := by
  have step : ∀ y, (cutTurn L * joinGapPerm L).SameCycle (sideGap L y)
      (sideGap L (L.chord (joinPoint y))) := fun y => ⟨1, cutTurn_join_sideGap L y⟩
  have key : ∀ p n, (cutTurn L * joinGapPerm L).SameCycle (sideGap L (L.start p))
      (sideGap L ((joinPoint ∘ L.chord)^[n] (L.start p))) ∧
      (cutTurn L * joinGapPerm L).SameCycle (sideGap L (L.chord (L.start p)))
        (sideGap L (L.chord ((joinPoint ∘ L.chord)^[n] (L.start p)))) := by
    intro p n
    induction n with
    | zero => exact ⟨Perm.SameCycle.refl _ _, Perm.SameCycle.refl _ _⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.comp_apply]
      refine ⟨ih.1.trans ?_, ih.2.trans (step _)⟩
      have h := step (joinPoint (L.chord ((joinPoint ∘ L.chord)^[n] (L.start p))))
      rw [joinPoint_joinPoint, L.chord_chord] at h
      exact h.symm
  rcases Modular.entersAt_pointCurve x with h | h
  · rw [Modular.sideFace_of_entersAt L h]
    obtain ⟨n, hn⟩ := h
    have := (key (Modular.pointCurve L x) n).1
    rw [hn] at this
    exact this
  · have hs := Modular.sideFace_of_entersAt L h
    have hx := Modular.sideFace_chord_entry L ⟨L.chord x, by rw [hs]⟩
    rw [L.chord_chord, hs] at hx
    rw [hx]
    obtain ⟨n, hn⟩ := h
    have := (key (Modular.pointCurve L x) n).2
    rw [hn, L.chord_chord] at this
    exact this

/-- The gaps round the end of a middle are on one face. -/
theorem sameCycle_rimGap (k : D × Bool × Bool) :
    (cutTurn L * joinGapPerm L).SameCycle (faceGap L (Sum.inl (rimDart Γ k))) (rimGap L k) := by
  have step : ∀ k, (cutTurn L * joinGapPerm L).SameCycle (rimGap L k)
      (rimGap L (rimStep (Γ := Γ) k)) := fun k => ⟨1, cutTurn_join_rimGap L k⟩
  have h1 := fun d => step (d, false, true)
  have h2 := fun d => (h1 d).trans (step _)
  have h3 := fun d => (h2 d).trans (step _)
  simp only [rimStep, Equiv.apply_symm_apply, Γ.flip_flip] at h1 h2 h3
  obtain ⟨d, _ | _, _ | _⟩ := k
  · have := h2 (Γ.flip d)
    rwa [Γ.flip_flip] at this
  · exact Perm.SameCycle.refl _ _
  · exact h3 d
  · have := h1 (Γ.flip (Γ.rot d))
    rwa [Γ.flip_flip, Γ.rot.symm_apply_apply] at this

/-- Every gap is on the face of its chosen gap. -/
theorem sameCycle_faceGap (g : L.Gap) :
    (cutTurn L * joinGapPerm L).SameCycle (faceGap L (cutFace L g)) g := by
  obtain ⟨(x | k), rfl⟩ := (gapEquiv L).surjective g
  · change (cutTurn L * joinGapPerm L).SameCycle (faceGap L (cutFace L (sideGap L x)))
      (sideGap L x)
    rw [cutFace_sideGap]
    exact sameCycle_sideGap L x
  · change (cutTurn L * joinGapPerm L).SameCycle (faceGap L (cutFace L (rimGap L k)))
      (rimGap L k)
    rw [cutFace_rimGap]
    exact sameCycle_rimGap L k

/-- All faces are found. -/
theorem bijective_faceGap :
    Function.Bijective fun k =>
      Quotient.mk (Perm.SameCycle.setoid (cutTurn L * joinGapPerm L)) (faceGap L k) := by
  refine ⟨fun a b h => ?_, fun q => ?_⟩
  · rw [← cutFace_faceGap L a, ← cutFace_faceGap L b]
    exact apply_eq_of_sameCycle (fun g => cutFace_cutTurn_join L g) (Quotient.exact h)
  · induction q using Quotient.inductionOn with
    | h g => exact ⟨cutFace L g, Quotient.sound (sameCycle_faceGap L g)⟩

end FurtherNotions.WalkerWang
