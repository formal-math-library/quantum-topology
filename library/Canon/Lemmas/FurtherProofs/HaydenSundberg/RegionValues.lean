/-
The values of the vertical lines over the regions of a link diagram.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.SameDarts
import Canon.Lemmas.FurtherProofs.HaydenSundberg.CrossingHeights
import Canon.Lemmas.FurtherProofs.HaydenSundberg.VerticalPotentials

/-!
# The values of the regions of a link diagram

Let a set of space and time be, at one time, a link with a connected diagram.  Off the set a
cocycle gives a value to every vertical line that misses the link.  These values are constant on
the regions of the diagram, and the four values at a crossing satisfy the relation of the group of
the link.

## Main definitions and results

* `FurtherProofs.HaydenSundberg.HasSectorValue`: the value of a sector at a crossing.
* `FurtherProofs.HaydenSundberg.exists_regionValue`
-/

open Set Filter Topology ComplexCurve Diagram Knot VanKampen

noncomputable section

namespace FurtherProofs.HaydenSundberg

variable {X : Σ P : PD, P.Orientation} {F : Frame X}
  {A : X.1.toRaw.ComplexDrawing X.2.toRaw F.n}

/-- When the code has no free loop, every component carries a dart. -/
theorem exists_comp_eq (F : Frame X) (h : X.1.loops = 0) (i : Fin F.n) : ∃ d, F.comp d = i := by
  by_contra! hi
  refine (h ▸ F.loop.symm ⟨i, fun θ hθ => ?_⟩ : Fin 0).elim0
  obtain ⟨c, -, hc⟩ := F.isMarking.2.2.2.2.1.surjOn hθ
  rcases F.diagram.sameParam_or_sameParam (F.isMarking.2.1 c).1 hc.symm (F.isMarking.2.1 c).2 with
    h1 | h1
  · exact hi _ h1.1.symm
  · exact hi _ h1.1.symm

variable {T : Set (ℂ × ℝ × ℝ)} {H : Type} [Group H]
  {Φ : ∀ a b : ℂ × ℝ × ℝ, Path a b → H} {φ ψ : ℂ × ℝ × ℝ → H}

variable (A T φ ψ) in
/-- The vertical lines over the sector from a dart to the next one miss the set, and have a given
value. -/
def HasSectorValue (t : ℝ) (e : X.1.toRaw.Dart) (v : H) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → ∀ᶠ ε : ℝ in 𝓝[>] 0,
    (A.point e + ε * (a * A.dir e + b * A.dir (X.1.toRaw.rot e)), t) ∈ freeLines T ∧
      lineValue φ ψ (A.point e + ε * (a * A.dir e + b * A.dir (X.1.toRaw.rot e)), t) = v

/-- **The values of the regions of a link diagram.** -/
theorem exists_regionValue (hcomp : A.comp = F.comp) (hpar : A.par = F.par)
    (hP : X.1.toRaw.IsPieceMap fun _ => ()) [Nonempty X.1.toRaw.Crossing] (h0 : X.1.loops = 0)
    {t : ℝ} (hT : ∀ z h, (z, h, t) ∈ T ↔ ∃ i s, A.curve i s = z ∧ F.link i s 2 = h)
    (hΦ : IsCocycleOn Tᶜ Φ) (hφ : IsPotentialMod Φ ⊥ (freeAbove T) φ)
    (hψ : IsPotentialMod Φ ⊥ (freeBelow T) ψ) :
    ∃ g : X.1.toRaw.Dart → H, (∀ d, g (X.1.toRaw.rot (X.1.toRaw.edge d)) = g d) ∧
      (∀ e, HasSectorValue A T φ ψ t e (g (X.1.toRaw.rot e))) ∧
      (∀ z, (z, t) ∈ freeLines T → ∃ d, lineValue φ ψ (z, t) = g d) ∧
      ∀ c, X.1.oddOver c = true → g (c, 1) * (g (c, 2))⁻¹ = g (c, 0) * (g (c, 3))⁻¹ := by
  have hfree : ∀ z, (z, t) ∈ freeLines T ↔ z ∈ A.supportᶜ := fun z =>
    ⟨fun h ⟨i, s, his⟩ => h _ ((hT _ _).2 ⟨i, s, his, rfl⟩),
      fun h k hk => h (by
        obtain ⟨i, s, his, -⟩ := (hT _ _).1 hk
        exact ⟨i, s, his⟩)⟩
  obtain ⟨g, hg, hsec, hall⟩ := exists_dartValue (A := A) hP
    (fun i => by rw [hcomp]; exact exists_comp_eq F h0 i) (G := fun z => lineValue φ ψ (z, t))
    fun x y hxy => lineValue_eq_of_joinedIn hφ hψ
      ((hxy.map (f := fun z => (z, t)) (by fun_prop)).mono (by
        rintro _ ⟨z, hz, rfl⟩
        exact (hfree z).2 hz))
  refine ⟨g, hg, fun e a b ha hb => (hsec e a b ha hb).mono fun ε h => ⟨(hfree _).2 h.1, h.2⟩,
    fun z hz => hall z ((hfree z).1 hz), fun c ho => ?_⟩
  obtain ⟨h, hh⟩ := exists_height_of_crossing hcomp hpar ho
  set x := A.point (c, 0)
  set u := A.dir (c, 0)
  set v := A.dir (c, 1)
  have hp : ∀ i, A.point (c, i) = x := A.point_eq c
  have hu : A.dir (c, 2) = -u := A.dir_opp (c, 0)
  have hv : A.dir (c, 3) = -v := A.dir_opp (c, 1)
  have hs : ∀ i, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      lineValue φ ψ (x + ε * (A.dir (c, i) + A.dir (c, i + 1)), t) = g (c, i + 1) := fun i => by
    have h1 := (hsec (c, i) 1 1 one_pos one_pos).mono fun ε h => h.2
    simp only [Complex.ofReal_one, one_mul, hp] at h1
    exact h1
  obtain ⟨ε, hε, e0, e1, e2, e3⟩ :=
    (hh.and ((hs 0).and ((hs 1).and ((hs 2).and (hs 3))))).exists
  have hI : ∀ a : ℝ, (a = 1 ∨ a = -1) → a ∈ Icc (-1 : ℝ) 1 := by
    rintro _ (rfl | rfl) <;> norm_num
  have key := lineValue_relation (x := x) (u := ε * u) (v := ε * v) (h := h) (t := t) hΦ hφ hψ
    (fun a ha b hb hm => by
      obtain ⟨i, s, his, hz⟩ := (hT _ _).1 hm
      exact (hε a ha b hb i s his).1 hz)
    (fun a ha b hb k hk hm => by
      obtain ⟨i, s, his, hz⟩ := (hT _ _).1 hm
      exact ((hε a (hI a ha) b hb i s his).2.1 ha).not_ge (hz ▸ hk))
    (fun a ha b hb k hk hm => by
      obtain ⟨i, s, his, hz⟩ := (hT _ _).1 hm
      exact ((hε a ha b (hI b hb) i s his).2.2 hb).not_ge (hz ▸ hk))
  have f0 : x + ε * u + ε * v = x + ε * (A.dir (c, 0) + A.dir (c, 0 + 1)) := by
    show _ = x + ε * (u + v)
    ring
  have f1 : x - ε * u + ε * v = x + ε * (A.dir (c, 1) + A.dir (c, 1 + 1)) := by
    show _ = x + ε * (v + A.dir (c, 2))
    rw [hu]
    ring
  have f2 : x - ε * u - ε * v = x + ε * (A.dir (c, 2) + A.dir (c, 2 + 1)) := by
    show _ = x + ε * (A.dir (c, 2) + A.dir (c, 3))
    rw [hu, hv]
    ring
  have f3 : x + ε * u - ε * v = x + ε * (A.dir (c, 3) + A.dir (c, 3 + 1)) := by
    show _ = x + ε * (A.dir (c, 3) + u)
    rw [hv]
    ring
  rw [f0, f1, f2, f3, e0, e1, e2, e3] at key
  exact key

end FurtherProofs.HaydenSundberg

end
