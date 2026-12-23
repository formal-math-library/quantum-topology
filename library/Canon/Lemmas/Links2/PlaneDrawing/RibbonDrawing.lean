/-
The drawing of a ribbon graph, with its coupons as vertices.
-/
import Canon.Lemmas.Links2.PlaneDrawing.Features
import Canon.Lemmas.RibbonGraph.CommonLegs

/-!
# Drawings of ribbon graphs

A coloured ribbon graph in the cube is drawn in the plane by forgetting the first coordinate, so
that the last coordinate is the height.  Its coupons are the vertices of the drawing.

## Main results

* `Published2.RibbonDrawing.isMorse_iff`: if every coupon is seen from one side, the drawing is a
  Morse drawing when the core curves of the ribbons alone form one and the coupons have heights and
  places of their own.
-/

open CategoryTheory Set RibbonGraphB RibbonGraphB.Diagram Published2.PlaneDrawing
open scoped ContDiff

namespace Published2.RibbonDrawing

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}
  (D : Diagram A B)

/-- The ribbons that are annuli. -/
def annuli : Set (Fin D.graph.ribbons) := {r | D.graph.annular r = true}

/-- The ends of ribbons that are attached to the coupon `c`. -/
def ends (c : Fin D.graph.coupons) : Set (Fin D.graph.ribbons × ℝ) :=
  {a | ∃ top, ∃ b ∈ D.graph.legs c top, a = (b.1, level b.2)}

/-- The core curves of the ribbons in the drawing. -/
abbrev strand (r : Fin D.graph.ribbons) (s : ℝ) : ℝ × ℝ := (D.strand r s).2

/-- The coupons in the drawing. -/
def coupon (c : Fin D.graph.coupons) : Set (ℝ × ℝ) := (fun q => (D.plaque c q).2) '' unitSquare

variable {D}

theorem contDiff_strand (r : Fin D.graph.ribbons) : ContDiff ℝ ∞ (strand D r) :=
  contDiff_snd.comp (D.strand_contDiff r)

theorem periodic_strand {r : Fin D.graph.ribbons} (hr : r ∈ annuli D) :
    Function.Periodic (strand D r) 1 := fun s =>
  congrArg Prod.snd ((D.annular_periodic r hr).1 s)

theorem isConnected_coupon (c : Fin D.graph.coupons) : IsConnected (coupon D c) :=
  (((convex_Icc 0 1).prod (convex_Icc 0 1)).isConnected
    ⟨0, mem_prod.2 (by norm_num)⟩).image _
    (continuous_snd.comp (D.plaque_contDiff c).continuous).continuousOn

theorem of_mem_ends {c : Fin D.graph.coupons} {a : Fin D.graph.ribbons × ℝ} (ha : a ∈ ends D c) :
    a.1 ∉ annuli D ∧ (a.2 = 0 ∨ a.2 = 1) := by
  obtain ⟨top, ⟨r, e⟩, hb, rfl⟩ := ha
  exact ⟨fun h => D.graph.annular_not_leg r e c top h hb, by cases e <;> simp [level]⟩

/-- The attached ends of the ribbons are the points of the ribbons on the coupons. -/
theorem mem_ends_iff {c : Fin D.graph.coupons} {r : Fin D.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (r, s) ∈ ends D c ↔ D.strand r s ∈ D.plaque c '' unitSquare := by
  constructor
  · rintro ⟨top, ⟨r, e⟩, hb, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain ⟨x, hx, h, -⟩ := D.exists_isLegAt hb
    exact ⟨_, mem_unitSquare_level hx top, h.symm⟩
  · rintro ⟨q, hq, h⟩
    obtain ⟨e, top, hb, rfl, -⟩ := D.strand_plaque r c s q hs hq h.symm
    exact ⟨top, _, hb, rfl⟩

/-- Distinct points of the core curves are distinct in space. -/
theorem eq_of_strand_eq {a b : Fin D.graph.ribbons × ℝ} (ha : a.2 ∈ times (annuli D) a.1)
    (hb : b.2 ∈ times (annuli D) b.1) (h : D.strand a.1 a.2 = D.strand b.1 b.2) : a = b := by
  obtain ⟨h1, h2 | ⟨h2, h3⟩⟩ := D.strand_injective _ _ _ _ ha.1 hb.1 h
  · exact Prod.ext h1 h2
  · obtain ⟨⟨ha0, ha1⟩, ha2⟩ := ha
    obtain ⟨⟨hb0, hb1⟩, hb2⟩ := hb
    have := lt_of_le_of_ne ha1 (ha2 h2)
    have := lt_of_le_of_ne hb1 (hb2 (h1 ▸ h2))
    exact absurd h3 (abs_lt.2 ⟨by linarith, by linarith⟩).ne

/-- **Ribbon graphs with a Morse drawing.**  If every coupon of the ribbon graph `D` is seen from
one side, `D` is drawn as a Morse drawing with the coupons as vertices exactly when the core curves
of the ribbons are drawn in general position, no coupon has a height in common with an extremum, a
crossing or another coupon, and the ribbons pass no coupon in front of it or behind it. -/
theorem isMorse_iff (hD : ∀ c, InjOn (fun q => (D.plaque c q).2) unitSquare) :
    IsMorse (annuli D) (ends D) (strand D) (coupon D) ↔
      IsGeneric (times (annuli D)) (strand D) (Empty.elim : Empty → Set (ℝ × ℝ)) ∧
      (∀ a : Fin D.graph.ribbons × ℝ, a.2 ∈ times (annuli D) a.1 →
        (deriv (strand D a.1) a.2).2 = 0 ∨
          (∃ b, IsDoublePoint (times (annuli D)) (strand D) a b) →
        ∀ c, ∀ p ∈ coupon D c, (strand D a.1 a.2).2 ≠ p.2) ∧
      (∀ c c', ∀ p ∈ coupon D c, ∀ q ∈ coupon D c', p.2 = q.2 → c = c') ∧
      ∀ r c, ∀ s ∈ times (annuli D) r, strand D r s ∈ coupon D c →
        D.strand r s ∈ D.plaque c '' unitSquare := by
  constructor
  · rintro ⟨-, -, -, h0, h⟩
    have h0 : ∀ r c, ∀ s ∈ times (annuli D) r, strand D r s ∈ coupon D c →
        D.strand r s ∈ D.plaque c '' unitSquare := fun r c s hs hc =>
      (mem_ends_iff hs.1).1 ((h0 r s hs c).1 hc)
    have hoff {a b : Fin D.graph.ribbons × ℝ}
        (hab : IsDoublePoint (times (annuli D)) (strand D) a b) (c) :
        strand D a.1 a.2 ∉ coupon D c := by
      intro hc
      obtain ⟨q, hq, h1⟩ := h0 _ _ _ hab.1 hc
      obtain ⟨q', hq', h2⟩ := h0 _ _ _ hab.2.1 (hab.2.2.2 ▸ hc)
      have h3 : q = q' := hD c hq hq' (by
        simp only [h1, h2]
        exact hab.2.2.2)
      exact hab.2.2.1 (eq_of_strand_eq hab.1 hab.2.1 (by rw [← h1, ← h2, h3]))
    refine ⟨.of_heights h.contDiffAt h.immersed h.nondegenerate
      (fun a b hab _ => h.transverse a b hab (hoff hab)) (fun a b => h.eq_of_critical)
      (fun a b b' ha ha0 hb _ => h.critical_ne_double ha ha0 hb (hoff hb))
      (fun a a' b b' ha _ hb _ => h.pair_eq_pair ha (hoff ha) hb (hoff hb)) (fun j => j.elim)
      (fun _ _ _ j => j.elim) fun _ _ _ _ j => j.elim, ?_, fun _ _ _ hp _ => h.eq_of_vertex hp, h0⟩
    rintro a ha (h1 | ⟨b, h1⟩) c p hp
    · exact h.critical_ne_vertex ha h1 hp
    · exact h.double_ne_vertex h1 (hoff h1) hp
  · rintro ⟨h, h1, h2, h3⟩
    refine ⟨fun _ => periodic_strand, fun c _ => of_mem_ends, isConnected_coupon, fun r s hs c =>
      ⟨fun hc => (mem_ends_iff hs.1).2 (h3 r c s hs hc), fun hc => ?_⟩,
      .of_heights h.contDiffAt h.immersed h.nondegenerate
        (fun a b hab _ => h.transverse a b hab fun j => j.elim) (fun a b => h.eq_of_critical)
        (fun a b b' ha ha0 hb _ => h.critical_ne_double ha ha0 hb fun j => j.elim)
        (fun a a' b b' ha _ hb _ => h.pair_eq_pair ha (fun j => j.elim) hb fun j => j.elim) h2
        (fun a ha ha0 => h1 a ha (.inl ha0)) fun a b hab _ => h1 a hab.1 (.inr ⟨b, hab⟩)⟩
    obtain ⟨q, hq, hc⟩ := (mem_ends_iff hs.1).1 hc
    exact ⟨q, hq, congrArg Prod.snd hc⟩

end Published2.RibbonDrawing
