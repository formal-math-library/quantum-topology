/-
The map of a slid system of circles with fixed lines.
-/
import Canon.Bridge.Proofs.Sutured.Nice.BandSum.Regions
import Canon.Bridge.Proofs.Sutured.Nice.BandSum.Renumber
import Canon.Bridge.Proofs.Sutured.Nice.BandSum.Site
import Canon.Bridge.Proofs.Sutured.Nice.Band
import Canon.Bridge.Proofs.Sutured.Nice.LinePoke

/-!
# Slides of maps with fixed lines

A renaming of the darts carries a slide to a slide, and a slide can be named by the other ends of
its two edges.  At a site inside an open set, the slid map with fixed lines is the map of any
system that has the slid circles in some numbering and base points in just the regions that leave
the open set.

## Main results

* `FarFloer.Sutured.exists_betaSlide_of_iso`: slides of renamed maps.
* `FarFloer.Sutured.nonempty_slideIso`: the map after a slide at a site.
-/

noncomputable section

open Set Function Topology
open Sutured Sutured.Nice
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open scoped Manifold ContDiff

namespace FarFloer.Sutured

attribute [local implicit_reducible] SquareMap.slide LineMap.slideOver CurveFrame.toSquareMap

variable {L L' : LineMap}

/-- The isomorphism of square maps of a renaming of maps with fixed lines. -/
def squareIso (g : LineMap.Iso L L') : L.toMap.Iso L'.toMap where
  toEquiv := g.toEquiv
  map_sA x := (g.sA x).symm
  map_sB x := (g.sB x).symm
  map_fA x := (g.fA x).symm
  map_fB x := (g.fB x).symm
  map_marked := g.marked

/-- An isomorphism of square maps that keeps parity and fixed lines renames maps with fixed
lines. -/
def lineIsoOfSquareIso (I : L.toMap.Iso L'.toMap)
    (hp : ∀ x, L'.toMap.parity (I.toEquiv x) = L.toMap.parity x)
    (hA : ∀ x, L'.fixedA (I.toEquiv x) ↔ L.fixedA x)
    (hB : ∀ x, L'.fixedB (I.toEquiv x) ↔ L.fixedB x) : LineMap.Iso L L' where
  toEquiv := I.toEquiv
  sA x := (I.map_sA x).symm
  sB x := (I.map_sB x).symm
  fA x := (I.map_fA x).symm
  fB x := (I.map_fB x).symm
  parity := hp
  marked := I.map_marked
  fixedA := hA
  fixedB := hB

/-- The maps after renamed slides are renamed alike. -/
def slideOverIso (g : LineMap.Iso L L') {t e : L.toMap.Dart} (h : L.toMap.CanSlide t e) :
    LineMap.Iso (L.slideOver h) (L'.slideOver ((squareIso g).canSlide h)) :=
  lineIsoOfSquareIso ((squareIso g).slide h)
    (by
      rintro (x | ⟨⟨x, hx⟩, k⟩)
      exacts [g.parity x, congrArg (xor · k) (g.parity x)])
    (by
      rintro (x | ⟨⟨x, hx⟩, k⟩)
      exacts [g.fixedA x, g.fixedA x])
    (by
      rintro (x | ⟨⟨x, hx⟩, k⟩)
      exacts [g.fixedB x, Iff.rfl])

/-- The maps after the two names of a slide agree, fixed lines included. -/
def slideOverSwapIso {t e : L.toMap.Dart} (h : L.toMap.CanSlide t e) :
    LineMap.Iso (L.slideOver h) (L.slideOver h.sB) :=
  lineIsoOfSquareIso (SquareMap.slideSwapIso h)
    (by rintro (x | ⟨⟨x, hx⟩, k⟩) <;> rfl)
    (by rintro (x | ⟨⟨x, hx⟩, k⟩) <;> exact Iff.rfl)
    (by rintro (x | ⟨⟨x, hx⟩, k⟩) <;> exact Iff.rfl)

/-- A slide of a renamed map is a renamed slide. -/
theorem exists_betaSlide_of_iso {L₁ : LineMap} (g : LineMap.Iso L L') (h : BetaSlide L' L₁) :
    ∃ L₀, BetaSlide L L₀ ∧ Nonempty (LineMap.Iso L₀ L₁) := by
  obtain ⟨h, free, free_side⟩ := h
  rename_i t e
  refine ⟨_, .mk ((squareIso g.symm).canSlide h) (mt (g.symm.fixedB t).1 free) ?_,
    ⟨(slideOverIso g.symm h).symm⟩⟩
  intro x hx
  obtain ⟨x, rfl⟩ := g.symm.toEquiv.surjective x
  exact mt (g.symm.fixedB x).1 (free_side x (((squareIso g.symm).image_side e x).1 hx))

section Site

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k n l : ℕ} {H : CurveSystem S m k}
  {H₂ : CurveSystem S n l} {o : Canon.ManifoldOrientation (𝓡 2) S}

/-- The crossings of a dart and of the other end of its edge are on one circle. -/
theorem exists_circle_edgeStep (G : H.CurveFrame o) (a : Bool) (d : H.Dart) :
    ∃ i, (d.1 : S) ∈ H.circle a i ∧ ((G.edgeStep a d).1 : S) ∈ H.circle a i := by
  obtain ⟨i, t, t', σ, v, -, -, hd, hd'⟩ := CurveFrame.joined_edgeStep (F := G) a d
  exact ⟨i, hd.1 ▸ G.core_mem_circle a i t, hd'.1 ▸ G.core_mem_circle a i t'⟩

/-- **The map after a slide at a site.**  It is the map of each system that has the slid circles
and base points in just the regions that leave the open set, for fixed lines whose predicate is
constant along each alpha circle and false on the site for the beta lines. -/
theorem nonempty_slideIso {site : H.SlideSite o} {G : H.CurveFrame o} {t e : H.Dart} {O : Set S}
    (hs : IsSlideIn site G t e O) (G₂ : H₂.CurveFrame o) (ρ : Bool → Fin m ≃ Fin n)
    (hcirc : ∀ a i, site.slidSystem.circle a i = H₂.circle a (ρ a i))
    (hmk : ∀ d, G₂.toSquareMap.marked d ↔
      ¬ closure (H₂.regionSet (dartRegion G₂.isTransverse d)) ⊆ O)
    {A B : S → Prop} (hA : ∀ i, ∀ p ∈ H.alpha i, ∀ q ∈ H.alpha i, (A p ↔ A q))
    (hB : ∀ p ∈ site.map '' bridgeDomain site.width, ¬ B p) :
    Nonempty (LineMap.Iso
      ((⟨G.toSquareMap, fun d : H.Dart => A d.1, fun d : H.Dart => B d.1⟩ : LineMap).slideOver
        hs.canSlide)
      ⟨G₂.toSquareMap, fun d : H₂.Dart => A d.1, fun d : H₂.Dart => B d.1⟩) := by
  set G' := site.slidFrame G
  let r := renumberDart G' G₂ ρ hcirc
  have hpt : ∀ d, ((r d).1 : S) = d.1 := fun d => by
    obtain ⟨i, u, σ, v, h⟩ := (renumberFrame G' G₂ ρ hcirc).exists_dartAt true d
    exact (dartAt_renumberDart G' G₂ ρ hcirc h).1.trans h.1.symm
  have hstep : ∀ a d, G₂.edgeStep a (r d) = r (G'.edgeStep a d) := fun a d =>
    (edgeStep_renumberDart G' G₂ ρ hcirc a d).trans
      (congrArg r (congrFun (CurveFrame.edgeStep_congr _ G' a) d))
  let E : G.toSquareMap.SlideDart t e ≃ H₂.Dart :=
    (site.slideEquiv hs.ends).trans (Equiv.ofBijective r (bijective_renumberDart G' G₂ ρ hcirc))
  have hEA : ∀ X, G₂.edgeStep true (E X) =
      E ((G.toSquareMap.slide t e hs.canSlide).sA X) := fun X =>
    (hstep true _).trans (congrArg r (SlideSite.slideEquiv_sA hs.ends hs.canSlide X).symm)
  have hEB : ∀ X, G₂.edgeStep false (E X) =
      E ((G.toSquareMap.slide t e hs.canSlide).sB X) := fun X =>
    (hstep false _).trans (congrArg r (SlideSite.slideEquiv_sB hs.ends hs.canSlide X).symm)
  have hEfA : ∀ X, H₂.flipDart true (E X) =
      E ((G.toSquareMap.slide t e hs.canSlide).fA X) := fun X =>
    (flipDart_renumberDart G' G₂ ρ hcirc true _).trans
      (congrArg r (SlideSite.slideEquiv_fA hs.ends hs.canSlide X).symm)
  have hEfB : ∀ X, H₂.flipDart false (E X) =
      E ((G.toSquareMap.slide t e hs.canSlide).fB X) := fun X =>
    (flipDart_renumberDart G' G₂ ρ hcirc false _).trans
      (congrArg r (SlideSite.slideEquiv_fB hs.ends hs.canSlide X).symm)
  -- old darts keep crossing and parity
  have hold : ∀ x : H.Dart, ((E (.inl x)).1 : S) = x.1 ∧
      G₂.toSquareMap.parity (E (.inl x)) = G.toSquareMap.parity x := fun x => by
    obtain ⟨i, u, σ, v, h⟩ := G.exists_dartAt true x
    have h' := site.oldDart_dartAt_true h
    obtain ⟨i₁, u₁, σ₁, v₁, h₁⟩ :=
      (renumberFrame G' G₂ ρ hcirc).exists_dartAt true (site.oldDart G x)
    refine ⟨(hpt (site.oldDart G x)).trans (h'.1.trans h.1.symm), ?_⟩
    show decide ((r (site.oldDart G x)).2.val % 2 = 1) = decide (x.2.val % 2 = 1)
    rw [(dartAt_renumberDart G' G₂ ρ hcirc h₁).parity, ← h₁.parity, h'.parity, h.parity]
  -- a new dart is on the alpha circle of an old one, at a point of the site
  have hnew : ∀ (x : G.toSquareMap.side e) (k : Bool),
      ((E (.inr (x, k))).1 : S) = (E (.inr (x, true))).1 := fun x k => by
    cases k
    · exact (congrArg (fun d : H₂.Dart => (d.1 : S)) (hEfB (.inr (x, true)))).symm
    · rfl
  have hsA : ∀ x : G.toSquareMap.side e,
      E (.inr (x, true)) = G₂.edgeStep true (E (.inl x.1)) := fun x => by
    rw [hEA, SquareMap.slide_sA_inl hs.canSlide x.2]
  refine ⟨⟨E, hEA, hEB, hEfA, hEfB, ?_, fun X => ?_, ?_, ?_⟩⟩
  · -- parity
    rintro (x | ⟨x, k⟩)
    · exact (hold x).2
    have h1 : G₂.toSquareMap.parity (E (.inr (x, true))) = !(G.toSquareMap.parity x.1) := by
      rw [hsA]
      exact (G₂.toSquareMap.parity_sA _).trans (congrArg not (hold x.1).2)
    show G₂.toSquareMap.parity (E (.inr (x, k))) = xor (G.toSquareMap.parity x.1) k
    cases k
    · rw [show E (.inr (x, false)) = G₂.toSquareMap.fB (E (.inr (x, true))) from
        (hEfB (.inr (x, true))).symm, G₂.toSquareMap.parity_fB, h1]
      simp
    · rw [h1]
      simp
  · -- marking
    refine (hmk (E X)).trans ?_
    show ¬ closure (H₂.regionSet (dartRegion G₂.isTransverse (r _))) ⊆ O ↔ _
    rw [regionSet_renumberDart G' G₂ ρ hcirc]
    exact hs.not_closure_region_iff X
  · -- fixed alpha lines
    rintro (x | ⟨x, k⟩)
    · exact iff_of_eq (congrArg A (hold x).1)
    show A (E (.inr (x, k))).1 ↔ A x.1.1
    rw [hnew, hsA]
    obtain ⟨i, hi, hi'⟩ := exists_circle_edgeStep G₂ true (E (.inl x.1))
    rw [← (ρ true).apply_symm_apply i, ← hcirc, (hold x.1).1] at hi
    rw [← (ρ true).apply_symm_apply i, ← hcirc] at hi'
    exact hA _ _ hi' _ hi
  · -- fixed beta lines
    rintro (x | ⟨x, k⟩)
    · exact iff_of_eq (congrArg B (hold x).1)
    show B (E (.inr (x, k))).1 ↔ False
    rw [hnew, ← hnew x false, iff_false]
    have hb := (SlideSite.mem_side_iff hs.ends).1 x.2
    obtain ⟨u, σ, v, hu, h⟩ := site.exists_dartAt_foot hs.ends.hasFootBands (b := true) hb.fst_eq
    refine hB _ (site.slidCircle_subset ?_)
    show ((r (site.topDart hs.ends.hasFootBands x.1 hb.fst_eq)).1 : S) ∈ _
    rw [hpt, (site.topDart_dartAt hs.ends.hasFootBands hb.fst_eq hu h).1,
      site.slidFrame_core_src]
    exact mem_range_self _

end Site

end FarFloer.Sutured

end
