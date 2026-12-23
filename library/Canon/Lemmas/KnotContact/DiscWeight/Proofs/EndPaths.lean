/-
Coordinates of the ends of chords as homotopy classes of capping paths.
-/
import Canon.KnotContact.LinkWord
import Canon.Lemmas.KnotContact.DiscWeight.Proofs.LinkArcHomology

/-!
# Capping paths up to homotopy

Along a path on the unit conormal lift `Λ_K` of a knot the coordinates `(s, θ)` of a Seifert normal
field change by a well-defined amount, and this amount determines the path up to homotopy.  So
coordinates of the ends of the chords are the same as homotopy classes of capping paths.

## Main results

* `KnotContact.ConormalTorus.homotopic_iff`: paths with the same ends are homotopic exactly if the
  coordinates change by the same amount along them.
* `KnotContact.exists_isEndCoordinates_equiv`: coordinates of the ends are capping paths up to
  homotopy.
-/

open Set Topology FirstHomology
open scoped unitInterval

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {N : ℝ → Space}

/-- Images of homotopic paths are homotopic. -/
private theorem homotopic_of_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {a b : X} {x y : Y} {P Q : Path a b} (h : P.Homotopic Q)
    {γ δ : Path x y} (hγ : ∀ t, f (P t) = γ t) (hδ : ∀ t, f (Q t) = δ t) : γ.Homotopic δ := by
  obtain rfl : f a = x := by simpa using hγ 0
  obtain rfl : f b = y := by simpa using hγ 1
  rw [← show P.map hf = γ from Path.ext (funext hγ), ← show Q.map hf = δ from Path.ext (funext hδ)]
  exact h.map ⟨f, hf⟩

namespace ConormalTorus

/-- **Paths on the torus up to homotopy.** Two paths on the unit conormal lift with the same ends
are homotopic exactly if the coordinates change by the same amount along them. -/
theorem homotopic_iff (hN : IsSeifertNormal K N) {x y : unitConormal K} {γ δ : Path x y}
    {v w : Fin 2 → ℝ} (hγ : ChangesBy N γ v) (hδ : ChangesBy N δ w) : γ.Homotopic δ ↔ v = w := by
  constructor
  · intro h
    have h0 : cls ℤ (γ.trans δ.symm) = 0 := by
      rw [cls_homotopic ℤ ((h.hcomp (.refl _)).trans ⟨(Path.Homotopy.reflTransSymm δ).symm⟩),
        cls_refl]
    have h1 := (cls_eq_iff hN (A := 0)).1 (h0.trans (by simp))
    have h2 := (hγ.trans hN hδ.symm).eq hN h1
    exact add_neg_eq_zero.1 (h2.trans (by ext; simp))
  · rintro rfl
    obtain ⟨a, ha, ha'⟩ := hγ
    obtain ⟨b, hb, hb'⟩ := hδ
    have hΦ := ConeDisc.isAngleMap_torusPoint hN
    have hd : a 0 - b 0 ∈ ConeDisc.turnPairs := hΦ.eq_iff.1
      ((hb 0).trans (by rw [δ.source, ← γ.source]; exact (ha 0).symm))
    let P : Path (a 0) (a 1) := ⟨a, rfl, rfl⟩
    let Q : Path (a 0) (a 1) := ⟨⟨fun t => b t + (a 0 - b 0), by fun_prop⟩, by simp, by
      have := ha'.trans hb'.symm
      simp only
      linear_combination -this⟩
    refine homotopic_of_map (f := fun v : Fin 2 → ℝ =>
      (⟨_, torusPoint_mem hN (v 0) (v 1)⟩ : unitConormal K)) (hΦ.continuous.subtype_mk _)
      (SimplyConnectedSpace.paths_homotopic P Q) (fun t => Subtype.ext (ha t))
      fun t => Subtype.ext ?_
    exact (hΦ.eq_iff.2 (by simpa [Q] using neg_mem hd)).trans (hb t)

end ConormalTorus

open ConormalTorus

/-- **Coordinates of the ends are capping paths up to homotopy.** For a Seifert normal field the
coordinates of the ends of the chords that lie on `Λ_K` correspond one to one to the families of
homotopy classes of paths on `Λ_K` from the base point `(0, 0)` to these ends: coordinates stand for
the straight paths to them. -/
theorem exists_isEndCoordinates_equiv (hN : IsSeifertNormal K N) (p : Space) :
    ∃ e : {coord : LinkChord K p → Bool → ℝ × ℝ // IsEndCoordinates K N p coord ∧
        ∀ c b, c.endAt b ∉ unitConormal K → coord c b = 0} ≃
      ∀ (c : LinkChord K p) (b : Bool) (h : c.endAt b ∈ unitConormal K),
        Path.Homotopic.Quotient (point hN 0 0) ⟨c.endAt b, h⟩,
      ∀ coord c b h, e coord c b h = .mk ((ray hN (coord.1 c b)).cast rfl
        (Subtype.ext (coord.2.1.torusPoint_eq c b h).symm)) := by
  classical
  have hray (a : ℝ × ℝ) {x} (h : x = point hN a.1 a.2) :
      ChangesBy N ((ray hN a).cast rfl h) ![a.1, a.2] := changesBy_ray hN a
  refine ⟨.ofBijective _ ⟨fun u v h => Subtype.ext (funext₂ fun c b => ?_), fun q => ?_⟩,
    fun _ _ _ _ => rfl⟩
  · by_cases hc : c.endAt b ∈ unitConormal K
    · have h1 := Path.Homotopic.Quotient.exact (congrFun (congrFun (congrFun h c) b) hc)
      have h2 := (homotopic_iff hN (hray (u.1 c b) _) (hray (v.1 c b) _)).1 h1
      exact Prod.ext (congrFun h2 0) (congrFun h2 1)
    · rw [u.2.2 c b hc, v.2.2 c b hc]
  · choose γ hγ using fun c b h => Path.Homotopic.Quotient.mk_surjective (q c b h)
    choose v hv using fun c b h => exists_changesBy hN (γ c b h)
    let coord (c : LinkChord K p) (b : Bool) : ℝ × ℝ :=
      if h : c.endAt b ∈ unitConormal K then (v c b h 0, v c b h 1) else 0
    have hcoord {c b} (h : c.endAt b ∈ unitConormal K) : coord c b = (v c b h 0, v c b h 1) :=
      dif_pos h
    refine ⟨⟨coord, ⟨hN, fun c b h => ?_⟩, fun c b h => dif_neg h⟩, funext₃ fun c b h => ?_⟩
    · simpa [hcoord h] using ((hv c b h).torusPoint_eq_iff hN (a := 0)).1 rfl
    · refine (Path.Homotopic.Quotient.eq.2 ?_).trans (hγ c b h)
      refine (homotopic_iff hN (hray (coord c b) _) (hv c b h)).2 ?_
      ext l
      fin_cases l <;> simp [hcoord h]

end KnotContact
