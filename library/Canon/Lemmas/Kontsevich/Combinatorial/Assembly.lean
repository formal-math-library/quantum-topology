/-
The unframed value of the combinatorial integral of a presented link.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramCaps
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramIsotopy
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramWord
import Canon.Lemmas.Kontsevich.Combinatorial.DrawsWalk
import Canon.Lemmas.Kontsevich.Combinatorial.FramedLinkLift
import Canon.Lemmas.Kontsevich.Combinatorial.NuReduced
import Canon.Lemmas.Kontsevich.Combinatorial.PlatValue
import Canon.Lemmas.StrandChord.KohnoDrinfeld
import Canon.Lemmas.StrandChord.PlatAssociator

/-!
# The combinatorial integral and the final integral

The unframed image of the combinatorial integral of a diagram is the plat closure of the word of
its events, so it does not depend on the associator; over `ℂ` the unframed image of the
normalised integral of a diagram that presents a link is the final Kontsevich integral of the
link.

## Main statements

* `Kontsevich.ParenthesizedDiagram.Presents.toReduced_combinatorialIntegral_eq`.
* `Kontsevich.ParenthesizedDiagram.Presents.toReduced_normalized_eq_finalIntegral`.
-/

open scoped Manifold
open Braid StrandChord StrandChord.Plat StrandChord.SlicedPlat Autonomous.WordCat ChordDiagram

noncomputable section

namespace Kontsevich.ParenthesizedDiagram

variable {k : ℕ} {D : ParenthesizedDiagram k}
  {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}

/-- A diagram that presents a link has a point on every component. -/
theorem Presents.walk_ne_nil (hD : D.Presents L) (c : Fin k) : D.walk c ≠ [] := by
  obtain ⟨-, T, -, hT, -⟩ := hD
  exact hT.walk_ne_nil c

/-- **The unframed integral does not depend on the associator.** -/
theorem toReduced_combinatorialIntegral_eq_of_walk_ne_nil (D : ParenthesizedDiagram k)
    (hne : ∀ c, D.walk c ≠ []) {R : Type*} [CommRing R] [Algebra ℚ R]
    {Φ Φ' : CompletedChordAlgebra R (Fin 3)} (hΦ : IsAssociator R Φ) (hΦ' : IsAssociator R Φ') :
    Space.Completed.toReduced R k (D.combinatorialIntegral Φ) =
      Space.Completed.toReduced R k (D.combinatorialIntegral Φ') := by
  have hex : ∀ c, ∃ s, s ∈ D.strandsAlong c := fun c =>
    List.exists_mem_of_ne_nil _ fun h => hne c <| List.eq_nil_of_length_eq_zero <| by
      simpa [strandsAlong] using congrArg List.length h
  choose p hp using hex
  have hp' : ∀ c, D.componentOf (p c) = c := fun c => (D.mem_strandsAlong_iff _ c).1 (hp c)
  rw [D.toReduced_combinatorialIntegral R hΦ p hp', D.toReduced_combinatorialIntegral R hΦ' p hp']
  exact StrandChord.Plat.comb_eq hΦ' hΦ _ _

/-- The unframed integral of a presenting diagram does not depend on the associator. -/
theorem Presents.toReduced_combinatorialIntegral_eq (hD : D.Presents L) {R : Type*} [CommRing R]
    [Algebra ℚ R] {Φ Φ' : CompletedChordAlgebra R (Fin 3)} (hΦ : IsAssociator R Φ)
    (hΦ' : IsAssociator R Φ') :
    Space.Completed.toReduced R k (D.combinatorialIntegral Φ) =
      Space.Completed.toReduced R k (D.combinatorialIntegral Φ') :=
  toReduced_combinatorialIntegral_eq_of_walk_ne_nil D hD.walk_ne_nil hΦ hΦ'

/-- The plat of a presenting diagram, for any count `n` of its maxima, has the value of the
final integral. -/
theorem Presents.foldr_comb_eq_finalIntegral (hD : D.Presents L)
    (hw : IsPath (S := TangleB.RibbonCat.sig) [] D.slabWord []) {n : ℕ}
    (hn : n = Plat.numCaps D.slabWord) (f : Fin k → Fin n) (g : Fin n → Fin k)
    (hf : Plat.IsBase (BraidGroup.toPerm (2 * n) (BraidGroup.mk (2 * n)
      (FreeGroup.mk (eventsWord (2 * n) (Plat.slabEvents D.slabWord) 0 0)))) f g)
    (hcap : ∀ (j : ℕ) (hj : j < D.levels.length) (t : FreeMagma Unit) (i : ℕ)
      {hi : i < t.length}, D.levels[j] = .cap t i (hi := hi) →
      ∀ b : Fin n, b.val = D.capsAbove j →
        (j + 1, i) ∈ D.walk (g (slot ((BraidGroup.toPerm (2 * n) (BraidGroup.mk (2 * n)
          (FreeGroup.mk (eventsWord (2 * n) (Plat.slabEvents D.slabWord) 0 0)))).symm
            (StrandChord.Plat.even b)))))
    (hlt : ∀ (j : ℕ) (hj : j < D.levels.length) (t : FreeMagma Unit) (i : ℕ)
      {hi : i < t.length}, D.levels[j] = .cap t i (hi := hi) → D.capsAbove j < n) :
    finalIntegral L.toLink = (List.finRange k).foldr
      (fun i x => Completed.connectedSum i (Ring.inverse (integral Kontsevich.hump) ^
        StrandChord.Plat.period (BraidGroup.toPerm (2 * n) (BraidGroup.mk (2 * n)
          (FreeGroup.mk (eventsWord (2 * n) (Plat.slabEvents D.slabWord) 0 0)))) f i) x)
      (StrandChord.Plat.comb kzAssociator_isAssociator
        (eventsWord (2 * n) (Plat.slabEvents D.slabWord) 0 0) f) := by
  subst hn
  have hW := Plat.isPlatWord_eventsWord hw
  have hg : ∀ i, g (f i) = i := fun i => (hf (f i) i).2 (Equiv.Perm.SameCycle.refl _ _)
  rw [Plat.finalIntegral_eq_comb kzAssociator_isAssociator hW hf fun ε hε L' hM hP => ?_]
  · refine congrArg (fun F => List.foldr F _ _) (funext fun i => funext fun x => ?_)
    rw [← Plat.minimalPeriod_slotPerm hW f i]
    rfl
  · rcases k with _ | k
    · exact Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun c => c.elim0)
    let comp : ℕ → Fin (k + 1) := fun j => if h : j < Plat.numCaps D.slabWord then
      g (slot ((BraidGroup.toPerm _ (BraidGroup.mk _ (FreeGroup.mk D.platWord))).symm
        (StrandChord.Plat.even ⟨j, h⟩))) else 0
    refine hD.isotopicB_plat hw hg comp (fun j hj t i _ hl => ?_) (fun b => ?_) hε.1 hε.2 hM hP
    · simp only [comp, dif_pos (hlt j hj t i hl)]
      exact hcap j hj t i hl ⟨_, hlt j hj t i hl⟩ rfl
    · simp only [comp, dif_pos b.isLt]

/-- **The unframed value.** Over `ℂ`, for every associator, the unframed normalised integral of a
diagram that presents a link is the final Kontsevich integral of the link. -/
theorem Presents.toReduced_normalized_eq_finalIntegral (hD : D.Presents L)
    {Ψ : CompletedChordAlgebra ℂ (Fin 3)} (hΨ : IsAssociator ℂ Ψ) :
    Space.Completed.toReduced ℂ k (D.normalizedCombinatorialIntegral Ψ) =
      finalIntegral L.toLink := by
  obtain ⟨f, g, hf, hgf, hrho, hcap, hper, hZ⟩ := D.exists_plat hΨ hD.walk_ne_nil
    D.maxima_eq_numCaps.symm (D.toPerm_eventsWord hΨ)
  have hbase : Plat.IsBase D.platPerm f g := by
    intro s i
    rw [Plat.sameCycle_slotPerm_iff hf.parity]
    have hinv : ∀ (m : ℕ) b, g ((rho D.platPerm)^[m] b) = g b := by
      intro m b
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', hrho, ih]
    refine ⟨fun hs => ?_, ?_⟩
    · obtain ⟨i', ⟨m, hm⟩, -⟩ := hf.existsUnique s
      have e : g s = i' := by rw [← hm, hinv, hgf]
      exact ⟨m, by rw [← hs, e]; exact hm⟩
    · rintro ⟨m, rfl⟩
      rw [hinv, hgf]
  have hlt : ∀ (j : ℕ) (hj : j < D.levels.length) (t : FreeMagma Unit) (i : ℕ)
      {hi : i < t.length}, D.levels[j] = .cap t i (hi := hi) → D.capsAbove j < D.maxima := by
    intro j hj t i hi hl
    obtain ⟨e1, e2⟩ := Level.Shape.width_cap t i hi
    obtain ⟨s, hs⟩ : ∃ s : D.Strand, s.1 = (j + 1, i) := by
      obtain ⟨c, hc⟩ : ∃ c, (j + 1, i) ∈ D.walk c := by
        by_contra hno
        have hbw := D.chained.below_eq hj
        rw [hl] at hbw
        have hmem : (j + 1, i) ∈ Level.cutPoints D.dirs D.levels.length := by
          refine D.mem_cutPoints_iff.2 ⟨?_, ?_⟩
          · show j + 1 < D.levels.length
            by_contra hge
            rw [Level.Shape.cutWidth_of_le (by omega : D.levels.length ≤ j + 1)] at hbw
            omega
          · show i < Level.Shape.cutWidth D.levels (j + 1)
            omega
        obtain ⟨l, hl', hm⟩ := List.mem_flatten.1 (D.covers.mem_iff.2 hmem)
        obtain ⟨c, rfl⟩ := (List.mem_ofFn' _ _).1 hl'
        exact hno ⟨c, hm⟩
      exact ⟨⟨_, D.mem_cutPoints_of_mem_walk hc⟩, rfl⟩
    have := D.slot_edge_cap hj hl hs
    have := (D.edge s).isLt
    omega
  rw [← D.toPerm_eventsWord hΨ] at hbase hcap hper
  rw [D.toReduced_normalizedCombinatorialIntegral hΨ.component_zero, hZ,
    toReduced_humpValue_eq_integral_hump hΨ, StrandChord.Plat.comb_eq kzAssociator_isAssociator hΨ,
    hD.foldr_comb_eq_finalIntegral D.isPath_slabWord D.maxima_eq_numCaps f g hbase hcap hlt]
  simp only [hper]

end Kontsevich.ParenthesizedDiagram
