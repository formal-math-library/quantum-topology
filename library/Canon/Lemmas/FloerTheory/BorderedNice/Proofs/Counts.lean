/-
The counts of a nice bordered diagram near the complex structure of its surface.
-/
import Canon.Lemmas.BorderedFloer.Crossings
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Link
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.Proofs.Main
import Canon.Lemmas.FloerTheory.BorderedNice.Existence.Proofs.CellCurve
import Canon.Lemmas.FloerTheory.BorderedNice.Index
import Canon.Lemmas.FloerTheory.BorderedNice.Persistence
import Canon.Lemmas.FloerTheory.BorderedNice.Regularity.Proofs.MovesByTranslation
import Canon.Lemmas.FloerTheory.BorderedNice.RigidDomain

/-!
# The counts near the complex structure

At the complex structure of the surface every cell carries one regular orbit of curves, and the
curves of the nearby structures stay near it.  So it persists as one orbit, and the counts of the
nearby structures are the numbers of rigid domains wherever these are cells.

## Main results

* `FloerTheory.BorderedNice.eventually_moduliSpace_eq_singleton`: one point over a cell.
* `FloerTheory.BorderedNice.eventually_countsRigid`: the counts of the nearby structures.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Strips

noncomputable section

namespace FloerTheory.BorderedNice

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}
  {x y : H.Generator} {n : H.Surface → ℤ} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- A function that is zero on the curves and has a cell is determined by the regions where it is
one; so there are finitely many. -/
theorem finite_cellDomains (H : AnalyticBorderedDiagram Z) (x y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    {n ∈ BorderedPairing.rigidDomains H x y ρs | Nonempty (Cell H x y ρs n)}.Finite := by
  refine Set.Finite.of_finite_image
    (f := fun n : H.Surface → ℤ => {R ∈ regions (fun _ : Fin 1 => H.alphaSet)
      (fun _ : Fin 1 => H.betaSet) | ∀ a ∈ R, n a = 1})
    (BorderedFloer.finite_regions.finite_subsets.subset ?_) ?_
  · rintro _ ⟨n, -, rfl⟩
    exact sep_subset _ _
  rintro n ⟨hn, ⟨C⟩⟩ n' ⟨hn', ⟨C'⟩⟩ he
  funext a
  by_cases ha : a ∈ H.alphaSet ∪ H.betaSet
  · rw [hn.1 a ha, hn'.1 a ha]
  set R := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a
  have hR : R ∈ regions (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) :=
    ⟨a, (BorderedFloer.offCurves_eq (H := H)).symm ▸ ha, by rw [BorderedFloer.offCurves_eq]⟩
  have key : ∀ {m : H.Surface → ℤ}, m ∈ BorderedPairing.rigidDomains H x y ρs →
      ((∀ b ∈ R, m b = 1) ↔ m a = 1) := fun {m} hm =>
    ⟨fun h => h a (mem_connectedComponentIn ha),
      fun h b hb => (hm.2.1.eq_on_regions a ha b hb).trans h⟩
  have hiff : n a = 1 ↔ n' a = 1 := by
    rw [← key hn, ← key hn']
    have := Set.ext_iff.1 he R
    simpa [hR] using this
  have := C.le_one ha
  have := C.nonneg ha
  have := C'.le_one ha
  have := C'.nonneg ha
  omega

/-- The pairs of ends with a sequence of at most one set of chords are finitely many. -/
theorem finite_short (H : AnalyticBorderedDiagram Z) :
    {t : H.Generator × H.Generator × List (Finset (Fin (4 * k) × Fin (4 * k))) |
      t.2.2.length ≤ 1}.Finite := by
  have := BorderedFloer.finite_generators (H := H)
  exact (finite_univ.prod (finite_univ.prod (List.finite_length_le _ 1))).subset
    fun t ht => ⟨mem_univ _, mem_univ _, ht⟩

/-- **One point over a cell.**  For the structures near that of the surface the moduli space of a
cell is a point. -/
theorem eventually_moduliSpace_eq_singleton (hV : V ∈ 𝓝 H.puncture)
    (hVc : closure V ⊆ H.endChart.source) (j : H.structuresSplitOver V)
    (hj : ∀ (s : ℝ) (a : H.Surface) (v : ℂ),
      ((j : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) s a v : ℂ) = Complex.I * v)
    (C : Cell H x y ρs n) (hn : Boundedness.IsPositiveDomain H x y n) :
    ∀ᶠ K : H.structuresSplitOver V in 𝓝 j,
      ∃ P, H.imageModuliSpace (K.1 : H.StructureFamily) x y n ρs = {P} := by
  obtain ⟨X, _, _, Pm, Pp, E, u, v, hc, hdom⟩ :=
    C.exists_isCurve hn (J := (j.1 : H.StructureFamily)) j.2 fun s _ => hj s
  obtain ⟨w₀, hw₀, -⟩ := (isSimpleCurve_of_isCurve hc).exists_isTautological
  have h₀ : w₀ ∈ tautMaps H (j.1 : H.StructureFamily) x y n ρs :=
    ⟨X, _, _, Pm, Pp, E, u, v, hc, hdom, hw₀⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  obtain ⟨O, hO, horbit⟩ :=
    exists_nhds_eventually_orbit j hV hVc C.index_eq (p := 3) (by norm_num) (by norm_num) h₀
      (C.movesByTranslation (fun s _ => hj s) (by norm_num))
  filter_upwards [horbit, eventually_exists_translate_mem j hj C h₀ hO] with
    K ⟨⟨a, ha, haO⟩, huniq⟩ hclose
  refine ⟨H.translates (graph H a), eq_singleton_iff_unique_mem.2
    ⟨⟨_, graph_mem_curves ha, rfl⟩, ?_⟩⟩
  rintro _ ⟨Γ, hΓ, rfl⟩
  obtain ⟨w, hw, rfl⟩ := exists_graph_eq hΓ
  obtain ⟨τ, hτ⟩ := hclose w hw
  obtain ⟨σ, hσ⟩ := huniq a ⟨ha, haO⟩ _ ⟨translate_mem_tautMaps τ w hw, hτ⟩
  rw [← translates_graph_translate τ w, ← hσ, translates_graph_translate]

/-- **The counts near the complex structure.**  For the structures near that of the surface no
curve has two sets of chords and, where the rigid domains are cells, their number is the count. -/
theorem eventually_countsRigid (hnice : Gluing.IsNiceBordered H) (hV : V ∈ 𝓝 H.puncture)
    (hVc : closure V ⊆ H.endChart.source) (j : H.structuresSplitOver V)
    (hj : ∀ (s : ℝ) (a : H.Surface) (v : ℂ),
      ((j : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) s a v : ℂ) = Complex.I * v) :
    ∀ᶠ K : H.structuresSplitOver V in 𝓝 j,
      BorderedPairing.CountsRigid H (K.1 : H.StructureFamily) := by
  have hall : ∀ᶠ K : H.structuresSplitOver V in 𝓝 j,
      ∀ t ∈ {t : H.Generator × H.Generator × List (Finset (Fin (4 * k) × Fin (4 * k))) |
        t.2.2.length ≤ 1},
        ∀ n ∈ {n ∈ BorderedPairing.rigidDomains H t.1 t.2.1 t.2.2 |
          Nonempty (Cell H t.1 t.2.1 t.2.2 n)},
          ∃ P, H.imageModuliSpace (K.1 : H.StructureFamily) t.1 t.2.1 n t.2.2 = {P} :=
    (finite_short H).eventually_all.2 fun t _ =>
      (finite_cellDomains H _ _ _).eventually_all.2 fun n ⟨hn, ⟨C⟩⟩ =>
        eventually_moduliSpace_eq_singleton hV hVc j hj C hn.2.1
  filter_upwards [hall] with K hK
  refine ⟨fun x y ρs hne => ?_, fun x y hcell => ?_, fun x y c _ hcell => ?_⟩
  · by_contra hlen
    exact hne (curveCount_eq_zero_of_two_le hnice hV K.2 (by omega))
  · exact curveCount_eq_ncard hV K.2 fun n hn =>
      hK (x, y, []) (by simp) n ⟨hn, hcell n hn⟩
  · exact curveCount_eq_ncard hV K.2 fun n hn =>
      hK (x, y, [{c}]) (by simp) n ⟨hn, hcell n hn⟩

end FloerTheory.BorderedNice
