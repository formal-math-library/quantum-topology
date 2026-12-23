import Canon.Lemmas.Jacobi.DegreeOnePart
import Canon.Lemmas.Jacobi.LowDegree
import Canon.Lemmas.Jacobi.RemoveChord

/-!
# Combinations of diagrams with one chord

A diagram with one chord is determined by the two sites that the chord joins, also on strands. So a
combination of such diagrams is determined by the numbers of chords between the sites.

## Main results

* `Jacobi.TangleDiagram.exists_le_iso_strandChord`: the diagrams with one chord.
* `Jacobi.TangleSpace.eq_sum_chordCount_smul`: their combinations.
-/

namespace Jacobi

open SmallDiagram

/-- A diagram without trivalent vertices that has two legs is a chord between two sites. -/
theorem TangleDiagram.exists_le_iso_strandChord {m : ℕ} (κ : Fin m → SiteKind)
    (D : TangleDiagram (Fin m)) (hV : Fintype.card D.V = 0) (hL : Fintype.card D.L = 2) :
    ∃ s t, s ≤ t ∧ Iso κ (strandChord s t) D := by
  have hVe : IsEmpty D.V := Fintype.card_eq_zero_iff.mp hV
  have hmem : ∀ l u, l ∈ D.legs u ↔ D.site l = u :=
    fun l u => ⟨fun hl => D.site_eq_of_mem hl, fun hl => hl ▸ D.mem_legs_site l⟩
  have key : ∀ x y, x ≠ y → (∀ l, l = x ∨ l = y) → (∀ u, D.legs u =
      (if u = D.site x then [x] else []) ++ if u = D.site y then [y] else []) →
      Iso κ (strandChord (D.site x) (D.site y)) D := fun x y hxy hall hlegs => by
    have hpx : D.graph.pair (.inr x) = .inr y := by
      rcases hp : D.graph.pair (.inr x) with ⟨v, _⟩ | l'
      · exact hVe.elim v
      · rcases hall l' with rfl | rfl
        · exact absurd hp (D.graph.pair_ne _)
        · rfl
    let g : Fin 2 ≃ D.L := Equiv.ofBijective ![x, y] ⟨fun i j h => by
      fin_cases i <;> fin_cases j <;> simp_all, fun l => (hall l).elim
        (fun h => ⟨0, h.symm⟩) fun h => ⟨1, h.symm⟩⟩
    refine Iso.of_pair (D := strandChord (D.site x) (D.site y)) (E := D)
      (Equiv.equivOfIsEmpty Empty D.V) g (fun z => ?_) fun u => SiteKind.SameLegs.of_eq _ ?_
    · rcases z with ⟨v, _⟩ | l
      · exact v.elim
      · fin_cases l
        · exact hpx
        · exact (congrArg D.graph.pair hpx.symm).trans (D.graph.pair_pair _)
    · refine (hlegs u).trans ?_
      change _ = ((if u = D.site x then [(0 : Fin 2)] else []) ++
        if u = D.site y then [(1 : Fin 2)] else []).map g
      split_ifs <;> rfl
  obtain ⟨x, y, hxy, hu⟩ := Finset.card_eq_two.mp (Finset.card_univ.trans hL)
  have hall : ∀ l, l = x ∨ l = y := fun l => by simpa [hu] using Finset.mem_univ l
  have hp : ∀ u l', l'.Nodup → (∀ l, D.site l = u ↔ l ∈ l') → (D.legs u).Perm l' :=
    fun u l' h h' => (List.perm_ext_iff_of_nodup (D.legs_nodup u) h).2 fun l =>
      (hmem l u).trans (h' l)
  have hone : ∀ {x y}, x ≠ y → (∀ l, l = x ∨ l = y) → D.site x ≠ D.site y → ∀ u, D.legs u =
      (if u = D.site x then [x] else []) ++ if u = D.site y then [y] else [] :=
    fun {x y} hxy hall h u => by
      split_ifs with h1 h2 h2
      · exact absurd (h1.symm.trans h2) h
      · refine List.perm_singleton.1 (hp u [x] (List.nodup_singleton _) fun l => ?_)
        rcases hall l with rfl | rfl <;> simp [h1, h.symm, hxy.symm]
      · refine List.perm_singleton.1 (hp u [y] (List.nodup_singleton _) fun l => ?_)
        rcases hall l with rfl | rfl <;> simp [h2, h, hxy]
      · refine List.perm_nil.1 (hp u [] List.nodup_nil fun l => ?_)
        rcases hall l with rfl | rfl <;> simp [Ne.symm h1, Ne.symm h2]
  rcases lt_trichotomy (D.site x) (D.site y) with h | h | h
  · exact ⟨_, _, h.le, key x y hxy hall (hone hxy hall h.ne)⟩
  · have hs : ∀ l, D.site l = D.site x := fun l => (hall l).elim (· ▸ rfl) (· ▸ h.symm)
    have ho : ∀ u, u ≠ D.site x → D.legs u = [] := fun u hu =>
      List.perm_nil.1 (hp u [] List.nodup_nil fun l => by simp [hs, hu.symm])
    rcases List.perm_pair.1 (hp (D.site x) [x, y] (by simp [hxy]) fun l => by simp [hs, hall])
      with h' | h'
    · refine ⟨_, _, h.le, key x y hxy hall fun u => ?_⟩
      by_cases hu : u = D.site x
      · simp [hu, ← h, h']
      · simp [← h, ho u hu, hu]
    · refine ⟨_, _, h.ge, key y x hxy.symm (fun l => (hall l).symm) fun u => ?_⟩
      by_cases hu : u = D.site x
      · simp [hu, ← h, h']
      · simp [← h, ho u hu, hu]
  · exact ⟨_, _, h.le, key y x hxy.symm (fun l => (hall l).symm)
      (hone hxy.symm (fun l => (hall l).symm) h.ne)⟩

namespace TangleSpace

/-- A combination of diagrams with one chord: the coefficient of a chord is its count. -/
theorem eq_sum_chordCount_smul {k : Type*} [CommRing k] {m : ℕ} {κ : Fin m → SiteKind}
    {x : TangleSpace k κ} (hx : x ∈ Submodule.span k {x | ∃ D : TangleDiagram (Fin m),
      Fintype.card D.V = 0 ∧ D.degree = 1 ∧ x = of k κ D}) :
    x = ∑ p : Fin m × Fin m with p.1 ≤ p.2, chordCount k κ p.1 p.2 x •
      of k κ (strandChord p.1 p.2) := by
  refine LinearMap.eqOn_span (f := LinearMap.id) (g := ∑ p : Fin m × Fin m with p.1 ≤ p.2,
    (chordCount k κ p.1 p.2).smulRight (of k κ (strandChord p.1 p.2))) ?_ hx |>.trans (by simp)
  rintro _ ⟨D, hV, hD, rfl⟩
  obtain ⟨-, hL⟩ := (D.card_of_degree_eq_one hD).resolve_right fun h => by omega
  obtain ⟨s, t, hst, hi⟩ := D.exists_le_iso_strandChord κ hV hL
  have hf : ∀ i j : Fin m, chordFeet i j = (strandChord i j).numLegs := fun i j =>
    (strandChord_numLegs i j).symm
  rw [of_iso hi, LinearMap.id_apply, LinearMap.sum_apply, Finset.sum_eq_single (s, t)]
  · simp [chordCount_of, hf, show Fintype.card (strandChord s t).V = 0 from rfl]
  · intro p hp hne
    have : (strandChord s t).numLegs ≠ (strandChord p.1 p.2).numLegs := fun h =>
      hne (strandChord_numLegs_injective (p := (s, t)) hst (Finset.mem_filter.1 hp).2 h).symm
    simp [chordCount_of, hf, this]
  · exact fun h => (h (by simpa using hst)).elim

end TangleSpace

end Jacobi
