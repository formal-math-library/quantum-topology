/-
The arcs of the discs of links and of cobordisms.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.RegularDirections
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.LinkDiscSigns

/-!
# Arcs of the discs of links and of cobordisms

The regular discs of a link, and those of a cobordism, with given ends and one parameter modulo
symmetries lie on arcs, which are directed by the signs of the discs.

## Main results

* `KnotContact.HasMorseLinkChords.hasDiscArcs`, `KnotContact.Cobordism.hasDiscArcs`

Role: lemma.
-/

open Set

noncomputable section

namespace KnotContact

open Compactness Gluing

variable {k : ℕ} {top : EndOperator} {E : Fin k → EndOperator} {R δ : ℝ} {P : Phase → Phase}

/-- A cylinder differs from another one that is turned about, if their chords begin at different
points. -/
private theorem fst_map_ne {L : Set Phase} {a b : Chord L} (h : a.start.1 ≠ b.start.1) :
    ((chordCylinders L).map (a, false) 1).1 ≠ ((chordCylinders L).map (b, true) (-1⁻¹)).1 := by
  have h1 : halfLog 1 = 0 := by simpa using halfLog_exp (w := 0) le_rfl Real.pi_pos.le
  have h2 : halfLog (-1) = Real.pi * Complex.I := by
    simpa using halfLog_exp (w := Real.pi * Complex.I) (by simp [Real.pi_pos.le]) (by simp)
  simpa [chordCylinders, flowCylinder, h1, h2] using h

/-- **The discs of a link with one parameter**: they lie on arcs with directions. -/
theorem HasMorseLinkChords.hasDiscArcs {K : SpaceKnot} {p : Space}
    {J : Phase → Phase →L[ℝ] Phase} {a : LinkChord K p} {b : Fin k → LinkChord K p}
    {s : Fin k → Bool} (h : HasMorseLinkChords K p) (hJ : IsAdmissible J)
    (hreg : ∀ {x u}, IsDisc (conormalCone K ∪ fibreCone p) J x u (a.cylinder false)
      (fun i => (b i).cylinder (s i)) → ((linkTarget K p J).problem x u (a.radial J)).IsRegular)
    (hn : (a.degree : ℤ) + ∑ i, (if s i then ((b i).degree : ℤ) else -(b i).degree) = 2)
    (hs : ∀ i, s i = true → (i : ℕ) + 1 = k ∧ a.IsToKnot ∧ (b i).IsFromKnot ∧
      ∀ j, j ≠ i → (b j).IsPure)
    (htop : IsCapping J a top)
    (hE : ∀ i, bif s i then IsCocapping J (b i) (E i) else IsCapping J (b i) (E i))
    (hG : IsGluingSetting (cylindricalTargets J) (conormalCone K ∪ fibreCone p) R
      (chordCylinders (conormalCone K ∪ fibreCone p)) P δ)
    (hdisc : ∀ x u, StrictMono x → (IsDisc (conormalCone K ∪ fibreCone p) J x u (a.cylinder false)
        (fun i => (b i).cylinder (s i)) ↔
      IsEndDisc ⟨J, fun x => ‖x.2‖⁻¹⟩ (conormalCone K ∪ fibreCone p) R (chordCylinders _) x
        (.ofLinkChord a, false) (fun i => (.ofLinkChord (b i), s i)) u)) :
    (linkTarget K p J).HasDiscArcs (Units.posSubgroup ℝ) (cylindricalTargets J)
      ⟨J, fun x => ‖x.2‖⁻¹⟩ (conormalCone K ∪ fibreCone p) R (chordCylinders _) P δ
      (.ofLinkChord a, false) (fun i => (.ofLinkChord (b i), s i)) (a.cylinder false)
      (fun i => (b i).cylinder (s i)) (a.radial J) top E
      (fun e => e.elim (a.growth false) fun i => (b i).growth (s i)) 3 := {
  h.hasRegularDiscs hJ hreg (by push_cast; linarith) htop hE hG hdisc with
  scalings := .inr ⟨rfl, rfl, fun s hs => hJ.1.isSame_scale hs⟩
  isSolution := fun {x u} hu i => by
    have h1 := (LinkDisc.ofIsDisc hJ.1 hu hs).isSolution_symmetryFields h.notMem
    have hsym : (linkTarget K p J).symmetries x u 3 = (linkTarget K p J).symmetryFields x u := by
      funext i
      fin_cases i <;> rfl
    rw [hsym]
    exact h1 i
  ne := by
    rintro - rfl i h1
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    rw [Fin.sum_univ_one, ← Subsingleton.elim i 0, h3, Chord.linkEquiv.injective h2] at hn
    simp at hn
  exists_map_ne := fun i s' hs' => by
    cases hi : s i
    · exact hG.exists_map_ne (by exact a.length_pos) (by exact (b i).length_pos) s' hs'
    · obtain ⟨-, h2, ⟨⟨r, hr, -⟩, -⟩, -⟩ := hs i hi
      exact ⟨1, by simp [upperHalf], one_ne_zero, fun h1 => fst_map_ne
        (fun h3 => h.notMem r (hr.trans (h3.symm.trans h2.1.1))) (Prod.ext_iff.1 h1).1⟩ }

/-- **The discs of a cobordism with one parameter**: they lie on arcs with directions. -/
theorem Cobordism.hasDiscArcs {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space}
    {J₀ J₁ : Phase → Phase →L[ℝ] Phase} (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (hC : C.IsShort)
    (hJ₀ : IsAdmissible J₀) (hJ₁ : IsAdmissible J₁) (h₀ : HasMorseLinkChords K₀ p₀)
    (h₁ : HasMorseLinkChords K₁ p₁) {a : LinkChord K₁ p₁}
    {b : Fin k → LinkChord K₀ p₀ ⊕ LinkChord K₁ p₁}
    (hreg : ∀ {x u}, IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs x u (C.upperCylinder a false)
      (fun i => C.endCylinder (b i)) → (C.target.problem x u (a.radial J₁)).IsRegular)
    (hn : (a.degree : ℤ) +
      ∑ i, (b i).elim (fun c => -(c.degree : ℤ)) (fun c => (c.degree : ℤ)) = 1)
    (hs : ∀ i c, b i = .inr c → a.start.1 ≠ c.start.1) (htop : IsCapping J₁ a top)
    (hE : ∀ i, (b i).elim (fun c => IsCapping J₀ c (E i)) fun c => IsCocapping J₁ c (E i))
    {f : Phase → ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hG : IsGluingSetting (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ) P δ)
    (hdisc : ∀ x u, StrictMono x → (IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs x u
        (C.upperCylinder a false) (fun i => C.endCylinder (b i)) ↔
      IsEndDisc ⟨C.acs, f⟩ (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) x
        (.inr (.ofLinkChord a, false)) (fun i => (b i).elim (fun b => .inl (.ofLinkChord b, false))
          fun a => .inr (.ofLinkChord a, true)) u)) :
    C.target.HasDiscArcs ⊥ (cobordismTargets C f κ) ⟨C.acs, f⟩
      (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) P δ
      (.inr (.ofLinkChord a, false)) (fun i => (b i).elim (fun b => .inl (.ofLinkChord b, false))
        fun a => .inr (.ofLinkChord a, true))
      (C.upperCylinder a false) (fun i => C.endCylinder (b i)) (a.radial J₁) top E
      (fun e => e.elim (a.growth false) fun i =>
        (b i).elim (LinkChord.growth · false) (LinkChord.growth · true)) 2 := {
  C.hasRegularDiscs hC hJ₀ hJ₁ h₀ h₁ hreg (by push_cast; linarith) htop hE hG hdisc with
  scalings := .inl ⟨rfl, rfl⟩
  isSolution := fun {x u} hu i => by
    have h2 := (Disc.isSolution_symmetryFields ⟨k, x, u, a, b, hu⟩ hC hJ₀.1 hJ₁.1 h₀.notMem).1
    have hsym : C.target.symmetries x u 2 =
        ![C.target.scalingField x u, C.target.translationField x u] := by
      funext i
      fin_cases i <;> rfl
    rw [hsym]
    exact h2 i
  ne := fun h => absurd rfl h
  exists_map_ne := fun i s' hs' => by
    have ha := mul_pos hκ a.length_pos
    rcases hi : b i with c | c
    · exact hG.exists_map_ne (by exact ha) (by exact c.length_pos) s' hs'
    · exact ⟨1, by simp [upperHalf], one_ne_zero, fun h1 => fst_map_ne (hs i c hi)
        (C.map.symm.injective (congrArg Prod.fst h1))⟩ }

end KnotContact

end
