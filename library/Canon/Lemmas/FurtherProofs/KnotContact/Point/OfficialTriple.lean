/-
The official triple of a thin knot and a point of its axis.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Cord.KnotTriple
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.TorusDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.InducedMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisChords
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisTriple
import Canon.Lemmas.FurtherProofs.KnotContact.Point.ClosedBraidGroup

/-!
# The triple of official data

The counts of official data are the values of a triple, whose chords have names when the knot is
thin and the point lies on its axis.  If the triple of these values is the triple of cords of each
group that the braid presents, it is the triple of cords of the knot.

## Main definitions

* `KnotContact.LinkChoices.tripleValues`: the counts in lowest degree.
* `KnotContact.Thin.axisNames`: the names of the chords.

## Main result

* `KnotContact.LinkChoices.hasCordTriple_of_isClosure`
-/

noncomputable section

open Multiplicative Braid

namespace KnotContact

namespace LinkChoices

variable {K : SpaceKnot} {D : LinkChoices K} (hD : D.HasFiniteCounts)

/-- The counts in lowest degree as the values of a triple. -/
def tripleValues : Thin.TripleValues (PureChord K D.point 0) (PureChord K D.point 1)
    (ToKnotChord K D.point 0) (ToKnotChord K D.point 1) (FromKnotChord K D.point 1)
    (FromKnotChord K D.point 2) where
  pure := dA hD
  toKnot := dB hD
  fromKnot := dC hD
  product b c := toDegreeZero (product hD ⟨b.1, b.2.1⟩ ⟨c.1, c.2.1⟩)

/-- **The triple of a closed braid.**  If the values of the counts give the triple of cords of each
group that a word presents, then the knot that closes the word has the triple of cords. -/
theorem hasCordTriple_of_isClosure {n : ℕ} {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    (hK : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) K)
    (h : ∀ (G : Type) [Group G] (t : Multiplicative (ℤ × ℤ) →* G) (k : Fin n)
      (E : PresentedGroup (Set.range (artinRelator w)) ≃* G), E (.of k) = t (ofAdd (0, 1)) →
      E (.mk _ ((List.range n).map fun i => strandConjugator w ((strandPerm w)^[i] k)).prod) =
        t (ofAdd (1, (w.countP fun a => a.2 = true : ℤ) - w.countP fun a => a.2 = false)) →
      ∃ χ : Multiplicative (ℤ × ℤ) →* ℤˣ,
        AreIsomorphicFixingTorus (torusClass (tripleValues hD).pure)
          (leftClass (tripleValues hD).pure (tripleValues hD).toKnot)
          (rightClass (tripleValues hD).pure (tripleValues hD).fromKnot)
          (fun x y => toCokernelRing (tripleValues hD).pure
            (extendProduct (tripleValues hD).product x y))
          (fun γ => χ γ • Cord.torus t γ) (id : Cord.ToKnot t → _) (id : Cord.FromKnot t → _)
          (Cord.product t)) : D.HasCordTriple := by
  obtain ⟨x, t, E, k, hp, -, hk, hl⟩ := exists_cordGroup hw hK
  obtain ⟨χ, hχ⟩ := h _ t k E hk hl
  refine ⟨x, t, hp, hD, χ, ?_⟩
  rwa [show lowestProduct hD = _ from
    funext₂ fun x y => lowestProduct_eq_extendProduct hD x y]

end LinkChoices

namespace Thin

variable {n m : ℕ} {r z : Fin n → ℝ → ℝ} {ε : ℝ} {σ : ZMod (2 * m) → Equiv.Perm (Fin n)}
  {K : SpaceKnot} {N : SlicedChord n m → ReebChord K} {N' : AxisChord n m → LinkChord K 0}
  {X : Type} {k : ℕ}

/-- The pure chords of one degree with their names. -/
private def pureEquiv (h : IsNaming r z ε σ N) (g : X → SlicedChord n m) (hg : Function.Injective g)
    (hk : ∀ y, y.degree = k ↔ y ∈ Set.range g) : X ≃ PureChord K 0 k :=
  (Equiv.ofInjective (fun x => (N (g x)).toLinkChord 0)
    (ReebChord.toLinkChord_injective.comp (h.bijective.injective.comp hg))).trans
    (.subtypeEquivRight fun c => by
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨ReebChord.isPure_toLinkChord _, (ReebChord.degree_toLinkChord _).trans
          ((h.degree _).trans ((hk _).2 ⟨x, rfl⟩))⟩
      · rintro ⟨hc, hd⟩
        obtain ⟨y, hy⟩ := h.bijective.surjective (c.toReebChord hc)
        have hy' : (N y).toLinkChord 0 = c := congrArg (ReebChord.toLinkChord 0) hy
        obtain ⟨x, rfl⟩ := (hk y).1 (by
          rw [← h.degree, ← ReebChord.degree_toLinkChord (p := 0), hy', hd])
        exact ⟨x, hy'⟩)

/-- The mixed chords of one kind and degree with their names. -/
private def mixedEquiv (h : IsAxisNaming r z ε σ N') {P : LinkChord K 0 → Prop}
    (hP : ∀ c, P c → ¬ c.IsPure) (g : X → AxisChord n m) (hg : Function.Injective g)
    (hk : ∀ y, P (N' y) ∧ y.degree = k ↔ y ∈ Set.range g) : X ≃ {c // P c ∧ c.degree = k} :=
  (Equiv.ofInjective (fun x => N' (g x)) (h.injective.comp hg)).trans
    (.subtypeEquivRight fun c => by
      constructor
      · rintro ⟨x, rfl⟩
        exact h.degree _ ▸ (hk _).2 ⟨x, rfl⟩
      · rintro ⟨hc, hd⟩
        obtain ⟨y, rfl⟩ := h.surjective c (hP c hc)
        obtain ⟨x, rfl⟩ := (hk y).1 ⟨hc, (h.degree y).symm.trans hd⟩
        exact ⟨x, rfl⟩)

/-- The names of the chords that enter in the triple of a thin knot and a point of its axis. -/
def axisNames (hK : ∀ s, K 0 s ≠ 0) (h : IsNaming r z ε σ N) (h' : IsAxisNaming r z ε σ N') :
    AxisNames n m (PureChord K 0 0) (PureChord K 0 1) (ToKnotChord K 0 0) (ToKnotChord K 0 1)
      (FromKnotChord K 0 1) (FromKnotChord K 0 2) :=
  have hno {x : Phase} (hx : x ∈ unitFibre 0) : x ∉ unitConormal K := fun ⟨s, hs, _⟩ =>
    hK s (hs.trans hx.1)
  have hto (c : LinkChord K 0) (hc : c.IsToKnot) : ¬ c.IsPure := fun h => hno hc.1 h.1
  have hfrom (c : LinkChord K 0) (hc : c.IsFromKnot) : ¬ c.IsPure := fun h => hno hc.2 h.2
  have hto' (y : AxisChord n m) : (N' y).IsToKnot ↔ y.IsTo :=
    ⟨fun hy => by_contra fun h => hno hy.1 (h'.isFromKnot y h).1.1, fun h => (h'.isToKnot y h).1⟩
  have hfrom' (y : AxisChord n m) : (N' y).IsFromKnot ↔ ¬ y.IsTo :=
    ⟨fun hy h => hno hy.2 (h'.isToKnot y h).1.2, fun h => (h'.isFromKnot y h).1⟩
  { short := pureEquiv h (fun x => .a x.1 x.2) (fun _ _ e => by simpa [Prod.ext_iff] using e)
      fun y => by rcases y with _ | _ | _ | _ <;> simp [SlicedChord.degree]
    pure := pureEquiv h (Sum.elim (fun x => .b x.1 x.2) fun x => .c x.1 x.2.1 x.2.2)
      (by rintro (_ | _) (_ | _) e <;> simp_all [Prod.ext_iff])
      fun y => by rcases y with _ | _ | _ | _ <;> simp [SlicedChord.degree]
    toNarrow := mixedEquiv h' hto (fun x => .toNarrow x.1 x.2)
      (fun _ _ e => by simpa [Prod.ext_iff] using e)
      fun y => by rcases y with _ | _ | _ | _ <;> simp [hto', AxisChord.degree, AxisChord.IsTo]
    toWide := mixedEquiv h' hto (fun x => .toWide x.1 x.2)
      (fun _ _ e => by simpa [Prod.ext_iff] using e)
      fun y => by rcases y with _ | _ | _ | _ <;> simp [hto', AxisChord.degree, AxisChord.IsTo]
    fromNarrow := mixedEquiv h' hfrom (fun x => .fromNarrow x.1 x.2)
      (fun _ _ e => by simpa [Prod.ext_iff] using e)
      fun y => by rcases y with _ | _ | _ | _ <;> simp [hfrom', AxisChord.degree, AxisChord.IsTo]
    fromWide := mixedEquiv h' hfrom (fun x => .fromWide x.1 x.2)
      (fun _ _ e => by simpa [Prod.ext_iff] using e)
      fun y => by rcases y with _ | _ | _ | _ <;> simp [hfrom', AxisChord.degree, AxisChord.IsTo] }

end Thin

end KnotContact

end
