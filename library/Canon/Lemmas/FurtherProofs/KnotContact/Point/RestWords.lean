/-
Products at the ends of the blocks, from the words of their discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.EnhancedCounts
import Canon.Lemmas.FurtherProofs.KnotContact.Point.LeibnizWords
import Canon.Lemmas.FurtherProofs.KnotContact.Point.NearTrails
import Canon.Lemmas.FurtherProofs.KnotContact.Point.RestClasses
import Canon.Lemmas.FurtherProofs.KnotContact.Point.ShortMultiples

/-!
# Products at the ends of the blocks

For structures near the model the words of discs are those of buildings of discs of the model.  So
the product of a chord from the origin with one back to it, both at the end of a block, is a sum of
multiples of `1` and the meridian, or a multiple of the short chord between their ends.

## Main results

* `KnotContact.Thin.AxisKnot.eventually_rest_words`: the words of the discs.
* `KnotContact.Thin.AxisKnot.eventually_hasShortMultiples`: the products.
-/

open Filter Set Topology Braid Multiplicative

noncomputable section

namespace KnotContact.Thin

open NgDGA LinkCoordinates

variable {n m M q : ℕ}

/-- **The words of products at the ends of the blocks**, for structures near the model. -/
theorem AxisKnot.eventually_rest_words (n : ℕ) {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (b c : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ β : Blocks n, β.length = M → ∀ A : AxisKnot n (M * q), A.IsThin β q δ b c ε →
      HasMorseLinkChords A.knot 0 → (∀ s, ‖A.knot 0 s‖ < 2) →
      ∀ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure →
      (∀ j, IsCylindrical (J j)) → ∀ᶠ N in atTop, ∀ s i j, q ∣ s.val →
      ∀ E : LinkDisc A.knot 0 (J N),
      IsProductDisc (A.axisName (.toNarrow s i)) (A.axisName (.fromNarrow s j)) E →
      ∀ (l : ℕ) (_ : l + 1 = E.arity) (γ : Fin (l + 1) → Multiplicative (ℤ × ℤ))
        (x : Fin l → {c : LinkChord A.knot 0 // c.IsPure}),
      E.HasKnotWord A.coordinates.normal A.coord 0 γ x → (∀ k, (x k).1.degree = 0) →
      (l = 0 ∧ i = j ∧ (γ 0 = 1 ∨ γ 0 = ofAdd (0, 1))) ∨
      l = 1 ∧ ∃ h : i ≠ j, (∀ k, (x k).1 = (A.name (.a s ⟨(i, j), h⟩)).toLinkChord 0) ∧
        ∀ k, γ k = 1 := by
  filter_upwards [eventually_rest_classes n hM hδ b c] with q hq
  have hfin : {β : Blocks n | β.length = M}.Finite := List.finite_length_eq _ M
  filter_upwards [(eventually_all_finite hfin).2 fun β hβ => hq β hβ]
    with ε hε β hβ A hA hnd hR J hJ hJn
  filter_upwards [hJ.eventually_isModelTrail hJn hnd (fun s => by linarith [hR s])
    hA.continuous_angle hA.hasAngle fun c => (hA.isChordFraming c).2.1]
    with N hN s i j hs E hE l hl γ x hw hdeg
  obtain ⟨⟨hto, h0, h1, h2, h3⟩, htop, hlast, hpure, -⟩ := hE
  obtain ⟨a, ha⟩ := (E.isFramedDisc hA.isChordFraming).exists_hasClasses E.puncture_strictMono
  have hw' := E.hasKnotWord hA.isEndCoordinates hA.isChordFraming ha (lo := 0) (m := l) (by omega)
    (b := x) hw.2.1 hto.2
  obtain ⟨hγ, -⟩ := hw.eq hw'
  have htrail := hN (E.top, false) E.arity (fun i => (E.chord i, E.isPositive i)) a (fun i hi => by
    have h4 : (i : ℕ) = E.arity - 1 := by
      by_contra h4
      exact Bool.false_ne_true ((h3 i (by omega)).symm.trans hi)
    have h5 : i = ⟨E.arity - 1, Nat.sub_lt h0 one_pos⟩ := Fin.ext h4
    subst h5
    refine ⟨h2, fun j hj => ?_⟩
    have h5 : (j : ℕ) < E.arity - 1 := by
      have h6 : (j : ℕ) ≠ E.arity - 1 := fun h => hj (Fin.ext h)
      omega
    exact ⟨h5, h3 j h5, hpure j (by omega)⟩) ⟨_, _, E.isDisc, ha⟩
  have key {k : ℕ} (hk : l + 1 = k) (e : Fin k → LinkChord A.knot 0 × Bool)
      (a : Fin (k + 1) → Fin 3 → ℤ) {G} (h : IsModelTrail n A.angle A.framing (E.top, false)
        (List.ofFn fun i => (∑ j ∈ Finset.Iic i.castSucc,
          arcChange (fun v => ((n * v 0, A.angle v) : ℝ × ℝ))
            (fun x => (endFraming A.framing x).left) (fun x => (endFraming A.framing x).right)
            (E.top, false) e a j, e i)) G) :
      IsModelTrail n A.angle A.framing (E.top, false)
        (List.ofFn fun i : Fin (l + 1) => (∑ j ∈ Finset.Iic i.castSucc,
          arcChange (fun v => ((n * v 0, A.angle v) : ℝ × ℝ))
            (fun x => (endFraming A.framing x).left) (fun x => (endFraming A.framing x).right)
            (E.top, false) (fun i => e (Fin.cast hk i))
            (fun j => a (Fin.cast (congrArg (· + 1) hk) j)) j, e (Fin.cast hk i))) G := by
    subst hk
    exact h
  have hx (k : Fin l) : E.isPositive (Fin.cast hl k.castSucc) = false ∧
      E.chord (Fin.cast hl k.castSucc) = x k := by
    have h4 := hw.2.1 k
    simp only [zero_add] at h4
    exact h4
  have hγ' (k : Fin (l + 1)) : γ k = ofAdd (a (Fin.cast (congrArg (· + 1) hl) k.castSucc) 0,
      a (Fin.cast (congrArg (· + 1) hl) k.castSucc) 1) := by
    rw [hγ]
    exact congrArg (fun i => ofAdd (a i 0, a i 1)) (Fin.ext (Nat.zero_add _))
  obtain ⟨rfl, rfl, h4, h5⟩ | ⟨rfl, h, h4, h5⟩ := hε β hβ A hA hnd hR s i j hs l _ _ _
    (htop ▸ key hl _ _ htrail) (fun k => by
      obtain ⟨h4, h5⟩ := hx k
      exact ⟨h5 ▸ (x k).2, h4, h5 ▸ hdeg k⟩)
    (Prod.ext (hlast _ (by simpa using hl)) (by
      rw [show Fin.cast hl (Fin.last l) = ⟨E.arity - 1, by omega⟩ from Fin.ext (by simp [← hl])]
      exact h1))
  · refine .inl ⟨rfl, rfl, ?_⟩
    rw [hγ' 0]
    obtain h5 | h5 := h5
    · exact .inl (congrArg ofAdd (Prod.ext h4 h5))
    · exact .inr (congrArg ofAdd (Prod.ext h4 h5))
  · refine .inr ⟨rfl, h, fun k => (hx k).2.symm.trans (h4 k), fun k => ?_⟩
    exact (hγ' k).trans (congrArg ofAdd (Prod.ext (h5 k).1 (h5 k).2))

/-- **Products at the ends of the blocks**, for structures near the model: that of two chords that
end at one strand is a sum of multiples of `1` and the meridian.  Otherwise it is a multiple of the
short chord between their strands. -/
theorem AxisKnot.eventually_hasShortMultiples (n : ℕ) {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (b c : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ β : Blocks n, β.length = M → ∀ (A : AxisKnot n (M * q)) (hA : A.IsThin β q δ b c ε),
      HasMorseLinkChords A.knot 0 → (∀ s, ‖A.knot 0 s‖ < 2) →
      ∀ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure →
      ∀ hJ : ∀ j, IsRegularLinkStructure A.knot 0 (J j), ∀ᶠ j in atTop,
      ∀ (C : LinkCaps A.knot 0 (J j)) (hD : (hA.data (hJ j) C).HasFiniteCounts), ∃ x y z,
        (LinkChoices.tripleValues hD).HasShortMultiples hA.names q x y z := by
  filter_upwards [eventually_rest_words n hM hδ b c] with q hq
  filter_upwards [hq] with ε hε β hβ A hA hnd hR J hJ hreg
  filter_upwards [hε β hβ A hA hnd hR J hJ fun j => (hreg j).cylindrical] with N hN C hD
  let T := LinkChoices.tripleValues hD
  have h1 s i (hs : q ∣ s.val) : ∃ x y : ℤ, x • 1 + y • classElement (ofAdd (0, 1)) =
      T.product (hA.names.toNarrow (s, i)) (hA.names.fromNarrow (s, i)) := by
    refine AddSubgroup.mem_closure_pair.1 (LinkChoices.product_mem (hD := hD) _ _
      fun E hE l hl γ e hw => ?_)
    obtain ⟨rfl, -, h1⟩ | ⟨-, h1, -⟩ := hN s i i hs E hE l hl γ _ hw fun k => (e k).2.2
    · have h2 : alternatingWord γ e = .inl (γ 0) := by simp [alternatingWord]
      obtain h1 | h1 := h1
      · exact AddSubgroup.subset_closure (.inl (by rw [h2, h1, map_one, wordElement, map_one]))
      · exact AddSubgroup.subset_closure (.inr (by rw [h2, h1]; rfl))
    · exact absurd rfl h1
  have h2 s p (hs : q ∣ s.val) : ∃ z : ℤ, z • wordElement (chordLetter (hA.names.short (s, p))) =
      T.product (hA.names.toNarrow (s, p.1.1)) (hA.names.fromNarrow (s, p.1.2)) := by
    refine AddSubgroup.mem_zmultiples_iff.1 (LinkChoices.product_mem (hD := hD) _ _
      fun E hE l hl γ e hw => ?_)
    obtain ⟨-, h1, -⟩ | ⟨rfl, h1, h2, h3⟩ := hN s _ _ hs E hE l hl γ _ hw fun k => (e k).2.2
    · exact absurd h1 p.2
    · have h4 : e 0 = hA.names.short (s, p) := Subtype.ext (h2 0)
      have h5 : alternatingWord γ e = chordLetter (hA.names.short (s, p)) := by
        simp only [alternatingWord, h3, h4, map_one, one_mul, List.ofFn_succ, List.ofFn_zero,
          List.prod_singleton, mul_one]
        rfl
      exact h5 ▸ AddSubgroup.mem_zmultiples _
  choose! x y h1 using h1
  choose! z h2 using h2
  exact ⟨x, y, z, fun s i hs => (h1 s i hs).symm, fun s p hs => (h2 s p hs).symm⟩

end KnotContact.Thin

end
