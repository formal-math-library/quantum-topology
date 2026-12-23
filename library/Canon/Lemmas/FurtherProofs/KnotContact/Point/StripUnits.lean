/-
Strips between neighbouring mixed chords of a thin knot round the origin.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.StripNumbers
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MixedPlaces
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MixedUnits
import Canon.Lemmas.FurtherProofs.KnotContact.Point.RoomKnots

/-!
# Units of strips for thin knots round the origin

The chords between the origin and one strand of a thin knot lie at its wide and its narrow slices.
The strips between two neighbours among them stay over the room between their slices.  There the
thin knot agrees with another knot, which can be moved so that the two chords cancel.  So the number
of these strips is a unit.

## Main result

* `KnotContact.Thin.AxisKnot.eventually_exists_mixedRelations`: so the chords between the knot and
  the origin have the relations of a triple.
-/

open Braid Filter Set Topology

noncomputable section

namespace KnotContact

variable {K K' : SpaceKnot} {p x : Space} {s : Bool} {U : Set Space}

/-- The chord goes to the knot if `s` holds, and else from it, and it meets the knot at `x`. -/
private def LinkChord.MeetsAt (c : LinkChord K p) (s : Bool) (x : Space) : Prop :=
  bif s then c.IsToKnot ∧ c.finish.1 = x else c.IsFromKnot ∧ c.start.1 = x

namespace LinkChord.MeetsAt

variable {c d : LinkChord K p}

private theorem eq (hc : c.MeetsAt s x) (hd : d.MeetsAt s x) : c = d := by
  cases s with
  | true => exact Thin.eq_of_finish hc.1 hd.1 (hc.2.trans hd.2.symm)
  | false =>
    have h1 := Thin.eq_of_finish hc.1.reverse hd.1.reverse (by
      rw [finish_reverse, finish_reverse]
      exact hc.2.trans hd.2.symm)
    rw [← c.reverse_reverse, h1, reverse_reverse]

private theorem isOver (hc : c.MeetsAt s x) (hp : p ∈ U) (hx : x ∈ U) : c.IsOver U := by
  cases s with
  | true => exact ⟨mem_of_eq_of_mem hc.1.1.1 hp, mem_of_eq_of_mem hc.2 hx⟩
  | false => exact ⟨mem_of_eq_of_mem hc.2 hx, mem_of_eq_of_mem hc.1.2.1 hp⟩

private theorem start_or_finish (hc : c.MeetsAt s x) : c.start.1 = x ∨ c.finish.1 = x := by
  cases s with
  | true => exact .inr hc.2
  | false => exact .inl hc.2

private theorem ne (hK : ∀ t, K 0 t ≠ p) (hc : c.MeetsAt s x) : x ≠ p := by
  cases s with
  | true =>
    obtain ⟨t, ht, -⟩ := hc.1.2
    exact hc.2 ▸ ht ▸ hK t
  | false =>
    obtain ⟨t, ht, -⟩ := hc.1.1
    exact hc.2 ▸ ht ▸ hK t

private theorem start_mem (hK : ∀ t, K 0 t ≠ p) (hc : c.MeetsAt s x) :
    c.start ∈ unitConormal K ↔ s = false := by
  cases s with
  | true => exact iff_of_false (fun ⟨t, ht, _⟩ => hK t (ht.trans hc.1.1.1)) (by simp)
  | false => exact iff_of_true hc.1.1 rfl

private theorem not_isPure (hK : ∀ t, K 0 t ≠ p) (hc : c.MeetsAt s x) : ¬ c.IsPure := by
  intro h
  cases s with
  | true => exact absurd ((hc.start_mem hK).1 h.1) (by simp)
  | false =>
    obtain ⟨t, ht, -⟩ := h.2
    exact hK t (ht.trans hc.1.2.1)

private theorem carry (h : AgreesOver U K K') (hK' : ∀ t, K' 0 t ≠ p) (hU : c.IsOver U)
    (hc : c.MeetsAt s x) : (c.carry h hU).MeetsAt s x := by
  cases s with
  | true => exact ⟨(c.isToKnot_carry h hK' hU).2 hc.1, hc.2⟩
  | false => exact ⟨(c.isFromKnot_carry h hK' hU).2 hc.1, hc.2⟩

/-- A chord between a point and a knot meets the knot somewhere. -/
private theorem of_not_isPure (hc : ¬ c.IsPure) (hx : x ≠ p) (h : c.start.1 = x ∨ c.finish.1 = x) :
    ∃ s, c.MeetsAt s x := by
  obtain h1 | h1 := c.isPure_or.resolve_left hc
  · exact ⟨true, h1, h.resolve_left fun h2 => hx (h2.symm.trans h1.1.1)⟩
  · exact ⟨false, h1, h.resolve_right fun h2 => hx (h2.symm.trans h1.2.1)⟩

end LinkChord.MeetsAt

namespace Thin

variable {n m : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- The strips between chords at neighbouring slices are over the room between these. -/
private theorem eventually_isOver_room (hm : 0 < m) (h : IsSliced m ρ r z)
    (hρ : ∀ i j, ρ.SameCycle i j) (hr : ∀ i, IsWave m (r i))
    (hz : ∀ i j t, Real.sin (2 * m * t) = 0 → z i t + z j (t + Real.pi) ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (i : Fin n) (k : ℤ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ K₀ : SpaceKnot, IsKnot r z ε K₀ → ∀ K : SpaceKnot,
      conormalCone K = conormalCone K₀ →
      ∀ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure →
      (∀ l, IsCylindrical (J l)) → ∀ᶠ l in atTop, ∀ (b a : LinkChord K 0) (s : Bool) (j j' : ℤ),
        s(j, j') = s(k, k + 1) → b.MeetsAt s (point r z ε i (j * (Real.pi / (2 * m)))) →
        a.MeetsAt s (point r z ε i (j' * (Real.pi / (2 * m)))) →
        ∀ D : LinkDisc K 0 (J l), D.IsStrip b a → D.IsOver ({0} ∪ point r z ε i ''
          Ioo (k * (Real.pi / (2 * m)) - δ) ((k + 1) * (Real.pi / (2 * m)) + δ)) := by
  filter_upwards [h.eventually_isOver_strip hm hρ hr hz hδ] with ε hε K₀ hK₀ K hK J hJ hJc
  filter_upwards [hε K₀ hK₀ K hK J hJ hJc] with l hl b a s j j' hj hb ha D hD
  have hπ : 0 < Real.pi / (2 * m) := by positivity
  have h1 : (k : ℝ) * (Real.pi / (2 * m)) ≤ (k + 1) * (Real.pi / (2 * m)) := by linarith
  obtain ⟨rfl, hD1, hD2⟩ := hD
  have h2 := hl D (fun j => (hD2 j).2) hD1 i (j * (Real.pi / (2 * m))) (j' * (Real.pi / (2 * m)))
    ?_ ?_
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 hj <;> push_cast at h2 <;>
      simpa only [min_eq_left h1, max_eq_right h1, min_eq_right h1, max_eq_left h1] using h2
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 hj <;> push_cast <;>
      rw [abs_eq hπ.le] <;> grind
  · cases s with
    | true => exact .inl ⟨hb.1, hb.2, fun i => (hD2 i).1 ▸ ha⟩
    | false => exact .inr ⟨hb.1, hb.2, fun i => (hD2 i).1 ▸ ha⟩

/-- **The strips in one room are units**, if the structures are also regular for the knot of this
room. -/
private theorem eventually_isUnit_room (hm : 2 ≤ m) (h : IsSliced m ρ r z)
    (hρ : ∀ i j, ρ.SameCycle i j) (hr : ∀ i, IsWave m (r i))
    (hz : ∀ i j t, Real.sin (2 * m * t) = 0 → z i t + z j (t + Real.pi) ≠ 0) (i : Fin n) (k : ℤ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ K' : SpaceKnot, (HasMorseLinkChords K' 0 ∧
        HasSimpleLines (unitConormal K' ∪ unitFibre 0) ∧ ∀ s, ‖K' 0 s‖ < 2) ∧
      ∀ K : SpaceKnot, IsKnot r z ε K → ∀ J : ℕ → Phase → Phase →L[ℝ] Phase,
      StructureTendsto 3 J modelStructure → (∀ l, IsRegularLinkStructure K' 0 (J l)) →
      ∀ᶠ l in atTop, ∀ D : LinkChoices K, D.point = 0 → D.acs = J l →
        ∀ (b a : LinkChord K D.point) (s : Bool) (j j' : ℤ), s(j, j') = s(k, k + 1) →
        b.MeetsAt s (point r z ε i (j * (Real.pi / (2 * m)))) →
        a.MeetsAt s (point r z ε i (j' * (Real.pi / (2 * m)))) → a.IsLowest →
        ∀ N, IsStripNumber D.acs D.cap (insertedCocap D.cap D.cocap) b a N → IsUnit N := by
  have hm0 : 0 < m := by omega
  obtain ⟨δ, R, Z, hδ, hRZ, hR, hZ, hroom, hε⟩ := h.exists_roomKnot hm hρ i (hr i) k
  filter_upwards [hε, eventually_isOver_room hm0 h hρ hr hz hδ i k,
    eventually_isOver_room hm0 hRZ (fun i j => by rw [Subsingleton.elim i j]) (fun _ => hR)
      (fun _ _ => hZ) hδ 0 k]
    with ε ⟨K₀, K', L₁, L₂, hK₀, _, hK', hp, hl, hK'₂, _, hU, hw, hL⟩ h1 h2
  refine ⟨K', ⟨hp, hl, hK'₂⟩, fun K hK J hJ hJr => ?_⟩
  filter_upwards [h1 K hK K rfl J hJ fun l => (hJr l).cylindrical,
    h2 K₀ hK₀ K' hK' J hJ fun l => (hJr l).cylindrical]
    with l h1 h2 D hD hD' b a s j j' hj hb ha ha₀ N hN
  obtain ⟨U, hU₀⟩ : ∃ U, U = {0} ∪ point r z ε i ''
    Ioo (k * (Real.pi / (2 * m)) - δ) ((k + 1) * (Real.pi / (2 * m)) + δ) := ⟨_, rfl⟩
  obtain ⟨hKK', hK'K⟩ := hU K hK U hU₀
  have h0 : (0 : Space) ∈ U := hU₀ ▸ .inl rfl
  have hmem {j : ℤ} (hj : j = k ∨ j = k + 1) : (j : ℝ) * (Real.pi / (2 * m)) ∈
      Ioo (k * (Real.pi / (2 * m)) - δ) ((k + 1) * (Real.pi / (2 * m)) + δ) := by
    have hπ : 0 < Real.pi / (2 * m) := by positivity
    obtain rfl | rfl := hj <;> push_cast <;> constructor <;> linarith
  have hpt {t : ℝ}
      (ht : t ∈ Ioo (k * (Real.pi / (2 * m)) - δ) ((k + 1) * (Real.pi / (2 * m)) + δ)) :
      point (fun _ => R) (fun _ => Z) ε (0 : Fin 1) t = point r z ε i t := by
    rw [point, point, (hroom t ht).1, (hroom t ht).2]
  have hU' : U = {0} ∪ point (fun _ => R) (fun _ => Z) ε (0 : Fin 1) ''
      Ioo (k * (Real.pi / (2 * m)) - δ) ((k + 1) * (Real.pi / (2 * m)) + δ) := by
    rw [hU₀, image_congr fun t ht => hpt ht]
  have hj₀ : (j = k ∨ j = k + 1) ∧ (j' = k ∨ j' = k + 1) := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 hj <;> simp
  have hPU {j : ℤ} (hj : j = k ∨ j = k + 1) : point r z ε i (j * (Real.pi / (2 * m))) ∈ U :=
    hU₀ ▸ .inr ⟨_, hmem hj, rfl⟩
  have hp' := (hJr l).notMem
  obtain ⟨_, _, hreg, _, _, _, cap, _, cocap, _⟩ := D
  dsimp only at *
  subst hD hD'
  have hb' := hb.isOver h0 (hPU hj₀.1)
  have hb₁ := hb.carry hKK' hp' hb'
  have ha' := ha.isOver h0 (hPU hj₀.2)
  have ha₁ := ha.carry hKK' hp' ha'
  refine LinkChoices.isUnit_of_agreesOver hKK' hK'K (hJr l) (fun D' h N => hw D' h _) hb' ha'
    ha₀ ((hL (a.carry hKK' ha') (ha₁.not_isPure hp')).2 ⟨j', hj₀.2, ?_⟩)
    (fun c hc hcL hcd hcs => ?_) (fun E hE => hU₀ ▸ h1 b a s j j' hj hb ha E hE) (fun E hE => ?_) hN
  · exact ha₁.start_or_finish
  · -- the chord `a` has another degree
    obtain ⟨j₁, hj₁, h3⟩ := (hL c hc).1 hcL
    have key {d : LinkChord K 0} {j₂ : ℤ}
        (hd : d.MeetsAt s (point r z ε i (j₂ * (Real.pi / (2 * m))))) (hd' : d.IsOver U)
        (h4 : j₁ = j₂) : c = d.carry hKK' hd' := by
      subst h4
      obtain ⟨s', hs'⟩ := LinkChord.MeetsAt.of_not_isPure hc (hd.ne hreg.notMem) h3
      obtain rfl : s' = s := (by decide : ∀ u v : Bool, (u = false ↔ v = false) → u = v) _ _
        ((hs'.start_mem hp').symm.trans (hcs.trans (ha.start_mem hreg.notMem)))
      exact hs'.eq (hd.carry hKK' hp' hd')
    have h4 : j₁ = j ∨ j₁ = j' := by
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 hj
      exacts [hj₁, hj₁.symm]
    obtain h4 | h4 := h4
    · exact key hb hb' h4
    · rw [key ha ha' h4, a.degree_carry hKK' hp'] at hcd
      omega
  · rw [hU']
    exact h2 _ _ s j j' hj (by rwa [hpt (hmem hj₀.1)]) (by rwa [hpt (hmem hj₀.2)]) E hE

/-- A narrow slice beside a wide one, as a place on the same strand. -/
private theorem exists_neighbour {β : Blocks n} {q : ℕ} (hm : β.length * q = m) (hm0 : 0 < m)
    (h : IsConfLoop (β.slot β.length) r z) (s : ZMod (2 * m)) (i : Fin n) (v : Bool) :
    ∃ k j j' : ℤ, s(j, j') = s(k, k + 1) ∧ wideAngle s = j * (Real.pi / (2 * m)) ∧
      ∀ ε, point r z ε (β.strandAt q (β.placeAt q s i v).1 (β.placeAt q s i v).2)
          (narrowAngle (β.placeAt q s i v).1) =
        point r z ε (β.strandAt q s i) (j' * (Real.pi / (2 * m))) := by
  have h1 : wideAngle s = (2 * s.val + 2 : ℤ) * (Real.pi / (2 * m)) := by
    rw [wideAngle]
    push_cast
    rfl
  cases v with
  | false =>
    refine ⟨2 * s.val + 1, 2 * s.val + 2, 2 * s.val + 1, ?_, h1, fun ε => ?_⟩
    · rw [add_assoc, Sym2.eq_swap]
      norm_num
    · rw [Blocks.placeAt, narrowAngle]
      push_cast
      rfl
  | true =>
    refine ⟨2 * s.val + 2, 2 * s.val + 2, 2 * s.val + 3, ?_, h1, fun ε => ?_⟩
    · norm_num [add_assoc]
    · obtain ⟨k, hk, hk'⟩ := (Blocks.HasNumber.next (i₀ := β.strandAt q s i)
        (T := wideAngle s + Real.pi / (2 * m)) (s := s) (a := i) (g := Real.pi / (2 * m)) hm hm0).2
          ⟨0, by simp, by simp⟩
      have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
      rw [Blocks.placeAt, ← hk', ← point_add h]
      refine congrArg _ ?_
      rw [wideAngle, wideAngle] at hk
      rw [narrowAngle]
      push_cast
      field_simp at hk ⊢
      linarith

/-- The chords of a thin knot and the origin meet the knot at their feet. -/
private theorem IsAxisNaming.meetsAt {ε : ℝ} {σ : ZMod (2 * m) → Equiv.Perm (Fin n)}
    {N : AxisChord n m → LinkChord K 0} (h : IsAxisNaming r z ε σ N) (x : AxisChord n m) {s : Bool}
    (hs : s = true ↔ x.IsTo) : (N x).MeetsAt s (point r z ε (x.foot σ).1 (x.foot σ).2) := by
  cases s with
  | true => exact h.isToKnot x (hs.1 rfl)
  | false => exact h.isFromKnot x fun hx => by simpa using hs.2 hx

namespace AxisKnot

/-- **The strips between neighbouring chords** on one strand are units, if the structures are also
regular for finitely many further knots. -/
private theorem eventually_isUnit_strip {M q : ℕ} (hm : 2 ≤ M * q) {β : Blocks n}
    (hβ : β.IsClosed M) (δ b c : ℝ) (s : ZMod (2 * (M * q))) (i : Fin n) (v : Bool) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ S : Set SpaceKnot, S.Finite ∧
      (∀ K ∈ S, HasMorseLinkChords K 0 ∧
        HasSimpleLines (unitConormal K ∪ unitFibre 0) ∧ ∀ s, ‖K 0 s‖ < 2) ∧
      ∀ (A : AxisKnot n (M * q)) (hA : A.IsThin β q δ b c ε) (J : ℕ → Phase → Phase →L[ℝ] Phase),
        StructureTendsto 3 J modelStructure → (∀ j, ∀ K ∈ S, IsRegularLinkStructure K 0 (J j)) →
        ∀ hJ : ∀ j, IsRegularLinkStructure A.knot 0 (J j), ∀ᶠ j in atTop,
        ∀ (C : LinkCaps A.knot 0 (J j)) (hD : (hA.data (hJ j) C).HasFiniteCounts),
          IsUnit ((forgetClasses ((LinkChoices.tripleValues hD).toKnot (hA.names.toWide (s, i))
            (hA.names.toNarrow (β.placeAt q s i v)))).coeff 1) ∧
          IsUnit ((forgetClasses ((LinkChoices.tripleValues hD).fromKnot
            (hA.names.fromWide (s, i)) (hA.names.fromNarrow (β.placeAt q s i v)))).coeff 1) := by
  by_cases h : IsSliced (M * q) (β.slot β.length) (ripple (M * q) b (b ^ 2) (β.radius δ))
      (ripple (M * q) b 0 fun i θ => β.height δ i θ + c) ∧
    (∀ i, IsWave (M * q) (ripple (M * q) b (b ^ 2) (β.radius δ) i)) ∧
    ∀ i j θ, Real.sin (2 * (M * q : ℕ) * θ) = 0 →
      ripple (M * q) b 0 (fun i θ => β.height δ i θ + c) i θ +
        ripple (M * q) b 0 (fun i θ => β.height δ i θ + c) j (θ + Real.pi) ≠ 0
  swap
  · exact .of_forall fun ε => ⟨∅, finite_empty, by simp, fun A hA =>
      absurd ⟨hA.isSliced, hA.isWave, hA.height_add_ne_zero⟩ h⟩
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨k, j, j', hj, hs, hv⟩ := exists_neighbour (by rw [hβ.length_eq]) (by omega)
    h1.toIsConfLoop s i v
  filter_upwards [eventually_isUnit_room hm h1 (by rw [hβ.length_eq]; exact hβ.sameCycle) h2 h3
    (β.strandAt q s i) k] with ε ⟨K', hK', hε⟩
  refine ⟨{K'}, finite_singleton _, by simpa using hK', fun A hA J hJ hJ' hJr => ?_⟩
  filter_upwards [hε A.knot ⟨_, hA.knot_eq⟩ J hJ fun l => hJ' l _ rfl] with l hl C hD
  have hN := hA.isAxisNaming.meetsAt
  exact ⟨hl _ rfl rfl _ _ true j j' hj (hs ▸ hN (.toWide s i) (by simp [AxisChord.IsTo]))
      (hv ε ▸ hN (.toNarrow _ _) (by simp [AxisChord.IsTo])) (.inl (hA.names.toNarrow _).2) _
      (LinkChoices.isStripNumber_dB hD _ _),
    hl _ rfl rfl _ _ false j j' hj (hs ▸ hN (.fromWide s i) (by simp [AxisChord.IsTo]))
      (hv ε ▸ hN (.fromNarrow _ _) (by simp [AxisChord.IsTo])) (.inr (hA.names.fromNarrow _).2) _
      (LinkChoices.isStripNumber_dC hD _ _)⟩

/-- **The relations of the chords between a thin knot and the origin**, for structures that are also
regular for finitely many further knots. -/
theorem eventually_exists_mixedRelations (n : ℕ) {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (b c : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∃ S : Set SpaceKnot, S.Finite ∧ (∀ K ∈ S, HasMorseLinkChords K 0 ∧
        HasSimpleLines (unitConormal K ∪ unitFibre 0) ∧ ∀ s, ‖K 0 s‖ < 2) ∧
      ∀ β : Blocks n, β.IsClosed M → ∀ (A : AxisKnot n (M * q)) (hA : A.IsThin β q δ b c ε),
      HasMorseLinkChords A.knot 0 → (∀ s, ‖A.knot 0 s‖ < 2) →
      ∀ J : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto 3 J modelStructure →
      (∀ j, ∀ K ∈ S, IsRegularLinkStructure K 0 (J j)) →
      ∀ hJ : ∀ j, IsRegularLinkStructure A.knot 0 (J j), ∀ᶠ j in atTop,
      ∀ (C : LinkCaps A.knot 0 (J j)) (hD : (hA.data (hJ j) C).HasFiniteCounts),
        ∃ σ, HasMixedRelations hA.names (A.choice β σ) β q (LinkChoices.tripleValues hD) := by
  filter_upwards [eventually_hasMixedRelations n hM hδ b c, eventually_ge_atTop 2] with q hrel hq
  have hm : 2 ≤ M * q := hq.trans (Nat.le_mul_of_pos_left q hM)
  have : NeZero (2 * (M * q)) := ⟨by omega⟩
  have : Finite {β : Blocks n // β.IsClosed M} :=
    ((List.finite_length_eq _ M).subset fun β hβ => hβ.length_eq).to_subtype
  filter_upwards [hrel, eventually_all.2 fun β : {β : Blocks n // β.IsClosed M} => eventually_all.2
    fun s => eventually_all.2 fun i => eventually_all.2 fun v =>
      eventually_isUnit_strip hm β.2 δ b c s i v] with ε hrel hε
  choose S hS hS' hε using hε
  refine ⟨⋃ β, ⋃ s, ⋃ i, ⋃ v, S β s i v, finite_iUnion fun β => finite_iUnion fun s =>
    finite_iUnion fun i => finite_iUnion (hS β s i), fun K hK => ?_,
    fun β hβ A hA hp hR J hJ hJ' hJr => ?_⟩
  · simp only [mem_iUnion] at hK
    obtain ⟨β, s, i, v, hK⟩ := hK
    exact hS' β s i v K hK
  · filter_upwards [hrel β hβ A hA hp hR J hJ hJr, eventually_all.2 fun s => eventually_all.2
      fun i => eventually_all.2 fun v => hε ⟨β, hβ⟩ s i v A hA J hJ (fun j K hK => hJ' j K (by
        simp only [mem_iUnion]
        exact ⟨_, s, i, v, hK⟩)) hJr] with j hrel hj C hD
    exact hrel C hD fun s i v => hj s i v C hD

end AxisKnot

end Thin

end KnotContact

end
