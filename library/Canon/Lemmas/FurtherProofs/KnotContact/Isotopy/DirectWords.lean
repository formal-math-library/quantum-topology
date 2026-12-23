/-
Words to which buildings of discs lead directly.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LinkSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.TorusDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.ShortDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.NearTrivialWords

/-!
# Words to which buildings lead directly

For data near given ones the letters of discs, also of those of cobordisms near the trivial one, are
the letters of buildings of discs for the given data.  Some words of a chord can only be reached
from it through such buildings in one step.

## Main definitions

* `KnotContact.HasBuilding J c w`: there is a building over the chord `c` with the letters `w`.
* `KnotContact.IsDirect J c w`: buildings lead from `c` to `w` directly.

## Main results

* `KnotContact.IsNearTrivial.eventually_hasBuilding`: the discs of cobordisms near the trivial one.
* `KnotContact.StructureTendsto.eventually_hasBuilding`: the discs of tori that converge.
-/

open Filter Set Topology

noncomputable section

namespace KnotContact

open Compactness (Chord stripCylinder)

/-- The letters of a building are those of the buildings at the punctures of its first disc. -/
theorem toList_arcWord {X : Type*} {k : ℕ} (A : Fin (k + 1) → Fin 3 → ℤ)
    (v : Fin k → FreeMonoid X) :
    (arcWord 1 A v).toList = (List.ofFn fun i => (v i).toList).flatten := by
  simp only [arcWord, MonoidHom.one_apply, one_mul, mul_one, FreeMonoid.toList_prod, List.map_ofFn]
  rfl

section Pure

variable {K : SpaceKnot} {p : Space} (J : Phase → Phase →L[ℝ] Phase)

/-- Over the chord `c` there is a building of discs for the structure `J` with the letters `w`. -/
def HasBuilding (c : ReebChord K) (w : List (ReebChord K)) : Prop :=
  IsBuildingWord 1 FreeMonoid.of (fun c k b _ => ∃ (x : Fin k → ℝ) (u : ℂ → Phase),
    IsDisc (conormalCone K) J x u (stripCylinder (.ofReebChord c, false))
      fun i => stripCylinder (.ofReebChord (b i), false)) c (.ofList w)

/-- Buildings lead from the chord `c` to the word `w` only through `c` or `w`. -/
def IsDirect (c : ReebChord K) (w : List (ReebChord K)) : Prop :=
  ∀ v u, HasBuilding J c v → List.Forall₂ (HasBuilding J) v u → u.flatten = w → v = [c] ∨ v = w

variable {J}

/-- A disc with pure letters has a pure chord at infinity, and its boundary is on the torus. -/
private theorem exists_isDisc (hp : ∀ s, K 0 s ≠ p) {k : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase}
    {c : LinkChord K p} {e : Fin k → ReebChord K}
    (h : IsDisc (conormalCone K ∪ fibreCone p) J x u (c.cylinder false)
      fun i => ((e i).toLinkChord p).cylinder false) :
    ∃ c' : ReebChord K, c'.toLinkChord p = c ∧
      IsDisc (conormalCone K) J x u (stripCylinder (.ofReebChord c', false))
        fun i => stripCylinder (.ofReebChord (e i), false) := by
  obtain ⟨N, hN⟩ := exists_isSeifertNormal K
  obtain ⟨R, hR⟩ := hN.exists_isTorusFrame
  let S : LinkCoordinates K p := ⟨N, hN, R, hR, hp⟩
  obtain ⟨coord, hcoord⟩ := exists_isEndCoordinates hN p
  obtain ⟨F, hF⟩ := S.exists_isChordFraming hcoord
  have h1 := h.isFramedDisc (hF c).2.1 fun i => (hF ((e i).toLinkChord p)).2.1
  have he (i) := (e i).isPure_toLinkChord (p := p) |>.fst_curve_ne (hF _).2.1
  have hc := h1.fst_curve_ne he (hF c).2.1.fst_curve_ne
  have hb (s : ℝ) (hs : ∀ i, s ≠ x i) := (h.boundary s hs).resolve_right fun h2 =>
    h1.fst_ne he (hF c).2.1.fst_curve_ne hs h2.1
  have hc' : c.IsPure := c.isPure_of_fst_ne
    ⟨fun h2 => hc.1 ((congrArg Prod.fst ((hF c).2.1.endAt_fst false)).trans h2),
      fun h2 => hc.2 ((congrArg Prod.fst ((hF c).2.1.endAt_fst true)).trans h2)⟩
  exact ⟨c.toReebChord hc', rfl, { h with boundary := hb }⟩

/-- **A building with pure letters** has only pure chords. -/
private theorem exists_hasBuilding (hp : ∀ s, K 0 s ≠ p) {c : LinkChord K p}
    {W : FreeMonoid (LinkChord K p)}
    (h : IsBuildingWord 1 FreeMonoid.of (fun c k b _ => ∃ (x : Fin k → ℝ) (u : ℂ → Phase),
      IsDisc (conormalCone K ∪ fibreCone p) J x u (c.cylinder false)
        fun i => (b i).cylinder false) c W) (hW : ∀ b ∈ W.toList, b.IsPure) :
    ∃ (c' : ReebChord K) (w : List (ReebChord K)), c'.toLinkChord p = c ∧
      w.map (ReebChord.toLinkChord p) = W.toList ∧ HasBuilding J c' w := by
  induction h with
  | letter c => exact ⟨c.toReebChord (hW c (by simp)), [c.toReebChord (hW c (by simp))], rfl, rfl,
      .letter _⟩
  | @disc c k e A v mem word ih =>
    rw [toList_arcWord] at hW ⊢
    choose c' w h2 h3 h4 using fun i => ih i fun b hb =>
      hW b (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, hb⟩)
    obtain ⟨x, u, hu⟩ := mem
    obtain rfl : (fun i => (c' i).toLinkChord p) = e := funext h2
    obtain ⟨c₁, h5, h6⟩ := exists_isDisc hp hu
    refine ⟨c₁, (List.ofFn w).flatten, h5, ?_, ?_⟩
    · rw [List.map_flatten, List.map_ofFn]
      exact congrArg (fun f => (List.ofFn f).flatten) (funext h3)
    · rw [HasBuilding]
      convert IsBuildingWord.disc (A := 0) ⟨x, u, h6⟩ h4 using 1
      exact (toList_arcWord 0 fun i => .ofList (w i)).symm

end Pure

variable {K K' : ℕ → SpaceKnot} {K₀ : SpaceKnot} {p p' : ℕ → Space} {p₀ : Space}
  {J J' : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase} {R : ℝ}
  {e : ∀ n, LinkChord K₀ p₀ ≃ LinkChord (K n) (p n)}
  {e' : ∀ n, LinkChord K₀ p₀ ≃ LinkChord (K' n) (p' n)}

/-- **The letters of the discs of cobordisms near the trivial one** are those of buildings. -/
theorem IsNearTrivial.eventually_hasBuilding
    {C : ∀ n, Cobordism (K n) (p n) (J n) (K' n) (p' n) (J' n)} (h : IsNearTrivial C R J₀)
    (hK : KnotTendsto K K₀) (hK' : KnotTendsto K' K₀) (hp : Tendsto p atTop (𝓝 p₀))
    (hp' : Tendsto p' atTop (𝓝 p₀)) (hJ : ∀ n, IsCylindrical (J n))
    (hJ' : ∀ n, IsCylindrical (J' n)) (hJ₀ : IsCylindrical J₀)
    (hnd : HasMorseLinkChords K₀ p₀) (he : ChordsTendsto id e)
    (he' : ChordsTendsto id e') :
    ∀ᶠ n in atTop, ∀ (D : (C n).Disc) (c : ReebChord K₀) (b : Fin D.arity → ReebChord K₀),
      D.top = e' n (c.toLinkChord p₀) → (∀ i, D.chord i = .inl (e n ((b i).toLinkChord p₀))) →
        HasBuilding J₀ c (List.ofFn b) := by
  have := hnd.finite_linkChord
  filter_upwards [h.eventually_isBuildingWord hK hK' hp hp' hJ hJ' hJ₀ hnd he he'] with n hn D c b
    hc hb
  obtain ⟨c', w, h1, h2, h3⟩ := exists_hasBuilding hnd.notMem (hn D _ _ hc hb) fun b' hb' => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb'
    exact (b i).isPure_toLinkChord
  obtain rfl := ReebChord.toLinkChord_injective h1
  obtain rfl : w = List.ofFn b := List.map_injective_iff.2 ReebChord.toLinkChord_injective
    (h2.trans (by rw [List.map_ofFn]; rfl))
  exact h3

/-- **The letters of the discs of tori that converge** are those of buildings. -/
theorem StructureTendsto.eventually_hasBuilding (h : StructureTendsto R J J₀)
    (hK : KnotTendsto K K₀) (hp : Tendsto p atTop (𝓝 p₀)) (hJ : ∀ n, IsCylindrical (J n))
    (hJ₀ : IsAdmissible J₀) (hnd : HasMorseLinkChords K₀ p₀) (he : ChordsTendsto id e) :
    ∀ᶠ n in atTop, ∀ (D : ConeDisc (K n) (J n)) (c : ReebChord K₀)
      (b : Fin D.arity → ReebChord K₀), D.positive.toLinkChord (p n) = e n (c.toLinkChord p₀) →
        (∀ i, (D.negative i).toLinkChord (p n) = e n ((b i).toLinkChord p₀)) →
          HasBuilding J₀ c (List.ofFn b) := by
  obtain ⟨R', C, hC, hC'⟩ := h.exists_isNearTrivial (K := K) (p := p) hJ hJ₀
  filter_upwards [hC.eventually_hasBuilding hK hK hp hp hJ hJ hJ₀.1 hnd he he] with n hn D c b hc hb
  have hD : (D.toLinkDisc (p n)).IsDifferentialShape := fun _ => rfl
  exact hn ⟨_, _, _, _, _, (D.toLinkDisc (p n)).isDisc_cobordism hD (hC' n).1 (hC' n).2⟩ c b hc
    fun i => congrArg Sum.inl (hb i)

end KnotContact

end
