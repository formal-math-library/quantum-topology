/-
Signs of closed nets of halves with labels.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.MarkedExchange

/-!
# Signs of closed nets

Left halves and right halves with solutions are glued at their ends with the same labels.  The sign
of the glued solution does not depend on the slices which are used for the gluing.

## Main definition

* `FurtherProofs.PropertyP.MarkedHalf.HasNetSign U m n s`: the halves in `m` and in `n` are glued,
  and `s` is the sign of the glued solution.

## Main results

* `FurtherProofs.PropertyP.MarkedHalf.hasNetSign_map_iff`: other labels.
* `FurtherProofs.PropertyP.MarkedHalf.HasNetSign.exchange`: the exchange law.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.PropertyP.MarkedHalf

variable {ϑ Λ Λ' E' H' : Type} {N : Λ → Type} {N' : Λ' → Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}

section Net

variable {K : Type} [TopologicalSpace K] [ChartedSpace H' K] [MulAction (Fin 2 → ℤˣ) K]
  {F : Fin 3 → (y : K) → TangentSpace J y} {A : K → Matrix (Fin 4) (Fin 4) ℝ} {c : K → ℍ[ℝ]}
  {L : SolvedHalf ϑ F A c} {u : Λ → Λ'} {m : Multiset (MarkedHalf ϑ (fun l => N' (u l)) J)}

/-- A net with other labels. -/
theorem isNet_map_iff {i : (l : Λ') → N' l → K} :
    IsNet (m.map (map u)) L i ↔ IsNet m L fun l => i (u l) := by
  constructor
  · intro h
    obtain ⟨α, _, p, rfl⟩ : ∃ (α : Type) (_ : Fintype α)
        (p : α → MarkedHalf ϑ (fun l => N' (u l)) J), Finset.univ.val.map p = m :=
      ⟨Fin m.toList.length, _, m.toList.get, by
        rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
    rw [Multiset.map_map] at h
    obtain ⟨φ, j, g, hL, hφ⟩ := h.exists_isSum
    exact ⟨α, _, p, φ, j, g, rfl, hL, hφ⟩
  · rintro ⟨α, _, p, φ, j, g, rfl, hL, hφ⟩
    exact ⟨α, _, fun a => map u (p a), φ, j, g, (Multiset.map_map (map u) p _).symm, hL,
      hφ⟩

end Net

variable [Fintype ϑ] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  {U : Ultrafilter ℝ} {s t : ℤ}

/-- The left halves `m` and the right halves `n` are glued at their ends with the same labels, and
the glued solution has the sign `s`. -/
def HasNetSign (U : Ultrafilter ℝ) (m n : Multiset (MarkedHalf ϑ N J)) (s : ℤ) : Prop :=
  ∃ (K : Type) (_ : TopologicalSpace K) (_ : ChartedSpace H' K) (_ : MulAction (Fin 2 → ℤˣ) K)
    (_ : IsManifold J ∞ K) (_ : MeasurableSpace K) (_ : BorelSpace K) (_ : Nonempty K)
    (F : Fin 3 → (y : K) → TangentSpace J y) (A : K → Matrix (Fin 4) (Fin 4) ℝ) (c : K → ℍ[ℝ])
    (L : SolvedHalf ϑ F A c) (R : SolvedHalf ϑ (fun k y => -F k y) (fun y => -A y) c)
    (i : (l : Λ) → N l → K), IsNet m L i ∧ IsNet n R i ∧
      (∃ (hF : IsLocalFrameOn J E' ∞ F univ) (S : SliceTerm hF pairTwist) (W : Set K),
        L.IsRegular S W) ∧
      (∃ (hF : IsLocalFrameOn J E' ∞ (fun k y => -F k y) univ) (S : SliceTerm hF pairTwist)
        (W : Set K), R.IsRegular S W) ∧ L.Glues R ∧ SolvedHalf.HasSign U L R s

/-- A closed net with other labels. -/
theorem hasNetSign_map_iff {u : Λ → Λ'} (hu : Injective u)
    {m n : Multiset (MarkedHalf ϑ (fun l => N' (u l)) J)} :
    HasNetSign U (m.map (map u)) (n.map (map u)) s ↔ HasNetSign U m n s := by
  constructor
  · rintro ⟨K, _, _, _, _, _, _, _, F, A, c, L, R, i, hL, hR, h⟩
    exact ⟨K, _, _, _, ‹_›, _, ‹_›, ‹_›, F, A, c, L, R, _, isNet_map_iff.1 hL, isNet_map_iff.1 hR,
      h⟩
  · rintro ⟨K, _, _, _, _, _, _, _, F, A, c, L, R, i, hL, hR, h⟩
    have h1 (l' : Λ') : ∃ j : N' l' → K, ∀ l (hl : u l = l'), j = hl ▸ i l := by
      by_cases h2 : ∃ l, u l = l'
      · obtain ⟨l, rfl⟩ := h2
        refine ⟨i l, fun l₁ hl => ?_⟩
        obtain rfl := hu hl
        rfl
      · exact ⟨fun _ => Classical.arbitrary K, fun l hl => (h2 ⟨l, hl⟩).elim⟩
    choose j hj using h1
    obtain rfl : (fun l => j (u l)) = i := funext fun l => hj _ l rfl
    exact ⟨K, _, _, _, ‹_›, _, ‹_›, ‹_›, F, A, c, L, R, j, isNet_map_iff.2 hL, isNet_map_iff.2 hR,
      h⟩

variable [J.Boundaryless] [∀ l, TopologicalSpace (N l)] [∀ l, ChartedSpace H' (N l)]
  [∀ l, MulAction (Fin 2 → ℤˣ) (N l)] [∀ l, IsManifold J ∞ (N l)] [∀ l, MeasurableSpace (N l)]
  [∀ l, BorelSpace (N l)] [∀ l, T2Space (N l)] [∀ l, CompactSpace (N l)] [∀ l, Nonempty (N l)]
  {e : ∀ l, Fin 3 → (y : N l) → TangentSpace J y} {he : ∀ l, IsLocalFrameOn J E' ∞ (e l) univ}
  {he' : ∀ l, IsLocalFrameOn J E' ∞ (fun k y => -e l k y) univ}
  {B : ∀ l, N l → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ l, N l → ℍ[ℝ]}
  {T : ∀ l, SliceTerm (he l) pairTwist} {V : ∀ l, Set (N l)} {ht : ∀ l, IsTwist (e l) pairTwist}

/-- **The exchange law** for the signs of closed nets. -/
theorem HasNetSign.exchange {I I' : Type} {m n : I → Multiset (MarkedHalf ϑ N J)}
    {m' n' : I' → Multiset (MarkedHalf ϑ N J)} (hT : ∀ l, (T l).IsLoopSum (ht l) (V l))
    (side : Λ → SignType) (hm : ∀ i, ∀ p ∈ m i, p.IsAt B b T V ∧ ∀ x, side (p.label x) ≤ 0)
    (hm' : ∀ j, ∀ p ∈ m' j, p.IsAt B b T V ∧ ∀ x, 0 < side (p.label x))
    (hn : ∀ i, ∀ q ∈ n i, q.IsAt (fun l y => -B l y) b (fun l => (T l).reverse (he' l)) V ∧
      ∀ x, side (q.label x) < 0)
    (hn' : ∀ j, ∀ q ∈ n' j, q.IsAt (fun l y => -B l y) b (fun l => (T l).reverse (he' l)) V ∧
      ∀ x, 0 ≤ side (q.label x))
    (h : ∀ i j, labels (m i + m' j) = labels (n i + n' j)) (hU : (U : Filter ℝ) ≤ atTop)
    {s : I → I' → ℤ} (hs : ∀ i j, HasNetSign U (m i + m' j) (n i + n' j) (s i j)) (i₁ i₂ : I)
    (j₁ j₂ : I') : s i₁ j₁ * s i₂ j₂ = s i₁ j₂ * s i₂ j₁ := by
  choose K h1 h2 h3 h4 h5 h6 h7 F A c L R g hL hR hL' hR' hLR hs using hs
  exact MarkedHalf.exchange hT side hm hm' hn hn' h hL hR hL' hR' hLR hU hs i₁ i₂ j₁ j₂

end FurtherProofs.PropertyP.MarkedHalf
