/-
The signs of nets of halves with solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ExchangeLaw

/-!
# The signs of nets

A net consists of left halves and right halves with solutions, whose ends have labels; the halves
are glued at the ends with the same labels.  The sign of the glued solution depends only on these
halves, and it obeys the exchange law.

## Main definition

* `FurtherProofs.PropertyP.HasNetSign U m n s`: the net with the left halves `m` and the right
  halves `n` has the sign `s`.

## Main results

* `FurtherProofs.PropertyP.HasNetSign.of_map`: other labels.
* `FurtherProofs.PropertyP.HasNetSign.exchange`: the exchange law.
* `FurtherProofs.PropertyP.HasNetSign.eq`: a net has only one sign.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {ϑ N Λ Λ' E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

/-- A net with other labels. -/
theorem SolvedHalf.IsNet.of_map {K : Type} [TopologicalSpace K] [ChartedSpace H' K]
    [MulAction (Fin 2 → ℤˣ) K] {F : Fin 3 → (y : K) → TangentSpace J y}
    {A : K → Matrix (Fin 4) (Fin 4) ℝ} {c : K → ℍ[ℝ]} {L : SolvedHalf ϑ F A c} {u : Λ' → Λ}
    {m : Multiset (LabelledHalf ϑ N Λ' J)} {i : Λ → N → K} (h : L.IsNet (m.map (.map u)) i) :
    L.IsNet m fun l => i (u l) := by
  obtain ⟨α, _, p, rfl⟩ : ∃ (α : Type) (_ : Fintype α) (p : α → LabelledHalf ϑ N Λ' J),
      Finset.univ.val.map p = m := ⟨Fin m.toList.length, _, m.toList.get, by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
  rw [Multiset.map_map] at h
  obtain ⟨φ, j, g, hL, hφ⟩ := h.exists_isSum
  exact ⟨α, _, p, φ, j, g, rfl, hL, hφ⟩

variable [Fintype ϑ] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  {U : Ultrafilter ℝ} {m n : Multiset (LabelledHalf ϑ N Λ J)} {s : ℤ}

/-- The left halves `m` and the right halves `n` are glued at their ends with the same labels, and
the glued solution has the sign `s`. -/
def HasNetSign (U : Ultrafilter ℝ) (m n : Multiset (LabelledHalf ϑ N Λ J)) (s : ℤ) : Prop :=
  ∃ (K : Type) (_ : TopologicalSpace K) (_ : ChartedSpace H' K) (_ : MulAction (Fin 2 → ℤˣ) K)
    (_ : IsManifold J ∞ K) (_ : MeasurableSpace K) (_ : BorelSpace K) (_ : Nonempty K)
    (F : Fin 3 → (y : K) → TangentSpace J y) (A : K → Matrix (Fin 4) (Fin 4) ℝ) (c : K → ℍ[ℝ])
    (L : SolvedHalf ϑ F A c) (R : SolvedHalf ϑ (fun k y => -F k y) (fun y => -A y) c)
    (i : Λ → N → K), L.IsNet m i ∧ R.IsNet n i ∧
      (∃ (hF : IsLocalFrameOn J E' ∞ F univ) (S : SliceTerm hF pairTwist) (W : Set K),
        L.IsRegular S W) ∧
      (∃ (hF : IsLocalFrameOn J E' ∞ (fun k y => -F k y) univ) (S : SliceTerm hF pairTwist)
        (W : Set K), R.IsRegular S W) ∧ L.Glues R ∧ SolvedHalf.HasSign U L R s

theorem HasNetSign.of_map {u : Λ → Λ'} (h : HasNetSign U (m.map (.map u)) (n.map (.map u)) s) :
    HasNetSign U m n s := by
  obtain ⟨K, _, _, _, _, _, _, _, F, A, c, L, R, i, hL, hR, h⟩ := h
  exact ⟨K, _, _, _, ‹_›, _, ‹_›, ‹_›, F, A, c, L, R, _, hL.of_map, hR.of_map, h⟩

variable [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [J.Boundaryless] [T2Space N] [CompactSpace N] [Nonempty N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {ε : Λ → ℤˣ}
  {he : ∀ l, IsLocalFrameOn J E' ∞ (fun k y => ((ε l : ℤ) : ℝ) • f k y) univ}
  {he' : ∀ l, IsLocalFrameOn J E' ∞ (fun k y => -(((ε l : ℤ) : ℝ) • f k y)) univ}
  {B : Λ → N → Matrix (Fin 4) (Fin 4) ℝ} {b : Λ → N → ℍ[ℝ]} {T : ∀ l, SliceTerm (he l) pairTwist}
  {V : Set N} (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist f pairTwist)

open LabelledHalf

include hf ht

/-- **The exchange law** for the signs of nets, which are cut into an inner net and an outer net.
At the cut the inner net has the ends of left halves, and the outer net has those of right halves. -/
theorem HasNetSign.exchange {ht' : ∀ l, IsTwist (fun k y => ((ε l : ℤ) : ℝ) • f k y) pairTwist}
    (hT : ∀ l, (T l).IsLoopSum (ht' l) V) (side : Λ → SignType) {I I' : Type}
    {m n : I → Multiset (LabelledHalf ϑ N Λ J)} {m' n' : I' → Multiset (LabelledHalf ϑ N Λ J)}
    (hm : ∀ i, ∀ p ∈ m i, p.IsAt B b T V ∧ ∀ x, side (p.label x) ≤ 0)
    (hm' : ∀ j, ∀ p ∈ m' j, p.IsAt B b T V ∧ ∀ x, 0 < side (p.label x))
    (hn : ∀ i, ∀ q ∈ n i, q.IsAt (fun l y => -B l y) b (fun l => (T l).reverse (he' l)) V ∧
      ∀ x, side (q.label x) < 0)
    (hn' : ∀ j, ∀ q ∈ n' j, q.IsAt (fun l y => -B l y) b (fun l => (T l).reverse (he' l)) V ∧
      ∀ x, 0 ≤ side (q.label x))
    (h : ∀ i j, labels (m i + m' j) = labels (n i + n' j)) (hU : (U : Filter ℝ) ≤ atTop)
    {s : I → I' → ℤ} (hs : ∀ i j, HasNetSign U (m i + m' j) (n i + n' j) (s i j)) (i₁ i₂ : I)
    (j₁ j₂ : I') : s i₁ j₁ * s i₂ j₂ = s i₁ j₂ * s i₂ j₁ := by
  choose K h1 h2 h3 h4 h5 h6 h7 F A c L R g hL hR hL' hR' hG hs using hs
  exact SolvedHalf.exchange (hf := hf) ht hT side hm hm' hn hn' h hL hR hL' hR' hG hU hs i₁ i₂ j₁ j₂

/-- A net has only one sign. -/
theorem HasNetSign.eq {ht' : ∀ l, IsTwist (fun k y => ((ε l : ℤ) : ℝ) • f k y) pairTwist}
    (hT : ∀ l, (T l).IsLoopSum (ht' l) V) (hm : ∀ p ∈ m, p.IsAt B b T V)
    (hn : ∀ q ∈ n, q.IsAt (fun l y => -B l y) b (fun l => (T l).reverse (he' l)) V)
    (h : labels m = labels n) (hU : (U : Filter ℝ) ≤ atTop) {s s' : ℤ} (hs : HasNetSign U m n s)
    (hs' : HasNetSign U m n s') : s = s' := by
  have h1 : ∀ {s s' : ℤ}, HasNetSign U m n s → HasNetSign U m n s' → s * s' = s' * s' :=
    fun {s s'} hs hs' => by
      refine HasNetSign.exchange (I := Bool) (I' := Bool) hf ht hT (fun _ => 0)
        (m := fun _ => m) (n := fun _ => 0) (m' := fun _ => 0) (n' := fun _ => n)
        (s := fun i j => cond (i || j) s' s) (fun _ p hp => ⟨hm p hp, fun _ => le_rfl⟩)
        (fun _ p hp => absurd hp (Multiset.notMem_zero p))
        (fun _ p hp => absurd hp (Multiset.notMem_zero p))
        (fun _ q hq => ⟨hn q hq, fun _ => le_rfl⟩) (fun _ _ => ?_) hU (fun i j => ?_) false true
        false true
      · rwa [add_zero, zero_add]
      · rw [add_zero, zero_add]
        cases i <;> cases j <;> assumption
  rcases eq_or_ne s' 0 with rfl | h2
  · have h3 := h1 hs' hs
    rwa [zero_mul, zero_eq_mul_self] at h3
  · exact mul_right_cancel₀ h2 (h1 hs hs')

end FurtherProofs.PropertyP
