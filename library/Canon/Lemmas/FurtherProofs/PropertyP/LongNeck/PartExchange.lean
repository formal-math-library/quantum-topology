/-
The exchange law for halves which are closed up in several ways.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.OutwardWords

/-!
# The exchange law for parts of nets

A half is closed up by words of halves at its ends and by further halves.  If two halves are closed
up in two ways, then the products of the signs of both nets are the same after an exchange.

## Main result

* `FurtherProofs.PropertyP.HasNetSign.exchange_parts`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.PropertyP

open LabelledHalf

variable {ϑ N C Q D κ E E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [Fintype ϑ] [TopologicalSpace N]
  [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {U : Ultrafilter ℝ} [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N]
  [J.Boundaryless] [T2Space N] [CompactSpace N] [Nonempty N]
  {f : Fin 3 → (y : N) → TangentSpace J y} [Fintype κ] {σ : κ → ℤˣ}
  {h : C → LabelledHalf ϑ N ℤˣ J} {t : Q → LabelledHalf ϑ N ℤˣ J} {point : C → ℤˣ → Q}
  {he : ∀ l : D × ℤˣ, IsLocalFrameOn J E' ∞ (fun k y => ((l.2 : ℤ) : ℝ) • f k y) univ}
  {he' : ∀ l : D × ℤˣ, IsLocalFrameOn J E' ∞ (fun k y => -(((l.2 : ℤ) : ℝ) • f k y)) univ}
  {B : D × ℤˣ → N → Matrix (Fin 4) (Fin 4) ℝ} {b : D × ℤˣ → N → ℍ[ℝ]}
  {T : ∀ l, SliceTerm (he l) pairTwist} {Z : Set N}
  {ht' : ∀ l : D × ℤˣ, IsTwist (fun k y => ((l.2 : ℤ) : ℝ) • f k y) pairTwist}
  {d : κ → D} {e : E → D × ℤˣ} {γ : Q → D} {I I' : Type}
  {V : I → LabelledHalf ϑ N κ J} {x : I → κ → List C} {M : I' → Multiset (LabelledHalf ϑ N E J)}
  {y : I' → κ → List C} {ι : I' → Type} [∀ j, Fintype (ι j)] {φ : ∀ j, κ → ι j × ℤˣ}
  {ψ : ∀ j, E → ι j × ℤˣ} {l : ∀ j, ι j × ℤˣ → κ ⊕ E} {O : I → ∀ j, LabelledHalf ϑ N (ι j × ℤˣ) J}
  {P : I → ∀ j, ι j × ℤˣ → Q} {r : ∀ j, ι j → Q} {z : I → ∀ j, ι j → List C}

/-- **The exchange law for parts of nets.**  The half `O i j` is the disjoint union of `V i` and the
halves `M j`.  At the ends of `V i` there are the words `x i` and then `y j`, in the neck `n` they
are the word `z i j n`, and there the outward words meet at the point `r j n`. -/
theorem HasNetSign.exchange_parts {hf : IsLocalFrameOn J E' ∞ f univ} (ht : IsTwist f pairTwist)
    (hT : ∀ l, (T l).IsLoopSum (ht' l) Z)
    (hγ : ∀ c, γ (point c (-1)) = γ (point c 1))
    (hh : ∀ c, ((h c).map fun s => (γ (point c 1), -s)).IsAt B b T Z)
    (hh' : ∀ c, labels {h c} = Finset.univ.val)
    (hk : ∀ q, ((t q).map fun s => (γ q, s)).IsAt (fun l y => -B l y) b
      (fun l => (T l).reverse (he' l)) Z)
    (hk' : ∀ q, labels {t q} = Finset.univ.val)
    (hV : ∀ i, ((V i).map fun k => (d k, σ k)).IsAt B b T Z)
    (hV' : ∀ i, labels {V i} = Finset.univ.val)
    (hx : ∀ i k, ∀ c ∈ x i k, γ (point c 1) = d k) (hy : ∀ j k, ∀ c ∈ y j k, γ (point c 1) = d k)
    (hM : ∀ j, ∀ p ∈ M j, (p.map e).IsAt B b T Z)
    (hM' : ∀ j, Finset.univ.val.map (l j) =
      Finset.univ.val.map Sum.inl + (labels (M j)).map Sum.inr)
    (hφ : ∀ j k, (φ j k).2 = σ k) (hl : ∀ j k, l j (φ j k) = .inl k)
    (hl' : ∀ j n, Sum.elim (φ j) (ψ j) (l j n) = n)
    (hr : ∀ j n, Sum.elim (fun k => (d k, σ k)) e (l j n) = (γ (r j n.1), n.2))
    (hO : ∀ i j, Surjective (O i j).label)
    (hO' : ∀ i j, ∃ u, (O i j).half.IsNet ((V i).map (φ j) ::ₘ (M j).map (.map (ψ j))) u ∧
      ∀ a y, u ((O i j).label a) y = (O i j).copy a y)
    (hz : ∀ i j n, z i j n = extend (φ j) (fun k => x i k ++ y j k) (fun _ => []) (n, 1) ++
      (extend (φ j) (fun k => x i k ++ y j k) (fun _ => []) (n, -1)).reverse)
    (hP : ∀ i j n, Leads point (P i j (n, 1))
      (extend (φ j) (fun k => x i k ++ y j k) (fun _ => []) (n, 1)) (r j n))
    (hP' : ∀ i j n, Leads point (r j n)
      (extend (φ j) (fun k => x i k ++ y j k) (fun _ => []) (n, -1)).reverse (P i j (n, -1)))
    (hU : (U : Filter ℝ) ≤ atTop) {s : I → I' → ℤ}
    (hs : ∀ i j, HasNetSign U (wordLeft h point (O i j) (P i j) wordLabel (z i j))
      (wordRight t point (P i j) wordLabel (z i j)) (s i j)) (i₁ i₂ : I) (j₁ j₂ : I') :
    s i₁ j₁ * s i₂ j₂ = s i₁ j₂ * s i₂ j₁ := by
  have hγ' : ∀ s c, γ (point c s) = γ (point c 1) := fun s c => by
    rcases Int.units_eq_one_or s with rfl | rfl
    exacts [rfl, hγ c]
  have h1 : ∀ j, (fun k => (φ j k).2) = σ := fun j => funext (hφ j)
  refine HasNetSign.exchange_words (hf := hf) (σ := σ) (t := fun s c => t (point c s)) (V := V)
    (M := M) (R := fun j => ∑ n, {(t (r j n)).map fun s => l j (n, s)}) (x := x) (y := y)
    (he' := he') ht hT hh hh' (fun s c => ?_) (fun s c => hk' _) hV hV' hx hy hM (fun j q hq => ?_)
    (fun j => ?_) hU (fun i j => ?_) i₁ i₂ j₁ j₂
  · have h2 := hk (point c s)
    rwa [hγ' s c] at h2
  · obtain ⟨n, -, hq⟩ := Multiset.mem_sum.1 hq
    obtain rfl := Multiset.mem_singleton.1 hq
    have h2 : (fun s => Sum.elim (fun k => (d k, σ k)) e (l j (n, s))) = fun s => (γ (r j n), s) :=
      funext fun s => hr j (n, s)
    have h3 := hk (r j n)
    rw [← h2] at h3
    exact h3
  · rw [← hM' j, labels_sum]
    have h2 : ∀ {X Y : Type} [Fintype X] (u : X → Y), Finset.univ.val.map u = ∑ x, {u x} :=
      fun u => by
        rw [← Multiset.sum_map_singleton (Finset.univ.val.map u), Multiset.map_map]
        rfl
    rw [h2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Multiset.map_singleton, labels_map, hk', h2]
  · obtain ⟨u, hu, hu'⟩ := hO' i j
    obtain ⟨α, _, q, χ, m, g, hq, hO₁, hχ⟩ := hu
    have h2 := HasNetSign.outward (e := ψ j) (M := M j) (hl j) (hl' j) (β := α) (q := q) (φ := χ)
      hO₁ (fun a w => ?_) hq rfl (hz i j) (hP i j) (hP' i j) (hs i j)
    · rwa [h1 j] at h2
    · obtain ⟨w', hw'⟩ := hO i j ((q a).label w)
      exact ⟨w', hw', fun y => (hχ a w y).trans (hw' ▸ hu' w' y)⟩

end FurtherProofs.PropertyP
