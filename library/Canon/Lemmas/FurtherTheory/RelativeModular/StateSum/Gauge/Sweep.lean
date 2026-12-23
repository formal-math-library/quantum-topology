/-
The change of a colouring at one vertex of a complex.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Admissible
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Gauge.Start
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Gauge.SweepInduction

/-!
# Change of colouring at a vertex

The star of a vertex `v` is swept from a tetrahedron at one link edge to all but one at the other:
one tetrahedron after the other goes over to a new vertex `w`, by 2–3 moves. In between, the
colouring gives `v` and `w` the two values; at the start and at the end one of them is alone, so
the two colourings have the same state sum.

## Main definitions and results

* `SpineCalculus.TetComplex.rankedSum_shift_single`: the change at one vertex.
-/

open scoped Classical
open Finset

noncomputable section

namespace SpineCalculus

namespace TetComplex

universe w₁ w w'

variable {K : TetComplex} {v : K.Vertex} {G : Type w₁} [AddCommGroup G] {Z : Set G} {k : Type w}
  [Field k] {Λ : Type w'} [DecidableEq Λ] {S : SymbolSystem G Z k Λ}

/-- The two ways of changing a colouring back and forth at a vertex cancel. -/
theorem shift_single_shift_single_neg (Φ : K.Colouring G) (x : G) :
    (Φ.shift (Pi.single v x)).shift (Pi.single v (-x)) = Φ := by
  obtain ⟨f, hneg, hadd⟩ := Φ
  simp only [Colouring.shift, Colouring.mk.injEq, Pi.single_neg, Pi.neg_apply]
  funext e u
  abel

variable {L : LinkSphere {t : K.Tet // ∃ i, K.vertex t i = v} {f : K.Face // K.IsFaceAt v f}
  {e : K.Edge // v ∈ K.ends e}} (hL : K.IsStarSphere v L)

variable {eS eN : K.Edge} (hSv : v ∈ K.ends eS) (hNv : v ∈ K.ends eN) (hne : eS ≠ eN)
  (hlink : ∀ e, e ∈ K.link ∧ v ∈ K.ends e ↔ e = eS ∨ e = eN)

include hL hSv hNv hne hlink in
/-- **Change of colouring at one vertex**, by an element off the forbidden set. -/
theorem rankedSum_shift_single_of_notMem (hS : S.IsRankFree) {Φ : K.Colouring G} {x : G}
    (hΦ : Φ.IsAdmissible Z) (hΦ' : (Φ.shift (Pi.single v x)).IsAdmissible Z) (hx : x ∉ Z)
    (hx' : -x ∉ Z) (rk : K.Vertex ↪ ℕ) :
    K.rankedSum rk S Φ = K.rankedSum rk S (Φ.shift (Pi.single v x)) := by
  have hΦ'' : ((Φ.shift (Pi.single v x)).shift (Pi.single v (-x))).IsAdmissible Z := by
    rwa [shift_single_shift_single_neg]
  have hnx : -(-x) ∉ Z := by rwa [neg_neg]
  let σ := (Equiv.swap (some v) none).toEmbedding
  obtain ⟨t, i, s, hi, his, he, X, hX, hXY, hend⟩ := hL.sweep_induction hSv hNv
    (Q := fun X hX => ∀ rk' : Option K.Vertex ↪ ℕ, K.rankedSum rk S Φ =
      (splitData hX eS).complex.rankedSum rk' S (splitColouring hX eS Φ x))
    (fun t i s hi his he hX rk' => by
      subst he
      exact rankedSum_eq_splitColouring hS hi his ((hlink _).2 (.inl rfl)).1 hX hΦ hΦ' hx hx'
        rk rk')
    (fun X t P h he hX hX' hQ rk' =>
      (hQ rk').trans (h.rankedSum_split hS hX hX' he hΦ hΦ' hx hx' rk' rk'))
    (fun X X' Y t P h he hXY hX'Y hX hX' hY hY' hQ rk' => by
      rw [hQ rk', ← rankedSum_split_complement hX hY' hXY S hSv hNv hne hlink Φ x rk',
        ← rankedSum_split_complement hX' hY hX'Y S hSv hNv hne hlink Φ x rk']
      exact (h.rankedSum_split hS hY hY' he hΦ' hΦ'' hx' hnx _ _).symm)
  let rk' : Option K.Vertex ↪ ℕ := (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  have hY : K.IsSplitSet v {t} := isSplitSet_singleton hi
  rw [hend rk', ← rankedSum_split_complement hX hY hXY S hSv hNv hne hlink Φ x rk']
  subst he
  exact (rankedSum_eq_splitColouring hS hi his ((hlink _).2 (.inr rfl)).1 hY hΦ' hΦ'' hx' hnx rk
    (σ.trans rk')).symm

include hL hSv hNv hne hlink in
/-- **Change of colouring at one vertex.** The state sum does not change when an admissible
colouring is changed at one vertex to an admissible one. -/
theorem rankedSum_shift_single (hS : S.IsRankFree) (hZ : RelativeModular.IsSmallSymmetric Z)
    {Φ : K.Colouring G} {x : G} (hΦ : Φ.IsAdmissible Z)
    (hΦ' : (Φ.shift (Pi.single v x)).IsAdmissible Z) (rk : K.Vertex ↪ ℕ) :
    K.rankedSum rk S Φ = K.rankedSum rk S (Φ.shift (Pi.single v x)) := by
  obtain ⟨g, hg⟩ := exists_forall_sub_notMem hZ (S := insert 0 (insert x
    ((Set.range fun p : K.Edge × K.Vertex => Φ.value p.1 p.2) ∪
      Set.range fun p : K.Edge × K.Vertex => -Φ.value p.1 p.2)))
    ((((Set.finite_range _).union (Set.finite_range _)).insert x).insert 0)
  have hneg : ∀ z, -z ∈ Z ↔ z ∈ Z := fun z => by rw [← Set.mem_neg, hZ.1]
  have hg0 : g ∉ Z := by simpa using hg 0 (by simp)
  have hgx : g - x ∉ Z := hg x (by simp)
  have hadm : (Φ.shift (Pi.single v g)).IsAdmissible Z := fun e u hu => by
    show Φ.value e u + (Pi.single v g : K.Vertex → G) (K.otherEnd e u) -
      (Pi.single v g : K.Vertex → G) u ∉ Z
    have h1 : g - -Φ.value e u ∉ Z := hg _ (.inr (.inr (.inr ⟨(e, u), rfl⟩)))
    have h2 : g - Φ.value e u ∉ Z := hg _ (.inr (.inr (.inl ⟨(e, u), rfl⟩)))
    rw [← hneg, neg_sub] at h2
    have hother : K.otherEnd e u ≠ u := by
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 hu
      rw [otherEnd_eq hw (ends_ne hw)]
      exact (ends_ne hw).symm
    rcases eq_or_ne u v with rfl | huv
    · simpa [Pi.single_eq_of_ne hother] using h2
    · rcases eq_or_ne (K.otherEnd e u) v with hv | hv
      · simpa [Pi.single_eq_of_ne huv, hv, add_comm] using h1
      · simpa [Pi.single_eq_of_ne huv, Pi.single_eq_of_ne hv] using hΦ e u hu
  have hcomp : (Φ.shift (Pi.single v g)).shift (Pi.single v (x - g)) =
      Φ.shift (Pi.single v x) := by
    obtain ⟨f, hn, ha⟩ := Φ
    simp only [Colouring.shift, Colouring.mk.injEq, Pi.single_sub, Pi.sub_apply]
    funext e u
    abel
  rw [rankedSum_shift_single_of_notMem hL hSv hNv hne hlink hS hΦ hadm hg0 (by rwa [hneg]) rk,
    rankedSum_shift_single_of_notMem hL hSv hNv hne hlink hS hadm (x := x - g) (by rwa [hcomp])
      (by rwa [← hneg, neg_sub]) (by rwa [neg_sub]) rk, hcomp]

end TetComplex

end SpineCalculus

end
