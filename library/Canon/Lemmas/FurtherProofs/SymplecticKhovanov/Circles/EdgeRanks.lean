/-
The cohomology of a pair of crossingless matchings with one half twist, and the edges of a cube.
-/
import Canon.Lemmas.Diagram.CircleParity
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.Crossingless
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Cohomology
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.EdgeMaps
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.CrossingRank

/-!
# The cohomology over an edge

The cohomology of a pair of crossingless matchings with one half twist has the dimension of that of
some circles, a power of two.  Two neighbouring states of a planar diagram differ by one circle, so
the cohomology over an edge of the cube is never the sum of those of the ends, and the map over the
edge is not zero.

## Main definition

* `SeidelSmith.ArcCalculus.Dots.ranks`: the dimensions as a calculus.

## Main results

* `SeidelSmith.ArcCalculus.Dots.exists_finrank_eq`: one half twist.
* `SymplecticKhovanov.IsTriangular.exists_edge_ne_of_isPlanar`: the map over an edge is not zero.
-/

open Function Module List Finsupp

noncomputable section

attribute [local instance] SeidelSmith.DottedSpace.addCommGroup SeidelSmith.DottedSpace.module

namespace SeidelSmith

open SymplecticKhovanov.ArcWord

variable {F : Type} [Field F] {V W : DottedSpace F}

theorem DottedSpace.IsSame.finrank_eq {s : ℤ} (h : V.IsSame W s) :
    finrank F V.carrier = finrank F W.carrier :=
  let ⟨e, _⟩ := h
  e.finrank_eq

/-- The size of the cohomology of a complex. -/
theorem DottedSpace.IsClassMap.finrank_ker {M : Type*} [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] {C : ℤ → Submodule F M} {d : M →ₗ[F] M} {q : M →ₗ[F] V.carrier}
    (h : V.IsClassMap C d q) (hd : ∀ v, d (d v) = 0) :
    finrank F (LinearMap.ker d) = finrank F V.carrier + finrank F (LinearMap.range d) := by
  let r : LinearMap.ker d →ₗ[F] V.carrier := q.domRestrict _
  have hr : LinearMap.range r = ⊤ := LinearMap.range_eq_top.2 fun v =>
    let ⟨z, hz, hv⟩ := h.exists_cycle v
    ⟨⟨z, hz⟩, hv⟩
  have h1 := r.finrank_range_add_finrank_ker
  rw [hr, finrank_top] at h1
  have h2 : (LinearMap.ker r).map (LinearMap.ker d).subtype = LinearMap.range d := by
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (h.eq_zero_iff z.1 z.2).1 hz
    · rintro ⟨u, rfl⟩
      exact ⟨⟨d u, hd u⟩, (h.eq_zero_iff _ (hd u)).2 ⟨u, rfl⟩, rfl⟩
  rw [← h1, ← h2, Submodule.finrank_map_subtype_eq]

namespace ArcCalculus.Dots

variable {Obj U : Type*} {S : ArcCalculus Obj U} (D : S.Dots F) {u v w : List ℕ} {j : ℕ} {b : Bool}

/-- The dimensions of the cohomology of pairs. -/
def ranks : ArcCalculus Obj ℕ where
  __ := S
  pairing A B := finrank F (D.value A B).carrier
  pairing_twist hs hj := (D.value_twist hs hj).finrank_eq
  pairing_cup hs hi := (D.value_cup_left hs hi).finrank_eq

variable {D}

/-- **A pair of crossingless matchings with one half twist** has the cohomology of circles. -/
theorem exists_finrank_eq (h : D.ranks.IsTurning) (h2 : (2 : F) ≠ 0) (hu : IsLeft u)
    (hv : IsLeft (v ++ w)) (hl : u.length = v.length + w.length) (hj : j + 1 ≤ 2 * w.length) :
    ∃ c, finrank F (D.value (S.arcs u D.arc)
      (S.arcs v (S.twist j b (S.arcs w D.arc)))).carrier = 2 ^ c := by
  classical
  obtain ⟨c, hc⟩ := h.exists_pairing_eq_circles D.size_arc D.size_arc hu hv hl hj (b := b)
  have h3 : Fits (replicate c 0 ++ [0]) := by
    clear hc
    induction c with
    | zero => exact ⟨Nat.zero_le _, trivial⟩
    | succ c ih => exact ⟨Nat.zero_le _, ih⟩
  have := Fintype.ofFinite (Quotient (circles ((replicate c 0).length + 1) (replicate c 0 ++ [0])
    (replicate c 0 ++ [0])))
  obtain ⟨z, -⟩ := D.hasCircles_arcs h2 h3 h3 rfl
  exact ⟨_, hc.trans ((finrank_eq_card_basis z).trans (by
    rw [Fintype.card_fun, Fintype.card_bool]))⟩

end ArcCalculus.Dots

end SeidelSmith

namespace SymplecticKhovanov

open SeidelSmith

/-- **The map over an edge of the cube of a planar diagram is not zero in cohomology** if the
cohomology over the edge is that of some circles. -/
theorem IsTriangular.exists_edge_ne_of_isPlanar {F : Type} [Field F] {P : Diagram.PD}
    (hP : P.IsPlanar) {I : P.State → Type*} [Finite (Σ s, I s)] {G G' : Type*} [Finite G']
    {e : (Σ s, I s) ≃ G} {deg : G → ℤ} {d : Module.End F (G →₀ F)}
    {d₀ : ∀ s, Module.End F (I s →₀ F)} (h : IsTriangular e e deg deg 1 d d₀)
    {z : ∀ s, (P.Circle s → Bool) → I s →₀ F} (hz : ∀ s, IsCocycleBasis (d₀ s) (z s)) {s : P.State}
    {k : P.Crossing} (hk : s k = false) (e' : I s ⊕ I (update s k true) ≃ G')
    {d' : Module.End F (G' →₀ F)} (hd' : ∀ x y, d' (single (e' x) 1) (e' y) =
      d (single (e (x.elim (Sigma.mk _) (Sigma.mk _))) 1) (e (y.elim (Sigma.mk _) (Sigma.mk _))))
    (hdd : ∀ v, d' (d' v) = 0) {V : DottedSpace F} {C : ℤ → Submodule F (G' →₀ F)}
    {q : (G' →₀ F) →ₗ[F] V.carrier} (hV : V.IsClassMap C d' q) {c : ℕ}
    (hc : finrank F V.carrier = 2 ^ c) :
    ∃ ℓ, ∀ u, ∃ y, d ((z s ℓ).mapDomain fun x => e ⟨s, x⟩) (e ⟨update s k true, y⟩) ≠ d₀ _ u y := by
  refine h.exists_edge_ne (lt_update_self_iff.2 (hk ▸ Bool.false_lt_true)) e' hd' hdd (hz s)
    (hz _) ?_
  have h1 := hP.numCircles_update s k
  rw [hk, Bool.not_false, ← P.card_circle, ← P.card_circle] at h1
  rw [hV.finrank_ker hdd, hc, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Ne,
    Nat.add_right_cancel_iff]
  -- a power of two is not three times another one
  have key : ∀ a, 2 ^ c ≠ 2 ^ a + 2 ^ (a + 1) := fun a h => by
    have h2 : 3 ∣ 2 ^ c := ⟨2 ^ a, by rw [h]; ring⟩
    exact absurd (Nat.prime_three.dvd_of_dvd_pow h2) (by norm_num)
  obtain h1 | h1 := h1
  · rw [h1]
    exact key _
  · rw [← h1, add_comm]
    exact key _

end SymplecticKhovanov
