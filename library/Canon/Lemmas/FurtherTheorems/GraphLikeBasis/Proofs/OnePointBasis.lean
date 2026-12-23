/-
Spanning vectors for one coloured point are bases.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.OnePointCount
import Canon.WRT.IntegralLattice.Proofs.Freeness

/-!
# Bases for one coloured point

The lattices of a surface with one point of all even colours, weighted by the number of loops, have
together as many dimensions as that of the surface with one more handle.  So if for each colour
there are vectors which span the lattice, and together they are as many as this number, then they
are bases.

## Main results

* `FurtherTheorems.GraphLikeBasis.span_connectedLattice_eq_top`: the lattice is full.
* `FurtherTheorems.GraphLikeBasis.finrank_connectedLattice`: its rank is the dimension.
* `FurtherTheorems.GraphLikeBasis.exists_basis_of_span_eq`: the spanning vectors are bases.
-/

open BordismB Function Module Set WRT WRT.PointStateSpace

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

section Lattice

variable {p : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p) {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
  {S : ExtendedSurface} [ConnectedSpace S.surface.carrier] (P : BandedPoints S)
  (hP : ∀ i, Even (P.colour i) ∧ P.colour i + 3 ≤ p)
include hp hp₅ hA hP

/-- The lattice of a connected surface is free and full. -/
theorem exists_basis_connectedLattice :
    ∃ (n : ℕ) (b : Basis (Fin n) ℂ (PointStateSpace p A P)),
      Submodule.span (integralRing p A) (range b) = connectedLattice p A P := by
  obtain ⟨n, b, hb, -⟩ := exists_basis_lattice_proved p hp hp₅ A hA S P hP
  exact ⟨n, b, hb⟩

/-- **The vectors of the connected manifolds span the space.** -/
theorem span_connectedLattice_eq_top :
    Submodule.span ℂ (connectedLattice p A P : Set (PointStateSpace p A P)) = ⊤ := by
  obtain ⟨n, b, hb⟩ := exists_basis_connectedLattice hp hp₅ hA P hP
  exact top_unique (b.span_eq.symm.trans_le (Submodule.span_mono fun x hx =>
    hb ▸ Submodule.subset_span hx))

/-- **The rank of the lattice is the dimension of the space.** -/
theorem finrank_connectedLattice :
    Module.Free (integralRing p A) (connectedLattice p A P) ∧
      Module.Finite (integralRing p A) (connectedLattice p A P) ∧
      finrank (integralRing p A) (connectedLattice p A P) = finrank ℂ (PointStateSpace p A P) := by
  obtain ⟨n, b, hb⟩ := exists_basis_connectedLattice hp hp₅ hA P hP
  have h : LinearIndependent (integralRing p A) b :=
    b.linearIndependent.restrict_scalars (K := ℂ) fun x y h => Subtype.ext (by
      simpa [Subring.smul_def] using h)
  let b' := (Basis.span h).map (LinearEquiv.ofEq _ _ hb)
  exact ⟨.of_basis b', .of_basis b', by rw [finrank_eq_card_basis b', finrank_eq_card_basis b]⟩

end Lattice

/-- **Spanning vectors for one coloured point are bases.**  Let the lattice of the surface with one
more handle have a basis with one member for each colour `2 c` of the point, each vector of this
colour and each of the `(p - 1) / 2 - c` loops.  If the vectors of each colour span the lattice,
then they are a basis. -/
theorem exists_basis_of_span_eq {p : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {S T E E' : ExtendedSurface}
    [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier] {P : BandedPoints S}
    (hP : P.count = 1) {g : ℕ} (H : ExtendedBordismB E S)
    (hH : Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody g)) (H' : ExtendedBordismB E' T)
    (hH' : Nonempty (H'.toBordismB.carrier ≃ₜ Manifold3.handlebody (g + 1)))
    {ι : ℕ → Type*} {J : Type*}
    (b : Basis J (integralRing p A) (connectedLattice p A (BandedPoints.empty T)))
    (e : (Σ c : Fin ((p - 1) / 2), ι c × Fin ((p - 1) / 2 - c)) ≃ J)
    {v : ∀ c, ι c → PointStateSpace p A (P.recolour fun _ => 2 * c)}
    (hv : ∀ c < (p - 1) / 2, Submodule.span (integralRing p A) (range (v c)) =
      connectedLattice p A (P.recolour fun _ => 2 * c)) {c : ℕ} (hc : c < (p - 1) / 2) :
    ∃ b : Basis (ι c) (integralRing p A) (connectedLattice p A (P.recolour fun _ => 2 * c)),
      ∀ i, (b i : PointStateSpace p A (P.recolour fun _ => 2 * c)) = v c i := by
  have hodd := hp.odd_of_ne_two (by omega)
  generalize hm : (p - 1) / 2 = m at *
  obtain rfl : p = 2 * m + 1 := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  have : Fact (2 * m + 1).Prime := ⟨hp⟩
  have : ConnectedSpace S.surface.carrier :=
    (isOfType_of_handlebody H.toBordismB hH).connectedSpace
  have : ConnectedSpace T.surface.carrier :=
    (isOfType_of_handlebody H'.toBordismB hH').connectedSpace
  obtain ⟨-, hTf, hT⟩ :=
    finrank_connectedLattice hp hp₅ hA (BandedPoints.empty T) fun i => i.elim0
  have hfr := fun c (hc : c < m) => finrank_connectedLattice hp hp₅ hA (P.recolour fun _ => 2 * c)
    fun _ => ⟨even_two_mul c, by show 2 * c + 3 ≤ 2 * m + 1; omega⟩
  have hJ : Finite J := Module.Finite.finite_basis b
  have hι : ∀ c < m, Finite (ι c) := fun c hc => by
    have h1 := Finite.of_equiv _ e.symm
    refine Finite.of_injective (fun i : ι c => (⟨⟨c, hc⟩, i, ⟨0, Nat.sub_pos_of_lt hc⟩⟩ :
      Σ c : Fin m, ι c × Fin (m - c))) fun i j h => ?_
    simpa using h
  -- the vectors in the lattice
  have hw : ∀ c < m, ∃ w : ι c → connectedLattice (2 * m + 1) A (P.recolour fun _ => 2 * c),
      (∀ i, (w i : PointStateSpace (2 * m + 1) A (P.recolour fun _ => 2 * c)) = v c i) ∧
        ⊤ ≤ Submodule.span (integralRing (2 * m + 1) A) (range w) := fun c hc => by
    refine ⟨fun i => ⟨v c i, hv c hc ▸ Submodule.subset_span ⟨i, rfl⟩⟩, fun i => rfl, ?_⟩
    rw [← Submodule.map_le_map_iff_of_injective (Submodule.subtype_injective _), Submodule.map_span,
      ← range_comp, Submodule.map_top, Submodule.range_subtype]
    exact (hv c hc).ge
  have hle : ∀ c ∈ Finset.range m, (m - c) * finrank ℂ (PointStateSpace (2 * m + 1) A
      (P.recolour fun _ => 2 * c)) ≤ (m - c) * Nat.card (ι c) := fun c hc => by
    have hc := Finset.mem_range.1 hc
    have := hι c hc
    have := Fintype.ofFinite (ι c)
    obtain ⟨w, -, hw⟩ := hw c hc
    refine Nat.mul_le_mul_left _ ?_
    rw [← (hfr c hc).2.2, ← finrank_top, ← top_unique hw, Nat.card_eq_fintype_card]
    exact finrank_range_le_card w
  have hsum := sum_finrank_recolour hA (by omega) P hP H hH H' hH'
  have hcard : finrank ℂ (PointStateSpace (2 * m + 1) A (BandedPoints.empty T)) =
      ∑ c ∈ Finset.range m, (m - c) * Nat.card (ι c) := by
    have : ∀ c : Fin m, Finite (ι c) := fun c => hι c c.2
    rw [← hT, finrank_eq_nat_card_basis b, ← Nat.card_congr e, Nat.card_sigma, Finset.sum_range]
    exact Finset.sum_congr rfl fun c _ => by rw [Nat.card_prod, Nat.card_fin, mul_comm]
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (hsum.trans hcard) c (Finset.mem_range.2 hc)
  have := hι c hc
  have := Fintype.ofFinite (ι c)
  obtain ⟨w, hwv, hw⟩ := hw c hc
  obtain ⟨h1, h2, h3⟩ := hfr c hc
  refine ⟨basisOfTopLeSpanOfCardEqFinrank w hw ?_, fun i => ?_⟩
  · rw [h3, ← Nat.card_eq_fintype_card]
    exact (Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hc) heq).symm
  · rw [coe_basisOfTopLeSpanOfCardEqFinrank, hwv]

end FurtherTheorems.GraphLikeBasis
