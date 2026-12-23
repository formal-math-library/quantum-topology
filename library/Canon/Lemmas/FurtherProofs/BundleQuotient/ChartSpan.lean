import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionUnimodular
import Canon.Lemmas.FurtherProofs.BundleQuotient.ChartCohomology
import Canon.Lemmas.FurtherProofs.BundleQuotient.GeneratedLattice

/-!
# Generated lattices on a chart

Let `t` be a non-constant element of a curve field.  A vector in the lattices that finitely many
vectors generate at the places where `t` is finite is a combination with coefficients regular there.
If at some place a lattice is dual to another, the matrix of the pairings of their generators has an
invertible minor.

## Main results

* `CurveField.exists_place_of_ideal`: the zeros of an ideal on a chart.
* `CurveField.exists_sum_smul_eq`: combinations on a chart.
* `CurveField.exists_det_inv_mem`: an invertible minor.
-/

open AlgebraicSet Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  {t : K} (ht : Transcendental k t)

include ht

/-- **Ideals on a chart have zeros**: the elements of a proper ideal of the functions regular where
`t` is finite are not invertible at one of these places. -/
theorem exists_place_of_ideal {B : Type*} [CommRing B] {ψ : B →+* K} (hψ : Function.Injective ψ)
    (hreg : ∀ z, z ∈ Set.range ψ ↔ IsRegularAway k t z) {I : Ideal B} (hI : I ≠ ⊤) :
    ∃ x : Place k K, t ∈ x.ring ∧ ∀ b ∈ I, ψ b ∈ x.ring.nonunits := by
  have hI' : I.map ψ.rangeRestrict ≠ ⊤ := by
    let e : B ≃+* ψ.range := RingEquiv.ofBijective ψ.rangeRestrict
      ⟨fun a b h => hψ (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩
    have h := Ideal.comap_map_of_bijective e e.bijective (I := I)
    intro htop
    refine hI (h.symm.trans ?_)
    rw [show I.map e = I.map ψ.rangeRestrict from rfl, htop, Ideal.comap_top]
  obtain ⟨W, hW, hIW⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI'
  have hmem (z : K) (hz : IsRegularAway k t z) : z ∈ W := by
    obtain ⟨b, rfl⟩ := (hreg z).2 hz
    exact hW ⟨b, rfl⟩
  by_cases htop : W = ⊤
  · obtain ⟨x, hx⟩ := exists_notMem_ring (k := k) (t := t⁻¹) fun h => ht (inv_inv t ▸ h.inv)
    refine ⟨x, by simpa using (x.ring.mem_or_inv_mem t⁻¹).resolve_left hx, fun b hb => ?_⟩
    have h := W.mem_nonunits_iff_or.1 (hIW ⟨_, Ideal.mem_map_of_mem _ hb, rfl⟩)
    exact x.ring.mem_nonunits_iff_or.2 (.inl (h.resolve_right fun h => h (htop ▸ trivial)))
  · obtain ⟨x, rfl⟩ := exists_place_ring_eq W (fun c => hmem _ fun x _ => x.algebraMap_mem c) htop
    exact ⟨x, hmem t fun x hx => hx, fun b hb => hIW ⟨_, Ideal.mem_map_of_mem _ hb, rfl⟩⟩

variable {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]

omit ht [IsAlgClosed k] [IsCurveField k K] in
/-- The combinations with regular coefficients. -/
theorem mem_generatedLattice_iff {ι : Type*} [Fintype ι] {w : ι → V} {x : Place k K} {v : V} :
    v ∈ generatedLattice w x ↔ ∃ f : ι → K, (∀ i, f i ∈ x.ring) ∧ ∑ i, f i • w i = v := by
  classical
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨f, hf, i, rfl⟩ := hv
      refine ⟨Pi.single i f, fun j => ?_, by simp [Pi.single_apply]⟩
      rw [Pi.single_apply]
      split_ifs
      · exact hf
      · exact zero_mem _
    | zero => exact ⟨0, fun _ => zero_mem _, by simp⟩
    | add v v' _ _ hv hv' =>
      obtain ⟨f, hf, rfl⟩ := hv
      obtain ⟨g, hg, rfl⟩ := hv'
      exact ⟨f + g, fun i => add_mem (hf i) (hg i), by simp [add_smul, Finset.sum_add_distrib]⟩
    | smul c v _ hv =>
      obtain ⟨f, hf, rfl⟩ := hv
      exact ⟨fun i => algebraMap k K c * f i, fun i => mul_mem (x.algebraMap_mem c) (hf i), by
        simp [Finset.smul_sum, mul_smul]⟩
  · rintro ⟨f, hf, rfl⟩
    exact sum_mem fun i _ => smul_mem_generatedLattice w (hf i) i

/-- **Combinations on a chart**: a vector that is a regular combination at every place where `t` is
finite is one with coefficients regular at all these places. -/
theorem exists_sum_smul_eq {ι : Type*} [Fintype ι] {w : ι → V} {v : V}
    (hv : ∀ x : Place k K, t ∈ x.ring → v ∈ generatedLattice w x) :
    ∃ f : ι → K, (∀ i, IsRegularAway k t (f i)) ∧ ∑ i, f i • w i = v := by
  let B : Subring K :=
    { carrier := {f | IsRegularAway k t f}
      mul_mem' := fun ha hb x hx => mul_mem (ha x hx) (hb x hx)
      one_mem' := fun x _ => one_mem _
      add_mem' := fun ha hb x hx => add_mem (ha x hx) (hb x hx)
      zero_mem' := fun x _ => zero_mem _
      neg_mem' := fun ha x hx => neg_mem (ha x hx) }
  let I : Ideal B :=
    { carrier := {b | ∃ f : ι → K, (∀ i, IsRegularAway k t (f i)) ∧ ∑ i, f i • w i = (b : K) • v}
      add_mem' := by
        rintro a b ⟨f, hf, hfa⟩ ⟨g, hg, hgb⟩
        refine ⟨f + g, fun i x hx => add_mem (hf i x hx) (hg i x hx), ?_⟩
        simp [add_smul, Finset.sum_add_distrib, hfa, hgb]
      zero_mem' := ⟨0, fun i x _ => zero_mem _, by simp⟩
      smul_mem' := by
        rintro a b ⟨f, hf, hfb⟩
        refine ⟨fun i => a * f i, fun i x hx => mul_mem (a.2 x hx) (hf i x hx), ?_⟩
        simp [mul_smul, ← Finset.smul_sum, hfb] }
  suffices h : (1 : B) ∈ I by
    obtain ⟨f, hf, hfv⟩ := h
    exact ⟨f, hf, by simpa using hfv⟩
  rw [← Ideal.eq_top_iff_one]
  by_contra hI
  obtain ⟨x, hx, hIx⟩ := exists_place_of_ideal ht (ψ := B.subtype) Subtype.val_injective
    (fun z => by simp; rfl) hI
  obtain ⟨f, hf, hfv⟩ := mem_generatedLattice_iff.1 (hv x hx)
  choose P hP0 hP hP' using fun i => exists_poles (k := k) (f i)
  obtain ⟨h, h0, hhx, hh⟩ := exists_ord_eq_forall_le ht (∑ i, P i) hx
  have hsum (y : Place k K) : (∑ i, P i) y = ∑ i, P i y := Finsupp.finsetSum_apply ..
  have hle (y : Place k K) : 0 ≤ (∑ i, P i) y := hsum y ▸ Finset.sum_nonneg fun i _ => hP0 i y
  have hreg : IsRegularAway k t h := fun y hy =>
    mem_ring_of_ord_nonneg y (((hle y).trans ((mem_ordGE.1 (hh y hy)).resolve_left h0)))
  have hb : (⟨h, hreg⟩ : B) ∈ I := ⟨fun i => h * f i, fun i y hy => ?_, by
    simp [mul_smul, ← Finset.smul_sum, hfv]⟩
  · rcases x.ring.mem_nonunits_iff_or.1 (hIx _ hb) with h' | h'
    · exact h0 h'
    · refine h' (mem_ring_of_ord_nonneg x ?_)
      change 0 ≤ ord x h⁻¹
      rw [ord_inv, hhx, hsum, Finset.sum_eq_zero fun i _ => hP i x (hf i), neg_zero]
  · beta_reduce
    rw [mul_comm]
    refine mul_mem_ring_of_le y (N := (∑ i, P i) y) ?_ (mem_ordGE.1 (hh y hy))
    rw [hsum]
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => hP0 i y) (Finset.mem_univ i))
    rcases y.ring.mem_or_inv_mem (f i) with hi | hi
    · have h1 := hP0 i y
      rcases eq_or_ne (f i) 0 with h2 | h2
      · simpa [h2] using h1
      · have := (mem_ring_iff y h2).1 hi
        omega
    · exact (hP' i y hi).ge

omit ht [IsAlgClosed k] [IsCurveField k K] in
/-- **A perfect pairing has an invertible minor.** -/
theorem exists_det_inv_mem [FiniteDimensional K V] {V' : Type*} [AddCommGroup V'] [Module k V']
    [Module K V'] [IsScalarTower k K V'] {β : V' →ₗ[K] V →ₗ[K] K} (hβ : β.IsPerfPair) {ι : Type*}
    [Finite ι] {w : ι → V} {w' : ι → V'} (hw : Submodule.span K (Set.range w) = ⊤)
    (hw' : Submodule.span K (Set.range w') = ⊤) {x : Place k K}
    (hx : ∀ v, (∀ i, β (w' i) v ∈ x.ring) → v ∈ generatedLattice w x) :
    ∃ f g : Fin (finrank K V) → ι,
      (Matrix.of fun i j => β (w' (f i)) (w (g j))).det ∉ x.ring.nonunits := by
  obtain ⟨g, b, hg, hb⟩ := exists_basis_generatedLattice hw x
  obtain ⟨f, b₀, hf, hb₀⟩ := exists_basis_generatedLattice hw' x
  have : FiniteDimensional K V' := .of_basis b₀
  let e := finCongr (finrank_of_isPerfPair β)
  let b' := b₀.reindex e
  -- the dual basis lies in the lattice
  let d (j) : V := β.flip.toPerfPair.symm (b'.coord j)
  have hd (v' j) : β v' (d j) = b'.repr v' j := by simp [d]
  have hdx (j) : d j ∈ basisLattice b x := hb ▸ hx _ fun i => by
    have h : w' i ∈ basisLattice b₀ x := hb₀ ▸ by
      simpa using smul_mem_generatedLattice w' (one_mem x.ring) i
    rw [hd, Basis.repr_reindex_apply]
    exact h _
  let M : Matrix (Fin (finrank K V)) (Fin (finrank K V)) K := Matrix.of fun i j => β (b' i) (b j)
  let c : Matrix (Fin (finrank K V)) (Fin (finrank K V)) K := Matrix.of fun l j => b.repr (d j) l
  have hMc : M * c = 1 := by
    ext i j
    have h : β (b' i) (∑ l, b.repr (d j) l • b l) = b'.repr (b' i) j := by rw [b.sum_repr, hd]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm (b.repr _ _)] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← Finsupp.single_apply, ← b'.repr_self]
    exact h
  have hdet := congrArg Matrix.det hMc
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  have hc : c.det ∈ x.ring := by
    have h := det_mem_ordGE (x := x) (m := 0) (M := c) fun i j => by
      rw [ordGE_zero]
      exact hdx j i
    rwa [mul_zero, ordGE_zero] at h
  refine ⟨f ∘ e.symm, g, fun h => ?_⟩
  have hM : M = Matrix.of fun i j => β (w' ((f ∘ e.symm) i)) (w (g j)) := by
    ext i j
    simp [M, b', hf, hg]
  rw [← hM, ValuationSubring.mem_nonunits_iff_or] at h
  exact h.elim (left_ne_zero_of_mul_eq_one hdet) fun h => h (eq_inv_of_mul_eq_one_right hdet ▸ hc)

end CurveField
