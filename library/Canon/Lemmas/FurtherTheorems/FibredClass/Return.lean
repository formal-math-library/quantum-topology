/-
Changing the first returns of a homeomorphism to the pieces that it permutes.
-/
import Canon.Topology.IsotopyClasses
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Prescribing first returns

Let a homeomorphism `p` permute finitely many disjoint closed pieces of a space.  If the isotopies
of the pieces extend to the space, then `p` can be changed by an isotopy such that its first return
to one piece of each cycle is any given map isotopic to the original one.

## Main results

* `FurtherTheorems.FibredClass.exists_isotopicThrough_of_pieces`: isotopies of the parts of a finite
  disjoint union form an isotopy of the whole.
* `FurtherTheorems.FibredClass.exists_return`: prescribed first returns.
-/

open Set Function Topology
open Homeomorph (IsotopicThrough)

namespace FurtherTheorems.FibredClass

section Pieces

variable {S K : Type*} [TopologicalSpace S] [Finite K] {Q : K → Set S}

/-- The union of finitely many disjoint closed sets is their topological sum. -/
theorem exists_homeomorph_sigma (hQ : ∀ k, IsClosed (Q k)) (hd : Pairwise (Disjoint on Q)) :
    ∃ j : (Σ k, Q k) ≃ₜ ↥(⋃ k, Q k), ∀ z, (j z : S) = z.2 := by
  let f : (Σ k, Q k) → ↥(⋃ k, Q k) := fun z => ⟨z.2, mem_iUnion_of_mem z.1 z.2.2⟩
  have hb : Bijective f := by
    refine ⟨fun ⟨k, x⟩ ⟨l, y⟩ h => ?_, fun ⟨x, hx⟩ => ?_⟩
    · have h' : (x : S) = y := congrArg Subtype.val h
      obtain rfl : k = l := by_contra fun hne => disjoint_left.1 (hd hne) x.2 (h' ▸ y.2)
      exact congrArg _ (Subtype.ext h')
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      exact ⟨⟨k, x, hk⟩, rfl⟩
  have hc : Continuous f := continuous_sigma fun k => continuous_subtype_val.subtype_mk _
  have hcl : IsClosedMap f := fun C hC => by
    have : f '' C = Subtype.val ⁻¹' ⋃ k, Subtype.val '' {x : Q k | (⟨k, x⟩ : Σ k, Q k) ∈ C} := by
      ext x
      simp only [mem_image, mem_preimage, mem_iUnion, mem_ofPred_eq]
      exact ⟨fun ⟨z, hz, h⟩ => ⟨z.1, z.2, hz, congrArg Subtype.val h⟩,
        fun ⟨k, z, hz, h⟩ => ⟨⟨k, z⟩, hz, Subtype.ext h⟩⟩
    rw [this]
    exact (isClosed_iUnion_of_finite fun k => (hQ k).isClosedEmbedding_subtypeVal.isClosedMap _
      (hC.preimage continuous_sigmaMk)).preimage continuous_subtype_val
  exact ⟨(Equiv.ofBijective _ hb).toHomeomorphOfContinuousClosed hc hcl, fun z => rfl⟩

/-- **Isotopies of finitely many disjoint closed sets** form an isotopy of their union. -/
theorem exists_isotopicThrough_of_pieces (hQ : ∀ k, IsClosed (Q k))
    (hd : Pairwise (Disjoint on Q)) (e : ∀ k, Q k ≃ₜ Q k)
    (he : ∀ k, IsotopicThrough ⊤ (e k) 1) :
    ∃ E : ↥(⋃ k, Q k) ≃ₜ ↥(⋃ k, Q k), IsotopicThrough ⊤ E 1 ∧
      ∀ k (x : Q k), (E ⟨x, mem_iUnion_of_mem k x.2⟩ : S) = e k x := by
  obtain ⟨j, hj⟩ := exists_homeomorph_sigma hQ hd
  choose F hF0 hF1 hF using fun k => Homeomorph.isotopicThrough_iff.1 (he k)
  choose g hg hgF using hF
  have hsig : ∀ e : ∀ k, Q k ≃ₜ Q k, ∃ E : ↥(⋃ k, Q k) ≃ₜ ↥(⋃ k, Q k),
      ∀ k (x : Q k), (E ⟨x, mem_iUnion_of_mem k x.2⟩ : S) = e k x := fun e => by
    refine ⟨(j.symm.trans ((IsHomeomorph.sigmaMap bijective_id
      fun k => (e k).isHomeomorph).homeomorph _)).trans j, fun k x => ?_⟩
    have : j.symm ⟨x, mem_iUnion_of_mem k x.2⟩ = ⟨k, x⟩ :=
      j.symm_apply_eq.2 (Subtype.ext (hj ⟨k, x⟩).symm)
    simp only [Homeomorph.trans_apply, this]
    exact hj _
  choose G hG using fun t : unitInterval => hsig fun k => g k t
  obtain ⟨E, hE⟩ := hsig e
  have hc : Continuous fun z : unitInterval × ↥(⋃ k, Q k) => G z.1 z.2 := by
    refine (locallyFinite_of_finite
      fun k => {z : unitInterval × ↥(⋃ k, Q k) | (z.2 : S) ∈ Q k}).continuous
      (eq_univ_of_forall fun z => ?_)
      (fun k => (hQ k).preimage (continuous_subtype_val.comp continuous_snd)) fun k => ?_
    · obtain ⟨k, hk⟩ := mem_iUnion.1 z.2.2
      exact mem_iUnion.2 ⟨k, hk⟩
    rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
    have h1 : Continuous fun z : {z : unitInterval × ↥(⋃ k, Q k) | (z.2 : S) ∈ Q k} =>
        ((F k (z.1.1, ⟨z.1.2, z.2⟩) : Q k) : S) := by fun_prop
    refine h1.congr fun z => ?_
    rw [← hgF k z.1.1, ← hG]
    rfl
  refine ⟨E, Homeomorph.isotopicThrough_iff.2 ⟨⟨_, hc⟩, fun ⟨x, hx⟩ => ?_, fun ⟨x, hx⟩ => ?_,
    fun t => ⟨G t, Subgroup.mem_top _, fun x => rfl⟩⟩, hE⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    refine Subtype.ext ((hG 0 k ⟨x, hk⟩).trans ?_)
    rw [hE k ⟨x, hk⟩, hgF, hF0]
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    refine Subtype.ext ((hG 1 k ⟨x, hk⟩).trans ?_)
    rw [hgF, hF1]
    rfl

end Pieces

variable {S K : Type*}

/-- If `E` is the identity on the pieces that a point visits before it returns, then the first
return of `E ∘ p` is that of `p`, followed by `E`. -/
theorem iterate_comp_eqOn {p E : S → S} {σ : K → K} {Q : K → Set S}
    (hp : ∀ k, MapsTo p (Q k) (Q (σ k))) {k : K} {n : ℕ} (hn : 0 < n)
    (hE : ∀ i, 0 < i → i < n → EqOn E id (Q (σ^[i] k))) :
    EqOn (E ∘ p)^[n] (E ∘ p^[n]) (Q k) := by
  have hit : ∀ i, MapsTo p^[i] (Q k) (Q (σ^[i] k)) := fun i => by
    induction i with
    | zero => exact mapsTo_id _
    | succ i ih =>
      rw [iterate_succ', iterate_succ']
      exact (hp _).comp ih
  have h : ∀ i < n, EqOn (E ∘ p)^[i] p^[i] (Q k) := fun i hi => by
    induction i with
    | zero => exact fun x _ => rfl
    | succ i ih =>
      intro x hx
      rw [iterate_succ_apply', ih (by omega) hx, comp_apply, ← iterate_succ_apply' p]
      exact hE _ i.succ_pos hi (hit _ hx)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  intro x hx
  rw [iterate_succ_apply', h m m.lt_succ_self hx, comp_apply, ← iterate_succ_apply' p]
  rfl

variable [TopologicalSpace S] [Finite K] {G : Subgroup (S ≃ₜ S)} {p : S ≃ₜ S} {σ : Equiv.Perm K}
  {Q : K → Set S}

/-- **Prescribed first returns.**  The homeomorphism `p` permutes the disjoint closed pieces `Q k`,
and every isotopy of their union extends to the space.  Let `r k` be isotopic to the first return
`g k` of `p` to `Q k`.  Then `p` followed by a homeomorphism isotopic to the identity, which keeps
the pieces, has the first return `r k` for one `k` in each cycle. -/
theorem exists_return (hQ : ∀ k, IsClosed (Q k)) (hd : Pairwise (Disjoint on Q))
    (hp : ∀ k, MapsTo p (Q k) (Q (σ k)))
    (hext : ∀ e : ↥(⋃ k, Q k) ≃ₜ ↥(⋃ k, Q k), IsotopicThrough ⊤ e 1 →
      ∃ E : S ≃ₜ S, IsotopicThrough G E 1 ∧ ∀ x : ↥(⋃ k, Q k), E x = e x)
    {g r : ∀ k, Q k ≃ₜ Q k} (hg : ∀ k (x : Q k), (g k x : S) = p^[minimalPeriod σ k] x)
    (hr : ∀ k, IsotopicThrough ⊤ (r k) (g k)) :
    ∃ E : S ≃ₜ S, IsotopicThrough G E 1 ∧ (∀ k, MapsTo E (Q k) (Q k)) ∧
      ∀ k, ∃ l, σ.SameCycle k l ∧ ∀ x : Q l, (E ∘ p)^[minimalPeriod σ l] x = r l x := by
  classical
  -- one piece in each cycle
  let c : K → K := fun k => (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) k).out
  have hc : ∀ k, σ.SameCycle k (c k) := fun k => 
    (Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid σ) k).symm
  have hc' : ∀ {k l}, σ.SameCycle k l → c k = c l := fun h =>
    congrArg Quotient.out (Quotient.sound h)
  obtain ⟨e, he, heQ⟩ := exists_isotopicThrough_of_pieces hQ hd
    (fun k => if c k = k then r k * (g k)⁻¹ else 1) fun k => by
      split_ifs
      · simpa using (hr k).mul (.refl (Subgroup.mem_top (g k)⁻¹))
      · exact .refl (Subgroup.mem_top _)
  obtain ⟨E, hE, hEe⟩ := hext e he
  have hEQ : ∀ k (x : Q k), E x = (if c k = k then r k * (g k)⁻¹ else 1 : Q k ≃ₜ Q k) x :=
    fun k x => (hEe ⟨x, mem_iUnion_of_mem k x.2⟩).trans (heQ k x)
  refine ⟨E, hE, fun k x hx => hEQ k ⟨x, hx⟩ ▸ Subtype.coe_prop _, fun k => ⟨c k, hc k,
    fun x => ?_⟩⟩
  have hcc : c (c k) = c k := (hc' (hc k)).symm
  have hn : 0 < minimalPeriod σ (c k) := minimalPeriod_pos_of_mem_periodicPts
    (σ.injective.mem_periodicPts (c k))
  rw [iterate_comp_eqOn hp hn (fun i h0 hi y hy => ?_) x.2, comp_apply, ← hg, hEQ, if_pos hcc]
  · simp
  · -- the other pieces of the cycle are not moved
    refine (hEQ _ ⟨y, hy⟩).trans ?_
    rw [if_neg fun h => ?_]
    · rfl
    · have h1 : σ.SameCycle (c k) (σ^[i] (c k)) :=
        ⟨i, by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩
      exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod h0.ne' hi
        (h.symm.trans ((hc' h1).symm.trans hcc))

end FurtherTheorems.FibredClass
