/-
The number of solutions of the branch equation.
-/
import Canon.Lemmas.GromovWitten.CurveBundle.Homotopy
import Canon.Lemmas.GromovWitten.CurveBundle.Stabilizer
import Canon.Lemmas.GromovWitten.Hurwitz.Bridge.Isomorphism
import Canon.Lemmas.GromovWitten.Hurwitz.Bridge.OfCover
import Canon.Lemmas.GromovWitten.Hurwitz.Cover.Existence

/-!
# The number of solutions of the branch equation

The solutions of the branch equation in the total space of the polar bundle correspond to the
framed covers, and so to the factorisations of a permutation with cycles of the lengths `μ i` into
transpositions.  They have no automorphisms but the identity.

## Main results

* `GromovWitten.exists_branchSolutions`: the solutions by their curves.
* `GromovWitten.exists_finset_solutions`: the solutions as points of the total space.
-/

open Set Function StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

open CurveBundle

variable {g n r N : ℕ} {μ k : Fin n → ℕ}
  {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ} {β : Fin r → ℂ}

/-- **The solutions of the branch equation** are as many as the factorisations into transpositions,
and they have no automorphisms but the identity. -/
theorem exists_branchSolutions (k : Fin n → ℕ) (hz : IsMarkCoordinates (N + 1) z)
    (hN : ∀ i, μ i ≤ N) (hμ : ∀ i, 0 < μ i) (hβ : Injective β) (hn : 0 < n)
    (hr : r + 2 = 2 * g + n + ∑ i, μ i) (hg : 2 < 2 * g + n) :
    ∃ Z : Finset (polarBundle g μ k).Total, Z.card = (factorisations μ r).ncard ∧
      ∀ {C : StableNodalCurve g n} (v : (polarBundle g μ k).fibre C),
        (.mk v ∈ Z ↔ ∃ f, IsBranchSolution C (z C) β v f) ∧
          (.mk v ∈ Z → ∀ (e) (he : IsNodalIso C C e), (polarBundle g μ k).map e he v = v →
            e = biholRefl C.carrier) := by
  classical
  have hr0 : 0 < r := by omega
  obtain ⟨M, hM, hiso⟩ := FramedCover.exists_monodromy hβ hμ hn
  set S : Set (polarBundle g μ k).Total :=
    {x | ∃ (C : StableNodalCurve g n) (v : (polarBundle g μ k).fibre C) (f : C.carrier → ℂ),
      IsBranchSolution C (z C) β v f ∧ Total.mk v = x} with hS
  choose C v f h hx using fun x : S => x.2
  let G : S → Fin r → Equiv.Perm (Σ i, Fin (μ i)) := fun x => M ((h x).cover hz hμ hβ)
  have hG : Injective G := fun x y hxy => by
    obtain ⟨e, he⟩ := (hiso _ _).1.1 hxy
    obtain ⟨he, hv⟩ := ((h x).isIso_cover_iff hz hN hμ hβ hr0 (h y) e).1 he
    exact Subtype.ext ((hx x).symm.trans ((Total.mk_eq_mk_iff.2 ⟨e, he, hv⟩).trans (hx y)))
  have hGr : range G = factorisations μ r := by
    refine Subset.antisymm (fun _ ⟨x, hx⟩ => hM ▸ ⟨_, hx⟩) fun τ hτ => ?_
    obtain ⟨K, rfl⟩ := hM.symm ▸ hτ
    obtain ⟨D, w, f', h', e, he⟩ := K.exists_isBranchSolution hz hμ hβ hr hg
    refine ⟨⟨Total.mk (V := polarBundle g μ k) w, D, w, f', h', rfl⟩, ?_⟩
    obtain ⟨e', he', hv⟩ := Total.mk_eq_mk_iff.1 (hx ⟨Total.mk (V := polarBundle g μ k) w, D, w, f',
      h', rfl⟩)
    exact ((hiso _ (h'.cover hz hμ hβ)).1.2 ⟨e', ((h _).isIso_cover_iff hz hN hμ hβ hr0 h' e').2
      ⟨he', hv⟩⟩).trans ((hiso K _).1.2 ⟨e, he⟩).symm
  have := Finite.of_injective G hG
  have hmem : ∀ {C : StableNodalCurve g n} (v : (polarBundle g μ k).fibre C),
      Total.mk v ∈ S ↔ ∃ f, IsBranchSolution C (z C) β v f := fun {C} v => by
    refine ⟨?_, fun ⟨f, hf⟩ => ⟨C, v, f, hf, rfl⟩⟩
    rintro ⟨D, w, f, hf, hw⟩
    obtain ⟨e, he, rfl⟩ := Total.mk_eq_mk_iff.1 hw.symm
    exact ⟨_, .comp hz hN hμ he hf⟩
  refine ⟨S.toFinite.toFinset, ?_, fun {C} v => ?_⟩
  · rw [← ncard_eq_toFinset_card _ S.toFinite, ← hGr, ← image_univ, ncard_image_of_injective _ hG,
      ncard_univ]
    rfl
  · rw [Finite.mem_toFinset, hmem]
    refine ⟨Iff.rfl, fun ⟨f, hf⟩ e he hv => (hiso _ _).2 e _
      ((hf.isIso_cover_iff hz hN hμ hβ hr0 hf e).2 ⟨he, hv⟩)
      ((hf.isIso_cover_iff hz hN hμ hβ hr0 hf _).2 ⟨isNodalIso_refl C, map_refl _ C v⟩)⟩

/-- The centred power sums of numbers with the sum zero. -/
theorem centredPowerSum_of_sum_eq_zero (hβ : ∑ j, β j = 0) (l : ℕ) :
    centredPowerSum l (Finset.univ.val.map β) = ∑ j, β j ^ l := by
  rw [centredPowerSum, show (Finset.univ.val.map β).sum = 0 from hβ]
  simp only [zero_div, sub_zero, powerSum_apply, Multiset.map_map]
  rfl

/-- **The common solutions** of the pairing with the differentials and of the branch map, for
different numbers with the sum zero: they have no automorphisms, and their number is that of the
factorisations into transpositions. -/
theorem exists_finset_solutions {d m : ℕ} (e : Fin d ≃ Σ i : Fin n, Unit ⊕ Fin (μ i - 1))
    (hz : IsMarkCoordinates (N + 1) z) (hN : ∀ i, μ i ≤ N) (hμ : ∀ i, 0 < μ i) (hn : 0 < n)
    (hg : 2 < 2 * g + n) (hr : r + 3 = 2 * g + n + ∑ i, μ i) (hw : ∀ _, 0 < _)
    {β : Fin (r + 1) → ℂ} (hβ : Injective β) (hβ0 : ∑ i, β i = 0) :
    ∃ Z : Finset ((polarBundle g μ k).reindex e).Total,
      (∀ x, x ∈ Z ↔ Total.map (V := polarBundle g μ k) (V' := (hodgeBundle g n).dual.power m)
          (fun _ => polarForm hz _) (fun _ _ _ he v => polarForm_map hz hN m he v) x ∈
            range ((hodgeBundle g n).dual.power m).zeroSection ∧
          branchMap (μ := μ) (k := k) z r x = fun l => ∑ j, β j ^ (l.1 + 2)) ∧
        (∀ x ∈ Z, (((polarBundle g μ k).reindex e).orbibundle hw hg).stabilizerCard x = 1) ∧
          Z.card = (factorisations μ (r + 1)).ncard := by
  obtain ⟨Z, hZ, h⟩ := exists_branchSolutions k hz hN hμ hβ hn (by omega) hg
  refine ⟨Z, fun x => ?_, fun x hx => ?_, hZ⟩
  · obtain ⟨C, v, rfl⟩ := Total.exists_mk x
    refine (h v).1.trans ((exists_isBranchSolution_iff hz hN hμ (by omega) v).trans ?_)
    refine and_congr (Total.mk_mem_range_zeroSection).symm ?_
    simp only [centredPowerSum_of_sum_eq_zero hβ0]
    rfl
  · obtain ⟨C, v, rfl⟩ := Total.exists_mk x
    have h1 := (h v).2 hx
    rw [stabilizerCard_orbibundle]
    exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun ⟨e, he, hev⟩ ⟨e', he', hev'⟩ =>
      Subtype.ext ((h1 e he hev).trans (h1 e' he' hev').symm)⟩,
      ⟨⟨_, isNodalIso_refl C, map_refl _ C v⟩⟩⟩

end GromovWitten
