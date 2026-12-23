/-
Charts of the stable maps of genus zero in which the branch points are coordinates.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.BranchForm
import Canon.Lemmas.GromovWitten.VirtualClass.Divisors
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.FormCoordinates
import Canon.Lemmas.StableMappingClass.Moduli.Basic.OrbifoldChart
import Canon.Lemmas.StableMappingClass.Recon.Framed.Transition.PointLift

/-!
# Branch points as coordinates

A stable map of genus zero and degree `d` has `2 d - 2` branch points, as many as the dimension of
the space of these maps.  Charts in which the branch map is generically holomorphic and injective
are compatible: near general points the branch points are common coordinates.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.HasBranchCoordinates`

## Main results

* `GromovWitten.FixedMaps.StableMap.HasBranchCoordinates.isCompatible`
* `GromovWitten.FixedMaps.StableMap.HasBranchCoordinates.exists_injective`: maps with different
  branch points are dense.
-/

open Filter Function Polynomial Set Topology StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten

variable {d r : ℕ}

/-- The polynomial with given zeros in the last chart. -/
theorem FormSpace.ofPoints_coe (b : Fin r → ℂ) :
    ofPoints ⟨Finset.univ.val.map fun j => (b j : OnePoint ℂ), by simp⟩ =
      chart (Fin.last r) fun i => (∏ j, (X - C (b j))).coeff i := by
  refine congrArg mk (Subtype.ext (funext fun i => ?_))
  change (rootPolynomial (Finset.univ.val.map fun j => (b j : OnePoint ℂ))).coeff i = _
  have h1 : rootPolynomial (Finset.univ.val.map fun j => (b j : OnePoint ℂ)) =
      ∏ j, (X - C (b j)) := by
    rw [rootPolynomial, Multiset.map_map]
    rfl
  rw [h1]
  induction i using (Fin.last r).succAboveCases with
  | x =>
    refine Eq.trans ?_ (FormSpace.chartForm_same _ _).symm
    have := monic_prod_X_sub_C b Finset.univ
    rwa [Monic, leadingCoeff, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ,
      Fintype.card_fin] at this
  | p i =>
    refine Eq.trans ?_ (FormSpace.chartForm_succAbove _ _ i).symm
    rw [Fin.succAbove_last]
    rfl

/-- Monic polynomials with different zeros are dense. -/
theorem exists_injective_coeff_mem {O : Set (Fin r → ℂ)} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ b : Fin r → ℂ, Injective b ∧ (fun i : Fin r => (∏ j, (X - C (b j))).coeff i) ∈ O := by
  obtain ⟨a, ha⟩ := hne
  -- the zeros of a polynomial
  obtain ⟨b, hb⟩ : ∃ b : Fin r → ℂ, (fun i : Fin r => (∏ j, (X - C (b j))).coeff i) = a := by
    set q : ℂ[X] := ∑ i : Fin r, C (a i) * X ^ (i : ℕ)
    have hq : q.degree < r := degree_sum_fin_lt a
    have hm : (X ^ r + q).Monic := monic_X_pow_add hq
    have hn : (X ^ r + q).natDegree = r := by
      rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
    obtain ⟨L, hL⟩ := Quot.exists_rep (X ^ r + q).roots
    have hc : L.length = r := (congrArg Multiset.card hL).trans
      ((IsAlgClosed.splits (X ^ r + q)).natDegree_eq_card_roots.symm.trans hn)
    have h1 : (L.map fun z => X - C z).prod = X ^ r + q := by
      rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm
        (IsAlgClosed.splits (X ^ r + q)).natDegree_eq_card_roots.symm, ← hL]
      rfl
    subst hc
    refine ⟨L.get, funext fun i => ?_⟩
    have h2 : ∏ j, (X - C (L.get j)) = (L.map fun z => X - C z).prod :=
      Fin.prod_univ_fun_getElem L fun z => X - C z
    rw [h2, h1, coeff_add, coeff_X_pow, if_neg i.2.ne, zero_add, finsetSum_coeff]
    simp [coeff_X_pow, Fin.val_inj]
  have h1 : ∀ᶠ t in 𝓝 (0 : ℂ), (fun i : Fin r => (∏ j, (X - C (b j + t * j))).coeff i) ∈ O := by
    refine ContinuousAt.eventually_mem (continuousAt_pi.2 fun i => (differentiableAt_coeff_prod
      (P := fun t j => b j + t * j) (fun k => by fun_prop) _ _).continuousAt) ?_
    simpa [hb] using hO.mem_nhds ha
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i j : Fin r, i ≠ j → b i + t * i ≠ b j + t * j := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun _ h => absurd hij h
    have h3 : ((i : ℕ) : ℂ) - (j : ℕ) ≠ 0 :=
      sub_ne_zero.2 fun h => hij (Fin.ext (Nat.cast_injective h))
    have h4 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ (b j - b i) / ((i : ℕ) - (j : ℕ)) := by
      rcases eq_or_ne 0 ((b j - b i) / ((i : ℕ) - (j : ℕ))) with h | h
      · rw [← h]
        exact self_mem_nhdsWithin
      · exact (eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds
    exact h4.mono fun t ht _ h => ht (by
      rw [eq_div_iff h3]
      linear_combination h)
  obtain ⟨t, ht, ht'⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and h2).exists
  exact ⟨_, fun i j hij => by_contra fun h => ht' i j h hij, ht⟩

namespace FixedMaps.StableMap

variable {hd : 0 < d} {hr : r + 2 = 2 * 0 + 2 * d}

/-- In every open part of `S` the coefficients of the polynomial of the branch points of `ψ v` are
somewhere a holomorphic and injective function of `v`. -/
def HasBranchCoordinates (hd : 0 < d) (hr : r + 2 = 2 * 0 + 2 * d) (S : Set (Fin r → ℂ))
    (ψ : (Fin r → ℂ) → Moduli 0 0 d) : Prop :=
  ∀ U ⊆ S, IsOpen U → U.Nonempty → ∃ W ⊆ U, IsOpen W ∧ W.Nonempty ∧
    ∃ G : (Fin r → ℂ) → Fin r → ℂ, DifferentiableOn ℂ G W ∧ InjOn G W ∧
      ∀ v ∈ W, (ψ v).branchForm hd hr = FormSpace.chart (Fin.last r) (G v)

/-- **Charts with branch coordinates are compatible.** -/
theorem HasBranchCoordinates.isCompatible {X : Type*} [TopologicalSpace X] {F : X → Moduli 0 0 d}
    {c c' : OrbifoldChart r X} (hc : HasBranchCoordinates hd hr c.source (F ∘ c.toFun))
    (hc' : HasBranchCoordinates hd hr c'.source (F ∘ c'.toFun)) : c.IsCompatible c' := by
  intro U hU hUo ⟨v, hv⟩ hmap
  obtain ⟨w, hw, hwv⟩ := hmap hv
  obtain ⟨W', hW', hW'o, ⟨w', hw'⟩, G', hG', hG'i, hG'e⟩ :=
    hc' (c'.source ∩ c'.toFun ⁻¹' (c.toFun '' U)) inter_subset_left
      (c'.continuousOn.isOpen_inter_preimage c'.isOpen_source (c.isOpen_image U hU hUo))
      ⟨w, hw, v, hv, hwv.symm⟩
  obtain ⟨u, hu, huw⟩ := (hW' hw').2
  obtain ⟨W, hW, hWo, hWne, G, hG, hGi, hGe⟩ := hc (U ∩ c.toFun ⁻¹' (c'.toFun '' W'))
    (inter_subset_left.trans hU) ((c.continuousOn.mono hU).isOpen_inter_preimage hUo
      (c'.isOpen_image W' (hW'.trans inter_subset_left) hW'o)) ⟨u, hu, w', hw', huw.symm⟩
  obtain ⟨β, hβ, -, hβG⟩ := exists_differentiableOn_inverse hW'o hG' hG'i
  have key : ∀ u ∈ W, G u ∈ G' '' W' ∧ β (G u) ∈ c'.source ∧ c'.toFun (β (G u)) = c.toFun u ∧
      G' (β (G u)) = G u := fun u hu => by
    obtain ⟨w, hw, hwu⟩ := (hW hu).2
    have hGw : G' w = G u := (FormSpace.isOpenEmbedding_chart _).injective
      ((hG'e w hw).symm.trans ((congrArg (fun x => (F x).branchForm hd hr) hwu).trans (hGe u hu)))
    rw [← hGw, hβG w hw]
    exact ⟨mem_image_of_mem _ hw, (hW' hw).1, hwu, rfl⟩
  refine ⟨W, hW.trans inter_subset_left, hWo, hWne, β ∘ G, hβ.comp hG fun u hu => (key u hu).1,
    fun u hu v hv huv => hGi hu hv ?_, fun u hu => (key u hu).2.1, fun u hu => (key u hu).2.2.1⟩
  rw [← (key u hu).2.2.2, ← (key v hv).2.2.2]
  exact congrArg G' huv

/-- **Stable maps with different branch points in the plane are dense.** -/
theorem HasBranchCoordinates.exists_injective {S : Set (Fin r → ℂ)} {ψ : (Fin r → ℂ) → Moduli 0 0 d}
    (h : HasBranchCoordinates hd hr S ψ) {U : Set (Fin r → ℂ)} (hU : U ⊆ S) (hUo : IsOpen U)
    (hne : U.Nonempty) : ∃ v ∈ U, ∃ b : Fin r → ℂ, Injective b ∧
      (ψ v).branchPoints = Finset.univ.val.map fun j => (b j : OnePoint ℂ) := by
  obtain ⟨W, hW, hWo, hWne, G, hG, hGi, hGe⟩ := h U hU hUo hne
  obtain ⟨-, -, ho, -⟩ := exists_differentiableOn_inverse hWo hG hGi
  obtain ⟨b, hb, v, hv, hvb⟩ := exists_injective_coeff_mem ho (hWne.image G)
  have h1 := (hGe v hv).trans ((congrArg (FormSpace.chart (Fin.last r)) hvb).trans
    (FormSpace.ofPoints_coe b).symm)
  exact ⟨v, hW hv, b, hb, congrArg Subtype.val (FormSpace.bijective_ofPoints.1 h1)⟩

end FixedMaps.StableMap

end GromovWitten
