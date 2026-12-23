/-
The signs of a tensor product of factors, counted from the other side.
-/
import Canon.Lemmas.FoamCategories.Comparison.DiagramComplex
import Canon.Lemmas.FoamCategories.Comparison.TotalPermutation

/-!
# Counting signs from the other side

The differentials of a tensor product of factors carry signs that count the parities, or the
homological degrees, of the factors before a place. Counting those after it instead gives an
isomorphic complex: a basis element changes by minus one to the number of pairs of odd entries.

* `FoamCat.ColouredKR.nonempty_totalHomology_equiv_parityAfter`: the parities after a place.
* `FoamCat.ColouredKR.nonempty_totalHomology_equiv_homDegreeAfter`: the degrees after a place.
-/

namespace FoamCat.ColouredKR

open MvPolynomial

variable {k σ : Type} [CommRing k] {m : ℕ} {F : Fin m → Factor k σ} {wt : σ → ℤ} {γ : ℤ}

/-- A sign for every basis element that exchanges the signs of both differentials for others keeps
the homology. -/
theorem nonempty_totalHomology_equiv_of_sign (hT : IsTotalComplex F wt γ)
    {D Δ : Total F →ₗ[MvPolynomial σ k] Total F} {a b : (∀ i, (F i).Gen) → Fin m → ℤ}
    (hD : ∀ g, D (Finsupp.single g 1) =
      ∑ i, ((a g i).negOnePow : ℤ) • ((F i).d (g i)).mapDomain (Function.update g i))
    (hΔ : ∀ g, Δ (Finsupp.single g 1) =
      ∑ i, ((b g i).negOnePow : ℤ) • ((F i).δ (g i)).mapDomain (Function.update g i))
    (sgn : (∀ i, (F i).Gen) → ℤ) (hs : ∀ g, sgn g * sgn g = 1)
    (ha : ∀ g i u, (F i).d (g i) u ≠ 0 → ((parityBefore F g i).negOnePow : ℤ) *
      sgn (Function.update g i u) = sgn g * (a g i).negOnePow)
    (hb : ∀ g i u, (F i).δ (g i) u ≠ 0 → ((homDegreeBefore F g i).negOnePow : ℤ) *
      sgn (Function.update g i u) = sgn g * (b g i).negOnePow) (ε : ZMod 2) (i j : ℤ) :
    Nonempty (totalHomology F wt ε i j ≃ₗ[k]
      cycleHomology (D.restrictScalars k) (Δ.restrictScalars k) (totalPiece F wt ε (i - 1) j)
        (totalPiece F wt ε i j)) := by
  classical
  let T : Total F →ₗ[MvPolynomial σ k] Total F :=
    Finsupp.linearCombination (MvPolynomial σ k) fun g =>
      Finsupp.single g ((sgn g : ℤ) : MvPolynomial σ k)
  have hT1 : ∀ g, T (Finsupp.single g 1) = sgn g • Finsupp.single g 1 := fun g => by
    simp [T]
  have hTT : ∀ x, T (T x) = x := fun x => by
    refine LinearMap.congr_fun (Finsupp.lhom_ext fun g p => ?_ : T ∘ₗ T = LinearMap.id) x
    simp [T, mul_assoc, ← Int.cast_mul, hs]
  have hcomm : ∀ (op : ∀ i, (F i).Gen → (F i).Gen →₀ MvPolynomial σ k)
      (s s' : (∀ i, (F i).Gen) → Fin m → ℤ) (_ : ∀ g i u, op i (g i) u ≠ 0 →
        ((s g i).negOnePow : ℤ) * sgn (Function.update g i u) = sgn g * (s' g i).negOnePow) (g),
      T (∑ i, ((s g i).negOnePow : ℤ) • (op i (g i)).mapDomain (Function.update g i)) =
        sgn g • ∑ i, ((s' g i).negOnePow : ℤ) •
          (op i (g i)).mapDomain (Function.update g i) := by
    intro op s s' hsign g
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, ← Finsupp.sum_single (op i (g i)), Finsupp.sum, Finsupp.mapDomain_finsetSum,
      map_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [Finsupp.mapDomain_single, T, Finsupp.linearCombination_single,
      Finsupp.smul_single, zsmul_eq_mul, smul_eq_mul]
    congr 1
    have h := congrArg (fun z : ℤ => (z : MvPolynomial σ k))
      (hsign g i u (Finsupp.mem_support_iff.1 hu))
    simp only [Int.cast_mul] at h
    linear_combination op i (g i) u * h
  have hd : ∀ x, T (totalD F x) = D (T x) := fun x => by
    refine LinearMap.congr_fun (Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_ :
      T ∘ₗ totalD F = D ∘ₗ T) x
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [hT1, map_zsmul, hD]
    refine Eq.trans ?_ (hcomm (fun i => (F i).d) (parityBefore F) a ha g)
    rw [totalD, Finsupp.linearCombination_single, one_smul]
  have hδ : ∀ x, T (totalDelta F x) = Δ (T x) := fun x => by
    refine LinearMap.congr_fun (Finsupp.lhom_ext' fun g => LinearMap.ext_ring ?_ :
      T ∘ₗ totalDelta F = Δ ∘ₗ T) x
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [hT1, map_zsmul, hΔ]
    refine Eq.trans ?_ (hcomm (fun i => (F i).δ) (homDegreeBefore F) b hb g)
    rw [totalDelta, Finsupp.linearCombination_single, one_smul]
  have happ : ∀ x g, T x g = sgn g • x g := fun x g => by
    refine LinearMap.congr_fun (Finsupp.lhom_ext fun h p => ?_ :
      Finsupp.lapply g ∘ₗ T = sgn g • Finsupp.lapply g) x
    by_cases e : h = g
    · subst e
      simp [T, mul_comm]
    · simp [T, e]
  have hp : ∀ i, ∀ x ∈ totalPiece F wt ε i j, T x ∈ totalPiece F wt ε i j := fun i x hx g => by
    rw [happ]
    exact ⟨fun h => by rw [(hx g).1 h, smul_zero],
      zsmul_mem (K := weightedHomogeneousSubmodule k wt _) (hx g).2 _⟩
  have hinv : ∀ y, T (D y) = totalD F (T y) := fun y => by
    rw [← hTT (totalD F (T y)), hd, hTT]
  have hzero : ∀ y, D y = 0 → totalD F (T y) = 0 := fun y hy => by
    rw [← hinv, hy, map_zero]
  refine nonempty_cycleHomologyEquiv (T.restrictScalars k) hd hδ (hp i) (hp (i - 1)) hT.cycle
    (fun y hy hy0 => ⟨T y, hp i y hy, hzero y hy0, hTT y⟩)
    (fun y hy hy0 => ⟨T y, hp _ y hy, hzero y hy0, hTT y⟩) ?_
  rintro x - ⟨z, hz⟩
  exact ⟨T z, ((hinv z).symm.trans (congrArg T hz)).trans (hTT x)⟩

/-- An odd change of one entry turns the count of the entries before it into that of the entries
after it. -/
theorem negOnePow_before_mul (a : Fin m → ℤ) (i : Fin m) {c : ℤ} (hc : Odd (c - a i)) :
    ((∑ j ∈ Finset.univ.filter (· < i), a j).negOnePow : ℤ) *
        (inversionSum Fin.revPerm (Function.update a i c)).negOnePow =
      ((inversionSum Fin.revPerm a).negOnePow : ℤ) *
        (∑ j ∈ Finset.univ.filter (· > i), a j).negOnePow := by
  have h := even_inversionSum_sub Fin.revPerm a i _ hc
  rw [add_sub_cancel, show ∑ l ∈ Finset.univ.filter (· < Fin.revPerm i), a (Fin.revPerm.symm l) =
      ∑ j ∈ Finset.univ.filter (· > i), a j by
    rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp Fin.revPerm]
    exact Finset.sum_congr rfl fun j _ => by simp] at h
  refine negOnePow_mul_eq_of_even ?_
  obtain ⟨t, ht⟩ := h
  exact ⟨t + ∑ j ∈ Finset.univ.filter (· < i), a j - ∑ j ∈ Finset.univ.filter (· > i), a j,
    by linarith⟩

/-- **Counting the parities after a place**, in the differential of the factorizations, keeps the
homology. -/
theorem nonempty_totalHomology_equiv_parityAfter (hT : IsTotalComplex F wt γ)
    {w : Fin m → MvPolynomial σ k} (hM : ∀ i, (F i).IsMorphic wt γ (w i))
    {D : Total F →ₗ[MvPolynomial σ k] Total F}
    (hD : ∀ g, D (Finsupp.single g 1) = ∑ i,
      ((∑ j ∈ Finset.univ.filter (· > i), (((F j).parity (g j)).val : ℤ)).negOnePow : ℤ) •
        ((F i).d (g i)).mapDomain (Function.update g i)) (ε : ZMod 2) (i j : ℤ) :
    Nonempty (totalHomology F wt ε i j ≃ₗ[k]
      cycleHomology (D.restrictScalars k) ((totalDelta F).restrictScalars k)
        (totalPiece F wt ε (i - 1) j) (totalPiece F wt ε i j)) := by
  let par : (∀ i, (F i).Gen) → Fin m → ℤ := fun g i => (((F i).parity (g i)).val : ℤ)
  have hpar : ∀ g i u, par (Function.update g i u) =
      Function.update (par g) i (((F i).parity u).val : ℤ) := fun g i u => by
    funext l
    by_cases h : l = i
    · subst h
      simp [par]
    · simp [par, h]
  refine nonempty_totalHomology_equiv_of_sign hT hD (b := homDegreeBefore F)
    (fun g => by rw [totalDelta, Finsupp.linearCombination_single, one_smul])
    (fun g => ((inversionSum Fin.revPerm (par g)).negOnePow : ℤ))
    (fun g => by simp only [← Units.val_mul, Int.units_mul_self, Units.val_one])
    (fun g i u hu => ?_) (fun g i u hu => ?_) ε i j
  · rw [hpar]
    refine negOnePow_before_mul (par g) i ?_
    rw [show (F i).parity u = (F i).parity (g i) + 1 from
      (Prod.ext_iff.1 (not_imp_comm.1 ((hM i).d_mem (g i) u).1 hu)).1]
    simp only [par]
    generalize (F i).parity (g i) = x
    fin_cases x <;> decide
  · rw [hpar, show (((F i).parity u).val : ℤ) = par g i from
      congrArg (fun x : ZMod 2 => (x.val : ℤ)) ((hM i).δ_label (g i) u hu).1,
      Function.update_eq_self, mul_comm]

/-- **Counting the homological degrees after a place**, in the differential of the complexes,
keeps the homology. -/
theorem nonempty_totalHomology_equiv_homDegreeAfter (hT : IsTotalComplex F wt γ)
    {w : Fin m → MvPolynomial σ k} (hM : ∀ i, (F i).IsMorphic wt γ (w i))
    {Δ : Total F →ₗ[MvPolynomial σ k] Total F}
    (hΔ : ∀ g, Δ (Finsupp.single g 1) = ∑ i,
      ((∑ j ∈ Finset.univ.filter (· > i), (F j).homDegree (g j)).negOnePow : ℤ) •
        ((F i).δ (g i)).mapDomain (Function.update g i)) (ε : ZMod 2) (i j : ℤ) :
    Nonempty (totalHomology F wt ε i j ≃ₗ[k]
      cycleHomology ((totalD F).restrictScalars k) (Δ.restrictScalars k)
        (totalPiece F wt ε (i - 1) j) (totalPiece F wt ε i j)) := by
  let hom : (∀ i, (F i).Gen) → Fin m → ℤ := fun g i => (F i).homDegree (g i)
  have hhom : ∀ g i u, hom (Function.update g i u) =
      Function.update (hom g) i ((F i).homDegree u) := fun g i u => by
    funext l
    by_cases h : l = i
    · subst h
      simp [hom]
    · simp [hom, h]
  refine nonempty_totalHomology_equiv_of_sign hT (a := parityBefore F)
    (fun g => by rw [totalD, Finsupp.linearCombination_single, one_smul]) hΔ
    (fun g => ((inversionSum Fin.revPerm (hom g)).negOnePow : ℤ))
    (fun g => by simp only [← Units.val_mul, Int.units_mul_self, Units.val_one])
    (fun g i u hu => ?_) (fun g i u hu => ?_) ε i j
  · rw [hhom, show (F i).homDegree u = hom g i from
      (Prod.ext_iff.1 (not_imp_comm.1 ((hM i).d_mem (g i) u).1 hu)).2, Function.update_eq_self,
      mul_comm]
  · rw [hhom]
    refine negOnePow_before_mul (hom g) i ?_
    rw [((hM i).δ_label (g i) u hu).2]
    simp [hom]

/-- Every factor of a diagram is a complex of factorizations of some potential. -/
theorem exists_isMorphic_factors {k : Type} [Field k] [CharZero k] {n : ℕ}
    (D : LinkDiagram n)
    {χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k}
    (hχ : ∀ a b positive t t', CrossingStep positive t t' →
      MarkedWeb.IsMorphism n (χ a b positive t t') 1) (i : Fin (factors k D χ).length) :
    ∃ w, (factors k D χ)[(i : ℕ)].IsMorphic MarkedWeb.varDegree ((n : ℤ) + 1) w := by
  rcases List.mem_append.1 (List.getElem_mem (l := factors k D χ) i.isLt) with h | h
  · obtain ⟨A, -, hA⟩ := List.mem_map.1 h
    exact ⟨_, hA ▸ Arc.isMorphic_factor n A⟩
  · obtain ⟨C, -, hC⟩ := List.mem_map.1 h
    exact ⟨_, hC ▸ Corners.isMorphic_factor n C (hχ _ _ _)⟩

end FoamCat.ColouredKR
