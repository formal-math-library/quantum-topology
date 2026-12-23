/-
The coefficients of a polynomial as functions of the power sums of groups of its zeros.
-/
import Canon.Lemmas.GromovWitten.BranchMap.CentredPowerSum
import Canon.Lemmas.GromovWitten.VirtualClass.BinaryForm
import Canon.Lemmas.GromovWitten.VirtualClass.FormChart
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.StableMappingClass.Recon.Framed.Transition.PointLift

/-!
# Power sums and coefficients

The zeros of a polynomial are divided into groups.  Some groups consist of numbers, the others of
the inverses of numbers.  Near different zeros the coefficients of the monic polynomial are
holomorphic functions, with an invertible derivative, of the power sums of all groups, because both
are holomorphic functions of the zeros.

## Main results

* `GromovWitten.eventually_eq_of_map_eq`: different numbers stay apart.
* `GromovWitten.exists_hasFDerivAt_formCoordinates`: the coefficients in terms of the power sums.
-/

open Filter Function Polynomial Set Topology StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace GromovWitten

/-- Different numbers stay apart: near them a tuple is determined by the set of its entries. -/
theorem eventually_eq_of_map_eq {ι : Type*} [Fintype ι] {x : ι → ℂ} (hx : Injective x) :
    ∀ᶠ p in 𝓝 (x, x), Finset.univ.val.map p.1 = Finset.univ.val.map p.2 → p.1 = p.2 := by
  have h : ∀ᶠ y in 𝓝 x, ∀ i j, i ≠ j → dist (y i) (x i) < dist (x i) (x j) / 2 :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hij : i = j
      · exact .of_forall fun y h => absurd hij h
      · have h1 : Tendsto (fun y : ι → ℂ => dist (y i) (x i)) (𝓝 x) (𝓝 0) := by
          have := ((continuous_apply i).dist (continuous_const (y := x i))).tendsto x
          rwa [dist_self] at this
        exact (h1.eventually_lt_const (half_pos (dist_pos.2 (hx.ne hij)))).mono fun y hy _ => hy
  rw [nhds_prod_eq]
  filter_upwards [h.prod_mk h] with p ⟨h1, h2⟩ h3
  refine funext fun i => ?_
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 (h3 ▸ Multiset.mem_map_of_mem p.1 (Finset.mem_univ i))
  by_cases hij : i = j
  · rw [← hj, hij]
  · have h4 := h1 i j hij
    have h5 := h2 j i (Ne.symm hij)
    rw [hj, dist_comm (x j)] at h5
    have h6 := dist_triangle_left (x i) (x j) (p.1 i)
    linarith

/-- The values of a function of pairs. -/
theorem sum_univ_val_map {ι M : Type*} [Fintype ι] {r : ι → ℕ} (f : (Σ i, Fin (r i)) → M) :
    ∑ i, Finset.univ.val.map (fun k => f ⟨i, k⟩) = Finset.univ.val.map f := by
  have h : Finset.univ.val.map f =
      (Finset.univ.val.bind fun i : ι => Finset.univ.val.map (Sigma.mk i)).map f := rfl
  rw [h, Multiset.map_bind]
  simp only [Multiset.map_map]
  rfl

/-- The coefficients of a product of linear polynomials are differentiable in the zeros. -/
theorem differentiableAt_coeff_prod {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : E → ι → ℂ} {x : E} (hP : ∀ k, DifferentiableAt ℂ (fun y => P y k) x) (s : Finset ι)
    (e : ℕ) : DifferentiableAt ℂ (fun y => (∏ k ∈ s, (X - C (P y k))).coeff e) x := by
  classical
  induction s using Finset.induction_on generalizing e with
  | empty => simp
  | insert k s hk ih =>
    simp only [Finset.prod_insert hk, sub_mul, coeff_sub, coeff_C_mul]
    refine .fun_sub ?_ ((hP k).mul (ih e))
    cases e with
    | zero => simp
    | succ e => simpa only [coeff_X_mul] using ih e

variable {a b n : ℕ} {r : Fin a ⊕ Fin b → ℕ}

/-- **Power sums and coefficients**: near different points of the sphere other than `∞`, which are
given by numbers and by inverses of numbers in several groups, the coefficients of the polynomial
with these zeros are holomorphic functions with an invertible derivative of the power sums of the
groups. -/
theorem exists_hasFDerivAt_formCoordinates (hn : ∑ v, r v = n) {B : Fin a ⊕ Fin b → Multiset ℂ}
    (hB : ∀ v, Multiset.card (B v) = r v) (h0 : ∀ i, 0 ∉ B (.inr i))
    (hnd : ((∑ i, B (.inl i)).map ((↑) : ℂ → OnePoint ℂ) +
      (∑ i, B (.inr i)).map fun b : ℂ => sphereInv b).Nodup) :
    ∃ (G : (∀ v, Fin (r v) → ℂ) → Fin n → ℂ) (M : (∀ v, Fin (r v) → ℂ) ≃L[ℂ] (Fin n → ℂ)),
      HasFDerivAt G (M : (∀ v, Fin (r v) → ℂ) →L[ℂ] Fin n → ℂ)
        (fun v l => powerSum (l + 1) (B v)) ∧
      ∀ᶠ S in 𝓝 (fun v (l : Fin (r v)) => powerSum (l + 1) (B v)), ContinuousAt G S ∧
        ∀ (B' : Fin a ⊕ Fin b → Multiset ℂ) (D : Sym (OnePoint ℂ) n),
          (∀ v, Multiset.card (B' v) = r v) →
          (∀ v (l : Fin (r v)), powerSum (l + 1) (B' v) = S v l) →
          D.1 = (∑ i, B' (.inl i)).map (↑) + (∑ i, B' (.inr i)).map (fun b : ℂ => sphereInv b) →
            FormSpace.ofPoints D = FormSpace.chart (Fin.last n) (G S) := by
  have hex : ∀ v, ∃ x : Fin (r v) → ℂ, Finset.univ.val.map x = B v := fun v => by
    obtain ⟨L, hL⟩ := Quot.exists_rep (B v)
    have h : L.length = r v := (congrArg Multiset.card hL).trans (hB v)
    rw [← h, ← hL]
    exact ⟨L.get, (Fin.univ_val_map L.get).trans (congrArg _ (List.ofFn_get L))⟩
  choose β₀ hβ₀ using hex
  obtain rfl : (fun v => Finset.univ.val.map (β₀ v)) = B := funext hβ₀
  let V : Type := ∀ v, Fin (r v) → ℂ
  -- the points of the plane
  let pt : Fin a ⊕ Fin b → ℂ → ℂ := fun v z => v.elim (fun _ => z) fun _ => z⁻¹
  let P : V → (Σ v, Fin (r v)) → ℂ := fun β k => pt k.1 (β k.1 k.2)
  have hD : ∀ β : V, (∀ i k, β (.inr i) k ≠ 0) →
      (∑ i, Finset.univ.val.map (β (.inl i))).map ((↑) : ℂ → OnePoint ℂ) +
        (∑ i, Finset.univ.val.map (β (.inr i))).map (fun b : ℂ => sphereInv b) =
          Finset.univ.val.map fun k => (P β k : OnePoint ℂ) := fun β hβ => by
    have h (f : ℂ → OnePoint ℂ) {N : ℕ} (B : Fin N → Multiset ℂ) : (∑ i, B i).map f =
      ∑ i, (B i).map f := map_sum (Multiset.mapAddMonoidHom f) _ _
    rw [← sum_univ_val_map, Fintype.sum_sum_type, h, h]
    simp only [Multiset.map_map]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Multiset.map_congr rfl fun k _ => ?_
    exact sphereInv_coe_of_ne (hβ i k)
  have h0' : ∀ i k, β₀ (.inr i) k ≠ 0 := fun i k h =>
    h0 i (h ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ k))
  have hP0 : Injective (P β₀) := fun k l h => by
    have h1 := hnd
    rw [hD β₀ h0'] at h1
    exact Multiset.inj_on_of_nodup_map h1 k (Finset.mem_univ k) l (Finset.mem_univ l)
      (congrArg ((↑) : ℂ → OnePoint ℂ) h)
  have hd (β : V) (v) (k : Fin (r v)) : DifferentiableAt ℂ (fun β : V => β v k) β := by fun_prop
  have hPd : ∀ β : V, (∀ i k, β (.inr i) k ≠ 0) → ∀ k, DifferentiableAt ℂ (fun β => P β k) β :=
    fun β hβ => by
      rintro ⟨i | i, k⟩
      exacts [hd β _ k, (hd β _ k).inv (hβ i k)]
  -- they determine the numbers near the given ones
  obtain ⟨O, hO, hβO, hOne, hOinj⟩ : ∃ O : Set V, IsOpen O ∧ β₀ ∈ O ∧
      (∀ β ∈ O, ∀ i k, β (.inr i) k ≠ 0) ∧ ∀ β ∈ O, ∀ β' ∈ O,
        Finset.univ.val.map (P β) = Finset.univ.val.map (P β') → β = β' := by
    have h1 : ∀ᶠ β in 𝓝 β₀, ∀ i k, β (.inr i) k ≠ 0 := eventually_all.2 fun i =>
      eventually_all.2 fun k => (hd β₀ _ k).continuousAt.eventually_ne (h0' i k)
    have h2 : ContinuousAt P β₀ := continuousAt_pi.2 fun k => (hPd β₀ h0' k).continuousAt
    have h3 := (ContinuousAt.prodMap (p := (β₀, β₀)) h2 h2).eventually
      (eventually_eq_of_map_eq hP0)
    rw [nhds_prod_eq] at h3
    obtain ⟨t, ht, h3⟩ := mem_prod_self_iff.1 h3
    obtain ⟨O, hOt, hO, hβO⟩ := mem_nhds_iff.1 (inter_mem h1 ht)
    refine ⟨O, hO, hβO, fun β hβ => (hOt hβ).1, fun β hβ β' hβ' h => ?_⟩
    have h4 := h3 (mk_mem_prod (hOt hβ).2 (hOt hβ').2) h
    funext v k
    have h5 : P β ⟨v, k⟩ = P β' ⟨v, k⟩ := congrFun h4 _
    rcases v with i | i
    exacts [h5, inv_injective h5]
  -- the power sums as coordinates
  let Φ : V → V := fun β v l => ∑ i, β v i ^ ((l : ℕ) + 1)
  have hΦ (β : V) (v) (l : Fin (r v)) : powerSum (l + 1) (Finset.univ.val.map (β v)) = Φ β v l := by
    rw [powerSum_apply, Multiset.map_map]
    rfl
  have hΦeq {B : Fin a ⊕ Fin b → Multiset ℂ} (hB : ∀ v, Multiset.card (B v) = r v) {β : V}
      (h : ∀ v (l : Fin (r v)), powerSum (l + 1) (B v) = Φ β v l) :
      B = fun v => Finset.univ.val.map (β v) := funext fun v =>
    eq_of_powerSum_eq (by simp [hB]) fun l h1 h2 => by
      have h3 := (h v ⟨l - 1, by rw [hB] at h2; omega⟩).trans (hΦ β v _).symm
      simpa only [Nat.sub_add_cancel h1] using h3
  obtain ⟨g, hg, hgO, hgΦ⟩ := exists_differentiableOn_inverse (f := Φ) hO
    (by intro β _; unfold Φ; fun_prop) fun β hβ β' hβ' h => hOinj β hβ β' hβ' (by
      have h1 := hΦeq (B := fun v => Finset.univ.val.map (β v)) (by simp) (β := β') fun v l =>
        (hΦ β v l).trans (congrFun (congrFun h v) l)
      rw [← sum_univ_val_map, ← sum_univ_val_map]
      refine Finset.sum_congr rfl fun v _ => ?_
      have h2 := congrArg (Multiset.map (pt v)) (congrFun h1 v)
      rwa [Multiset.map_map, Multiset.map_map] at h2)
  -- the coefficients
  let Ψ : V → Fin n → ℂ := fun β e => (∏ k, (X - C (P β k))).coeff e
  have hcard : Fintype.card (Σ v, Fin (r v)) = n := by simpa using hn
  have hdeg (β : V) : (∏ k, (X - C (P β k))).natDegree = n := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, hcard]
  have hmonic (β : V) : (∏ k, (X - C (P β k))).coeff n = 1 :=
    (congrArg _ (hdeg β).symm).trans (monic_prod_X_sub_C _ _)
  have hΨ : ∀ β ∈ O, ∀ β' ∈ O, Ψ β = Ψ β' → β = β' := fun β hβ β' hβ' h => by
    refine hOinj β hβ β' hβ' ?_
    have h1 : ∏ k, (X - C (P β k)) = ∏ k, (X - C (P β' k)) := Polynomial.ext fun e => by
      rcases lt_trichotomy e n with he | rfl | he
      · exact congrFun h ⟨e, he⟩
      · rw [hmonic, hmonic]
      · rw [coeff_eq_zero_of_natDegree_lt ((hdeg β).trans_lt he),
          coeff_eq_zero_of_natDegree_lt ((hdeg β').trans_lt he)]
    have h2 (β : V) : (∏ k, (X - C (P β k))).roots = Finset.univ.val.map (P β) := by
      rw [← roots_multiset_prod_X_sub_C (Finset.univ.val.map (P β)), Multiset.map_map]
      rfl
    rw [← h2, ← h2, h1]
  have hGd : DifferentiableOn ℂ (Ψ ∘ g) (Φ '' O) := by
    rintro _ ⟨β, hβ, rfl⟩
    have h1 : DifferentiableAt ℂ Ψ β := differentiableAt_pi.2 fun e =>
      differentiableAt_coeff_prod (hPd β (hOne β hβ)) _ _
    refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.comp _ ?_
      (hg.differentiableAt (hgO.mem_nhds (mem_image_of_mem _ hβ))))
    rwa [hgΦ β hβ]
  have hGi : InjOn (Ψ ∘ g) (Φ '' O) := by
    rintro _ ⟨β, hβ, rfl⟩ _ ⟨β', hβ', rfl⟩ h
    rw [comp_apply, comp_apply, hgΦ β hβ, hgΦ β' hβ'] at h
    rw [hΨ β hβ β' hβ' h]
  have hS : (fun v (l : Fin (r v)) => powerSum (l + 1) (Finset.univ.val.map (β₀ v))) = Φ β₀ :=
    funext fun v => funext fun l => hΦ β₀ v l
  have hm := mem_image_of_mem Φ hβO
  rw [hS]
  refine ⟨Ψ ∘ g, (LinearEquiv.ofBijective (fderiv ℂ (Ψ ∘ g) (Φ β₀)).toLinearMap
    (bijective_fderiv_of_injOn (by simp [V, Module.finrank_pi_fintype, hn]) hgO hGd hGi
      hm)).toContinuousLinearEquiv, (hGd.differentiableAt (hgO.mem_nhds hm)).hasFDerivAt, ?_⟩
  filter_upwards [hgO.mem_nhds hm] with S hS'
  refine ⟨(hGd.differentiableAt (hgO.mem_nhds hS')).continuousAt, fun B' D hB' hBS hD' => ?_⟩
  obtain ⟨β, hβ, rfl⟩ := hS'
  rw [hΦeq hB' hBS, hD β (hOne β hβ)] at hD'
  refine congrArg FormSpace.mk (Subtype.ext (funext fun e => ?_))
  change (rootPolynomial D.1).coeff e = _
  have h1 : rootPolynomial D.1 = ∏ k, (X - C (P β k)) := by
    rw [hD', rootPolynomial, Multiset.map_map]
    rfl
  rw [h1]
  induction e using (Fin.last n).succAboveCases with
  | x => exact (hmonic β).trans (FormSpace.chartForm_same _ _).symm
  | p e =>
    refine Eq.trans ?_ (FormSpace.chartForm_succAbove _ _ e).symm
    change _ = Ψ (g (Φ β)) e
    rw [hgΦ β hβ, Fin.succAbove_last]
    rfl

end GromovWitten
