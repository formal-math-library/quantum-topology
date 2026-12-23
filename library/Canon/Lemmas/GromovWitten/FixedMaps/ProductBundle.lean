/-
Bundles over products of moduli spaces of stable curves.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.VertexEuler
import Canon.Lemmas.GromovWitten.Orbibundle.Pi

/-!
# Sums of curve bundles over a product of moduli spaces

Over a product of finitely many spaces of stable curves, the families of vectors of curve bundles,
one over each factor, are a complex vector bundle over the orbifold.  Its fibre at curves `C_v` is
the sum of the fibres at the `C_v`.  If a torus acts on all fibres with one weight, then its
equivariant Euler class is the product of those of the summands.

## Main results

* `GromovWitten.CurveBundle.eulerAt_pi`: sums of curve bundles over one moduli space.
* `GromovWitten.FixedMaps.exists_isChernClasses_pi`: sums over a product of moduli spaces.
-/

open AlgebraicTopology Finset Polynomial StableMappingClass StableMappingClass.Moduli
  StableMappingClass.Recon Topology

noncomputable section

namespace GromovWitten

open StableNodalCurve (Moduli)

namespace CurveBundle

variable {g n : ℕ}

/-- The Euler class of a sum of numbered curve bundles. -/
private theorem eulerAt_pi_fin {N : ℕ} {θ : Fin N → Type} [∀ k, Fintype (θ k)]
    (W : ∀ k, CurveBundle g n fun _ : θ k => 1) (hg : 2 < 2 * g + n) (a : ℂ) :
    (pi W).eulerAt hg a = ∏ k, (W k).eulerAt hg a := by
  induction N with
  | zero =>
    refine Subtype.ext ?_
    rw [coe_eulerAt, eulerPolynomial_of_isEmpty, eval_one]
    rfl
  | succ N ih =>
    rw [Fin.prod_univ_succ, ← ih]
    refine Subtype.ext ?_
    rw [coe_eulerAt, eulerPolynomial_pi_succ]
    refine (eval₂_mul_noncomm _ _ fun k => Algebra.commute_algebraMap_right _ _).trans ?_
    exact congrArg₂ (· * ·) (coe_eulerAt _ _ _).symm (coe_eulerAt _ _ _).symm

/-- **The equivariant Euler class of a sum** of curve bundles is the product. -/
theorem eulerAt_pi {κ : Type} [Fintype κ] {θ : κ → Type} [∀ k, Fintype (θ k)]
    (W : ∀ k, CurveBundle g n fun _ : θ k => 1) (hg : 2 < 2 * g + n) (a : ℂ) :
    (pi W).eulerAt hg a = ∏ k, (W k).eulerAt hg a := by
  let e := (Fintype.equivFin κ).symm
  rw [← e.prod_comp, ← eulerAt_pi_fin fun k => W (e k)]
  refine Subtype.ext ?_
  rw [coe_eulerAt, coe_eulerAt]
  refine congrArg (eval _) (eulerPolynomial_eq_of_map _ _ hg
    (V := pi W) (V' := pi fun k => W (e k))
    ⟨Total.map (fun _ v k => v (e k)) fun _ _ _ _ _ => rfl, Total.continuous_map
      (fun F hN => Set.iInter_mono' fun k => ⟨e k, Set.Subset.rfl⟩) fun F hN => ?_⟩
    (fun x => Quotient.inductionOn x fun _ => rfl) (fun t x => Quotient.inductionOn x fun _ => rfl)
    (fun x h => ?_) ?_ ?_).symm
  · exact (by fun_prop : Continuous fun q : (Fin F.paramDim → ℂ) × ((Σ k, θ k) → ℂ) =>
      fun i : Σ k, θ (e k) => q.2 ⟨e i.1, i.2⟩).continuousOn.congr fun q _ =>
        funext fun i => congrFun (((pi W).frame F hN q.1).apply_symm_apply q.2) ⟨e i.1, i.2⟩
  · obtain ⟨C, v, rfl⟩ := Total.exists_mk x
    exact Total.mk_mem_range_zeroSection.2 (funext (e.surjective.forall.2
      (congrFun (Total.mk_mem_range_zeroSection.1 h))))
  · rw [Fintype.card_sigma, Fintype.card_sigma, e.sum_comp fun k => Fintype.card (θ k)]
  · simp

end CurveBundle

namespace FixedMaps

/-- Pull-backs commute with homeomorphic copies of the spaces in another universe. -/
theorem transport_pullback {X X' : Type 1} {Y Y' : Type} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Y'] (f : C(X, Y)) (h : C(Y, Y')) (f' : C(X', Y'))
    (k : C(X, X')) (e : h.comp f = f'.comp k) (b : ComplexCohomology Y') :
    cohomologyRingTransport ℂ f (ComplexCohomology.pullback h b) =
      ComplexCohomology.pullback k (cohomologyRingTransport ℂ f' b) := by
  rw [ComplexCohomology.pullback, ComplexCohomology.pullback, ← cohomologyRingTransport_eq_map,
    ← cohomologyRingTransport_eq_map, cohomologyRingTransport_cohomologyRingTransport,
    cohomologyRingTransport_cohomologyRingTransport, e]

/-- The equivariant Euler class of a curve bundle is that of its small copy. -/
theorem eulerPolynomial_eq_eulerOfRank {g n : ℕ} {ι : Type} [Fintype ι] {w : ι → ℕ}
    (V : CurveBundle g n w) (hw : ∀ i, 0 < w i) (hg : 2 < 2 * g + n) [Nonempty (SmallModuli g n)]
    {r : ℕ} (e : Fin r ≃ ι) : V.eulerPolynomial hw hg =
      ((V.reindex e).smallOrbibundle (fun _ => hw _) hg).eulerOfRank.map
        (cohomologyRingTransport ℂ (toSmallModuli g n : C(Moduli g n, SmallModuli g n))).toRingHom
        := by
  match r with
  | 0 =>
    have := e.symm.isEmpty
    rw [CurveBundle.eulerPolynomial_of_isEmpty]
    exact (Polynomial.map_one _).symm
  | m + 1 => exact CurveBundle.eulerPolynomial_eq e hw hg

/-- The Chern classes of an orbibundle of weights one. -/
theorem isChernClasses_iff_eulerOfRank {B : Type} [TopologicalSpace B] [CompactSpace B] [Nonempty B]
    [T2Space B] {D r : ℕ} {chart : B → OrbifoldChart D B} {w : Fin r → ℕ} (E : Orbibundle chart w)
    (hw : ∀ i, w i = 1) {c : ℕ → ComplexCohomology B} : IsChernClasses E.proj r c ↔
      ∀ j, c j = if j ≤ r then E.eulerOfRank.coeff (r - j) else 0 := by
  match r with
  | 0 =>
    refine (isChernClasses_of_rank_zero (E.isComplexOrbibundle hw)).trans ⟨fun ⟨h, h0⟩ j => ?_,
      fun h => ⟨fun j hj => (h j).trans (if_neg (by omega)), ?_⟩⟩
    · obtain rfl | hj := j.eq_zero_or_pos
      · simp [h0, Orbibundle.eulerOfRank]
      · rw [h j hj, if_neg (by omega)]
    · simp [h, Orbibundle.eulerOfRank]
  | m + 1 =>
    refine (E.isChernClasses_iff hw).trans ⟨fun ⟨h, h'⟩ j => ?_,
      fun h => ⟨fun j hj => (h j).trans (if_neg (by omega)), ?_⟩⟩
    · split_ifs with hj
      · exact ((congrArg (coeff · _) h').trans (coeff_sum_sub c hj)).symm
      · exact h j (not_le.1 hj)
    · rw [E.eulerPolynomial.as_sum_range_C_mul_X_pow'
        (Nat.lt_succ_of_le E.natDegree_eulerPolynomial_le), ← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      rw [h, if_pos (by omega), show m + 1 + 1 - 1 - j = m + 1 - j by omega]
      rfl

variable {V : Type} [Fintype V] {g n : V → ℕ} {ι : V → Type} [∀ v, Fintype (ι v)]

/-- **The sum of curve bundles over the factors** of a product of moduli spaces is a complex vector
bundle over the orbifold.  If a torus acts on its fibres with the weight `a`, then its equivariant
Euler class, the sum of the `c_j a ^ (r - j)` for the Chern classes `c_j` and the rank `r`, is the
product of those of the summands. -/
theorem exists_isChernClasses_pi (W : ∀ v, CurveBundle (g v) (n v) fun _ : ι v => 1)
    (hg : ∀ v, 2 < 2 * g v + n v) {T : Type 1} [TopologicalSpace T] [MulAction ℂ T]
    (i : T ≃ₜ ∀ v, (W v).Total) (hi : ∀ (a : ℂ) x v, i (a • x) v = a • i x v)
    {p : C(T, ∀ v, Moduli (g v) (n v))} (hp : ∀ x v, (i x v).proj = p x v) :
    ∃ c : ℕ → evenRing (∀ v, Moduli (g v) (n v)),
      (∀ c', IsChernClasses p (∑ v, Fintype.card (ι v)) c' ↔ ∀ j, c' j = c j) ∧
        ∀ a : ℂ, ∑ j ∈ range (∑ v, Fintype.card (ι v) + 1),
          a ^ (∑ v, Fintype.card (ι v) - j) • c j =
            ∏ v, evenPullback ⟨fun x => x v, continuous_apply v⟩ ((W v).eulerAt (hg v) a) := by
  have hne (v) : Nonempty (SmallModuli (g v) (n v)) :=
    have := nonempty_moduli (hg v)
    (toSmallModuli (g v) (n v)).symm.nonempty
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let e' (v) : Fin (Fintype.card (ι v)) ≃ ι v := (Fintype.equivFin (ι v)).symm
  let E (v) := ((W v).reindex (e' v)).smallOrbibundle (fun _ => one_pos) (hg v)
  choose k hk hks _ using fun v => (W v).exists_homeomorph_small (e' v) (fun _ => one_pos) (hg v)
  let τ : (∀ v, Moduli (g v) (n v)) ≃ₜ ∀ j, SmallModuli (g (e j)) (n (e j)) :=
    (Homeomorph.piCongrLeft e).symm.trans
      (.piCongrRight fun j => toSmallModuli (g (e j)) (n (e j)))
  rw [← e.sum_comp fun v => Fintype.card (ι v)]
  let P := Orbibundle.pi fun j => E (e j)
  have h {c} := isChernClasses_transport (p := p) (p' := P.proj) (r := ∑ j, Fintype.card (ι (e j)))
    (c := c) τ
    (i.trans ((Homeomorph.piCongrLeft e).symm.trans (.piCongrRight fun j => k (e j))))
    (fun a x => funext fun j => (congrArg (k (e j)) (hi a x (e j))).trans (hks (e j) a _).symm)
    (fun x => funext fun j => (hk (e j) _).trans (congrArg _ (hp x (e j))))
  have h0 {c} := isChernClasses_iff_eulerOfRank P (c := c) fun _ => rfl
  have h' := h.1 (h0.2 fun _ => rfl)
  refine ⟨fun j => ⟨_, isEvenClass_of_isPureDegree (even_two_mul j) (h'.2.2.2.1 j)⟩,
    fun c => ⟨fun hc j => ?_, fun hc => (funext hc : c = _) ▸ h'⟩, fun a => Subtype.ext ?_⟩
  · have hτ (j) := cohomologyRingTransport_symm τ (c j)
    rw [← hτ j]
    refine congrArg _ (h0.1 ((h (c := fun j => cohomologyRingTransport ℂ _ (c j))).2 ?_) j)
    simpa only [hτ] using hc
  let F : (ComplexCohomology (∀ j, SmallModuli (g (e j)) (n (e j))))[X] →+* ComplexCohomology _ :=
    eval₂RingHom' (cohomologyRingTransport ℂ (τ : C(∀ v, Moduli (g v) (n v), _))).toRingHom
      (algebraMap ℂ _ a) fun b => (Algebra.commutes a _).symm
  have h1 : F (Orbibundle.pi fun j => E (e j)).eulerOfRank =
      (∏ v, evenPullback ⟨fun x => x v, continuous_apply v⟩ ((W v).eulerAt (hg v) a) :
        evenRing (∀ v, Moduli (g v) (n v))) := by
    rw [Orbibundle.eulerOfRank_pi, map_list_prod, List.map_ofFn, ← e.prod_comp, ← List.prod_ofFn]
    refine Eq.trans ?_ (map_list_prod (evenRing _).val _).symm
    rw [List.map_ofFn]
    refine congrArg (fun l => List.prod (List.ofFn l)) (funext fun j => ?_)
    have h2 := congrArg (ComplexCohomology.pullback
      (⟨fun x => x (e j), continuous_apply (e j)⟩ : C(∀ v, Moduli (g v) (n v), _)))
      ((W (e j)).coe_eulerAt (hg (e j)) a)
    rw [eulerPolynomial_eq_eulerOfRank _ _ _ (e' (e j)), eval_map] at h2
    refine (eval₂_map _ _ _).trans (Eq.trans (congrArg₂ (fun f x => eval₂ f x (E (e j)).eulerOfRank)
      (RingHom.ext fun b => ?_) (AlgHom.commutes _ a).symm)
      ((hom_eval₂ _ _ (ComplexCohomology.pullback _).toRingHom _).symm.trans h2.symm))
    exact transport_pullback _ _ _ _ rfl b
  refine Eq.trans ?_ ((eval₂_eq_sum_range' _ (Nat.lt_succ_of_le
    (Orbibundle.pi fun j => E (e j)).natDegree_eulerOfRank_le) _).symm.trans h1)
  rw [coe_sum_evenRing, ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj : j ≤ ∑ k, Fintype.card (ι (e k)) := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self hj, Subalgebra.coe_smul, ← map_pow,
    ← Algebra.commutes, Algebra.smul_def]
  refine congrArg (fun b => _ * cohomologyRingTransport ℂ _ b) ?_
  exact (if_pos (Nat.sub_le _ j)).trans (congrArg _ (Nat.sub_sub_self hj))

end FixedMaps

end GromovWitten
