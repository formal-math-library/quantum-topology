/-
Every colouring consists of the integral forms of the integrable highest weight modules.
-/
import Canon.Lemmas.FloerLinks.Webster.Colouring
import Canon.Lemmas.FloerLinks.Webster.ColouringUnique
import Canon.Lemmas.FloerLinks.Webster.ExtremalLine
import Canon.Lemmas.StandardForms.SkeinBaseChange.GenericPair

/-!
# Every colouring is the colouring of the integral forms

For data of the ribbon element, where `q` is a power of the variable and so not a root of unity,
the module of a colour in any colouring is, by a map carrying the highest weight vector along,
the Weyl module on a weight basis of Lusztig's lattice; the highest weight vector of the dual is
then the coordinate of the extremal vector, as the lowest weight space is a line.

## Main results

* `FloerLinks.Webster.exists_linearEquiv_colouring`: the comparison.
-/

universe u

open FoamCat.Webster KLR.CupCap QuantumGroup Module

open scoped LaurentPolynomial

noncomputable section

namespace FloerLinks.Webster

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I}

omit [DecidableEq I] in
/-- An equivariant map carries the lowest vectors along. -/
theorem apply_foldl_F {hC : C.IsFiniteType} {hN : C.IsNormalized} {q : ℤ[T;T⁻¹]ˣ}
    {X Y : LusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q}
    (f : X.V →ₗ[ℤ[T;T⁻¹]] Y.V) (hf : ∀ a z, f (X.ρ a z) = Y.ρ a (f z)) (L : List (I × ℕ))
    (v : X.V) :
    f (L.foldl (fun x e => X.ρ (RestrictedUq.F
        (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] q e.1 e.2) x) v) =
      L.foldl (fun x e => Y.ρ (RestrictedUq.F
        (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] q e.1 e.2) x) (f v) := by
  induction L generalizing v with
  | nil => rfl
  | cons e L ih => rw [List.foldl_cons, List.foldl_cons, ih, hf]

variable {hC : C.IsFiniteType} {hN : C.IsNormalized} {w : List I}

omit [DecidableEq I] in
/-- The weights of two degrees agree only if the degrees do. -/
theorem basisWeight_injective_deg {μ : I → ℕ} {N : ℕ} {deg : Fin N → I →₀ ℕ} {s t : Fin N}
    (h : basisWeight (ReductiveDatum.simplyConnected C hC hN) (fun i => (μ i : ℤ)) deg s =
      basisWeight (ReductiveDatum.simplyConnected C hC hN) (fun i => (μ i : ℤ)) deg t) :
    deg s = deg t := by
  have hsum : ∀ ν : I →₀ ℕ,
      (ν.sum fun i m => m • (ReductiveDatum.simplyConnected C hC hN).root i) =
        C.toWeight fun i => (ν i : ℤ) := fun ν => by
    funext j
    rw [C.toWeight_apply, Finsupp.sum_fintype ν
      (fun i m => m • (ReductiveDatum.simplyConnected C hC hN).root i) (fun i => zero_nsmul _),
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, nsmul_eq_mul]
    rfl
  rw [basisWeight, basisWeight, sub_right_inj, hsum, hsum] at h
  exact Finsupp.ext fun i => by exact_mod_cast congrFun (hC.toWeight_injective h) i

/-- **Every colouring is that of the integral forms.**  For a weight basis of Lusztig's lattice
through the highest weight vector and the extremal vector of the lowest weight, the module of a
colour is the Weyl module of the basis: the map carries the highest weight vector and the grading
along, and the highest weight vector of the dual becomes the coordinate of the extremal vector. -/
theorem exists_linearEquiv_colouring (S : STData C hC hN w) (col : Colouring C hC hN S.q w)
    (μ : I → ℕ) {N : ℕ} (e : Basis (Fin N) (RatFunc ℚ) (IntegrableModule.RootForm C μ))
    (deg : Fin N → I →₀ ℕ)
    (he : ∀ s, e s ∈ IntegrableModule.RootForm.weightSpace C μ (deg s))
    (hspan : Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range e) =
      IntegrableModule.RootForm.integralForm C μ)
    {top low : Fin N} (htop : e top = IntegrableModule.RootForm.vector C μ)
    (hlow : e low = IntegrableModule.RootForm.extremalVector C μ w.reverse) :
    ∃ f : (col.obj μ).obj.V ≃ₗ[ℤ[T;T⁻¹]] (Fin N → ℤ[T;T⁻¹]),
      f (col.vec μ) = Pi.single top 1 ∧
      (∀ a z, f ((col.obj μ).obj.ρ a z) =
        weylRep (ReductiveDatum.simplyConnected C hC hN) μ (fun i => (μ i : ℤ)) (fun _ => rfl) e
          deg he hspan ℤ[T;T⁻¹] S.q a (f z)) ∧
      (∀ x z, z ∈ (col.obj μ).obj.weight x ↔ f z ∈ coordDegree ℤ[T;T⁻¹]
        (basisWeight (ReductiveDatum.simplyConnected C hC hN) (fun i => (μ i : ℤ)) deg) x) ∧
      f (lowVector w (col.obj μ).obj μ (col.vec μ)) = Pi.single low 1 ∧
      ∀ z, col.dualVec μ z = f z low := by
  let G := ReductiveDatum.simplyConnected C hC hN
  let Y := weylModule G μ (fun i => (μ i : ℤ)) (fun _ => rfl) e deg he hspan ℤ[T;T⁻¹] S.q
  have hwY : specVec G μ e ℤ[T;T⁻¹] S.q (IntegrableModule.RootForm.vector C μ) =
      Pi.single top 1 := by
    rw [← htop]
    exact specVec_basis G μ e _ S.q top
  have : Module.Free ℤ[T;T⁻¹] Y.V := inferInstanceAs (Module.Free _ (Fin N → ℤ[T;T⁻¹]))
  have : Module.Finite ℤ[T;T⁻¹] Y.V := inferInstanceAs (Module.Finite _ (Fin N → ℤ[T;T⁻¹]))
  let φ : ℤ[T;T⁻¹] →* FractionRing ℤ[T;T⁻¹] :=
    ((algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] →+* FractionRing ℤ[T;T⁻¹]))
  obtain ⟨f, hfv, hfρ, hfw⟩ := exists_linearEquiv_of_highestWeight
    (qL := Units.map φ S.q) rfl
    (StandardForms.SkeinBaseChange.fractionRing_parameter_pow_ne_one S.datum S.qRoot_eq)
    (X := (col.obj μ).obj) (Y := Y) (n := μ) (fun _ => rfl) (col.vec_mem μ)
    (w := (Pi.single top 1 : Fin N → ℤ[T;T⁻¹]))
    (by
      have h := specVec_mem_coordDegree G μ (fun i => (μ i : ℤ)) e deg he ℤ[T;T⁻¹] S.q
        (IntegrableModule.vector_mem_weightSpace C μ)
      rw [Finsupp.sum_zero_index, sub_zero] at h
      exact hwY ▸ h)
    (col.vec_ne_zero μ)
    (fun h => one_ne_zero ((Pi.single_eq_same (M := fun _ : Fin N => ℤ[T;T⁻¹]) top 1).symm.trans
      (congrFun h top)))
    (fun i => col.E_vec μ i 1 one_ne_zero)
    (fun i => by
      rw [← hwY]
      exact weylRep_E_vector G μ (fun i => (μ i : ℤ)) (fun _ => rfl) e deg he hspan _ S.q i
        one_ne_zero)
    (col.generated μ)
    (by
      rw [← hwY]
      exact surjective_weylRep_specVec_vector G μ (fun i => (μ i : ℤ)) (fun _ => rfl) e deg he
        hspan _ S.q)
  have hflow : f (lowVector w (col.obj μ).obj μ (col.vec μ)) =
      (Pi.single low 1 : Fin N → ℤ[T;T⁻¹]) := by
    refine (apply_foldl_F f.toLinearMap hfρ _ _).trans ?_
    rw [LinearEquiv.coe_coe, hfv, ← hwY]
    refine (foldl_F_specVec G μ (fun i => (μ i : ℤ)) (fun _ => rfl) e deg he hspan
      ℤ[T;T⁻¹] S.q [] w).trans ?_
    rw [List.nil_append]
    exact (congrArg (specVec G μ e ℤ[T;T⁻¹] S.q) hlow).symm.trans
      (specVec_basis G μ e _ S.q low)
  refine ⟨f, hfv, hfρ, hfw, hflow, fun z => ?_⟩
  refine LinearMap.congr_fun ((col.obj μ).obj.linearMap_ext
    (g := (LinearMap.proj low : (Fin N → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]) ∘ₗ f.toLinearMap)
    fun x z hz => ?_) z
  show col.dualVec μ z = f z low
  by_cases hx : basisWeight G (fun i => (μ i : ℤ)) deg low = x
  · subst hx
    have hline : ∀ t, t ≠ low → f z t = 0 := fun t ht => by
      refine (hfw _ z).1 hz t fun h => ht ?_
      have hdeg := basisWeight_injective_deg h
      obtain ⟨c, hc⟩ := exists_eq_smul_extremalVector hC μ
        (CartanDatum.IsLongestWord.reverse C S.longest).1 (hlow ▸ he low) (hdeg ▸ he t)
      rw [← hlow] at hc
      have h1 := congrArg (fun y => e.repr y t) hc
      simp only [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne ht, smul_zero] at h1
      exact absurd h1 one_ne_zero
    have hz' : z = f z low • lowVector w (col.obj μ).obj μ (col.vec μ) := by
      refine f.injective ?_
      rw [map_smul, hflow]
      funext t
      by_cases ht : t = low
      · subst ht
        show f z t = f z t • (Pi.single t 1 : Fin N → ℤ[T;T⁻¹]) t
        rw [Pi.single_eq_same, smul_eq_mul, mul_one]
      · show f z t = f z low • (Pi.single low 1 : Fin N → ℤ[T;T⁻¹]) t
        rw [hline t ht, Pi.single_eq_of_ne ht, smul_zero]
    conv_lhs => rw [hz']
    rw [map_smul, col.dualVec_lowVector, smul_eq_mul, mul_one]
  · have hne : x ≠ fun i => -(dualWeight C w μ i : ℤ) := fun h => hx (by
      obtain ⟨ν, hmem, hwt, -⟩ := IntegrableModule.RootForm.prod_braidOp_extremalVector C μ hC
        (CartanDatum.IsLongestWord.reverse C S.longest).1
      have hν : deg low = ν := by
        by_contra hne
        rw [← hlow] at hmem
        have h' := repr_eq_zero_of_mem_weightSpace G μ e deg he hmem hne
        have h1 := (DFunLike.congr_fun (e.repr_self low) low).symm.trans h'
        rw [Finsupp.single_eq_same] at h1
        exact one_ne_zero h1
      rw [h]
      funext j
      rw [natCast_dualWeight C S.longest, neg_neg, basisWeight, hν, Pi.sub_apply, Finsupp.sum,
        Finset.sum_apply]
      refine Eq.trans ?_ ((hwt j).symm.trans
        (congrFun (IntegrableModule.RootForm.extremalWeight_eq_foldr C μ w.reverse) j))
      rw [Finsupp.sum]
      refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
      rw [Pi.smul_apply, nsmul_eq_mul]
      rfl)
    rw [col.dualVec_eq_zero μ x hne z hz]
    exact ((hfw x z).1 hz low hx).symm

end FloerLinks.Webster
