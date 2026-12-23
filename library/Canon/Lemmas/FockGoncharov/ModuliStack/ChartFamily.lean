/-
The family of framed representations of a birational chart.
-/
import Canon.FockGoncharov.HigherTeichmuller.BirationalChart
import Canon.Lemmas.FockGoncharov.ModuliStack.Gluing
import Canon.Lemmas.FockGoncharov.ModuliStack.OpenOrbit
import Canon.Lemmas.FockGoncharov.ModuliStack.Represents
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The family of framed representations of a birational chart

A birational chart over `ℚ` attaches framed local systems to the points of an open part of a torus,
where a polynomial `Δ` does not vanish.  They are given by matrices over the coordinate ring
`ℚ[x][1/Δ]`, for every path and for the flags near the punctures.  Read at generators of the
fundamental group these are matrices of one framed representation over this ring.

## Main statements

* `FockGoncharov.IsBirationalChartOverRat.exists_units`: the matrices over the coordinate ring.
* `FockGoncharov.IsBirationalChartOverRat.exists_framedMatrices`: the family of a chart.
-/

open CategoryTheory MvPolynomial Matrix Filter Topology
open scoped MatrixGroups commutatorElement

noncomputable section

namespace FockGoncharov

universe u

/-- An element of a `ℚ`-algebra that vanishes at no field-valued point is invertible. -/
theorem isUnit_of_forall_ne_zero {R : Type} [CommRing R] [Algebra ℚ R] {a : R}
    (h : ∀ (K : Type) [Field K] [CharZero K] (v : R →+* K), v a ≠ 0) : IsUnit a := by
  by_contra ha
  obtain ⟨M, hM, haM⟩ := exists_max_ideal_of_mem_nonunits ha
  let _ := Ideal.Quotient.field M
  have : CharZero (R ⧸ M) := algebraRat.charZero _
  exact h (R ⧸ M) (Ideal.Quotient.mk M) (Ideal.Quotient.eq_zero_iff_mem.2 haM)

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {x₀ : ↥((P : Set M)ᶜ)} {g n m : ℕ}
  {I : Type} {ψ : ∀ (K : Type) [Field K], FramedLocalSystem K m P → (I → K) → Prop}

/-- The systems of a chart at the points of an open part of the torus are given by invertible
matrices over its coordinate ring. -/
theorem IsBirationalChartOverRat.exists_units (h : IsBirationalChartOverRat ψ) :
    ∃ (Δ : MvPolynomial I ℚ)
      (U : ∀ ⦃a b : ↥((P : Set M)ᶜ)⦄, Path a b → GL (Fin m) (Localization.Away Δ))
      (V : P → ↥((P : Set M)ᶜ) → GL (Fin m) (Localization.Away Δ)), Δ ≠ 0 ∧ (∀ i, X i ∣ Δ) ∧
      (∀ (K : Type) [Field K] [CharZero K] (v : Localization.Away Δ →+* K),
        ∃ L : FramedLocalSystem K m P, ψ K L (fun i => v (algebraMap (MvPolynomial I ℚ) _ (X i))) ∧
          (∀ ⦃a b⦄ (γ : Path a b),
            transport L.localSystem γ = ProjGenLinGroup.mk (GeneralLinearGroup.map v (U γ))) ∧
          ∀ p z, L.flag p z = (GeneralLinearGroup.map v (V p z) : Flag K m)) ∧
      ∀ L : FramedLocalSystem ℂ m P, ∃ Lseq : ℕ → FramedLocalSystem ℂ m P,
        FramedLocalSystem.IsLimit Lseq L ∧ ∀ k, ∃ x, ψ ℂ (Lseq k) x ∧ aeval x Δ ≠ 0 := by
  obtain ⟨hI, A, B, Δ₀, hΔ₀, hL, hlim⟩ := h.exists_matrices
  have := Fintype.ofFinite I
  let Δ := Δ₀ * ∏ i, X i
  let w : MvPolynomial I ℚ →+* Localization.Away Δ := algebraMap _ _
  have hX (i : I) : X i ∣ Δ := (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _
  have hL' (K : Type) [Field K] [CharZero K] (v : Localization.Away Δ →+* K) :
      ∃ L : FramedLocalSystem K m P, ψ K L (fun i => v (w (X i))) ∧
        (∀ ⦃a b⦄ (γ : Path a b), ∃ u : GL (Fin m) K, ((A γ).map w).map v = u ∧
          transport L.localSystem γ = ProjGenLinGroup.mk u) ∧
        ∀ p z, ∃ u : GL (Fin m) K, ((B p z).map w).map v = u ∧ L.flag p z = u := by
    have haeval (p : MvPolynomial I ℚ) : aeval (fun i => v (w (X i))) p = v (w p) :=
      (DFunLike.congr_fun (aeval_unique (v.comp w).toRatAlgHom) p).symm
    have hu {p : MvPolynomial I ℚ} (hp : p ∣ Δ) : v (w p) ≠ 0 :=
      ((isUnit_of_dvd_unit (map_dvd w hp) (IsLocalization.Away.algebraMap_isUnit Δ)).map v).ne_zero
    obtain ⟨L, hψ, hL⟩ := hL K (fun i => v (w (X i))) (fun i => hu (hX i)) (by
      rw [haeval]
      exact hu (dvd_mul_right _ _))
    have hm (N : Matrix (Fin m) (Fin m) (MvPolynomial I ℚ)) :
        (N.map w).map v = N.map (aeval fun i => v (w (X i))) := by
      ext i j
      exact (haeval _).symm
    refine ⟨L, hψ, fun a b γ => ?_, fun p z => ?_⟩
    · obtain ⟨u, hu, e⟩ := hL.1 γ
      exact ⟨u, (hm _).trans hu.symm, e⟩
    · obtain ⟨u, hu, e⟩ := hL.2 p z
      exact ⟨u, (hm _).trans hu.symm, e⟩
  have hA ⦃a b : ↥((P : Set M)ᶜ)⦄ (γ : Path a b) : IsUnit ((A γ).map w).det :=
    isUnit_of_forall_ne_zero fun K _ _ v => by
      obtain ⟨L, -, hL, -⟩ := hL' K v
      obtain ⟨u, hu, -⟩ := hL γ
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hu]
      exact ((isUnit_iff_isUnit_det _).1 u.isUnit).ne_zero
  have hB (p : P) (z) : IsUnit ((B p z).map w).det :=
    isUnit_of_forall_ne_zero fun K _ _ v => by
      obtain ⟨L, -, -, hL⟩ := hL' K v
      obtain ⟨u, hu, -⟩ := hL p z
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hu]
      exact ((isUnit_iff_isUnit_det _).1 u.isUnit).ne_zero
  refine ⟨Δ, fun a b γ => GeneralLinearGroup.mk'' _ (hA γ),
    fun p z => GeneralLinearGroup.mk'' _ (hB p z),
    mul_ne_zero hΔ₀ (Finset.prod_ne_zero_iff.2 fun i _ => X_ne_zero i), hX, fun K _ _ v => ?_,
    fun L => ?_⟩
  · obtain ⟨L, hψ, hL⟩ := hL' K v
    refine ⟨L, hψ, fun a b γ => ?_, fun p z => ?_⟩
    · obtain ⟨u, hu, e⟩ := hL.1 γ
      rw [e]
      exact congrArg _ (Units.ext hu.symm)
    · obtain ⟨u, hu, e⟩ := hL.2 p z
      rw [e]
      exact congrArg _ (Units.ext hu.symm)
  · obtain ⟨Lseq, hseq, hx⟩ := hlim L
    refine ⟨Lseq, hseq, fun k => ?_⟩
    obtain ⟨x, hψ, hx⟩ := hx k
    refine ⟨x, hψ, ?_⟩
    rw [map_mul, map_prod]
    refine mul_ne_zero hx (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
    rw [aeval_X]
    exact (h.injective_classes ℂ).1 _ _ hψ i

/-- An automorphism that keeps the upper triangular matrices after an injective base change does so
before. -/
theorem MatrixAut.mem_borel_of_map_mem {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) {e : MatrixAut m R} (h : map f e ∈ borel m S) : e ∈ borel m R := by
  have key (a : Matrix (Fin m) (Fin m) R) : (a.map f).BlockTriangular id ↔ a.BlockTriangular id :=
    ⟨fun h i j hij => hf ((h hij).trans (map_zero f).symm),
      fun h i j hij => (congrArg f (h hij)).trans (map_zero f)⟩
  intro a
  rw [← key, ← map_apply_map, h, key]

/-- Matrices with the same flag after an injective base change have the same flag after every base
change. -/
theorem flag_map_eq {R K K' : Type*} [CommRing R] [Field K] [Field K'] {v : R →+* K}
    (hv : Function.Injective v) (v' : R →+* K') {a b : GL (Fin m) R}
    (h : (GeneralLinearGroup.map v a : Flag K m) = GeneralLinearGroup.map v b) :
    (GeneralLinearGroup.map v' a : Flag K' m) = GeneralLinearGroup.map v' b := by
  rw [QuotientGroup.eq, ← map_inv, ← map_mul] at h ⊢
  intro i j hij
  have h1 : ((a⁻¹ * b : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) i j = 0 :=
    hv ((h hij).trans (map_zero v).symm)
  exact (congrArg v' h1).trans (map_zero v')

/-- Near a puncture there are points of its disc and paths to them in the disc. -/
theorem PunctureGenerators.exists_path (S : PunctureGenerators P x₀ g n) (j : Fin n)
    {s : Set ↥((P : Set M)ᶜ)} (hs : s ∈ comap Subtype.val (𝓝 (S.disc j 0))) :
    ∃ z ∈ s, ∃ c : Path (S.circle j 1) z, ∀ t, (c t : M) ∈ Set.range (S.disc j) := by
  obtain ⟨p, rfl⟩ := S.index.surjective j
  rw [S.disc_index_zero] at hs
  exact PunctureRepresentation.exists_path (D := S.toDiscs) hs

/-- **The family of a chart**: matrices of a framed representation over the coordinate ring of an
open part `Δ ≠ 0` of the torus, whose values at the points of this part over every field are the
framed representations of systems with these points as coordinates. -/
theorem IsBirationalChartOverRat.exists_framedMatrices (h : IsBirationalChartOverRat ψ)
    (S : PunctureGenerators P x₀ g n) :
    ∃ (Δ : MvPolynomial I ℚ) (s : FramedMatrices m g n (Localization.Away Δ)), Δ ≠ 0 ∧
      (∀ i, X i ∣ Δ) ∧
      (∀ (K : Type) [Field K] [CharZero K] (v : Localization.Away Δ →+* K),
        ∃ L : FramedLocalSystem K m P, ψ K L (fun i => v (algebraMap (MvPolynomial I ℚ) _ (X i))) ∧
          S.Represents L (s.map v).representation) ∧
      ∀ L : FramedLocalSystem ℂ m P, ∃ Lseq : ℕ → FramedLocalSystem ℂ m P,
        FramedLocalSystem.IsLimit Lseq L ∧ ∀ k, ∃ x, ψ ℂ (Lseq k) x ∧ aeval x Δ ≠ 0 := by
  obtain ⟨Δ, U, V, hΔ, hX, hL, hlim⟩ := h.exists_units
  choose w hw using fun γ : FundamentalGroup ↥((P : Set M)ᶜ) x₀ =>
    (Quotient.exists_rep γ : ∃ w : Path x₀ x₀, FundamentalGroup.fromPath ⟦w⟧ = γ)
  have hmon {K : Type} [Field K] {v : Localization.Away Δ →+* K} {L : FramedLocalSystem K m P}
      (hU : ∀ ⦃a b⦄ (γ : Path a b),
        transport L.localSystem γ = ProjGenLinGroup.mk (GeneralLinearGroup.map v (U γ))) (γ) :
      L.monodromy x₀ γ = ProjGenLinGroup.mk (GeneralLinearGroup.map v (U (w γ))) := by
    rw [← hU]
    exact congrArg (L.monodromy x₀) (hw γ).symm
  -- the generic system
  have : IsDomain (Localization.Away Δ) := Localization.Away.isDomain hΔ
  let K := FractionRing (Localization.Away Δ)
  have : CharZero K := algebraRat.charZero _
  let v : Localization.Away Δ →+* K := algebraMap _ _
  have hv : Function.Injective v := IsFractionRing.injective _ _
  obtain ⟨L, -, hU, hV⟩ := hL K v
  obtain ⟨r, hr, -⟩ := S.existsUnique_represents L
  choose u hu hflag using hr.flag
  choose z hz c hc using fun j => S.exists_path j (hflag j)
  -- the flags at the base point
  let N (j : Fin n) (z) (c : Path (S.circle j 1) z) : GL (Fin m) (Localization.Away Δ) :=
    (U ((S.arc j).trans c))⁻¹ * V (S.puncture j) z
  have hN {K : Type} [Field K] {v : Localization.Away Δ →+* K} {L : FramedLocalSystem K m P}
      (hU : ∀ ⦃a b⦄ (γ : Path a b),
        transport L.localSystem γ = ProjGenLinGroup.mk (GeneralLinearGroup.map v (U γ)))
      (hV : ∀ p z, L.flag p z = (GeneralLinearGroup.map v (V p z) : Flag K m)) (j) (z)
      (c : Path (S.circle j 1) z) (F : Flag K m) :
      L.flag (S.puncture j) z = transport L.localSystem ((S.arc j).trans c) • F ↔
        (GeneralLinearGroup.map v (N j z c) : Flag K m) = F := by
    rw [hU, hV, ← inv_smul_eq_iff, ← map_inv, ← map_inv]
    simp only [N, map_mul]
    rfl
  have hflag' (K' : Type) [Field K'] (v' : Localization.Away Δ →+* K') (j) :
      ∀ᶠ z' in comap Subtype.val (𝓝 (S.disc j 0)), ∀ c' : Path (S.circle j 1) z',
        (∀ t, (c' t : M) ∈ Set.range (S.disc j)) →
          (GeneralLinearGroup.map v' (N j z' c') : Flag K' m) =
            GeneralLinearGroup.map v' (N j (z j) (c j)) := by
    filter_upwards [hflag j] with z' hz' c' hc'
    refine flag_map_eq hv v' ?_
    rw [(hN hU hV j z' c' _).1 (hz' c' hc'), (hN hU hV j (z j) (c j) _).1 (hz j (c j) (hc j))]
  -- the framed representation over the coordinate ring
  have hval {u₀ : GL (Fin m) K} {γ} (h : L.monodromy x₀ γ = ProjGenLinGroup.mk u₀) :
      MatrixAut.map v (MatrixAut.conj (U (w γ))) = MatrixAut.conj u₀ := by
    rw [MatrixAut.map_conj, MatrixAut.conj_eq_conj_iff, ← h, hmon hU]
  have hα (i) : MatrixAut.map v (MatrixAut.conj (U (w (S.α i)))) = r.α i := by
    obtain ⟨u₀, hu₀, e⟩ := hr.α i
    rw [e, hval hu₀]
  have hβ (i) : MatrixAut.map v (MatrixAut.conj (U (w (S.β i)))) = r.β i := by
    obtain ⟨u₀, hu₀, e⟩ := hr.β i
    rw [e, hval hu₀]
  have hγ (j) : MatrixAut.map v (MatrixAut.conj (U (w (S.γ j)))) = r.γ j := by
    obtain ⟨u₀, hu₀, e⟩ := hr.γ j
    rw [e, hval hu₀]
  have hflagK (j) : (MatrixAut.map v (MatrixAut.conj (N j (z j) (c j))) :
      MatrixAut m K ⧸ MatrixAut.borel m K) = r.flag j := by
    rw [MatrixAut.map_conj, hu, MatrixAut.conj_rel_iff]
    exact (hN hU hV j (z j) (c j) _).1 (hz j (c j) (hc j))
  let σ : FramedRepresentation (MatrixAut m (Localization.Away Δ))
      (MatrixAut.borel m (Localization.Away Δ)) g n (some : Fin n → Option (Fin n)) :=
    { α := fun i => MatrixAut.conj (U (w (S.α i)))
      β := fun i => MatrixAut.conj (U (w (S.β i)))
      γ := fun j => MatrixAut.conj (U (w (S.γ j)))
      flag := fun j => (MatrixAut.conj (N j (z j) (c j)) : MatrixAut m _)
      relation := by
        refine MatrixAut.eq_of_forall_map_eq (φ := fun _ : Unit => v) (fun x y h => hv (h ()))
          fun _ => ?_
        rw [map_mul, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn, map_one]
        simp only [Function.comp_def, map_commutatorElement, hα, hβ, hγ]
        exact r.relation
      mem_stabilizer := by
        rintro j _ ⟨⟩
        refine QuotientGroup.eq.2 (MatrixAut.mem_borel_of_map_mem hv ?_)
        have h := r.mem_stabilizer j j rfl
        rw [← hflagK] at h
        rw [map_mul, map_inv]
        beta_reduce
        rw [smul_eq_mul, map_mul, hγ]
        exact QuotientGroup.eq.1 h }
  obtain ⟨s, hs, -⟩ := FramedMatrices.exists_family_eq (r := σ)
    (y := Sum.elim (Sum.elim (fun i => U (w (S.α i))) (Sum.elim (fun i => U (w (S.β i)))
      fun j => U (w (S.γ j)))) fun j => N j (z j) (c j))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  refine ⟨Δ, s, hΔ, hX, fun K' _ _ v' => ?_, hlim⟩
  obtain ⟨L', hψ, hU', hV'⟩ := hL K' v'
  have hs' (q) : (s.map v').family q = GeneralLinearGroup.map v' _ :=
    (s.family_map v' q).trans (congrArg _ (congrFun hs q))
  refine ⟨L', hψ, fun i => ⟨_, hmon hU' _, congrArg MatrixAut.conj (hs' (.inl (.inl i)))⟩,
    fun i => ⟨_, hmon hU' _, congrArg MatrixAut.conj (hs' (.inl (.inr (.inl i))))⟩,
    fun j => ⟨_, hmon hU' _, congrArg MatrixAut.conj (hs' (.inl (.inr (.inr j))))⟩,
    fun j => ⟨_, congrArg (fun u => (MatrixAut.conj u : MatrixAut m K' ⧸ MatrixAut.borel m K'))
      (hs' (.inr j)), ?_⟩⟩
  filter_upwards [hflag' K' v' j] with z' hz' c' hc'
  exact (hN hU' hV' j z' c' _).2 (hz' c' hc')

end FockGoncharov
