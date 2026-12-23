import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.PositivePart.Quotient
import Canon.Lemmas.QuantumGroup.DeConciniKacSpecialization
import Canon.Lemmas.QuantumGroup.DCK.BraidBound
import Canon.Lemmas.QuantumGroup.DCK.PresentedInjective
import Canon.Lemmas.QuantumGroup.DCK.SpecialisationChevalley
import Canon.Lemmas.QuantumGroup.SerrePresentation
import Canon.Lemmas.QuantumGroup.SerreTwisted

/-!
# The positive part of `U_ζ` as a quotient of the free algebra

At a primitive root of unity `ζ` of odd order `l > 1` prime to the symmetrizers, where `l = 3`
needs that the ends of a double bond have no further neighbour, the polynomials in the generators
that vanish at the `E i` in `U_ζ` are those of the ideal of the Serre elements of the braiding
`ζ ^ (d i * a i j)`.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.baseBraiding`: the braiding `ζ ^ (d i * a i j)`.
* `GarsideBaxter.FiniteGeneration.Pointed.toSpec`: evaluation at the `E i` in `U_ζ`.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.toSpec_eq_zero_iff`: the kernel.
* `GarsideBaxter.FiniteGeneration.Pointed.toSpec_mul_F_sub`: the commutator with `F i` by the two
  skew derivations.
* `GarsideBaxter.FiniteGeneration.Pointed.toSpec_derivations_eq_zero`: both derivations of a
  preimage of a central element vanish in `U_ζ`.
* `GarsideBaxter.FiniteGeneration.Pointed.exists_toSpec_eq_posRootVector`: homogeneous preimages
  of the root vectors.
-/

noncomputable section

open QuantumGroup Finsupp

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {ι k : Type*} [Field k] {C : CartanDatum ι} {ζ : kˣ}

/-- The braiding of the generators of the positive part of `U_ζ`. -/
def baseBraiding (C : CartanDatum ι) (ζ : kˣ) (i j : ι) : k :=
  ((ζ ^ ((C.d i : ℤ) * C.cartan i j) : kˣ) : k)

/-- The entries of the braiding are not zero. -/
theorem baseBraiding_ne_zero (i j : ι) : baseBraiding C ζ i j ≠ 0 :=
  Units.ne_zero _

/-- The braiding is symmetric. -/
theorem baseBraiding_comm (i j : ι) : baseBraiding C ζ i j = baseBraiding C ζ j i := by
  rw [baseBraiding, baseBraiding, C.symm]

/-- The diagonal of the braiding. -/
theorem baseBraiding_self (i : ι) : baseBraiding C ζ i i = (ζ : k) ^ (2 * C.d i) := by
  rw [baseBraiding, C.cartan_diag, show (C.d i : ℤ) * 2 = ((2 * C.d i : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, Units.val_pow_eq_pow_val]

variable (C ζ) in
/-- Evaluation of polynomials at the `E i` in `U_ζ`. -/
def toSpec : FreeAlgebra k ι →ₐ[k] Uq.deConciniKacSpecialization k C ζ :=
  FreeAlgebra.lift k (Uq.deConciniKacSpecialization.E k C ζ)

@[simp]
theorem toSpec_ι (i : ι) : toSpec C ζ (FreeAlgebra.ι k i) =
    Uq.deConciniKacSpecialization.E k C ζ i :=
  FreeAlgebra.lift_ι_apply _ _

/-- The torus elements multiply as the lattice adds. -/
theorem spec_K_mul_K (μ ν : ι →₀ ℤ) :
    Uq.deConciniKacSpecialization.K k C ζ μ *
        Uq.deConciniKacSpecialization.K k C ζ ν =
      Uq.deConciniKacSpecialization.K k C ζ (μ + ν) := by
  rw [Uq.deConciniKacSpecialization.K, Uq.deConciniKacSpecialization.K,
    Uq.deConciniKacSpecialization.K, ← map_mul]
  exact congrArg _ (Subtype.ext (Uq.K_mul_K μ ν))

/-- The torus element of zero is one. -/
theorem spec_K_zero :
    Uq.deConciniKacSpecialization.K k C ζ (0 : ι →₀ ℤ) = 1 := by
  rw [Uq.deConciniKacSpecialization.K, ← map_one (Uq.deConciniKacSpecialization.mk k
    C ζ)]
  exact congrArg _ (Subtype.ext Uq.K_zero)

/-- A generator moved past a torus element. -/
theorem E_mul_spec_K (μ : ι →₀ ℤ) (j : ι) :
    Uq.deConciniKacSpecialization.E k C ζ j *
        Uq.deConciniKacSpecialization.K k C ζ μ =
      ((ζ ^ (-(RootDatum.rootLattice C).pairing j μ) : kˣ) : k) •
        (Uq.deConciniKacSpecialization.K k C ζ μ *
          Uq.deConciniKacSpecialization.E k C ζ j) := by
  rw [Uq.deConciniKacSpecialization.K_mul_E, smul_smul, ← Units.val_mul, ← zpow_add,
    neg_add_cancel, zpow_zero, Units.val_one, one_smul]

/-- The torus element of a simple root scales by the braiding. -/
theorem baseBraiding_eq_pairing (i j : ι) :
    baseBraiding C ζ i j =
      ((ζ ^ (RootDatum.rootLattice C).pairing j (single i 1) : kˣ) : k) := by
  rw [baseBraiding, Uq.rootLattice_pairing_single, one_mul]

/-- The inverse braiding by the pairing. -/
theorem baseBraiding_inv_eq_pairing (i j : ι) :
    (baseBraiding C ζ i j)⁻¹ =
      ((ζ ^ (-(RootDatum.rootLattice C).pairing j (single i 1)) : kˣ) : k) := by
  rw [baseBraiding_eq_pairing, zpow_neg, Units.val_inv_eq_inv_val]

/-- A twisted commutator with the twists of a string is a string. -/
theorem twAd_serreTwists_eq_adString (q : ι → ι → k) (i j : ι) (m : ℕ) :
    twAd (FreeAlgebra.ι k i) (serreTwists (q i j) (q i i) m) (FreeAlgebra.ι k j) =
      adString q i j m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [serreTwists_succ, twAd_cons, ih, adString, adL_apply, scaleHom_adString, smul_mul_assoc,
      mul_comm (q i j)]

/-- The quantum Serre element is the string of the braiding of `U_ζ`. -/
theorem qSerre_ι_eq_adString {i j : ι} (hij : i ≠ j) :
    qSerre k (ζ ^ C.d i) (C.serreExp i j) (FreeAlgebra.ι k i) (FreeAlgebra.ι k j) =
      adString (baseBraiding C ζ) i j (C.serreExp i j) := by
  have h : (1 : ℤ) - (C.serreExp i j : ℤ) = C.cartan i j := by
    have := C.cartan_nonpos i j hij
    rw [CartanDatum.serreExp, Int.toNat_of_nonneg (by omega)]
    ring
  rw [qSerre_eq_twAd, h, ← twAd_serreTwists_eq_adString]
  congr 2
  · rw [baseBraiding, ← zpow_natCast, ← zpow_mul]
  · rw [baseBraiding, C.cartan_diag, ← zpow_natCast ζ, ← zpow_mul]

section Kernel

variable [Fintype ι] [DecidableEq ι] (hC : C.IsFiniteType) {l : ℕ} (hl : 1 < l) (hodd : Odd l)
  (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)
  (h3 : l = 3 → ∀ i j, C.cartan i j = -2 →
    ∀ m, m ≠ i → m ≠ j → C.cartan i m = 0 ∧ C.cartan j m = 0)
include hC hl hodd hd hζ h3

/-- The presented algebra and the form have the same relations between the `E i`. -/
theorem presented_eq_zero_of_toSpec_eq_zero {x : FreeAlgebra k ι} (hx : toSpec C ζ x = 0) :
    FreeAlgebra.lift k (Uq.E k ζ (RootDatum.rootLattice C)) x = 0 := by
  have hgood := Uq.isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  refine Uq.specHom_injOn_posPart hC hgood (fun i => (Uq.exists_braidEnd hC hl hodd hd hζ h3
    i).imp fun _ h => h.1) ?_ ?_
  · clear hx
    induction x using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
    | grade1 j => rw [FreeAlgebra.lift_ι_apply]; exact Algebra.subset_adjoin ⟨j, rfl⟩
    | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  · have e : (Uq.specHom hgood).comp (FreeAlgebra.lift k (Uq.E k ζ (RootDatum.rootLattice C))) =
        toSpec C ζ := FreeAlgebra.hom_ext (funext fun j => by simp [Uq.specHom_E])
    rw [← AlgHom.comp_apply, e, hx]

/-- **The kernel of the evaluation at the `E i`.** -/
theorem toSpec_eq_zero_iff {x : FreeAlgebra k ι} :
    toSpec C ζ x = 0 ↔ serreMk (baseBraiding C ζ) C.serreExp x = 0 := by
  constructor
  · intro hx
    have h := (Uq.lift_E_eq_zero_iff k ζ (RootDatum.rootLattice C) x).1
      (presented_eq_zero_of_toSpec_eq_zero hC hl hodd hd hζ h3 hx)
    let f : RingQuot (Uq.SerreRel k ζ C) →ₐ[k] SerreQuotient (baseBraiding C ζ) C.serreExp :=
      RingQuot.liftAlgHom k ⟨serreMk _ _, by
        rintro _ _ ⟨i, j, hij, rfl, rfl⟩
        rw [qSerre_ι_eq_adString hij, serreMk_adString _ _ hij, map_zero]⟩
    have hf := congrArg f h
    rwa [map_zero, RingQuot.liftAlgHom_mkAlgHom_apply] at hf
  · refine fun hx => eq_zero_of_serreMk_eq_zero (toSpec C ζ).toLinearMap (fun u v i j hij => ?_) hx
    have hgood := Uq.isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
    have h0 := congrArg (Uq.specHom hgood)
      (Uq.qSerre_E (k := k) (q := ζ) (R := RootDatum.rootLattice C) hij)
    simp only [AlgHom.toLinearMap_apply, map_mul, ← qSerre_ι_eq_adString hij, map_qSerre,
      toSpec_ι, map_zero, Uq.specHom_E] at h0 ⊢
    rw [h0, mul_zero, zero_mul]

end Kernel

section Commutator

variable [DecidableEq ι]

/-- **The commutator with `F i` by the two skew derivations.** -/
theorem toSpec_mul_F_sub (i : ι) (v : FreeAlgebra k ι) :
    (((ζ ^ C.d i : kˣ) : k) - (((ζ ^ C.d i)⁻¹ : kˣ) : k)) •
        (toSpec C ζ v * Uq.deConciniKacSpecialization.F k C ζ i -
          Uq.deConciniKacSpecialization.F k C ζ i * toSpec C ζ v) =
      Uq.deConciniKacSpecialization.K k C ζ (single i 1) *
          toSpec C ζ (scaleHom (fun j => (baseBraiding C ζ i j)⁻¹)
            (rightD (baseBraiding C ζ) i v)) -
        Uq.deConciniKacSpecialization.K k C ζ (-single i 1) *
          toSpec C ζ (leftD (baseBraiding C ζ) i v) := by
  set q := baseBraiding C ζ with hq
  set U := Uq.deConciniKacSpecialization k C ζ
  induction v using induction_left with
  | one =>
    rw [← map_one (algebraMap k (FreeAlgebra k ι)), rightD_algebraMap, leftD_algebraMap]
    simp
  | add a b ha hb =>
    simp only [map_add, mul_add, add_mul, add_sub_add_comm, smul_add, ha, hb]
  | smul r a ha =>
    simp only [map_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm _ r, ha]
  | mul j v hv =>
    set c := ((ζ ^ C.d i : kˣ) : k) - (((ζ ^ C.d i)⁻¹ : kˣ) : k)
    set F := Uq.deConciniKacSpecialization.F k C ζ
    set E := Uq.deConciniKacSpecialization.E k C ζ
    set K := Uq.deConciniKacSpecialization.K k C ζ
    have hEF : c • (E j * F i - F i * E j) =
        if j = i then K (single i 1) - K (-single i 1) else 0 := by
      split_ifs with h
      · subst h
        have := (Uq.deConciniKacSpecialization.E_mul_F_sub k C ζ j).symm
        rwa [LatticeDatum.rootLattice_root] at this
      · have e : E j * F i = F i * E j := by
          simp only [E, F, ← Uq.dckLocalMk_localE, ← Uq.dckLocalMk_localF, ← map_mul]
          exact congrArg _ (Subtype.ext (Uq.E_mul_F_comm h))
        rw [e, sub_self, smul_zero]
    have hsplit : c • (E j * toSpec C ζ v * F i - F i * (E j * toSpec C ζ v)) =
        E j * (c • (toSpec C ζ v * F i - F i * toSpec C ζ v)) +
          (c • (E j * F i - F i * E j)) * toSpec C ζ v := by
      simp only [smul_sub, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
      abel
    have hinv : ∀ (w : FreeAlgebra k ι), scaleHom (fun l => (q i l)⁻¹) (scaleHom (q i) w) = w := by
      intro w
      rw [scaleHom_scaleHom, show (fun l => (q i l)⁻¹) * q i = 1 from
        funext fun l => inv_mul_cancel₀ (baseBraiding_ne_zero i l), scaleHom_one]
    have hneg : baseBraiding C ζ i j =
        ((ζ ^ (-(RootDatum.rootLattice C).pairing j (-single i 1)) : kˣ) : k) := by
      rw [map_neg, neg_neg, baseBraiding_eq_pairing]
    rw [map_mul, toSpec_ι, hsplit, hv, hEF, mul_sub, ← mul_assoc (E j), ← mul_assoc (E j),
      E_mul_spec_K, E_mul_spec_K, ← baseBraiding_inv_eq_pairing, ← hneg, rightD_mul, leftD_mul,
      rightD_ι, leftD_ι, map_add, map_add, map_mul (scaleHom _), map_mul (scaleHom _), scaleHom_ι,
      scaleHom_ι, hinv, map_add, map_mul, map_mul, map_mul, map_mul, map_smul, map_smul, toSpec_ι,
      hq, baseBraiding_comm j i]
    by_cases h : j = i
    · simp [h, mul_add, mul_assoc, sub_mul, K]
      abel
    · simp [h, mul_assoc, K]

end Commutator

section Monomials

variable [Fintype ι] [DecidableEq ι] (hC : C.IsFiniteType) (hgood : Uq.IsGoodValue C ζ)
  {w : List ι} (hw : C.IsLongestWord w)
include hC hgood hw

/-- The monomials without negative part are products of a torus element and root vectors. -/
theorem specMonomial_pos_eq (ν : ι →₀ ℤ) (b : Fin w.length → ℕ) :
    Uq.specMonomial hC hgood hw (0, ν, b) =
      Uq.deConciniKacSpecialization.K k C ζ ν *
        (List.ofFn fun r =>
          Uq.deConciniKacSpecialization.posRootVector k C ζ w r ^ b r).prod := by
  rw [Uq.specMonomial_eq_mul hC hgood hw]
  simp

/-- A torus element times a monomial without negative part. -/
theorem K_mul_specMonomial_pos (μ ν : ι →₀ ℤ) (b : Fin w.length → ℕ) :
    Uq.deConciniKacSpecialization.K k C ζ μ *
        Uq.specMonomial hC hgood hw (0, ν, b) = Uq.specMonomial hC hgood hw (0, μ + ν, b) := by
  rw [specMonomial_pos_eq hC hgood hw, specMonomial_pos_eq hC hgood hw, ← mul_assoc, spec_K_mul_K]

/-- An evaluation lies in the span of the positive monomials. -/
theorem toSpec_mem_span (x : FreeAlgebra k ι) :
    toSpec C ζ x ∈ Submodule.span k (Set.range fun b : Fin w.length → ℕ =>
      Uq.specMonomial hC hgood hw (0, 0, b)) := by
  rw [← Uq.adjoin_E_eq_span_specMonomial hC hgood hw, Subalgebra.mem_toSubmodule]
  induction x using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
  | grade1 j => rw [toSpec_ι]; exact Algebra.subset_adjoin ⟨j, rfl⟩
  | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- A torus element times an evaluation lies in the span of the monomials of that torus part. -/
theorem K_mul_toSpec_mem_span (μ : ι →₀ ℤ) (x : FreeAlgebra k ι) :
    Uq.deConciniKacSpecialization.K k C ζ μ * toSpec C ζ x ∈
      Submodule.span k (Uq.specMonomial hC hgood hw '' {p | p.2.1 = μ}) := by
  have h := Submodule.mem_map_of_mem (f := LinearMap.mulLeft k
    (Uq.deConciniKacSpecialization.K k C ζ μ))
    (toSpec_mem_span hC hgood hw x)
  rw [Submodule.map_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
  refine ⟨(0, μ, b), rfl, ?_⟩
  rw [LinearMap.mulLeft_apply, K_mul_specMonomial_pos hC hgood hw, add_zero]

/-- Evaluations times different torus elements are independent. -/
theorem eq_zero_of_K_mul_toSpec_eq {μ μ' : ι →₀ ℤ} (hμ : μ ≠ μ') {x y : FreeAlgebra k ι}
    (h : Uq.deConciniKacSpecialization.K k C ζ μ * toSpec C ζ x =
      Uq.deConciniKacSpecialization.K k C ζ μ' * toSpec C ζ y) :
    toSpec C ζ x = 0 ∧ toSpec C ζ y = 0 := by
  have hd := (Uq.linearIndependent_specMonomial hC hgood hw).disjoint_span_image
    (s := {p | p.2.1 = μ}) (t := {p | p.2.1 = μ'})
    (Set.disjoint_left.2 fun p (hp : p.2.1 = μ) hp' => hμ (hp.symm.trans hp'))
  have h0 : Uq.deConciniKacSpecialization.K k C ζ μ * toSpec C ζ x = 0 :=
    Submodule.disjoint_def.1 hd _ (K_mul_toSpec_mem_span hC hgood hw μ x)
      (h ▸ K_mul_toSpec_mem_span hC hgood hw μ' y)
  have hinj : ∀ (ν : ι →₀ ℤ) z,
      Uq.deConciniKacSpecialization.K k C ζ ν * z = 0 → z = 0 := by
    intro ν z hz
    have := congrArg (fun a => Uq.deConciniKacSpecialization.K k C ζ (-ν)
      * a) hz
    simpa [← mul_assoc, spec_K_mul_K, spec_K_zero] using this
  exact ⟨hinj μ _ h0, hinj μ' _ (h ▸ h0)⟩

/-- **Both derivations of a preimage of a central element vanish in `U_ζ`.** -/
theorem toSpec_derivations_eq_zero {v : FreeAlgebra k ι}
    (hv : toSpec C ζ v ∈ Subalgebra.center k
      (Uq.deConciniKacSpecialization k C ζ)) (i : ι) :
    toSpec C ζ (scaleHom (fun j => (baseBraiding C ζ i j)⁻¹)
        (rightD (baseBraiding C ζ) i v)) = 0 ∧
      toSpec C ζ (leftD (baseBraiding C ζ) i v) = 0 := by
  have h := toSpec_mul_F_sub (C := C) (ζ := ζ) i v
  rw [(Subalgebra.mem_center_iff.1 hv _).symm, sub_self, smul_zero, eq_comm, sub_eq_zero] at h
  refine eq_zero_of_K_mul_toSpec_eq hC hgood hw (fun e => ?_) h
  have := DFunLike.congr_fun e i
  simp at this

omit hw [Fintype ι] hC hgood in
/-- A homogeneous element of the form is the image of a homogeneous polynomial. -/
theorem exists_mem_freePiece_of_mem_dckPos {ν : ι →₀ ℤ}
    {x : Uq.dckLocalForm k C ζ}
    (hx : (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ∈
      Uq.dckPos (regularAt k (ζ : k)) (genericParameter k) C)
    (hν : (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) ∈
      Uq.gradedPart (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) ν) :
    ∃ P ∈ freePiece k (fun i => ν i), toSpec C ζ P = Uq.dckLocalMk k C ζ x := by
  classical
  suffices H : ∀ y ∈ Uq.dckPos (regularAt k (ζ : k)) (genericParameter k) C,
      ∃ P ∈ freePiece k (fun i => ν i), ∀ z : Uq.dckLocalForm k C ζ,
        (z : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
          Uq.degreeProj (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) ν y →
        toSpec C ζ P = Uq.dckLocalMk k C ζ z by
    obtain ⟨P, hP, e⟩ := H _ hx
    exact ⟨P, hP, e x (by rw [Uq.degreeProj_of_mem _ _ _ hν, if_pos rfl])⟩
  intro y hy
  rw [← Subalgebra.mem_toSubmodule, Uq.dckPos, Algebra.adjoin_eq_span] at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨L, hL⟩ : ∃ L : List ι,
        (L.map (Uq.E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))).prod = y := by
      induction hy using Submonoid.closure_induction with
      | mem z hz => obtain ⟨j, rfl⟩ := hz; exact ⟨[j], by simp⟩
      | one => exact ⟨[], rfl⟩
      | mul a b _ _ ha hb =>
        obtain ⟨L, rfl⟩ := ha
        obtain ⟨L', rfl⟩ := hb
        exact ⟨L ++ L', by simp⟩
    subst hL
    clear hy
    have hdeg : (fun i => (L.map (RootDatum.rootLattice C).root).sum i) = wordDegree L := by
      induction L with
      | nil => ext j; simp
      | cons i L ih =>
        ext j
        rw [wordDegree_cons, ← ih, List.map_cons, List.sum_cons, LatticeDatum.rootLattice_root]
        by_cases hj : j = i <;> simp [hj]
    have hloc : (((L.map (Uq.localE C ζ)).prod : Uq.dckLocalForm k C ζ) :
        Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
        (L.map (Uq.E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))).prod := by
      rw [← Subalgebra.coe_val, map_list_prod, List.map_map]
      rfl
    by_cases hL : (L.map (RootDatum.rootLattice C).root).sum = ν
    · refine ⟨wordProd L, ?_, fun z hz => ?_⟩
      · rw [← hL, hdeg]; exact wordProd_mem_freePiece L
      · rw [Uq.degreeProj_of_mem _ _ _ (Uq.prod_E_mem_gradedPart _ _ L), if_pos hL, ← hloc,
          Subtype.coe_inj] at hz
        rw [hz, map_list_prod, wordProd, map_list_prod, List.map_map, List.map_map]
        exact congrArg List.prod (List.map_congr_left fun j _ =>
          (toSpec_ι j).trans (Uq.dckLocalMk_localE j).symm)
    · refine ⟨0, zero_mem _, fun z hz => ?_⟩
      rw [Uq.degreeProj_of_mem _ _ _ (Uq.prod_E_mem_gradedPart _ _ L), if_neg hL,
        ZeroMemClass.coe_eq_zero] at hz
      rw [hz, map_zero, map_zero]
  | zero =>
    refine ⟨0, zero_mem _, fun z hz => ?_⟩
    rw [map_zero, ZeroMemClass.coe_eq_zero] at hz
    rw [hz, map_zero, map_zero]
  | add a b ha hb iha ihb =>
    obtain ⟨P, hP, eP⟩ := iha
    obtain ⟨Q, hQ, eQ⟩ := ihb
    refine ⟨P + Q, add_mem hP hQ, fun z hz => ?_⟩
    have hmem : ∀ a, a ∈ Submodule.span (regularAt k (ζ : k)) (Submonoid.closure
        (Set.range (Uq.E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))) :
          Set (Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))) →
        Uq.degreeProj (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) ν a ∈
          Uq.dckLocalForm k C ζ := fun a ha => by
      rw [← Algebra.adjoin_eq_span, Subalgebra.mem_toSubmodule] at ha
      exact Uq.mem_dckLocalForm_of_mem_dckPos (Uq.degreeProj_mem_dckPos ν ha)
    rw [map_add, eP ⟨_, hmem a ha⟩ rfl, eQ ⟨_, hmem b hb⟩ rfl, ← map_add]
    exact congrArg _ (Subtype.ext (by rw [hz, map_add]; rfl))
  | smul r a ha iha =>
    obtain ⟨P, hP, eP⟩ := iha
    refine ⟨evalAt k (ζ : k) r • P, Submodule.smul_mem _ _ hP, fun z hz => ?_⟩
    have hmem : Uq.degreeProj (RatFunc k) (genericParameter k) (RootDatum.rootLattice C) ν a ∈
        Uq.dckLocalForm k C ζ := by
      rw [← Algebra.adjoin_eq_span, Subalgebra.mem_toSubmodule] at ha
      exact Uq.mem_dckLocalForm_of_mem_dckPos (Uq.degreeProj_mem_dckPos ν ha)
    rw [map_smul, eP ⟨_, hmem⟩ rfl, ← Uq.dckLocalMk_localSMul]
    refine congrArg _ (Subtype.ext ?_)
    rw [hz, Uq.coe_localSMul]
    exact (map_smul _ (r : RatFunc k) a).symm.trans
      (congrArg _ (IsScalarTower.algebraMap_smul (RatFunc k) r a))

/-- **Root vectors have homogeneous preimages.** -/
theorem exists_toSpec_eq_posRootVector (r : Fin w.length) :
    ∃ X ∈ freePiece k (fun i => C.wordRoot w r i),
      toSpec C ζ X = Uq.deConciniKacSpecialization.posRootVector k C ζ w r := by
  obtain ⟨x, hx, hx'⟩ := (Uq.specRootVector_eq hgood hC w r).1
  have hq := Uq.genericParameter_not_root (k := k)
  have hm : (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
      OrderedMonomial.monoInc (Uq.E (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))
        (Uq.braidHomFamily hC hq) w (Pi.single r 1) := by
    rw [hx, (Uq.rootVector_eq_foldr_braid hC hq w r).1, OrderedMonomial.monoInc_single]
    rfl
  rw [← hx']
  refine exists_mem_freePiece_of_mem_dckPos ?_ ?_
  · rw [hm, ← Subalgebra.mem_toSubmodule,
      ← Uq.span_monoInc_eq_dckPos (Uq.isFormRing_regularAt hgood) hC hq hw]
    exact Submodule.subset_span ⟨_, rfl⟩
  · have h := Uq.monoInc_mem_gradedPart hC hq w (Pi.single r 1)
    rw [← hm, CartanDatum.wordWeight_apply, Finset.sum_eq_single r
      (fun s _ hs => by rw [Pi.single_eq_of_ne hs, zero_smul]) (by simp),
      Pi.single_eq_same, one_smul] at h
    exact h

end Monomials

end GarsideBaxter.FiniteGeneration.Pointed
