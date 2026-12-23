/-
Membership in the l-centre of a longest word, and the need for each of its generators.
-/
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.DCK.LCenterBasis
import Canon.Lemmas.QuantumGroup.SimpleRootVector.Generic
import Canon.QuantumGroup.BarField

/-!
# Which monomials lie in the `l`-centre, and that none of its generators is superfluous

In finite type, at a primitive `l`-th root of unity with `l > 1` odd and prime to every `d_i`, for
a longest word `w`:

## Main results

* `FurtherTheory.DeConciniKacLCenter.specMonomial_mem_iff`: a monomial lies in `Z₀` iff all its
  exponents are divisible by `l`.
* `FurtherTheory.DeConciniKacLCenter.K_mem_iff`, `posRootVector_pow_mem_iff`,
  `negRootVector_pow_mem_iff`: the cases of a torus element and of a power of a root vector.
* `FurtherTheory.DeConciniKacLCenter.posRootVector_pow_notMem_adjoin`,
  `negRootVector_pow_notMem_adjoin`, `K_inv_notMem_adjoin`: the `l`-th power of a root vector and
  `K_i ^ (-l)` are not in the subalgebra of the other generators.
* `FurtherTheory.DeConciniKacLCenter.posRootVector_pow_notMem_lCenter_of_prefix`: the `l`-centre
  of a proper prefix lacks the root vectors of the later positions.
* `FurtherTheory.DeConciniKacLCenter.posRootVector_pow_notMem_lCenter_mul`: the `l`-centre at a
  proper multiple of `l` lacks the `E_β ^ l`.
* `FurtherTheory.DeConciniKacLCenter.posRootVector_pow_notMem_simple`: the power of the root
  vector of a root that is not simple is not in the algebra of the powers of the generators.
-/

noncomputable section

open Finsupp QuantumGroup QuantumGroup.Uq

namespace FurtherTheory.DeConciniKacLCenter

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {k : Type v} [Field k] {C : CartanDatum I}
  {ζ : kˣ} {l : ℕ} (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
  (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l) {w : List I}
  (hw : C.IsLongestWord w)
include hC hl hodd hd hζ hw

/-- **A monomial lies in `Z₀` iff all its exponents are multiples of `l`.** -/
theorem specMonomial_mem_iff
    (s : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :
    specMonomial hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ) hw s ∈
        deConciniKacSpecialization.lCenter k C ζ w l ↔ ∃ t, s = l • t := by
  have : NeZero l := ⟨by omega⟩
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  obtain ⟨b, hb⟩ := exists_basis_specMonomial hC hgood hw
  have hlat := isCentralLattice_specMonomial hC hl hodd hd hζ hgood hw b hb
  rw [lCenter_eq_range_latticeHom hC hgood hw b hb hlat, ← Subalgebra.mem_toSubmodule,
    hlat.range_latticeHom, ← hb]
  constructor
  · intro h
    by_contra hne
    refine b.linearIndependent.notMem_span_image (x := s)
      (s := Set.range fun t : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ) => l • t)
      (fun ⟨t, ht⟩ => hne ⟨t, ht.symm⟩) ?_
    rwa [← Set.range_comp]
  · rintro ⟨t, rfl⟩
    exact Submodule.subset_span ⟨t, rfl⟩

/-- `K_μ` lies in `Z₀` iff `μ` is `l` times an element of the root lattice. -/
theorem K_mem_iff (μ : I →₀ ℤ) :
    deConciniKacSpecialization.K k C ζ μ ∈ deConciniKacSpecialization.lCenter k C ζ w l ↔
      ∀ i, (l : ℤ) ∣ μ i := by
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  constructor
  · intro h
    rw [← specMonomial_torus hC hgood hw μ] at h
    obtain ⟨⟨a, ν, c⟩, ht⟩ := (specMonomial_mem_iff hC hl hodd hd hζ hw _).1 h
    obtain rfl : μ = l • ν := congrArg (fun x => x.2.1) ht
    exact fun i => ⟨ν i, by simp⟩
  · intro h
    choose c hc using h
    have e : μ = (l : ℤ) • Finsupp.equivFunOnFinite.symm c := Finsupp.ext fun i => by simp [hc i]
    rw [e]
    exact K_smul_mem_lCenter hgood w _

/-- A power of a root vector `E_β` lies in `Z₀` iff its exponent is a multiple of `l`. -/
theorem posRootVector_pow_mem_iff (r : Fin w.length) (m : ℕ) :
    deConciniKacSpecialization.posRootVector k C ζ w r ^ m ∈
        deConciniKacSpecialization.lCenter k C ζ w l ↔ l ∣ m := by
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  rw [← specMonomial_single_pos hC hgood hw r m, specMonomial_mem_iff hC hl hodd hd hζ hw]
  constructor
  · rintro ⟨⟨a, ν, c⟩, ht⟩
    refine ⟨c r, ?_⟩
    simpa using congrArg (fun x => x.2.2 r) ht
  · rintro ⟨n, rfl⟩
    exact ⟨(0, 0, Pi.single r n), by
      simp only [Prod.smul_mk, smul_zero, ← Pi.single_smul, smul_eq_mul]⟩

/-- A power of a root vector `F_β` lies in `Z₀` iff its exponent is a multiple of `l`. -/
theorem negRootVector_pow_mem_iff (r : Fin w.length) (m : ℕ) :
    deConciniKacSpecialization.negRootVector k C ζ w r ^ m ∈
        deConciniKacSpecialization.lCenter k C ζ w l ↔ l ∣ m := by
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  obtain ⟨c, hc0, hc⟩ := exists_negRootVector_eq_smul hC hgood w r
  rw [hc, smul_pow, ← specMonomial_single_neg hC hgood hw r m]
  refine Iff.trans (b := specMonomial hC hgood hw (Pi.single r m, 0, 0) ∈
      deConciniKacSpecialization.lCenter k C ζ w l) ⟨fun h => ?_, fun h => ?_⟩ ?_
  · have := Subalgebra.smul_mem _ h (c ^ m)⁻¹
    rwa [inv_smul_smul₀ (pow_ne_zero m hc0)] at this
  · exact Subalgebra.smul_mem _ h _
  rw [specMonomial_mem_iff hC hl hodd hd hζ hw]
  constructor
  · rintro ⟨⟨a, ν, b⟩, ht⟩
    refine ⟨a r, ?_⟩
    simpa using congrArg (fun x => x.1 r) ht
  · rintro ⟨n, rfl⟩
    exact ⟨(Pi.single r n, 0, 0), by
      simp only [Prod.smul_mk, smul_zero, ← Pi.single_smul, smul_eq_mul]⟩

omit hC hl hodd hd hζ hw [Fintype I] [DecidableEq I] in
/-- If all the members of `T` are monomials with indices in a submonoid `P`, then the subalgebra
that they generate lacks every monomial with index outside `P`. -/
theorem notMem_of_submonoid {M : Type*} [AddCommMonoid M] {A : Type*} [Ring A] [Algebra k A]
    {Z : Subalgebra k A} (e : AddMonoidAlgebra k M ≃ₐ[k] Z) (P : AddSubmonoid M) {T : Set A}
    (hT : ∀ x ∈ T, ∃ t a, t ∈ P ∧ (e (AddMonoidAlgebra.single t a) : A) = x)
    {t₁ : M} (ht₁ : t₁ ∉ P) :
    (e (AddMonoidAlgebra.single t₁ 1) : A) ∉ Algebra.adjoin k T := by
  let Φ : AddMonoidAlgebra k P →ₐ[k] A :=
    Z.val.comp (e.toAlgHom.comp (AddMonoidAlgebra.mapDomainAlgHom k k P.subtype))
  intro h
  have hle : Algebra.adjoin k T ≤ Φ.range := by
    refine Algebra.adjoin_le fun x hx => ?_
    obtain ⟨t, a, hP, rfl⟩ := hT x hx
    exact ⟨AddMonoidAlgebra.single ⟨t, hP⟩ a, by simp [Φ]⟩
  obtain ⟨y, hy⟩ := hle h
  have h1 : AddMonoidAlgebra.mapDomain P.subtype y = AddMonoidAlgebra.single t₁ (1 : k) :=
    e.injective (Subtype.ext (by simpa [Φ] using hy))
  have h3 := congrArg (fun f : AddMonoidAlgebra k M => f.coeff t₁) h1
  simp [Finsupp.mapDomain_of_notMem_range, ht₁] at h3

omit hC hl hodd hd hζ hw [Fintype I] [DecidableEq I] in
/-- The indices at which the positive exponent of position `r` vanishes. -/
def posVanish (w : List I) (r : Fin w.length) :
    AddSubmonoid ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :=
  AddMonoidHom.mker ((Pi.evalAddMonoidHom (fun _ => ℕ) r).comp
    ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)))

omit hC hl hodd hd hζ hw [Fintype I] [DecidableEq I] in
/-- The indices at which the negative exponent of position `r` vanishes. -/
def negVanish (w : List I) (r : Fin w.length) :
    AddSubmonoid ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :=
  AddMonoidHom.mker ((Pi.evalAddMonoidHom (fun _ => ℕ) r).comp (AddMonoidHom.fst _ _))

/-- The generators of `Z₀` as monomials: `E_β ^ l`, `F_β ^ l` up to a nonzero scalar, and
`K_μ ^ l`. -/
theorem exists_generators_eq :
    ∃ (e : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) ≃ₐ[k]
        deConciniKacSpecialization.lCenter k C ζ w l) (c : Fin w.length → kˣ),
      (∀ r n, (e (AddMonoidAlgebra.single (0, 0, Pi.single r n) 1) :
          deConciniKacSpecialization k C ζ) =
        (deConciniKacSpecialization.posRootVector k C ζ w r ^ l) ^ n) ∧
      (∀ r n, (e (AddMonoidAlgebra.single (Pi.single r n, 0, 0) ((c r : k) ^ n)) :
          deConciniKacSpecialization k C ζ) =
        (deConciniKacSpecialization.negRootVector k C ζ w r ^ l) ^ n) ∧
      ∀ μ, (e (AddMonoidAlgebra.single (0, μ, 0) 1) : deConciniKacSpecialization k C ζ) =
        deConciniKacSpecialization.K k C ζ ((l : ℤ) • μ) := by
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  obtain ⟨e, he⟩ := exists_algEquiv_lCenter hC hl hodd hd hζ hw
  choose c hc0 hc using fun r => exists_negRootVector_eq_smul hC hgood w r
  refine ⟨e, fun r => Units.mk0 (c r ^ l) (pow_ne_zero l (hc0 r)), fun r n => ?_, fun r n => ?_,
    fun μ => ?_⟩
  · rw [he, one_smul, Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero, ← Pi.single_smul,
      smul_eq_mul, specMonomial_single_pos hC hgood hw, pow_mul]
  · rw [he, Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero, ← Pi.single_smul, smul_eq_mul,
      specMonomial_single_neg hC hgood hw, hc, smul_pow, smul_pow, pow_mul, Units.val_mk0]
  · rw [he, one_smul, Prod.smul_mk, Prod.smul_mk, smul_zero, specMonomial_torus hC hgood hw,
      natCast_zsmul]

/-- **No `E_β ^ l` is superfluous**: it is not in the subalgebra generated by all the other
generators `E_γ ^ l`, `γ ≠ β`, the `F_γ ^ l` and the `K_μ ^ l`. -/
theorem posRootVector_pow_notMem_adjoin (r : Fin w.length) :
    deConciniKacSpecialization.posRootVector k C ζ w r ^ l ∉ Algebra.adjoin k
      (((fun s => deConciniKacSpecialization.posRootVector k C ζ w s ^ l) '' {s | s ≠ r}) ∪
        Set.range (fun s => deConciniKacSpecialization.negRootVector k C ζ w s ^ l) ∪
        Set.range fun μ : I →₀ ℤ => deConciniKacSpecialization.K k C ζ ((l : ℤ) • μ)) := by
  obtain ⟨e, c, hp, hn, hK⟩ := exists_generators_eq hC hl hodd hd hζ hw
  have h1 := hp r 1
  rw [pow_one] at h1
  rw [← h1]
  refine notMem_of_submonoid e (posVanish w r) ?_ (by simp [posVanish])
  rintro x ((⟨s, hs, rfl⟩ | ⟨s, rfl⟩) | ⟨μ, rfl⟩)
  · exact ⟨_, 1, by simp [posVanish, Pi.single_eq_of_ne (Ne.symm hs)],
      (hp s 1).trans (pow_one _)⟩
  · exact ⟨_, _, by simp [posVanish], (hn s 1).trans (pow_one _)⟩
  · exact ⟨_, 1, by simp [posVanish], hK μ⟩

/-- **No `F_β ^ l` is superfluous**: it is not in the subalgebra generated by all the other
generators `F_γ ^ l`, `γ ≠ β`, the `E_γ ^ l` and the `K_μ ^ l`. -/
theorem negRootVector_pow_notMem_adjoin (r : Fin w.length) :
    deConciniKacSpecialization.negRootVector k C ζ w r ^ l ∉ Algebra.adjoin k
      (Set.range (fun s => deConciniKacSpecialization.posRootVector k C ζ w s ^ l) ∪
        ((fun s => deConciniKacSpecialization.negRootVector k C ζ w s ^ l) '' {s | s ≠ r}) ∪
        Set.range fun μ : I →₀ ℤ => deConciniKacSpecialization.K k C ζ ((l : ℤ) • μ)) := by
  obtain ⟨e, c, hp, hn, hK⟩ := exists_generators_eq hC hl hodd hd hζ hw
  intro h
  have h1 : (e (AddMonoidAlgebra.single (Pi.single r 1, 0, 0) 1) :
      deConciniKacSpecialization k C ζ) =
      ((c r)⁻¹ : kˣ).val • deConciniKacSpecialization.negRootVector k C ζ w r ^ l := by
    rw [← pow_one (deConciniKacSpecialization.negRootVector k C ζ w r ^ l), ← hn r 1,
      pow_one, ← SetLike.val_smul, ← map_smul, AddMonoidAlgebra.smul_single, smul_eq_mul,
      Units.inv_mul]
  have h2 := Subalgebra.smul_mem _ h ((c r)⁻¹ : kˣ).val
  rw [← h1] at h2
  refine notMem_of_submonoid e (negVanish w r) ?_ (by simp [negVanish]) h2
  rintro x ((⟨s, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨μ, rfl⟩)
  · exact ⟨_, 1, by simp [negVanish], (hp s 1).trans (pow_one _)⟩
  · exact ⟨_, _, by simp [negVanish, Pi.single_eq_of_ne (Ne.symm hs)],
      (hn s 1).trans (pow_one _)⟩
  · exact ⟨_, 1, by simp [negVanish], hK μ⟩

/-- **`K_i ^ (-l)` is not superfluous**: it is not in the subalgebra generated by the `E_β ^ l`,
`F_β ^ l` and the `K_j ^ l`. -/
theorem K_inv_notMem_adjoin (i : I) :
    deConciniKacSpecialization.K k C ζ (single i (-(l : ℤ))) ∉ Algebra.adjoin k
      (Set.range (fun s => deConciniKacSpecialization.posRootVector k C ζ w s ^ l) ∪
        Set.range (fun s => deConciniKacSpecialization.negRootVector k C ζ w s ^ l) ∪
        Set.range fun j => deConciniKacSpecialization.K k C ζ (single j (l : ℤ))) := by
  obtain ⟨e, c, hp, hn, hK⟩ := exists_generators_eq hC hl hodd hd hζ hw
  let P : AddSubmonoid ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :=
    { carrier := {t | 0 ≤ t.2.1 i}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.fst_add, Finsupp.add_apply] at ha hb ⊢
        omega }
  have h1 : deConciniKacSpecialization.K k C ζ (single i (-(l : ℤ))) =
      (e (AddMonoidAlgebra.single (0, single i (-1), 0) 1) : deConciniKacSpecialization k C ζ) := by
    rw [hK, smul_single, smul_eq_mul, mul_neg, mul_one]
  rw [h1]
  refine notMem_of_submonoid e P ?_ (by simp [P])
  rintro x ((⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨j, rfl⟩)
  · exact ⟨_, 1, by simp [P], (hp s 1).trans (pow_one _)⟩
  · exact ⟨_, _, by simp [P], (hn s 1).trans (pow_one _)⟩
  · refine ⟨(0, single j 1, 0), 1, ?_, ?_⟩
    · show 0 ≤ single j (1 : ℤ) i
      rw [single_apply]; split <;> omega
    · rw [hK, smul_single, smul_eq_mul, mul_one]

/-- The `l`-centre at a multiple `n * l`, `n > 1`, lacks the `E_β ^ l`. -/
theorem posRootVector_pow_notMem_lCenter_mul {n : ℕ} (hn1 : 1 < n) (r : Fin w.length) :
    deConciniKacSpecialization.posRootVector k C ζ w r ^ l ∉
      deConciniKacSpecialization.lCenter k C ζ w (n * l) := by
  obtain ⟨e, c, hp, hn, hK⟩ := exists_generators_eq hC hl hodd hd hζ hw
  let P : AddSubmonoid ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :=
    { carrier := {t | n ∣ t.2.2 r}
      zero_mem' := dvd_zero n
      add_mem' := fun ha hb => dvd_add ha hb }
  have h1 := hp r 1
  rw [pow_one] at h1
  rw [← h1]
  refine notMem_of_submonoid e P ?_ (by simp [P]; omega)
  rintro x (((⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
  · refine ⟨_, 1, ?_, (hp s n).trans (by rw [← pow_mul, mul_comm])⟩
    show n ∣ (Pi.single s n : Fin w.length → ℕ) r
    rw [Pi.single_apply]; split <;> simp
  · exact ⟨_, _, dvd_zero n, (hn s n).trans (by rw [← pow_mul, mul_comm])⟩
  · exact ⟨_, 1, dvd_zero n, (hK (single j (n : ℤ))).trans (by
      rw [smul_single, smul_eq_mul, mul_comm, Nat.cast_mul])⟩
  · exact ⟨_, 1, dvd_zero n, (hK (single j (-(n : ℤ)))).trans (by
      rw [smul_single, smul_eq_mul, Nat.cast_mul]; congr 2; ring)⟩

omit hC hl hodd hd hζ hw [Fintype I] in
/-- The root vectors of the positions inside a prefix are those of the prefix. -/
theorem rootVectors_prefix {v u : List I} (r : Fin v.length) (r' : Fin (v ++ u).length)
    (h : (r' : ℕ) = r) :
    deConciniKacSpecialization.posRootVector k C ζ (v ++ u) r' =
        deConciniKacSpecialization.posRootVector k C ζ v r ∧
      deConciniKacSpecialization.negRootVector k C ζ (v ++ u) r' =
        deConciniKacSpecialization.negRootVector k C ζ v r := by
  obtain ⟨n, hn⟩ := r'
  obtain rfl : n = r := h
  simp [deConciniKacSpecialization.posRootVector, deConciniKacSpecialization.negRootVector,
    rootVectorE, rootVectorF, List.take_append_of_le_length r.2.le, List.getElem_append_left r.2]

/-- The `l`-centre of a prefix `v` of a longest word lacks the `E_β ^ l` of the later
positions. -/
theorem posRootVector_pow_notMem_lCenter_of_prefix {v u : List I} (e : v ++ u = w)
    (r : Fin w.length) (hr : v.length ≤ r) :
    deConciniKacSpecialization.posRootVector k C ζ w r ^ l ∉
      deConciniKacSpecialization.lCenter k C ζ v l := by
  subst e
  refine fun h => posRootVector_pow_notMem_adjoin hC hl hodd hd hζ hw r
    (Algebra.adjoin_le ?_ h)
  rintro x (((⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
  all_goals apply Algebra.subset_adjoin
  · refine Or.inl (Or.inl ⟨s.castLE (by simp), fun he => ?_, ?_⟩)
    · have := congrArg Fin.val he
      simp at this
      omega
    · exact congrArg (· ^ l) (rootVectors_prefix s _ rfl).1
  · exact Or.inl (Or.inr ⟨s.castLE (by simp), congrArg (· ^ l) (rootVectors_prefix s _ rfl).2⟩)
  · exact Or.inr ⟨single j 1, by simp⟩
  · exact Or.inr ⟨single j (-1), by simp⟩

omit hC hl hodd hd hζ hw [Fintype I] in
/-- The `l`-centre of a one-letter word is generated by the powers of the generators of its
letter and of the torus. -/
theorem lCenter_singleton_le (i : I) :
    deConciniKacSpecialization.lCenter k C ζ [i] l ≤ Algebra.adjoin k
      (Set.range (fun j => deConciniKacSpecialization.E k C ζ j ^ l) ∪
        Set.range (fun j => deConciniKacSpecialization.F k C ζ j ^ l) ∪
        Set.range fun μ : I →₀ ℤ => deConciniKacSpecialization.K k C ζ ((l : ℤ) • μ)) := by
  refine Algebra.adjoin_le ?_
  rintro x (((⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
  all_goals apply Algebra.subset_adjoin
  · obtain ⟨_ | n, hs⟩ := s
    · exact Or.inl (Or.inl ⟨i, by simp [deConciniKacSpecialization.posRootVector, rootVectorE]⟩)
    · simp at hs
  · obtain ⟨_ | n, hs⟩ := s
    · exact Or.inl (Or.inr ⟨i, by simp [deConciniKacSpecialization.negRootVector, rootVectorF]⟩)
    · simp at hs
  · exact Or.inr ⟨single j 1, by simp⟩
  · exact Or.inr ⟨single j (-1), by simp⟩

omit hl hodd hd hζ hw in
/-- In characteristic zero the root vectors at a position of a reduced word whose root is the
simple root `α_j` are `E_j` and `F_j`. -/
theorem rootVectors_eq_of_simple [CharZero k] (hgood : IsGoodValue C ζ) {u : List I}
    (hu : C.IsReducedWord u) (r : Fin u.length) {j : I} (hj : C.wordRoot u r = single j 1) :
    deConciniKacSpecialization.posRootVector k C ζ u r = deConciniKacSpecialization.E k C ζ j ∧
      deConciniKacSpecialization.negRootVector k C ζ u r =
        deConciniKacSpecialization.F k C ζ j := by
  obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := specRootVector_eq hgood hC u r
  set ι : RatFunc ℚ →+* RatFunc k := IsFractionRing.map (K := RatFunc ℚ) (L := RatFunc k)
    (j := Polynomial.mapRingHom (algebraMap ℚ k))
    (Polynomial.map_injective _ (algebraMap ℚ k).injective) with hι
  have hιX : ι RatFunc.X = RatFunc.X := by
    rw [hι, ← RatFunc.algebraMap_X]
    refine (IsLocalization.map_eq _ _).trans ?_
    rw [Polynomial.coe_mapRingHom, Polynomial.map_X, RatFunc.algebraMap_X]
  have hσ : Units.map (ι.comp ratFuncBar : RatFunc ℚ →* RatFunc k) LusztigFree.vParameter =
      genericParameter k := Units.ext <| by
    show ι (ratFuncBar ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)⁻¹ :
      (RatFunc ℚ)ˣ)) = RatFunc.X
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, map_inv₀, ratFuncBar_X, inv_inv, hιX]
  rw [← hx', ← hy',
    show x = localE C ζ j from Subtype.ext
      (hx.trans (Uq.posRootVector_eq_E_of_ringHom (ι.comp ratFuncBar) hσ hC hu r hj)),
    show y = localF C ζ j from Subtype.ext
      (hy.trans (Uq.negRootVector_eq_F_of_ringHom (ι.comp ratFuncBar) hσ hC hu r hj))]
  exact ⟨dckLocalMk_localE j, dckLocalMk_localF j⟩

/-- In characteristic zero the `E_β ^ l` of a root that is not simple is not in the subalgebra
generated by the `E_i ^ l`, `F_i ^ l` and `K_μ ^ l`. -/
theorem posRootVector_pow_notMem_simple [CharZero k] (r : Fin w.length)
    (hr : ∀ j, C.wordRoot w r ≠ single j 1) :
    deConciniKacSpecialization.posRootVector k C ζ w r ^ l ∉ Algebra.adjoin k
      (Set.range (fun j => deConciniKacSpecialization.E k C ζ j ^ l) ∪
        Set.range (fun j => deConciniKacSpecialization.F k C ζ j ^ l) ∪
        Set.range fun μ : I →₀ ℤ => deConciniKacSpecialization.K k C ζ ((l : ℤ) • μ)) := by
  refine fun h => posRootVector_pow_notMem_adjoin hC hl hodd hd hζ hw r
    (Algebra.adjoin_le ?_ h)
  rintro x ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨μ, rfl⟩)
  all_goals apply Algebra.subset_adjoin
  · obtain ⟨s, hs⟩ := CartanDatum.IsLongestWord.exists_wordRoot_eq_single C hw j
    exact Or.inl (Or.inl ⟨s, fun he => hr j (he ▸ hs),
      congrArg (· ^ l) (rootVectors_eq_of_simple hC
        (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ) hw.1 s hs).1⟩)
  · obtain ⟨s, hs⟩ := CartanDatum.IsLongestWord.exists_wordRoot_eq_single C hw j
    exact Or.inl (Or.inr ⟨s, congrArg (· ^ l) (rootVectors_eq_of_simple hC
      (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ) hw.1 s hs).2⟩)
  · exact Or.inr ⟨μ, rfl⟩

omit hC hl hodd hd hζ hw [Fintype I] [DecidableEq I] in
/-- For quantum `sl₃` the root vector of `α₁ + α₂` of the word `s₁ s₂` is
`E₁ E₂ - ζ⁻¹ E₂ E₁`. -/
theorem sl3_posRootVector_sum (ζ : kˣ) :
    deConciniKacSpecialization.posRootVector k (CartanDatum.typeA 2) ζ [0, 1] ⟨1, by simp⟩ =
      deConciniKacSpecialization.E k (CartanDatum.typeA 2) ζ 0 *
          deConciniKacSpecialization.E k (CartanDatum.typeA 2) ζ 1 -
        ((ζ⁻¹ : kˣ) : k) •
          (deConciniKacSpecialization.E k (CartanDatum.typeA 2) ζ 1 *
            deConciniKacSpecialization.E k (CartanDatum.typeA 2) ζ 0) := by
  simp [deConciniKacSpecialization.posRootVector, rootVectorE, braidSubst,
    show (CartanDatum.typeA 2).cartan (0 : Fin 2) 1 = -1 by decide,
    show (CartanDatum.typeA 2).d (0 : Fin 2) = 1 from rfl, Finset.sum_range_succ, dividedPowerB,
    qFactorial, qInt, sub_eq_add_neg]

end FurtherTheory.DeConciniKacLCenter

end
