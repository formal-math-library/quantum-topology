import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Perverse.Coordinates
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.OpenCover
import Mathlib.RingTheory.Smooth.Flat

/-!
# The codimension of the zeros of functions with free values

Functions with free values define a smooth map to affine space. So the codimension of their common
zeros is at least their number.

## Main results

* `MvPolynomial.natCast_le_height_of_smooth`: the heights of prime ideals of smooth algebras over
  polynomial rings.
* `WebsterWilliamson.HaveFreeValues.trdeg_range_add_le_natCard`: the codimension, on an open part of
  affine space.
* `WebsterWilliamson.exists_mem_le_trdeg_range`: the generic point of an irreducible subspace.
-/

open MvPolynomial PrimeSpectrum

/-- A prime ideal of a smooth algebra over a polynomial ring that contains the variables has at
least their number as its height. -/
theorem MvPolynomial.natCast_le_height_of_smooth {k A : Type*} [Field k] [CommRing A] {r : ℕ}
    [Algebra (MvPolynomial (Fin r) k) A] [Algebra.Smooth (MvPolynomial (Fin r) k) A]
    [IsNoetherianRing A] {P : Ideal A} [P.IsPrime]
    (hP : ∀ i, algebraMap (MvPolynomial (Fin r) k) A (X i) ∈ P) : r ≤ P.height := by
  let p := P.under (MvPolynomial (Fin r) k)
  have h₁ := Algebra.FiniteType.height_add_ringKrullDim_quotient k p
  have h₂ : ringKrullDim (MvPolynomial (Fin r) k ⧸ p) ≤ 0 := by
    rw [← ringKrullDim_eq_zero_of_field k]
    refine ringKrullDim_le_of_surjective (algebraMap k (MvPolynomial (Fin r) k ⧸ p)) fun x ↦ ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨constantCoeff f, ?_⟩
    induction f using MvPolynomial.induction_on with
    | C a => simp; rfl
    | add f g hf hg => simp [map_add, hf, hg]
    | mul_X f i _ =>
      have : Ideal.Quotient.mk p (X i) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hP i)
      simp [this]
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
    zero_add] at h₁
  have h₃ : (r : ℕ∞) ≤ p.height := by
    have := h₁.symm.trans_le (add_le_add_right h₂ _)
    rw [add_zero, Nat.card_fin] at this
    exact_mod_cast this
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p P]
  exact h₃.trans le_self_add

namespace WebsterWilliamson

open QuotientStack FurtherNotions.WebsterWilliamson

section

variable {k : Type} [Field k] {T : QuotientStack k}

/-- Functions with free values make the ring that represents an open subspace smooth over a
polynomial ring. -/
theorem HaveFreeValues.formallySmooth {V : OpenPart T} {r : ℕ} {c : Fin r → SemiInvariant T}
    (h : HaveFreeValues V ∅ c) {A : Type} [CommRing A] [Algebra k A] {x : T.Points A}
    (hxV : x ∈ V.1 A) (hx : ∀ (B : Type) [CommRing B] [Algebra k B], ∀ y ∈ V.1 B,
      ∃! f : A →ₐ[k] B, mapPoint f x = y) [Algebra (MvPolynomial (Fin r) k) A]
    [IsScalarTower k (MvPolynomial (Fin r) k) A]
    (hc : ∀ i, algebraMap (MvPolynomial (Fin r) k) A (X i) = (c i).value x) :
    Algebra.FormallySmooth (MvPolynomial (Fin r) k) A := by
  let R := MvPolynomial (Fin r) k
  refine .of_comp_surjective fun B _ _ I hI g ↦ ?_
  let _ : Algebra k B := Algebra.compHom B (algebraMap k R)
  have : IsScalarTower k R B := .of_algebraMap_eq fun _ ↦ rfl
  let g₀ : A →ₐ[k] B ⧸ I := g.restrictScalars k
  obtain ⟨y, hy, -, hyc⟩ := h hI (mapPoint g₀ x) (OpenPart.map g₀ hxV) (by simp)
    (fun i ↦ algebraMap R B (X i)) fun i ↦ by
      rw [← (c i).map_value, ← hc]
      exact (g.commutes (X i)).symm
  obtain ⟨f, rfl, -⟩ := hx B y (OpenPart.of_quotient ⟨2, hI⟩ (hy ▸ OpenPart.map g₀ hxV))
  have h₁ : f.comp (IsScalarTower.toAlgHom k R A) = IsScalarTower.toAlgHom k R B :=
    MvPolynomial.algHom_ext fun i ↦
      (congrArg f (hc i)).trans (((c i).map_value f x).trans (hyc i))
  have h₂ : (Ideal.Quotient.mkₐ k I).comp f = g₀ :=
    (hx _ _ (OpenPart.map g₀ hxV)).unique ((mapPoint_comp _ _ _).trans hy) rfl
  exact ⟨{ f with commutes' := fun a ↦ congr($h₁ a) }, AlgHom.ext fun a ↦ congr($h₂ a)⟩

/-- The codimension of the common zeros of functions with free values is at least the number of the
functions. -/
theorem HaveFreeValues.trdeg_range_add_le {V : OpenPart T} {r : ℕ} {c : Fin r → SemiInvariant T}
    (h : HaveFreeValues V ∅ c) {A : Type} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] {x : T.Points A} (hxV : x ∈ V.1 A)
    (hx : ∀ (B : Type) [CommRing B] [Algebra k B], ∀ y ∈ V.1 B, ∃! f : A →ₐ[k] B, mapPoint f x = y)
    {L : Type} [Field L] [Algebra k L] (f : A →ₐ[k] L)
    (hc : ∀ i, (c i).value (mapPoint f x) = 0) :
    Algebra.trdeg k f.range + r ≤ Algebra.trdeg k A := by
  let φ : MvPolynomial (Fin r) k →ₐ[k] A := aeval fun i ↦ (c i).value x
  let _ : Algebra (MvPolynomial (Fin r) k) A := φ.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin r) k) A :=
    .of_algebraMap_eq fun a ↦ (φ.commutes a).symm
  have h₁ (i) : algebraMap (MvPolynomial (Fin r) k) A (X i) = (c i).value x := aeval_X _ i
  have := h.formallySmooth hxV hx h₁
  have := Algebra.FiniteType.of_restrictScalars_finiteType k (MvPolynomial (Fin r) k) A
  have : Algebra.FinitePresentation (MvPolynomial (Fin r) k) A := .of_finiteType.1 ‹_›
  have : Algebra.Smooth (MvPolynomial (Fin r) k) A := { }
  have := Algebra.FiniteType.isNoetherianRing k A
  have := RingHom.ker_isPrime f.toRingHom
  have h₂ := natCast_le_height_of_smooth (k := k) (r := r) (P := RingHom.ker f.toRingHom) fun i ↦
    (congrArg f (h₁ i)).trans (((c i).map_value f x).trans (hc i))
  have h₃ := Algebra.FiniteType.height_add_ringKrullDim_quotient k (RingHom.ker f.toRingHom)
  have : Algebra.FiniteType k f.range := .of_surjective _ f.rangeRestrict_surjective
  obtain ⟨m, h₄, h₅⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := f.range)
  obtain ⟨n, h₆, h₇⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := A)
  have h₅' : ringKrullDim (A ⧸ RingHom.ker f.toRingHom) = m :=
    (ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerEquivRange f).toRingEquiv).trans h₅
  rw [h₅', h₇] at h₃
  rw [h₄, h₆]
  have h₈ := (add_le_add_left (WithBot.coe_le_coe.2 h₂) (m : WithBot ℕ∞)).trans_eq h₃
  have h₉ : r + m ≤ n := by exact_mod_cast h₈
  exact_mod_cast (add_comm m r).trans_le h₉

/-- On an open part of affine space, the codimension of the common zeros of functions with free
values is at least the number of the functions. -/
theorem HaveFreeValues.trdeg_range_add_le_natCard {σ : Type} [Finite σ] {D : MvPolynomial σ k}
    {x : T.Points (Localization.Away D)} (hx : ∀ (B : Type) [CommRing B] [Algebra k B]
      (y : T.Points B), ∃! f : Localization.Away D →ₐ[k] B, mapPoint f x = y) {s : SemiInvariant T}
    {r : ℕ} {c : Fin r → SemiInvariant T} (h : HaveFreeValues s.openPart ∅ c) {L : Type} [Field L]
    [Algebra k L] (f : Localization.Away D →ₐ[k] L) (hf : mapPoint f x ∈ s.openPart.1 L)
    (hc : ∀ i, (c i).value (mapPoint f x) = 0) :
    Algebra.trdeg k f.range + r ≤ Nat.card σ := by
  let B := Localization.Away D
  let A := Localization.Away (s.value x)
  let ι : B →ₐ[k] A := IsScalarTower.toAlgHom k B A
  have hf' : IsUnit (f (s.value x)) := (s.map_value f x).symm ▸ hf
  obtain ⟨f', hf', -⟩ := existsUnique_comp_away _ f hf'
  have hD := powers_le_nonZeroDivisors_of_noZeroDivisors (x := D) fun h ↦
    not_isUnit_zero (M₀ := L) <| by
      simpa [h] using (IsLocalization.Away.algebraMap_isUnit (S := B) D).map f
  have : IsDomain B := IsLocalization.isDomain_localization hD
  have hs := powers_le_nonZeroDivisors_of_noZeroDivisors (x := s.value x) fun h ↦
    not_isUnit_zero (M₀ := L) <| by
      simpa [h] using (IsLocalization.Away.algebraMap_isUnit (S := A) (s.value x)).map f'
  have : IsDomain A := IsLocalization.isDomain_localization hs
  have h₁ : Algebra.trdeg k A ≤ Nat.card σ := by
    have := IsLocalization.isAlgebraic (S := B) (.powers D)
    have := IsLocalization.isAlgebraic (S := A) (.powers (s.value x))
    have := (faithfulSMul_iff_algebraMap_injective _ _).2 (IsLocalization.injective B hD)
    have := (faithfulSMul_iff_algebraMap_injective _ _).2 (IsLocalization.injective A hs)
    rw [← trdeg_add_eq k B (A := A), ← trdeg_add_eq k (MvPolynomial σ k) (A := B),
      trdeg_eq_zero (R := B), trdeg_eq_zero (R := MvPolynomial σ k), add_zero, add_zero,
      MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id]
    exact Nat.cast_card.ge
  refine (add_le_add_left ?_ _).trans ((h.trdeg_range_add_le (A := A) (x := mapPoint ι x) ?_ ?_ f'
    fun i ↦ ?_).trans h₁)
  · refine trdeg_le_of_injective (Subalgebra.inclusion ?_) (Subalgebra.inclusion_injective _)
    rintro _ ⟨a, rfl⟩
    exact ⟨ι a, congr($hf' a)⟩
  · exact (awayPoint s x).2
  · intro C _ _ y hy
    obtain ⟨g, rfl, hg⟩ := hx C y
    obtain ⟨g', hg', hg''⟩ := existsUnique_comp_away (s.value x) g ((s.map_value g x).symm ▸ hy)
    exact ⟨g', (mapPoint_comp _ _ _).symm.trans (congrArg (mapPoint · x) hg'), fun u hu ↦
      hg'' u (hg _ ((mapPoint_comp _ _ _).trans hu))⟩
  · exact (congrArg (c i).value ((mapPoint_comp _ _ _).symm.trans
      (congrArg (mapPoint · x) hf'))).trans (hc i)

end

variable {k : Type} [Field k] {T : QuotientStack k}
  [∀ (A : Type) [CommRing A] [Algebra k A], Subsingleton (T.Group A)] {A : Type} [CommRing A]
  [Algebra k A] {x : T.Points A} (hx : ∀ (B : Type) [CommRing B] [Algebra k B] (y : T.Points B),
    ∃! f : A →ₐ[k] B, mapPoint f x = y) {U : OpenPart T}

include hx

/-- The ideal of an irreducible closed subspace is prime up to its radical. -/
theorem isPrime_radical_of_isIrreducibleComplement (hU : Adic.IsIrreducibleComplement U)
    {I : Ideal A} (hI : ∀ (B : Type) [CommRing B] [Algebra k B] (f : A →ₐ[k] B),
      mapPoint f x ∈ U.1 B ↔ I.map f = ⊤) : I.radical.IsPrime := by
  refine ⟨fun h ↦ hU.1 (top_le_iff.1 fun B _ _ y _ ↦ ?_), fun {a b} hab ↦ ?_⟩
  · obtain ⟨f, rfl, -⟩ := hx B y
    rw [hI, Ideal.radical_eq_top.1 h, Ideal.map_top]
  · have key {a : A} (ha : (coordinateFunction hx a).openPart.1 ≤ U.1) :
        a ∈ I.radical := by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      intro P hP
      have := hP.2
      by_contra h
      obtain ⟨L, _, _, f, rfl⟩ := exists_ker_eq k P
      have h₁ : mapPoint f x ∈ (coordinateFunction hx a).openPart.1 L := by
        change IsUnit _
        rw [value_coordinateFunction]
        exact isUnit_iff_ne_zero.2 h
      exact (map_eq_top_iff_not_le_ker f.toRingHom I).1 ((hI L f).1 (ha _ _ _ h₁)) hP.1
    refine (hU.2 (coordinateFunction hx a).openPart (coordinateFunction hx b).openPart
      fun B _ _ y hy ↦ ?_).imp key key
    obtain ⟨f, rfl, -⟩ := hx B y
    have h₁ : IsUnit (f a) := value_coordinateFunction hx f a ▸ hy.1
    have h₂ : IsUnit (f b) := value_coordinateFunction hx f b ▸ hy.2
    obtain ⟨n, hn⟩ := hab
    exact (hI B f).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem f hn)
      (by simpa using (h₁.mul h₂).pow n))

/-- An irreducible closed subspace has a generic point: it is in every open subspace that meets the
closed one, and the transcendence degree of the values of the functions is the dimension. -/
theorem exists_mem_le_trdeg_range [Algebra.FiniteType k A] (hU : Adic.IsIrreducibleComplement U)
    {d : ℕ} (hd : Adic.IsComplementDim U d) {V : OpenPart T} (hV : ¬ V.1 ≤ U.1) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (f : A →ₐ[k] L), mapPoint f x ∈ V.1 L ∧
      mapPoint f x ∉ U.1 L ∧ d ≤ Algebra.trdeg k f.range := by
  obtain ⟨I, hI⟩ := U.2 A x
  obtain ⟨I', hI'⟩ := V.2 A x
  have := isPrime_radical_of_isIrreducibleComplement hx hU hI
  obtain ⟨L, _, _, f, hf⟩ := exists_ker_eq k I.radical
  refine ⟨L, _, _, f, (hI' L f).2 ((map_eq_top_iff_not_le_ker f.toRingHom I').2 fun h ↦ hV ?_),
    fun h ↦ (map_eq_top_iff_not_le_ker f.toRingHom I).1 ((hI L f).1 h)
      (Ideal.le_radical.trans_eq hf.symm), ?_⟩
  · refine fun B _ _ y hy ↦ OpenPart.mem_of_forall_field fun L' _ _ g ↦ ?_
    obtain ⟨g', hg', -⟩ := hx L' (mapPoint g y)
    have hV' := hg' ▸ OpenPart.map g hy
    rw [← hg', hI, ← not_not (a := Ideal.map g' I = ⊤)]
    refine fun h' ↦ (map_eq_top_iff_not_le_ker g'.toRingHom I').1 ((hI' L' g').1 hV') ?_
    have := RingHom.ker_isPrime g'.toRingHom
    exact (h.trans_eq hf).trans ((Ideal.IsPrime.radical_le_iff this).2
      (not_not.1 fun h'' ↦ h' ((map_eq_top_iff_not_le_ker g'.toRingHom I).2 h'')))
  · have h₁ := (isComplementDim_iff hx hI).1 hd
    have : Algebra.FiniteType k f.range := .of_surjective _ f.rangeRestrict_surjective
    obtain ⟨n, h₂, h₃⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k
      (A := f.range)
    have h₄ : ringKrullDim (A ⧸ I.radical) = n := by
      rw [← hf]
      exact (ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerEquivRange f).toRingEquiv).trans h₃
    rw [← zeroLocus_radical, topologicalKrullDim_zeroLocus, h₄] at h₁
    rw [h₂]
    exact_mod_cast h₁.ge

end WebsterWilliamson
