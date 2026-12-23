import Canon.Lemmas.LanglandsStatement.PerverseCrystal.LocalCohomology.Koszul
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Koszul algebras of powers of variables are flat

Let `B` be a polynomial algebra over `A` in `r` variables, on homology, both algebras having
homology in degree zero only.  Then the Koszul algebra of the `N`th powers of the variables is flat
over `A`, its homology being free with the monomials of exponents below `N` as basis.  If `A` is
reduced it is flat by all maps that agree with the given one up to nilpotent elements.

## Main results

* `MvPolynomial.flat_quotient_X_pow`: quotients of polynomial rings by powers of the variables.
* `CommDGAlgCat.isFlatMap_koszulStage`: the given map.
* `CommDGAlgCat.isFlatMap_of_isNilpotent_sub`: maps that agree with it up to nilpotents.
-/

universe u

open CategoryTheory Opposite

/-- An endomorphism of a ring that fixes generators of a nilpotent ideal and is the identity modulo
it is bijective. -/
theorem RingHom.bijective_of_forall_sub_mem_span {R : Type*} [CommRing R] (θ : R →+* R) {s : Set R}
    (hs : ∀ t ∈ s, θ t = t) (h : ∀ r, θ r - r ∈ Ideal.span s) (hn : IsNilpotent (Ideal.span s)) :
    Function.Bijective θ := by
  let I := Ideal.span s
  let ν : Module.End ℤ R := θ.toAddMonoidHom.toIntLinearMap - 1
  have hI : ∀ b ∈ I, ν b ∈ I ^ 2 := fun b hb => by
    induction hb using Submodule.span_induction with
    | mem t ht => simp [ν, hs t ht]
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c b hb h' =>
      have e : ν (c • b) = θ c * ν b + (θ c - c) * b := by simp [ν]; ring
      rw [e, pow_two]
      exact add_mem (Ideal.mul_mem_left _ _ (pow_two I ▸ h')) (Ideal.mul_mem_mul (h c) hb)
  have key (k : ℕ) : ∀ a ∈ I ^ k, ν a ∈ I ^ (k + 1) := by
    induction k with
    | zero => exact fun a _ => by rw [zero_add, pow_one]; exact h a
    | succ k ih =>
      intro a ha
      rw [pow_succ] at ha
      induction ha using Submodule.mul_induction_on' with
      | mem_mul_mem a ha b hb =>
        have hθ : θ a ∈ I ^ k := by
          have := add_mem (Ideal.pow_le_pow_right k.le_succ (ih a ha)) ha
          simpa [ν] using this
        have e : ν (a * b) = θ a * ν b + ν a * b := by simp [ν]; ring
        rw [e]
        refine add_mem ?_ ?_
        · rw [show k + 1 + 1 = k + 2 from rfl, pow_add]
          exact Ideal.mul_mem_mul hθ (hI b hb)
        · rw [pow_succ]
          exact Ideal.mul_mem_mul (ih a ha) hb
      | add a _ b _ ha hb => rw [map_add]; exact add_mem ha hb
  have hν (k : ℕ) (a : R) : (ν ^ k) a ∈ I ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' ν, Module.End.mul_apply]
      exact key k _ ih
  obtain ⟨K, hK⟩ := hn
  have hu : IsUnit (1 + ν) := IsNilpotent.isUnit_one_add ⟨K, LinearMap.ext fun a => by
    have := hν K a
    rwa [show I ^ K = 0 from hK] at this⟩
  have := (Module.End.isUnit_iff _).1 hu
  rwa [show (1 + ν : Module.End ℤ R) = θ.toAddMonoidHom.toIntLinearMap from
    add_sub_cancel _ _] at this

namespace MvPolynomial

variable {σ R : Type*} [CommRing R] (N : ℕ)

/-- Polynomials in the ideal of the `N`th powers of some variables. -/
theorem mem_span_X_pow_image_iff (s : Set σ) (p : MvPolynomial σ R) :
    p ∈ Ideal.span ((fun i => X i ^ N) '' s) ↔ ∀ m ∈ p.support, ∃ i ∈ s, N ≤ m i := by
  have h : ((fun i => X i ^ N : σ → MvPolynomial σ R) '' s) =
      (fun m => monomial m 1) '' ((fun i => Finsupp.single i N) '' s) := by
    rw [Set.image_image]
    simp [X_pow_eq_monomial]
  rw [h, mem_ideal_span_monomial_image]
  simp

/-- Polynomials are sums of ones with monomials in a set and outside. -/
theorem isCompl_restrictSupport (s : Set (σ →₀ ℕ)) :
    IsCompl (restrictSupport R s) (restrictSupport R sᶜ) := by
  refine ⟨Submodule.disjoint_def.2 fun p hp hp' => ?_,
    codisjoint_iff.2 (eq_top_iff.2 fun p _ => ?_)⟩
  · rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    exact fun m hm => hp' hm (hp hm)
  · rw [p.as_sum]
    refine Submodule.sum_mem _ fun m _ => ?_
    by_cases hm : m ∈ s
    · exact Submodule.mem_sup_left (by simp [hm])
    · exact Submodule.mem_sup_right (by simp [hm])

variable (σ R) in
/-- The quotient of a polynomial ring by the `N`th powers of the variables is flat. -/
theorem flat_quotient_X_pow : Module.Flat R
    (MvPolynomial σ R ⧸ Ideal.span (Set.range fun i => X i ^ N : Set (MvPolynomial σ R))) := by
  let I := Ideal.span (Set.range fun i => X i ^ N : Set (MvPolynomial σ R))
  let s : Set (σ →₀ ℕ) := {m | ∃ i, N ≤ m i}
  have hI : I.restrictScalars R = restrictSupport R s := by
    ext p
    rw [Submodule.restrictScalars_mem, mem_restrictSupport_iff]
    change p ∈ Ideal.span _ ↔ _
    rw [← Set.image_univ, mem_span_X_pow_image_iff]
    simp [s, Set.subset_def]
  have := Module.Free.of_basis (basisRestrictSupport R (σ := σ) sᶜ)
  exact Module.Flat.of_linearEquiv ((Submodule.Quotient.restrictScalarsEquiv R I).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hI ≪≫ₗ
      Submodule.quotientEquivOfIsCompl _ _ (isCompl_restrictSupport s))

/-- A quotient of a polynomial ring by the `N`th powers of the variables is flat. -/
theorem flat_of_ker_eq {S : Type*} [CommRing S] {q : MvPolynomial σ R →+* S}
    (hq : Function.Surjective q)
    (hker : RingHom.ker q = Ideal.span (Set.range fun i => X i ^ N)) : (q.comp C).Flat := by
  have h : q.comp C = (RingHom.quotientKerEquivOfSurjective hq).toRingHom.comp
      (algebraMap R (MvPolynomial σ R ⧸ RingHom.ker q)) := RingHom.ext fun r => rfl
  rw [h]
  refine RingHom.Flat.comp (RingHom.flat_algebraMap_iff.2 ?_)
    (RingHom.Flat.of_bijective (RingHom.quotientKerEquivOfSurjective hq).bijective)
  rw [hker]
  exact flat_quotient_X_pow σ R N

variable {S : Type*} [CommRing S] {q : MvPolynomial σ R →+* S} (hq : Function.Surjective q)
  (hker : RingHom.ker q = Ideal.span (Set.range fun i => X i ^ N))

include hq hker

/-- A quotient of a polynomial ring by the `N`th powers of the variables is flat by all maps that
are the given one modulo the variables. -/
theorem flat_of_sub_mem_span [Finite σ] {g : R →+* S}
    (hg : ∀ a, g a - q (C a) ∈ Ideal.span (Set.range fun i => q (X i))) : g.Flat := by
  have hX (i : σ) : q (X i) ^ N = 0 := by
    rw [← map_pow]
    exact (RingHom.mem_ker (f := q)).1 (hker ▸ Ideal.subset_span ⟨i, rfl⟩)
  let q' : MvPolynomial σ R →+* S := eval₂Hom g fun i => q (X i)
  have hle : RingHom.ker q ≤ RingHom.ker q' := by
    rw [hker, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact (RingHom.mem_ker (f := q')).2 (by simp [q', hX])
  let θ : S →+* S := q.liftOfSurjective hq ⟨q', hle⟩
  have hθ (p) : θ (q p) = q' p := RingHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have hbij : Function.Bijective θ := by
    refine θ.bijective_of_forall_sub_mem_span (s := Set.range fun i => q (X i)) ?_ (fun r => ?_) ?_
    · rintro _ ⟨i, rfl⟩
      simp [hθ, q']
    · obtain ⟨p, rfl⟩ := hq r
      rw [hθ]
      induction p using induction_on with
      | C a => simpa [q'] using hg a
      | add p p' hp hp' =>
        rw [map_add, map_add, add_sub_add_comm]
        exact add_mem hp hp'
      | mul_X p i hp =>
        have e : q' (p * X i) - q (p * X i) = (q' p - q p) * q (X i) := by simp [q']; ring
        rw [e]
        exact Ideal.mul_mem_right _ _ hp
    · refine (Ideal.FG.isNilpotent_iff_le_nilradical
        ⟨(Set.finite_range fun i => q (X i)).toFinset, by simp⟩).2 (Ideal.span_le.2 ?_)
      rintro _ ⟨i, rfl⟩
      exact ⟨N, hX i⟩
  have h : g = θ.comp (q.comp C) := RingHom.ext fun a => by simp [hθ, q']
  rw [h]
  exact (flat_of_ker_eq N hq hker).comp (RingHom.Flat.of_bijective hbij)

/-- Nilpotent elements of a quotient of a polynomial ring over a reduced ring by powers of the
variables are combinations of the variables. -/
theorem mem_span_of_isNilpotent [IsReduced R] {r : S} (hr : IsNilpotent r) :
    r ∈ Ideal.span (Set.range fun i => q (X i)) := by
  cases subsingleton_or_nontrivial S
  · exact (Subsingleton.elim 0 r) ▸ zero_mem _
  obtain ⟨p, rfl⟩ := hq r
  obtain ⟨K, hK⟩ := hr
  have hle : RingHom.ker q ≤ RingHom.ker (constantCoeff (σ := σ) (R := R)) := by
    rw [hker, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hN : N ≠ 0 := by
      rintro rfl
      have : q (X i ^ 0) = 0 := (RingHom.mem_ker (f := q)).1 (hker ▸ Ideal.subset_span ⟨i, rfl⟩)
      simp at this
    exact (RingHom.mem_ker (f := constantCoeff)).2 (by simp [hN])
  have h₀ : constantCoeff p = 0 := by
    have : p ^ K ∈ RingHom.ker q := (RingHom.mem_ker (f := q)).2 (by rw [map_pow, hK])
    have := (RingHom.mem_ker (f := constantCoeff)).1 (hle this)
    rw [map_pow] at this
    exact eq_zero_of_pow_eq_zero this
  have h : p ∈ idealOfVars σ R := by
    rw [← pow_one (idealOfVars σ R), mem_pow_idealOfVars_iff]
    refine fun x hx => Nat.one_le_iff_ne_zero.2 fun h => mem_support_iff.1 hx ?_
    rwa [(Finsupp.degree_eq_zero_iff x).1 h]
  have := Ideal.mem_map_of_mem q h
  rwa [Ideal.map_span, ← Set.range_comp] at this

end MvPolynomial

namespace CommDGAlgCat

open DerivedGeometry MvPolynomial

variable {k : Type u} [CommRing k] {A B C : CommDGAlgCat.{u} k} {φ : A ⟶ B} {r : ℕ}
  {f : Fin r → zeroCycles B}

/-- The kernel on `H₀` of a quotient on homology. -/
theorem IsHomologyQuotient.ker_zeroHomologyMap {g : B ⟶ C} {s : Set (zeroCycles B)}
    (hg : IsHomologyQuotient g (Ideal.span s)) :
    RingHom.ker (zeroHomologyMap g) = Ideal.span (toZeroHomology B '' s) := by
  ext c
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine Iff.trans ?_ ((hg.mem_boundaries_iff 0 z.1 z.2).trans
    ((mem_relationCycles_zero_iff _ z).trans (toZeroHomology_mem_span_iff s z).symm))
  refine (Ideal.Quotient.eq_zero_iff_mem (I := zeroBoundaries C)).trans ?_
  exact ⟨fun ⟨y, hy, e⟩ => ⟨y, by simpa using hy, e⟩, fun ⟨y, hy, e⟩ => ⟨y, by simpa using hy, e⟩⟩

/-- A quotient on homology is onto on `H₀`. -/
theorem IsHomologyQuotient.surjective_zeroHomologyMap {g : B ⟶ C} {I : Ideal (zeroCycles B)}
    (hg : IsHomologyQuotient g I) : Function.Surjective (zeroHomologyMap g) := fun c => by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨z, hz, y, hy, e⟩ := hg.surjective 0 x.1 x.2
  exact ⟨toZeroHomology B ⟨z, hz⟩, ((Ideal.Quotient.eq (I := zeroBoundaries C)).2
    ⟨y, by simpa using hy, e⟩).symm⟩

variable (hA : ∀ q ≠ 0, Subsingleton (A.homologyModule q))
  (hB : ∀ q ≠ 0, Subsingleton (B.homologyModule q))
  (hf : Function.Bijective (eval₂Hom (zeroHomologyMap φ).toRingHom fun i => toZeroHomology B (f i)))
  (N : ℕ)

include hf in
/-- The ideals generated by powers of the variables. -/
theorem mem_span_pow_image_iff (s : Set (Fin r)) (p : MvPolynomial (Fin r) A.zeroHomology) :
    eval₂Hom (zeroHomologyMap φ).toRingHom (fun i => toZeroHomology B (f i)) p ∈
        Ideal.span ((toZeroHomology B ∘ fun i => f i ^ N) '' s) ↔
      ∀ m ∈ p.support, ∃ i ∈ s, N ≤ m i := by
  rw [← mem_span_X_pow_image_iff]
  let e := RingEquiv.ofBijective _ hf
  have h : (toZeroHomology B ∘ fun i => f i ^ N) '' s = e '' ((fun i => X i ^ N) '' s) := by
    rw [Set.image_image]
    refine Set.image_congr fun i _ => ?_
    exact (map_pow (toZeroHomology B) (f i) N).trans
      ((congrArg (· ^ N) (eval₂Hom_X' _ _ i).symm).trans (map_pow e (X i) N).symm)
  rw [h, ← Ideal.map_span]
  exact Ideal.apply_mem_of_equiv_iff

include hf in
/-- The homology of a quotient by powers of the variables. -/
theorem IsHomologyQuotient.ker_eval₂Hom {g : B ⟶ C}
    (hg : IsHomologyQuotient g (Ideal.span (Set.range fun i => f i ^ N))) :
    RingHom.ker ((zeroHomologyMap g).toRingHom.comp
      (eval₂Hom (zeroHomologyMap φ).toRingHom fun i => toZeroHomology B (f i))) =
        Ideal.span (Set.range fun i => X i ^ N) := by
  ext p
  rw [← Set.image_univ, mem_span_X_pow_image_iff, ← mem_span_pow_image_iff hf, Set.image_univ,
    Set.range_comp, ← hg.ker_zeroHomologyMap]
  rfl

/-- A map of algebras without higher homology is flat if it is so on `H₀`. -/
theorem isFlatMap_of_flat {ψ : A ⟶ C} (h : (zeroHomologyMap ψ).toRingHom.Flat)
    (hA : ∀ q ≠ 0, Subsingleton (A.homologyModule q))
    (hC : ∀ q ≠ 0, Subsingleton (C.homologyModule q)) : IsFlatMap ψ := by
  refine isFlatMap_of_subsingleton _ ?_ hA hC
  have e : homologyZeroMap ψ = ((zeroClassEquiv C).toRingHom.comp
      (zeroHomologyMap ψ).toRingHom).comp (zeroClassEquiv A).symm.toRingHom :=
    RingHom.ext fun x => by
      obtain ⟨x, rfl⟩ := (zeroClassEquiv A).surjective x
      exact (zeroClassEquiv_zeroHomologyMap ψ x).symm.trans
        (congrArg (fun y => zeroClassEquiv C (zeroHomologyMap ψ y))
          ((zeroClassEquiv A).symm_apply_apply x).symm)
  rw [e]
  exact RingHom.Flat.respectsIso.2 _ (zeroClassEquiv A).symm
    (RingHom.Flat.respectsIso.1 _ (zeroClassEquiv C) h)

include hA hB hf in
/-- The quotient of the homology of a polynomial algebra by powers of the variables is flat. -/
theorem IsHomologyQuotient.isFlatMap_comp {g : B ⟶ C}
    (hg : IsHomologyQuotient g (Ideal.span (Set.range fun i => f i ^ N))) : IsFlatMap (φ ≫ g) := by
  refine isFlatMap_of_flat ?_ hA fun n hn =>
    have := hB n hn
    hg.subsingleton_homologyModule n
  have h := flat_of_ker_eq N (hg.surjective_zeroHomologyMap.comp hf.2) (hg.ker_eval₂Hom hf N)
  refine (congrArg RingHom.Flat (RingHom.ext fun a => ?_)).mpr h
  obtain ⟨z, rfl⟩ : ∃ z, toZeroHomology A z = a := Ideal.Quotient.mk_surjective a
  exact (congrArg (zeroHomologyMap g) (eval₂Hom_C (zeroHomologyMap φ).toRingHom
    (fun i => toZeroHomology B (f i)) (toZeroHomology A z))).symm

include hA hB hf in
/-- Over a reduced algebra the quotient is flat by all maps that are the given one up to nilpotent
elements. -/
theorem IsHomologyQuotient.isFlatMap_of_isNilpotent_sub [IsReduced A.zeroHomology] {g : B ⟶ C}
    (hg : IsHomologyQuotient g (Ideal.span (Set.range fun i => f i ^ N))) {ψ : A ⟶ C}
    (hψ : ∀ a, IsNilpotent (zeroHomologyMap ψ a - zeroHomologyMap g (zeroHomologyMap φ a))) :
    IsFlatMap ψ := by
  let q := (zeroHomologyMap g).toRingHom.comp
    (eval₂Hom (zeroHomologyMap φ).toRingHom fun i => toZeroHomology B (f i))
  have hq : Function.Surjective q := hg.surjective_zeroHomologyMap.comp hf.2
  have hker := hg.ker_eval₂Hom hf N
  refine isFlatMap_of_flat (flat_of_sub_mem_span N hq hker fun a =>
    mem_span_of_isNilpotent N hq hker ?_) hA fun n hn =>
      have := hB n hn
      hg.subsingleton_homologyModule n
  have : q (MvPolynomial.C a) = zeroHomologyMap g (zeroHomologyMap φ a) :=
    congrArg (zeroHomologyMap g) (eval₂Hom_C _ _ a)
  rw [this]
  exact hψ a

variable [Algebra ℚ k]

include hB hf in
/-- The Koszul algebra of powers of variables computes the quotient by them. -/
theorem isHomologyQuotient_koszulStage : ∀ {l : List (Fin r)}, l.Nodup →
    IsHomologyQuotient (A := B) ((koszulStage (l.map f)).base.app (op N))
      (Ideal.span ((fun i => f i ^ N) '' {i | i ∈ l}))
  | [], _ => by
    have h : Ideal.span ((fun i => f i ^ N) '' {i | i ∈ ([] : List (Fin r))}) = ⊥ := by simp
    exact (congrArg (IsHomologyQuotient (𝟙 B)) h).mpr isHomologyQuotient_id
  | j :: l, h => by
    have hl := List.nodup_cons.1 h
    have hspan : Ideal.span ((fun i => f i ^ N) '' {i | i ∈ j :: l}) =
        Ideal.span ((fun i => f i ^ N) '' {i | i ∈ l}) ⊔ Ideal.span {f j ^ N} := by
      rw [← Ideal.span_union]
      refine congrArg Ideal.span (Set.ext fun x => ?_)
      simp [eq_comm]
    refine (congrArg (IsHomologyQuotient _) hspan).mpr ?_
    have key := (isHomologyQuotient_koszulStage hl.2).adjoinOdd (f j ^ N) fun q z hz h => ?_
    · rw [map_pow] at key
      exact key
    · by_cases hq : q = 0
      · subst hq
        let z₀ : zeroCycles B := ⟨z, hz.1, hz.2⟩
        have h' := (mem_relationCycles_zero_iff _ (z₀ * f j ^ N)).1 h
        refine (mem_relationCycles_zero_iff _ z₀).2 ?_
        rw [← toZeroHomology_mem_span_iff] at h' ⊢
        rw [← Set.image_comp] at h' ⊢
        obtain ⟨p, hp⟩ := hf.2 (toZeroHomology B z₀)
        have e : toZeroHomology B (z₀ * f j ^ N) = eval₂Hom (zeroHomologyMap φ).toRingHom
            (fun i => toZeroHomology B (f i)) (X j ^ N * p) := by
          rw [map_mul, map_mul, map_pow, map_pow, eval₂Hom_X', hp, mul_comm]
        rw [e, mem_span_pow_image_iff hf] at h'
        rw [← hp, mem_span_pow_image_iff hf]
        intro m hm
        obtain ⟨i, hi, h⟩ := h' (Finsupp.single j N + m) (by
          rw [X_pow_eq_monomial]
          simpa using hm)
        have hij : i ≠ j := fun e => hl.1 (e ▸ hi)
        exact ⟨i, hi, by simpa [Finsupp.single_eq_of_ne hij] using h⟩
      · have := hB q hq
        exact boundaries_le_relationCycles _ q
          ((toHomologyModule_eq_zero_iff ⟨z, hz⟩).1 (Subsingleton.elim _ _))

include hB hf in
/-- The Koszul algebra of the powers of all variables. -/
theorem isHomologyQuotient_koszulStage_ofFn :
    IsHomologyQuotient (A := B) ((koszulStage (List.ofFn f)).base.app (op N))
      (Ideal.span (Set.range fun i => f i ^ N)) := by
  have h := isHomologyQuotient_koszulStage hB hf N (List.nodup_finRange r)
  rw [← List.ofFn_eq_map] at h
  simpa using h

include hA hB hf

/-- **The Koszul algebra of powers of variables is flat.** -/
theorem isFlatMap_koszulStage : IsFlatMap (φ ≫ (koszulStage (List.ofFn f)).base.app (op N)) :=
  (isHomologyQuotient_koszulStage_ofFn hB hf N).isFlatMap_comp hA hB hf N

/-- **Over a reduced algebra it is flat by all maps** that are the given one up to nilpotent
elements. -/
theorem isFlatMap_of_isNilpotent_sub [IsReduced A.zeroHomology]
    {ψ : A ⟶ (koszulStage (List.ofFn f)).tower.obj (op N)}
    (hψ : ∀ a, IsNilpotent (zeroHomologyMap ψ a -
      zeroHomologyMap (φ ≫ (koszulStage (List.ofFn f)).base.app (op N)) a)) : IsFlatMap ψ :=
  (isHomologyQuotient_koszulStage_ofFn hB hf N).isFlatMap_of_isNilpotent_sub hA hB hf N fun a => by
    have := hψ a
    rwa [zeroHomologyMap_comp] at this

end CommDGAlgCat
