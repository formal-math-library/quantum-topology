import Canon.Lemmas.GeometricCanonicalBasis.Comparison.Olivier
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.EtaleSections
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Weakly étale algebras lift along quotients

Let `R` be a quotient of a ring `A`. Every weakly étale `R`-algebra has a faithfully flat algebra
that is the extension of scalars of a weakly étale `A`-algebra. For this one passes to an algebra
`X` over which all étale covers split. Then the filtered colimit of the étale neighbourhoods of `X`
over `A` is a lift of `X`: the local rings of its reduction are strictly Henselian, so by Olivier's
theorem they agree with those of `X`.

## Main results

* `bijective_algebraMap_of_weaklyEtale`
* `exists_algEquiv_of_hasEtaleSections`
* `exists_weaklyEtale_lift`
-/

universe u

open CategoryTheory Limits StatementNotions StatementNotions.EtaleCohomology TensorProduct IsLocalRing

namespace ComparisonTheorems.GeometricCanonicalBasis

section

variable (C D X : Type u) [CommRing C] [CommRing D] [CommRing X] [Algebra C D] [Algebra D X]
  [HasEtaleSections C] [HasEtaleSections X] [IsLocalHom (algebraMap D X)] [Algebra.WeaklyEtale D X]

include C in
/-- Let `D` be a quotient of a ring over which all étale covers split and let `X` be a weakly étale
`D`-algebra of this kind. If `D → X` is a local homomorphism and the idempotents of `X` come from
`D`, then `D → X` is an isomorphism. -/
theorem bijective_algebraMap_of_weaklyEtale (hCD : Function.Surjective (algebraMap C D))
    (hX : ∀ x : X, IsIdempotentElem x → ∃ d : D, IsIdempotentElem d ∧ algebraMap D X d = x) :
    Function.Bijective (algebraMap D X) := by
  have hD {a b : D} (h : a + b = 1) : ∃ e : D, IsIdempotentElem e ∧ a ∣ e ∧ b ∣ 1 - e := by
    obtain ⟨c, rfl⟩ := hCD a
    obtain rfl : b = algebraMap C D (1 - c) := by rw [map_sub, map_one, ← h, add_sub_cancel_left]
    obtain ⟨e, he, h₁, h₂⟩ := exists_isIdempotentElem_dvd (add_sub_cancel c 1)
    exact ⟨algebraMap C D e, he.map _, map_dvd _ h₁, by simpa using map_dvd (algebraMap C D) h₂⟩
  have hone (d : D) (hd : IsIdempotentElem d) (h : algebraMap D X d = 0) : d = 0 := by
    have : IsUnit (1 - d) := (isUnit_map_iff (algebraMap D X) _).1 (by simp [h])
    exact this.mul_left_cancel (by rw [sub_mul, one_mul, hd.eq, sub_self, mul_zero])
  refine bijective_of_isLocalized_maximal (R := D) (fun P _ ↦ Localization.AtPrime P)
    (fun P _ ↦ Algebra.linearMap D (Localization.AtPrime P))
    (fun P _ ↦ Localization.AtPrime P ⊗[D] X)
    (fun P _ ↦ TensorProduct.mk D (Localization.AtPrime P) X 1) (Algebra.linearMap D X)
    fun P hP ↦ ?_
  let L := Localization.AtPrime P
  have hdvd (s : D) (hs : s ∉ P) : ∃ e : D, IsIdempotentElem e ∧ e ∉ P ∧ s ∣ e := by
    obtain ⟨t, b, hb, h⟩ := hP.exists_inv hs
    obtain ⟨e, he, h₁, h₂⟩ := hD h
    refine ⟨e, he, fun heP ↦ hP.ne_top ((Ideal.eq_top_iff_one _).2 ?_), (dvd_mul_left s t).trans h₁⟩
    rw [← add_sub_cancel e 1]
    exact add_mem heP (P.mem_of_dvd h₂ hb)
  have hL₁ (e : D) (he : IsIdempotentElem e) (heP : e ∉ P) : algebraMap D L e = 1 := by
    have : IsUnit (algebraMap D L e) := (IsLocalization.AtPrime.isUnit_to_map_iff L P e).2 heP
    exact this.mul_left_cancel (by rw [← map_mul, he.eq, mul_one])
  have hL : Function.Surjective (algebraMap D L) := fun l ↦ by
    obtain ⟨d, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl l
    obtain ⟨e, he, heP, u, rfl⟩ := hdvd s s.2
    refine ⟨d * u, (IsLocalization.mk'_eq_iff_eq_mul.2 ?_).symm⟩
    rw [← map_mul, mul_assoc, mul_comm u, map_mul, hL₁ _ he heP, mul_one]
  have : HasEtaleSections L :=
    hasEtaleSections_of_surjective L (f := (algebraMap D L).comp (algebraMap C D)) (hL.comp hCD)
  let T := L ⊗[D] X
  have hT (y : T) : ∃ x : X, (1 : L) ⊗ₜ[D] x = y := by
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, TensorProduct.tmul_zero _ _⟩
    | add y z hy hz =>
      obtain ⟨x, rfl⟩ := hy
      obtain ⟨x', rfl⟩ := hz
      exact ⟨x + x', TensorProduct.tmul_add _ _ _⟩
    | tmul l x =>
      obtain ⟨d, rfl⟩ := hL l
      exact ⟨d • x, by rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]⟩
  have hTe (e : D) (he : IsIdempotentElem e) (heP : e ∉ P) (x : X) :
      (1 : L) ⊗ₜ[D] (e • x) = 1 ⊗ₜ x := by
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, hL₁ e he heP, mul_one]
  have hT₀ (x : X) (hx : (1 : L) ⊗ₜ[D] x = 0) :
      ∃ e : D, IsIdempotentElem e ∧ e ∉ P ∧ e • x = 0 := by
    obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff P.primeCompl (TensorProduct.mk D L X 1)).1 hx
    obtain ⟨e, he, heP, u, rfl⟩ := hdvd s s.2
    exact ⟨_, he, heP, by rw [mul_comm, mul_smul]; exact (congrArg (u • ·) hs).trans (smul_zero _)⟩
  have : Nontrivial T := ⟨⟨0, 1, fun h ↦ by
    obtain ⟨e, he, heP, h⟩ := hT₀ 1 h.symm
    rw [Algebra.smul_def, mul_one] at h
    exact heP (hone e he h ▸ zero_mem P)⟩⟩
  have hunit (x : X) (d : D) (hd : IsIdempotentElem d) (hdP : d ∉ P) (h : x ∣ algebraMap D X d) :
      IsUnit ((1 : L) ⊗ₜ[D] x : T) := by
    obtain ⟨z, hz⟩ := h
    refine IsUnit.of_mul_eq_one ((1 : L) ⊗ₜ z) ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← hz, Algebra.algebraMap_eq_smul_one,
      hTe d hd hdP, Algebra.TensorProduct.one_def]
  have : IsLocalRing T := .of_isUnit_or_isUnit_one_sub_self fun y ↦ by
    obtain ⟨x, rfl⟩ := hT y
    obtain ⟨_, hε, h₁, h₂⟩ := exists_isIdempotentElem_dvd (add_sub_cancel x 1)
    obtain ⟨d, hd, rfl⟩ := hX _ hε
    by_cases hdP : d ∈ P
    · refine .inr ?_
      rw [Algebra.TensorProduct.one_def, ← TensorProduct.tmul_sub]
      refine hunit _ (1 - d) hd.one_sub (fun h ↦ hP.ne_top ((Ideal.eq_top_iff_one _).2 ?_)) ?_
      · rw [← add_sub_cancel d 1]
        exact add_mem hdP h
      · rwa [map_sub, map_one]
    · exact .inl (hunit x d hd hdP h₁)
  have hmap (d : D) : algebraMap L T (algebraMap D L d) = 1 ⊗ₜ algebraMap D X d := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
  have : IsLocalHom (algebraMap L T) := ⟨fun l hl ↦ by
    obtain ⟨d, rfl⟩ := hL l
    obtain ⟨y, hy⟩ := hl.exists_right_inv
    obtain ⟨x, rfl⟩ := hT y
    rw [hmap, Algebra.TensorProduct.tmul_mul_tmul, mul_one, Algebra.TensorProduct.one_def,
      ← sub_eq_zero, ← TensorProduct.tmul_sub] at hy
    obtain ⟨e, he, heP, h⟩ := hT₀ _ hy
    rw [Algebra.smul_def] at h
    have : IsUnit (d * e + (1 - e)) := (isUnit_map_iff (algebraMap D X) _).1 <|
      IsUnit.of_mul_eq_one (x * algebraMap D X e + (1 - algebraMap D X e)) (by
        have := congrArg (algebraMap D X) he.eq
        simp only [map_add, map_mul, map_sub, map_one] at this ⊢
        linear_combination h + (algebraMap D X d * x - algebraMap D X d - x + 1) * this)
    have := this.map (algebraMap D L)
    rwa [map_add, map_mul, map_sub, hL₁ e he heP, map_one, mul_one, sub_self, add_zero] at this⟩
  convert WeaklyEtale.bijective_algebraMap L T
  ext l
  obtain ⟨d, rfl⟩ := hL l
  refine (IsLocalizedModule.map_apply P.primeCompl (Algebra.linearMap D L) _ _ d).trans ?_
  exact (hmap d).symm

end

section

variable {A R X : Type u} [CommRing A] [CommRing R] [CommRing X] [Algebra A R] [Algebra A X]
  [Algebra R X] [IsScalarTower A R X]

/-- The idempotents of an algebra lift to its étale neighbourhoods. -/
theorem exists_isIdempotentElem_germs {x : X} (hx : IsIdempotentElem x) :
    ∃ c : germs (.of A X), IsIdempotentElem c ∧ germs.eval (.of A X) c = x := by
  have := etale_prod A A A
  let φ : A × A →ₐ[A] X := AlgHom.ofLinearMap
    ((LinearMap.toSpanSingleton A X x).coprod (LinearMap.toSpanSingleton A X (1 - x)))
    (by simp) fun a b ↦ by
      have := hx.eq
      simp only [LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, Algebra.smul_def,
        Prod.fst_mul, Prod.snd_mul, map_mul]
      linear_combination (-(algebraMap A X a.1 - algebraMap A X a.2) *
        (algebraMap A X b.1 - algebraMap A X b.2)) * this
  let N : Neighbourhood (.of A X) := .of φ
  refine ⟨germs.ι N (1, 0), ?_, ?_⟩
  · rw [IsIdempotentElem, ← map_mul]
    congr 1
    exact Prod.ext (one_mul 1) (zero_mul 0)
  · rw [germs.eval_ι]
    simp [N, φ]

/-- A weakly étale algebra over a quotient of `A` is the extension of scalars of a weakly étale
`A`-algebra if all its étale covers split. -/
theorem exists_algEquiv_of_hasEtaleSections (hAR : Function.Surjective (algebraMap A R))
    [HasEtaleSections X] [Algebra.WeaklyEtale R X] :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C), Algebra.WeaklyEtale A C ∧
      Nonempty (R ⊗[A] C ≃ₐ[R] X) := by
  let Y := CommAlgCat.of A X
  have : HasEtaleSections Y := inferInstanceAs (HasEtaleSections X)
  let C := germs Y
  have hC : ObjectProperty.ind.{u} (etaleAlgebras A) (.of A C) :=
    ObjectProperty.of_essentiallySmall_index
      ⟨_, _, colimit.isColimit (Neighbourhood.diagram Y)⟩ fun N ↦ N.left.2
  have := weaklyEtale_of_ind_etaleAlgebras hC
  let φ : R ⊗[A] C →ₐ[R] X :=
    Algebra.TensorProduct.lift (Algebra.ofId R X) (germs.eval Y) fun _ _ ↦ .all _ _
  let : Algebra C (R ⊗[A] C) := Algebra.TensorProduct.includeRight.toRingHom.toAlgebra
  let : Algebra (R ⊗[A] C) X := φ.toRingHom.toAlgebra
  have hφ (c : C) : φ (1 ⊗ₜ c) = germs.eval Y c := by simp [φ]
  have : IsScalarTower R (R ⊗[A] C) X := .of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  have : Algebra.WeaklyEtale (R ⊗[A] C) X := weaklyEtale_of_isScalarTower R _ X
  have hsurj : Function.Surjective (algebraMap C (R ⊗[A] C)) := fun y ↦ by
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add y z hy hz =>
      obtain ⟨c, rfl⟩ := hy
      obtain ⟨c', rfl⟩ := hz
      exact ⟨c + c', map_add _ _ _⟩
    | tmul r c =>
      obtain ⟨a, rfl⟩ := hAR r
      exact ⟨a • c, (TensorProduct.smul_tmul a (1 : R) c).symm.trans
        (congrArg (· ⊗ₜ c) (Algebra.algebraMap_eq_smul_one a).symm)⟩
  have : IsLocalHom (algebraMap (R ⊗[A] C) X) := ⟨fun y hy ↦ by
    obtain ⟨c, rfl⟩ := hsurj y
    have h (Y : CommAlgCat.{u} A) (c : germs Y) (h : IsUnit (germs.eval Y c)) : IsUnit c :=
      IsLocalHom.map_nonunit c h
    exact (h Y c ((hφ c) ▸ hy)).map (algebraMap C (R ⊗[A] C))⟩
  refine ⟨C, inferInstance, inferInstance, inferInstance, ⟨AlgEquiv.ofBijective φ ?_⟩⟩
  refine bijective_algebraMap_of_weaklyEtale C (R ⊗[A] C) X hsurj fun x hx ↦ ?_
  obtain ⟨c, hc, h⟩ := exists_isIdempotentElem_germs (A := A) hx
  exact ⟨1 ⊗ₜ c, hc.map (algebraMap C (R ⊗[A] C)), (hφ c).trans h⟩

end

/-- Up to a covering, every weakly étale algebra over a quotient `R` of a ring `A` is the extension
of scalars of a weakly étale algebra over `A`. -/
theorem exists_weaklyEtale_lift {A R : Type u} (T : Type u) [CommRing A] [CommRing R] [CommRing T]
    [Algebra A R] [Algebra R T] [Algebra.WeaklyEtale R T]
    (hAR : Function.Surjective (algebraMap A R)) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C) (f : T →ₐ[R] R ⊗[A] C),
      Algebra.WeaklyEtale A C ∧ Function.Surjective (PrimeSpectrum.comap f.toRingHom) := by
  obtain ⟨X, _, _, _, _, hX⟩ := exists_hasEtaleSections T
  have := weaklyEtale_of_ind_etaleAlgebras hX
  let : Algebra R X := ((algebraMap T X).comp (algebraMap R T)).toAlgebra
  have : IsScalarTower R T X := .of_algebraMap_eq fun _ ↦ rfl
  let : Algebra A X := ((algebraMap R X).comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R X := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.WeaklyEtale R X := .trans R T X
  obtain ⟨C, _, _, _, ⟨e⟩⟩ := exists_algEquiv_of_hasEtaleSections (X := X) hAR
  refine ⟨C, inferInstance, inferInstance, e.symm.toAlgHom.comp (IsScalarTower.toAlgHom R T X),
    inferInstance, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := X) y
  refine ⟨PrimeSpectrum.comap e.toRingEquiv.toRingHom x, PrimeSpectrum.ext (Ideal.ext fun t ↦ ?_)⟩
  change e (e.symm (algebraMap T X t)) ∈ x.asIdeal ↔ algebraMap T X t ∈ x.asIdeal
  rw [e.apply_symm_apply]

end ComparisonTheorems.GeometricCanonicalBasis
