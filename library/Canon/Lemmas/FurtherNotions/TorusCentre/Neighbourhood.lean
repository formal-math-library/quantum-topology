/-
Étale neighbourhoods of the points of an affine scheme.
-/
import Canon.Lemmas.RingTheory.EtaleComplete
import Canon.Lemmas.RingTheory.RegularLocal.Etale
import Canon.Lemmas.RingTheory.RegularLocal.UniqueFactorization
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing

/-!
# Étale neighbourhoods

The étale neighbourhoods of a rational point of an affine scheme are the local rings that are étale
over the functions of the scheme and have a rational point over the given one.

## Main definition

* `FurtherNotions.TorusCentre.IsNeighbourhood`

## Main results

* `FurtherNotions.TorusCentre.IsNeighbourhood.isRegularRing`, `uniqueFactorizationMonoid`: étale
  neighbourhoods of the points of a regular scheme are regular and factorial.
* `FurtherNotions.TorusCentre.IsNeighbourhood.nonempty_unique_algHom`: the functions near the point have
  values in every complete local ring over the point.
* `FurtherNotions.TorusCentre.IsNeighbourhood.exists_baseChange`: neighbourhoods along a map of schemes.
* `FurtherNotions.TorusCentre.IsNeighbourhood.exists_factors`: coprime factors of a polynomial at the
  point are those of a factorisation over a neighbourhood.
-/

open IsLocalRing Polynomial TensorProduct

universe u

namespace FurtherNotions.TorusCentre

/-- **An étale neighbourhood** of the point `s` of the scheme with functions `H`: a local ring that
is étale over `H`, with a point over `s`. -/
structure IsNeighbourhood {k H : Type*} [Field k] [CommRing H] [Algebra k H] (s : H →ₐ[k] k)
    (R : Type*) [CommRing R] [Algebra k R] [Algebra H R] : Prop extends
    IsLocalRing R, Algebra.FormallyEtale H R, Algebra.EssFiniteType H R where
  /-- The point. -/
  exists_point : ∃ p : R →ₐ[k] k, ∀ f, p (algebraMap H R f) = s f

/-- The kernel of a rational point of a local ring. -/
theorem ker_eq_maximalIdeal_of_algHom {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] (p : R →ₐ[k] k) : RingHom.ker p = maximalIdeal R :=
  have := RingHom.ker_isMaximal_of_surjective p fun a => ⟨algebraMap k R a, p.commutes a⟩
  eq_maximalIdeal this

/-- A local ring has at most one rational point. -/
theorem algHom_eq_of_isLocalRing {k R : Type*} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
    (p q : R →ₐ[k] k) : p = q := by
  refine AlgHom.ext fun x => ?_
  have h : x - algebraMap k R (p x) ∈ RingHom.ker q := by
    rw [ker_eq_maximalIdeal_of_algHom, ← ker_eq_maximalIdeal_of_algHom p, RingHom.mem_ker, map_sub,
      p.commutes, Algebra.algebraMap_self_apply, sub_self]
  rw [RingHom.mem_ker, map_sub, q.commutes, Algebra.algebraMap_self_apply, sub_eq_zero] at h
  exact h.symm

namespace IsNeighbourhood

variable {k : Type*} [Field k]

section Ring

variable {H : Type*} [CommRing H] [Algebra k H] {s : H →ₐ[k] k} {R : Type*} [CommRing R]
  [Algebra k R] [Algebra H R] (h : IsNeighbourhood s R)

include h

theorem isNoetherianRing [IsNoetherianRing H] : IsNoetherianRing R :=
  have := h.toEssFiniteType
  Algebra.EssFiniteType.isNoetherianRing H R

theorem flat [IsNoetherianRing H] : Module.Flat H R :=
  have := h.toFormallyEtale
  have := h.toEssFiniteType
  Algebra.FormallySmooth.flat_of_essFiniteType H R

/-- Étale neighbourhoods of the points of a regular scheme are regular. -/
theorem isRegularRing [IsRegularRing H] : IsRegularRing R :=
  have := h.toFormallyEtale
  have := h.toEssFiniteType
  .of_formallyEtale H R

theorem isDomain [IsRegularRing H] : IsDomain R :=
  have := h.toIsLocalRing
  have := h.isRegularRing
  have := IsRegularLocalRing.of_isRegularRing_of_isLocalRing R
  IsRegularLocalRing.isDomain R

/-- Étale neighbourhoods of the points of a regular scheme are factorial. -/
theorem uniqueFactorizationMonoid [IsRegularRing H] : UniqueFactorizationMonoid R :=
  have := h.toIsLocalRing
  have := h.isRegularRing
  have := h.isDomain
  have := IsRegularLocalRing.of_isRegularRing_of_isLocalRing R
  IsRegularLocalRing.uniqueFactorizationMonoid R

/-- Étale neighbourhoods of the point of an étale neighbourhood. -/
theorem trans {R' : Type*} [CommRing R'] [Algebra k R'] [Algebra H R'] [Algebra R R']
    [IsScalarTower H R R'] {p : R →ₐ[k] k} (hp : ∀ f, p (algebraMap H R f) = s f)
    (h' : IsNeighbourhood p R') : IsNeighbourhood s R' := by
  obtain ⟨-, _, _, -⟩ := h
  obtain ⟨_, _, _, q, hq⟩ := h'
  refine ⟨inferInstance, .comp H R R', .comp H R R', q, fun f => ?_⟩
  rw [IsScalarTower.algebraMap_apply H R R', hq, hp]

/-- **Étale neighbourhoods map to complete local rings** over the point, in exactly one way. -/
theorem nonempty_unique_algHom [IsScalarTower k H R] {S : Type*} [CommRing S] [Algebra k S]
    [Algebra H S] [IsScalarTower k H S] [IsLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (σ : S →ₐ[k] k) (hσ : ∀ f, σ (algebraMap H S f) = s f) : Nonempty (Unique (R →ₐ[H] S)) := by
  obtain ⟨_, _, _, p, hp⟩ := h
  have hk (x : S) (a : k) (h : σ x = a) :
      Ideal.Quotient.mk (maximalIdeal S) (algebraMap k S a) = Ideal.Quotient.mk _ x := by
    rw [Ideal.Quotient.eq, ← ker_eq_maximalIdeal_of_algHom σ, RingHom.mem_ker, map_sub, h,
      σ.commutes, Algebra.algebraMap_self_apply, sub_self]
  let f : R →ₐ[H] S ⧸ maximalIdeal S :=
    { (algebraMap k (S ⧸ maximalIdeal S)).comp p.toRingHom with
      commutes' := fun f => hk _ _ ((hσ f).trans (hp f).symm) }
  obtain ⟨F, -, hF⟩ := Algebra.FormallyEtale.existsUnique_algHom (maximalIdeal S) f
  exact ⟨⟨⟨F⟩, fun G => hF G (AlgHom.ext fun x => (hk _ _ (DFunLike.congr_fun
    (algHom_eq_of_isLocalRing (σ.comp (G.restrictScalars k)) p) x)).symm)⟩⟩

end Ring

/-- The local ring at a point of an étale algebra. -/
theorem localization {H B : Type*} [CommRing H] [Algebra k H] {s : H →ₐ[k] k} [CommRing B]
    [Algebra k B] [Algebra H B] [Algebra.FormallyEtale H B] [Algebra.EssFiniteType H B]
    (p : B →ₐ[k] k) (hp : ∀ f, p (algebraMap H B f) = s f) [(RingHom.ker p).IsPrime] :
    IsNeighbourhood s (Localization.AtPrime (RingHom.ker p)) ∧
      ∃ q : Localization.AtPrime (RingHom.ker p) →ₐ[k] k, ∀ b, q (algebraMap B _ b) = p b := by
  obtain ⟨q, hq⟩ : ∃ q : Localization.AtPrime (RingHom.ker p) →ₐ[k] k,
      ∀ b, q (algebraMap B _ b) = p b :=
    ⟨IsLocalization.liftAlgHom (M := (RingHom.ker p).primeCompl) (f := p) fun x =>
      isUnit_iff_ne_zero.2 x.2, fun b => IsLocalization.lift_eq _ _⟩
  exact ⟨⟨inferInstance, .comp H B _, .comp H B _, q, fun f => by
    rw [IsScalarTower.algebraMap_apply H B, hq, hp]⟩, q, hq⟩

/-- Points of a fibre product. -/
theorem exists_algHom_tensor {A H E : Type*} [CommRing A] [Algebra k A] [CommRing H]
    [Algebra k H] [Algebra A H] [IsScalarTower k A H] [CommRing E] [Algebra k E] [Algebra A E]
    [IsScalarTower k A E] (s : H →ₐ[k] k) (e : E →ₐ[k] k)
    (h : ∀ a, e (algebraMap A E a) = s (algebraMap A H a)) :
    ∃ q : H ⊗[A] E →ₐ[k] k, ∀ f, q (algebraMap H (H ⊗[A] E) f) = s f := by
  let _ : Algebra A k := (s.comp (IsScalarTower.toAlgHom k A H)).toRingHom.toAlgebra
  have : IsScalarTower k A k :=
    .of_algebraMap_eq fun a => ((s.comp (IsScalarTower.toAlgHom k A H)).commutes a).symm
  let s' : H →ₐ[A] k := { s with commutes' := fun _ => rfl }
  let g : E →ₐ[A] k := { e with commutes' := h }
  have h1 := Algebra.TensorProduct.lift_tmul s' g (fun _ _ => .all _ _)
  generalize Algebra.TensorProduct.lift s' g (fun _ _ => .all _ _) = q at h1
  refine ⟨q.restrictScalars k, fun f => (h1 f 1).trans ?_⟩
  rw [map_one, mul_one]
  rfl

/-- **Neighbourhoods along a map of schemes.** An étale neighbourhood `E` of the image of `s` under
a map from `Spec H` to `Spec A` gives one of `s`. -/
theorem exists_baseChange {A : Type*} [CommRing A] [Algebra k A] {H E : Type u} [CommRing H]
    [Algebra k H] [Algebra A H] [IsScalarTower k A H] [CommRing E] [Algebra k E] [Algebra A E]
    [IsScalarTower k A E] {s : H →ₐ[k] k}
    (h : IsNeighbourhood (s.comp (IsScalarTower.toAlgHom k A H)) E) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (_ : Algebra H R) (_ : IsScalarTower k H R)
      (ψ : E →ₐ[k] R), IsNeighbourhood s R ∧
        ∀ a, ψ (algebraMap A E a) = algebraMap H R (algebraMap A H a) := by
  obtain ⟨-, _, _, e, he⟩ := h
  obtain ⟨q, hq⟩ := exists_algHom_tensor s e he
  have : (RingHom.ker q).IsPrime := RingHom.ker_isPrime _
  let R := Localization.AtPrime (RingHom.ker q)
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance,
    (IsScalarTower.toAlgHom k (H ⊗[A] E) R).comp
      (Algebra.TensorProduct.includeRight.restrictScalars k), (localization q hq).1, fun a => ?_⟩
  have h2 : (1 : H) ⊗ₜ[A] algebraMap A E a = algebraMap A H a ⊗ₜ 1 := by
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  exact (congrArg (algebraMap (H ⊗[A] E) R) h2).trans
    (IsScalarTower.algebraMap_apply H (H ⊗[A] E) R _).symm

/-- **Factorisations over neighbourhoods.** Coprime factors of a polynomial at the point are those
of a factorisation over an étale neighbourhood. -/
theorem exists_factors {R : Type u} [CommRing R] [Algebra k R] {p : R →ₐ[k] k} {P : R[X]}
    (hP : P.Monic) {f g : k[X]} (hf : f.Monic) (hg : g.Monic) (hfg : IsCoprime f g)
    (h : P.map (p : R →+* k) = f * g) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra k R') (_ : Algebra R R')
      (_ : IsScalarTower k R R') (F G : R'[X]) (q : R' →ₐ[k] k), IsNeighbourhood p R' ∧
        (∀ x, q (algebraMap R R' x) = p x) ∧ F.Monic ∧ G.Monic ∧ IsCoprime F G ∧
          P.map (algebraMap R R') = F * G ∧ F.map (q : R' →+* k) = f ∧ G.map (q : R' →+* k) = g := by
  let _ : Algebra R k := p.toRingHom.toAlgebra
  have hn : P.natDegree = f.natDegree + g.natDegree := by
    rw [← hf.natDegree_mul hg, ← h, hP.natDegree_map]
  let B := UniversalCoprimeFactorizationRing f.natDegree g.natDegree hn (.mk P hP rfl)
  let φ : B →ₐ[R] k := (UniversalCoprimeFactorizationRing.homEquiv k f.natDegree g.natDegree hn
    (.mk P hP rfl)).symm ⟨(.mk f hf rfl, .mk g hg rfl), h.symm, hfg⟩
  have hφ := (UniversalCoprimeFactorizationRing.homEquiv k f.natDegree g.natDegree hn
    (.mk P hP rfl)).apply_symm_apply ⟨(.mk f hf rfl, .mk g hg rfl), h.symm, hfg⟩
  let _ : Algebra k B := ((algebraMap R B).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R B := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k R k := .of_algebraMap_eq fun a => (p.commutes a).symm
  let φ' : B →ₐ[k] k := φ.restrictScalars k
  have : (RingHom.ker φ').IsPrime := RingHom.ker_isPrime _
  obtain ⟨h1, q, hq⟩ := localization (s := p) φ' φ.commutes
  let F := UniversalCoprimeFactorizationRing.factor₁ f.natDegree g.natDegree hn (.mk P hP rfl)
  let G := UniversalCoprimeFactorizationRing.factor₂ f.natDegree g.natDegree hn (.mk P hP rfl)
  let R' := Localization.AtPrime (RingHom.ker φ')
  have hq' : (q : R' →+* k).comp (algebraMap B R') = φ := RingHom.ext hq
  refine ⟨R', inferInstance, inferInstance, inferInstance, inferInstance, F.1.map (algebraMap B R'),
    G.1.map (algebraMap B R'), q, h1, fun x => ?_, F.monic.map _, G.monic.map _, ?_, ?_, ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply R B R', hq]
    exact φ.commutes x
  · exact (UniversalCoprimeFactorizationRing.isCoprime_factor₁_factor₂ ..).map
      (mapRingHom (algebraMap B R'))
  · rw [← Polynomial.map_mul, UniversalCoprimeFactorizationRing.factor₁_mul_factor₂,
      IsScalarTower.algebraMap_eq R B R', ← Polynomial.map_map]
    rfl
  · rw [Polynomial.map_map, hq']
    refine Eq.trans ?_ (congrArg (fun z => z.1.1.1) hφ)
    simp [UniversalCoprimeFactorizationRing.homEquiv, UniversalFactorizationRing.homEquiv, F,
      UniversalCoprimeFactorizationRing.factor₁, MonicDegreeEq.map, Polynomial.map_map]
    rfl
  · rw [Polynomial.map_map, hq']
    refine Eq.trans ?_ (congrArg (fun z => z.1.2.1) hφ)
    simp [UniversalCoprimeFactorizationRing.homEquiv, UniversalFactorizationRing.homEquiv, G,
      UniversalCoprimeFactorizationRing.factor₂, MonicDegreeEq.map, Polynomial.map_map]
    rfl

end IsNeighbourhood

end FurtherNotions.TorusCentre
