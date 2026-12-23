import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.Lifts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Coranks
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Maps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.StalkWeights
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.ClosedQuotient
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocusExtensions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MixedSheaves

/-!
# Complexes with the cohomology of Grassmannians on the strata

Let the stalks of the cohomology sheaves of a complex have bases of global classes. Near a point,
let them lie in degrees up to the top degree of the Grassmannians of the subspaces of given ranks of
the kernels of some matrices. Then the complex is constructible and pure at all points, and its
restrictions to the strata where the ranks of the matrices are constant lie in small degrees.

## Main definition

* `FurtherNotions.WebsterWilliamson.HasRankBases ℓ φ I e X`: the complex `X` has such bases.

## Main results

* `FurtherNotions.WebsterWilliamson.HasRankBases.isZero_closedCohomology`: the degrees on the strata.
* `FurtherNotions.WebsterWilliamson.HasRankBases.hasPointwiseWeights`: the weights.
-/

open CategoryTheory Opposite DerivedCategory Functor Limits WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Vanishing

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {U V : OpenPart S}

/-- The cohomology of the restriction of a complex to a closed part of an open substack vanishes, if
all sections of the cohomology of the complex vanish near its points. -/
theorem isZero_closedCohomology_of_vanishesAt {X : Plus (Charts.WeilSheaf S F R)} {j : ℤ}
    (h : ∀ (p : Chart S F) (T : PrimeSpectrum p.ring), p.residuePoint T ∈ V.1 _ →
      p.residuePoint T ∉ U.1 _ → ∀ t, VanishesAt ((Plus.homologyFunctor _ j).obj X) (p := p) t T) :
    IsZero ((closedCohomology F R U V false j).obj X) := by
  let G := (Plus.homologyFunctor _ j).obj X
  let s := (cokernel.π (Charts.extensionByZeroAdjunction F R U).counit).app G
  have hs : IsOpenQuotient (Charts.openSubstack_of_hom F U) s := isOpenQuotient_cokernel_π U G
  have := hs.epi
  obtain ⟨_, _⟩ := exact_cokernel_counit (Charts.extensionByZeroAdjunction F R U)
    (Charts.restrictionAdjunction F R U)
  refine IsZero.of_iso ?_ ((Charts.restriction F R V).mapIso ((homologyRightDerivedIso
    (cokernel (Charts.extensionByZeroAdjunction F R U).counit) j).app X))
  have h₀ : (Charts.restriction F R V).map s = 0 := by
    ext q x
    refine (hs.app_eq_zero_iff x).2 fun T ↦ ?_
    by_cases hT : q.unop.1.residuePoint T ∈ U.1 _
    · obtain ⟨q', f, hf, hT, hU⟩ := U.exists_isEtale hT
      exact ⟨q', f, .inl hU, hf, hT⟩
    · obtain ⟨q', f, hf, hT, hx⟩ := h q.unop.1 T (V.map _ q.unop.2) hT x
      exact ⟨q', f, .inr hx, hf, hT⟩
  have := preservesEpimorphisms_of_adjunction (Charts.restrictionAdjunction F R V)
  exact IsZero.of_epi_eq_zero _ h₀

/-- The zero sheaf has the empty basis. -/
theorem isStalkBasis_of_isZero {ℓ : ℕ} {G : Charts.WeilSheaf S F R} (hG : IsZero G) {ι : Type*}
    (u : ι → Rˣ) : IsStalkBasis ℓ G u (fun _ _ ↦ 0) fun _ ↦ ∅ where
  map_eq f _ := (map_zero _).trans (smul_zero _).symm
  comap_eq _ _ := rfl
  exists_isOpen _ hZ := ⟨Set.univ, isOpen_univ, by simpa using hZ.1, fun _ _ _ _ ↦ rfl⟩
  exists_vanishesAt {p} t T := by
    have ht : t = 0 := congr(($(hG.eq_of_src (𝟙 G) 0)).hom.app (op p) t)
    exact ⟨0, p, 𝟙 p, .id, ⟨T, rfl⟩, by simp [ht]⟩
  vanishesAt_iff {p} a T := by
    refine ⟨fun _ _ h ↦ by simp at h, fun _ ↦ ⟨p, 𝟙 p, .id, ⟨T, rfl⟩, by simp⟩⟩

/-- A sheaf with an empty basis near every point is zero. -/
theorem IsStalkBasis.isZero {ℓ : ℕ} {G : Charts.WeilSheaf S F R} {ι : Type*} {u : ι → Rˣ}
    {s : ι → ∀ p : Chart S F, G.obj.obj (op p)}
    {N : ∀ {p : Chart S F}, PrimeSpectrum p.ring → Finset ι} (h : IsStalkBasis ℓ G u s N)
    (hN : ∀ {p : Chart S F} (T : PrimeSpectrum p.ring), N T = ∅) : IsZero G := by
  rw [IsZero.iff_id_eq_zero]
  ext p x
  refine eq_zero_of_vanishesAt (p := p.unop) fun T ↦ ?_
  obtain ⟨a, ha⟩ := h.exists_vanishesAt (p := p.unop) x T
  rwa [hN, Finset.sum_empty, sub_zero] at ha

end Vanishing

section Bases

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {ι : Type*} [Fintype ι] {m : ι → ℕ} {ℓ : ℕ}
  {φ : ∀ t, Map S (matrixStack (m t) k)} {I : ι → ℕ} {e : ℤ} {X : Plus (Charts.WeilSheaf S F R)}

variable (ℓ φ I e X) in
/-- The stalks of the cohomology sheaves of a complex `X` have bases of global classes, with a Tate
twist by half of the degree. Near a point, their degrees are at most the top degree of the
Grassmannians of the subspaces of rank `I t` of the kernels of the matrices `φ t`, with a shift by
`e`. There is no lower bound, as the lemmas need none. -/
def HasRankBases : Prop :=
  ∀ n, ∃ (Λ : Type) (u : Λ → Rˣ) (s : _) (N : ∀ {p : Chart S F}, PrimeSpectrum p.ring → Finset Λ),
    IsStalkBasis ℓ ((Plus.homologyFunctor _ n).obj X) u s N ∧
      ∀ {p : Chart S F} (T : PrimeSpectrum p.ring), ∀ ν ∈ N T,
        (∃ i : ℤ, 2 * i = n ∧ ∀ q : Rˣ, (q : R) = Nat.card k → u ν = q ^ i) ∧
          (∀ t, I t ≤ corank (φ t) T) ∧ n + e ≤ (∑ t, 2 * (I t * (corank (φ t) T - I t)) : ℕ)

namespace HasRankBases

variable (h : HasRankBases ℓ φ I e X)

include h

/-- The cohomology vanishes in large degrees. -/
theorem isZero_homology {n : ℤ} (hn : (∑ t, 2 * (I t * (m t - I t)) : ℕ) < n + e) :
    IsZero ((Plus.homologyFunctor _ n).obj X) := by
  obtain ⟨Λ, u, s, N, h, hN⟩ := h n
  refine h.isZero fun T ↦ Finset.eq_empty_of_forall_notMem fun ν hν ↦ ?_
  have h₁ := (hN T ν hν).2.2.trans (Nat.cast_le.2 (Finset.sum_le_sum fun t _ ↦
    Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (I t) (Nat.sub_le_sub_right (Nat.sub_le _ _) _))))
  exact h₁.not_gt hn

/-- If the corank of a matrix is always too small, then the complex is zero. -/
theorem isZero {t : ι} (ht : ∀ {p : Chart S F} (T : PrimeSpectrum p.ring), corank (φ t) T < I t) :
    IsZero X := (isZero_iff_homology X).2 fun n ↦ by
  obtain ⟨Λ, u, s, N, h, hN⟩ := h n
  exact h.isZero fun T ↦ Finset.eq_empty_of_forall_notMem fun ν hν ↦
    ((hN T ν hν).2.1 t).not_gt (ht T)

/-- On a stratum, the restriction lies in the degrees of the Grassmannians. -/
theorem isZero_closedCohomology {U V : OpenPart S} {a : ι → ℕ} (ha : ∀ (L : Type) [Field L]
      [Algebra k L] (x : S.Points L), x ∈ V.1 L → x ∉ U.1 L → ∀ t,
        (matrixStack.points L ((φ t).onPoints x)).rank = a t) {j : ℤ}
    (hj : (∀ t, I t ≤ m t - a t) → (∑ t, 2 * (I t * (m t - a t - I t)) : ℕ) < j + e) :
    IsZero ((closedCohomology F R U V false j).obj X) := by
  obtain ⟨Λ, u, s, N, h, hN⟩ := h j
  refine isZero_closedCohomology_of_vanishesAt fun p T hV hU x ↦ ?_
  obtain ⟨b, hb⟩ := h.exists_vanishesAt x T
  have hT : N T = ∅ := Finset.eq_empty_of_forall_notMem fun ν hν ↦ by
    have h₁ (t) : corank (φ t) T = m t - a t := by
      rw [← ha _ _ hV hU t, Chart.residuePoint, Map.onPoints_mapPoint]
      rfl
    obtain ⟨-, h₂, h₃⟩ := hN T ν hν
    simp only [h₁] at h₂ h₃
    exact h₃.not_gt (hj h₂)
  rwa [hT, Finset.sum_empty, sub_zero] at hb

end HasRankBases

/-- On a stratum, the degrees of the restriction of a piece of a coloured diagram. -/
theorem HasRankBases.restriction {ε : ι → ℤˣ}
    (h : HasRankBases ℓ φ I (-∑ t, I t * (I t - ε t : ℤ)) X) {U V : OpenPart S} {a : ι → ℕ}
    (ha : ∀ (L : Type) [Field L] [Algebra k L] (x : S.Points L), x ∈ V.1 L → x ∉ U.1 L → ∀ t,
      (matrixStack.points L ((φ t).onPoints x)).rank = a t) {j : ℤ}
    (hj : (∀ t, I t ≤ m t - a t) →
      ∑ t, (2 * (I t * (m t - a t - I t) : ℕ) + I t * (I t - ε t) : ℤ) < j) :
    IsZero ((closedCohomology F R U V false j).obj X) :=
  h.isZero_closedCohomology ha fun h' ↦ by
    have h₁ := hj h'
    rw [Finset.sum_add_distrib] at h₁
    rw [Nat.cast_sum]
    push_cast at h₁ ⊢
    lia

/-- Extensions of scalars have the same bases. -/
theorem HasRankBases.scalarExtension [Fact ℓ.Prime] [NeZero (ℓ : k)]
    {X : Plus (Charts.WeilSheaf S F ℤ_[ℓ])} (h : HasRankBases ℓ φ I e X) (O : Type) [CommRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O]
    [HasFrobeniusForm ℤ_[ℓ] O] :
    HasRankBases ℓ φ I e ((scalarExtension S F ℤ_[ℓ] O).mapDerivedPlus.obj X) := fun n ↦ by
  obtain ⟨Λ, u, s, N, h, hN⟩ := h n
  obtain ⟨t, ht⟩ := HasFrobeniusForm.exists_bijective (A := ℤ_[ℓ]) (O := O)
  refine ⟨Λ, _, _, N, (h.scalarExtension ht).of_iso
    (((QuotientStack.scalarExtension S F ℤ_[ℓ] O).mapDerivedPlusHomologyIso n).symm.app _),
      fun T ν hν ↦ ⟨?_, (hN T ν hν).2⟩⟩
  obtain ⟨i, hi, hu⟩ := (hN T ν hν).1
  refine ⟨i, hi, fun q hq ↦ ?_⟩
  rw [hu _ (isUnit_natCard k ℓ).unit_spec, map_zpow]
  congr 1
  exact Units.ext ((map_natCast (algebraMap ℤ_[ℓ] O) _).trans hq.symm)

end Bases

section Adic

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ι : Type*} [Fintype ι] {m : ι → ℕ} {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {φ : ∀ t, Map S (matrixStack (m t) k)} {I : ι → ℕ} {e : ℤ}
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The cohomology sheaves are pointwise pure. -/
theorem HasRankBases.hasPointwiseWeights {X : Plus (Charts.WeilSheaf S F (IntegerRing E))}
    (h : HasRankBases ℓ φ I e X) (j : ℤ) : HasPointwiseWeights ((Plus.homologyFunctor _ j).obj
      ((toSystem S F _).mapDerivedPlus.obj X)) (Set.Iic j) := by
  obtain ⟨Λ, u, s, N, h, hN⟩ := h j
  have hq : ((Units.map (algebraMap ℤ_[ℓ] (IntegerRing E)).toMonoidHom
      (isUnit_natCard k ℓ).unit : (IntegerRing E)ˣ) : IntegerRing E) = Nat.card k :=
    map_natCast (algebraMap ℤ_[ℓ] (IntegerRing E)) _
  refine HasStalkWeights.hasPointwiseWeights (u := j) (.of_iso (h.hasStalkWeights fun T ν hν ↦
    ⟨j, rfl, ?_⟩) (((toSystem S F _).mapDerivedPlusHomologyIso j).app X)) (Set.mem_Iic.2 le_rfl)
  obtain ⟨⟨i, rfl, hu⟩, -⟩ := hN T ν hν
  let K := AlgebraicClosure (FractionRing (IntegerRing E))
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (Nat.card k : K) two_pos
  have h₁ := isWeilNumber_zpow Nat.card_pos hr (2 * i)
  rw [zpow_mul, zpow_ofNat, hr] at h₁
  rw [hu _ hq]
  convert h₁ using 1
  rw [← map_natCast (algebraMap (IntegerRing E) K), ← hq]
  exact (congrArg Units.val (map_zpow (Units.map (algebraMap (IntegerRing E) K).toMonoidHom) _
    i)).trans (Units.val_zpow_eq_zpow_val _ _)

/-- Direct images with such bases are constructible. -/
theorem HasRankBases.exists_constructibleComplex [S.IsAlgebraic] {P : ClosedOver S} {b : ℤ}
    (h : HasRankBases ℓ φ I e (P.image F ℓ b)) :
    ∃ L : (Adic.constructibleComplex S F E).FullSubcategory,
      Nonempty ((toSystem S F _).mapDerivedPlus.obj
        ((QuotientStack.scalarExtension S F ℤ_[ℓ] (IntegerRing E)).mapDerivedPlus.obj
          (P.image F ℓ b)) ≅ (adicι S F E).mapDerivedPlus.obj L.obj) :=
  exists_constructibleComplex_image P b (d := (∑ t, 2 * (I t * (m t - I t)) : ℕ) - e)
    (fun n hn ↦ h.isZero_homology (by lia)) fun n ↦ by
    obtain ⟨Λ, u, s, N, h, -⟩ := h n
    exact ⟨Λ, u, s, N, h⟩

end Adic

end FurtherNotions.WebsterWilliamson
