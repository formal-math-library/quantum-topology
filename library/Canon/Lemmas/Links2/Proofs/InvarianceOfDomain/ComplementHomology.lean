/-
Local homology along a subset and the reduced homology of its complement.
-/
import Canon.Lemmas.Links2.Proofs.InvarianceOfDomain.ReducedHomology
import Canon.Lemmas.SingularHomology.TopPairSequence
import Canon.Models.LocalHomologyTransport

/-!
# Local homology along a subset and the reduced homology of its complement

Let `K` be a subset of a space `M` and `x` a point of `K` whose complement `M ∖ {x}` is
contractible, as in a sphere.  The restriction `H_k(M, M ∖ K; R) → H_k(M, M ∖ {x}; R)` of local
homology is surjective, and its kernel in degree `k + 1` is the reduced homology of `M ∖ K` in
degree `k`.

## Main results

* `Published2.Links.InvarianceOfDomain.surjective_restrict`
* `Published2.Links.InvarianceOfDomain.injective_restrict_zero`
* `Published2.Links.InvarianceOfDomain.kerRestrictEquiv`
-/

universe u

open CategoryTheory AlgebraicTopology LocalHomologyPairs MayerVietorisExact PuncturedEuclidean

noncomputable section

namespace Published2.Links.InvarianceOfDomain

variable (R : Type u) [CommRing R] {M : Type u} [TopologicalSpace M] {K L : Set M}

/-- The map `H_k(M; R) → H_k(M, M ∖ K; R)`. -/
abbrev fromSpace (K : Set M) (k : ℕ) :=
  HomologicalComplex.homologyMap
    (Limits.cokernel.π ((TopCat.singularChainComplex R).map (pair (Kᶜ : Set M)).map)) k

/-- The connecting map `H_{k+1}(M, M ∖ K; R) → H_k(M ∖ K; R)`. -/
abbrev connecting (K : Set M) (k : ℕ) :=
  TopPair.singularHomologyδ R (pair (Kᶜ : Set M)) k

/-- The restriction of a class of `M` along `K` to `L ⊆ K` is the restriction along `L`. -/
theorem restrict_fromSpace (h : L ⊆ K) (k : ℕ) (s : H R k M) :
    restrict R h k ((fromSpace R K k).hom s) = (fromSpace R L k).hom s := by
  have e := congrArg (fun φ => HomologicalComplex.homologyMap φ k)
    (π_cokRestr (complIncl R K) (complIncl R L) (complChains R h) (complChains_comp R h))
  rw [HomologicalComplex.homologyMap_comp] at e
  rw [restrict_eq]
  exact congrArg (fun φ => φ.hom s) e

/-- The connecting maps commute with the restriction from `K` to `L ⊆ K`. -/
theorem connecting_restrict (h : L ⊆ K) (k : ℕ) (a : LH R M K (k + 1)) :
    (connecting R L k).hom (restrict R h (k + 1) a) =
      (inclH R k (Set.compl_subset_compl.2 h)).hom ((connecting R K k).hom a) :=
  congrArg (fun φ => φ.hom a) (TopPair.chainSequence_δ_naturality R (pairRestrict h) k).symm

/-- The inclusions `S ⊆ T ⊆ M` compose in homology. -/
theorem toSpace_inclH {S T : Set M} (h : S ⊆ T) (k : ℕ) (a : H R k S) :
    (toSpace R k T).hom ((inclH R k h).hom a) = (toSpace R k S).hom a := by
  rw [← ModuleCat.comp_apply, ← Functor.map_comp]
  rfl

/-- The inclusion of a contractible subspace is injective in homology. -/
theorem injective_toSpace (T : Set M) [ContractibleSpace T] (k : ℕ) :
    Function.Injective (toSpace R k T).hom := by
  cases k with
  | zero =>
    have e : Mono (toSpace R 0 T ≫
        TopCat.singularHomology₀ε (TopCat.of M) (ModuleCat.of R R)) := by
      rw [singularHomologyFunctor_map_singularHomology₀ε]
      infer_instance
    exact (ModuleCat.mono_iff_injective _).1 (mono_of_mono (toSpace R 0 T)
      (TopCat.singularHomology₀ε (TopCat.of M) (ModuleCat.of R R)))
  | succ k =>
    have := subsingleton_of_contractible R (X := T) k.succ_ne_zero
    exact Function.injective_of_subsingleton _

/-- The inclusion of a nonempty subspace in a path-connected one is surjective in `H_0`. -/
theorem surjective_inclH_zero {S T : Set M} (h : S ⊆ T) (hS : S.Nonempty) [PathConnectedSpace T] :
    Function.Surjective (inclH R 0 h).hom := by
  obtain ⟨p, hp⟩ := hS
  have e : IsIso ((FR R 0).map (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} (⟨p, hp⟩ : S)) ≫
      TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩)) :=
    isIso_singularHomologyFunctor_zero_map (X := TopCat.of PUnit.{u + 1}) (Y := TopCat.of T) _ _
  rw [Functor.map_comp] at e
  exact (ModuleCat.epi_iff_surjective _).1 (epi_of_epi
    ((FR R 0).map (TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} (⟨p, hp⟩ : S)))) (inclH R 0 h))

/-- For `S ⊆ T` with `T` contractible, the kernel of `H_k(S; R) → H_k(T; R)` is the reduced
homology of `S`. -/
def kerInclHEquiv {S T : Set M} (h : S ⊆ T) [ContractibleSpace T] : ∀ k : ℕ,
    LinearMap.ker (inclH R k h).hom ≃ₗ[R] TopCat.reducedSingularHomology R (TopCat.of S) k
  | 0 => (kerEquivOfSquare (inclH R 0 h).hom
      (TopCat.singularHomology₀ε (TopCat.of S) (ModuleCat.of R R)).hom (LinearEquiv.refl R _)
      (TopCat.singularHomology₀ε (TopCat.of T) (ModuleCat.of R R)).hom
      ((ModuleCat.mono_iff_injective _).1 inferInstance)
      (congrArg ModuleCat.Hom.hom (singularHomologyFunctor_map_singularHomology₀ε
        (TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩) (ModuleCat.of R R)).symm)).trans
    (reducedZeroEquivKer R S).symm
  | k + 1 =>
    (LinearEquiv.ofTop _ (LinearMap.ker_eq_top.2 (by
      have := subsingleton_of_contractible R (X := T) k.succ_ne_zero
      exact LinearMap.ext fun _ => Subsingleton.elim (α := H R (k + 1) T) _ _))).trans
    (TopCat.reducedSingularHomologySuccLinearEquiv R S k).symm

variable {x : M} [ContractibleSpace ↥({x}ᶜ : Set M)] (hx : {x} ⊆ K)

/-- If `M ∖ {x}` is contractible, the restriction of local homology from `K` to `x` is
surjective. -/
theorem surjective_restrict (k : ℕ) : Function.Surjective (restrict R hx k) := by
  intro b
  suffices hb : ∃ s : H R k M, (fromSpace R {x} k).hom s = b by
    obtain ⟨s, rfl⟩ := hb
    exact ⟨_, restrict_fromSpace R hx k s⟩
  cases k with
  | zero => exact pair_surjective_zero R (pair ({x}ᶜ : Set M)) b
  | succ k =>
    refine (pair_exact_rel R (pair ({x}ᶜ : Set M)) k b).1 ?_
    refine injective_toSpace R ({x}ᶜ : Set M) k ?_
    exact ((pair_exact_δ R (pair ({x}ᶜ : Set M)) k _).2 ⟨b, rfl⟩).trans (map_zero _).symm

/-- If `M ∖ {x}` is contractible and `K` is not the whole space, the restriction of local homology
from `K` to `x` is injective in degree zero. -/
theorem injective_restrict_zero (hK : Kᶜ.Nonempty) : Function.Injective (restrict R hx 0) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨s, rfl⟩ := pair_surjective_zero R (pair (Kᶜ : Set M)) a
  have hs : (fromSpace R {x} 0).hom s = 0 := (restrict_fromSpace R hx 0 s).symm.trans ha
  obtain ⟨b, rfl⟩ := (pair_exact_mid R (pair ({x}ᶜ : Set M)) 0 s).1 hs
  obtain ⟨c, rfl⟩ := surjective_inclH_zero R (Set.compl_subset_compl.2 hx) hK b
  exact (pair_exact_mid R (pair (Kᶜ : Set M)) 0 _).2 ⟨c, (toSpace_inclH R _ 0 c).symm⟩

/-- If `M ∖ {x}` is contractible, the connecting map carries the kernel of the restriction of local
homology from `K` to `x` to the kernel of `H_k(M ∖ K; R) → H_k(M ∖ {x}; R)`. -/
def kerRestrictEquivKer (k : ℕ) : LinearMap.ker (restrict R hx (k + 1)) ≃ₗ[R]
    LinearMap.ker (inclH R k (Set.compl_subset_compl.2 hx)).hom := by
  refine LinearEquiv.ofBijective
    ((connecting R K k).hom.restrict (p := LinearMap.ker (restrict R hx (k + 1)))
      (q := LinearMap.ker (inclH R k (Set.compl_subset_compl.2 hx)).hom) fun a ha => ?_) ⟨?_, ?_⟩
  · exact (connecting_restrict R hx k a).symm.trans
      ((congrArg _ (LinearMap.mem_ker.1 ha)).trans (map_zero _))
  · refine (injective_iff_map_eq_zero _).2 fun a ha => Subtype.ext ?_
    obtain ⟨s, hs⟩ := (pair_exact_rel R (pair (Kᶜ : Set M)) k a.1).1 (congrArg Subtype.val ha)
    have h0 : (fromSpace R {x} (k + 1)).hom s = 0 := by
      rw [← restrict_fromSpace R hx (k + 1) s]
      exact (congrArg _ hs).trans a.2
    obtain ⟨b, hb⟩ := (pair_exact_mid R (pair ({x}ᶜ : Set M)) (k + 1) s).1 h0
    have := subsingleton_of_contractible R (X := ({x}ᶜ : Set M)) k.succ_ne_zero
    obtain rfl : b = 0 := Subsingleton.elim (α := H R (k + 1) ↥({x}ᶜ : Set M)) _ _
    rw [map_zero] at hb
    rw [← hs, ← hb]
    exact map_zero _
  · rintro ⟨c, hc⟩
    obtain ⟨a, ha⟩ := (pair_exact_δ R (pair (Kᶜ : Set M)) k c).1
      ((toSpace_inclH R (Set.compl_subset_compl.2 hx) k c).symm.trans
        ((congrArg _ (LinearMap.mem_ker.1 hc)).trans (map_zero _)))
    have h0 : (connecting R {x} k).hom (restrict R hx (k + 1) a) = 0 :=
      (connecting_restrict R hx k a).trans ((congrArg _ ha).trans hc)
    obtain ⟨s, hs⟩ := (pair_exact_rel R (pair ({x}ᶜ : Set M)) k _).1 h0
    refine ⟨⟨a - (fromSpace R K (k + 1)).hom s, ?_⟩, Subtype.ext ?_⟩
    · exact (map_sub _ _ _).trans (sub_eq_zero.2
        (hs.symm.trans (restrict_fromSpace R hx (k + 1) s).symm))
    · have h1 : (connecting R K k).hom ((fromSpace R K (k + 1)).hom s) = 0 :=
        (pair_exact_rel R (pair (Kᶜ : Set M)) k _).2 ⟨s, rfl⟩
      exact (map_sub _ _ _).trans ((congrArg₂ _ ha h1).trans (sub_zero _))

/-- If `M ∖ {x}` is contractible, the kernel of the restriction of local homology from `K` to `x` in
degree `k + 1` is the reduced homology of `M ∖ K` in degree `k`. -/
def kerRestrictEquiv (k : ℕ) : LinearMap.ker (restrict R hx (k + 1)) ≃ₗ[R]
    TopCat.reducedSingularHomology R (TopCat.of ↥Kᶜ) k :=
  (kerRestrictEquivKer R hx k).trans (kerInclHEquiv R (Set.compl_subset_compl.2 hx) k)

end Published2.Links.InvarianceOfDomain

end
