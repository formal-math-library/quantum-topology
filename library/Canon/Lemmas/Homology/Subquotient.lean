import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# Subquotients of a module and certificates that compute them

A homology group is often written inside one module `V` as the quotient of a submodule `Cyc` of
cycles by those elements of a submodule `Bd` of boundaries that lie in `Cyc`.  This file names
that quotient (`Submodule.subquotient`) and proves two criteria that identify it:

* `Submodule.nonempty_subquotient_linearEquiv`: a splitting `φ`, `z` identifies it with the
  target of `φ`;
* `Submodule.nonempty_subquotient_linearEquiv_of_injective`: a linear injection that intertwines
  two endomorphisms identifies the subquotients that correspond under it;
* `Submodule.nonempty_subquotient_linearEquiv_of_retraction`,
  `Submodule.nonempty_subquotient_linearEquiv_mapQ`: the homology of a quotient complex `V ⧸ U`,
  computed on a complement of `U`;
* `Finsupp.nonempty_subquotient_linearEquiv_of_matrices`: in a free module `ι →₀ k`, with cycles
  and boundaries cut out by an endomorphism and two sets of basis vectors, four matrix identities
  (a contraction onto a free summand) identify it with `Fin ρ → k`.

* `Finsupp.nonempty_subquotient_linearEquiv_of_matching`: in a free module `ι →₀ k`, if the
  endomorphism sends some basis vectors injectively to unit multiples of basis vectors and kills
  the others, the subquotient is free on the basis vectors that are left over.

The second criterion is meant for explicit finite computations: all its hypotheses on matrices
are closed equalities.
-/

namespace Submodule

variable {k V W : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The quotient of a submodule `Cyc` by the elements of `Bd` that lie in it.  Stating it once
for an abstract module avoids an instance mismatch that appears when the quotient is written
directly over `ι →₀ k`. -/
abbrev subquotient (Cyc Bd : Submodule k V) : Type _ := ↥Cyc ⧸ Bd.comap Cyc.subtype

/-- A linear map `φ : V → W` that kills `Bd`, with a linear section `z` taking values in `Cyc`
and such that `w - z (φ w)` lies in `Bd` for every `w` in `Cyc`, identifies the subquotient
`Cyc / (Bd ∩ Cyc)` with `W`. -/
theorem nonempty_subquotient_linearEquiv {Cyc Bd : Submodule k V} (φ : V →ₗ[k] W) (z : W →ₗ[k] V)
    (hz : ∀ a, z a ∈ Cyc) (hφz : ∀ a, φ (z a) = a) (hφ : ∀ w ∈ Bd, φ w = 0)
    (hw : ∀ w ∈ Cyc, w - z (φ w) ∈ Bd) :
    Nonempty (subquotient Cyc Bd ≃ₗ[k] W) := by
  have hsurj : Function.Surjective (φ.comp Cyc.subtype) := fun a => ⟨⟨z a, hz a⟩, hφz a⟩
  have hker : LinearMap.ker (φ.comp Cyc.subtype) = Bd.comap Cyc.subtype := by
    ext w
    simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, subtype_apply, mem_comap]
    constructor
    · intro h
      have := hw w w.2
      rwa [h, map_zero, sub_zero] at this
    · exact hφ _
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
    ((φ.comp Cyc.subtype).quotKerEquivOfSurjective hsurj)⟩

/-- If every element of `Cyc` lies in `Bd`, the subquotient is trivial. -/
theorem subsingleton_subquotient {Cyc Bd : Submodule k V} (h : ∀ w ∈ Cyc, w ∈ Bd) :
    Subsingleton (subquotient Cyc Bd) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (Submodule.Quotient.mk_eq_zero _).mpr (h w w.2)

/-- A linear injection `J : W → V` that intertwines an endomorphism `d'` of `W` with an
endomorphism `d` of `V` identifies the cycles of `d'` in a submodule `A` modulo the boundaries of
a submodule `B` with the cycles of `d` in the image of `A` modulo the boundaries of the image of
`B`. -/
theorem nonempty_subquotient_linearEquiv_of_injective (d : V →ₗ[k] V) (d' : W →ₗ[k] W)
    (J : W →ₗ[k] V) (hJ : Function.Injective J) (hd : ∀ w, d (J w) = J (d' w))
    (A B : Submodule k W) :
    Nonempty (subquotient (LinearMap.ker d' ⊓ A) (B.map d') ≃ₗ[k]
      subquotient (LinearMap.ker d ⊓ A.map J) ((B.map J).map d)) := by
  have hmem : ∀ w ∈ LinearMap.ker d' ⊓ A, J w ∈ LinearMap.ker d ⊓ A.map J := by
    rintro w ⟨hw, hA⟩
    refine ⟨?_, Submodule.mem_map_of_mem hA⟩
    change d (J w) = 0
    rw [hd, show d' w = 0 from hw, map_zero]
  let e₀ : ↥(LinearMap.ker d' ⊓ A) →ₗ[k] ↥(LinearMap.ker d ⊓ A.map J) := J.restrict hmem
  have he₀ : ∀ w, (e₀ w : V) = J w := fun w => rfl
  have hbij : Function.Bijective e₀ := by
    constructor
    · intro w w' h
      exact Subtype.ext (hJ (by rw [← he₀, ← he₀, h]))
    · rintro ⟨v, hv, hA⟩
      obtain ⟨w, hw, rfl⟩ := hA
      refine ⟨⟨w, ?_, hw⟩, Subtype.ext rfl⟩
      change d' w = 0
      apply hJ
      rw [← hd, show d (J w) = 0 from hv, map_zero]
  let e := LinearEquiv.ofBijective e₀ hbij
  refine ⟨Submodule.Quotient.equiv _ _ e ?_⟩
  ext ⟨v, hv⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply]
  constructor
  · rintro ⟨y, ⟨b, hb, hby⟩, hy⟩
    refine ⟨J b, ⟨b, hb, rfl⟩, ?_⟩
    have : (e y : V) = v := congrArg Subtype.val hy
    rw [← this, hd, hby]
    rfl
  · rintro ⟨_, ⟨b, hb, rfl⟩, hbv⟩
    obtain ⟨y, hy⟩ := hbij.2 ⟨v, hv⟩
    refine ⟨y, ⟨b, hb, ?_⟩, hy⟩
    apply hJ
    rw [← hd, hbv]
    exact (congrArg Subtype.val hy).symm

/-- **Homology of a quotient complex, computed on a complement.**  Let `U` be a submodule of `V`
stable under an endomorphism `d`, and let `π` be a linear map with values in a submodule `F`
meeting `U` trivially, such that `v - π v` lies in `U` for every `v`.  Let `d'` be an endomorphism
that preserves `F` and agrees with `d` on `F` modulo `U`.  For submodules `P`, `P'` preserved by
`π`, the cycles of `d'` in `P ⊓ F` modulo the boundaries of `P' ⊓ F` form the same module as the
elements of `P` that `d` sends into `U`, modulo the boundaries of `P'` and `U`: the homology of
the quotient of `V` by `U`. -/
theorem nonempty_subquotient_linearEquiv_of_retraction (d d' π : V →ₗ[k] V)
    (F U P P' : Submodule k V) (hπF : ∀ v, π v ∈ F) (hπU : ∀ v, v - π v ∈ U)
    (hFU : ∀ v ∈ F, v ∈ U → v = 0) (hπP : ∀ v ∈ P, π v ∈ P) (hπP' : ∀ v ∈ P', π v ∈ P')
    (h1 : ∀ v ∈ F, d v - d' v ∈ U) (h2 : ∀ v ∈ F, d' v ∈ F) (h3 : ∀ u ∈ U, d u ∈ U) :
    Nonempty (subquotient (LinearMap.ker d' ⊓ (P ⊓ F)) ((P' ⊓ F).map d') ≃ₗ[k]
      subquotient (P ⊓ U.comap d) (P'.map d ⊔ U)) := by
  have hle : ∀ w ∈ LinearMap.ker d' ⊓ (P ⊓ F), w ∈ P ⊓ U.comap d := by
    rintro w ⟨hw, hP, hF⟩
    refine ⟨hP, ?_⟩
    have := h1 w hF
    rwa [show d' w = 0 from hw, sub_zero] at this
  let ι : ↥(LinearMap.ker d' ⊓ (P ⊓ F)) →ₗ[k] ↥(P ⊓ U.comap d) := Submodule.inclusion hle
  let q : ↥(P ⊓ U.comap d) →ₗ[k] subquotient (P ⊓ U.comap d) (P'.map d ⊔ U) :=
    ((P'.map d ⊔ U).comap (P ⊓ U.comap d).subtype).mkQ
  have hsurj : Function.Surjective (q.comp ι) := by
    intro x
    obtain ⟨⟨w, hP, hU⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hd'π : d' (π w) = 0 := by
      apply hFU _ (h2 _ (hπF w))
      have e : d' (π w) = d w - d (w - π w) - (d (π w) - d' (π w)) := by
        rw [map_sub]
        abel
      rw [e]
      exact U.sub_mem (U.sub_mem hU (h3 _ (hπU w))) (h1 _ (hπF w))
    refine ⟨⟨π w, hd'π, hπP w hP, hπF w⟩, ?_⟩
    refine (Submodule.Quotient.eq _).mpr ?_
    change π w - w ∈ P'.map d ⊔ U
    refine Submodule.mem_sup_right ?_
    rw [← neg_sub]
    exact U.neg_mem (hπU w)
  have hker : LinearMap.ker (q.comp ι) =
      ((P' ⊓ F).map d').comap (LinearMap.ker d' ⊓ (P ⊓ F)).subtype := by
    ext ⟨w, hw, hP, hF⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    change Submodule.Quotient.mk _ = 0 ↔ w ∈ (P' ⊓ F).map d'
    rw [Submodule.Quotient.mk_eq_zero]
    change w ∈ P'.map d ⊔ U ↔ w ∈ (P' ⊓ F).map d'
    constructor
    · intro h
      obtain ⟨_, ⟨b, hb, rfl⟩, u, hu, rfl⟩ := Submodule.mem_sup.1 h
      refine ⟨π b, ⟨hπP' b hb, hπF b⟩, ?_⟩
      have h0 : d' (π b) - (d b + u) = 0 := by
        apply hFU _ (F.sub_mem (h2 _ (hπF b)) hF)
        have e : d' (π b) - (d b + u) = -(d (π b) - d' (π b)) - d (b - π b) - u := by
          rw [map_sub]
          abel
        rw [e]
        exact U.sub_mem (U.sub_mem (U.neg_mem (h1 _ (hπF b))) (h3 _ (hπU b))) hu
      exact sub_eq_zero.1 h0
    · rintro ⟨b, ⟨hb, hbF⟩, rfl⟩
      have e : d' b = d b + -(d b - d' b) := by abel
      rw [e]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨b, hb, rfl⟩)
        (Submodule.mem_sup_right (U.neg_mem (h1 b hbF)))
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
    ((q.comp ι).quotKerEquivOfSurjective hsurj)⟩

/-- **Homology of a quotient complex, written upstairs.**  Let `U` be a submodule of `V` stable
under an endomorphism `d`, and `dbar` the endomorphism induced on `V ⧸ U`.  The cycles of `dbar`
in the image of a submodule `P`, modulo the boundaries of the image of `P'`, form the same module
as the elements of `P` that `d` sends into `U`, modulo the boundaries of `P'` and `U`. -/
theorem nonempty_subquotient_linearEquiv_mapQ (d : V →ₗ[k] V) (U P P' : Submodule k V)
    (hU : U ≤ U.comap d) :
    Nonempty (subquotient (P ⊓ U.comap d) (P'.map d ⊔ U) ≃ₗ[k]
      subquotient (LinearMap.ker (U.mapQ U d hU) ⊓ P.map U.mkQ)
        ((P'.map U.mkQ).map (U.mapQ U d hU))) := by
  have hmem : ∀ w ∈ P ⊓ U.comap d, U.mkQ w ∈ LinearMap.ker (U.mapQ U d hU) ⊓ P.map U.mkQ := by
    rintro w ⟨hP, hw⟩
    refine ⟨?_, Submodule.mem_map_of_mem hP⟩
    change U.mapQ U d hU (Submodule.Quotient.mk w) = 0
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hw
  let ι : ↥(P ⊓ U.comap d) →ₗ[k] ↥(LinearMap.ker (U.mapQ U d hU) ⊓ P.map U.mkQ) :=
    U.mkQ.restrict hmem
  have hι : ∀ w, (ι w : V ⧸ U) = Submodule.Quotient.mk (w : V) := fun w => rfl
  let q := (((P'.map U.mkQ).map (U.mapQ U d hU)).comap
    (LinearMap.ker (U.mapQ U d hU) ⊓ P.map U.mkQ).subtype).mkQ
  have hsurj : Function.Surjective (q.comp ι) := by
    intro x
    obtain ⟨⟨_, hker, w, hP, rfl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hw : d w ∈ U := by
      have h0 : U.mapQ U d hU (Submodule.Quotient.mk w) = 0 := hker
      rwa [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    exact ⟨⟨w, hP, hw⟩, rfl⟩
  have hker : LinearMap.ker (q.comp ι) = (P'.map d ⊔ U).comap (P ⊓ U.comap d).subtype := by
    ext ⟨w, hP, hw⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    change Submodule.Quotient.mk _ = 0 ↔ w ∈ P'.map d ⊔ U
    rw [Submodule.Quotient.mk_eq_zero]
    change (Submodule.Quotient.mk w : V ⧸ U) ∈ (P'.map U.mkQ).map (U.mapQ U d hU) ↔ _
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, hbw⟩
      have h0 : (Submodule.Quotient.mk (d b) : V ⧸ U) = Submodule.Quotient.mk w := hbw
      have h1 : d b - w ∈ U := (Submodule.Quotient.eq U).1 h0
      have e : w = d b + -(d b - w) := by abel
      rw [e]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨b, hb, rfl⟩)
        (Submodule.mem_sup_right (U.neg_mem h1))
    · intro h
      obtain ⟨_, ⟨b, hb, rfl⟩, u, hu, rfl⟩ := Submodule.mem_sup.1 h
      refine ⟨U.mkQ b, Submodule.mem_map_of_mem hb, ?_⟩
      change (Submodule.Quotient.mk (d b) : V ⧸ U) = Submodule.Quotient.mk (d b + u)
      refine (Submodule.Quotient.eq U).2 ?_
      rw [sub_add_cancel_left]
      exact U.neg_mem hu
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
    ((q.comp ι).quotKerEquivOfSurjective hsurj)⟩

end Submodule

namespace Finsupp

variable {k ι : Type*} [CommRing k]

/-- The linear map sending a vector `v : Fin q → k` to the combination `∑ j, v j • b j` of the
basis vectors of `ι →₀ k` listed by `b`. -/
noncomputable def listEmb (k : Type*) [CommRing k] {q : ℕ} (b : Fin q → ι) :
    (Fin q → k) →ₗ[k] (ι →₀ k) :=
  ∑ j, (Finsupp.lsingle (b j)).comp (LinearMap.proj j)

/-- The linear map reading off the coordinates of an element of `ι →₀ k` at the basis vectors
listed by `b`. -/
noncomputable def listCoord (k : Type*) [CommRing k] {q : ℕ} (b : Fin q → ι) :
    (ι →₀ k) →ₗ[k] (Fin q → k) :=
  LinearMap.pi fun j => Finsupp.lapply (b j)

/-- `listEmb` written out as a sum of multiples of basis vectors. -/
theorem listEmb_apply {q : ℕ} (b : Fin q → ι) (v : Fin q → k) :
    listEmb k b v = ∑ j, Finsupp.single (b j) (v j) := by
  simp [listEmb, LinearMap.sum_apply]

/-- The `j`-th coordinate read by `listCoord` is the coefficient at `b j`. -/
theorem listCoord_apply {q : ℕ} (b : Fin q → ι) (w : ι →₀ k) (j : Fin q) :
    listCoord k b w j = w (b j) := rfl

/-- For a list without repetition, reading the coordinates of a combination gives back its
coefficients. -/
theorem listCoord_listEmb {q : ℕ} {b : Fin q → ι} (hb : Function.Injective b) (v : Fin q → k) :
    listCoord k b (listEmb k b v) = v := by
  classical
  ext j
  rw [listCoord_apply, listEmb_apply, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply, hb.eq_iff]

/-- An element supported in the listed basis vectors is the combination of them with its own
coordinates. -/
theorem listEmb_listCoord {q : ℕ} {b : Fin q → ι} (hb : Function.Injective b) {w : ι →₀ k}
    (hw : w ∈ Finsupp.supported k k (Set.range b)) : listEmb k b (listCoord k b w) = w := by
  classical
  ext g
  rw [listEmb_apply, Finsupp.finsetSum_apply]
  simp only [listCoord_apply, Finsupp.single_apply]
  by_cases hg : g ∈ Set.range b
  · obtain ⟨j, rfl⟩ := hg
    simp [hb.eq_iff]
  · have h0 : w g = 0 := by
      by_contra h
      exact hg (hw (Finsupp.mem_support_iff.mpr h))
    rw [h0]
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    rintro rfl
    exact hg ⟨j, rfl⟩

/-- A combination of listed basis vectors is supported in the list. -/
theorem listEmb_mem_supported {q : ℕ} (b : Fin q → ι) (v : Fin q → k) :
    listEmb k b v ∈ Finsupp.supported k k (Set.range b) := by
  rw [listEmb_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  exact Finsupp.single_mem_supported k _ ⟨j, rfl⟩

/-- For a list without repetition, `listEmb` is injective. -/
theorem listEmb_injective {q : ℕ} {b : Fin q → ι} (hb : Function.Injective b) :
    Function.Injective (listEmb k b) :=
  Function.LeftInverse.injective (listCoord_listEmb hb)

/-- If `d` sends the basis vector `b' i` to the combination of the `b j` with coefficients the
`i`-th column of `D`, then on combinations of the `b' i` it acts as the matrix `D`. -/
theorem map_listEmb {p q : ℕ} (d : (ι →₀ k) →ₗ[k] (ι →₀ k)) (b' : Fin p → ι) (b : Fin q → ι)
    (D : Matrix (Fin q) (Fin p) k)
    (hD : ∀ i, d (Finsupp.single (b' i) 1) = ∑ j, Finsupp.single (b j) (D j i))
    (u : Fin p → k) : d (listEmb k b' u) = listEmb k b (D.mulVec u) := by
  rw [listEmb_apply, listEmb_apply, map_sum]
  have : ∀ i, d (Finsupp.single (b' i) (u i)) = ∑ j, Finsupp.single (b j) (D j i * u i) := by
    intro i
    have h1 : Finsupp.single (b' i) (u i) = u i • Finsupp.single (b' i) (1 : k) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul, hD, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_comm]
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finsupp.single_finsetSum]
  rfl

/-- **Matrix certificate for a subquotient of a free module.**  Let `d` be an endomorphism of
`ι →₀ k`, let the cycles `Cyc` be the elements supported in `S` that `d` kills and the boundaries
`Bd` the images of the elements supported in `S'`.  Suppose `S'` and `S` are listed without
repetition by `b'` and `b`, that `d` is given on them by the matrices `D` and `D'` (the latter
into a further list `b''` without repetition), and that matrices `Z`, `Φ`, `H`, `T` satisfy
`D' Z = 0`, `Φ D = 0`, `Φ Z = 1` and `Z Φ + D H + T D' = 1`.  Then `Cyc / (Bd ∩ Cyc)` is free
of rank the number of columns of `Z`. -/
theorem nonempty_subquotient_linearEquiv_of_matrices
    (d : (ι →₀ k) →ₗ[k] (ι →₀ k)) (S S' : Set ι) {Cyc Bd : Submodule k (ι →₀ k)}
    (hCyc : ∀ w, w ∈ Cyc ↔ w ∈ Finsupp.supported k k S ∧ d w = 0)
    (hBd : ∀ w, w ∈ Bd ↔ ∃ v ∈ Finsupp.supported k k S', d v = w)
    {p q r ρ : ℕ} (b' : Fin p → ι) (b : Fin q → ι) (b'' : Fin r → ι)
    (hb' : Function.Injective b') (hb : Function.Injective b) (hb'' : Function.Injective b'')
    (hS' : Set.range b' = S') (hS : Set.range b = S)
    (D : Matrix (Fin q) (Fin p) k) (D' : Matrix (Fin r) (Fin q) k)
    (hD : ∀ i, d (Finsupp.single (b' i) 1) = ∑ j, Finsupp.single (b j) (D j i))
    (hD' : ∀ j, d (Finsupp.single (b j) 1) = ∑ l, Finsupp.single (b'' l) (D' l j))
    (Z : Matrix (Fin q) (Fin ρ) k) (Φ : Matrix (Fin ρ) (Fin q) k)
    (H : Matrix (Fin p) (Fin q) k) (T : Matrix (Fin q) (Fin r) k)
    (h1 : D' * Z = 0) (h2 : Φ * D = 0) (h3 : Φ * Z = 1) (h4 : Z * Φ + D * H + T * D' = 1) :
    Nonempty (Submodule.subquotient Cyc Bd ≃ₗ[k] (Fin ρ → k)) := by
  subst hS' hS
  refine Submodule.nonempty_subquotient_linearEquiv
    (Φ.mulVecLin.comp (listCoord k b)) ((listEmb k b).comp Z.mulVecLin) ?_ ?_ ?_ ?_
  · intro a
    rw [hCyc]
    refine ⟨listEmb_mem_supported b _, ?_⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Matrix.mulVecLin_apply]
    rw [map_listEmb d b b'' D' hD', Matrix.mulVec_mulVec, h1, Matrix.zero_mulVec, map_zero]
  · intro a
    simp only [LinearMap.coe_comp, Function.comp_apply, Matrix.mulVecLin_apply]
    rw [listCoord_listEmb hb, Matrix.mulVec_mulVec, h3, Matrix.one_mulVec]
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := (hBd w).mp hw
    simp only [LinearMap.coe_comp, Function.comp_apply, Matrix.mulVecLin_apply]
    rw [← listEmb_listCoord hb' hv, map_listEmb d b' b D hD, listCoord_listEmb hb,
      Matrix.mulVec_mulVec, h2, Matrix.zero_mulVec]
  · intro w hw
    obtain ⟨hwS, hdw⟩ := (hCyc w).mp hw
    rw [hBd]
    refine ⟨listEmb k b' (H.mulVec (listCoord k b w)), listEmb_mem_supported b' _, ?_⟩
    set v := listCoord k b w with hv
    have hwv : w = listEmb k b v := (listEmb_listCoord hb hwS).symm
    have hD'v : D'.mulVec v = 0 := by
      apply listEmb_injective (k := k) hb''
      rw [← map_listEmb d b b'' D' hD', ← hwv, hdw, map_zero]
    simp only [LinearMap.coe_comp, Function.comp_apply, Matrix.mulVecLin_apply]
    rw [map_listEmb d b' b D hD, ← hv]
    have key : v = (Z * Φ).mulVec v + (D * H).mulVec v + (T * D').mulVec v := by
      rw [← Matrix.add_mulVec, ← Matrix.add_mulVec, h4, Matrix.one_mulVec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hD'v,
      Matrix.mulVec_zero, add_zero] at key
    conv_rhs => rw [hwv]
    rw [← map_sub]
    congr 1
    rw [eq_sub_iff_add_eq, add_comm]
    exact key.symm

/-- A linear map on `ι →₀ k` evaluated on a vector, as a combination of its values on the basis
vectors. -/
theorem map_eq_sum_support {W : Type*} [AddCommGroup W] [Module k W] (d : (ι →₀ k) →ₗ[k] W)
    (v : ι →₀ k) : d v = ∑ g ∈ v.support, v g • d (Finsupp.single g 1) := by
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finsupp.smul_single_one, map_smul]

/-- A linear map that sends the basis vectors indexed by a set `A` into a submodule sends every
element supported in `A` into it. -/
theorem map_mem_of_single_mem {W : Type*} [AddCommGroup W] [Module k W] (d : (ι →₀ k) →ₗ[k] W)
    (A : Set ι) (N : Submodule k W) (h : ∀ g ∈ A, d (Finsupp.single g 1) ∈ N) {v : ι →₀ k}
    (hv : v ∈ Finsupp.supported k k A) : d v ∈ N := by
  rw [map_eq_sum_support d v]
  exact N.sum_mem fun g hg => N.smul_mem _ (h g (hv hg))

/-- A sum of basis vectors taken along a list of indices of a family `b`, regrouped: the basis
vector `b j` appears as many times as `j` occurs in the list. -/
theorem sum_map_single_one_eq_sum_count {q : ℕ} (b : Fin q → ι) (J : List (Fin q)) :
    (J.map fun j => Finsupp.single (b j) (1 : k)).sum =
      ∑ j, Finsupp.single (b j) ((J.count j : ℕ) : k) := by
  induction J with
  | nil => simp
  | cons a J ih =>
    rw [List.map_cons, List.sum_cons, ih]
    have : ∀ j, Finsupp.single (b j) (((a :: J).count j : ℕ) : k) =
        Finsupp.single (b j) ((J.count j : ℕ) : k) +
          if j = a then Finsupp.single (b a) 1 else 0 := by
      intro j
      rw [List.count_cons]
      by_cases h : j = a
      · subst h
        simp [Finsupp.single_add]
      · have h' : ¬ (a = j) := fun e => h e.symm
        simp [h, h']
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a, if_pos (Finset.mem_univ a),
      add_comm]

section Matching

variable (d : (ι →₀ k) →ₗ[k] (ι →₀ k)) (Src : Set ι) (t : ι → ι) (ε : ι → kˣ)

/-- For an endomorphism that sends each basis vector of `Src` to a unit multiple of a basis
vector, injectively, and kills the other basis vectors: the coefficient of the image of `v` at
the target of a basis vector `g₀` of `Src` is the coefficient of `v` at `g₀`, up to the unit. -/
theorem apply_target_of_matching (ht : Set.InjOn t Src)
    (hd : ∀ g ∈ Src, d (Finsupp.single g 1) = Finsupp.single (t g) (ε g : k))
    (hd0 : ∀ g ∉ Src, d (Finsupp.single g 1) = 0) (v : ι →₀ k) {g₀ : ι} (h₀ : g₀ ∈ Src) :
    d v (t g₀) = v g₀ * ε g₀ := by
  classical
  rw [map_eq_sum_support d v, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single g₀]
  · rw [hd g₀ h₀, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul]
  · intro g _ hg
    by_cases hs : g ∈ Src
    · rw [hd g hs, Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun h => hg (ht hs h₀ h.symm)),
        smul_zero]
    · rw [hd0 g hs, smul_zero, Finsupp.zero_apply]
  · intro h
    rw [Finsupp.notMem_support_iff.mp h, zero_smul, Finsupp.zero_apply]

/-- In the situation of `Finsupp.apply_target_of_matching`, the image of `v` vanishes at every
basis vector that is not the target of a basis vector of `Src` in the support of `v`. -/
theorem apply_eq_zero_of_matching
    (hd : ∀ g ∈ Src, d (Finsupp.single g 1) = Finsupp.single (t g) (ε g : k))
    (hd0 : ∀ g ∉ Src, d (Finsupp.single g 1) = 0) (v : ι →₀ k) {g₀ : ι}
    (h₀ : ∀ g ∈ v.support, g ∈ Src → t g ≠ g₀) : d v g₀ = 0 := by
  classical
  rw [map_eq_sum_support d v, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun g hg => ?_
  by_cases hs : g ∈ Src
  · rw [hd g hs, Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun h => h₀ g hg hs h.symm),
      smul_zero]
  · rw [hd0 g hs, smul_zero, Finsupp.zero_apply]

/-- **Homology of a matched basis.**  Let `d` be an endomorphism of `ι →₀ k` that sends each
basis vector `g` of a set `Src` to a unit multiple of the basis vector `t g`, with `t` injective
on `Src`, and kills the other basis vectors.  For sets `SA`, `SB` of basis vectors, the elements
supported in `SA` that `d` kills, modulo the images of the elements supported in `SB`, form a
free module on the basis vectors of `SA` that are neither in `Src` nor the target of a basis
vector of `Src` lying in `SB`. -/
theorem nonempty_subquotient_linearEquiv_of_matching (ht : Set.InjOn t Src)
    (hd : ∀ g ∈ Src, d (Finsupp.single g 1) = Finsupp.single (t g) (ε g : k))
    (hd0 : ∀ g ∉ Src, d (Finsupp.single g 1) = 0) (SA SB : Set ι)
    {Cyc Bd : Submodule k (ι →₀ k)}
    (hCyc : ∀ w, w ∈ Cyc ↔ w ∈ Finsupp.supported k k SA ∧ d w = 0)
    (hBd : ∀ w, w ∈ Bd ↔ ∃ v ∈ Finsupp.supported k k SB, d v = w) :
    Nonempty (Submodule.subquotient Cyc Bd ≃ₗ[k]
      ({g | g ∈ SA ∧ g ∉ Src ∧ ∀ g' ∈ SB, g' ∈ Src → t g' ≠ g} →₀ k)) := by
  classical
  set T : Set ι := {g | g ∈ SA ∧ g ∉ Src ∧ ∀ g' ∈ SB, g' ∈ Src → t g' ≠ g} with hT
  have hzero : ∀ v : ι →₀ k, (∀ g ∈ v.support, g ∉ Src) → d v = 0 := by
    intro v hv
    rw [map_eq_sum_support d v]
    exact Finset.sum_eq_zero fun g hg => by rw [hd0 g (hv g hg), smul_zero]
  refine Submodule.nonempty_subquotient_linearEquiv (Finsupp.lsubtypeDomain T)
    (Finsupp.lmapDomain k k (Subtype.val : T → ι)) ?_ ?_ ?_ ?_
  · intro a
    have hsupp : ∀ g ∈ (Finsupp.mapDomain (Subtype.val : T → ι) a).support, g ∈ T := by
      intro g hg
      obtain ⟨g', -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hg)
      exact g'.2
    rw [hCyc, Finsupp.lmapDomain_apply]
    refine ⟨(Finsupp.mem_supported k _).mpr fun g hg => (hsupp g hg).1, ?_⟩
    exact hzero _ fun g hg => (hsupp g hg).2.1
  · intro a
    ext g
    rw [Finsupp.lsubtypeDomain_apply, Finsupp.subtypeDomain_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_apply Subtype.val_injective]
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := (hBd w).mp hw
    ext g
    rw [Finsupp.lsubtypeDomain_apply, Finsupp.subtypeDomain_apply, Finsupp.zero_apply]
    refine apply_eq_zero_of_matching d Src t ε hd hd0 v fun g' hg' hs => ?_
    exact g.2.2.2 g' ((Finsupp.mem_supported k _).mp hv hg') hs
  · intro w hw
    obtain ⟨hwA, hdw⟩ := (hCyc w).mp hw
    have hwS : ∀ g ∈ Src, w g = 0 := by
      intro g hg
      have := apply_target_of_matching d Src t ε ht hd hd0 w hg
      rw [hdw, Finsupp.zero_apply] at this
      exact (Units.mul_left_eq_zero (ε g)).mp this.symm
    -- the part of `w` outside `T`
    have hrest : w - Finsupp.lmapDomain k k (Subtype.val : T → ι)
        ((Finsupp.lsubtypeDomain T : (ι →₀ k) →ₗ[k] T →₀ k) w) = w.filter (· ∉ T) := by
      ext g
      rw [Finsupp.sub_apply, Finsupp.lmapDomain_apply, Finsupp.lsubtypeDomain_apply (R := k),
        Finsupp.filter_apply]
      by_cases hg : g ∈ T
      · have : Finsupp.mapDomain (Subtype.val : T → ι) (Finsupp.subtypeDomain (· ∈ T) w) g =
            w g := by
          have := Finsupp.mapDomain_apply Subtype.val_injective
            (Finsupp.subtypeDomain (· ∈ T) w) (⟨g, hg⟩ : T)
          rw [Finsupp.subtypeDomain_apply] at this
          exact this
        rw [this, sub_self, if_neg (not_not.mpr hg)]
      · have : Finsupp.mapDomain (Subtype.val : T → ι) (Finsupp.subtypeDomain (· ∈ T) w) g = 0 := by
          rw [← Finsupp.notMem_support_iff]
          intro h
          obtain ⟨g', -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
          exact hg g'.2
        rw [this, sub_zero, if_pos hg]
    rw [hrest, hBd (w.filter (· ∉ T))]
    -- each remaining basis vector is the target of a basis vector of `SB`
    have hex : ∀ g ∈ (w.filter (· ∉ T)).support, ∃ g' ∈ SB, g' ∈ Src ∧ t g' = g := by
      intro g hg
      rw [Finsupp.support_filter, Finset.mem_filter] at hg
      obtain ⟨hgw, hgT⟩ := hg
      have hgA : g ∈ SA := (Finsupp.mem_supported k _).mp hwA hgw
      have hgS : g ∉ Src := fun h => (Finsupp.mem_support_iff.mp hgw) (hwS g h)
      by_contra hcon
      refine hgT ⟨hgA, hgS, fun g' hg' hs h => hcon ⟨g', hg', hs, h⟩⟩
    choose! c hcB hcS hct using hex
    refine ⟨∑ g ∈ (w.filter (· ∉ T)).support,
      Finsupp.single (c g) (w.filter (· ∉ T) g * ((ε (c g))⁻¹ : kˣ)), ?_, ?_⟩
    · refine Submodule.sum_mem _ fun g hg => ?_
      exact Finsupp.single_mem_supported k _ (hcB g hg)
    · rw [map_sum]
      conv_rhs => rw [← Finsupp.sum_single (w.filter (· ∉ T))]
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [← Finsupp.smul_single_one (c g), map_smul, hd (c g) (hcS g hg), hct g hg,
        Finsupp.smul_single, smul_eq_mul, mul_assoc, Units.inv_mul, mul_one]

end Matching

end Finsupp
