/-
A quasi-isomorphism of the monomial models induces an isomorphism of the minus grid homologies.
-/
import Canon.Lemmas.Grid.MonomialModel
import Canon.Lemmas.Grid.VariableHomotopy
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The map induced on the minus grid homology by a quasi-isomorphism

Let `G` and `G'` be grid diagrams, possibly of different grid numbers, and let `φ` be a linear
map between the free modules on their generators `U^m x` that commutes or anticommutes with the
differentials of the associated graded complexes and is bijective on homology.  This file shows
that `φ` induces an additive isomorphism of the minus homology modules
(`Grid.Diagram.exists_minusHomology_addEquiv_of_quasiIso`).  If `φ` carries multiplication by
the variable of a column `m i` of `G` to multiplication by the variable of a column `m' i` of
`G'`, the isomorphism carries the action of a polynomial in the variables of the columns `m i`
to the action of the same polynomial in the variables of the columns `m' i`; and if `φ` carries
the generators of each bidegree into the span of the generators of the corresponding bidegree,
the isomorphism maps each summand of the minus homology onto the corresponding summand.

The two modules are modules over different polynomial rings, so the isomorphism is one of
additive groups.  Two general facts are used: an additive map that is bijective on homology
induces an additive isomorphism of the homologies (`Grid.exists_addEquiv_endHomology`), and an
additive isomorphism that maps the summands of a direct sum decomposition into the summands of
another one maps them onto these (`Grid.map_eq_of_isInternal_of_le`).
-/

open MonomialGenerators

namespace Grid

/-- An additive map between two modules with endomorphisms that carries cycles to cycles and
boundaries to boundaries, and that is injective and surjective on homology, induces an additive
isomorphism of the homologies: the class of a cycle `z` goes to the class of its image. -/
theorem exists_addEquiv_endHomology {R R' V V' : Type*} [Ring R] [Ring R'] [AddCommGroup V]
    [Module R V] [AddCommGroup V'] [Module R' V'] (D : V →ₗ[R] V) (D' : V' →ₗ[R'] V')
    (f : V →+ V') (hcyc : ∀ v, D v = 0 → D' (f v) = 0)
    (hbd : ∀ v, f (D v) ∈ LinearMap.range D')
    (hinj : ∀ v, D v = 0 → f v ∈ LinearMap.range D' → v ∈ LinearMap.range D)
    (hsurj : ∀ v', D' v' = 0 → ∃ v, D v = 0 ∧ v' - f v ∈ LinearMap.range D') :
    ∃ Φ : endHomology D ≃+ endHomology D',
      ∀ (z : ↥(LinearMap.ker D)) (hz : f z ∈ LinearMap.ker D'),
        Φ (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨f z, hz⟩ := by
  have hker : ∀ z : ↥(LinearMap.ker D), f z ∈ LinearMap.ker D' := fun z =>
    LinearMap.mem_ker.2 (hcyc z (LinearMap.mem_ker.1 z.2))
  let g : ↥(LinearMap.ker D) →+ endHomology D' :=
    { toFun := fun z => Submodule.Quotient.mk ⟨f z, hker z⟩
      map_zero' := by
        rw [← Submodule.Quotient.mk_zero]
        congr 1
        ext1
        simp
      map_add' := fun z w => by
        rw [← Submodule.Quotient.mk_add]
        congr 1
        ext1
        simp }
  have hg : ∀ z ∈ ((LinearMap.range D).comap (LinearMap.ker D).subtype).toAddSubgroup,
      g z = 0 := by
    intro z hz
    obtain ⟨w, hw⟩ : (z : V) ∈ LinearMap.range D := hz
    change Submodule.Quotient.mk (⟨f z, hker z⟩ : ↥(LinearMap.ker D')) = 0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
    change f (z : V) ∈ LinearMap.range D'
    rw [← hw]
    exact hbd w
  let Φ₀ : endHomology D →+ endHomology D' := QuotientAddGroup.lift _ g hg
  have hΦ₀ : ∀ z : ↥(LinearMap.ker D),
      Φ₀ (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨f z, hker z⟩ := fun z => rfl
  have hbij : Function.Bijective Φ₀ := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro ξ hξ
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
      rw [hΦ₀, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
        Submodule.subtype_apply] at hξ
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
      exact hinj z (LinearMap.mem_ker.1 z.2) hξ
    · intro ξ'
      obtain ⟨z', rfl⟩ := Submodule.Quotient.mk_surjective _ ξ'
      obtain ⟨v, hv, hv'⟩ := hsurj z' (LinearMap.mem_ker.1 z'.2)
      refine ⟨Submodule.Quotient.mk ⟨v, LinearMap.mem_ker.2 hv⟩, ?_⟩
      rw [hΦ₀, eq_comm, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply]
      exact hv'
  exact ⟨AddEquiv.ofBijective Φ₀ hbij, fun z hz => rfl⟩

/-- An additive isomorphism that maps each summand of an internal direct sum decomposition into
a summand of an internal direct sum decomposition of the target, different summands going into
different summands, maps each summand onto the corresponding one. -/
theorem map_eq_of_isInternal_of_le {A B I J : Type*} [AddCommGroup A] [AddCommGroup B]
    [DecidableEq I] [DecidableEq J] (Φ : A ≃+ B) (τ : I → J) (hτ : Function.Injective τ)
    (P : I → AddSubgroup A) (Q : J → AddSubgroup B) (hP : DirectSum.IsInternal P)
    (hQ : DirectSum.IsInternal Q) (h : ∀ i, (P i).map Φ.toAddMonoidHom ≤ Q (τ i)) (i : I) :
    (P i).map Φ.toAddMonoidHom = Q (τ i) := by
  refine le_antisymm (h i) fun b hb => ?_
  have htop : ∀ a : A, a ∈ ⨆ j, P j := by
    intro a
    obtain ⟨x, rfl⟩ := hP.surjective a
    exact dfinsuppSumAddHom_mem _ x _ fun j _ => AddSubgroup.mem_iSup_of_mem j (x j).2
  have hb' : b ∈ (P i).map Φ.toAddMonoidHom ⊔
      ⨆ (j) (_ : j ≠ i), (P j).map Φ.toAddMonoidHom := by
    rw [← iSup_split_single (fun j => (P j).map Φ.toAddMonoidHom) i, ← AddSubgroup.map_iSup]
    exact ⟨Φ.symm b, htop _, Φ.apply_symm_apply b⟩
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := AddSubgroup.mem_sup.1 hb'
  have hb₂' : b₂ ∈ ⨆ (j') (_ : j' ≠ τ i), Q j' := by
    refine (iSup₂_le fun j hj => ?_ : (⨆ (j) (_ : j ≠ i), (P j).map Φ.toAddMonoidHom) ≤
      ⨆ (j') (_ : j' ≠ τ i), Q j') hb₂
    exact (h j).trans (le_iSup₂_of_le (τ j) (hτ.ne hj) le_rfl)
  have hb₂Q : b₂ ∈ Q (τ i) := by
    have h1 := (Q (τ i)).sub_mem hb (h i hb₁)
    rwa [add_sub_cancel_left] at h1
  have hzero : b₂ = 0 :=
    AddSubgroup.disjoint_def.1 (hQ.addSubgroup_iSupIndep (τ i)) hb₂Q hb₂'
  rw [hzero, add_zero]
  exact hb₁

namespace Diagram

variable {n n' l : ℕ} {k : Type*} [CommRing k]

/-- A `k`-linear map between the free modules over the polynomial rings on the grid states of
two grid diagrams that carries multiplication by the variable of the column `m i` to
multiplication by the variable of the column `m' i` carries multiplication by a polynomial in
the variables of the columns `m i` to multiplication by the same polynomial in the variables
of the columns `m' i`. -/
theorem map_rename_smul_of_map_X_smul {m : Fin l → Fin n} {m' : Fin l → Fin n'}
    (ψ : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) →ₗ[k]
      (Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') k))
    (hψ : ∀ i w, ψ ((MvPolynomial.X (m i) : MvPolynomial (Fin n) k) • w) =
      (MvPolynomial.X (m' i) : MvPolynomial (Fin n') k) • ψ w)
    (p : MvPolynomial (Fin l) k) (w : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) :
    ψ (MvPolynomial.rename m p • w) = MvPolynomial.rename m' p • ψ w := by
  induction p using MvPolynomial.induction_on generalizing w with
  | C a =>
    rw [MvPolynomial.rename_C, MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq,
      ← MvPolynomial.algebraMap_eq, algebraMap_smul, algebraMap_smul, map_smul]
  | add p q hp hq => rw [map_add, map_add, add_smul, add_smul, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X, mul_smul, mul_smul, hp,
      hψ]

/-- **The minus half of the core lemma.**  Let `φ` be a linear map from the free module on the
generators `U^m x` of `G` to that of `G'` which commutes or anticommutes with the differentials
of the associated graded complexes, carries multiplication by the variable of the column `m i`
to multiplication by the variable of `m' i`, carries the generators of bidegree `(d, s ∘ e)`
into the span of the generators of bidegree `(d, s ∘ e')`, and is bijective on homology.  Then
there is an additive isomorphism of the minus homologies that carries the action of a
polynomial in the variables of the columns `m i` to the action of the same polynomial in the
variables of the columns `m' i`, and the summand of bidegree `(d, s ∘ e)` onto the summand of
bidegree `(d, s ∘ e')`. -/
theorem exists_minusHomology_addEquiv_of_quasiIso {G : Diagram n} {G' : Diagram n'}
    {m : Fin l → Fin n} {m' : Fin l → Fin n'}
    (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB n' → ℤˣ}
    (hS : IsSignFunction k S) (hS' : IsSignFunction k S')
    (φ : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ k))
    (hφd : φ ∘ₗ G.blockedBoundary k S ∅ = G'.blockedBoundary k S' ∅ ∘ₗ φ ∨
      φ ∘ₗ G.blockedBoundary k S ∅ = -(G'.blockedBoundary k S' ∅ ∘ₗ φ))
    (hφU : ∀ i, φ ∘ₗ mulVar k (Equiv.Perm (Fin n)) (m i) =
      mulVar k (Equiv.Perm (Fin n')) (m' i) ∘ₗ φ)
    (hφdeg : ∀ (d : ℤ) (s : Fin l → ℚ), ∀ c ∈ G.gradedPiece k ∅ d (fun c => s (e c)),
      φ c ∈ G'.gradedPiece k ∅ d (fun c => s (e' c)))
    (hinj : ∀ c, G.blockedBoundary k S ∅ c = 0 →
      φ c ∈ LinearMap.range (G'.blockedBoundary k S' ∅) →
        c ∈ LinearMap.range (G.blockedBoundary k S ∅))
    (hsurj : ∀ c', G'.blockedBoundary k S' ∅ c' = 0 →
      ∃ c, G.blockedBoundary k S ∅ c = 0 ∧
        c' - φ c ∈ LinearMap.range (G'.blockedBoundary k S' ∅)) :
    ∃ Φ : G.minusHomology k S ≃+ G'.minusHomology k S',
      (∀ (p : MvPolynomial (Fin l) k) (h : G.minusHomology k S),
        Φ (MvPolynomial.rename m p • h) = MvPolynomial.rename m' p • Φ h) ∧
      ∀ (d : ℤ) (s : Fin l → ℚ),
        (G.minusHomologyPiece k S d (fun c => s (e c))).map Φ.toAddMonoidHom =
          G'.minusHomologyPiece k S' d (fun c => s (e' c)) := by
  classical
  have hD : G.minusDifferential k S = G.gradedDifferential k S := G.minusDifferential_eq k S hS
  have hD' : G'.minusDifferential k S' = G'.gradedDifferential k S' :=
    G'.minusDifferential_eq k S' hS'
  -- the map on the free modules over the polynomial rings
  let ψ : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) →ₗ[k]
      (Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') k) :=
    (monomialEquiv n' k).toLinearMap ∘ₗ φ ∘ₗ (monomialEquiv n k).symm.toLinearMap
  have hψ : ∀ v, ψ (monomialEquiv n k v) = monomialEquiv n' k (φ v) := fun v => by
    simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  -- it commutes or anticommutes with the differentials
  have hψd : ∀ w, ψ (G.minusDifferential k S w) = G'.minusDifferential k S' (ψ w) ∨
      ψ (G.minusDifferential k S w) = -G'.minusDifferential k S' (ψ w) := by
    intro w
    obtain ⟨v, rfl⟩ := (monomialEquiv n k).surjective w
    rw [hD, hD', ← G.monomialEquiv_blockedBoundary k S, hψ, hψ,
      ← G'.monomialEquiv_blockedBoundary k S']
    rcases hφd with h | h
    · left
      exact congrArg _ (LinearMap.congr_fun h v)
    · right
      rw [← map_neg]
      exact congrArg _ (LinearMap.congr_fun h v)
  have hcyc : ∀ w, G.minusDifferential k S w = 0 → G'.minusDifferential k S' (ψ w) = 0 := by
    intro w hw
    rcases hψd w with h | h
    · rw [← h, hw, map_zero]
    · rw [← neg_eq_iff_eq_neg.2 h, hw, map_zero, neg_zero]
  have hbd : ∀ w, ψ (G.minusDifferential k S w) ∈
      LinearMap.range (G'.minusDifferential k S') := by
    intro w
    rcases hψd w with h | h
    · exact ⟨ψ w, h.symm⟩
    · exact ⟨-ψ w, by rw [map_neg, h]⟩
  have hinj' : ∀ w, G.minusDifferential k S w = 0 →
      ψ w ∈ LinearMap.range (G'.minusDifferential k S') →
        w ∈ LinearMap.range (G.minusDifferential k S) := by
    intro w hw hψw
    obtain ⟨v, rfl⟩ := (monomialEquiv n k).surjective w
    rw [hD, ← G.monomialEquiv_blockedBoundary k S, LinearEquiv.map_eq_zero_iff] at hw
    obtain ⟨y, hy⟩ := hψw
    obtain ⟨y, rfl⟩ := (monomialEquiv n' k).surjective y
    rw [hD', ← G'.monomialEquiv_blockedBoundary k S', hψ] at hy
    obtain ⟨b, hb⟩ := hinj v hw ⟨y, (monomialEquiv n' k).injective hy⟩
    exact ⟨monomialEquiv n k b, by rw [hD, ← G.monomialEquiv_blockedBoundary k S, hb]⟩
  have hsurj' : ∀ w', G'.minusDifferential k S' w' = 0 →
      ∃ w, G.minusDifferential k S w = 0 ∧
        w' - ψ w ∈ LinearMap.range (G'.minusDifferential k S') := by
    intro w' hw'
    obtain ⟨v', rfl⟩ := (monomialEquiv n' k).surjective w'
    rw [hD', ← G'.monomialEquiv_blockedBoundary k S', LinearEquiv.map_eq_zero_iff] at hw'
    obtain ⟨c, hc, b', hb'⟩ := hsurj v' hw'
    refine ⟨monomialEquiv n k c, ?_, monomialEquiv n' k b', ?_⟩
    · rw [hD, ← G.monomialEquiv_blockedBoundary k S, hc, map_zero]
    · rw [hD', ← G'.monomialEquiv_blockedBoundary k S', hb', hψ, map_sub]
  -- the map on homology
  obtain ⟨Φ, hΦ⟩ := exists_addEquiv_endHomology (G.minusDifferential k S)
    (G'.minusDifferential k S') ψ.toAddMonoidHom hcyc hbd hinj' hsurj'
  -- the variables
  have hψX : ∀ i w, ψ ((MvPolynomial.X (m i) : MvPolynomial (Fin n) k) • w) =
      (MvPolynomial.X (m' i) : MvPolynomial (Fin n') k) • ψ w := by
    intro i w
    obtain ⟨v, rfl⟩ := (monomialEquiv n k).surjective w
    rw [← monomialEquiv_mulVar, hψ, hψ, ← monomialEquiv_mulVar]
    exact congrArg _ (LinearMap.congr_fun (hφU i) v)
  -- the bidegrees
  have hψdeg : ∀ (d : ℤ) (t : G.Component → ℚ), ∀ w ∈ G.bigradedPiece k d t,
      ψ w ∈ G'.bigradedPiece k d (fun c' => t (e.symm (e' c'))) := by
    intro d t w hw
    obtain ⟨v, rfl⟩ := (monomialEquiv n k).surjective w
    rw [← G.mem_gradedPiece_iff_monomialEquiv_mem k d t] at hw
    rw [hψ, ← G'.mem_gradedPiece_iff_monomialEquiv_mem k d]
    have ht : (fun c => (fun i => t (e.symm i)) (e c)) = t := by
      funext c
      simp
    have h := hφdeg d (fun i => t (e.symm i)) v (by rw [ht]; exact hw)
    exact h
  have hker : ∀ z : ↥(LinearMap.ker (G.minusDifferential k S)),
      ψ.toAddMonoidHom z ∈ LinearMap.ker (G'.minusDifferential k S') := fun z =>
    LinearMap.mem_ker.2 (hcyc z (LinearMap.mem_ker.1 z.2))
  have hequiv : ∀ (p : MvPolynomial (Fin l) k) (h : endHomology (G.minusDifferential k S)),
      Φ (MvPolynomial.rename m p • h) = MvPolynomial.rename m' p • Φ h := by
    intro p h
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ h
    rw [← Submodule.Quotient.mk_smul, hΦ z (hker z), hΦ _ (hker _),
      ← Submodule.Quotient.mk_smul]
    congr 1
    ext1
    exact map_rename_smul_of_map_X_smul ψ hψX p z
  have hτ : Function.Injective (fun g : ℤ × (G.Component → ℚ) =>
      ((g.1, fun c' => g.2 (e.symm (e' c'))) : ℤ × (G'.Component → ℚ))) := by
    intro g g₂ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (show ((g.1, fun c' => g.2 (e.symm (e' c'))) :
      ℤ × (G'.Component → ℚ)) = (g₂.1, fun c' => g₂.2 (e.symm (e' c'))) from h)
    refine Prod.ext h1 (funext fun c => ?_)
    have h3 := congrFun h2 (e'.symm (e c))
    simpa using h3
  have hle : ∀ g : ℤ × (G.Component → ℚ),
      (endHomologyClasses (G.minusDifferential k S)
        (G.bigradedPiece k g.1 g.2).toAddSubgroup).map Φ.toAddMonoidHom ≤
        endHomologyClasses (G'.minusDifferential k S')
          (G'.bigradedPiece k g.1 (fun c' => g.2 (e.symm (e' c')))).toAddSubgroup := by
    rintro g _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hz' : (z : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) ∈
        G.bigradedPiece k g.1 g.2 := hz
    have h2 : Φ (Submodule.Quotient.mk z) ∈ endHomologyClasses (G'.minusDifferential k S')
        (G'.bigradedPiece k g.1 (fun c' => g.2 (e.symm (e' c')))).toAddSubgroup := by
      rw [hΦ z (hker z)]
      exact mk_mem_endHomologyClasses _ _ _ (hψdeg g.1 g.2 z hz')
    exact h2
  have hpiece : ∀ (d : ℤ) (s : Fin l → ℚ),
      (endHomologyClasses (G.minusDifferential k S)
        (G.bigradedPiece k d (fun c => s (e c))).toAddSubgroup).map Φ.toAddMonoidHom =
        endHomologyClasses (G'.minusDifferential k S')
          (G'.bigradedPiece k d (fun c => s (e' c))).toAddSubgroup := by
    intro d s
    have key := map_eq_of_isInternal_of_le Φ _ hτ
      (fun g : ℤ × (G.Component → ℚ) => endHomologyClasses (G.minusDifferential k S)
        (G.bigradedPiece k g.1 g.2).toAddSubgroup)
      (fun g : ℤ × (G'.Component → ℚ) => endHomologyClasses (G'.minusDifferential k S')
        (G'.bigradedPiece k g.1 g.2).toAddSubgroup)
      (G.minusHomologyPiece_isInternal k S) (G'.minusHomologyPiece_isInternal k S') hle
      (d, fun c => s (e c))
    simpa using key
  exact ⟨Φ, hequiv, hpiece⟩

end Diagram

end Grid
