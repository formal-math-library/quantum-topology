/-
Every acyclic based complex has a simple stabilization.
-/
import Canon.Lemmas.KTheory.ScaledSimple

/-!
# Existence of simple stabilizations

Let `C` be a based chain complex over a ring `R` whose right modules have the invariant basis
number property.  If `C` is acyclic, then there are simple complexes `E`, `F` and a chain
isomorphism `E ≅ C ⊕ F` of equal ranks (`BasedChainComplex.nonempty_simpleStabilization`):
part (2) of Theorem 11.14 of Davis and Kirk.  Together with
`BasedChainComplex.SimpleStabilization.exists_d_eq` this says that the complexes with a simple
stabilization are exactly the acyclic ones
(`BasedChainComplex.nonempty_simpleStabilization_iff`, in terms of Mathlib's
`HomologicalComplex.Acyclic`), and with the independence of the stabilization that the torsion
of an acyclic based complex is well defined (`BasedChainComplex.existsUnique_torsion`).

The proof follows the source.  By induction on the degree the images `B_i` of the differentials
are stably free, `B_i × R^{l i} ≃ R^{k i}`: the sequence `0 → B_{i+1} → C_i → B_i → 0` is exact
and `B_i` is projective, so it splits.  The isomorphism in degree `n` is then
`R^{k n} × R^{k (n+1)} ≃ (B_n × R^{l n}) × (B_{n+1} × R^{l (n+1)}) ≃ C_n × (R^{l n} × R^{l (n+1)})`.
-/

universe u

open CategoryTheory

namespace BasedChainComplex

section Equivs

variable {S : Type*} [Ring S]

/-- A module `M` with `M × S^q ≃ S^p` is projective. -/
theorem projective_of_prod_equiv {M : Type*} [AddCommGroup M] [Module S M] {p q : ℕ}
    (e : (M × (Fin q → S)) ≃ₗ[S] (Fin p → S)) : Module.Projective S M :=
  haveI : Module.Projective S (M × (Fin q → S)) := Module.Projective.of_equiv e.symm
  Module.Projective.of_split (LinearMap.inl S M (Fin q → S)) (LinearMap.fst S M (Fin q → S))
    (LinearMap.fst_comp_inl S M (Fin q → S))

/-- The linear equivalence `S^p × S^q ≃ S^{p + q}`. -/
noncomputable def finProdEquiv (S : Type*) [Ring S] (p q : ℕ) :
    ((Fin p → S) × (Fin q → S)) ≃ₗ[S] (Fin (p + q) → S) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin p) (Fin q) S S).symm.trans
    (LinearEquiv.funCongrLeft S S finSumFinEquiv.symm)

/-- Over a ring with invariant basis number, a linear equivalence
`S^a × S^b ≃ X × (S^c × S^d)` with `X` free of rank `r` forces `a + b = r + (c + d)`. -/
theorem add_eq_add_of_equiv [InvariantBasisNumber S] {X : Type*} [AddCommGroup X] [Module S X]
    {a b c d r : ℕ} (B : Module.Basis (Fin r) S X)
    (e : ((Fin a → S) × (Fin b → S)) ≃ₗ[S] (X × ((Fin c → S) × (Fin d → S)))) :
    a + b = r + (c + d) := by
  have h := card_eq_of_linearEquiv S ((finProdEquiv S a b).symm.trans
    (e.trans ((B.equivFun.prodCongr (finProdEquiv S c d)).trans (finProdEquiv S r (c + d)))))
  simpa only [Fintype.card_fin] using h

variable {A A' B B' V V' X : Type*} [AddCommGroup A] [Module S A] [AddCommGroup A'] [Module S A']
  [AddCommGroup B] [Module S B] [AddCommGroup B'] [Module S B'] [AddCommGroup V] [Module S V]
  [AddCommGroup V'] [Module S V'] [AddCommGroup X] [Module S X]

/-- From `Θ : V × B ≃ A`, `Θ' : V' × B' ≃ A'` and `σ : V' × V ≃ X`, the linear equivalence
`A × A' ≃ (V × B) × (V' × B') ≃ (V' × V) × (B × B') ≃ X × (B × B')`. -/
noncomputable def stabEquiv (Θ : (V × B) ≃ₗ[S] A) (Θ' : (V' × B') ≃ₗ[S] A')
    (σ : (V' × V) ≃ₗ[S] X) : (A × A') ≃ₗ[S] (X × (B × B')) :=
  (Θ.symm.prodCongr Θ'.symm).trans <| (LinearEquiv.prodProdProdComm S V B V' B').trans <|
    ((LinearEquiv.prodComm S V V').prodCongr (LinearEquiv.refl S (B × B'))).trans
      (σ.prodCongr (LinearEquiv.refl S (B × B')))

/-- The value of the linear equivalence `A × A' ≃ X × (B × B')`. -/
theorem stabEquiv_apply (Θ : (V × B) ≃ₗ[S] A) (Θ' : (V' × B') ≃ₗ[S] A') (σ : (V' × V) ≃ₗ[S] X)
    (a : A) (a' : A') :
    stabEquiv Θ Θ' σ (a, a') =
      (σ ((Θ'.symm a').1, (Θ.symm a).1), ((Θ.symm a).2, (Θ'.symm a').2)) := rfl

end Equivs

variable {R : Type u} [Ring R] (C : BasedChainComplex R)

/-- A based complex in which every cycle is a boundary is exact at the middle of any three
consecutive degrees. -/
theorem exists_d_eq_of_forall
    (hC : ∀ (n : ℤ) (x : C.complex.X (n + 1)), (C.complex.d (n + 1) n).hom x = 0 →
      ∃ y : C.complex.X (n + 1 + 1), (C.complex.d (n + 1 + 1) (n + 1)).hom y = x)
    (i j k : ℤ) (hij : i = j + 1) (hjk : j = k + 1) (x : C.complex.X j)
    (hx : (C.complex.d j k).hom x = 0) : ∃ y : C.complex.X i, (C.complex.d i j).hom y = x := by
  subst hij hjk
  exact hC k x hx

/-- The image of the differential out of a degree of rank zero is trivial. -/
theorem subsingleton_range_d (i j : ℤ) (hi : C.rank i = 0) :
    Subsingleton (LinearMap.range (C.complex.d i j).hom) := by
  have : IsEmpty (Fin (C.rank i)) := by rw [hi]; infer_instance
  have h0 : ∀ x : C.complex.X i, x = 0 := fun x =>
    (C.basis i).repr.injective (Subsingleton.elim _ _)
  refine ⟨fun a b => Subtype.ext ?_⟩
  obtain ⟨x, hx⟩ := a.2
  obtain ⟨y, hy⟩ := b.2
  rw [← hx, ← hy, h0 x, h0 y]

/-- In an acyclic based complex, a projective image `B_k` of the differential `C_j → C_k` splits
`C_j`: there is a linear equivalence `σ : B_j × B_k ≃ C_j` restricting to the inclusion on `B_j`
and such that the differential of `σ (z, w)` is `w`. -/
theorem exists_splitting
    (hC : ∀ (n : ℤ) (x : C.complex.X (n + 1)), (C.complex.d (n + 1) n).hom x = 0 →
      ∃ y : C.complex.X (n + 1 + 1), (C.complex.d (n + 1 + 1) (n + 1)).hom y = x)
    (i j k : ℤ) (hij : i = j + 1) (hjk : j = k + 1)
    [Module.Projective Rᵐᵒᵖ (LinearMap.range (C.complex.d j k).hom)] :
    ∃ σ : (LinearMap.range (C.complex.d i j).hom × LinearMap.range (C.complex.d j k).hom)
        ≃ₗ[Rᵐᵒᵖ] C.complex.X j,
      (∀ z : LinearMap.range (C.complex.d i j).hom, σ (z, 0) = z) ∧
        ∀ (z : LinearMap.range (C.complex.d i j).hom)
          (w : LinearMap.range (C.complex.d j k).hom), (C.complex.d j k).hom (σ (z, w)) = w := by
  obtain ⟨τ, hτ⟩ := Module.projective_lifting_property (C.complex.d j k).hom.rangeRestrict
    LinearMap.id (LinearMap.surjective_rangeRestrict _)
  have hτ' : ∀ w : LinearMap.range (C.complex.d j k).hom, (C.complex.d j k).hom (τ w) = w :=
    fun w => congrArg Subtype.val (LinearMap.congr_fun hτ w)
  have hdd : ∀ z : LinearMap.range (C.complex.d i j).hom, (C.complex.d j k).hom z = 0 := by
    intro z
    obtain ⟨y, hy⟩ := z.2
    rw [← hy, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, C.complex.d_comp_d,
      ModuleCat.hom_zero, LinearMap.zero_apply]
  let g : (LinearMap.range (C.complex.d i j).hom × LinearMap.range (C.complex.d j k).hom)
      →ₗ[Rᵐᵒᵖ] C.complex.X j := (LinearMap.range (C.complex.d i j).hom).subtype.coprod τ
  have hg : ∀ z w, g (z, w) = (z : C.complex.X j) + τ w := fun z w => rfl
  have hdg : ∀ z w, (C.complex.d j k).hom (g (z, w)) = w := fun z w => by
    rw [hg, map_add, hdd, hτ', zero_add]
  have hinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨z, w⟩ hzw
    have hw : w = 0 := Subtype.ext ((hdg z w).symm.trans (by rw [hzw, map_zero]; rfl))
    subst hw
    have hz : z = 0 := Subtype.ext (by
      have := hg z 0
      rw [hzw, map_zero, add_zero] at this
      exact this.symm)
    rw [hz]
    rfl
  have hsurj : Function.Surjective g := by
    intro x
    have hx : (C.complex.d j k).hom (x - τ ((C.complex.d j k).hom.rangeRestrict x)) = 0 := by
      rw [map_sub, hτ']
      exact sub_self _
    obtain ⟨y, hy⟩ := C.exists_d_eq_of_forall hC i j k hij hjk _ hx
    refine ⟨(⟨_, y, hy⟩, (C.complex.d j k).hom.rangeRestrict x), ?_⟩
    rw [hg]
    exact sub_add_cancel _ _
  refine ⟨LinearEquiv.ofBijective g ⟨hinj, hsurj⟩, fun z => ?_, fun z w => hdg z w⟩
  show g (z, 0) = z
  rw [hg, map_zero, add_zero]

/-- In an acyclic based complex the image of every differential is stably free: for every
degree `i` there are `p`, `q` with `B × R^q ≃ R^p`, `B` the image of the differential out of
degree `i`; and `p = q = 0` if `C_i` has rank zero. -/
theorem exists_range_d_equiv
    (hC : ∀ (n : ℤ) (x : C.complex.X (n + 1)), (C.complex.d (n + 1) n).hom x = 0 →
      ∃ y : C.complex.X (n + 1 + 1), (C.complex.d (n + 1 + 1) (n + 1)).hom y = x) (i : ℤ) :
    ∃ p q : ℕ, (∀ j : ℤ, i = j + 1 → Nonempty ((LinearMap.range (C.complex.d i j).hom ×
      (Fin q → Rᵐᵒᵖ)) ≃ₗ[Rᵐᵒᵖ] (Fin p → Rᵐᵒᵖ))) ∧ (C.rank i = 0 → p = 0 ∧ q = 0) := by
  have h0 : ∀ i : ℤ, C.rank i = 0 → ∀ j : ℤ, Nonempty ((LinearMap.range (C.complex.d i j).hom ×
      (Fin 0 → Rᵐᵒᵖ)) ≃ₗ[Rᵐᵒᵖ] (Fin 0 → Rᵐᵒᵖ)) := fun i hi j => by
    have := C.subsingleton_range_d i j hi
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  by_cases hi : C.rank i = 0
  · exact ⟨0, 0, fun j _ => h0 i hi j, fun _ => ⟨rfl, rfl⟩⟩
  obtain ⟨a, ha⟩ := C.finite_support.bddBelow
  have hia : a - 1 ≤ i := by
    have := ha (Function.mem_support.2 hi)
    omega
  suffices h : ∃ p q : ℕ, ∀ j : ℤ, i = j + 1 → Nonempty
      ((LinearMap.range (C.complex.d i j).hom × (Fin q → Rᵐᵒᵖ)) ≃ₗ[Rᵐᵒᵖ] (Fin p → Rᵐᵒᵖ)) by
    obtain ⟨p, q, hpq⟩ := h
    exact ⟨p, q, hpq, fun h => absurd h hi⟩
  clear hi
  induction i, hia using Int.leInduction with
  | base =>
    refine ⟨0, 0, fun j _ => h0 _ ?_ j⟩
    by_contra h
    have := ha (Function.mem_support.2 h)
    omega
  | succ n hn ih =>
    obtain ⟨p, q, hpq⟩ := ih
    obtain ⟨Θ⟩ := hpq (n - 1) (by ring)
    have := projective_of_prod_equiv Θ
    obtain ⟨σ, -, -⟩ := C.exists_splitting hC (n + 1) n (n - 1) rfl (by ring)
    refine ⟨C.rank n + q, p, fun j hj => ?_⟩
    obtain rfl : j = n := by omega
    exact ⟨((LinearEquiv.refl Rᵐᵒᵖ _).prodCongr Θ.symm).trans
      ((LinearEquiv.prodAssoc Rᵐᵒᵖ _ _ _).symm.trans
        (((σ.trans (C.basis j).equivFun).prodCongr (LinearEquiv.refl Rᵐᵒᵖ _)).trans
          (finProdEquiv Rᵐᵒᵖ _ _)))⟩

/-- **Existence of a simple stabilization** (Davis–Kirk, Theorem 11.14 (2)): over a ring whose
right modules have the invariant basis number property, a based complex in which every cycle is
a boundary has a simple stabilization. -/
theorem nonempty_simpleStabilization [InvariantBasisNumber Rᵐᵒᵖ]
    (hC : ∀ (n : ℤ) (x : C.complex.X (n + 1)), (C.complex.d (n + 1) n).hom x = 0 →
      ∃ y : C.complex.X (n + 1 + 1), (C.complex.d (n + 1 + 1) (n + 1)).hom y = x) :
    Nonempty C.SimpleStabilization := by
  choose k l hΘ hkl using C.exists_range_d_equiv hC
  have hk : (Function.support k).Finite := C.finite_support.subset fun i hi => by
    simp only [Function.mem_support, ne_eq] at hi ⊢
    exact fun h => hi (hkl i h).1
  have hl : (Function.support l).Finite := C.finite_support.subset fun i hi => by
    simp only [Function.mem_support, ne_eq] at hi ⊢
    exact fun h => hi (hkl i h).2
  have Θ : ∀ i j : ℤ, i = j + 1 → ((LinearMap.range (C.complex.d i j).hom ×
      (Fin (l i) → Rᵐᵒᵖ)) ≃ₗ[Rᵐᵒᵖ] (Fin (k i) → Rᵐᵒᵖ)) := fun i j h => (hΘ i j h).some
  have hσ : ∀ i j m : ℤ, i = j + 1 → j = m + 1 →
      ∃ σ : (LinearMap.range (C.complex.d i j).hom × LinearMap.range (C.complex.d j m).hom)
          ≃ₗ[Rᵐᵒᵖ] C.complex.X j,
        (∀ z : LinearMap.range (C.complex.d i j).hom, σ (z, 0) = z) ∧
          ∀ (z : LinearMap.range (C.complex.d i j).hom)
            (w : LinearMap.range (C.complex.d j m).hom),
            (C.complex.d j m).hom (σ (z, w)) = w := fun i j m hij hjm => by
    have := projective_of_prod_equiv (Θ j m hjm)
    exact C.exists_splitting hC i j m hij hjm
  choose σ hσ0 hσd using hσ
  let Φ : ∀ i j m : ℤ, i = j + 1 → j = m + 1 →
      (((Fin (k j) → Rᵐᵒᵖ) × (Fin (k i) → Rᵐᵒᵖ)) ≃ₗ[Rᵐᵒᵖ]
        (C.complex.X j × ((Fin (l j) → Rᵐᵒᵖ) × (Fin (l i) → Rᵐᵒᵖ)))) :=
    fun i j m hij hjm => stabEquiv (Θ j m hjm) (Θ i j hij) (σ i j m hij hjm)
  have key : ∀ (i j m m' n : ℤ) (hij : i = j + 1) (hjm : j = m + 1) (hjm' : j = m' + 1)
      (hmn : m = n + 1) (x : Fin (k j) → Rᵐᵒᵖ) (y : Fin (k i) → Rᵐᵒᵖ),
      Φ j m n hjm hmn (0, x) = ((C.complex.d j m).hom (Φ i j m' hij hjm' (x, y)).1,
        (0, (Φ i j m' hij hjm' (x, y)).2.1)) := by
    intro i j m m' n hij hjm hjm' hmn x y
    obtain rfl : m = m' := by omega
    show stabEquiv (Θ m n hmn) (Θ j m hjm) (σ j m n hjm hmn) (0, x) =
      ((C.complex.d j m).hom (stabEquiv (Θ j m hjm) (Θ i j hij) (σ i j m hij hjm) (x, y)).1,
        (0, (stabEquiv (Θ j m hjm) (Θ i j hij) (σ i j m hij hjm) (x, y)).2.1))
    rw [stabEquiv_apply, stabEquiv_apply, hσd, map_zero, Prod.fst_zero, Prod.snd_zero, hσ0]
  refine ⟨⟨k, hk, l, hl, HomologicalComplex.Hom.isoOfComponents
    (fun n => (Φ (n + 1) n (n - 1) rfl (by ring)).toModuleIso) (fun i j hij => ?_),
    fun n => add_eq_add_of_equiv (C.basis n) (Φ (n + 1) n (n - 1) rfl (by ring))⟩⟩
  obtain rfl : i = j + 1 := hij.symm
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨x, y⟩ := x
  have h1 := simple_d_apply (R := R) k hk j x y
  have h2 := key (j + 1 + 1) (j + 1) j (j + 1 - 1) (j - 1) rfl rfl (by ring) (by ring) x y
  have h3 := simple_d_apply (R := R) l hl j
    (Φ (j + 1 + 1) (j + 1) (j + 1 - 1) rfl (by ring) (x, y)).2.1
    (Φ (j + 1 + 1) (j + 1) (j + 1 - 1) rfl (by ring) (x, y)).2.2
  show ((C.complex.d (j + 1) j).hom (Φ (j + 1 + 1) (j + 1) (j + 1 - 1) rfl (by ring) (x, y)).1,
    ((simple (R := R) l hl).complex.d (j + 1) j).hom
      (Φ (j + 1 + 1) (j + 1) (j + 1 - 1) rfl (by ring) (x, y)).2) =
    Φ (j + 1) j (j - 1) rfl (by ring) (((simple (R := R) k hk).complex.d (j + 1) j).hom (x, y))
  rw [h1, h2]
  exact congrArg (Prod.mk _) h3

/-- A based complex is acyclic, that is exact in every degree, if and only if every cycle is a
boundary. -/
theorem acyclic_iff_forall_exists_d_eq :
    C.complex.Acyclic ↔ ∀ (n : ℤ) (x : C.complex.X (n + 1)),
      (C.complex.d (n + 1) n).hom x = 0 →
        ∃ y : C.complex.X (n + 1 + 1), (C.complex.d (n + 1 + 1) (n + 1)).hom y = x := by
  rw [HomologicalComplex.acyclic_iff]
  constructor
  · intro h n
    have h1 := h (n + 1)
    rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff] at h1
    exact h1
  · intro h m
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    rw [HomologicalComplex.exactAt_iff' _ (j + 1 + 1) (j + 1) j (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    exact h j

/-- Over a ring whose right modules have the invariant basis number property, an acyclic based
complex has a simple stabilization (Davis–Kirk, Theorem 11.14 (2)). -/
theorem nonempty_simpleStabilization_of_acyclic [InvariantBasisNumber Rᵐᵒᵖ]
    (hC : C.complex.Acyclic) : Nonempty C.SimpleStabilization :=
  C.nonempty_simpleStabilization (C.acyclic_iff_forall_exists_d_eq.1 hC)

/-- Over a ring whose right modules have the invariant basis number property, the based
complexes with a simple stabilization are exactly the acyclic ones. -/
theorem nonempty_simpleStabilization_iff [InvariantBasisNumber Rᵐᵒᵖ] :
    Nonempty C.SimpleStabilization ↔ C.complex.Acyclic :=
  ⟨fun ⟨s⟩ => s.acyclic, C.nonempty_simpleStabilization_of_acyclic⟩

/-- Over a ring whose right modules have the invariant basis number property, the torsion of an
acyclic based complex is well defined: simple stabilizations exist, and they all give the same
element of `K̄₁` (Davis–Kirk, Theorem 11.14 (2) and (3)). -/
theorem existsUnique_torsion [InvariantBasisNumber Rᵐᵒᵖ] (hC : C.complex.Acyclic) :
    ∃! t : AlgebraicKTheory.ReducedK₁ R,
      ∀ s : C.SimpleStabilization, isoTorsion s.iso s.rank_eq = t := by
  obtain ⟨s₀⟩ := C.nonempty_simpleStabilization_of_acyclic hC
  exact ⟨isoTorsion s₀.iso s₀.rank_eq, fun s => isoTorsion_eq_of_simpleStabilization C s s₀,
    fun t ht => (ht s₀).symm⟩

end BasedChainComplex
