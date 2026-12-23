import Canon.Lemmas.LanglandsTheory.DetRatio.LatticeShrink
import Canon.Lemmas.LanglandsTheory.DetRatio.SquareRatio
import Canon.Lemmas.LanglandsTheory.DetRatio.StageTransfer

/-!
# Ratios of a line at two exponents are carried into each other

For modules read in the classes at two exponents, with an identification of the kernels between
them that sends the classes of multiples to those of their partners, maps of top exterior powers
that are the ratios of one map of the values of a line at the two exponents are carried into each
other by wedging.  It is checked on opens of the base on which the functions are jointly faithful
and the classes are free and commute with base change.

## Main results

* `LanglandsTheory.eq_of_forall_semilinearMap_eq`
* `LanglandsTheory.carriesWedge_of_isSquareRatio`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral
open Module exteriorPower

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

section Algebra

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S} {M N : Type u} [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module S N]

/-- A semilinear map after a linear one is semilinear, on exterior powers too. -/
theorem semilinearMap_map {M' : Type u} [AddCommGroup M'] [Module R M'] {n : ℕ} (g : M' →ₛₗ[σ] N)
    (p : M →ₛₗ[σ] N) (π : M →ₗ[R] M') (h : ∀ v, p v = g (π v)) (x : ⋀[R]^n M) :
    semilinearMap σ n g (exteriorPower.map n π x) = semilinearMap σ n p x := by
  induction (ιMulti_span R n M).ge (Submodule.mem_top (x := x)) using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [map_apply_ιMulti, semilinearMap_ιMulti, semilinearMap_ιMulti]
    exact congrArg _ (funext fun i => (h (v i)).symm)
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [map_smulₛₗ, hx]

/-- The pairing of extended forms with an image is the image of the pairing. -/
theorem pairingDual_semilinearMap {n : ℕ} (u : M →ₛₗ[σ] N) (f : Fin n → Module.Dual R M)
    (g : Fin n → Module.Dual S N) (h : ∀ j v, g j (u v) = σ (f j v)) (x : ⋀[R]^n M) :
    pairingDual S N n (ιMulti S n g) (semilinearMap σ n u x) =
      σ (pairingDual R M n (ιMulti R n f) x) := by
  induction (ιMulti_span R n M).ge (Submodule.mem_top (x := x)) using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [semilinearMap_ιMulti, pairingDual_ιMulti_ιMulti, pairingDual_ιMulti_ιMulti,
      RingHom.map_det]
    congr 1
    ext i j
    simp [h]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [map_smulₛₗ, hx]

/-- **Elements of the top exterior power are known on jointly faithful base changes.** -/
theorem eq_of_forall_semilinearMap_eq [Module.Finite R M] [Module.Projective R M] {n : ℕ}
    (hM : ∀ p, rankAtStalk (R := R) M p = n) {ι : Type*} {S' : ι → Type u} [∀ i, CommRing (S' i)]
    {σ' : ∀ i, R →+* S' i} {N' : ι → Type u} [∀ i, AddCommGroup (N' i)]
    [∀ i, Module (S' i) (N' i)] (u : ∀ i, M →ₛₗ[σ' i] N' i)
    (hu : ∀ i, (σ' i).IsBaseChangeMap (u i).toAddMonoidHom)
    (hσ : ∀ r, (∀ i, σ' i r = 0) → r = 0) {x y : ⋀[R]^n M}
    (h : ∀ i, semilinearMap (σ' i) n (u i) x = semilinearMap (σ' i) n (u i) y) : x = y := by
  obtain ⟨a, v, f, hvf⟩ := exists_topFrame hM
  rw [← sum_pairingDual_smul hM v f hvf x, ← sum_pairingDual_smul hM v f hvf y]
  refine Finset.sum_congr rfl fun t _ => congrArg (· • _) (sub_eq_zero.1 (hσ _ fun i => ?_))
  choose g hg using fun j => ((hu i).existsUnique (S' i)
    ((σ' i).toAddMonoidHom.comp (f t j).toAddMonoidHom) fun r z => by
      show σ' i (f t j (r • z)) = σ' i r * σ' i (f t j z)
      rw [map_smul, smul_eq_mul, map_mul]).exists
  rw [map_sub, ← pairingDual_semilinearMap (u i) (f t) g hg,
    ← pairingDual_semilinearMap (u i) (f t) g hg, h i, sub_self]

end Algebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {R : CommAlgCat.{u} k} {c : DiscSquare H (X ⊗ testScheme R)} {F G : c.Side} {M M₂ : ℕ}
  {L : StackLine (bunStack X (hopfGroup k H))} {U₀ U₁ : X.left.affineOpens}

omit [IsSeparated X.hom] in
/-- What vanishes against all the values of a line at a resolution vanishes. -/
theorem eq_zero_of_forall_eval_smul (ev : DetEval L U₀ U₁)
    {W : (testScheme R).left.affineOpens}
    (b : _root_.DetCohomology.Res (pairDiff (bundle F (adjointComodule k H)) W.1 U₀.1 U₁.1))
    {P : Type u} [AddCommGroup P] [Module Γ((testScheme R).left, W.1) P] {v : P}
    (h : ∀ x, (ev.eval (sidePoint F) W x).1 b • v = 0) : v = 0 := by
  have key : ∀ ω ∈ Submodule.span Γ((testScheme R).left, W.1)
      (Set.range (ev.eval (sidePoint F) W)), ω.1 b • v = 0 := by
    intro ω hω
    induction hω using Submodule.span_induction with
    | mem ω hω =>
      obtain ⟨x, rfl⟩ := hω
      exact h x
    | zero => exact zero_smul _ v
    | add ω η _ _ hω hη =>
      show (ω.1 b + η.1 b) • v = 0
      rw [add_smul, hω, hη, add_zero]
    | smul r ω _ hω =>
      show (r * ω.1 b) • v = 0
      rw [mul_smul, hω, smul_zero]
  have e := key ((_root_.DetCohomology.detLineEquiv b).symm 1)
    ((ev.span_range_eval (sidePoint F) W).ge trivial)
  rwa [show ((_root_.DetCohomology.detLineEquiv b).symm 1).1 b = 1 from
    (_root_.DetCohomology.detLineEquiv b).apply_symm_apply 1, one_smul] at e

/-- A basis gives the rank. -/
theorem rankAtStalk_of_basis {A : Type u} [CommRing A] {Z : Type u} [AddCommGroup Z] [Module A Z]
    {l : ℕ} (ζ : Basis (Fin l) A Z) (p : PrimeSpectrum A) : rankAtStalk (R := A) Z p = l := by
  have := Module.Free.of_basis ζ
  have := Module.Finite.of_basis ζ
  have : Nontrivial A := p.nontrivial
  rw [Module.rankAtStalk_eq_finrank_of_free, Module.finrank_eq_card_basis ζ, Fintype.card_fin,
    Pi.natCast_apply, Nat.cast_id]

/-- Over one ring: maps corresponding to multiples of carried maps are carried, up to the
multiple. -/
theorem smul_eq_of_carriesWedge {A : Type u} [CommRing A] {V₀ V₁ V₀' V₁' : Type u}
    [AddCommGroup V₀] [Module A V₀] [AddCommGroup V₁] [Module A V₁] [AddCommGroup V₀']
    [Module A V₀'] [AddCommGroup V₁'] [Module A V₁'] [Module.Finite A V₁] [Module.Projective A V₁]
    [Module.Finite A V₁'] [Module.Projective A V₁'] {n m : ℕ} {q : V₀ →ₗ[A] V₀'}
    {q' : V₁ →ₗ[A] V₁'} (hq' : Function.Surjective q')
    (h₁ : ∀ p, rankAtStalk (R := A) V₁ p = n + m) (h₁' : ∀ p, rankAtStalk (R := A) V₁' p = n)
    {ε : LinearMap.ker q ≃ₗ[A] LinearMap.ker q'} {r₁ : ⋀[A]^n V₀' →ₗ[A] ⋀[A]^n V₁'}
    {r₂ : ⋀[A]^(n + m) V₀ →ₗ[A] ⋀[A]^(n + m) V₁} (hc : CarriesWedge q q' ε r₁ r₂) (c c' : A)
    (x : ⋀[A]^n V₀) (y : ⋀[A]^n V₁) (u : Fin m → LinearMap.ker q)
    (h : c • exteriorPower.map n q' y = c' • r₁ (exteriorPower.map n q x)) :
    c' • r₂ (wedgeRight n (fun j => (u j : V₀)) x) =
      c • wedgeRight n (fun j => (ε (u j) : V₁)) y := by
  obtain ⟨y₀, hy₀⟩ := exteriorPower.map_surjective hq' (r₁ (exteriorPower.map n q x))
  rw [hc x y₀ u hy₀.symm, ← map_smul, ← map_smul]
  refine wedgeRight_eq_of_map_eq hq' h₁ h₁' ?_ fun j => LinearMap.mem_ker.1 (ε (u j)).2
  rw [map_smul, map_smul, hy₀, h]

/-- Maps at two levels that are, read over one ring, multiples of carried maps agree on a product
with vectors of the kernel, up to the multiple. -/
theorem smul_semilinearMap_eq_of_carriesWedge {R₀ A : Type u} [CommRing R₀] [CommRing A]
    {σ : R₀ →+* A} {P P' P₂ P₂' : Type u} [AddCommGroup P] [Module R₀ P] [AddCommGroup P']
    [Module R₀ P'] [AddCommGroup P₂] [Module R₀ P₂] [AddCommGroup P₂'] [Module R₀ P₂']
    {V₀ V₁ V₀' V₁' : Type u} [AddCommGroup V₀] [Module A V₀] [AddCommGroup V₁] [Module A V₁]
    [AddCommGroup V₀'] [Module A V₀'] [AddCommGroup V₁'] [Module A V₁'] {n m : ℕ}
    {π : P₂ →ₗ[R₀] P} {π' : P₂' →ₗ[R₀] P'} {f : P →ₛₗ[σ] V₀'} {f' : P' →ₛₗ[σ] V₁'}
    {g : P₂ →ₛₗ[σ] V₀} {g' : P₂' →ₛₗ[σ] V₁} {q : V₀ →ₗ[A] V₀'} {q' : V₁ →ₗ[A] V₁'}
    (hf : ∀ t, f (π t) = q (g t)) (hf' : ∀ t, f' (π' t) = q' (g' t))
    (hq' : Function.Surjective q') (γ : Basis (Fin (n + m)) A V₁) (β : Basis (Fin n) A V₁')
    {ε : LinearMap.ker q ≃ₗ[A] LinearMap.ker q'} {r₁ : ⋀[A]^n V₀' →ₗ[A] ⋀[A]^n V₁'}
    {r₂ : ⋀[A]^(n + m) V₀ →ₗ[A] ⋀[A]^(n + m) V₁} (hc : CarriesWedge q q' ε r₁ r₂) {c c' : A}
    {φ : ⋀[R₀]^n P →ₗ[R₀] ⋀[R₀]^n P'} {ψ : ⋀[R₀]^(n + m) P₂ →ₗ[R₀] ⋀[R₀]^(n + m) P₂'}
    (hφ : ∀ z, c • semilinearMap σ n f' (φ z) = c' • r₁ (semilinearMap σ n f z))
    (hψ : ∀ z, c • semilinearMap σ (n + m) g' (ψ z) = c' • r₂ (semilinearMap σ (n + m) g z))
    {x : ⋀[R₀]^n P₂} {y : ⋀[R₀]^n P₂'}
    (hxy : φ (exteriorPower.map n π x) = exteriorPower.map n π' y) {w : Fin m → P₂}
    {w' : Fin m → P₂'} {u : Fin m → LinearMap.ker q} (hw : ∀ j, g (w j) = u j)
    (hw' : ∀ j, g' (w' j) = ε (u j)) :
    c • (semilinearMap σ (n + m) g' (ψ (wedgeRight n w x)) -
      semilinearMap σ (n + m) g' (wedgeRight n w' y)) = 0 := by
  have := Module.Finite.of_basis γ
  have := Module.Free.of_basis γ
  have := Module.Finite.of_basis β
  have := Module.Free.of_basis β
  rw [smul_sub, sub_eq_zero, hψ, semilinearMap_wedgeRight, semilinearMap_wedgeRight,
    show g ∘ w = fun j => (u j : V₀) from funext hw,
    show g' ∘ w' = fun j => (ε (u j) : V₁) from funext hw']
  refine smul_eq_of_carriesWedge hq' (rankAtStalk_of_basis γ) (rankAtStalk_of_basis β) hc _ _ _ _ u
    ?_
  rw [map_semilinearMap g (f.comp π) q hf, map_semilinearMap g' (f'.comp π') q' hf',
    ← semilinearMap_map f (f.comp π) π (fun _ => rfl),
    ← semilinearMap_map f' (f'.comp π') π' (fun _ => rfl), ← hxy]
  exact hφ _

variable (hcov : U₀.1 ⊔ U₁.1 = ⊤) (ev : DetEval L U₀ U₁) {M' M₂' : ℕ}
  (hG : F.IsLattice G (adjointComodule k H) M M')
  (hG₂ : F.IsLattice G (adjointComodule k H) M₂ M₂') (hle : M ≤ M₂)
  {T T' T₂ T₂' : Type u} [AddCommGroup T] [Module R T] [AddCommGroup T'] [Module R T']
  [AddCommGroup T₂] [Module R T₂] [AddCommGroup T₂'] [Module R T₂']
  [Module.Finite R T₂'] [Module.Projective R T₂']
  (q : ∀ W : (testScheme R).left.affineOpens,
    T →ₛₗ[openParam R W] ClassModule c F F (adjointComodule k H) M W)
  (q' : ∀ W : (testScheme R).left.affineOpens,
    T' →ₛₗ[openParam R W] ClassModule c F G (adjointComodule k H) M W)
  (q₂ : ∀ W : (testScheme R).left.affineOpens,
    T₂ →ₛₗ[openParam R W] ClassModule c F F (adjointComodule k H) M₂ W)
  (q₂' : ∀ W : (testScheme R).left.affineOpens,
    T₂' →ₛₗ[openParam R W] ClassModule c F G (adjointComodule k H) M₂ W)
  {π : T₂ →ₗ[R] T} {π' : T₂' →ₗ[R] T'}
  (hπ : ∀ W t, q W (π t) = classFactor F F (adjointComodule k H) W hle (q₂ W t))
  (hπ' : ∀ W t, q' W (π' t) = classFactor F G (adjointComodule k H) W hle (q₂' W t))
  (εR : LinearMap.ker π ≃ₗ[R] LinearMap.ker π')
  {ι : Type*} (Wi : ι → (testScheme R).left.affineOpens)
  {n m : ℕ}

include hG hG₂ hπ hπ' in
/-- **The ratios of one map of values at two exponents are carried into each other.** -/
theorem carriesWedge_of_isSquareRatio
    (hrank : ∀ p, rankAtStalk (R := R) T₂' p = n + m)
    (hbc : ∀ i, (openParam R (Wi i)).IsBaseChangeMap (q₂' (Wi i)).toAddMonoidHom)
    (hsep : ∀ r, (∀ i, openParam R (Wi i) r = 0) → r = 0)
    (hpart : ∀ (a : LinearMap.ker π) i, ∃ s t,
      (s, t) ∈ partners F.d G.d (adjointComodule k H) (discBase c (Wi i)).1 ∧
        q₂ (Wi i) a = classMk c F F (adjointComodule k H) M₂ (Wi i) s ∧
        q₂' (Wi i) (εR a) = classMk c F G (adjointComodule k H) M₂ (Wi i) t)
    (hloc : ∀ i, Nonempty (
      Basis (Fin m) Γ((testScheme R).left, (Wi i).1)
          (LinearMap.ker (classFactor F F (adjointComodule k H) (Wi i) hle)) ×
        Basis (Fin n) Γ((testScheme R).left, (Wi i).1)
          (ClassModule c F F (adjointComodule k H) M (Wi i)) ×
        Basis (Fin n) Γ((testScheme R).left, (Wi i).1)
          (ClassModule c F G (adjointComodule k H) M (Wi i)) ×
        Basis (Fin (n + m)) Γ((testScheme R).left, (Wi i).1)
          (ClassModule c F F (adjointComodule k H) M₂ (Wi i)) ×
        Basis (Fin (n + m)) Γ((testScheme R).left, (Wi i).1)
          (ClassModule c F G (adjointComodule k H) M₂ (Wi i)) ×
        _root_.DetCohomology.Res
          (latticeDiff c F (adjointComodule k H) M (Wi i) U₀ U₁) ×
        _root_.DetCohomology.Res
          (latticeDiff c F (adjointComodule k H) M₂ (Wi i) U₀ U₁) ×
        _root_.DetCohomology.Res
          (pairDiff (bundle F (adjointComodule k H)) (Wi i).1 U₀.1 U₁.1) ×
        _root_.DetCohomology.Res
          (pairDiff (bundle G (adjointComodule k H)) (Wi i).1 U₀.1 U₁.1)))
    (a : L.module (sideObj F) →ₗ[R] L.module (sideObj G))
    {φ : ⋀[R]^n T →ₗ[R] ⋀[R]^n T'} {ψ : ⋀[R]^(n + m) T₂ →ₗ[R] ⋀[R]^(n + m) T₂'}
    (hφ : IsSquareRatio hcov ev (isLattice_self F (adjointComodule k H) M) hG q q' n a φ)
    (hψ : IsSquareRatio hcov ev (isLattice_self F (adjointComodule k H) M₂) hG₂ q₂ q₂' (n + m) a ψ) :
    CarriesWedge π π' εR φ ψ := by
  intro x y w hxy
  refine eq_of_forall_semilinearMap_eq hrank (fun i => q₂' (Wi i)) hbc hsep fun i => ?_
  obtain ⟨ξ, β, β', γ, γ', r, r₂, b, b'⟩ := hloc i
  obtain ⟨ε, hε, hr⟩ := exists_kerEquiv_carriesWedge (W := Wi i) hcov hG hG₂ hle
  have hc := hr ξ r r₂ b b' β β' γ γ'
  let W := Wi i
  let wW : Fin m → LinearMap.ker (classFactor F F (adjointComodule k H) W hle) := fun j =>
    ⟨q₂ W (w j), by rw [LinearMap.mem_ker, ← hπ W, LinearMap.mem_ker.1 (w j).2, map_zero]⟩
  have hεw : ∀ j, (ε (wW j) : ClassModule c F G (adjointComodule k H) M₂ W) =
      q₂' W (εR (w j)) := fun j => by
    obtain ⟨s, t, hp, hs, ht⟩ := hpart (w j) i
    rw [ht]
    exact hε s t (wW j) hp hs
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_eval_smul ev b fun z => ?_
  exact smul_semilinearMap_eq_of_carriesWedge (hπ W) (hπ' W)
    (surjective_classFactor (F := F) (G := G) hle) γ' β' hc
    (hφ W β β' r b b' z) (hψ W γ γ' r₂ b b' z) hxy (u := wW) (fun _ => rfl)
    (fun j => (hεw j).symm)

end LanglandsTheory

end
