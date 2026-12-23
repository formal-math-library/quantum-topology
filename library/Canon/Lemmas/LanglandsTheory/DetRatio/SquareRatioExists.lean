import Canon.Lemmas.LanglandsTheory.DetRatio.SquareRatioBaseChange
import Canon.Lemmas.LanglandsTheory.DetRatio.SquareRatioLocal
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.TopPowerHom

/-!
# Square ratios exist, compose, and are all maps

For modules of one rank read in the classes of a lattice in two sides, every map of the values of a
line at the two bundles has exactly one square ratio.  Ratios compose along three sides, depend
linearly on the map of values, and every map of the top exterior powers is one.

## Main results

* `LanglandsTheory.existsUnique_squareRatio`
* `LanglandsTheory.IsSquareRatio.comp`
* `LanglandsTheory.exists_eq_squareRatio`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral
open Module DetCohomology.Inclusion exteriorPower

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

section Invertible

variable {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M]
  [Module.Invertible R M] [AddCommGroup N] [Module R N] [Module.Invertible R N]

variable (M N) in
/-- Maps between two invertible modules and back sum to the identity. -/
theorem exists_sum_comp_eq_id : ∃ (ι : Type u) (_ : Fintype ι) (a : ι → M →ₗ[R] N)
    (b : ι → N →ₗ[R] M), ∑ i, b i ∘ₗ a i = LinearMap.id := by
  classical
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset ((Module.Invertible.linearEquiv R M).symm 1)
  obtain ⟨t, ht⟩ := TensorProduct.exists_finset ((Module.Invertible.linearEquiv R N).symm 1)
  have hs' : ∑ i ∈ s, i.1 i.2 = 1 := by
    have := congrArg (Module.Invertible.linearEquiv R M) hs
    rw [LinearEquiv.apply_symm_apply, map_sum] at this
    exact this.symm
  have ht' : ∑ i ∈ t, i.1 i.2 = 1 := by
    have := congrArg (Module.Invertible.linearEquiv R N) ht
    rw [LinearEquiv.apply_symm_apply, map_sum] at this
    exact this.symm
  have hswap : ∀ (f : Dual R M) (x y : M), f x • y = f y • x := fun f x y =>
    congrArg (TensorProduct.lift ((LinearMap.lsmul R M).comp f))
      (Module.Invertible.tmul_comm (m₁ := x) (m₂ := y))
  refine ⟨s × t, inferInstance, fun i => i.1.1.1.smulRight i.2.1.2,
    fun i => i.2.1.1.smulRight i.1.1.2, LinearMap.ext fun x => ?_⟩
  rw [LinearMap.sum_apply, Fintype.sum_prod_type, LinearMap.id_apply]
  simp only [LinearMap.comp_apply, LinearMap.smulRight_apply, map_smul]
  calc ∑ i : s, ∑ j : t, i.1.1 x • j.1.1 j.1.2 • i.1.2 = ∑ i : s, i.1.1 x • i.1.2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.smul_sum, ← Finset.sum_smul, Finset.univ_eq_attach,
          Finset.sum_attach t fun j => j.1 j.2, ht', one_smul]
    _ = ∑ i : s, i.1.1 i.1.2 • x := Finset.sum_congr rfl fun i _ => hswap _ _ _
    _ = x := by
        rw [← Finset.sum_smul, Finset.univ_eq_attach, Finset.sum_attach s fun j => j.1 j.2, hs',
          one_smul]

/-- An endomorphism of an invertible module is a multiplication. -/
theorem exists_eq_smul_id (φ : M →ₗ[R] M) : ∃ r : R, r • LinearMap.id = φ := by
  obtain ⟨r, rfl⟩ := (Module.Invertible.toModuleEnd_bijective R M).2 φ
  exact ⟨r, rfl⟩

end Invertible

section Equation

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S} {Z Y P Q : Type u} [AddCommGroup Z]
  [Module R Z] [AddCommGroup Y] [Module R Y] [AddCommGroup P] [Module S P] [AddCommGroup Q]
  [Module S Q] {g : Z →ₛₗ[σ] P} {f : Y →ₛₗ[σ] Q} {ρ : P →ₗ[S] Q} {u v v' : S} {z z' : Z} {y y' : Y}

/-- The equation of a ratio is additive in the argument. -/
theorem smul_map_add_eq (h : u • f y = v • ρ (g z)) (h' : u • f y' = v • ρ (g z')) :
    u • f (y + y') = v • ρ (g (z + z')) := by
  rw [map_add, smul_add, h, h', map_add, map_add, smul_add]

/-- The equation of a ratio is homogeneous in the argument. -/
theorem smul_map_smul_eq (h : u • f y = v • ρ (g z)) (r : R) :
    u • f (r • y) = v • ρ (g (r • z)) := by
  rw [map_smulₛₗ, smul_comm, h, map_smulₛₗ, map_smul, smul_comm]

/-- The equation of a ratio is additive in the values. -/
theorem smul_map_add_eq_add_smul {q : Q} (h : u • f y = v • q) (h' : u • f y' = v' • q) :
    u • f (y + y') = (v + v') • q := by
  rw [map_add, smul_add, h, h', add_smul]

/-- The equation of a ratio is homogeneous in the values. -/
theorem smul_map_smul_eq_mul_smul {q : Q} (h : u • f y = v • q) (r : R) :
    u • f (r • y) = (σ r * v) • q := by
  rw [map_smulₛₗ, smul_comm, h, smul_smul]

/-- The equations of two ratios give that of the composite of the values. -/
theorem smul_smul_eq_of_comp {A B C : Type u} [AddCommGroup A] [Module S A] [AddCommGroup B]
    [Module S B] [AddCommGroup C] [Module S C] {r₀₁ : A →ₗ[S] B} {r₁₂ : B →ₗ[S] C}
    {r₀₂ : A →ₗ[S] C} (hr : r₁₂ ∘ₗ r₀₁ = r₀₂) {uF uK' uK uG uG' : S} {x₁ : B} {x₂ : C} {x : A}
    (h₂ : uG' • x₂ = uK' • r₁₂ x₁) (h₁ : uF • x₁ = uG • r₀₁ x) (hu : uG' * uK = uK' * uG) :
    uG' • uF • x₂ = uG' • uK • r₀₂ x := by
  rw [smul_comm, h₂, smul_comm, ← map_smul, h₁, map_smul, smul_smul, smul_smul, hu, ← hr]
  rfl

variable {M₀ M₁ N₀ N₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup N₀]
  [AddCommGroup N₁] [Module R M₀] [Module R M₁] [Module R N₀] [Module R N₁] {d : M₀ →ₗ[R] M₁}
  {d' : N₀ →ₗ[R] N₁} {I : _root_.DetCohomology.Inclusion d d'} {A : Type u} [AddCommGroup A]
  [Module R A] (C : I.Classes A) {n : ℕ}

/-- The ratio of an inclusion with itself is the identity times the quotient of the values. -/
theorem smul_eq_smul_ratioMap_self (ω : _root_.DetCohomology.detLine d')
    (r : _root_.DetCohomology.Res d) (b b' : _root_.DetCohomology.Res d')
    (β β' : Basis (Fin n) R A) (w : ⋀[R]^n A) :
    ω.1 b • w = ω.1 b' • ratioMap C C r b b' β β' w := by
  refine smul_eq_smul_ratioMap_change (a₂ := r) (c := b) (c' := b) (β₂ := β) (β₂' := β) ?_
    r b b' β β'
  rw [ratioMap, LinearMap.smul_apply, LinearMap.smulRight_apply, topDet_smul_ιMulti,
    Ring.mul_inverse_cancel _ (C.isUnit_twistScalar r b β), one_smul]

end Equation

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}

omit [Algebra.FiniteType k H] in
/-- Functions on opens around all points that agree on overlaps are those of a scalar. -/
theorem exists_openParam_eq (W : (testScheme R).left → (testScheme R).left.affineOpens)
    (hW : ∀ x, x ∈ (W x).1) (s : ∀ x, Γ((testScheme R).left, (W x).1))
    (h : ∀ x y (V : (testScheme R).left.affineOpens) (h₁ : V.1 ≤ (W x).1) (h₂ : V.1 ≤ (W y).1),
      (testScheme R).left.presheaf.map (homOfLE h₁).op (s x) =
        (testScheme R).left.presheaf.map (homOfLE h₂).op (s y)) :
    ∃ r : R, ∀ x, openParam R (W x) r = s x := by
  obtain ⟨a, ha, -⟩ := TopCat.Sheaf.existsUnique_gluing' (testScheme R).left.sheaf
    (fun x => (W x).1) ⊤ (fun x => homOfLE le_top) (fun x _ => Opens.mem_iSup.2 ⟨x, hW x⟩) s
    fun x y => h x y ⟨(W x).1 ⊓ (W y).1, (W x).2.inf (W y).2⟩ inf_le_left inf_le_right
  obtain ⟨r, hr⟩ := (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv).2 a
  exact ⟨r, fun x => (congrArg _ hr).trans (ha x)⟩

omit [Algebra.FiniteType k H] in
/-- The values of a line at the bundle of a side are an invertible module. -/
theorem invertible_sideModule {c : DiscSquare H (X ⊗ testScheme R)} (F : c.Side)
    (L : StackLine (bunStack X (hopfGroup k H))) : Module.Invertible R (L.module (sideObj F)) :=
  L.invertible (sideObj F)

variable [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {U₀ U₁ : X.left.affineOpens}
  (hcov : U₀.1 ⊔ U₁.1 = ⊤) (ev : DetEval L U₀ U₁)
  {c : DiscSquare H (X ⊗ testScheme R)} {E F G K : c.Side} {M M₁ M₂ M₃ : ℕ}
  {hF : E.IsLattice F (adjointComodule k H) M M₁} {hG : E.IsLattice G (adjointComodule k H) M M₂}
  {hK : E.IsLattice K (adjointComodule k H) M M₃}
  {T T' T'' : Type u} [AddCommGroup T] [Module R T] [AddCommGroup T'] [Module R T']
  [AddCommGroup T''] [Module R T'']
  {q : ∀ W : (testScheme R).left.affineOpens,
    T →ₛₗ[openParam R W] ClassModule c E F (adjointComodule k H) M W}
  {q' : ∀ W : (testScheme R).left.affineOpens,
    T' →ₛₗ[openParam R W] ClassModule c E G (adjointComodule k H) M W}
  {q'' : ∀ W : (testScheme R).left.affineOpens,
    T'' →ₛₗ[openParam R W] ClassModule c E K (adjointComodule k H) M W}
  (hq : IsClassReading q) (hq' : IsClassReading q') (hq'' : IsClassReading q'') {n : ℕ}

/-- Ratios are additive in the map of values. -/
theorem IsSquareRatio.add {a a' : L.module (sideObj F) →ₗ[R] L.module (sideObj G)}
    {φ φ' : ⋀[R]^n T →ₗ[R] ⋀[R]^n T'} (h : IsSquareRatio hcov ev hF hG q q' n a φ)
    (h' : IsSquareRatio hcov ev hF hG q q' n a' φ') :
    IsSquareRatio hcov ev hF hG q q' n (a + a') (φ + φ') := by
  intro W β β' r b b' m z
  exact (smul_map_add_eq_add_smul (h W β β' r b b' m z) (h' W β β' r b b' m z)).trans
    (congrArg (· • _) (map_add (evalAt ev b') (a m) (a' m)).symm)

/-- Ratios are homogeneous in the map of values. -/
theorem IsSquareRatio.smul {a : L.module (sideObj F) →ₗ[R] L.module (sideObj G)}
    {φ : ⋀[R]^n T →ₗ[R] ⋀[R]^n T'} (h : IsSquareRatio hcov ev hF hG q q' n a φ) (s : R) :
    IsSquareRatio hcov ev hF hG q q' n (s • a) (s • φ) := by
  intro W β β' r b b' m z
  exact (smul_map_smul_eq_mul_smul (h W β β' r b b' m z) s).trans
    (congrArg (· • _) (eval_smul_apply ev b' s (a m)).symm)

/-- The zero map of values has ratio zero. -/
theorem IsSquareRatio.zero : IsSquareRatio hcov ev hF hG q q' n
    (0 : L.module (sideObj F) →ₗ[R] L.module (sideObj G)) 0 := by
  intro W β β' r b b' m z
  exact ((congrArg (_ • ·) (map_zero _)).trans (smul_zero _)).trans
    ((congrArg (· • _) (map_zero (evalAt ev b'))).trans (zero_smul _ _)).symm

/-- Ratios of sums are sums of ratios. -/
theorem IsSquareRatio.sum {ι : Type*} (s : Finset ι)
    {a : ι → L.module (sideObj F) →ₗ[R] L.module (sideObj G)}
    {φ : ι → ⋀[R]^n T →ₗ[R] ⋀[R]^n T'}
    (h : ∀ i ∈ s, IsSquareRatio hcov ev hF hG q q' n (a i) (φ i)) :
    IsSquareRatio hcov ev hF hG q q' n (∑ i ∈ s, a i) (∑ i ∈ s, φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsSquareRatio.zero hcov ev
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add hcov ev
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable (hF q) in
set_option maxHeartbeats 1000000 in -- terms of the two-chart complexes
/-- The identity of the values has ratio the identity. -/
theorem IsSquareRatio.id :
    IsSquareRatio hcov ev hF hF q q n (LinearMap.id : L.module (sideObj F) →ₗ[R] _)
      (LinearMap.id : ⋀[R]^n T →ₗ[R] _) := by
  intro W β β' r b b' m z
  rw [LinearMap.id_apply, LinearMap.id_apply]
  exact smul_eq_smul_ratioMap_self (latticeClasses hcov hF) (ev.eval (sidePoint F) W m) r b b' β β'
    (semilinearMap (openParam R W) n (q W) z)

variable [IsAlgClosed k] [Module.Finite R T] [Module.Projective R T] [Module.Finite R T']
  [Module.Projective R T'] (hT : ∀ p, rankAtStalk (R := R) T p = n)
  (hT' : ∀ p, rankAtStalk (R := R) T' p = n)

include hcov hF hG hq hq' hT hT' in
/-- **Near every point both classes have bases and the three complexes resolutions.** -/
theorem exists_open_data (x : (testScheme R).left) :
    ∃ V : (testScheme R).left.affineOpens, x ∈ V.1 ∧
      ∀ W : (testScheme R).left.affineOpens, W.1 ≤ V.1 → Nonempty
        (Basis (Fin n) Γ((testScheme R).left, W.1) (ClassModule c E F (adjointComodule k H) M W) ×
          Basis (Fin n) Γ((testScheme R).left, W.1)
            (ClassModule c E G (adjointComodule k H) M W) ×
          _root_.DetCohomology.Res (latticeDiff c E (adjointComodule k H) M W U₀ U₁) ×
          _root_.DetCohomology.Res (pairDiff (bundle F (adjointComodule k H)) W.1 U₀.1 U₁.1) ×
          _root_.DetCohomology.Res (pairDiff (bundle G (adjointComodule k H)) W.1 U₀.1 U₁.1)) := by
  obtain ⟨V₁, h₁, e₁⟩ := exists_open_classBasis hF hq hT x
  obtain ⟨V₂, h₂, e₂⟩ := exists_open_classBasis hG hq' hT' x
  obtain ⟨V₃, h₃, e₃⟩ := exists_open_pairRes hcov F x
  obtain ⟨V₄, h₄, e₄⟩ := exists_open_pairRes hcov G x
  obtain ⟨V, hV, hle⟩ := exists_affine_le (W := V₁ ⊓ V₂ ⊓ V₃ ⊓ V₄) (x := x) ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
  refine ⟨V, hV, fun W hW => ?_⟩
  obtain ⟨β⟩ := e₁ W fun y hy => (hle (hW hy)).1.1.1
  obtain ⟨β'⟩ := e₂ W fun y hy => (hle (hW hy)).1.1.2
  obtain ⟨b⟩ := e₃ W fun y hy => (hle (hW hy)).1.2
  obtain ⟨b'⟩ := e₄ W fun y hy => (hle (hW hy)).2
  obtain ⟨r⟩ := exists_res_of_classes (latticeClasses hcov hF) b β
  exact ⟨β, β', r, b, b'⟩

include hcov hq hq' hT hT' in
/-- A map of values has at most one ratio. -/
theorem IsSquareRatio.eq {a : L.module (sideObj F) →ₗ[R] L.module (sideObj G)}
    {φ φ' : ⋀[R]^n T →ₗ[R] ⋀[R]^n T'} (h : IsSquareRatio hcov ev hF hG q q' n a φ)
    (h' : IsSquareRatio hcov ev hF hG q q' n a φ') : φ = φ' := by
  choose W hxW hW using exists_open_data hcov (hF := hF) (hG := hG) hq hq' hT hT'
  let D := fun x => (hW x (W x) le_rfl).some
  refine LinearMap.ext fun z => eq_of_forall_semilinearMap_eq hT' (fun x => q' (W x))
    (fun x => hq'.isBaseChangeMap hG (W x))
    (fun r hr => eq_zero_of_openParam_eq_zero W (fun x => ⟨x, hxW x⟩) hr) fun x => ?_
  obtain ⟨β, β', r, b, b'⟩ := D x
  refine sub_eq_zero.1 (eq_zero_of_forall_eval_smul ev b fun m => ?_)
  rw [smul_sub, sub_eq_zero]
  exact (h (W x) β β' r b b' m z).trans (h' (W x) β β' r b b' m z).symm

set_option maxHeartbeats 800000 in -- terms of the two-chart complexes on three opens
include hq hq' hT hT' in
/-- A map of values has a ratio. -/
theorem exists_isSquareRatio (a : L.module (sideObj F) →ₗ[R] L.module (sideObj G)) :
    ∃ φ : ⋀[R]^n T →ₗ[R] ⋀[R]^n T', IsSquareRatio hcov ev hF hG q q' n a φ := by
  choose W hxW hW using exists_open_data hcov (hF := hF) (hG := hG) hq hq' hT hT'
  let D := fun x => (hW x (W x) le_rfl).some
  obtain ⟨l, v, f, hvf⟩ := exists_topFrame hT'
  choose g hg hsum using fun x =>
    exists_coordinates (q' (W x)) (hq'.isBaseChangeMap hG (W x)) (D x).2.1 v f hvf
  let Q : ⋀[R]^n T → ⋀[R]^n T' → Prop := fun z y => ∀ x m,
    (ev.eval (sidePoint F) (W x) m).1 (D x).2.2.2.1 •
        semilinearMap (openParam R (W x)) n (q' (W x)) y =
      (ev.eval (sidePoint G) (W x) (a m)).1 (D x).2.2.2.2 •
        ratioMap (latticeClasses hcov hF) (latticeClasses hcov hG) (D x).2.2.1 (D x).2.2.2.1
          (D x).2.2.2.2 (D x).1 (D x).2.1 (semilinearMap (openParam R (W x)) n (q (W x)) z)
  have hQ : ∀ z, ∃ y, Q z y := by
    intro z
    have := invertible_sideModule F L
    choose p hp using fun x => (existsUnique_smul_eq (σ := openParam R (W x))
      (evalAt ev (D x).2.2.2.1) ((evalAt ev (D x).2.2.2.2).comp a.toAddMonoidHom)
      (eval_smul_apply ev (D x).2.2.2.1)
      (fun r m => (congrArg (evalAt ev (D x).2.2.2.2) (a.map_smul r m)).trans
        (eval_smul_apply ev (D x).2.2.2.2 r (a m)))
      (span_range_eval_apply ev (D x).2.2.2.1)
      (ratioMap (latticeClasses hcov hF) (latticeClasses hcov hG) (D x).2.2.1 (D x).2.2.2.1
          (D x).2.2.2.2 (D x).1 (D x).2.1 (semilinearMap (openParam R (W x)) n (q (W x)) z))).exists
    have hc : ∀ t x y (V : (testScheme R).left.affineOpens) (h₁ : V.1 ≤ (W x).1)
        (h₂ : V.1 ≤ (W y).1),
        (testScheme R).left.presheaf.map (homOfLE h₁).op (g x t (p x)) =
          (testScheme R).left.presheaf.map (homOfLE h₂).op (g y t (p y)) := by
      intro t x y V h₁ h₂
      obtain ⟨γ, γ', s, e, e', P, hu, hv, hP, hρ⟩ := exists_restricted ev hcov (hF := hF)
        (hG := hG) hq hq' h₁ (D x).1 (D x).2.1 (D x).2.2.1 (D x).2.2.2.1 (D x).2.2.2.2
      obtain ⟨γ₁, γ₁', s₁, e₁, e₁', P₁, hu₁, hv₁, hP₁, hρ₁⟩ := exists_restricted ev hcov
        (hF := hF) (hG := hG) hq hq' h₂ (D y).1 (D y).2.1 (D y).2.2.1 (D y).2.2.2.1 (D y).2.2.2.2
      obtain ⟨g', hg', -⟩ := exists_coordinates (q' V) (hq'.isBaseChangeMap hG V) γ' v f hvf
      have hpp : P (p x) = P₁ (p y) := by
        refine eq_of_forall_smul_eq (span_range_eval_apply ev e) fun m => ?_
        refine ((smul_map_eq_of_smul_eq P (hp x m) (hu m) (hv (a m))).trans
          (congrArg (_ • ·) (hρ z))).trans ?_
        exact (smul_eq_smul_ratioMap_change (a₂ := s₁) (c := e₁) (c' := e₁') (β₂ := γ₁)
          (β₂' := γ₁') ((smul_map_eq_of_smul_eq P₁ (hp y m) (hu₁ m) (hv₁ (a m))).trans
            (congrArg (_ • ·) (hρ₁ z))) s e e' γ γ').symm
      refine Eq.trans (map_coordinate P (hsum x (p x)) (g x t) (g' t) fun i => ?_).symm
        ((congrArg (g' t) hpp).trans (map_coordinate P₁ (hsum y (p y)) (g y t) (g' t) fun i => ?_))
      · rw [hP, hg', hg]
        exact (res_openParam h₁ _).symm
      · rw [hP₁, hg', hg]
        exact (res_openParam h₂ _).symm
    choose r hr using fun t => exists_openParam_eq W hxW (fun x => g x t (p x)) (hc t)
    refine ⟨∑ t, r t • ιMulti R n (v t), fun x m => ?_⟩
    have e : semilinearMap (openParam R (W x)) n (q' (W x)) (∑ t, r t • ιMulti R n (v t)) =
        p x := by
      rw [map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) (hsum x (p x))
      rw [map_smulₛₗ, hr]
    rw [e]
    exact hp x m
  have huniq : ∀ z y y', Q z y → Q z y' → y = y' := fun z y y' h h' =>
    eq_of_forall_semilinearMap_eq hT' (fun x => q' (W x))
      (fun x => hq'.isBaseChangeMap hG (W x))
      (fun r hr => eq_zero_of_openParam_eq_zero W (fun x => ⟨x, hxW x⟩) hr) fun x =>
      eq_of_forall_smul_eq (span_range_eval_apply ev (D x).2.2.2.1) fun m =>
        (h x m).trans (h' x m).symm
  choose y hy using hQ
  refine ⟨⟨⟨y, fun z z' => ?_⟩, fun r z => ?_⟩,
    isSquareRatio_of_locally ev hcov hq hq' hT' fun x =>
      ⟨W x, hxW x, _, _, _, _, _, fun m z => hy z x m⟩⟩
  · refine huniq _ _ _ (hy _) fun x m => ?_
    exact smul_map_add_eq (hy z x m) (hy z' x m)
  · refine huniq _ _ _ (hy _) fun x m => ?_
    exact smul_map_smul_eq (hy z x m) r

include hq hq' hT hT' in
/-- **Every map of values has exactly one square ratio.** -/
theorem existsUnique_squareRatio (a : L.module (sideObj F) →ₗ[R] L.module (sideObj G)) :
    ∃! φ : ⋀[R]^n T →ₗ[R] ⋀[R]^n T', IsSquareRatio hcov ev hF hG q q' n a φ := by
  obtain ⟨φ, hφ⟩ := exists_isSquareRatio hcov ev (hF := hF) (hG := hG) hq hq' hT hT' a
  exact ⟨φ, hφ, fun _ h => h.eq hcov ev hq hq' hT hT' hφ⟩

variable [Module.Finite R T''] [Module.Projective R T'']
  (hT'' : ∀ p, rankAtStalk (R := R) T'' p = n)

set_option maxHeartbeats 800000 in -- terms of three two-chart complexes
include hq hq' hq'' hT hT' hT'' in
/-- **Square ratios compose.** -/
theorem IsSquareRatio.comp {a : L.module (sideObj F) →ₗ[R] L.module (sideObj G)}
    {b : L.module (sideObj G) →ₗ[R] L.module (sideObj K)} {φ : ⋀[R]^n T →ₗ[R] ⋀[R]^n T'}
    {ψ : ⋀[R]^n T' →ₗ[R] ⋀[R]^n T''} (h : IsSquareRatio hcov ev hF hG q q' n a φ)
    (h' : IsSquareRatio hcov ev hG hK q' q'' n b ψ) :
    IsSquareRatio hcov ev hF hK q q'' n (b ∘ₗ a) (ψ ∘ₗ φ) := by
  refine isSquareRatio_of_locally ev hcov hq hq'' hT'' fun x => ?_
  obtain ⟨V₁, h₁, e₁⟩ := exists_open_data hcov (hF := hF) (hG := hG) hq hq' hT hT' x
  obtain ⟨V₂, h₂, e₂⟩ := exists_open_data hcov (hF := hF) (hG := hK) hq hq'' hT hT'' x
  obtain ⟨W, hxW, hW⟩ := exists_affine_le (W := V₁.1 ⊓ V₂.1) (x := x) ⟨h₁, h₂⟩
  obtain ⟨β, β', r, e, e'⟩ := e₁ W (hW.trans inf_le_left)
  obtain ⟨-, β'', -, -, e''⟩ := e₂ W (hW.trans inf_le_right)
  refine ⟨W, hxW, β, β'', r, e, e'', fun m z => ?_⟩
  refine eq_of_forall_smul_eq (span_range_eval_apply ev e') fun m' => ?_
  have := invertible_sideModule G L
  have key := mul_comm_values (σ := openParam R W) (evalAt ev e')
    ((evalAt ev e'').comp b.toAddMonoidHom) (eval_smul_apply ev e')
    (fun s y => (congrArg (evalAt ev e'') (b.map_smul s y)).trans (eval_smul_apply ev e'' s (b y)))
    m' (a m)
  exact smul_smul_eq_of_comp (ratioMap_comp (latticeClasses hcov hF) (latticeClasses hcov hG)
    (latticeClasses hcov hK) r e e' e'' β β' β'') (h' W β' β'' r e' e'' m' (φ z))
    (h W β β' r e e' m z) (key.trans (mul_comm _ _))

include hq hq' hT hT' in
/-- **Every map of top exterior powers is a square ratio.** -/
theorem exists_eq_squareRatio (φ : ⋀[R]^n T →ₗ[R] ⋀[R]^n T') :
    ∃ a, IsSquareRatio hcov ev hF hG q q' n a φ := by
  have := invertible_sideModule F L
  have := invertible_sideModule G L
  obtain ⟨ι, _, a, b, hab⟩ :=
    exists_sum_comp_eq_id (R := R) (L.module (sideObj F)) (L.module (sideObj G))
  choose φi hφi using fun i =>
    exists_isSquareRatio hcov ev (hF := hF) (hG := hG) hq hq' hT hT' (a i)
  choose ψi hψi using fun i =>
    exists_isSquareRatio hcov ev (hF := hG) (hG := hF) hq' hq hT' hT (b i)
  have := invertible_topPower hT'
  choose s hs using fun i => exists_eq_smul_id (φ ∘ₗ ψi i)
  have e₁ : ∑ i, ψi i ∘ₗ φi i = LinearMap.id := by
    refine IsSquareRatio.eq hcov ev (hF := hF) (hG := hF) hq hq hT hT ?_
      (IsSquareRatio.id hcov ev hF q)
    rw [← hab]
    exact IsSquareRatio.sum hcov ev _ fun i _ =>
      (hφi i).comp hcov ev hq hq' hq hT hT' hT (hψi i)
  have e₂ : ∑ i, s i • φi i = φ := LinearMap.ext fun z => by
    conv_rhs => rw [← LinearMap.id_apply (R := R) z, ← e₁, LinearMap.sum_apply, map_sum]
    rw [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (hs i) (φi i z)
  exact ⟨∑ i, s i • a i, e₂ ▸ IsSquareRatio.sum hcov ev _ fun i _ => (hφi i).smul hcov ev (s i)⟩

end LanglandsTheory

end
