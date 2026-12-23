/-
Cohomology on the Satake category read at the levels.
-/
import Canon.LanglandsStatement.Satake.Cohomology
import Canon.Lemmas.LanglandsSatake.Fibre.CohomologyLinear
import Canon.Lemmas.LanglandsSatake.Semisimple.Transfer
import Canon.Lemmas.LanglandsSatake.StableSystem.DescendIso
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Cohomology on the Satake category read at the levels

For fundamental classes the cohomology of an object of the Satake category is that of its member
at any level from the start on. So it is finite, exact and faithful once the total pushforwards to
the point of the levels are so on Satake modules; semisimplicity is not used.

## Main results

* `LanglandsSatake.isIso_levelTransition`: the Gysin maps of fundamental classes are invertible.
* `LanglandsSatake.finite_cohomology_of_levels`, `LanglandsSatake.faithful_cohomology_of_levels`.
* `LanglandsSatake.shortExact_map_cohomology_of_levels`,
  `LanglandsSatake.exact_cohomology_of_levels`: exactness.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  LanglandsStatement LanglandsStatement.MatrixRealisation

namespace LanglandsSatake

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt

/-- Injectivity, exactness and surjectivity pass along a ladder with bijective rungs. -/
theorem exact_of_bijective_ladder {R A E B A' E' B' : Type*} [Semiring R] [AddCommMonoid A]
    [AddCommMonoid E] [AddCommMonoid B] [AddCommMonoid A'] [AddCommMonoid E'] [AddCommMonoid B']
    [Module R A] [Module R E] [Module R B] [Module R A'] [Module R E'] [Module R B']
    {f : A →ₗ[R] E} {g : E →ₗ[R] B} {f' : A' →ₗ[R] E'} {g' : E' →ₗ[R] B'}
    {a : A →ₗ[R] A'} {e : E →ₗ[R] E'} {b : B →ₗ[R] B'} (ha : Function.Bijective a)
    (he : Function.Bijective e) (hb : Function.Bijective b) (hf : ∀ x, f' (a x) = e (f x))
    (hg : ∀ x, g' (e x) = b (g x)) (h : Function.Injective f ∧ Function.Exact f g ∧
      Function.Surjective g) :
    Function.Injective f' ∧ Function.Exact f' g' ∧ Function.Surjective g' :=
  have hf' : f' ∘ₗ a = e ∘ₗ f := LinearMap.ext hf
  have hg' : g' ∘ₗ e = b ∘ₗ g := LinearMap.ext hg
  ⟨fun x y hxy => by
      obtain ⟨x, rfl⟩ := ha.2 x
      obtain ⟨y, rfl⟩ := ha.2 y
      rw [hf, hf] at hxy
      exact congrArg a (h.1 (he.1 hxy)),
    (Function.Exact.iff_of_ladder_linearEquiv (f₁₂ := f) (f₂₃ := g)
      (e₁ := LinearEquiv.ofBijective a ha) (e₂ := LinearEquiv.ofBijective e he)
      (e₃ := LinearEquiv.ofBijective b hb) hf' hg').2 h.2.1,
    fun z => by
      obtain ⟨z, rfl⟩ := hb.2 z
      obtain ⟨y, rfl⟩ := h.2.2 z
      exact ⟨e y, hg y⟩⟩

/-- Injectivity, exactness and surjectivity pass along a ladder between the values of two functors,
the bottom row being given up to equality. -/
theorem exact_map_of_bijective_ladder {R : Type*} [Field R] {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] {T : C ⥤ ModuleCat R} {K : D ⥤ ModuleCat R} {A E B : D} {i : A ⟶ E}
    {q : E ⟶ B} {U V W : C} {f : U ⟶ V} {g : V ⟶ W} {a : T.obj U →ₗ[R] K.obj A}
    {e : T.obj V →ₗ[R] K.obj E} {b : T.obj W →ₗ[R] K.obj B} (ha : Function.Bijective a)
    (he : Function.Bijective e) (hb : Function.Bijective b)
    (hf : ∀ x, (K.map i).hom (a x) = e ((T.map f).hom x))
    (hg : ∀ x, (K.map q).hom (e x) = b ((T.map g).hom x)) {S : ShortComplex C}
    (hU : S.X₁ = U) (hV : S.X₂ = V) (hW : S.X₃ = W) (hf' : HEq S.f f) (hg' : HEq S.g g)
    (h : Function.Injective (T.map S.f).hom ∧ Function.Exact (T.map S.f).hom (T.map S.g).hom ∧
      Function.Surjective (T.map S.g).hom) :
    Function.Injective (K.map i).hom ∧ Function.Exact (K.map i).hom (K.map q).hom ∧
      Function.Surjective (K.map q).hom := by
  subst hU hV hW
  obtain rfl := eq_of_heq hf'
  obtain rfl := eq_of_heq hg'
  exact exact_of_bijective_ladder ha he hb hf hg h

section Iso

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] {g : X ⟶ Y} [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)]

/-- The total Gysin map of a fundamental class is invertible. -/
theorem isIso_totalGysinMap {c : ℕ}
    {γ : Abelian.Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c}
    (hγ : IsFundamentalClass γ) : IsIso (totalGysinMap γ) := by
  have : ∀ M, IsIso ((totalGysinMap γ).app M) := fun M => by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
    let e : ∀ i, (pointPushforward X i).obj M ≃ₗ[k]
        (pointPushforward Y i).obj ((pushforwardDModule g).obj M) := fun i =>
      LinearEquiv.ofBijective ((gysinMap γ i).app M).hom (hγ i M)
    exact (DFinsupp.mapRange.linearEquiv e).bijective
  exact NatIso.isIso_of_isIso_app _

end Iso

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

include hγ in
/-- The transition maps of cohomology for fundamental classes are invertible. -/
theorem isIso_levelTransition (n : ℕ) : IsIso (ρ.levelTransition γ n) := by
  rw [ρ.levelTransition_eq γ (hγ n)]
  exact isIso_totalGysinMap (hγ n)

/-- Cohomology is the descent of the total pushforwards to the point. -/
theorem cohomology_eq_comp : ρ.cohomology P γ = (ρ.IsSatakeSystem P).ι ⋙
    StableSystemCat.descend (R := k) (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
      (fun n => totalPointPushforward (ρ.latticeAmbient n k)) (ρ.levelTransition γ) :=
  rfl

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
variable {P ρ} in
/-- The classes of an object that come from level `n`. -/
def cohomologyLevel (A : ρ.SatakeCategory P) {n : ℕ}
    (hn : StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A) ≤ n) :
    (totalPointPushforward (ρ.latticeAmbient n k)).obj
      (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n) →ₗ[k]
      (ρ.cohomology P γ).obj A :=
  levelPrecomp (R := k) (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (fun n => totalPointPushforward (ρ.latticeAmbient n k)) (ρ.levelTransition γ)
    (ρ.IsSatakeSystem P).ι A hn

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
/-- It is the class map of the descent. -/
theorem cohomologyLevel_heq (A : ρ.SatakeCategory P) {n : ℕ}
    (hn : StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A) ≤ n) :
    HEq (cohomologyLevel γ A hn)
      (levelPrecomp (R := k) (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
        (fun n => totalPointPushforward (ρ.latticeAmbient n k)) (ρ.levelTransition γ)
        (ρ.IsSatakeSystem P).ι A hn) :=
  HEq.rfl

/-- Bijectivity passes to the same map into an equal module. -/
theorem bijective_of_heq_linearMap {R : Type*} [Ring R] {C : Type*} [Category C]
    {K K' : C ⥤ ModuleCat R} (hK : K = K') {A : C} {M : ModuleCat R} {l : M →ₗ[R] K.obj A}
    {l' : M →ₗ[R] K'.obj A} (hl : HEq l l') (h : Function.Bijective l') : Function.Bijective l := by
  subst hK
  exact eq_of_heq hl ▸ h

/-- Naturality passes to an equal functor. -/
theorem map_hom_of_heq {R : Type*} [Ring R] {C : Type*} [Category C] {K K' : C ⥤ ModuleCat R}
    (hK : K = K') {A B : C} (i : A ⟶ B) {M N : ModuleCat R} {lA : M →ₗ[R] K.obj A}
    {lA' : M →ₗ[R] K'.obj A} (hA : HEq lA lA') {lB : N →ₗ[R] K.obj B} {lB' : N →ₗ[R] K'.obj B}
    (hB : HEq lB lB') {x : M} {y : N} (h : (K'.map i).hom (lA' x) = lB' y) :
    (K.map i).hom (lA x) = lB y := by
  subst hK
  rw [eq_of_heq hA, eq_of_heq hB]
  exact h

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
include hγ in
/-- The cohomology of an object is that of any level from its start on. -/
theorem bijective_cohomologyLevel (A : ρ.SatakeCategory P) {n : ℕ}
    (hn : StableSystem.start A.obj ≤ n) : Function.Bijective (cohomologyLevel γ A hn) :=
  haveI := isIso_levelTransition ρ γ hγ
  bijective_of_heq_linearMap (cohomology_eq_comp P ρ γ) (cohomologyLevel_heq P ρ γ A hn)
    (bijective_levelPrecomp (R := k) (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
      _ _ (ρ.IsSatakeSystem P).ι A hn)

include hγ in
/-- **Cohomology is finite dimensional** when it is at the levels. -/
theorem finite_cohomology_of_levels
    (hfin : ∀ n M, ρ.IsSatakeModule P n M →
      _root_.Module.Finite k ((totalPointPushforward (ρ.latticeAmbient n k)).obj M))
    (A : ρ.SatakeCategory P) : _root_.Module.Finite k ((ρ.cohomology P γ).obj A) := by
  obtain ⟨N, hN⟩ := A.property
  let n := max N (StableSystem.start A.obj)
  have : _root_.Module.Finite k ((totalPointPushforward (ρ.latticeAmbient n k)).obj
      (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n)) := hfin n _ (hN n (le_max_left _ _))
  exact Module.Finite.of_surjective (cohomologyLevel γ A (n := n) (le_max_right N _))
    (bijective_cohomologyLevel P ρ γ hγ A (n := n) (le_max_right N _)).2

set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
/-- A compatible family acts on the classes from a level by its member there. -/
theorem cohomology_map_cohomologyLevel {A B : ρ.SatakeCategory P} (i : A ⟶ B)
    (f : StableSystem.compatibleFamilies k A.obj B.obj) (hfi : StableSystemCat.germ f = i.hom)
    {n : ℕ} (hf : StableSystem.CompatibleFrom A.obj B.obj n f.1)
    (hA : StableSystem.start A.obj ≤ n) (hB : StableSystem.start B.obj ≤ n) (x) :
    ((ρ.cohomology P γ).map i).hom (cohomologyLevel γ A hA x) =
      cohomologyLevel γ B hB
        (((totalPointPushforward (ρ.latticeAmbient n k)).map (f.1 n)).hom x) := by
  exact map_hom_of_heq (cohomology_eq_comp P ρ γ) i (cohomologyLevel_heq P ρ γ A hA)
    (cohomologyLevel_heq P ρ γ B hB)
    (map_levelPrecomp (R := k) (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
      (fun n => totalPointPushforward (ρ.latticeAmbient n k)) (ρ.levelTransition γ)
      (ρ.IsSatakeSystem P).ι i f hfi hf hA hB x)

include hγ in
/-- **Cohomology is faithful** when it is at the levels. -/
theorem faithful_cohomology_of_levels
    (hfaith : ∀ n M N (f : M ⟶ N), ρ.IsSatakeModule P n M → ρ.IsSatakeModule P n N →
      (totalPointPushforward (ρ.latticeAmbient n k)).map f = 0 → f = 0) :
    (ρ.cohomology P γ).Faithful where
  map_injective {A B} i j hij := by
    have := additive_cohomology ρ P γ
    rw [← sub_eq_zero]
    have h0 : (ρ.cohomology P γ).map (i - j) = 0 := by rw [Functor.map_sub, hij, sub_self]
    generalize i - j = u at h0
    obtain ⟨f, hf⟩ := StableSystemCat.exists_germ_eq u.hom
    obtain ⟨m, hm⟩ := f.2
    obtain ⟨a, ha⟩ := A.property
    obtain ⟨b, hb⟩ := B.property
    refine ObjectProperty.hom_ext _ (hf.symm.trans ?_)
    refine (StableSystem.Hom.mk_eq_mk (g := 0)).2
      ⟨m + a + b + StableSystem.start A.obj + StableSystem.start B.obj, fun n hn => ?_⟩
    refine hfaith n _ _ _ (ha n (by omega)) (hb n (by omega))
      (ModuleCat.hom_ext (LinearMap.ext fun x =>
        (bijective_cohomologyLevel P ρ γ hγ B (n := n) (by omega)).1 ?_))
    rw [← cohomology_map_cohomologyLevel P ρ γ u f hf (fun r hr => hm r (by omega))
      (A := A) (by omega) (by omega) x, h0]
    exact (map_zero _).symm

include hγ in
/-- Cohomology keeps short exact sequences when the levels keep those of Satake modules. -/
theorem shortExact_map_cohomology_of_levels [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H)
    (hex : ∀ n (S : ShortComplex (SheafOfModules.{u}
        (differentialOperatorSheaf (ρ.latticeAmbient n k)))), S.ShortExact →
      ρ.IsSatakeModule P n S.X₁ → ρ.IsSatakeModule P n S.X₂ → ρ.IsSatakeModule P n S.X₃ →
        Function.Injective ((totalPointPushforward (ρ.latticeAmbient n k)).map S.f).hom ∧
        Function.Exact ((totalPointPushforward (ρ.latticeAmbient n k)).map S.f).hom
          ((totalPointPushforward (ρ.latticeAmbient n k)).map S.g).hom ∧
        Function.Surjective ((totalPointPushforward (ρ.latticeAmbient n k)).map S.g).hom)
    {A E B : ρ.SatakeCategory P} {i : A ⟶ E} {q : E ⟶ B} {w : i ≫ q = 0}
    (hS : (ShortComplex.mk i q w).ShortExact) :
    Function.Injective ((ρ.cohomology P γ).map i).hom ∧
    Function.Exact ((ρ.cohomology P γ).map i).hom ((ρ.cohomology P γ).map q).hom ∧
    Function.Surjective ((ρ.cohomology P γ).map q).hom := by
  obtain ⟨f, g, m, hf, hg, hfc, hlev⟩ := exists_forall_shortExact_level hG hS
  obtain ⟨a, ha⟩ := A.property
  obtain ⟨e, he⟩ := E.property
  obtain ⟨b, hb⟩ := B.property
  obtain ⟨m', hgc⟩ := g.2
  obtain ⟨n, hn⟩ : ∃ n, m + m' + a + e + b + StableSystem.start A.obj + StableSystem.start E.obj +
      StableSystem.start B.obj ≤ n := ⟨_, le_rfl⟩
  obtain ⟨wn, hSn⟩ := hlev n (by omega)
  have h := hex n _ hSn (ha n (by omega)) (he n (by omega)) (hb n (by omega))
  have hA : StableSystem.start A.obj ≤ n := by omega
  have hE : StableSystem.start E.obj ≤ n := by omega
  have hB : StableSystem.start B.obj ≤ n := by omega
  exact exact_map_of_bijective_ladder (bijective_cohomologyLevel P ρ γ hγ A hA)
    (bijective_cohomologyLevel P ρ γ hγ E hE) (bijective_cohomologyLevel P ρ γ hγ B hB)
    (cohomology_map_cohomologyLevel P ρ γ i f hf (fun r hr => hfc r (by omega)) hA hE)
    (cohomology_map_cohomologyLevel P ρ γ q g hg (fun r hr => hgc r (by omega)) hE hB)
    (S := ShortComplex.mk (f.1 n) (g.1 n) wn) rfl rfl rfl HEq.rfl HEq.rfl h

include hγ in
/-- **Cohomology is exact** when it is at the levels. -/
theorem exact_cohomology_of_levels [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H)
    (hex : ∀ n (S : ShortComplex (SheafOfModules.{u}
        (differentialOperatorSheaf (ρ.latticeAmbient n k)))), S.ShortExact →
      ρ.IsSatakeModule P n S.X₁ → ρ.IsSatakeModule P n S.X₂ → ρ.IsSatakeModule P n S.X₃ →
        Function.Injective ((totalPointPushforward (ρ.latticeAmbient n k)).map S.f).hom ∧
        Function.Exact ((totalPointPushforward (ρ.latticeAmbient n k)).map S.f).hom
          ((totalPointPushforward (ρ.latticeAmbient n k)).map S.g).hom ∧
        Function.Surjective ((totalPointPushforward (ρ.latticeAmbient n k)).map S.g).hom) :
    PreservesFiniteLimits (ρ.cohomology P γ) ∧ PreservesFiniteColimits (ρ.cohomology P γ) := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  obtain ⟨hnm, hne, hfp, _, _⟩ := abelian_axioms_satakeCategory ρ P
  let _ : Abelian (ρ.SatakeCategory P) :=
    { toIsNormalMonoCategory := hnm
      toIsNormalEpiCategory := hne
      has_finite_products := hfp }
  have := additive_cohomology ρ P γ
  refine ((ρ.cohomology P γ).exact_tfae.out 0 3).1 fun S hS => ?_
  obtain ⟨h₁, h₂, h₃⟩ := shortExact_map_cohomology_of_levels P ρ γ hγ hG hex (w := S.zero) hS
  exact { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 h₂
          mono_f := (ModuleCat.mono_iff_injective _).2 h₁
          epi_g := (ModuleCat.epi_iff_surjective _).2 h₃ }

end LanglandsSatake

end
