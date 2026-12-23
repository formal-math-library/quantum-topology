import Canon.Lemmas.AffineGroup.Torsor.Basic
import Canon.Lemmas.LanglandsSpectral.LS.DerivationFlat
import Canon.Lemmas.LanglandsSpectral.LS.OrbitEquations
import Canon.Lemmas.LanglandsSpectral.LS.OrbitPoints
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The orbit of a horizontal nilpotent section

Let `T` be a torsor algebra over an affine smooth curve `Spec S` with a derivation over a vector
field without zeros, and let `c` be an equivariant linear map from the Lie algebra to the
constants of the derivation, as a horizontal section of the coadjoint bundle gives.  If `c` is
nilpotent then at all points of the curve it lies in one orbit, as an orbit cannot change between
the generic point and a special one: the rank cannot drop there, nor can it grow.  The points of
the torsor that satisfy the equations of that orbit differ by points of its parabolic subgroup.

## Main results

* `LanglandsSpectral.exists_point_of_type`: every point of the torsor has a translate of some
  type.
* `LanglandsSpectral.exists_adjoint_eq_of_generic`: the type is that of the generic point.
* `LanglandsSpectral.exists_point_of_point`: one type over all points of the curve.
* `LanglandsSpectral.apply_translation_eq_zero`: translations between solutions of the equations.
-/

noncomputable section

open Coalgebra WithConv HopfAlgebra Module
open scoped TensorProduct

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {T : Type u} [CommRing T] [Algebra k T] {ρ : RightComodule k H T}
  {hρ : ρ.IsAlgebraCoaction} {c : PointDerivation k H →ₗ[k] T}
  (hc : ∀ η, ρ.coact (c η) = c.rTensor H (show PointDerivation k H ⊗[k] H from
    (adjointComodule k H).toRightComodule.coact η))
  {B : Type w} [CommRing B] [Algebra k B]

include hc in
/-- An equivariant map at a translate of a point. -/
theorem act_apply_of_equivariant (x : T →ₐ[k] B) (g : WithConv (H →ₐ[k] B))
    (η : PointDerivation k H) :
    hρ.act x g (c η) = TensorProduct.lift ((LinearMap.mul k B).compl₁₂
      (x.toLinearMap ∘ₗ c) g.ofConv.toLinearMap)
      (show PointDerivation k H ⊗[k] H from
        (adjointComodule k H).toRightComodule.coact η) := by
  rw [RightComodule.IsAlgebraCoaction.act_apply, hc]
  generalize (show PointDerivation k H ⊗[k] H from
    (adjointComodule k H).toRightComodule.coact η) = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp

include hc in
/-- Translating a point of the orbit of a form translates the conjugating point. -/
theorem act_apply_eq_orbitFunction {x : T →ₐ[k] B} {l : Dual k (PointDerivation k H)}
    {a : WithConv (H →ₐ[k] B)} (hx : ∀ η, x (c η) = a.ofConv (orbitFunction k H l η))
    (g : WithConv (H →ₐ[k] B)) (η : PointDerivation k H) :
    hρ.act x g (c η) = (a * g).ofConv (orbitFunction k H l η) := by
  rw [act_apply_of_equivariant hc, mul_apply_orbitFunction,
    show x.toLinearMap ∘ₗ c = a.ofConv.toLinearMap ∘ₗ orbitFunction k H l from LinearMap.ext hx]

omit [Algebra.FiniteType k H] in
/-- The points of a Hopf algebra with values in a commutative algebra are invertible. -/
theorem exists_inverse_point (g : WithConv (H →ₐ[k] B)) :
    ∃ g' : WithConv (H →ₐ[k] B), g' * g = 1 ∧ g * g' = 1 := by
  refine ⟨toConv (g.ofConv.comp (antipodeAlgHom k H)), g.comp_antipode_mul, ?_⟩
  set g' := toConv (g.ofConv.comp (antipodeAlgHom k H))
  set g'' := toConv (g'.ofConv.comp (antipodeAlgHom k H))
  have h : g'' = g := calc
    g'' = g'' * (g' * g) := by rw [g.comp_antipode_mul, mul_one]
    _ = g := by rw [← mul_assoc, g'.comp_antipode_mul, one_mul]
  conv_lhs => rw [← h]
  exact g'.comp_antipode_mul

/-- The unit at an orbit function. -/
theorem one_apply_orbitFunction (l : Dual k (PointDerivation k H)) (η : PointDerivation k H) :
    (1 : WithConv (H →ₐ[k] B)).ofConv (orbitFunction k H l η) = algebraMap k B (l η) :=
  (AlgHom.convOne_apply _).trans (congrArg _ (counit_orbitFunction l η))

variable [IsAlgClosed k] [CharZero k] {M : FDComod k H}
  (hnd : (LieModule.traceForm k (PointDerivation k H) M).Nondegenerate)

include hc in
omit [IsAlgClosed k] [CharZero k] in
/-- A point whose value is a conjugate of `e` has a translate with value `e`. -/
theorem exists_point_adjoint {x : T →ₐ[k] B} {e : PointDerivation k H}
    {a : WithConv (H →ₐ[k] k)}
    (hx : ∀ η, x (c η) = algebraMap k B (LieModule.traceForm k (PointDerivation k H) M
      (lieAdjointRepresentation k H a e) η)) :
    ∃ g : WithConv (H →ₐ[k] B), ∀ η, hρ.act x g (c η) =
      algebraMap k B (LieModule.traceForm k (PointDerivation k H) M e η) := by
  let b : WithConv (H →ₐ[k] B) := toConv ((Algebra.ofId k B).comp (a⁻¹).ofConv)
  have hb : ∀ η, x (c η) = b.ofConv (orbitFunction k H
      (LieModule.traceForm k (PointDerivation k H) M e) η) := fun η => by
    rw [hx]
    change _ = algebraMap k B ((a⁻¹).ofConv (orbitFunction k H _ η))
    rw [point_orbitFunction]
    refine congrArg (algebraMap k B) ?_
    conv_lhs => rw [← Representation.self_inv_apply (lieAdjointRepresentation k H) a η]
    exact traceForm_lieAdjointRepresentation M a e _
  obtain ⟨b', -, hb'⟩ := exists_inverse_point b
  exact ⟨b', fun η => by rw [act_apply_eq_orbitFunction hc hb, hb', one_apply_orbitFunction]⟩

variable {S : Type u} [CommRing S] [Algebra k S] [Algebra S T] [IsScalarTower k S T]
  [Algebra.FiniteType S T] (htor : hρ.IsTorsor S)
  (hnil : ∀ n : ℕ, 0 < n →
    ∀ p ∈ LinearMap.range (SymmetricAlgebra.ι k (PointDerivation k H)) ^ n,
      (∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g p = p) →
        SymmetricAlgebra.lift c p = 0)

section Representatives

variable {X : Type u} [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι : Type v} [Finite ι]
  {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y} (F : RootDecomposition φ R)
  {E : Set (PointDerivation k H)} (hE : E.Finite)
  (hcover : ∀ y ∈ nilpotentCone k H, ∃ e ∈ E, ∃ g, lieAdjointRepresentation k H g e = y)
  {K : Type w} [Field K] [IsAlgClosed K] [Algebra k K]

include hc hnd htor hnil F hE hcover in
/-- **Over every point of the base some point of the torsor has a value in a set of
representatives.** -/
theorem exists_point_of_type (ψ : S →ₐ[k] K) :
    ∃ e ∈ E, ∃ x : T →ₐ[k] K, (∀ a, x (algebraMap S T a) = ψ a) ∧
      ∀ η, x (c η) = algebraMap k K (LieModule.traceForm k (PointDerivation k H) M e η) := by
  let _ : Algebra S K := ψ.toRingHom.toAlgebra
  have : IsScalarTower k S K := .of_algebraMap_eq fun a => (ψ.commutes a).symm
  have := htor.faithfullyFlat
  have : Nontrivial (K ⊗[S] T) := by
    have := Module.FaithfullyFlat.lTensor_nontrivial S T K
    exact (TensorProduct.comm S K T).toEquiv.nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (K ⊗[S] T)
  obtain ⟨y, -⟩ := OpenOrbit.exists_ker_eq (k := K) m
  let y' : T →ₐ[S] K := (y.restrictScalars S).comp Algebra.TensorProduct.includeRight
  let x₀ : T →ₐ[k] K := y'.restrictScalars k
  obtain ⟨e, he, g, hg⟩ := exists_point_orbit hnd F hE hcover (x₀.toLinearMap ∘ₗ c)
    fun n hn p hp hinv => by
      rw [show SymmetricAlgebra.lift (x₀.toLinearMap ∘ₗ c) = x₀.comp (SymmetricAlgebra.lift c) from
        SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ => by simp), AlgHom.comp_apply,
        hnil n hn p hp hinv, map_zero]
  obtain ⟨g', -, hg'⟩ := exists_inverse_point (toConv g)
  refine ⟨e, he, hρ.act x₀ g', fun a => ?_, fun η => ?_⟩
  · rw [hρ.act_algebraMap htor.isInvariantOver]
    exact y'.commutes a
  · rw [act_apply_eq_orbitFunction hc (a := toConv g) (fun η => (hg η).symm), hg',
      one_apply_orbitFunction]

end Representatives

variable [IsDedekindDomain S] [IsNoetherianRing T] {d : Derivation k S S}
  (hd : ∀ I : Ideal S, I ≠ ⊥ → (∀ a ∈ I, d a ∈ I) → I = ⊤) {D : Derivation k T T}
  (hD : ∀ a, D (algebraMap S T a) = algebraMap S T (d a)) (hDc : ∀ η, D (c η) = 0)
  {L : Type u} [Field L] [IsAlgClosed L] [Algebra k L] [Algebra S L] [IsScalarTower k S L]
  (hL : Function.Injective (algebraMap S L))

include hd hD hDc in
omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType S T] [Algebra.FiniteType k H]
  [IsScalarTower k S T] in
/-- The functions on the solutions of equations among the values are flat over the base. -/
theorem flat_quotient_span_image (W : Set (PointDerivation k H)) :
    Module.Flat S (T ⧸ Ideal.span (c '' W)) := by
  have hstab : ∀ a, Ideal.Quotient.mk (Ideal.span (c '' W)) a = 0 →
      Ideal.Quotient.mk (Ideal.span (c '' W)) (D a) = 0 := fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.2 (derivation_mem_span_of_constants D
      (by rintro _ ⟨η, -, rfl⟩; exact hDc η) (Ideal.Quotient.eq_zero_iff_mem.1 ha))
  let D' : Derivation k (T ⧸ Ideal.span (c '' W)) (T ⧸ Ideal.span (c '' W)) :=
    Derivation.liftOfSurjective (f := Ideal.Quotient.mkₐ k (Ideal.span (c '' W)))
      (Ideal.Quotient.mkₐ_surjective k _) (d := D) hstab
  refine flat_of_derivation hd (D := D') fun a => ?_
  change D' (Ideal.Quotient.mkₐ k _ (algebraMap S T a)) = Ideal.Quotient.mk _ (algebraMap S T (d a))
  rw [← hD]
  exact Derivation.liftOfSurjective_apply (f := Ideal.Quotient.mkₐ k (Ideal.span (c '' W))) _ _ _

include hc hnd htor hd hD hDc hL in
/-- **The orbit does not change between the generic point and another one.** -/
theorem exists_adjoint_eq_of_generic {xg : T →ₐ[k] L}
    (hxg : ∀ a, xg (algebraMap S T a) = algebraMap S L a) {eg : PointDerivation k H}
    (hxgc : ∀ η, xg (c η) =
      algebraMap k L (LieModule.traceForm k (PointDerivation k H) M eg η))
    {K : Type w} [Field K] [Algebra k K] {x : T →ₐ[k] K} {e f : PointDerivation k H}
    (he : e ∈ nilpotentCone k H) (hf : ⁅⁅e, f⁆, e⁆ = (2 : k) • e)
    (hxc : ∀ η, x (c η) = algebraMap k K (LieModule.traceForm k (PointDerivation k H) M e η)) :
    ∃ a : WithConv (H →ₐ[k] k), lieAdjointRepresentation k H a e = eg := by
  set Bf := LieModule.traceForm k (PointDerivation k H) M
  have hgen : ∀ y : T →ₐ[S] L, ∃ g : WithConv (H →ₐ[k] L), ∀ η,
      y (c η) = g.ofConv (orbitFunction k H (Bf eg) η) := fun y => by
    obtain ⟨g, hg, -⟩ := htor.existsUnique_act_eq xg (y.restrictScalars k)
      fun a => (hxg a).trans (y.commutes a).symm
    refine ⟨g, fun η => ?_⟩
    rw [show y (c η) = hρ.act xg g (c η) by rw [hg]; rfl,
      act_apply_eq_orbitFunction hc (a := 1) (fun η => (hxgc η).trans
        (one_apply_orbitFunction _ η).symm), one_mul]
  -- the rank does not drop
  have hle : finrank k (LinearMap.range (LieAlgebra.ad k (PointDerivation k H) e)) ≤
      finrank k (LinearMap.range (LieAlgebra.ad k (PointDerivation k H) eg)) := by
    by_contra hlt
    obtain ⟨ω, hω1, hω⟩ := exists_det_traceForm hnd e
    have := htor.faithfullyFlat
    have hn : IsNilpotent (Matrix.of fun i j => c (ω i j)).det := by
      refine isNilpotent_of_forall_algHom (S := S) L hL fun y => ?_
      obtain ⟨g, hg⟩ := hgen y
      rw [AlgHom.map_det]
      refine Eq.trans ?_ ((congrArg g.ofConv (det_orbitFunction_eq_zero hω
        (not_le.1 hlt))).trans (map_zero _))
      rw [AlgHom.map_det]
      congr 1
      ext i j
      exact hg _
    have hx1 : x (Matrix.of fun i j => c (ω i j)).det = 1 := by
      rw [AlgHom.map_det, ← map_one (algebraMap k K), ← hω1, RingHom.map_det]
      congr 1
      ext i j
      exact hxc _
    exact one_ne_zero (hx1.symm.trans (hn.map x).eq_zero)
  -- nor does it grow, and if it stays the orbit is the same
  set U := Bf.orthogonal (weightAtLeast k ⁅e, f⁆ 2)
  have hU : ∀ η ∈ U, x (c η) = 0 := fun η hη => by
    rw [hxc, show Bf e η = 0 from hη e (mem_weightAtLeast_two hf), map_zero]
  have := flat_quotient_span_image hd hD hDc (U : Set (PointDerivation k H))
  have : Nontrivial (T ⧸ Ideal.span (c '' U)) :=
    Ideal.Quotient.nontrivial_iff.2 fun h => RingHom.ker_ne_top x (top_le_iff.1 (h ▸
      Ideal.span_le.2 (Set.image_subset_iff.2 fun η hη => RingHom.mem_ker.2 (hU η hη))))
  obtain ⟨y⟩ := exists_algHom_of_flat (S := S) (R := T ⧸ Ideal.span (c '' U)) L hL
  obtain ⟨g, hg⟩ := hgen (y.comp (Ideal.Quotient.mkₐ S _))
  obtain ⟨-, h⟩ := exists_adjoint_eq_of_point hnd he hf g.ofConv (e := eg) fun η hη =>
    (hg η).symm.trans ((congrArg y (Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.subset_span (Set.mem_image_of_mem _ hη)))).trans (map_zero y))
  exact h hle

section Constant

variable {X : Type u} [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι : Type v} [Finite ι]
  {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y} (F : RootDecomposition φ R)
  {E : Set (PointDerivation k H)} (hE : E.Finite)
  (hEJM : ∀ e ∈ E, e ∈ nilpotentCone k H ∧ ∃ f : PointDerivation k H, ⁅⁅e, f⁆, e⁆ = (2 : k) • e)
  (hcover : ∀ y ∈ nilpotentCone k H, ∃ e ∈ E, ∃ g, lieAdjointRepresentation k H g e = y)

include hc hnd htor hnil hd hD hDc F hE hEJM hcover in
/-- **One orbit over the whole base.** -/
theorem exists_point_of_point {K₀ : Type w} [Field K₀] [Algebra k K₀] {x₀ : T →ₐ[k] K₀}
    {e f : PointDerivation k H} (he : e ∈ nilpotentCone k H) (hf : ⁅⁅e, f⁆, e⁆ = (2 : k) • e)
    (hx₀ : ∀ η, x₀ (c η) = algebraMap k K₀ (LieModule.traceForm k (PointDerivation k H) M e η))
    {K : Type w} [Field K] [IsAlgClosed K] [Algebra k K] (ψ : S →ₐ[k] K) :
    ∃ x : T →ₐ[k] K, (∀ a, x (algebraMap S T a) = ψ a) ∧
      ∀ η, x (c η) = algebraMap k K (LieModule.traceForm k (PointDerivation k H) M e η) := by
  let L := AlgebraicClosure (FractionRing S)
  have hL : Function.Injective (algebraMap S L) := by
    rw [IsScalarTower.algebraMap_eq S (FractionRing S) L]
    exact (algebraMap (FractionRing S) L).injective.comp (IsFractionRing.injective _ _)
  obtain ⟨eg, -, xg, hxg, hxgc⟩ :=
    exists_point_of_type hc hnd htor hnil F hE hcover (IsScalarTower.toAlgHom k S L)
  obtain ⟨e', he', x', hx', hx'c⟩ := exists_point_of_type hc hnd htor hnil F hE hcover ψ
  obtain ⟨he'n, f', hf'⟩ := hEJM e' he'
  obtain ⟨a, ha⟩ := exists_adjoint_eq_of_generic hc hnd htor hd hD hDc hL hxg hxgc he hf hx₀
  obtain ⟨a', ha'⟩ :=
    exists_adjoint_eq_of_generic hc hnd htor hd hD hDc hL hxg hxgc he'n hf' hx'c
  have hconj : lieAdjointRepresentation k H (a'⁻¹ * a) e = e' := by
    rw [map_mul, Module.End.mul_apply, ha, ← ha', Representation.inv_self_apply]
  obtain ⟨g, hg⟩ := exists_point_adjoint hc (hρ := hρ) (M := M) (a := a'⁻¹ * a) (e := e)
    (x := x') fun η => by rw [hconj, hx'c]
  exact ⟨hρ.act x' g, fun s => (hρ.act_algebraMap htor.isInvariantOver x' g s).trans (hx' s), hg⟩

end Constant

variable {H' : Type u} [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H')
  (hπ : Function.Surjective π) {l : Dual k (PointDerivation k H)}
  (hker : RingHom.ker (π : H →ₐ[k] H') =
    Ideal.span (orbitFunction k H l '' {η | π (orbitFunction k H l η) = 0}))

include hc hπ hker in
omit [IsAlgClosed k] [CharZero k] [IsNoetherianRing T] in
/-- The translation from a point with value `l` to a solution of the equations is a point of the
subgroup. -/
theorem exists_point_comp_of_act_eq {x z : T →ₐ[k] B}
    (hx : ∀ η, x (c η) = algebraMap k B (l η))
    (hz : ∀ η, π (orbitFunction k H l η) = 0 → z (c η) = 0) {b : WithConv (H →ₐ[k] B)}
    (hb : hρ.act x b = z) :
    ∃ v : WithConv (H' →ₐ[k] B), b = toConv (v.ofConv.comp (π : H →ₐ[k] H')) := by
  have hkill : RingHom.ker (π : H →ₐ[k] H') ≤ RingHom.ker b.ofConv := by
    rw [hker, Ideal.span_le]
    rintro _ ⟨η, hη, rfl⟩
    refine RingHom.mem_ker.2 ?_
    rw [← hz η hη, ← hb, act_apply_eq_orbitFunction hc (a := 1) (l := l)
      (fun η => (hx η).trans (one_apply_orbitFunction l η).symm), one_mul]
  exact ⟨toConv (AlgHom.liftOfSurjective (π : H →ₐ[k] H') hπ b.ofConv hkill),
    WithConv.ofConv_injective (AlgHom.liftOfSurjective_comp _ _ _ _).symm⟩

include hc htor hπ hker in
omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType S T] [IsDedekindDomain S]
  [IsNoetherianRing T] in
/-- Two solutions of the equations and a point with value `l`, all over the same point of the
base, differ by points of the subgroup. -/
theorem apply_translation_eq_zero_of_point {x₀ x y : T →ₐ[k] B}
    (hx₀ : ∀ η, x₀ (c η) = algebraMap k B (l η))
    (hx : ∀ η, π (orbitFunction k H l η) = 0 → x (c η) = 0)
    (hy : ∀ η, π (orbitFunction k H l η) = 0 → y (c η) = 0)
    (h₀x : ∀ a, x₀ (algebraMap S T a) = x (algebraMap S T a)) {g : WithConv (H →ₐ[k] B)}
    (hg : hρ.act x g = y) {a : H} (ha : π a = 0) : g.ofConv a = 0 := by
  obtain ⟨b, hb, -⟩ := htor.existsUnique_act_eq x₀ x h₀x
  obtain ⟨v, hv⟩ := exists_point_comp_of_act_eq hc π hπ hker hx₀ hx hb
  have hb' : hρ.act x₀ (b * g) = y := by rw [← hρ.act_act, hb, hg]
  obtain ⟨v', hv'⟩ := exists_point_comp_of_act_eq hc π hπ hker hx₀ hy hb'
  obtain ⟨v'', hv'', -⟩ := exists_inverse_point v
  have hg' : g = toConv ((v'' * v').ofConv.comp (π : H →ₐ[k] H')) := by
    have h1 : toConv (v''.ofConv.comp (π : H →ₐ[k] H')) * b = 1 := by
      rw [hv]
      refine WithConv.ofConv_injective ?_
      refine (AlgHom.convMul_comp_bialgHom_distrib v'' v π).symm.trans ?_
      rw [hv'']
      exact AlgHom.ext fun z => by simp [AlgHom.convOne_apply]
    rw [← one_mul g, ← h1, mul_assoc, hv']
    exact WithConv.ofConv_injective (AlgHom.convMul_comp_bialgHom_distrib v'' v' π).symm
  rw [hg']
  simp [ha]

include hc htor hπ hker hd hD hDc hL in
omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType S T] [IsAlgClosed L] in
/-- **Translations between solutions of the equations lie in the subgroup**: given one solution
over the generic point with value `l`, the translation between two solutions over the same point
of the base is a point of the subgroup. -/
theorem apply_translation_eq_zero {xg : T →ₐ[k] L}
    (hxg : ∀ a, xg (algebraMap S T a) = algebraMap S L a)
    (hxgc : ∀ η, xg (c η) = algebraMap k L (l η))
    {x y : T →ₐ[k] B} (hx : ∀ η, π (orbitFunction k H l η) = 0 → x (c η) = 0)
    (hy : ∀ η, π (orbitFunction k H l η) = 0 → y (c η) = 0)
    (hxy : ∀ a, x (algebraMap S T a) = y (algebraMap S T a)) {g : WithConv (H →ₐ[k] B)}
    (hg : hρ.act x g = y) {a : H} (ha : π a = 0) : g.ofConv a = 0 := by
  let I := Ideal.span (c '' {η | π (orbitFunction k H l η) = 0})
  have := flat_quotient_span_image hd hD hDc {η | π (orbitFunction k H l η) = 0}
  have hIW : ∀ η, π (orbitFunction k H l η) = 0 → Ideal.Quotient.mk I (c η) = 0 := fun η hη =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨η, hη, rfl⟩)
  -- the universal pair of solutions
  let P := (T ⧸ I) ⊗[S] (T ⧸ I)
  let p : T →ₐ[k] P := ((Algebra.TensorProduct.includeLeft (S := S)).restrictScalars k).comp
    (Ideal.Quotient.mkₐ k I)
  let q : T →ₐ[k] P := ((Algebra.TensorProduct.includeRight (R := S)).restrictScalars k).comp
    (Ideal.Quotient.mkₐ k I)
  have hp : ∀ s, p (algebraMap S T s) = algebraMap S P s := fun s =>
    (Algebra.TensorProduct.includeLeft (R := S) (S := S) (A := T ⧸ I) (B := T ⧸ I)).commutes s
  have hq : ∀ s, q (algebraMap S T s) = algebraMap S P s := fun s =>
    (Algebra.TensorProduct.includeRight (R := S) (A := T ⧸ I) (B := T ⧸ I)).commutes s
  obtain ⟨u, hu, -⟩ := htor.existsUnique_act_eq p q fun s => (hp s).trans (hq s).symm
  have huπ : (Algebra.TensorProduct.includeRight : P →ₐ[S] L ⊗[S] P) (u.ofConv a) = 0 := by
    let i : P →ₐ[k] L ⊗[S] P := (Algebra.TensorProduct.includeRight (R := S)).restrictScalars k
    let x₀ : T →ₐ[k] L ⊗[S] P :=
      ((Algebra.TensorProduct.includeLeft (S := S)).restrictScalars k).comp xg
    refine apply_translation_eq_zero_of_point (B := L ⊗[S] P) hc htor π hπ hker (x₀ := x₀)
      (x := i.comp p)
      (y := i.comp q) (g := toConv (i.comp u.ofConv)) (fun η => by simp [x₀, hxgc])
      (fun η hη => by simp [i, p, hIW η hη]) (fun η hη => by simp [i, q, hIW η hη])
      (fun s => by simp [x₀, i, hxg, hp, Algebra.TensorProduct.tmul_one_eq_one_tmul])
      ?_ ha
    rw [← hρ.comp_act, hu]
  have hu0 : u.ofConv a = 0 :=
    injective_includeRight_of_flat (R := P) hL (huπ.trans (map_zero _).symm)
  -- an arbitrary pair comes from the universal one
  let _ : Algebra S B := (x.toRingHom.comp (algebraMap S T)).toAlgebra
  let xS : T →ₐ[S] B := { x.toRingHom with commutes' := fun _ => rfl }
  let yS : T →ₐ[S] B := { y.toRingHom with commutes' := fun s => (hxy s).symm }
  let xI : T ⧸ I →ₐ[S] B := Ideal.Quotient.liftₐ I xS fun z hz =>
    RingHom.mem_ker.1 ((Ideal.span_le (I := RingHom.ker xS)).2
      (Set.image_subset_iff.2 fun η (hη : π (orbitFunction k H l η) = 0) =>
        show c η ∈ RingHom.ker xS from RingHom.mem_ker.2 (hx η hη)) hz)
  let yI : T ⧸ I →ₐ[S] B := Ideal.Quotient.liftₐ I yS fun z hz =>
    RingHom.mem_ker.1 ((Ideal.span_le (I := RingHom.ker yS)).2
      (Set.image_subset_iff.2 fun η (hη : π (orbitFunction k H l η) = 0) =>
        show c η ∈ RingHom.ker yS from RingHom.mem_ker.2 (hy η hη)) hz)
  let Φ : P →+* B := (Algebra.TensorProduct.lift xI yI fun _ _ => Commute.all _ _).toRingHom
  have hxI : ∀ t, xI (Ideal.Quotient.mk I t) = x t := fun _ => rfl
  have hyI : ∀ t, yI (Ideal.Quotient.mk I t) = y t := fun _ => rfl
  have hΦx : ∀ t, Φ (p t) = x t := fun t =>
    (Algebra.TensorProduct.lift_tmul (R := S) (S := S) xI yI _ (Ideal.Quotient.mk I t) 1).trans
      (by rw [hxI, map_one, mul_one])
  have hΦy : ∀ t, Φ (q t) = y t := fun t =>
    (Algebra.TensorProduct.lift_tmul (R := S) (S := S) xI yI _ 1 (Ideal.Quotient.mk I t)).trans
      (by rw [hyI, map_one, one_mul])
  have hΦk : ∀ z : k, Φ (algebraMap k P z) = algebraMap k B z := fun z => by
    have := hΦx (algebraMap k T z)
    rwa [AlgHom.commutes, AlgHom.commutes] at this
  let Φk : P →ₐ[k] B := { Φ with commutes' := hΦk }
  have hgu : g = toConv (Φk.comp u.ofConv) := (htor.existsUnique_act_eq x y hxy).unique hg <| by
    have h1 : Φk.comp p = x := AlgHom.ext hΦx
    have h2 : Φk.comp q = y := AlgHom.ext hΦy
    rw [← h1, ← hρ.comp_act, hu, h2]
  rw [hgu]
  change Φk (u.ofConv a) = 0
  rw [hu0, map_zero]

end LanglandsSpectral
