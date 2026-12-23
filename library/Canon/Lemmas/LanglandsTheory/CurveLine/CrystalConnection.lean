import Canon.Lemmas.LanglandsTheory.CurveLine.CrystalModules
import Canon.Lemmas.LanglandsTheory.CurveLine.InvertibleOfDerivation
import Mathlib.Algebra.DualNumber

/-!
# The connection on the module of a crystal at a point

Two maps of algebras that agree up to nilpotents are one map on reductions, so the module of a
crystal at a point of an algebra `A` comes with an identification of its base changes along
`a ↦ a` and `a ↦ a + D a ε` to the dual numbers, for every derivation `D` of `A`: a connection
along `D`.  Over a Dedekind domain with enough derivation this makes a module which is torsion
free of generic rank one, with non-zero values at the closed points, invertible.

## Main results

* `LanglandsTheory.CrystalPoint.exists_connection`
* `LanglandsTheory.CrystalPoint.invertible_modules`
-/

universe u

open CategoryTheory Simplicial SSet DerivedGeometry InfinityCat
open scoped DualNumber

noncomputable section

namespace LanglandsTheory

/-- Two deformations of a module along maps to an extension `S` of its ring by itself, with a
common left inverse, the first a base change, give a connection. -/
theorem exists_connection_of_deformation {A S : Type*} [CommRing A] [CommRing S]
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module S N] {φ : A →+* S}
    (fst : S →+* A) (snd : S →+ A)
    (hsnd : ∀ s t, snd (s * t) = fst s * snd t + snd s * fst t)
    (hφ₁ : ∀ a, fst (φ a) = a) (hφ₂ : ∀ a, snd (φ a) = 0)
    (g₀ : M →ₛₗ[φ] N) (hg₀ : g₀.IsSemilinearBaseChange) (ψ : A → S) (hψ : ∀ a, fst (ψ a) = a)
    (g₁ : M →+ N) (hg₁ : ∀ a m, g₁ (a • m) = ψ a • g₁ m)
    (τ : N →+ M) (hτ : ∀ (s : S) (x : N), τ (s • x) = fst s • τ x)
    (hτ₀ : ∀ m, τ (g₀ m) = m) (hτ₁ : ∀ m, τ (g₁ m) = m) :
    ∃ nabla : M →+ M, ∀ (a : A) (m : M), nabla (a • m) = snd (ψ a) • m + a • nabla m := by
  let := φ.toAlgebra
  let T : TensorProduct A S M →+ M := TensorProduct.liftAddHom
    ((smulAddHom A M).comp snd)
    fun r s m => by
      change snd (φ r * s) • m = snd s • r • m
      rw [smul_smul, hsnd, hφ₁, hφ₂, zero_mul, add_zero, mul_comm]
  let e := AddEquiv.ofBijective g₀.tensorLift ((LinearMap.isSemilinearBaseChange_iff g₀).1 hg₀)
  have hq (s : S) (m : M) : T (e.symm (s • g₀ m)) = snd s • m := by
    rw [show e.symm (s • g₀ m) = s ⊗ₜ[A] m from e.symm_apply_eq.2 rfl]
    rfl
  have hmul (s : S) (x : N) : T (e.symm (s • x)) = fst s • T (e.symm x) + snd s • τ x := by
    obtain ⟨z, rfl⟩ := e.surjective x
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul t m =>
      rw [show e (t ⊗ₜ[A] m) = t • g₀ m from rfl, ← mul_smul, hq, hq, hτ, hτ₀, hsnd, add_smul,
        mul_smul, mul_smul]
    | add x y hx hy =>
      simp only [map_add, smul_add, hx, hy]
      abel
  refine ⟨(T.comp e.symm.toAddMonoidHom).comp g₁, fun a m => ?_⟩
  change T (e.symm (g₁ (a • m))) = snd (ψ a) • m + a • T (e.symm (g₁ m))
  rw [hg₁, hmul, hτ₁, hψ, add_comm]

variable {k : Type u} [Field k] [CharZero k]

/-- Maps of algebras that agree up to nilpotents agree on reduced components of resolutions. -/
theorem resolvedReduction_map_eq {A B : CommAlgCat.{u} k} (f g : A ⟶ B)
    (h : ∀ a, IsNilpotent (f.hom a - g.hom a)) :
    (resolvedReduction k).map f = (resolvedReduction k).map g := by
  rw [← cancel_mono ((resolvedReductionIso k).hom.app B), NatTrans.naturality,
    NatTrans.naturality]
  congr 1
  ext x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq.2 (mem_nilradical.2 (h x))

namespace CrystalPoint

variable {X : ClassicalPrestack k}

/-- A point lifts every map out of its algebra. -/
theorem exists_pushforward (z : CrystalPoint X) {B : CommAlgCat.{u} k} (f : z.alg ⟶ B) :
    ∃ (b : X.obj) (φ : z.pt ⟶ b) (hb : X.p.obj b = (resolvedReduction k).obj B),
      X.p.map φ = eqToHom z.p_pt ≫ (resolvedReduction k).map f ≫ eqToHom hb.symm := by
  obtain ⟨b, φ, hφ⟩ := X.exists_lift z.pt (eqToHom z.p_pt ≫ (resolvedReduction k).map f)
  refine ⟨b, φ, IsHomLift.codomain_eq X.p (eqToHom z.p_pt ≫ (resolvedReduction k).map f) φ, ?_⟩
  simpa using IsHomLift.fac' X.p (eqToHom z.p_pt ≫ (resolvedReduction k).map f) φ

/-- The push of a point along a map out of its algebra. -/
def pushforward (z : CrystalPoint X) {B : CommAlgCat.{u} k} (f : z.alg ⟶ B) : CrystalPoint X :=
  ⟨B, (z.exists_pushforward f).choose, (z.exists_pushforward f).choose_spec.choose_spec.choose⟩

/-- The arrow to the push of a point. -/
def toPushforward (z : CrystalPoint X) {B : CommAlgCat.{u} k} (f : z.alg ⟶ B) :
    z ⟶ z.pushforward f :=
  ⟨f, (z.exists_pushforward f).choose_spec.choose,
    (z.exists_pushforward f).choose_spec.choose_spec.choose_spec⟩

/-- An arrow factors through every other one with the same source over a factorisation of its map
of algebras. -/
theorem exists_factor {z w v : CrystalPoint X} (φ : z ⟶ w) (h : z ⟶ v) (g : w.alg ⟶ v.alg)
    (hg : φ.alg ≫ g = h.alg) : ∃ χ : w ⟶ v, χ.alg = g ∧ φ ≫ χ = h := by
  have := X.isStronglyCocartesian φ.pt
  have hb : X.p.map h.pt = X.p.map φ.pt ≫
      (eqToHom w.p_pt ≫ (resolvedReduction k).map g ≫ eqToHom v.p_pt.symm) := by
    simp [h.p_pt, φ.p_pt, ← hg]
  obtain ⟨χ, ⟨hχ, hc⟩, -⟩ := Functor.IsStronglyCocartesian.universal_property X.p
    (X.p.map φ.pt) φ.pt _ _ hb h.pt
  exact ⟨⟨g, χ, (IsHomLift.eq_of_isHomLift X.p _ χ).symm⟩, rfl, Hom.ext hg hc⟩

/-- Maps which agree up to nilpotents lift to arrows to one point. -/
theorem exists_parallel {z : CrystalPoint X} {B : CommAlgCat.{u} k} (f g : z.alg ⟶ B)
    (h : ∀ a, IsNilpotent (g.hom a - f.hom a)) :
    ∃ j : z ⟶ z.pushforward f, j.alg = g ∧ j.pt = (z.toPushforward f).pt :=
  ⟨⟨g, (z.toPushforward f).pt, (z.toPushforward f).p_pt.trans (congrArg
    (fun φ => eqToHom z.p_pt ≫ φ ≫ eqToHom (z.pushforward f).p_pt.symm)
    (resolvedReduction_map_eq g f h).symm)⟩, rfl, rfl⟩

/-- An infinitesimal deformation of a point and the trivial one are retracted by one arrow. -/
theorem exists_deformation (z : CrystalPoint X) (D : Derivation k z.alg z.alg) :
    ∃ (w : CrystalPoint X) (snd : w.alg →+ z.alg) (j₀ j₁ : z ⟶ w) (t : w ⟶ z),
      j₀ ≫ t = 𝟙 z ∧ j₁ ≫ t = 𝟙 z ∧
        (∀ s s', snd (s * s') = t.alg.hom s * snd s' + snd s * t.alg.hom s') ∧
        (∀ a, snd (j₀.alg.hom a) = 0) ∧ ∀ a, snd (j₁.alg.hom a) = D a := by
  let i₀ : z.alg ⟶ CommAlgCat.of k (z.alg)[ε] :=
    CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k z.alg z.alg)
  let i₁ : z.alg ⟶ CommAlgCat.of k (z.alg)[ε] := CommAlgCat.ofHom
    { toFun := fun a => TrivSqZeroExt.inl a + TrivSqZeroExt.inr (D a)
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun a b => by ext <;> simp
      map_mul' := fun a b => by ext <;> simp [mul_comm]
      commutes' := fun r => by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl'] }
  let s : CommAlgCat.of k (z.alg)[ε] ⟶ z.alg :=
    CommAlgCat.ofHom ((TrivSqZeroExt.fstHom z.alg z.alg z.alg).restrictScalars k)
  obtain ⟨j₁, hj₁, hpt⟩ := exists_parallel (z := z) i₀ i₁ fun a => by
    rw [show i₁.hom a - i₀.hom a = TrivSqZeroExt.inr (D a) from add_sub_cancel_left _ _]
    exact TrivSqZeroExt.isNilpotent_inr _
  obtain ⟨t, ht, ht₀⟩ := exists_factor (z.toPushforward i₀) (𝟙 z) s rfl
  refine ⟨_, (TrivSqZeroExt.sndHom z.alg z.alg).toAddMonoidHom, z.toPushforward i₀, j₁, t, ht₀,
    Hom.ext ?_ ((congrArg (· ≫ t.pt) hpt).trans (congrArg Hom.pt ht₀ :)), ?_, fun a => rfl, ?_⟩
  · refine (congrArg₂ (· ≫ ·) hj₁ ht).trans ?_
    ext a
    change (i₁.hom a).fst = a
    simp [i₁]
  · rw [ht]
    intro a b
    refine (TrivSqZeroExt.snd_mul (R := z.alg) (M := z.alg) a b).trans ?_
    exact congrArg (_ + ·) (MulOpposite.smul_eq_mul_unop ..)
  · rw [hj₁]
    intro a
    change (i₁.hom a).snd = D a
    simp [i₁]

variable (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌) {z : CrystalPoint X}

/-- Arrows with a common retraction give a common retraction of the maps of modules. -/
theorem transition_retraction {w : CrystalPoint X} {j : z ⟶ w} {t : w ⟶ z} (h : j ≫ t = 𝟙 z)
    (m : ((modules F).obj z).module) : transition F t (transition F j m) = m :=
  congrArg (fun f => f.map m)
    (((modules F).map_comp j t).symm.trans
      ((congrArg (modules F).map h).trans ((modules F).map_id z)))

/-- **The module of a crystal at a point has a connection along every derivation** of the algebra,
if the value there is connective. -/
theorem exists_connection (hc : IsConnectiveAt F z) (D : Derivation k z.alg z.alg) :
    ∃ nabla : ((modules F).obj z).module →+ ((modules F).obj z).module,
      ∀ (a : z.alg) (m : ((modules F).obj z).module),
        nabla (a • m) = D a • m + a • nabla m := by
  obtain ⟨w, snd, j₀, j₁, t, h₀, h₁, hmul, hj₀, hj₁⟩ := exists_deformation z D
  have hfst {j : z ⟶ w} (h : j ≫ t = 𝟙 z) (a : z.alg) : t.alg.hom (j.alg.hom a) = a :=
    ConcreteCategory.congr_hom (congrArg Hom.alg h) a
  obtain ⟨nabla, hnabla⟩ := exists_connection_of_deformation t.alg.hom.toRingHom snd hmul
    (hfst h₀) hj₀ (transition F j₀) (isSemilinearBaseChange_transition F j₀ hc) j₁.alg.hom
    (hfst h₁) (transition F j₁).toAddMonoidHom (fun a m => (transition F j₁).map_smulₛₗ a m)
    (transition F t).toAddMonoidHom (fun a x => (transition F t).map_smulₛₗ a x)
    (transition_retraction F h₀) (transition_retraction F h₁)
  exact ⟨nabla, fun a m => (hnabla a m).trans (by rw [hj₁])⟩

/-- An ideal killed along an arrow to a point where the module is non-zero does not exhaust the
module. -/
theorem smul_top_ne_top {w : CrystalPoint X} (f : z ⟶ w) (hc : IsConnectiveAt F z)
    {I : Ideal z.alg} (hI : ∀ a ∈ I, f.alg.hom a = 0) [Nontrivial ((modules F).obj w).module] :
    I • (⊤ : Submodule z.alg ((modules F).obj z).module) ≠ ⊤ := by
  intro h
  have hzero (m : ((modules F).obj z).module) : transition F f m = 0 := by
    have hm : m ∈ I • (⊤ : Submodule z.alg ((modules F).obj z).module) := by
      rw [h]
      exact Submodule.mem_top
    refine Submodule.smul_induction_on hm (fun a ha n _ => ?_)
      fun x y hx hy => by rw [map_add, hx, hy, add_zero]
    rw [LinearMap.map_smulₛₗ]
    exact (congrArg (· • transition F f n) (hI a ha)).trans (zero_smul _ _)
  obtain ⟨y, hy⟩ := exists_ne (0 : ((modules F).obj w).module)
  let := f.alg.hom.toRingHom.toAlgebra
  obtain ⟨x, rfl⟩ := ((LinearMap.isSemilinearBaseChange_iff _).1
    (isSemilinearBaseChange_transition F f hc)).2 y
  refine hy ?_
  clear hy
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul r m => rw [LinearMap.tensorLift_tmul, hzero, smul_zero]
  | add a b ha hb => rw [map_add, ha, hb, add_zero]

/-- **A crystal of rank one on a curve is a line bundle**: over a Dedekind domain with a
derivation carrying some element out of all but finitely many maximal ideals, a torsion free
module of a crystal of generic rank one which is non-zero at the closed points is invertible. -/
theorem invertible_modules (hc : IsConnectiveAt F z) [IsDedekindDomain z.alg]
    (hA : ¬ IsField z.alg) [Module.IsTorsionFree z.alg ((modules F).obj z).module]
    (D : Derivation k z.alg z.alg)
    (hD : (Set.ofPred fun p : MaximalSpectrum z.alg => ∀ t ∈ p.asIdeal, D t ∈ p.asIdeal).Finite)
    (hrank : ∀ m x : ((modules F).obj z).module, m ≠ 0 → ∃ c d : z.alg, c ≠ 0 ∧ c • x = d • m)
    (hclosed : ∀ p : Ideal z.alg, p.IsMaximal → ∃ (w : CrystalPoint X) (f : z ⟶ w),
      (∀ a ∈ p, f.alg.hom a = 0) ∧ Nontrivial ((modules F).obj w).module) :
    Module.Invertible z.alg ((modules F).obj z).module := by
  obtain ⟨nabla, hnabla⟩ := exists_connection F hc D
  exact invertible_of_derivation hA D hD nabla hnabla hrank fun p hp => by
    obtain ⟨w, f, hf, _⟩ := hclosed p hp
    exact smul_top_ne_top F f hc hf

end CrystalPoint

end LanglandsTheory

end
