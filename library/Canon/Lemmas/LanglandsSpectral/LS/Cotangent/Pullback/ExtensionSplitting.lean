import Canon.Lemmas.DerivedGeometry.AnimatedDG.HomotopyLifting
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Pullback.ExtendedComplexes
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Complexes of vector spaces split

Over a field a complex is the sum of a complex without differential and an acyclic one, by
identities between linear maps, which survive base change.  So the extension of an algebra by an
extended complex receives one by a complex without differential by a map bijective on homology.

## Main results

* `LanglandsSpectral.exists_zero_differential_splitting`: the splitting.
* `LanglandsSpectral.isHomologyBijective_complexExtensionMap`: the criterion.
* `LanglandsSpectral.isHomologyBijective_extended_of_splitting`: the comparison.
-/

universe u

open CategoryTheory TrivSqZeroExt DerivedGeometry

noncomputable section

namespace LanglandsSpectral

/-- A linear map over a field has a generalised inverse. -/
theorem exists_comp_comp_eq {K V W : Type u} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) :
    ∃ s : W →ₗ[K] V, ∀ x, f (s (f x)) = f x := by
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨t, ht⟩ := LinearMap.exists_extend s
  refine ⟨t, fun x => ?_⟩
  have h : t (f x) = s (f.rangeRestrict x) := LinearMap.congr_fun ht (f.rangeRestrict x)
  rw [h]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict x))

/-- A composable pair of linear maps with zero composite over a field splits off its homology. -/
theorem exists_splitting_of_comp_eq_zero {K X Y Z : Type u} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z] (a : X →ₗ[K] Y) (b : Y →ₗ[K] Z)
    (hab : ∀ x, b (a x) = 0) :
    ∃ (E : Y →ₗ[K] Y) (h : Y →ₗ[K] X) (g : Z →ₗ[K] Y),
      (∀ y, E (E y) = E y) ∧ (∀ x, E (a x) = 0) ∧ (∀ y, b (E y) = 0) ∧
        ∀ y, E y + a (h y) + g (b y) = y := by
  obtain ⟨s, hs⟩ := exists_comp_comp_eq a
  obtain ⟨g, hg⟩ := exists_comp_comp_eq b
  let P : Y →ₗ[K] Y := LinearMap.id - g.comp b
  let Q : Y →ₗ[K] Y := LinearMap.id - a.comp s
  have hP : ∀ y, P y = y - g (b y) := fun y => rfl
  have hQ : ∀ y, Q y = y - a (s y) := fun y => rfl
  have hbQ : ∀ y, b (Q (P y)) = 0 := fun y => by
    rw [hQ, map_sub, hab, sub_zero, hP, map_sub, hg, sub_self]
  refine ⟨Q.comp P, s.comp P, g, fun y => ?_, fun x => ?_, hbQ, fun y => ?_⟩
  · show Q (P (Q (P y))) = Q (P y)
    rw [hP (Q (P y)), hbQ, map_zero, sub_zero]
    simp only [hQ, map_sub, hs]
    abel
  · show Q (P (a x)) = 0
    rw [hP, hab, map_zero, sub_zero, hQ, hs, sub_self]
  · show Q (P y) + a (s (P y)) + g (b y) = y
    rw [hQ, hP]
    abel

/-- **A complex of vector spaces splits off a complex without differential.** -/
theorem exists_zero_differential_splitting {K : Type u} [Field K]
    (C : ChainComplex (ModuleCat.{u} K) ℕ) :
    ∃ (H : ChainComplex (ModuleCat.{u} K) ℕ) (ι : H ⟶ C)
      (π : ∀ n, C.X n →ₗ[K] H.X n) (h : ∀ n, C.X n →ₗ[K] C.X (n + 1)),
      (∀ i j, H.d i j = 0) ∧ (∀ n c, π n ((ι.f n).hom c) = c) ∧
        (∀ n c, π n ((C.d (n + 1) n).hom c) = 0) ∧
          ∀ n, ∃ g : C.X (n - 1) →ₗ[K] C.X n,
            ∀ c, (ι.f n).hom (π n c) + (C.d (n + 1) n).hom (h n c) + g ((C.d n (n - 1)).hom c) =
              c := by
  choose E h g hE hEa hbE hsum using fun n =>
    exists_splitting_of_comp_eq_zero (C.d (n + 1) n).hom (C.d n (n - 1)).hom
      fun x => congrArg (fun f => f.hom x) (C.d_comp_d (n + 1) n (n - 1))
  let H : ChainComplex (ModuleCat.{u} K) ℕ :=
    { X := fun n => ModuleCat.of K (LinearMap.range (E n))
      d := fun _ _ => 0
      shape := fun _ _ _ => rfl
      d_comp_d' := fun _ _ _ _ _ => Limits.zero_comp }
  let ι : H ⟶ C :=
    { f := fun n => ModuleCat.ofHom (LinearMap.range (E n)).subtype
      comm' := fun i j hij => by
        obtain rfl : j + 1 = i := hij
        refine (ModuleCat.hom_ext (LinearMap.ext fun x => ?_)).trans Limits.zero_comp.symm
        obtain ⟨y, hy⟩ := x.2
        show (C.d (j + 1) j).hom x.1 = 0
        rw [← hy]
        exact hbE (j + 1) y }
  refine ⟨H, ι, fun n => (E n).rangeRestrict, h, fun _ _ => rfl, fun n c => ?_,
    fun n c => Subtype.ext (hEa n c), fun n => ⟨g n, hsum n⟩⟩
  obtain ⟨y, hy⟩ := c.2
  refine Subtype.ext ?_
  show E n c.1 = c.1
  rw [← hy, hE]

section Criterion

open ComplexTotal (component)

variable {k : Type u} [CommRing k] {T : Type u} [CommRing T] [Algebra k T] {T' : Type u}
  [CommRing T'] [Algebra k T'] {C : ChainComplex (ModuleCat.{u} T) ℕ}
  {C' : ChainComplex (ModuleCat.{u} T') ℕ}

/-- **A map of extensions out of one without differential is bijective on homology** when it
splits the cycles off the boundaries. -/
theorem isHomologyBijective_complexExtensionMap (φ : T →ₐ[k] T') (hφ : Function.Bijective φ)
    (f : ∀ n, C.X n →+ C'.X n) (hf : ∀ n t c, f n (t • c) = φ t • f n c)
    (hd : ∀ n c, f n ((C.d (n + 1) n).hom c) = (C'.d (n + 1) n).hom (f (n + 1) c))
    (hzero : ∀ n, C.d (n + 1) n = 0) (π : ∀ n, C'.X n →+ C.X n) (h : ∀ n, C'.X n →+ C'.X (n + 1))
    (hπf : ∀ n c, π n (f n c) = c) (hπd : ∀ n c, π n ((C'.d (n + 1) n).hom c) = 0)
    (hcyc : ∀ n c, (C'.d n (n - 1)).hom c = 0 →
      f n (π n c) + (C'.d (n + 1) n).hom (h n c) = c) :
    IsHomologyBijective (complexExtensionMap φ f hf hd) := by
  have hd₀ : ∀ x, ComplexTotal.d C x = 0 := fun x => ComplexTotal.ext fun n => by
    rw [ComplexTotal.component_d, hzero, map_zero]
    rfl
  refine ⟨fun y hy => ?_, fun a _ ⟨b, hb⟩ => ⟨0, ?_⟩⟩
  · let x : TrivSqZeroExt T' (ComplexTotal C') := y
    let πt : ComplexTotal C' →+ ComplexTotal C := totalMap π
    let ht : ComplexTotal C' →+ ComplexTotal C' :=
      DirectSum.toAddMonoid fun n => (ComplexTotal.of (n + 1)).toAddMonoidHom.comp (h n)
    have hht : ∀ n z, component (n + 1) (ht z) = h n (component n z) := fun n z => by
      induction z using ComplexTotal.induction_on with
      | h₀ => simp
      | hadd z z' hz hz' => simp only [map_add, hz, hz']
      | hof m c =>
        rw [show ht (ComplexTotal.of m c) = ComplexTotal.of (m + 1) (h m c) from
          DirectSum.toAddMonoid_of (β := fun n => C'.X n) _ m c]
        by_cases e : m = n
        · subst e; simp
        · simp [ComplexTotal.component_of_ne e, ComplexTotal.component_of_ne (mt Nat.succ.inj e)]
    obtain ⟨t, ht'⟩ := hφ.2 x.fst
    refine ⟨(inl t + inr (πt x.snd) : TrivSqZeroExt T (ComplexTotal C)),
      (inr (ht x.snd) : TrivSqZeroExt T' (ComplexTotal C')), ?_, ?_⟩
    · exact (congrArg inr (hd₀ _)).trans (inr_zero T)
    · have key : ∀ v : ComplexTotal C',
          complexAlgHom φ f hf (inl t + inr (πt x.snd)) + inr v =
            (inl x.fst + inr (totalMap f (πt x.snd) + v) : TrivSqZeroExt T' (ComplexTotal C')) :=
        fun v => TrivSqZeroExt.ext
          (by simp only [fst_add, fst_complexAlgHom, fst_inl, fst_inr, add_zero, ht'])
          (by simp only [snd_add, snd_complexAlgHom, snd_inl, snd_inr, zero_add])
      refine Eq.trans (key (ComplexTotal.d C' (ht x.snd)) :) ?_
      refine Eq.trans ?_ (inl_fst_add_inr_snd_eq x)
      refine congrArg (fun v : ComplexTotal C' => inl x.fst + inr v) (ComplexTotal.ext fun n => ?_)
      have hyd : ComplexTotal.d C' x.snd = 0 := congrArg TrivSqZeroExt.snd hy
      rw [map_add, component_totalMap, component_totalMap, ComplexTotal.component_d, hht]
      refine hcyc n _ ?_
      cases n with
      | zero =>
        rw [C'.shape 0 (0 - 1) (by simp)]
        rfl
      | succ m =>
        exact (ComplexTotal.component_d m x.snd).symm.trans
          ((congrArg (component m) hyd).trans (map_zero _))
  · let x : TrivSqZeroExt T (ComplexTotal C) := a
    let z : TrivSqZeroExt T' (ComplexTotal C') := b
    have hb' : inr (ComplexTotal.d C' z.snd) = complexAlgHom φ f hf x := hb
    have hx : x = 0 := by
      refine TrivSqZeroExt.ext (hφ.1 ?_) (ComplexTotal.ext fun n => ?_)
      · rw [← fst_complexAlgHom φ f hf x, ← hb', fst_inr, fst_zero, map_zero]
      · have := congrArg (fun w => π n (component n (TrivSqZeroExt.snd w))) hb'
        simp only [snd_inr, snd_complexAlgHom, component_totalMap, ComplexTotal.component_d, hπd,
          hπf] at this
        rw [snd_zero, map_zero, ← this]
    exact (map_zero _).trans hx.symm

end Criterion

variable {k : Type u} [CommRing k] {K : Type u} [CommRing K] [Algebra k K] {A : Type u}
  [CommRing A] [Algebra k A] (φ : K →ₐ[k] A)

/-- **The extended splitting is bijective on homology.** -/
theorem isHomologyBijective_extended_of_splitting {H C : ChainComplex (ModuleCat.{u} K) ℕ}
    (ι : H ⟶ C) (π : ∀ n, C.X n →ₗ[K] H.X n) (h : ∀ n, C.X n →ₗ[K] C.X (n + 1))
    (hzero : ∀ i j, H.d i j = 0) (hπι : ∀ n c, π n ((ι.f n).hom c) = c)
    (hπd : ∀ n c, π n ((C.d (n + 1) n).hom c) = 0)
    (hsum : ∀ n, ∃ g : C.X (n - 1) →ₗ[K] C.X n,
      ∀ c, (ι.f n).hom (π n c) + (C.d (n + 1) n).hom (h n c) + g ((C.d n (n - 1)).hom c) = c) :
    IsHomologyBijective ((complexExtensionFunctor k).map ((extendComplexes φ).map ι)) := by
  refine isHomologyBijective_complexExtensionMap (AlgHom.id k A) Function.bijective_id _ _
    (fun n c => congrArg (fun g => g.hom c) (((extendComplexes φ).map ι).comm (n + 1) n).symm)
    (fun n => ModuleCat.hom_ext (LinearMap.ext fun x => by
      show ExtendedModule.mapLinear φ (H.d (n + 1) n).hom x = 0
      rw [hzero]
      exact ExtendedModule.mapLinear_zero φ x))
    (fun n => (ExtendedModule.mapLinear φ (π n)).toAddMonoidHom)
    (fun n => (ExtendedModule.mapLinear φ (h n)).toAddMonoidHom) (fun n c => ?_) (fun n c => ?_)
    fun n c hc => ?_
  · exact (ExtendedModule.mapLinear_comp φ (ι.f n).hom (π n) c).symm.trans
      ((congrArg (fun F : H.X n →ₗ[K] H.X n => ExtendedModule.mapLinear φ F c)
        (LinearMap.ext (hπι n))).trans (ExtendedModule.mapLinear_id φ c))
  · exact (ExtendedModule.mapLinear_comp φ (C.d (n + 1) n).hom (π n) c).symm.trans
      ((congrArg (fun F : C.X (n + 1) →ₗ[K] H.X n => ExtendedModule.mapLinear φ F c)
        (LinearMap.ext (hπd n))).trans (ExtendedModule.mapLinear_zero φ c))
  · obtain ⟨g, hg⟩ := hsum n
    let x : ExtendedModule φ (C.X n) := c
    show ExtendedModule.mapLinear φ (ι.f n).hom (ExtendedModule.mapLinear φ (π n) x) +
        ExtendedModule.mapLinear φ (C.d (n + 1) n).hom (ExtendedModule.mapLinear φ (h n) x) = x
    have hx : ExtendedModule.mapLinear φ (C.d n (n - 1)).hom x = 0 := hc
    have key := congrArg (fun F : C.X n →ₗ[K] C.X n => ExtendedModule.mapLinear φ F x)
      (show (ι.f n).hom.comp (π n) + (C.d (n + 1) n).hom.comp (h n) +
        g.comp (C.d n (n - 1)).hom = LinearMap.id from LinearMap.ext hg)
    simp only [ExtendedModule.mapLinear_add, ExtendedModule.mapLinear_comp,
      ExtendedModule.mapLinear_id] at key
    rw [hx, map_zero, add_zero] at key
    exact key

end LanglandsSpectral

end
