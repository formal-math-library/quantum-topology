/-
Finite generation over the quotient by a regular family of normal elements.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.NormalQuotient.Family
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.NormalQuotient.GradedFinite
import Canon.Lemmas.RingTheory.CentralQuotientExt.Class
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Extension groups of a quotient by a regular family of normal elements

Let `H` be the quotient of `A` by a regular family of normal elements, let the members move finitely
many cyclic `H`-modules `X s` among themselves, and let commuting classes `e j` of degree `D` on
each `X s` commute with the classes of the members, whose `L`-fold composites factor through
them.  If each `Ext^•_A(X s, V)` is finite then each `Ext^•_H(X s, V)` is finitely generated
under the `e j`.

## Main definitions

* `IsQuotientByFamily.memberClass`: the class of a member.
* `forwardClass`: composites of moved classes.

## Main statements

* `isGradedFinite_ext`: finite generation.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits
open scoped ModuleCat

namespace GarsideBaxter.FiniteGeneration.Pointed

section Forward

variable {C : Type*} [Category C] [Abelian C] [HasExt C] {σ : Type*} {next : σ → σ} {X : σ → C}
  (c : ∀ s, Ext (X s) (X (next s)) 2)

/-- The composite of `j` classes along the points `s, next s, …`. -/
def forwardClass (s : σ) : ∀ j, Ext (X s) (X (forwardPoint next s j)) (2 * j)
  | 0 => Ext.mk₀ (𝟙 _)
  | j + 1 => (forwardClass s j).comp (c _) rfl

variable {D : Type*} [Category D] [Abelian D] [HasExt D] (G : C ⥤ D) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- An exact functor commutes with the composites. -/
theorem map_forwardClass (s : σ) (j : ℕ) :
    (forwardClass c s j).mapExactFunctor G =
      forwardClass (X := fun s => G.obj (X s)) (fun s => (c s).mapExactFunctor G) s j := by
  induction j with
  | zero => exact (Ext.mapExactFunctor_mk₀ G _).trans (congrArg Ext.mk₀ (G.map_id _))
  | succ j ih =>
    refine (Ext.mapExactFunctor_comp G _ _ _).trans ?_
    exact congrArg (fun w => Ext.comp w ((c _).mapExactFunctor G) rfl) ih


variable {k : Type*} [Field k] [Linear k C]

/-- The composite of the precompositions is precomposition with the composite. -/
theorem twistedIterate_precomp {V : C} (s : σ) (j : ℕ) :
    ∀ n m (h : n + 2 * j = m) (y : Ext (X (forwardPoint next s j)) V n),
      twistedIterate (E := fun s n => Ext (X s) V n)
          (fun s n m h => Ext.precompOfLinear (c s) k V (show 2 + n = m by omega)) s j n m h y =
        (forwardClass c s j).comp y (show 2 * j + n = m by omega) := by
  induction j with
  | zero =>
    intro n m h y
    obtain rfl : n = m := by omega
    exact (Ext.mk₀_id_comp y).symm
  | succ j ih =>
    intro n m h y
    refine (ih (n + 2) m (by omega) _).trans ?_
    exact (Ext.comp_assoc _ _ _ rfl (show 2 + n = n + 2 by omega) (by omega)).symm

end Forward

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A] {ι : Type*} [DecidableEq ι]
  {z : ι → A} {H : Type u} [Ring H] [Algebra k H] {π : A →ₐ[k] H} {t : Finset ι}

/-- The cyclic modules are moved by a member as `a z = z b` prescribes. -/
def IsMovedBy (z : ι → A) (π : A →ₐ[k] H) {X X' : ModuleCat.{u} H} (g : ModuleCat.of H H ⟶ X)
    (g' : ModuleCat.of H H ⟶ X') (i : ι) : Prop :=
  ∀ a b, a * z i = z i * b → (g' (π a) = 0 ↔ g (π b) = 0)

namespace IsQuotientByFamily

variable (hz : IsRegularNormalFamily z) (h : IsQuotientByFamily z π t)
include hz h

/-- A member moves the cyclic modules over the quotient by the others. -/
theorem isShift {i : ι} (hi : i ∈ t) [(familySpan z (t.erase i)).IsTwoSided]
    {X X' : ModuleCat.{u} H} {g : ModuleCat.of H H ⟶ X} {g' : ModuleCat.of H H ⟶ X'}
    (hmv : IsMovedBy z π g g' i) :
    IsNormalQuotient.IsShift g g' (h.isNormalQuotient_lift hz hi) where
  exists_eq_mul b := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨a, ha⟩ := (hz.isNormal i).2 b
    exact ⟨Ideal.Quotient.mk _ a, by rw [← map_mul, ← map_mul, ha]⟩
  eq_zero_iff a b hab := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨b', hb'⟩ := (hz.isNormal i).1 a
    have hbb : Ideal.Quotient.mk (familySpan z (t.erase i)) b = Ideal.Quotient.mk _ b' := by
      refine sub_eq_zero.1 ((h.isNormalQuotient_lift hz hi).regular _ ?_)
      rw [mul_sub, ← hab, ← map_mul, hb', map_mul, sub_self]
    rw [hbb]
    exact hmv a b' hb'

/-- The class of a member. -/
def memberClass {i : ι} (hi : i ∈ t) {X X' : ModuleCat.{u} H} (g : ModuleCat.of H H ⟶ X)
    (g' : ModuleCat.of H H ⟶ X') [Epi g] [Epi g'] (hmv : IsMovedBy z π g g' i) :
    Ext.{u} X X' 2 :=
  haveI := hz.isTwoSided (t.erase i)
  (h.isNormalQuotient_lift hz hi).shiftClass (h.isShift hz hi hmv)

/-- The classes of the quotient by fewer members are restrictions. -/
theorem memberClass_restrict {u' : Finset ι} [(familySpan z u').IsTwoSided] (hut : u' ⊆ t) {i : ι}
    (hi : i ∈ u') {X X' : ModuleCat.{u} H} (g : ModuleCat.of H H ⟶ X)
    (g' : ModuleCat.of H H ⟶ X') [Epi g] [Epi g'] (hmv : IsMovedBy z π g g' i)
    [Epi (ModuleCat.ringMap (h.lift hut).toRingHom ≫
      (ModuleCat.restrictScalars (h.lift hut).toRingHom).map g)]
    [Epi (ModuleCat.ringMap (h.lift hut).toRingHom ≫
      (ModuleCat.restrictScalars (h.lift hut).toRingHom).map g')]
    (hmv' : IsMovedBy z (Ideal.Quotient.mkₐ k (familySpan z u'))
      (ModuleCat.ringMap (h.lift hut).toRingHom ≫
        (ModuleCat.restrictScalars (h.lift hut).toRingHom).map g)
      (ModuleCat.ringMap (h.lift hut).toRingHom ≫
        (ModuleCat.restrictScalars (h.lift hut).toRingHom).map g') i) :
    (quotient_mk (k := k) hz u').memberClass hz hi _ _ hmv' =
      (h.memberClass hz (hut hi) g g' hmv).mapExactFunctor
        (ModuleCat.restrictScalars (h.lift hut).toRingHom) :=
  haveI := hz.isTwoSided (t.erase i)
  haveI := hz.isTwoSided (u'.erase i)
  IsNormalQuotient.map_shiftClass (h.isNormalQuotient_lift hz (hut hi))
    ((quotient_mk (k := k) hz u').isNormalQuotient_lift hz hi)
    (Ideal.Quotient.lift (familySpan z (u'.erase i)) (Ideal.Quotient.mk _) fun _ ha =>
      Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.span_mono (Set.image_mono (Finset.coe_subset.2 (Finset.erase_subset_erase i hut)))
          ha))
    (h.lift hut).toRingHom
    (fun q => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      rfl)
    rfl (h.isShift hz (hut hi) hmv) _

omit hz [DecidableEq ι] in
/-- The composite with the map out of a quotient is onto. -/
theorem epi_ringMap_comp {u' : Finset ι} [(familySpan z u').IsTwoSided] (hut : u' ⊆ t)
    {X : ModuleCat.{u} H} (g : ModuleCat.of H H ⟶ X) [Epi g] :
    Epi (ModuleCat.ringMap (h.lift hut).toRingHom ≫
      (ModuleCat.restrictScalars (h.lift hut).toRingHom).map g) :=
  (ModuleCat.epi_iff_surjective _).2
    (((ModuleCat.epi_iff_surjective g).1 inferInstance).comp (h.lift_surjective hut))

end IsQuotientByFamily

variable {κ : Type*} {D : ℕ}

/-- Precomposition with classes of degree `D` on `Ext^•(X, V)`. -/
def classShift (k : Type u) [Field k] {R : Type u} [Ring R] [Algebra k R] {X V : ModuleCat.{u} R}
    {κ : Type*} {D : ℕ} (e : κ → Ext.{u} X X D) :
    κ → ∀ n m, n + D = m → Ext.{u} X V n →ₗ[k] Ext.{u} X V m :=
  fun j n m h => Ext.precompOfLinear (e j) k V (show D + n = m by omega)

/-- **Finite generation over the quotient by a regular family of normal elements.** -/
theorem isGradedFinite_ext [Finite κ] (hz : IsRegularNormalFamily z)
    (h : IsQuotientByFamily z π t) {σ : Type*} (nx : ι → σ → σ) (X : σ → ModuleCat.{u} H)
    (g : ∀ s, ModuleCat.of H H ⟶ X s) [∀ s, Epi (g s)]
    (hmv : ∀ i ∈ t, ∀ s, IsMovedBy z π (g s) (g (nx i s)) i)
    (hD : 0 < D) (L : ℕ) (e : ∀ s, κ → Ext.{u} (X s) (X s) D)
    (hcomm : ∀ s i j, (e s i).comp (e s j) (rfl : D + D = D + D) = (e s j).comp (e s i) rfl)
    (hnat : ∀ i (hi : i ∈ t) s j,
      (e s j).comp (h.memberClass hz hi (g s) (g (nx i s)) (hmv i hi s)) rfl =
        (h.memberClass hz hi (g s) (g (nx i s)) (hmv i hi s)).comp (e (nx i s) j) (add_comm 2 D))
    (hloop : ∀ i (hi : i ∈ t) s, ∃ (j : κ) (d : ℕ) (hd : D + d = 2 * L)
      (w : Ext.{u} (X s) (X (forwardPoint (nx i) s L)) d),
      forwardClass (fun s => h.memberClass hz hi (g s) (g (nx i s)) (hmv i hi s)) s L =
        (e s j).comp w hd)
    {V : ModuleCat.{u} H}
    (hbase : ∀ s, ∃ N, ∀ n, Module.Finite k
        (Ext.{u} ((ModuleCat.restrictScalars π.toRingHom).obj (X s))
          ((ModuleCat.restrictScalars π.toRingHom).obj V) n) ∧
      (N ≤ n → ∀ x : Ext.{u} ((ModuleCat.restrictScalars π.toRingHom).obj (X s))
          ((ModuleCat.restrictScalars π.toRingHom).obj V) n, x = 0))
    (s₀ : σ) : IsGradedFinite (classShift k (V := V) (e s₀)) := by
  induction t using Finset.induction_on generalizing H s₀ with
  | empty =>
    obtain ⟨N, hN⟩ := hbase s₀
    have hbij : Function.Bijective π := ⟨(injective_iff_map_eq_zero π).2 fun a ha => by
      simpa [familySpan] using (h.ker_iff a).1 ha, h.surjective⟩
    have : (ModuleCat.restrictScalars.{u} π.toRingHom).IsEquivalence :=
      ModuleCat.restrictScalars_isEquivalence_of_ringEquiv (RingEquiv.ofBijective π hbij)
    have hb := fun n =>
      (ModuleCat.restrictScalars π.toRingHom).mapExt_bijective_of_preservesProjectiveObjects
        (X s₀) V n
    refine IsGradedFinite.of_finite N (fun n => ?_) fun n hn x => ?_
    · have := (hN n).1
      exact Module.Finite.of_injective
        ((ModuleCat.restrictScalars π.toRingHom).mapExtLinearMap k (X s₀) V n) (hb n).1
    · exact (hb n).1 (((hN n).2 hn _).trans (Ext.mapExactFunctor_zero _ _ _ _).symm)
  | insert a u ha ih =>
    have hts : u ⊆ insert a u := Finset.subset_insert a u
    have := hz.isTwoSided u
    let ψ := h.lift hts
    let G := ModuleCat.restrictScalars.{u} ψ.toRingHom
    have := fun s => h.epi_ringMap_comp hts (g s)
    have hmv' : ∀ i ∈ u, ∀ s, IsMovedBy z (Ideal.Quotient.mkₐ k (familySpan z u))
        (ModuleCat.ringMap ψ.toRingHom ≫ G.map (g s))
        (ModuleCat.ringMap ψ.toRingHom ≫ G.map (g (nx i s))) i :=
      fun i hi s x y hxy => hmv i (hts hi) s x y hxy
    have hres : ∀ i (hi : i ∈ u) s,
        (IsQuotientByFamily.quotient_mk (k := k) hz u).memberClass hz hi _ _ (hmv' i hi s) =
          (h.memberClass hz (hts hi) (g s) (g (nx i s)) (hmv i (hts hi) s)).mapExactFunctor G :=
      fun i hi s => h.memberClass_restrict hz hts hi (g s) (g (nx i s)) _ _
    have hfin : ∀ s, IsGradedFinite (classShift k (V := G.obj V)
        fun j => (e s j).mapExactFunctor G) :=
      ih (π := Ideal.Quotient.mkₐ k (familySpan z u))
        (IsQuotientByFamily.quotient_mk (k := k) hz u) (fun s => G.obj (X s))
        (fun s => ModuleCat.ringMap ψ.toRingHom ≫ G.map (g s)) hmv'
        (fun s j => (e s j).mapExactFunctor G)
        (fun s i j => by rw [← Ext.mapExactFunctor_comp, ← Ext.mapExactFunctor_comp, hcomm s i j])
        (fun i hi s j => by
          rw [hres i hi s, ← Ext.mapExactFunctor_comp, ← Ext.mapExactFunctor_comp,
            hnat i (hts hi) s j])
        (fun i hi s => by
          obtain ⟨j, d, hd, w, hw⟩ := hloop i (hts hi) s
          refine ⟨j, d, hd, w.mapExactFunctor G, ?_⟩
          refine (congrArg (fun c => forwardClass (next := nx i) c s L)
            (funext (hres i hi))).trans ?_
          exact (map_forwardClass _ G s L).symm.trans ((congrArg (Ext.mapExactFunctor G) hw).trans
            (Ext.mapExactFunctor_comp G _ _ _)))
        hbase
    have hmem : a ∈ insert a u := Finset.mem_insert_self a u
    refine isGradedFinite_of_twisted_descent (next := nx a)
      (E := fun s n => Ext.{u} (X s) V n) (E' := fun s n => Ext.{u} (G.obj (X s)) (G.obj V) n)
      (c := fun s n m h' => Ext.precompOfLinear (h.memberClass hz hmem (g s) (g (nx a s))
        (hmv a hmem s)) k V (show 2 + n = m by omega))
      (e := fun s => classShift k (V := V) (e s))
      (ρ := fun s n => G.mapExtLinearMap k (X s) V n) L hD hfin ?_ ?_ ?_ ?_ ?_ s₀
    · intro s i j n m₁ m₂ q h₁ h₁' h₂ h₂' x
      change ((e s i).mapExactFunctor G).comp
          (((e s j).mapExactFunctor G).comp x (show D + n = m₁ by omega))
          (show D + m₁ = q by omega) =
        ((e s j).mapExactFunctor G).comp
          (((e s i).mapExactFunctor G).comp x (show D + n = m₂ by omega))
          (show D + m₂ = q by omega)
      rw [← Ext.comp_assoc _ _ x (rfl : D + D = D + D) (show D + n = m₁ by omega) (by omega),
        ← Ext.comp_assoc _ _ x (rfl : D + D = D + D) (show D + n = m₂ by omega) (by omega),
        ← Ext.mapExactFunctor_comp, ← Ext.mapExactFunctor_comp, hcomm]
    · intro s j n m hm x
      exact Ext.mapExactFunctor_comp G (e s j) x (show D + n = m by omega)
    · intro s m x hx
      have herase : (insert a u).erase a = u := Finset.erase_insert ha
      have key : ∀ (u' : Finset ι) (_ : u' = u) [(familySpan z u').IsTwoSided]
          (hsub : u' ⊆ insert a u),
          x.mapExactFunctor (ModuleCat.restrictScalars (h.lift hsub).toRingHom) = 0 := by
        rintro u' rfl _ hsub
        exact hx
      have := hz.isTwoSided ((insert a u).erase a)
      have hx' := key _ herase (Finset.erase_subset a _)
      have hq := h.isNormalQuotient_lift hz hmem
      match m, x, hx' with
      | 0, x, hx' => exact Or.inl (IsCentralQuotient.eq_zero_of_map_eq_zero₀ x hx')
      | 1, x, hx' => exact Or.inl (hq.eq_zero_of_map_eq_zero₁ (g := g s) x hx')
      | q + 2, x, hx' =>
        obtain ⟨w, hw⟩ := hq.exists_eq_shiftClass_comp (h.isShift hz hmem (hmv a hmem s))
          (add_comm 2 q) x hx'
        exact Or.inr ⟨q, rfl, w, hw⟩
    · intro s j n m n' m' hn hm hm₁ hm₂ x
      change (h.memberClass hz hmem (g s) (g (nx a s)) (hmv a hmem s)).comp
          ((e (nx a s) j).comp x (show D + n = n' by omega)) (show 2 + n' = m' by omega) =
        (e s j).comp ((h.memberClass hz hmem (g s) (g (nx a s)) (hmv a hmem s)).comp x
          (show 2 + n = m by omega)) (show D + m = m' by omega)
      rw [← Ext.comp_assoc _ _ x (add_comm 2 D) (show D + n = n' by omega) (by omega),
        ← Ext.comp_assoc _ _ x (rfl : D + 2 = D + 2) (show 2 + n = m by omega) (by omega),
        hnat a hmem s j]
    · intro s n m hm y
      obtain ⟨j, d, hd, w, hw⟩ := hloop a hmem s
      refine ⟨j, d + n, by omega, w.comp y rfl, ?_⟩
      rw [twistedIterate_precomp, hw]
      exact Ext.comp_assoc _ _ y hd rfl (by omega)

end GarsideBaxter.FiniteGeneration.Pointed
