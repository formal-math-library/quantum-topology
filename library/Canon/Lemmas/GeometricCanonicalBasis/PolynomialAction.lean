import Canon.Lemmas.GeometricCanonicalBasis.GradedAction
import Canon.Lemmas.KLR.Positivity.QuiverBasis
import Canon.Lemmas.KLR.Spanning
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Finiteness.Bilinear

/-!
# Morphisms that act on polynomials as elements of the algebra of a quiver

The Khovanov–Lauda–Rouquier algebra `R(ν)` of a quiver acts on families of polynomials, one for each
sequence `i` of weight `ν`. Let polynomials give morphisms from an object `E` to the shifts of
objects `L i`, and let the dots and crossings act on them by morphisms between the objects `L i`.
Then every element of `R(ν)` acts by a morphism of the direct sum of these objects. If there are not
more morphisms than elements of `R(ν)`, a morphism is determined by its action.

## Main results

* `IsQuiverAction`: the dots and crossings act by morphisms.
* `exists_actsAs`: every homogeneous element acts by a morphism.
* `eq_zero_of_actsAs`: the morphisms of a given degree are determined by their action.
-/

universe u v w

open CategoryTheory CategoryTheory.Limits KLRAlgebra MvPolynomial

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I : Type u} {K : Type v} [Field K] {ν : Multiset I} {C : Type*} [Category* C]
  [Preadditive C] [Linear K C] [HasShift C ℤ] [HasFiniteBiproducts C] {E : C} {L : Seq ν → C}
  (φ : ∀ i, MvPolynomial (Fin (Multiset.card ν)) K →ₗ[K] ∀ n : ℤ, ShiftedHom E (L i) n)

/-- The morphisms to the shifts of a direct sum that are given by families of polynomials. -/
noncomputable def sumAction :
    (Seq ν → MvPolynomial (Fin (Multiset.card ν)) K) →ₗ[K] ∀ n : ℤ, ShiftedHom E (⨁ L) n :=
  LinearMap.pi fun n => ∑ i, Linear.rightComp K E ((biproduct.ι L i)⟦n⟧' ) ∘ₗ LinearMap.proj n ∘ₗ
    φ i ∘ₗ LinearMap.proj i

/-- The morphism of a family of polynomials is the sum of those of its members. -/
theorem sumAction_apply (F : Seq ν → MvPolynomial (Fin (Multiset.card ν)) K) (n : ℤ) :
    sumAction φ F n = ∑ i, φ i (F i) n ≫ (biproduct.ι L i)⟦n⟧' := by
  simp [sumAction]

/-- The morphism of a family with one member goes to one summand. -/
theorem sumAction_single [DecidableEq (Seq ν)] (i : Seq ν)
    (f : MvPolynomial (Fin (Multiset.card ν)) K) (n : ℤ) :
    sumAction φ (Pi.single i f) n = φ i f n ≫ (biproduct.ι L i)⟦n⟧' := by
  rw [sumAction_apply, Finset.sum_eq_single i (fun j _ h => ?_) (by simp), Pi.single_eq_same]
  rw [Pi.single_eq_of_ne h, map_zero, Pi.zero_apply, zero_comp]

variable [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- The composition with a morphism from one summand to another. -/
theorem sumAction_comp {i j : Seq ν} {N : ℤ} (g : ShiftedHom (L i) (L j) N)
    (F : Seq ν → MvPolynomial (Fin (Multiset.card ν)) K) {n n' : ℤ} (e : N + n = n') :
    (sumAction φ F n).comp (biproduct.π L i ≫ g ≫ (biproduct.ι L j)⟦N⟧' :
      ShiftedHom (⨁ L) (⨁ L) N) e = (φ i (F i) n).comp g e ≫ (biproduct.ι L j)⟦n'⟧' := by
  rw [sumAction_apply, ShiftedHom.comp, Preadditive.sum_comp, Finset.sum_eq_single i]
  · rw [Functor.map_comp, Category.assoc, Category.assoc, ← Functor.map_comp_assoc,
      biproduct.ι_π_self, CategoryTheory.Functor.map_id, Category.id_comp]
    simpa [ShiftedHom.comp] using congr(_ ≫ _ ≫
      $((shiftFunctorAdd' C N n n' e).inv.naturality (biproduct.ι L j)))
  · intro k _ hk
    rw [Functor.map_comp, Category.assoc, Category.assoc, ← Functor.map_comp_assoc,
      biproduct.ι_π_ne _ hk, Functor.map_zero, zero_comp, comp_zero]
  · simp

variable {Γ : Quiver.{w} I} {φ}

open Classical in
/-- A morphism between two summands acts as an element `r` of `R(ν)` if its action on polynomials is
the one of `r`. -/
theorem actsAs_of_comp {i j : Seq ν} {N : ℤ} {g : ShiftedHom (L i) (L j) N}
    {r : KLRAlgebra (orientedDatum (k := K) Γ) ν}
    {T : MvPolynomial (Fin (Multiset.card ν)) K → MvPolynomial (Fin (Multiset.card ν)) K}
    (hg : ∀ (f) (n n' : ℤ) (e : N + n = n'), (φ i f n).comp g e = φ j (T f) n')
    (hr : ∀ F, quiverRep Γ r F = Pi.single j (T (F i))) :
    ActsAs (quiverRep Γ) (sumAction φ) (N := N)
      (biproduct.π L i ≫ g ≫ (biproduct.ι L j)⟦N⟧' ) r := fun F n n' e => by
  rw [sumAction_comp, hg, hr, sumAction_single]

/-- The element `1_i` acts as the projection to the summand `L i`. -/
theorem actsAs_idem (i : Seq ν) :
    ActsAs (quiverRep Γ) (sumAction φ)
      (ShiftedHom.mk₀ (0 : ℤ) rfl (biproduct.π L i ≫ biproduct.ι L i))
      (idem (orientedDatum Γ) i) := by
  classical
  have h := actsAs_of_comp (φ := φ) (Γ := Γ) (g := ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 (L i))) (T := id)
    (fun f n n' e => by
      obtain rfl : n = n' := by rw [← e, zero_add]
      exact ShiftedHom.comp_mk₀_id _ _ _) (factorRep_idem_apply _ i)
  convert h using 1
  simpa [ShiftedHom.mk₀] using congr(biproduct.π L i ≫
    $((shiftFunctorZero' C (0 : ℤ) rfl).inv.naturality (biproduct.ι L i)))

variable (c : I → I → ℤ)

variable (Γ φ) in
/-- Polynomials give morphisms from `E` to the objects `L i`, and the dots and crossings of the
algebra of a quiver act on them by morphisms between these objects. -/
structure IsQuiverAction : Prop where
  dot (a : Fin (Multiset.card ν)) (i : Seq ν) : ∃ x : ShiftedHom (L i) (L i) (2 : ℤ),
    ∀ (f) (n n' : ℤ) (e : 2 + n = n'), (φ i f n).comp x e = φ i (X a * f) n'
  cross (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    ∃ t : ShiftedHom (L i) (L (i.swap a)) (-c (i (lo a)) (i (hi a))),
      ∀ (f) (n n' : ℤ) (e : -c (i (lo a)) (i (hi a)) + n = n'),
        (φ i f n).comp t e = φ (i.swap a) (factorCrossOp (arrowFactor Γ) a i f) n'

variable {c} (hc : ∀ i, c i i = 2) (hφ : IsQuiverAction φ Γ c)

include hc hφ in
/-- If the dots and crossings act by morphisms, every element of `R(ν)` of degree `N` does. -/
theorem exists_actsAs [∀ n : ℤ, (shiftFunctor C n).Linear K] {N : ℤ}
    {r : KLRAlgebra (orientedDatum (k := K) Γ) ν}
    (hr : r ∈ grading c (orientedDatum Γ) ν N) :
    ∃ h : ShiftedHom (⨁ L) (⨁ L) N, ActsAs (quiverRep Γ) (sumAction φ) h r := by
  classical
  have hgen : ∀ g : Gen ν, ∃ h : ShiftedHom (⨁ L) (⨁ L) (genDegree c g),
      ActsAs (quiverRep Γ) (sumAction φ) h (KLRAlgebra.mk _ (FreeAlgebra.ι K g)) := by
    rintro (i | ⟨a, i⟩ | ⟨a, i⟩)
    · exact ⟨_, actsAs_idem i⟩
    · obtain ⟨x, hx⟩ := hφ.dot a i
      suffices h : ∀ N : ℤ, N = 2 → ∃ h : ShiftedHom (⨁ L) (⨁ L) N,
        ActsAs (quiverRep Γ) (sumAction φ) h (dot _ a i) from h _ (hc _)
      rintro _ rfl
      exact ⟨_, actsAs_of_comp hx (factorRep_dot_apply _ a i)⟩
    · obtain ⟨t, ht⟩ := hφ.cross a i
      exact ⟨_, actsAs_of_comp ht (factorRep_cross_apply _ a i)⟩
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨l, rfl, rfl⟩ := hr
    induction l with
    | nil => exact ⟨_, ActsAs.one⟩
    | cons g l ih =>
      obtain ⟨h, H⟩ := hgen g
      obtain ⟨h', H'⟩ := ih
      exact ⟨_, H'.mul H rfl⟩
  | zero => exact ⟨0, ActsAs.zero N⟩
  | add r s _ _ hr hs =>
    obtain ⟨h, H⟩ := hr
    obtain ⟨h', H'⟩ := hs
    exact ⟨_, H.add H'⟩
  | smul a r _ hr =>
    obtain ⟨h, H⟩ := hr
    exact ⟨_, H.smul a⟩

section Dimension

variable (L) (Q : I → I → MvPolynomial (Fin 2) K) [Fact (IsHomogeneous c Q)] {N : ℤ}
  (hfin : ∀ i j, Module.Finite K (ShiftedHom (L i) (L j) N))
  (hle : ∀ i j, Module.finrank K (ShiftedHom (L i) (L j) N) ≤
    Module.finrank K (idemGraded Q c j i N))

include hc hfin hle in
/-- Bounds for the dimensions of the spaces of morphisms between the summands give one for the
direct sum. -/
theorem finrank_sum_le : Module.Finite K (ShiftedHom (⨁ L) (⨁ L) N) ∧
    Module.finrank K (ShiftedHom (⨁ L) (⨁ L) N) ≤ Module.finrank K (grading c Q ν N) := by
  let D : ShiftedHom (⨁ L) (⨁ L) N →ₗ[K] ∀ i j, ShiftedHom (L i) (L j) N :=
    LinearMap.pi fun i => LinearMap.pi fun j =>
      Linear.leftComp K _ (biproduct.ι L i) ∘ₗ Linear.rightComp K _ ((biproduct.π L j)⟦N⟧' )
  have hD : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun h hh => biproduct.hom_ext' _ _ fun i => ?_
    have h1 : ∑ j, (biproduct.π L j)⟦N⟧' ≫ (biproduct.ι L j)⟦N⟧' = 𝟙 ((⨁ L)⟦N⟧) := by
      have h2 := IsBilimit.total (biproduct.isBilimit L)
      simpa using congrArg (shiftFunctor C N).map h2
    rw [comp_zero, ← Category.comp_id (biproduct.ι L i ≫ h), ← h1, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h3 : biproduct.ι L i ≫ h ≫ (biproduct.π L j)⟦N⟧' = 0 := congrFun (congrFun hh i) j
    rw [Category.assoc, reassoc_of% h3, zero_comp]
  obtain ⟨-, -, hg⟩ := exists_grading_eq_bot_and_finite Q c (ν := ν) fun i _ => by
    rw [hc]
    exact two_pos
  have := hg N
  have hV (i j : Seq ν) : idemGraded Q c j i N ≤ grading c Q ν N := fun u hu => hu.2
  have hV' (i j : Seq ν) : Module.Finite K (idemGraded Q c j i N) :=
    Submodule.finiteDimensional_of_le (hV i j)
  let S : (∀ i j, idemGraded Q c j i N) →ₗ[K] grading c Q ν N :=
    ∑ i, ∑ j, Submodule.inclusion (hV i j) ∘ₗ LinearMap.proj j ∘ₗ LinearMap.proj i
  have hS : Function.Injective S := by
    refine (injective_iff_map_eq_zero S).2 fun r hr => funext fun i => funext fun j => ?_
    have h1 : ∑ i, ∑ j, (r i j : KLRAlgebra Q ν) = 0 := by simpa [S] using congrArg Subtype.val hr
    have h2 : idem Q j * (∑ i, ∑ j, (r i j : KLRAlgebra Q ν)) * idem Q i = r i j := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i, Finset.mul_sum, Finset.sum_mul,
        Finset.sum_eq_single j]
      · exact (r i j).2.1
      · intro j' _ h
        rw [← (r i j').2.1, mul_assoc (idem Q j'), ← mul_assoc (idem Q j),
          idem_mul_idem_of_ne Q (Ne.symm h), zero_mul, zero_mul]
      · simp
      · intro i' _ h
        rw [mul_assoc, Finset.sum_mul, Finset.sum_eq_zero, mul_zero]
        intro j' _
        rw [← (r i' j').2.1, mul_assoc, idem_mul_idem_of_ne Q h, mul_zero]
      · simp
    exact Subtype.ext (h2.symm.trans (by rw [h1, mul_zero, zero_mul]; rfl))
  refine ⟨Module.Finite.of_injective D hD, (LinearMap.finrank_le_finrank_of_injective hD).trans
    (le_trans ?_ (LinearMap.finrank_le_finrank_of_injective hS))⟩
  simp only [Module.finrank_pi_fintype]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j

end Dimension

section Bound

variable (K Γ)

include hc in
/-- The elements of degree `N` of the algebra of a quiver act faithfully on families of polynomials,
and a bound for the degrees of the polynomials in their image is enough. -/
theorem exists_degree_bound [Fact (IsHomogeneous c (orientedDatum (k := K) Γ))] (N : ℤ) :
    ∃ D : ℕ, ∀ r ∈ grading c (orientedDatum (k := K) Γ) ν N,
      (∀ F i, (quiverRep Γ r F i).totalDegree ≤ D → quiverRep Γ r F i = 0) → r = 0 := by
  obtain ⟨-, -, hg⟩ := exists_grading_eq_bot_and_finite (orientedDatum (k := K) Γ) c (ν := ν)
    fun i _ => by
      rw [hc]
      exact two_pos
  have := hg N
  let σ := Fin (Multiset.card ν)
  let V := grading c (orientedDatum (k := K) Γ) ν N
  let T (m : ℕ) : Submodule K (Seq ν → MvPolynomial σ K) :=
    Submodule.pi Set.univ fun _ => restrictTotalDegree σ K m
  have hT (m F) : F ∈ T m ↔ ∀ i, (F i).totalDegree ≤ m := by
    simp [T, Submodule.mem_pi, mem_restrictTotalDegree]
  -- the elements that kill the polynomials of degree at most `m`
  let W : ℕ →o (Submodule K V)ᵒᵈ :=
    { toFun := fun m => OrderDual.toDual
        { carrier := {r | ∀ F ∈ T m, quiverRep Γ r.1 F = 0}
          add_mem' := fun {r s} hr hs F hF => by
            rw [Submodule.coe_add, map_add, LinearMap.add_apply, hr F hF, hs F hF, add_zero]
          zero_mem' := fun F _ => by rw [Submodule.coe_zero, map_zero, LinearMap.zero_apply]
          smul_mem' := fun a r hr F hF => by
            rw [Submodule.coe_smul, map_smul, LinearMap.smul_apply, hr F hF, smul_zero] }
      monotone' := fun m m' h r hr F hF => hr F ((hT _ _).2 fun i => ((hT _ _).1 hF i).trans h) }
  obtain ⟨m, hm⟩ := IsArtinian.monotone_stabilizes W
  have h0 (r : V) (hr : ∀ F ∈ T m, quiverRep Γ r.1 F = 0) : r = 0 := by
    refine Subtype.ext (quiverRep_injective Γ (LinearMap.ext fun F => ?_))
    let m' := Finset.univ.sup fun i => (F i).totalDegree
    have h1 : r ∈ OrderDual.ofDual (W (max m m')) := hm _ (le_max_left m m') ▸ hr
    rw [Submodule.coe_zero, map_zero, LinearMap.zero_apply]
    exact h1 F ((hT _ _).2 fun i => (Finset.le_sup (Finset.mem_univ i)).trans (le_max_right m m'))
  obtain ⟨s, hs⟩ := Submodule.FG.map₂ (quiverRep Γ).toLinearMap (p := V) (q := T m)
    (Module.Finite.iff_fg.1 this) (Submodule.fg_pi fun _ => Module.Finite.iff_fg.1 inferInstance)
  refine ⟨s.sup fun F => Finset.univ.sup fun i => (F i).totalDegree, fun r hr h => ?_⟩
  refine congrArg Subtype.val (h0 ⟨r, hr⟩ fun F hF => funext fun i => h F i ?_)
  have h1 : quiverRep Γ r F ∈ Submodule.span K (s : Set (Seq ν → MvPolynomial σ K)) := hs ▸
    Submodule.apply_mem_map₂ _ hr hF
  refine (hT _ _).1 (Submodule.span_le.2 (fun G hG => (hT _ _).2 fun i => ?_) h1) i
  exact (Finset.le_sup (f := fun i => (G i).totalDegree) (Finset.mem_univ i)).trans
    (Finset.le_sup (f := fun F => Finset.univ.sup fun i => (F i).totalDegree) hG)

end Bound

include hc hφ in
/-- If the dots and crossings act by morphisms, there are not more morphisms of degree `N` than
elements of `R(ν)`, and polynomials of small degree act faithfully, then `0` is the only morphism of
degree `N` that acts as `0`. -/
theorem eq_zero_of_actsAs [∀ n : ℤ, (shiftFunctor C n).Linear K]
    [Fact (IsHomogeneous c (orientedDatum (k := K) Γ))] {N : ℤ} {D : ℕ}
    (hD : ∀ r ∈ grading c (orientedDatum (k := K) Γ) ν N,
      (∀ F i, (quiverRep Γ r F i).totalDegree ≤ D → quiverRep Γ r F i = 0) → r = 0)
    (hinj : ∀ i f, f.totalDegree ≤ D → φ i f = 0 → f = 0)
    (hfin : ∀ i j, Module.Finite K (ShiftedHom (L i) (L j) N))
    (hle : ∀ i j, Module.finrank K (ShiftedHom (L i) (L j) N) ≤
      Module.finrank K (idemGraded (orientedDatum (k := K) Γ) c j i N))
    {h : ShiftedHom (⨁ L) (⨁ L) N} (H : ActsAs (quiverRep Γ) (sumAction φ) h 0) : h = 0 := by
  obtain ⟨h1, h2⟩ := finrank_sum_le L hc (orientedDatum Γ) hfin hle
  obtain ⟨-, -, hg⟩ := exists_grading_eq_bot_and_finite (orientedDatum (k := K) Γ) c (ν := ν)
    fun i _ => by
      rw [hc]
      exact two_pos
  have := hg N
  refine ActsAs.eq_zero h2 (fun r hr => exists_actsAs hc hφ hr)
    (fun r hr h3 => hD r hr fun F i hi => hinj i _ hi (funext fun n => ?_)) H
  have h4 := congr($(congrFun (h3 F) n) ≫ (biproduct.π L i)⟦n⟧' )
  rw [sumAction_apply, Preadditive.sum_comp, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp),
    Category.assoc, ← Functor.map_comp, biproduct.ι_π_self] at h4
  · simpa using h4
  · rw [Category.assoc, ← Functor.map_comp, biproduct.ι_π_ne _ hj, Functor.map_zero, comp_zero]

end ComparisonTheorems.GeometricCanonicalBasis
