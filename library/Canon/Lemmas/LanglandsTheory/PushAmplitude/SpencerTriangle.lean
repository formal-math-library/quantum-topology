import Canon.Lemmas.LanglandsTheory.PushAmplitude.CommutatorBasis
import Canon.Lemmas.LanglandsTheory.PushAmplitude.LinearLift
import Canon.Lemmas.LanglandsTheory.PushAmplitude.PowerCombination
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# The Spencer triangle

Let `L : C ⥤ D` be left adjoint to a conservative functor `Q`, and `O` a compact generator of `C`
without arrows between different shifts whose endomorphisms form a principal ideal domain `A`,
with a distinguished `τ`.  Suppose that `R = End (L O)` is in degree zero, that the commutator
with the image `t` of `τ` is surjective and locally nilpotent on it, and that its kernel is the
image of `A`.  Then every object `X` of `D` is the cofibre of an endomorphism of `L (Q X)`, by
the counit: with `e` of commutator one with `t` this is the length one resolution
`x ↦ e ⊗ x - 1 ⊗ e x` of modules over the operators of a line.

## Main results

* `LanglandsTheory.exists_spencer_triangle`: the triangle.
-/

universe w

noncomputable section

open CategoryTheory Category Limits Pretriangulated
open scoped ZeroObject

open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

namespace LanglandsTheory

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] {L : C ⥤ D} [L.Additive] [L.CommShift ℤ] {O : C}
  {A : Type*} [CommRing A] {ρ : A →+* End O} {τ : A}

/-- The image of a scalar under `L`, in the endomorphisms of `L O`. -/
def imageScalar (L : C ⥤ D) [L.Additive] (ρ : A →+* End O) : A →+* End (L.obj O) :=
  ({ toFun := fun f : End O => (L.map f : End (L.obj O))
     map_one' := L.map_id _
     map_mul' := fun f g => L.map_comp g f
     map_zero' := L.map_zero _ _
     map_add' := fun _ _ => L.map_add } : End O →+* End (L.obj O)).comp ρ

omit [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [L.CommShift ℤ] in
theorem commutatorWith_imageScalar (a : A) :
    commutatorWith (imageScalar L ρ τ) (imageScalar L ρ a) = 0 := by
  rw [commutatorWith_apply, ← map_mul, ← map_mul, mul_comm, sub_self]

/-- On the shifts of `O` an endomorphism of commutator one with `t` moves scalars to scalars. -/
theorem exists_shiftedEnd_comp_map {e : End (L.obj O)}
    (he : commutatorWith (imageScalar L ρ τ) e = 1)
    (hker : ∀ r, commutatorWith (imageScalar L ρ τ) r = 0 → ∃ a, imageScalar L ρ a = r)
    (n : ℤ) (a : A) : ∃ b : A,
      (shiftedEnd L e n : L.obj (O⟦n⟧) ⟶ L.obj (O⟦n⟧)) ≫ L.map (shiftScalar ρ n a) =
        L.map (shiftScalar ρ n a) ≫ (shiftedEnd L e n : L.obj (O⟦n⟧) ⟶ L.obj (O⟦n⟧)) +
          L.map (shiftScalar ρ n b) := by
  obtain ⟨b, hb⟩ := hker (imageScalar L ρ a * e - e * imageScalar L ρ a) (by
    rw [map_sub, commutatorWith_mul, commutatorWith_mul, he, commutatorWith_imageScalar,
      zero_mul, zero_add, mul_one, mul_zero, add_zero, one_mul, sub_self])
  refine ⟨b, ?_⟩
  have hb' : (e : L.obj O ⟶ L.obj O) ≫ L.map (ρ a) =
      L.map (ρ a) ≫ (e : L.obj O ⟶ L.obj O) + L.map (ρ b) := by
    have h : imageScalar L ρ a * e = e * imageScalar L ρ a + imageScalar L ρ b := by
      rw [hb]; abel
    exact h
  let c : L.obj (O⟦n⟧) ≅ (L.obj O)⟦n⟧ := (L.commShiftIso n).app O
  have hs : ∀ x : A, L.map (shiftScalar ρ n x) = c.hom ≫ (L.map (ρ x))⟦n⟧' ≫ c.inv := fun x => by
    have nat := (L.commShiftIso n).hom.naturality (ρ x)
    dsimp at nat
    rw [shiftScalar_apply, ← assoc]
    exact (Iso.eq_comp_inv c).2 nat
  have hE : (shiftedEnd L e n : L.obj (O⟦n⟧) ⟶ L.obj (O⟦n⟧)) =
      c.hom ≫ (shiftFunctor D n).map e ≫ c.inv := rfl
  rw [hs, hs, hE]
  simp only [assoc, Iso.inv_hom_id_assoc, ← Preadditive.comp_add]
  rw [← Functor.map_comp_assoc, hb', ← Functor.map_comp_assoc, ← Preadditive.add_comp,
    ← Functor.map_add]

variable [HasZeroObject C] [Pretriangulated C] [CategoryTheory.IsTriangulated C]
  [HasZeroObject D] [Pretriangulated D]
  [L.IsTriangulated] [HasCoproducts.{w} C] [HasCoproducts.{w} D] [LocallySmall.{w} C]

omit [IsTriangulated C] [HasZeroObject C] [Pretriangulated C] [HasCoproducts.{w} C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [LocallySmall.{w} C] [HasZeroObject D] [Pretriangulated D] [L.IsTriangulated]
  [HasCoproducts.{w} D] in
/-- The combinations are bijective at the shifts of the generator. -/
theorem bijective_powerCombination_base (hρ : Function.Bijective ρ)
    (hO : ∀ a b : ℤ, a ≠ b → ∀ f : O⟦a⟧ ⟶ O⟦b⟧, f = 0)
    (hR : ∀ m : ℤ, m ≠ 0 → ∀ f : L.obj O ⟶ (L.obj O)⟦m⟧, f = 0)
    (hn : ∀ m : ℕ, m ≠ 0 → IsUnit (m : End (L.obj O)))
    (hnil : ∀ r, ∃ m : ℕ, (commutatorWith (imageScalar L ρ τ))^[m] r = 0)
    (hinj : Function.Injective (imageScalar L ρ))
    (hker : ∀ r, commutatorWith (imageScalar L ρ τ) r = 0 → ∃ a, imageScalar L ρ a = r)
    {e : End (L.obj O)} (he : commutatorWith (imageScalar L ρ τ) e = 1) (m : ℤ) :
    Function.Bijective (powerCombination L e (O⟦m⟧)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · refine bijective_powerCombination_of_iso L e ((shiftFunctorZero C ℤ).app O).symm ?_
    change Function.Bijective (powerCombination L e O)
    let ψ : (O ⟶ O) →+ Subring.centralizer ({imageScalar L ρ τ} : Set (End (L.obj O))) :=
      AddMonoidHom.mk' (fun f => ⟨L.map f, mem_centralizer_singleton_iff.2 (by
        obtain ⟨a, rfl⟩ := hρ.2 f
        exact commutatorWith_imageScalar a)⟩) fun f g => Subtype.ext L.map_add
    have hψ : Function.Bijective ψ := ⟨fun f g h => by
      obtain ⟨a, rfl⟩ := hρ.2 f
      obtain ⟨b, rfl⟩ := hρ.2 g
      exact congrArg ρ (hinj (congrArg Subtype.val h)), fun r => by
      obtain ⟨a, ha⟩ := hker r.1 (mem_centralizer_singleton_iff.1 r.2)
      exact ⟨ρ a, Subtype.ext ha⟩⟩
    have key : ⇑(powerCombination L e O) =
        sumMulPow (imageScalar L ρ τ) e ∘ Finsupp.mapRange.addMonoidHom ψ := funext fun c => by
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [Function.comp_apply, map_add] at *; rw [ha, hb]
      | single i x =>
        rw [powerCombination_single, Function.comp_apply,
          show Finsupp.mapRange.addMonoidHom ψ (Finsupp.single i x) = Finsupp.single i (ψ x) from
            Finsupp.mapRange_single (hf := map_zero ψ), sumMulPow_single]
        rfl
    rw [key]
    exact (bijective_sum_mul_pow he hn hnil).comp
      ⟨Finsupp.mapRange_injective _ (map_zero ψ) hψ.1,
        Finsupp.mapRange_surjective _ (map_zero ψ) hψ.2⟩
  · have h₁ : ∀ f : O ⟶ O⟦m⟧, f = 0 := fun f => by
      rw [← cancel_epi ((shiftFunctorZero C ℤ).hom.app O), comp_zero]
      exact hO 0 m (Ne.symm hm) _
    refine ⟨fun a b _ => Finsupp.ext fun i => (h₁ (a i)).trans (h₁ (b i)).symm, fun g => ⟨0, ?_⟩⟩
    rw [map_zero, ← cancel_mono ((L.commShiftIso m).hom.app O), zero_comp]
    exact (hR m hm _).symm

/-- **The Spencer triangle.** -/
theorem exists_spencer_triangle {Q : D ⥤ C} [Q.Additive] (adj : L ⊣ Q)
    [IsDomain A] [IsPrincipalIdealRing A]
    (hρ : Function.Bijective ρ) (hc : ∀ n : ℤ, factorsFiniteSums.{w} C (O⟦n⟧))
    (hc' : ∀ n : ℤ, CompactLocalizing.finitelySupported.{w} C (O⟦n⟧))
    (hgen : ∀ X : C, (∀ (n : ℤ) (f : O⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (hQ : ∀ X : D, IsZero (Q.obj X) → IsZero X)
    (hO : ∀ a b : ℤ, a ≠ b → ∀ f : O⟦a⟧ ⟶ O⟦b⟧, f = 0)
    (hLO : factorsFiniteSums.{w} D (L.obj O))
    (hR : ∀ m : ℤ, m ≠ 0 → ∀ f : L.obj O ⟶ (L.obj O)⟦m⟧, f = 0)
    (hn : ∀ m : ℕ, m ≠ 0 → IsUnit (m : End (L.obj O)))
    (hsurj : Function.Surjective (commutatorWith (imageScalar L ρ τ)))
    (hnil : ∀ r, ∃ m : ℕ, (commutatorWith (imageScalar L ρ τ))^[m] r = 0)
    (hinj : Function.Injective (imageScalar L ρ))
    (hker : ∀ r, commutatorWith (imageScalar L ρ τ) r = 0 → ∃ a, imageScalar L ρ a = r)
    (X : D) :
    ∃ (ψ : L.obj (Q.obj X) ⟶ L.obj (Q.obj X)) (δ : X ⟶ (L.obj (Q.obj X))⟦(1 : ℤ)⟧),
      Triangle.mk ψ (adj.counit.app X) δ ∈ distTriang D := by
  classical
  have : PreservesColimitsOfSize.{w, w} L := adj.leftAdjoint_preservesColimits
  obtain ⟨e, he⟩ := hsurj 1
  have hall : ∀ (n : ℤ) (Y : C), Function.Bijective (powerCombination L (shiftedEnd L e n) Y) :=
    fun n Y => bijective_powerCombination_shift L e n
      (bijective_powerCombination L e ((factorsFiniteSums C).prop_of_iso
        ((shiftFunctorZero C ℤ).app O) (hc 0)) hLO hc' hgen
        (bijective_powerCombination_base hρ hO hR hn hnil hinj hker he)) Y
  let M := Q.obj X
  let ε : L.obj M ⟶ X := adj.counit.app X
  let E : ∀ n : ℤ, L.obj (O⟦n⟧) ⟶ L.obj (O⟦n⟧) := fun n => shiftedEnd L e n
  -- transposes
  let sh : ∀ {U : C} {V : D}, (L.obj U ⟶ V) → (U ⟶ Q.obj V) := fun {U V} f =>
    adj.unit.app U ≫ Q.map f
  have fl : ∀ {U : C} {V : D} (f : L.obj U ⟶ V), L.map (sh f) ≫ adj.counit.app V = f :=
    fun {U V} f => by simp [sh]
  have sh_add : ∀ {U : C} {V : D} (f g : L.obj U ⟶ V), sh (f + g) = sh f + sh g :=
    fun {U V} f g => by simp [sh]
  have sh_map : ∀ {U U' : C} {V : D} (a : U ⟶ U') (f : L.obj U' ⟶ V),
      sh (L.map a ≫ f) = a ≫ sh f := fun {U U' V} a f => by simp [sh]
  have sh_comp : ∀ {U : C} {V V' : D} (f : L.obj U ⟶ V) (g : V ⟶ V'),
      sh (f ≫ g) = sh f ≫ Q.map g := fun {U V V'} f g => by simp [sh]
  have sh_flat : ∀ {U : C} (x : U ⟶ M), sh (L.map x ≫ ε) = x := fun {U} x => by simp [sh, ε, M]
  -- the action of `e` and the linear map
  let ex : ∀ n : ℤ, (O⟦n⟧ ⟶ M) →+ (O⟦n⟧ ⟶ M) := fun n =>
    AddMonoidHom.mk' (fun x => sh (E n ≫ L.map x ≫ ε)) fun x y => by
      rw [L.map_add, Preadditive.add_comp, Preadditive.comp_add, sh_add]
  let z : ∀ n : ℤ, (O⟦n⟧ ⟶ M) →+ (O⟦n⟧ ⟶ Q.obj (L.obj M)) := fun n =>
    AddMonoidHom.mk' (fun x => sh (E n ≫ L.map x - L.map (ex n x))) fun x y => by
      rw [← sh_add, map_add, L.map_add, L.map_add, Preadditive.comp_add]
      congr 1
      abel
  have hz : ∀ (n : ℤ) (a : A) (x : O⟦n⟧ ⟶ M),
      z n ((shiftScalar ρ n a : O⟦n⟧ ⟶ O⟦n⟧) ≫ x) =
        (shiftScalar ρ n a : O⟦n⟧ ⟶ O⟦n⟧) ≫ z n x := by
    intro n a x
    obtain ⟨b, hb⟩ := exists_shiftedEnd_comp_map he hker n a
    let s : O⟦n⟧ ⟶ O⟦n⟧ := shiftScalar ρ n a
    let s' : O⟦n⟧ ⟶ O⟦n⟧ := shiftScalar ρ n b
    have hb' : E n ≫ L.map s = L.map s ≫ E n + L.map s' := hb
    have hex : ex n (s ≫ x) = s ≫ ex n x + s' ≫ x := by
      change sh (E n ≫ L.map (s ≫ x) ≫ ε) = s ≫ sh _ + s' ≫ x
      rw [L.map_comp, assoc, ← assoc, hb', Preadditive.add_comp, sh_add, assoc, sh_map, sh_map,
        sh_flat]
    change sh (E n ≫ L.map (s ≫ x) - L.map (ex n (s ≫ x))) = s ≫ sh (_ - _)
    rw [← sh_map, hex, L.map_add, L.map_comp, L.map_comp, L.map_comp, ← assoc, hb',
      Preadditive.add_comp, Preadditive.comp_sub, assoc]
    congr 1
    abel
  obtain ⟨g, hg⟩ := exists_forall_comp_eq_of_linear ρ hρ hc hgen hO z hz
  have hzε : ∀ (n : ℤ) (x : O⟦n⟧ ⟶ M), z n x ≫ Q.map ε = 0 := fun n x => by
    change sh (E n ≫ L.map x - L.map (ex n x)) ≫ Q.map ε = 0
    rw [← sh_comp, Preadditive.sub_comp, assoc,
      show L.map (ex n x) ≫ ε = E n ≫ L.map x ≫ ε from fl _, sub_self]
    simp [sh]
  let η : M ⟶ Q.obj (L.obj M) := adj.unit.app M
  let g' : M ⟶ Q.obj (L.obj M) := g - g ≫ Q.map ε ≫ η
  have hg' : ∀ (n : ℤ) (x : O⟦n⟧ ⟶ M), x ≫ g' = z n x := fun n x => by
    change x ≫ (g - g ≫ Q.map ε ≫ η) = z n x
    rw [Preadditive.comp_sub, ← assoc, hg, ← assoc, hzε, zero_comp, sub_zero]
  have hg'ε : g' ≫ Q.map ε = 0 := by
    change (g - g ≫ Q.map ε ≫ η) ≫ Q.map ε = 0
    rw [Preadditive.sub_comp, assoc, assoc,
      show η ≫ Q.map ε = 𝟙 M from adj.right_triangle_components X, comp_id, sub_self]
  let ψ : L.obj M ⟶ L.obj M := L.map g' ≫ adj.counit.app (L.obj M)
  have hψ : ∀ (n : ℤ) (x : O⟦n⟧ ⟶ M), L.map x ≫ ψ = E n ≫ L.map x - L.map (ex n x) := fun n x => by
    rw [← assoc, ← L.map_comp, hg']
    exact fl _
  have hψε : ψ ≫ ε = 0 := by
    change (L.map g' ≫ adj.counit.app (L.obj M)) ≫ adj.counit.app X = 0
    have h := adj.counit_naturality (adj.counit.app X)
    rw [assoc]
    refine (congrArg (L.map g' ≫ ·) h.symm).trans ?_
    exact ((assoc _ _ _).symm.trans (congrArg (· ≫ ε)
      ((L.map_comp _ _).symm.trans ((congrArg L.map hg'ε).trans (L.map_zero _ _))))).trans zero_comp
  -- on coefficients
  let T : ∀ n : ℤ, (ℕ →₀ (O⟦n⟧ ⟶ M)) →+ (ℕ →₀ (O⟦n⟧ ⟶ M)) := fun n =>
    Finsupp.mapDomain.addMonoidHom (fun i => i + 1) - Finsupp.mapRange.addMonoidHom (ex n)
  have hT : ∀ (n : ℤ) (c : ℕ →₀ (O⟦n⟧ ⟶ M)), powerCombination L (shiftedEnd L e n) M c ≫ ψ =
      powerCombination L (shiftedEnd L e n) M (T n c) := fun n c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, Preadditive.add_comp, ha, hb]
    | single i x =>
      have hTs : T n (Finsupp.single i x) =
          Finsupp.single (i + 1) x - Finsupp.single i (ex n x) := by
        simp [T, Finsupp.mapDomain_single]
      rw [hTs, map_sub, powerCombination_single, powerCombination_single,
        powerCombination_single, assoc, hψ, Preadditive.comp_sub, pow_succ', ← assoc]
      rfl
  have hTinj : ∀ (n : ℤ) (c : ℕ →₀ (O⟦n⟧ ⟶ M)), T n c = 0 → c = 0 := fun n c hc0 => by
    have hstep : ∀ i, c i = ex n (c (i + 1)) := fun i => by
      have := DFunLike.congr_fun hc0 (i + 1)
      rw [AddMonoidHom.sub_apply, Finsupp.sub_apply, Finsupp.zero_apply, sub_eq_zero,
        Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_apply (fun a b h => by simpa using h),
        Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply] at this
      exact this
    suffices ∀ k i, c.support.sup id < i + k → c i = 0 from
      Finsupp.ext fun i => this (c.support.sup id + 1) i (by omega)
    intro k
    induction k with
    | zero =>
      intro i hi
      by_contra h
      exact absurd (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h))
        (not_le.2 (by simpa using hi))
    | succ k ih => intro i hi; rw [hstep, ih (i + 1) (by omega), map_zero]
  have hTspan : ∀ (n : ℤ) (c : ℕ →₀ (O⟦n⟧ ⟶ M)), ∃ d y, c = T n d + Finsupp.single 0 y :=
    fun n c => by
      induction c using Finsupp.induction_linear with
      | zero => exact ⟨0, 0, by simp⟩
      | add a b ha hb =>
        obtain ⟨d, y, rfl⟩ := ha
        obtain ⟨d', y', rfl⟩ := hb
        exact ⟨d + d', y + y', by rw [map_add, Finsupp.single_add]; abel⟩
      | single i x =>
        induction i generalizing x with
        | zero => exact ⟨0, x, by simp⟩
        | succ i ih =>
          obtain ⟨d, y, hd⟩ := ih (ex n x)
          exact ⟨d + Finsupp.single i x, y, by
            rw [map_add, add_right_comm, ← hd]; simp [T, Finsupp.mapDomain_single]⟩
  have hψinj : ∀ (n : ℤ) (v : L.obj (O⟦n⟧) ⟶ L.obj M), v ≫ ψ = 0 → v = 0 := fun n v hv => by
    obtain ⟨c, rfl⟩ := (hall n M).2 v
    rw [hTinj n c ((hall n M).1 ((hT n c).symm.trans (hv.trans (map_zero _).symm))), map_zero]
  have hker' : ∀ (n : ℤ) (v : L.obj (O⟦n⟧) ⟶ L.obj M), v ≫ ε = 0 → ∃ v', v' ≫ ψ = v :=
    fun n v hv => by
      obtain ⟨c, rfl⟩ := (hall n M).2 v
      obtain ⟨d, y, rfl⟩ := hTspan n c
      refine ⟨powerCombination L (shiftedEnd L e n) M d, ?_⟩
      rw [map_add, Preadditive.add_comp, ← hT, assoc, hψε, comp_zero, zero_add,
        powerCombination_single, pow_zero] at hv
      have hy : L.map y ≫ ε = 0 := by rw [← hv, End.one_def, id_comp]
      have hy0 : y = 0 := by
        rw [← sh_flat y, hy]
        simp [sh]
      rw [hy0, Finsupp.single_zero, add_zero, hT]
  -- the cofibre of `ψ` is `X`
  obtain ⟨Z, j, δ, hZ⟩ := distinguished_cocone_triangle ψ
  obtain ⟨c, hjc⟩ : ∃ c : Z ⟶ X, ε = j ≫ c := Triangle.yoneda_exact₂ _ hZ ε hψε
  have : IsIso c := by
    refine isIso_of_bijective_of_detects (fun n : ℤ => L.obj (O⟦n⟧))
      (fun a m => ⟨a + m, ⟨L.mapIso ((shiftFunctorAdd C a m).app O) ≪≫
        (L.commShiftIso m).app (O⟦a⟧)⟩⟩)
      (fun Y hY => hQ Y (hgen _ fun n f => by
        have h : f = sh (L.map f ≫ adj.counit.app Y) := by simp [sh]
        rw [h, hY n (L.map f ≫ adj.counit.app Y)]
        simp [sh]))
      c fun n => ⟨fun x y hxy => ?_, fun v => ⟨L.map (sh v) ≫ j, by
        dsimp only
        rw [assoc, ← hjc]
        exact fl v⟩⟩
    rw [← sub_eq_zero]
    have hw : (x - y) ≫ c = 0 := by
      rw [Preadditive.sub_comp, sub_eq_zero]; exact hxy
    generalize x - y = v at hw
    let s : (L.obj (O⟦n - 1⟧))⟦(1 : ℤ)⟧ ≅ L.obj (O⟦n⟧) :=
      ((L.commShiftIso (1 : ℤ)).app _).symm ≪≫
        L.mapIso ((shiftFunctorAdd' C (n - 1) 1 n (sub_add_cancel n 1)).app O).symm
    obtain ⟨u, hu⟩ := (shiftFunctor D (1 : ℤ)).map_surjective (s.hom ≫ v ≫ δ)
    have hu0 : u = 0 := hψinj _ u ((shiftFunctor D (1 : ℤ)).map_injective (by
      have h0 : δ ≫ (shiftFunctor D (1 : ℤ)).map ψ = 0 := comp_distTriang_mor_zero₃₁ _ hZ
      rw [Functor.map_comp, hu, assoc, assoc, h0, comp_zero, comp_zero, Functor.map_zero]))
    have hvδ : v ≫ δ = 0 := by
      rw [← cancel_epi s.hom, ← hu, hu0, Functor.map_zero, comp_zero]
    obtain ⟨a, ha⟩ : ∃ a, v = a ≫ j := Triangle.coyoneda_exact₃ _ hZ v hvδ
    obtain ⟨d, rfl⟩ := hker' n a (by rw [hjc, ← assoc, ← ha, hw])
    rw [ha, assoc, show ψ ≫ j = 0 from comp_distTriang_mor_zero₁₂ _ hZ, comp_zero]
  refine ⟨ψ, inv c ≫ δ, isomorphic_distinguished _ hZ _ (Triangle.isoMk _ _ (Iso.refl _)
    (Iso.refl _) (asIso c).symm ?_ ?_ ?_)⟩
  · exact (comp_id ψ).trans (id_comp ψ).symm
  · change ε ≫ inv c = 𝟙 _ ≫ j
    rw [hjc, assoc, IsIso.hom_inv_id, comp_id, id_comp]
  · change (inv c ≫ δ) ≫ (shiftFunctor D (1 : ℤ)).map (𝟙 _) = inv c ≫ δ
    rw [CategoryTheory.Functor.map_id, comp_id]

end LanglandsTheory

end
