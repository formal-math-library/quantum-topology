import Canon.Lemmas.GradedModule.LocalEnd
import Canon.Lemmas.GradedModule.Top
import Canon.Lemmas.GradedModule.Examples
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.Artinian.Module

/-!
# The corner of a primitive idempotent of degree zero in a split graded algebra

Let `A` be a graded algebra over a field `F` with finite-dimensional pieces whose graded simple
modules have only scalar endomorphisms, and `f` a primitive idempotent of degree `0`.  The
projection of `A f` onto its top shows that the corner `f A₀ f` consists of the multiples of `f`
up to a nilpotent space (`GradedModuleCatB.exists_nilpotent_residue`).
-/

universe u v

open CategoryTheory

namespace GradedModuleCatB

variable {F : Type v} {A : Type u} [Field F] [Ring A] [Algebra F A]
  {𝒜 : ℤ → Submodule F A} [GradedAlgebra 𝒜]

/-- Right multiplication by an element of degree `0`, as an endomorphism of the regular
module. -/
def regularMul {a : A} (ha : a ∈ 𝒜 0) : regular 𝒜 ⟶ regular 𝒜 :=
  ⟨{ toFun := fun x => (show A from x) * a
     map_add' := fun x y => add_mul (show A from x) (show A from y) a
     map_smul' := fun r x => mul_assoc r (show A from x) a },
    fun n x hx => by
      have h := SetLike.mul_mem_graded (A := 𝒜) (show (show A from x) ∈ 𝒜 n from hx) ha
      rwa [add_zero] at h⟩

/-- The value at `1` of an endomorphism of the regular module. -/
def valueOne (g : regular 𝒜 ⟶ regular 𝒜) : A :=
  (show A →ₗ[A] A from g.1) 1

theorem regular_apply_eq_mul (g : regular 𝒜 ⟶ regular 𝒜) (x : A) :
    (show A →ₗ[A] A from g.1) x = x * valueOne g := by
  have h := (show A →ₗ[A] A from g.1).map_smul x (1 : A)
  rwa [smul_eq_mul, mul_one] at h

theorem valueOne_comp (g g' : regular 𝒜 ⟶ regular 𝒜) :
    valueOne (g ≫ g') = valueOne g * valueOne g' :=
  regular_apply_eq_mul g' (valueOne g)

theorem valueOne_mem (g : regular 𝒜 ⟶ regular 𝒜) : valueOne g ∈ 𝒜 0 :=
  g.2 0 _ (show (1 : A) ∈ 𝒜 0 from SetLike.GradedOne.one_mem)

theorem valueOne_regularMul {a : A} (ha : a ∈ 𝒜 0) : valueOne (regularMul ha) = a :=
  one_mul a

theorem eq_of_valueOne_eq {g g' : regular 𝒜 ⟶ regular 𝒜} (h : valueOne g = valueOne g') :
    g = g' :=
  hom_ext_apply fun x => (regular_apply_eq_mul g (show A from x)).trans
    ((congrArg ((show A from x) * ·) h).trans (regular_apply_eq_mul g' (show A from x)).symm)

/-- In a split graded algebra with finite-dimensional pieces, the corner of degree `0` of a
primitive idempotent consists of its multiples up to a nilpotent space. -/
theorem exists_nilpotent_residue (hsplit : IsSplit F 𝒜) (h𝒜 : ∀ n, Module.Finite F (𝒜 n))
    {f : A} (hf : f ∈ 𝒜 0) (hff : f * f = f) (hf0 : f ≠ 0)
    (hprim : ∀ g ∈ 𝒜 0, g * g = g → f * g = g → g * f = g → g = 0 ∨ g = f) :
    ∃ (Nil : Submodule F A) (m : ℕ), Nil ^ m = ⊥ ∧ ∀ a ∈ 𝒜 0, ∃ c : F, f * a * f - c • f ∈ Nil := by
  classical
  obtain ⟨N, i, p, hip, hpi⟩ := exists_split_idempotent (regular 𝒜) (regularMul hf)
    (eq_of_valueOne_eq (by rw [valueOne_comp, valueOne_regularMul, hff]))
  have hP : isFGProjective 𝒜 N := isFGProjective_of_retract i p hip isFGProjective_regular
  have := hP.1
  have : FiniteDimensional F (End N) := finite_hom h𝒜 N N
  -- the value in `A` of an endomorphism of `N`
  let Ψ : End N →ₗ[F] A :=
    { toFun := fun h => valueOne (p ≫ h ≫ i)
      map_add' := fun h h' => by
        rw [show p ≫ (h + h') ≫ i = p ≫ h ≫ i + p ≫ h' ≫ i from
          (congrArg (p ≫ ·) (Preadditive.add_comp _ _ _ h h' i)).trans
            (Preadditive.comp_add _ _ _ _ _ _)]
        rfl
      map_smul' := fun r h => by
        rw [show p ≫ (r • h) ≫ i = r • (p ≫ h ≫ i) from
          (congrArg (p ≫ ·) (Linear.smul_comp _ _ _ r h i)).trans (Linear.comp_smul _ _ _ _ _ _)]
        exact (Algebra.smul_def r (valueOne (p ≫ h ≫ i))).symm }
  have hdef : ∀ h : End N, Ψ h = valueOne (p ≫ h ≫ i) := fun _ => rfl
  have hΨ : ∀ h h' : End N, Ψ h * Ψ h' = Ψ (h' * h) := fun h h' => by
    rw [hdef, hdef, hdef, ← valueOne_comp]
    congr 1
    change _ = p ≫ (h ≫ h') ≫ i
    simp only [Category.assoc]
    rw [← Category.assoc i p, hip, Category.id_comp]
  have hΨone : Ψ 1 = f := by
    change valueOne (p ≫ 𝟙 N ≫ i) = f
    rw [Category.id_comp, hpi, valueOne_regularMul]
  have hΨinj : Function.Injective Ψ := fun h h' e => by
    rw [hdef, hdef] at e
    have e' := congrArg (fun g => i ≫ g ≫ p) (eq_of_valueOne_eq e)
    simp only [Category.assoc, hip, Category.comp_id] at e'
    rwa [← Category.assoc i p, ← Category.assoc i p, hip, Category.id_comp, Category.id_comp]
      at e'
  have hidem : ∀ g : End N, IsIdempotentElem g → g = 0 ∨ g = 1 := fun g hg => by
    have h := hprim (Ψ g) (by rw [hdef]; exact valueOne_mem _) (by rw [hΨ, hg.eq])
      (by rw [← hΨone, hΨ, mul_one]) (by rw [← hΨone, hΨ, one_mul])
    rcases h with h | h
    · exact Or.inl (hΨinj (h.trans (map_zero Ψ).symm))
    · exact Or.inr (hΨinj (h.trans hΨone.symm))
  have : Nontrivial (End N) :=
    ⟨⟨1, 0, fun h => hf0 (by rw [← hΨone, h, map_zero])⟩⟩
  have : IsLocalRing (End N) := FiniteDimensional.isLocalRing_of_forall_idempotent F hidem
  obtain ⟨hsimple, htop⟩ : N.top.IsSimple ∧ topπ N ≠ 0 := by
    refine ⟨isSimple_top hP, fun h => radical_ne_top hP ?_⟩
    rw [← ker_topπ, h]
    exact LinearMap.ker_zero
  -- the endomorphisms that vanish on the top
  let S : Ideal (End N) :=
    { carrier := {h | h ≫ topπ N = 0}
      add_mem' := fun {h h'} a b => by
        change (h + h') ≫ topπ N = 0
        rw [Preadditive.add_comp, a, b, add_zero]
      zero_mem' := Limits.zero_comp
      smul_mem' := fun r h hh => by
        change (h ≫ r) ≫ topπ N = 0
        obtain ⟨c, hc⟩ := exists_smul_eq_of_isSplit hsplit hP ‹_› hsimple (topπ N) (r ≫ topπ N) htop
        rw [Category.assoc, hc, Linear.comp_smul, hh, smul_zero] }
  have hnil : ∀ h ∈ S, IsNilpotent h := fun h hh => by
    refine (FiniteDimensional.isUnit_or_isNilpotent_of_forall_idempotent F hidem h).resolve_left
      fun hu => htop ?_
    obtain ⟨g, hg, -⟩ := isUnit_iff_exists.1 hu
    calc topπ N = (g ≫ h) ≫ topπ N := by rw [show g ≫ h = 𝟙 N from hg, Category.id_comp]
      _ = 0 := by rw [Category.assoc, hh, Limits.comp_zero]
  have : IsArtinianRing (End N) := IsArtinianRing.of_finite F (End N)
  obtain ⟨m, hm⟩ := IsSemiprimaryRing.isNilpotent (R := End N)
  have hS : S ≤ Ring.jacobson (End N) := fun h hh => by
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    obtain ⟨z, hz⟩ := (hnil (y * h) (S.mul_mem_left y hh)).isUnit_add_one
    exact ⟨↑z⁻¹, (Submodule.mem_bot _).2 (sub_eq_zero.2 (by
      rw [mul_assoc, ← mul_add_one, ← hz, Units.inv_mul]))⟩
  refine ⟨(S.restrictScalars F).map Ψ, m + 1, le_bot_iff.1 ?_, fun a ha => ?_⟩
  · have h : ∀ n : ℕ, (S.restrictScalars F).map Ψ ^ (n + 1) ≤
        ((S ^ (n + 1) : Ideal (End N)).restrictScalars F).map Ψ := fun n => by
      induction n with
      | zero => simp [Submodule.pow_one]
      | succ n ih =>
        rw [pow_succ _ (n + 1)]
        refine (mul_le_mul' ih le_rfl).trans (Submodule.mul_le.2 ?_)
        rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
        refine ⟨v * u, ?_, (hΨ u v).symm⟩
        rw [SetLike.mem_coe, Submodule.restrictScalars_mem,
          Submodule.pow_succ' _ (Nat.succ_ne_zero n)]
        exact Ideal.mul_mem_mul hv hu
    refine (h m).trans ?_
    have : S ^ (m + 1) ≤ (⊥ : Ideal (End N)) := by
      refine (Ideal.pow_right_mono hS (m + 1)).trans ?_
      rw [Submodule.pow_succ, hm]
      simp
    rw [le_bot_iff.1 this]
    simp
  · let h : N ⟶ N := i ≫ regularMul ha ≫ p
    obtain ⟨c, hc⟩ := exists_smul_eq_of_isSplit hsplit hP ‹_› hsimple (topπ N) (h ≫ topπ N) htop
    refine ⟨c, End.of h - c • 1, ?_, ?_⟩
    · change (h - c • 𝟙 N) ≫ topπ N = 0
      rw [Preadditive.sub_comp, hc, Linear.smul_comp, Category.id_comp, sub_self]
    · rw [map_sub, map_smul, hΨone]
      congr 1
      change valueOne (p ≫ (i ≫ regularMul ha ≫ p) ≫ i) = f * a * f
      simp only [Category.assoc]
      rw [← Category.assoc p i, hpi, valueOne_comp, valueOne_comp, valueOne_regularMul,
        valueOne_regularMul, mul_assoc]

end GradedModuleCatB
