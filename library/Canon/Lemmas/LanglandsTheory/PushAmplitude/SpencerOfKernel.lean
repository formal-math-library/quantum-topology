import Canon.Lemmas.LanglandsTheory.PushAmplitude.SpencerTriangle
import Canon.Lemmas.CategoryTheory.Triangulated.GluedPairLineAdjoint

/-!
# The Spencer triangle from a kernel triangle

Let `L` be left adjoint to `Q`, the generator `O` be of the form `Q W`, and suppose that some
`O ⟶ Q (L O)` is the fibre of an endomorphism which acts on the arrows out of `O` as the
commutator with the scalar `τ` and is locally nilpotent.  Then `End (L O)` is in degree zero, the
commutator with `τ` is surjective and locally nilpotent on it with the scalars as kernel, so the
Spencer triangle exists.

## Main results

* `LanglandsTheory.exists_spencer_triangle_of_kernel`: the triangle.
* `LanglandsTheory.exists_iterate_eq_zero_of_kernel`: local nilpotence of the commutator in all
  degrees.
-/

universe w

noncomputable section

open CategoryTheory Category Limits Pretriangulated

open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick
open CategoryTheory.Triangulated.CompactLocalizing (finitelySupported_of_factorsFiniteSums)

namespace LanglandsTheory

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {L : C ⥤ D} [L.Additive] {Q : D ⥤ C} [Q.Additive] {O : C}
  {A : Type*} [CommRing A] {ρ : A →+* End O} {τ : A}
  {K : End (Q.obj (L.obj O))} {η' : O ⟶ Q.obj (L.obj O)}
  {δ : Q.obj (L.obj O) ⟶ O⟦(1 : ℤ)⟧}

omit [Preadditive D] [L.Additive] [Q.Additive] in
/-- Away from degree zero a locally nilpotent endomorphism with fibre `O` leaves no arrows. -/
theorem eq_zero_of_kernel_triangle
    (hO : ∀ a b : ℤ, a ≠ b → ∀ f : O⟦a⟧ ⟶ O⟦b⟧, f = 0)
    (hT : Triangle.mk η' K δ ∈ distTriang C)
    (hnil : ∀ (n : ℤ) (x : O⟦n⟧ ⟶ Q.obj (L.obj O)), ∃ m : ℕ, x ≫ (K ^ m : End _) = 0)
    {n : ℤ} (hn : n ≠ 0) (x : O⟦n⟧ ⟶ Q.obj (L.obj O)) : x = 0 := by
  have hinj : ∀ y : O⟦n⟧ ⟶ Q.obj (L.obj O), y ≫ (K : Q.obj (L.obj O) ⟶ _) = 0 → y = 0 :=
    fun y hy => by
      obtain ⟨z, rfl⟩ : ∃ z : O⟦n⟧ ⟶ O, y = z ≫ η' := Triangle.coyoneda_exact₂ _ hT y hy
      have hz : z = 0 := by
        rw [← cancel_mono ((shiftFunctorZero C ℤ).inv.app O), zero_comp]
        exact hO n 0 hn _
      rw [hz, zero_comp]
  obtain ⟨m, hm⟩ := hnil n x
  induction m with
  | zero => simpa using hm
  | succ m ih => exact ih (hinj _ (by rwa [pow_succ', End.mul_def, ← assoc] at hm))

variable [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Q.CommShift ℤ]

omit [HasShift C ℤ] [HasShift D ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Q.CommShift ℤ] in
/-- The transpose turns the commutator with the scalar into the endomorphism. -/
theorem homEquiv_iterate_commutatorWith (adj : L ⊣ Q)
    (hK : ∀ x : O ⟶ Q.obj (L.obj O),
      x ≫ (K : Q.obj (L.obj O) ⟶ _) = x ≫ Q.map (L.map (ρ τ)) - (ρ τ : O ⟶ O) ≫ x)
    (m : ℕ) (r : End (L.obj O)) :
    adj.homEquiv _ _ ((commutatorWith (imageScalar L ρ τ))^[m] r) =
      adj.homEquiv _ _ r ≫ (K ^ m : End _) := by
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, pow_succ, End.mul_def, ← assoc, hK, commutatorWith_apply]
    congr 1
    simp only [adj.homEquiv_unit]
    change adj.unit.app O ≫ Q.map ((r : L.obj O ⟶ _) ≫ L.map (ρ τ) - L.map (ρ τ) ≫ r) = _
    rw [Q.map_sub, Q.map_comp, Q.map_comp, Preadditive.comp_sub, assoc, ← assoc (ρ τ : O ⟶ O)]
    refine congrArg₂ (· - ·) rfl ?_
    rw [← assoc]
    exact congrArg (· ≫ Q.map r) (adj.unit_naturality (ρ τ : O ⟶ O))

variable [HasZeroObject D] [Pretriangulated D] [CategoryTheory.IsTriangulated C]
  [L.CommShift ℤ] [L.IsTriangulated] [HasCoproducts.{w} C] [HasCoproducts.{w} D]
  [LocallySmall.{w} C] [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Q]

/-- **The Spencer triangle from a kernel triangle.** -/
theorem exists_spencer_triangle_of_kernel (adj : L ⊣ Q) [IsDomain A] [IsPrincipalIdealRing A]
    (hρ : Function.Bijective ρ) (hc : factorsFiniteSums.{w} C O)
    (hgen : ∀ X : C, (∀ (n : ℤ) (f : O⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (hQ : ∀ X : D, IsZero (Q.obj X) → IsZero X)
    (hO : ∀ a b : ℤ, a ≠ b → ∀ f : O⟦a⟧ ⟶ O⟦b⟧, f = 0)
    (hn : ∀ m : ℕ, m ≠ 0 → IsUnit (m : A)) {W : D} (u : O ≅ Q.obj W)
    (hT : Triangle.mk η' K δ ∈ distTriang C)
    (hnil : ∀ (n : ℤ) (x : O⟦n⟧ ⟶ Q.obj (L.obj O)), ∃ m : ℕ, x ≫ (K ^ m : End _) = 0)
    (hK : ∀ x : O ⟶ Q.obj (L.obj O),
      x ≫ (K : Q.obj (L.obj O) ⟶ _) = x ≫ Q.map (L.map (ρ τ)) - (ρ τ : O ⟶ O) ≫ x)
    (X : D) :
    ∃ (ψ : L.obj (Q.obj X) ⟶ L.obj (Q.obj X)) (δ' : X ⟶ (L.obj (Q.obj X))⟦(1 : ℤ)⟧),
      Triangle.mk ψ (adj.counit.app X) δ' ∈ distTriang D := by
  let N := Q.obj (L.obj O)
  let φ := adj.homEquiv O (L.obj O)
  have hcn : ∀ n : ℤ, factorsFiniteSums.{w} C (O⟦n⟧) := fun n =>
    (factorsFiniteSums.{w} C).le_shift n _ hc
  have hK' := homEquiv_iterate_commutatorWith adj hK
  -- the unit splits
  obtain ⟨ε, hε⟩ : ∃ ε : N ⟶ O, adj.unit.app O ≫ ε = 𝟙 O :=
    ⟨Q.map ((adj.homEquiv _ _).symm u.hom) ≫ u.inv, by
      rw [← assoc, ← adj.homEquiv_unit O W, Equiv.apply_symm_apply, u.hom_inv_id]⟩
  have hunit : φ (1 : End (L.obj O)) = adj.unit.app O := adj.homEquiv_id O
  have hφ : ∀ a : A, φ (imageScalar L ρ a) = (ρ a : O ⟶ O) ≫ adj.unit.app O := fun a => by
    rw [adj.homEquiv_unit]
    exact adj.unit_naturality (ρ a : O ⟶ O)
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : O ⟶ O, adj.unit.app O = a₀ ≫ η' := by
    refine Triangle.coyoneda_exact₂ _ hT (adj.unit.app O) ?_
    have h := hK' 1 1
    rw [Function.iterate_one, commutatorWith_apply, mul_one, one_mul, sub_self, hunit, pow_one] at h
    exact h.symm.trans (by simp [adj.homEquiv_unit]; rfl)
  have hcomm : ∀ a b : O ⟶ O, a ≫ b = b ≫ a := fun a b => by
    obtain ⟨a, rfl⟩ := hρ.2 a
    obtain ⟨b, rfl⟩ := hρ.2 b
    rw [← End.mul_def, ← End.mul_def, ← map_mul, ← map_mul, mul_comm]
  have : IsIso a₀ := by
    have h : a₀ ≫ η' ≫ ε = 𝟙 O := by rw [← assoc, ← ha₀, hε]
    exact ⟨η' ≫ ε, h, (hcomm _ _).trans h⟩
  refine exists_spencer_triangle adj (τ := τ) hρ hcn
    (fun n => finitelySupported_of_factorsFiniteSums (hcn n)) hgen hQ hO
    ((adj.isUniversalArrowTo_unit O).factorsFiniteSums hc) (fun m hm f => ?_)
    (fun m hm => ?_) (fun r => ?_) (fun r => ?_) (fun a b hab => ?_) (fun r hr => ?_) X
  · let g : O ⟶ N⟦m⟧ := adj.homEquiv _ _ f ≫ (Q.commShiftIso m).hom.app (L.obj O)
    have hg : g = 0 := by
      refine (shiftFunctor C (-m)).map_injective ?_
      rw [Functor.map_zero, ← cancel_mono ((shiftFunctorCompIsoId C m (-m) (add_neg_cancel m)).hom.app N),
        zero_comp]
      exact eq_zero_of_kernel_triangle hO hT hnil (neg_ne_zero.2 hm) _
    refine (adj.homEquiv _ _).injective ?_
    rw [← cancel_mono ((Q.commShiftIso m).hom.app (L.obj O))]
    exact hg.trans (by simp [adj.homEquiv_unit])
  · have h := (hn m hm).map (imageScalar L ρ)
    rwa [map_natCast] at h
  · -- surjectivity
    let x : O ⟶ N := φ r
    have h0 : x ≫ δ = 0 := by
      rw [← cancel_epi ((shiftFunctorZero C ℤ).hom.app O), comp_zero]
      exact hO 0 1 (by norm_num) _
    obtain ⟨y, hy⟩ : ∃ y, x = y ≫ (K : N ⟶ N) := Triangle.coyoneda_exact₃ _ hT x h0
    refine ⟨φ.symm y, φ.injective ?_⟩
    have h := hK' 1 (φ.symm y)
    rw [Function.iterate_one, pow_one] at h
    rw [h, Equiv.apply_symm_apply]
    exact hy.symm
  · obtain ⟨m, hm⟩ := hnil 0 ((shiftFunctorZero C ℤ).hom.app O ≫ φ r)
    refine ⟨m, φ.injective ?_⟩
    rw [hK']
    rw [assoc, ← comp_zero (f := (shiftFunctorZero C ℤ).hom.app O), cancel_epi] at hm
    rw [hm]
    simp [φ, adj.homEquiv_unit]
  · have h := congrArg (fun r => φ r ≫ ε) hab
    simp only [hφ, assoc, hε, comp_id] at h
    exact hρ.1 h
  · -- the kernel
    have h := hK' 1 r
    rw [Function.iterate_one, hr, pow_one] at h
    obtain ⟨b, hb⟩ : ∃ b : O ⟶ O, φ r = b ≫ η' :=
      Triangle.coyoneda_exact₂ _ hT (φ r) (h.symm.trans (by simp [adj.homEquiv_unit]; rfl))
    obtain ⟨a, ha⟩ := hρ.2 (b ≫ inv a₀)
    refine ⟨a, φ.injective ?_⟩
    rw [hφ, ha, hb, assoc, ha₀, IsIso.inv_hom_id_assoc]

omit [Preadditive D] [HasShift D ℤ] [L.Additive] [Q.Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Q.CommShift ℤ]
  [HasZeroObject D] [Pretriangulated D] [CategoryTheory.IsTriangulated C]
  [L.CommShift ℤ] [L.IsTriangulated] [HasCoproducts.{w} C] [HasCoproducts.{w} D]
  [LocallySmall.{w} C] [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Q] in
/-- **The commutator with the scalar is locally nilpotent in every degree.** -/
theorem exists_iterate_eq_zero_of_kernel
    (hO : ∀ a b : ℤ, a ≠ b → ∀ f : O⟦a⟧ ⟶ O⟦b⟧, f = 0)
    (hT : Triangle.mk η' K δ ∈ distTriang C)
    (hnil : ∀ (n : ℤ) (x : O⟦n⟧ ⟶ Q.obj (L.obj O)), ∃ m : ℕ, x ≫ (K ^ m : End _) = 0)
    (hK : ∀ x : O ⟶ Q.obj (L.obj O),
      x ≫ (K : Q.obj (L.obj O) ⟶ _) = x ≫ Q.map (L.map (ρ τ)) - (ρ τ : O ⟶ O) ≫ x)
    (n : ℤ) (x : O ⟶ ((L ⋙ Q).obj O)⟦n⟧) :
    ∃ m : ℕ, (fun y => y ≫ ((L ⋙ Q).map (ρ τ))⟦n⟧' - (ρ τ : O ⟶ O) ≫ y)^[m] x = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · let ζ := (shiftFunctorZero C ℤ).app ((L ⋙ Q).obj O)
    obtain ⟨m, hm⟩ := hnil 0 ((shiftFunctorZero C ℤ).hom.app O ≫ x ≫ ζ.hom)
    refine ⟨m, ?_⟩
    rw [assoc, ← comp_zero (f := (shiftFunctorZero C ℤ).hom.app O), cancel_epi] at hm
    have key : ∀ (j : ℕ) (y : O ⟶ ((L ⋙ Q).obj O)⟦(0 : ℤ)⟧),
        ((fun y => y ≫ ((L ⋙ Q).map (ρ τ))⟦(0 : ℤ)⟧' - (ρ τ : O ⟶ O) ≫ y)^[j] y) ≫ ζ.hom =
          (y ≫ ζ.hom) ≫ (K ^ j : End (Q.obj (L.obj O))) := fun j => by
      induction j with
      | zero => intro y; simp
      | succ j ih =>
        intro y
        rw [Function.iterate_succ_apply, ih, pow_succ, End.mul_def, ← assoc, hK]
        congr 1
        rw [Preadditive.sub_comp, assoc, assoc, assoc]
        exact congrArg₂ (· - ·) (congrArg (y ≫ ·)
          ((shiftFunctorZero C ℤ).hom.naturality ((L ⋙ Q).map (ρ τ)))) rfl
    rw [← cancel_mono ζ.hom, key, zero_comp]
    exact hm
  · refine ⟨0, ?_⟩
    refine (shiftFunctor C (-n)).map_injective ?_
    rw [Functor.map_zero, ← cancel_mono
      ((shiftFunctorCompIsoId C n (-n) (add_neg_cancel n)).hom.app ((L ⋙ Q).obj O)), zero_comp]
    exact eq_zero_of_kernel_triangle hO hT hnil (neg_ne_zero.2 hn) _

end LanglandsTheory

end
