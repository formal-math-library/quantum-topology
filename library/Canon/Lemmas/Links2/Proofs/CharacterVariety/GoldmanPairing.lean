import Canon.Lemmas.Goldman.LieGroup.UnitsCurve
import Canon.Lemmas.SU2Rep.StandardGenerators
import Canon.Lemmas.WittenVolume.CycleSign
import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.Nondegenerate
import Canon.SU2Rep.SymplecticVolume

/-!
# Goldman's pairing of complex cocycles

For a representation of a surface group in `SL(2, ℂ)`,
`Canon.CharacterVariety.Tangent.goldmanPairing` pairs two cocycles with values in the traceless
matrices: it is the value at the relator of a primitive of their cup product, contracted by the
trace.  Officially there are `Goldman.cupPairing`, for every Lie group, every invariant form and
every chain that represents the fundamental class of a surface, and `SU2Rep.goldmanPairing`, for
`SU(2)` and the form `-Re tr (X Y)`.

## Main results

* `Published2.Links.CharacterVariety.exists_sign_cupPairing_eq_goldmanPairing`: on a closed oriented
  surface the complex pairing is `Goldman.cupPairing` for the trace form, up to a sign that depends
  on the orientation and the generators alone.
* `Published2.Links.CharacterVariety.goldmanPairing_suTwo`: for representations in `SU(2)` and
  cocycles with values in `su(2)` the complex pairing is minus `SU2Rep.goldmanPairing`.
-/

open Canon.CharacterVariety hiding commutatorPrefix
open Matrix
open scoped ContDiff Manifold Matrix.Norms.L2Operator MatrixGroups commutatorElement

noncomputable section

namespace Published2.Links.CharacterVariety

universe u

variable {Γ : Type u} [Group Γ] {g : ℕ}

/-- The sum over the Fox derivatives of the relation is natural in the group. -/
theorem foxSum_map {F : Type*} [Group F] (f : F →* Γ) (a b : Fin g → F) (c : Γ → Γ → ℝ) :
    SU2Rep.foxSum (fun j => f (a j)) (fun j => f (b j)) c =
      SU2Rep.foxSum a b fun x y => c (f x) (f y) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_inv, map_list_prod, List.map_take, List.map_ofFn, Function.comp_def]

/-- The real or imaginary part of the complex pairing, by the Fox derivatives of the relation. -/
theorem foxSum_eq_goldmanPairing (a b : Fin g → Γ) {ρ : Γ →* SL(2, ℂ)} (u v : Tangent.cocycles ρ)
    (κ : ℂ →+ ℝ) :
    SU2Rep.foxSum a b (fun x y => κ (u.1 x * Tangent.adjointAction (ρ x) (v.1 y)).trace) =
      κ (Tangent.goldmanPairing a b ρ u v) := by
  set f := generatorMap a b with hf
  have hu := Tangent.comp_generatorMap_mem u.2 f
  have hv := Tangent.comp_generatorMap_mem v.2 f
  let h : FreeGroup (Fin g × Fin 2) → ℝ := fun z =>
    κ (Tangent.cupValue (ρ.comp f) (u.1 ∘ f) (v.1 ∘ f) z)
  have hfox := SU2Rep.foxSum_coboundary (fun i : Fin g => FreeGroup.of (i, (0 : Fin 2)))
    (fun i => FreeGroup.of (i, (1 : Fin 2))) h
  have hR : (List.ofFn fun j : Fin g => FreeGroup.of (j, (0 : Fin 2)) * FreeGroup.of (j, 1) *
      (FreeGroup.of (j, 0))⁻¹ * (FreeGroup.of (j, 1))⁻¹).prod =
        Canon.SurfaceWord.orientableWord g := rfl
  rw [hR, show h 1 = 0 by simp [h, Tangent.cupValue_one hu hv], sub_zero] at hfox
  refine Eq.trans ?_ hfox
  have hc : ∀ x y, h (x * y) - h x - h y =
      κ (u.1 (f x) * Tangent.adjointAction (ρ (f x)) (v.1 (f y))).trace := fun x y => by
    simp only [h, Tangent.cupValue_mul hu hv, map_add, Function.comp_apply, MonoidHom.comp_apply]
    ring
  rw [SU2Rep.foxSum_congr _ _ hc]
  refine Eq.trans ?_ (foxSum_map f _ _ fun x y =>
    κ (u.1 x * Tangent.adjointAction (ρ x) (v.1 y)).trace)
  simp [hf, generatorMap]

section SUTwo

variable {φ : Γ →* specialUnitaryGroup (Fin 2) ℂ}

/-- The adjoint action of a matrix of `SU(2)`, in the two notations. -/
theorem adjointAction_suTwoToSLTwo (A : specialUnitaryGroup (Fin 2) ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    Tangent.adjointAction (suTwoToSLTwo A) X = A.1 * X * (A⁻¹).1 := by
  rw [Tangent.adjointAction_apply, ← map_inv]
  rfl

/-- A crossed homomorphism into `su(2)` is a traceless complex cocycle. -/
theorem mem_tangentCocycles (u : SU2Rep.cocycles φ) :
    u.1 ∈ Tangent.cocycles (suTwoToSLTwo.comp φ) :=
  ⟨fun x => (u.2.1 x).2, fun x y => by
    rw [u.2.2, MonoidHom.comp_apply, adjointAction_suTwoToSLTwo]⟩

/-- The trace of a product of two matrices of `su(2)` is real. -/
theorem im_trace_mul {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ SU2Rep.su2)
    (hY : Y ∈ SU2Rep.su2) : ((X * Y).trace).im = 0 := by
  have h : star ((X * Y).trace) = (X * Y).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hX.1, hY.1, neg_mul_neg, trace_mul_comm]
  exact Complex.conj_eq_iff_im.1 h

/-- **The complex pairing in `SU(2)`.**  Let `φ` be a representation in `SU(2)` of a group with
standard generators `a`, `b`, and let `u`, `v` be crossed homomorphisms into `su(2)`.  The complex
pairing of `u` and `v`, for `φ` as a representation in `SL(2, ℂ)`, is the real number
`-SU2Rep.goldmanPairing`; the sign is that of the form `-Re tr (X Y)`. -/
theorem goldmanPairing_suTwo {a b : Fin g → Γ} (hab : SU2Rep.IsStandardGenerators a b)
    (u v : SU2Rep.cocycles φ) :
    Tangent.goldmanPairing a b (suTwoToSLTwo.comp φ) ⟨u, mem_tangentCocycles u⟩
      ⟨v, mem_tangentCocycles v⟩ = -(SU2Rep.goldmanPairing hab φ u v : ℂ) := by
  have hre := foxSum_eq_goldmanPairing a b (⟨u, mem_tangentCocycles u⟩ : Tangent.cocycles _)
    ⟨v, mem_tangentCocycles v⟩ Complex.reAddGroupHom
  have him := foxSum_eq_goldmanPairing a b (⟨u, mem_tangentCocycles u⟩ : Tangent.cocycles _)
    ⟨v, mem_tangentCocycles v⟩ Complex.imAddGroupHom
  refine Complex.ext ?_ ?_
  · refine hre.symm.trans ?_
    simp only [MonoidHom.comp_apply, adjointAction_suTwoToSLTwo, Complex.neg_re, Complex.ofReal_re]
    rw [show SU2Rep.goldmanPairing hab φ u v = SU2Rep.foxSum a b fun x y =>
      -((u.1 x * ((φ x).1 * v.1 y * (φ x)⁻¹.1)).trace).re from rfl, SU2Rep.foxSum_neg, neg_neg]
    rfl
  · refine him.symm.trans ?_
    have hv : ∀ x y, (φ x).1 * v.1 y * (φ x)⁻¹.1 ∈ SU2Rep.su2 := fun x y => by
      rw [← sub_eq_of_eq_add' (v.2.2 x y)]
      exact sub_mem (v.2.1 _) (v.2.1 _)
    have h0 : ∀ x y, Complex.imAddGroupHom (u.1 x * Tangent.adjointAction
        (suTwoToSLTwo.comp φ x) (v.1 y)).trace = 0 := fun x y => by
      rw [MonoidHom.comp_apply, adjointAction_suTwoToSLTwo]
      exact im_trace_mul (u.2.1 x) (hv x y)
    refine (SU2Rep.foxSum_congr a b h0).trans ?_
    simp [SU2Rep.foxSum]

end SUTwo

section Surface

open Goldman

/-- The value of a coboundary on the chain of the relator. -/
theorem handleSum_coboundary (a b : Fin g → Γ) {h : Γ → ℝ} (h1 : h 1 = 0) :
    handleSum a b (fun x y => h (x * y) - h x - h y) = h (commutatorPrefix a b g) := by
  have key : ∀ i : Fin g, h (commutatorPrefix a b i * a i) - h (commutatorPrefix a b i) - h (a i) +
      (h (commutatorPrefix a b i * a i * b i) - h (commutatorPrefix a b i * a i) - h (b i)) +
      (h (commutatorPrefix a b i * a i * b i * (a i)⁻¹) - h (commutatorPrefix a b i * a i * b i) -
        h (a i)⁻¹) +
      (h (commutatorPrefix a b i * a i * b i * (a i)⁻¹ * (b i)⁻¹) -
        h (commutatorPrefix a b i * a i * b i * (a i)⁻¹) - h (b i)⁻¹) -
      (h (a i * (a i)⁻¹) - h (a i) - h (a i)⁻¹) - (h (b i * (b i)⁻¹) - h (b i) - h (b i)⁻¹) =
        h (commutatorPrefix a b (i + 1)) - h (commutatorPrefix a b i) := fun i => by
    rw [commutatorPrefix_succ, commutatorElement_def, mul_inv_cancel, mul_inv_cancel, h1]
    simp only [mul_assoc]
    ring
  rw [handleSum, Finset.sum_congr rfl fun i _ => key i, Fin.sum_univ_eq_sum_range
    (fun k => h (commutatorPrefix a b (k + 1)) - h (commutatorPrefix a b k)) g,
    Finset.sum_range_sub fun k => h (commutatorPrefix a b k), commutatorPrefix_zero, h1, sub_zero]

/-- The value on the chain of the relator is natural in the group. -/
theorem handleSum_map {F : Type*} [Group F] (f : F →* Γ) {a b : Fin g → F} {a' b' : Fin g → Γ}
    (ha : ∀ i, f (a i) = a' i) (hb : ∀ i, f (b i) = b' i) (c : Γ → Γ → ℝ) :
    handleSum a' b' c = handleSum a b fun x y => c (f x) (f y) := by
  obtain rfl : a' = f ∘ a := funext fun i => (ha i).symm
  obtain rfl : b' = f ∘ b := funext fun i => (hb i).symm
  simp only [handleSum, map_mul, map_inv, map_commutatorPrefix, Function.comp_apply]

/-- The real or imaginary part of the complex pairing, on the chain of the relator. -/
theorem handleSum_eq_goldmanPairing (a b : Fin g → Γ) {ρ : Γ →* SL(2, ℂ)}
    (u v : Tangent.cocycles ρ) (κ : ℂ →+ ℝ) :
    handleSum a b (fun x y => κ (u.1 x * Tangent.adjointAction (ρ x) (v.1 y)).trace) =
      κ (Tangent.goldmanPairing a b ρ u v) := by
  set f := generatorMap a b with hf
  have hu := Tangent.comp_generatorMap_mem u.2 f
  have hv := Tangent.comp_generatorMap_mem v.2 f
  let h : FreeGroup (Fin g × Fin 2) → ℝ := fun z =>
    κ (Tangent.cupValue (ρ.comp f) (u.1 ∘ f) (v.1 ∘ f) z)
  have hsum := handleSum_coboundary (fun i : Fin g => FreeGroup.of (i, (0 : Fin 2)))
    (fun i => FreeGroup.of (i, (1 : Fin 2))) (h := h) (by simp [h, Tangent.cupValue_one hu hv])
  rw [commutatorPrefix_self] at hsum
  refine Eq.trans ?_ hsum
  have hc : ∀ x y, h (x * y) - h x - h y =
      κ (u.1 (f x) * Tangent.adjointAction (ρ (f x)) (v.1 (f y))).trace := fun x y => by
    simp only [h, Tangent.cupValue_mul hu hv, map_add, Function.comp_apply, MonoidHom.comp_apply]
    ring
  refine (handleSum_map f (fun i => ?_) (fun i => ?_) _).trans
    (congrArg _ (funext fun x => funext fun y => (hc x y).symm))
  all_goals simp [hf, generatorMap]

/-- The letters of the two presentations of a surface group. -/
def letterEquiv (g : ℕ) : Fin g ⊕ Fin g ≃ Fin g × Fin 2 where
  toFun := Sum.elim (fun i => (i, 0)) fun i => (i, 1)
  invFun p := ![Sum.inl p.1, Sum.inr p.1] p.2
  left_inv := by rintro (i | i) <;> rfl
  right_inv := by
    rintro ⟨i, j⟩
    fin_cases j <;> rfl

/-- Standard generators of a surface group, in the two notations. -/
theorem isStandardGenerators_iff {a b : Fin g → Γ} :
    SU2Rep.IsStandardGenerators a b ↔ IsStandardSurfaceGenerators a b := by
  let e : FreeGroup (Fin g ⊕ Fin g) ≃* FreeGroup (Fin g × Fin 2) :=
    FreeGroup.freeGroupCongr (letterEquiv g)
  let f := FreeGroup.lift fun p : Fin g × Fin 2 => ![a p.1, b p.1] p.2
  have hf : FreeGroup.lift (Sum.elim a b) = f.comp e.toMonoidHom := by
    ext (i | i) <;> simp [f, e, letterEquiv]
  have hR : e (SU2Rep.commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
      (fun j => FreeGroup.of (Sum.inr j)) g) = Canon.SurfaceWord.orientableWord g := by
    rw [SU2Rep.commutatorProd, List.take_of_length_le (by simp), map_list_prod, List.map_ofFn]
    simp [e, letterEquiv, Canon.SurfaceWord.orientableWord, commutatorElement_def,
      Function.comp_def]
  have he : Function.Surjective e.toMonoidHom := e.surjective
  have hn : (Subgroup.normalClosure {SU2Rep.commutatorProd (fun j : Fin g => FreeGroup.of
      (Sum.inl j : Fin g ⊕ Fin g)) (fun j => FreeGroup.of (Sum.inr j)) g}).map e.toMonoidHom =
        Subgroup.normalClosure {Canon.SurfaceWord.orientableWord g} := by
    rw [Subgroup.map_normalClosure _ _ he, Set.image_singleton]
    exact congrArg (fun w => Subgroup.normalClosure {w}) hR
  have hs : Function.Surjective (FreeGroup.lift (Sum.elim a b)) ↔ Function.Surjective f := by
    rw [hf]
    exact e.surjective.of_comp_iff f
  have hk : (FreeGroup.lift (Sum.elim a b)).ker.map e.toMonoidHom = f.ker := by
    rw [hf, ← MonoidHom.comap_ker, Subgroup.map_comap_eq_self_of_surjective he]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hs.1 h1, by rw [← hn, ← h2, hk]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hs.2 h1, Subgroup.map_injective e.injective ?_⟩
    exact hk.trans (h2.trans hn.symm)

/-- A group with standard generators is the surface group. -/
theorem exists_mulEquiv_surfaceGroup {a b : Fin g → Γ} (h : IsStandardSurfaceGenerators a b) :
    ∃ e : Γ ≃* SurfaceGroup g, (∀ i, e.symm (surfaceA g i) = a i) ∧
      ∀ i, e.symm (surfaceB g i) = b i := by
  have hS : SU2Rep.IsStandardGenerators (surfaceA g) (surfaceB g) := by
    have hr : SU2Rep.commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
        (fun j => FreeGroup.of (Sum.inr j)) g = SurfaceGroup.relator g := by
      rw [SurfaceGroup.relator, SU2Rep.commutatorProd, List.take_of_length_le (by simp)]
      rfl
    have e : FreeGroup.lift (Sum.elim (surfaceA g) (surfaceB g)) =
        PresentedGroup.mk {SurfaceGroup.relator g} := by
      ext (j | j) <;> simp [PresentedGroup.of, surfaceA, surfaceB]
    rw [SU2Rep.IsStandardGenerators, e, hr]
    exact ⟨PresentedGroup.mk_surjective _, QuotientGroup.ker_mk' _⟩
  obtain ⟨e, hA, hB⟩ := (isStandardGenerators_iff.2 h).exists_mulEquiv_surfaceGroup
  obtain ⟨e', hA', hB'⟩ := hS.exists_mulEquiv_surfaceGroup
  exact ⟨e.symm.trans e', fun i => by simp [← hA', hA], fun i => by simp [← hB', hB]⟩

/-- The official pairing for representations in `SL(2, ℂ)`, read in the invertible matrices, with
the trace form. -/
theorem cupPairing_toGL
    {B : LinearMap.BilinForm ℂ (GroupLieAlgebra 𝓘(ℂ, Matrix (Fin 2) (Fin 2) ℂ) (GL (Fin 2) ℂ))}
    (hB : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, B X Y = (X * Y).trace) (ρ : Γ →* SL(2, ℂ))
    (c : Γ × Γ →₀ ℤ) (u v : Γ → Matrix (Fin 2) (Fin 2) ℂ) :
    cupPairing 𝓘(ℂ, Matrix (Fin 2) (Fin 2) ℂ) B
        ((SpecialLinearGroup.toGL : SL(2, ℂ) →* GL (Fin 2) ℂ).comp ρ) c u v =
      c.sum fun p n => n • (u p.1 * Tangent.adjointAction (ρ p.1) (v p.2)).trace := by
  refine Finsupp.sum_congr fun p _ => congrArg (c p • ·) ((hB _ _).trans
    (congrArg (fun Y => (u p.1 * Y).trace) ?_))
  rw [Tangent.adjointAction_apply]
  exact Units.mfderiv_conj_apply (𝕜 := ℂ) (SpecialLinearGroup.toGL (ρ p.1)) (v p.2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) {x : S}

/-- **The complex pairing on a closed surface.**  Let `a`, `b` be standard generators of the
fundamental group of a closed oriented surface, and let `B` be the trace form.  There is a sign `s`
such that for every chain `c` that represents the fundamental class, every representation in
`SL(2, ℂ)` and all traceless cocycles `u`, `v` the official pairing `Goldman.cupPairing` is `s`
times `Canon.CharacterVariety.Tangent.goldmanPairing`. -/
theorem exists_sign_cupPairing_eq_goldmanPairing (hS : Surface.IsOfType S g 0 0)
    {a b : Fin g → (FundamentalGroup S x)ᵐᵒᵖ} (hab : IsStandardSurfaceGenerators a b)
    {B : LinearMap.BilinForm ℂ (GroupLieAlgebra 𝓘(ℂ, Matrix (Fin 2) (Fin 2) ℂ) (GL (Fin 2) ℂ))}
    (hB : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, B X Y = (X * Y).trace) :
    ∃ s : ℤˣ, ∀ c, IsFundamentalGroupCycle oS x c →
      ∀ (ρ : (FundamentalGroup S x)ᵐᵒᵖ →* SL(2, ℂ)) (u v : Tangent.cocycles ρ),
        cupPairing 𝓘(ℂ, Matrix (Fin 2) (Fin 2) ℂ) B
          ((SpecialLinearGroup.toGL : SL(2, ℂ) →* GL (Fin 2) ℂ).comp ρ) c u.1 v.1 =
            (s : ℤ) * Tangent.goldmanPairing a b ρ u v := by
  obtain rfl | hg := Nat.eq_zero_or_pos g
  · have hu : ∀ (ρ : (FundamentalGroup S x)ᵐᵒᵖ →* SL(2, ℂ)) (u : Tangent.cocycles ρ), u = 0 := by
      refine fun ρ u => Subtype.ext (funext fun z => ?_)
      obtain ⟨w, rfl⟩ := hab.surjective z
      rw [Subsingleton.elim w 1, map_one]
      exact Tangent.map_one_of_mem u.2
    refine ⟨1, fun c _ ρ u v => ?_⟩
    rw [cupPairing_toGL hB, hu ρ u]
    simp
  obtain ⟨e, ha, hb⟩ := exists_mulEquiv_surfaceGroup hab
  obtain ⟨s, hs, hval⟩ := exists_sign_linearCombination_eq_handleSum oS hS hg e
  obtain ⟨ε, rfl⟩ : ∃ ε : ℤˣ, s = ((ε : ℤ) : ℝ) := by
    rcases hs with rfl | rfl
    exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]
  refine ⟨ε, fun c hc ρ u v => ?_⟩
  rw [cupPairing_toGL hB]
  let F : (FundamentalGroup S x)ᵐᵒᵖ → (FundamentalGroup S x)ᵐᵒᵖ → ℂ := fun p q =>
    (u.1 p * Tangent.adjointAction (ρ p) (v.1 q)).trace
  have hF : ∀ a b d, F b d + F a (b * d) = F (a * b) d + F a b := fun a b d => by
    simp only [F, u.2.2, v.2.2, map_mul, map_add, add_mul, mul_add, trace_add,
      Tangent.adjointAction_mul, Tangent.trace_adjointAction_mul]
    ring
  have hF1 : F 1 1 = 0 := by
    simp only [F]
    rw [Tangent.map_one_of_mem u.2, zero_mul, trace_zero]
  have hκ : ∀ κ : ℂ →+ ℝ, κ (c.sum fun p n => n • F p.1 p.2) =
      ((ε : ℤ) : ℝ) * κ (Tangent.goldmanPairing a b ρ u v) := fun κ => by
    have h := hval c hc (fun p q => κ (F p q)) (fun a b d => by
      rw [← map_add, hF, map_add]) (by rw [hF1, map_zero])
    rw [← handleSum_eq_goldmanPairing, handleSum_map e.symm.toMonoidHom ha hb]
    refine Eq.trans ?_ h
    rw [map_finsuppSum, Finsupp.linearCombination_apply]
    exact Finsupp.sum_congr fun p _ => map_zsmul κ _ _
  have hre := hκ Complex.reAddGroupHom
  have him := hκ Complex.imAddGroupHom
  exact Complex.ext (hre.trans (by simp)) (him.trans (by simp))

end Surface

end Published2.Links.CharacterVariety
