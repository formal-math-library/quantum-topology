/-
The categorified quantum group of `gl_m` as a sum of copies of the one of `sl_m`.
-/
import Canon.FoamCategories.CategorifiedGl
import Canon.Lemmas.FurtherTheory.Bicategory.StrictCompletion
import Canon.Lemmas.FoamCategories.CautisLauda.Graded
import Canon.Lemmas.FoamCategories.CautisLauda.Weights

/-!
# The categorified quantum group of `gl_m` and the diagrams of Cautis and Lauda

Queffelec and Rose define the 2-category of `gl_m` as the sum over `N` of copies of the 2-category
`U_Q(sl_m)` that Cautis and Lauda present by diagrams and relations. A tuple `a` of `m` integers
stands for the weight with the coordinates `a_i - a_{i+1}` in the copy `N = ∑ a_i`.

* `FoamCat.CautisLauda.glFunctor_isIsomorphism`: the 2-category `FoamCat.CategorifiedGl.Diagrams` is
  the part of this sum on the tuples.
* `FoamCat.CautisLauda.exists_isIsomorphism_copies`: the same with shifts and formal sums of
  1-morphisms, for `FoamCat.CategorifiedGl`, with the values on the generating diagrams.
-/

universe w

open CategoryTheory Bicategory PresentedBicategory KacMoody QuantumGroup FurtherTheory

noncomputable section

namespace FoamCat.CautisLauda

variable {k : Type w} [CommRing k] {m : ℕ}

section Weights

variable (m) in
/-- The weight of `sl_m` with the coordinates `a_i - a_{i+1}`, for a tuple `a`. -/
def differences : (Fin m → ℤ) →+ (Fin (m - 1) → ℤ) :=
  AddMonoidHom.pi fun i => (ReductiveDatum.gl m).coroot i

/-- The simple roots of `gl_m` go to those of `sl_m`, the columns of the Cartan matrix. -/
theorem differences_root (j : Fin (m - 1)) :
    differences m ((ReductiveDatum.gl m).root j) = fun i => (glCartan m).cartan i j :=
  funext fun i => (ReductiveDatum.gl m).coroot_root i j

/-- The simple roots do not change the sum of a tuple. -/
theorem sum_act (l : Letter (Fin (m - 1))) (a : Fin m → ℤ) :
    ∑ p, act (ReductiveDatum.gl m).root l a p = ∑ p, a p := by
  simp [act, Finset.sum_add_distrib, ← Finset.mul_sum, ReductiveDatum.gl]

/-- A tuple is determined by its sum and its differences. -/
theorem eq_of_sum_eq {a b : Fin m → ℤ} (hs : ∑ p, a p = ∑ p, b p)
    (hd : differences m a = differences m b) : a = b := by
  rcases m with _ | m
  · exact Subsingleton.elim _ _
  have h : ∀ p, a p - b p = a 0 - b 0 := fun p => by
    induction p using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have e : a i.castSucc - a i.succ = b i.castSucc - b i.succ := congrFun hd i
      omega
  have h0 : ∑ p, (a p - b p) = 0 := by rw [Finset.sum_sub_distrib, hs, sub_self]
  rw [Finset.sum_congr rfl fun p _ => h p, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_zero_iff_right m.succ_ne_zero] at h0
  exact funext fun p => sub_eq_zero.1 ((h p).trans h0)

/-- The Cartan matrix of type `A`. -/
theorem glCartan_apply (i j : Fin (m - 1)) : (glCartan m).cartan i j =
    if i = j then 2 else if (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 then -1 else 0 := by
  simp only [glCartan, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A, Matrix.of_apply]
  split_ifs <;> omega

/-- Roots and coroots that pair to the Cartan matrix of type `A` are simply laced. -/
theorem isSimplyLaced_of_eq {X : Type*} [AddCommGroup X] {α : Fin (m - 1) → X}
    {h : Fin (m - 1) → X →+ ℤ} (e : ∀ i j, h i (α j) = (glCartan m).cartan i j) :
    IsSimplyLaced α h where
  two i := by rw [e, glCartan_apply, if_pos rfl]
  symm i j := by
    rw [e, e, glCartan_apply, glCartan_apply]
    split_ifs <;> omega
  eq_zero_or hij := by
    rw [e, glCartan_apply, if_neg hij]
    split_ifs <;> omega

/-- The matrix `glQ` belongs to the scalars `glScalar`. -/
theorem fits_gl : Fits (ReductiveDatum.gl m).root (ReductiveDatum.gl m).coroot (glQ k m)
    (glScalar k m) where
  __ := isSimplyLaced_of_eq (ReductiveDatum.gl m).coroot_root
  scalar_self i := by simp [glScalar]
  scalar_far {i j} hij h0 := by
    rw [(ReductiveDatum.gl m).coroot_root, ReductiveDatum.gl, glCartan_apply, if_neg hij] at h0
    have h : ¬((j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) := fun h => by simp [h] at h0
    rw [glScalar, glScalar, if_neg fun e => h (.inl e), if_neg fun e => h (.inr e)]
  zero i := by simp [glQ]
  far {i j} hij h0 := by
    rw [(ReductiveDatum.gl m).coroot_root, ReductiveDatum.gl, glCartan_apply, if_neg hij] at h0
    rw [glQ, if_neg hij, if_neg fun h => by simp [h] at h0]
  near {i j} hij h0 := by
    rw [(ReductiveDatum.gl m).coroot_root, ReductiveDatum.gl, glCartan_apply, if_neg hij] at h0
    rw [glQ, if_neg hij, if_pos (by_contra fun h => h0 (if_neg h))]

end Weights

section Diagrams

variable (k m) in
/-- The diagrams of `gl_m`: the regions have tuples as weights. -/
abbrev TupleDiagrams : Type :=
  Diagrams k (ReductiveDatum.gl m).root (ReductiveDatum.gl m).coroot (glScalar k m)

variable (k m) in
/-- The diagrams of `U_Q(sl_m)`. -/
abbrev SlDiagrams : Type :=
  Diagrams k (fun j i => (glCartan m).cartan i j) (Pi.evalAddMonoidHom fun _ => ℤ) (glScalar k m)

variable (k m) in
/-- The sum over `N` of copies of the diagrams of `U_Q(sl_m)`, on the objects that tuples name: the
tuple `a` names the weight with the coordinates `a_i - a_{i+1}` in the copy `N = ∑ a_i`. -/
abbrev GlDiagrams : Type :=
  Copies (fun a : Fin m → ℤ => ∑ i, a i) fun a => (mk (differences m a) : SlDiagrams k m)

/-- The grading of the diagrams of `gl_m`. -/
instance : Grading (TupleDiagrams k m) :=
  grading _ (isSimplyLaced_of_eq (ReductiveDatum.gl m).coroot_root)

/-- The grading of the diagrams of `U_Q(sl_m)`. -/
instance : Grading (SlDiagrams k m) := grading _ (isSimplyLaced_of_eq fun _ _ => rfl)

variable (k m) in
/-- The diagrams of `CategorifiedGl` as diagrams of Cautis and Lauda. -/
def tupleFunctor : StrictPseudofunctor (CategorifiedGl.Diagrams k m) (TupleDiagrams k m) :=
  functor fits_gl fun i j hij => by
    rw [(ReductiveDatum.gl m).coroot_root]
    exact coeff_glQ k hij

variable (k m) in
/-- The diagrams of `gl_m` as a sum of copies of those of `U_Q(sl_m)`. -/
def splitFunctor : StrictPseudofunctor (TupleDiagrams k m) (GlDiagrams k m) :=
  copiesFunctor differences_root (fun _ _ => rfl) sum_act

variable (k m) in
/-- The 2-functor from the diagrams of `CategorifiedGl` to the sum over `N` of copies of the
diagrams of `U_Q(sl_m)`. It is the identity on tuples and on words, and it draws every generator as
the generator of the same kind, with the cup into `E_i F_i` multiplied by the sign `glBubble` of its
weight and the cap on `F_i E_i` divided by it. -/
def glFunctor : StrictPseudofunctor (CategorifiedGl.Diagrams k m) (GlDiagrams k m) :=
  (tupleFunctor k m).comp (splitFunctor k m)

variable (k m) in
/-- The combinations of diagrams of `CategorifiedGl.Diagrams` over the tuple `a`, as `glFunctor`
draws them. -/
def glDraw (a : Fin m → ℤ) : PreCell k (Letter (Fin (m - 1)))
      (Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ))) →ₐ[k]
    PreCell k (Letter (Fin (m - 1))) (Piece (Fin (m - 1)) × (Fin (m - 1) → ℤ)) :=
  (lift (act fun j i => (glCartan m).cartan i j) moved (differences m a)).comp
    (subst (draw (glBubble k m)))

/-- The drawing of a generator. -/
theorem glDraw_ι (a : Fin m → ℤ)
    (g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ))) :
    glDraw k m a (FreeAlgebra.ι k ([], g, [])) = bubbleScale (glBubble k m) 1 g •
      FreeAlgebra.ι k ([], ((ofGen g).1, differences m a), []) := by
  simp [glDraw, draw, Checks.CautisLauda.scaled, incl, moved, Units.smul_def]

/-- The diagrams of `CategorifiedGl` are a sum of copies of the diagrams of `U_Q(sl_m)`. -/
theorem glFunctor_isIsomorphism : (glFunctor k m).IsIsomorphism := by
  obtain ⟨h₀, h₁, h₂⟩ : (tupleFunctor k m).IsIsomorphism := isIsomorphism_functor ..
  obtain ⟨h₀', h₁', h₂'⟩ : (splitFunctor k m).IsIsomorphism :=
    copiesFunctor_isIsomorphism _ _ _ fun _ _ => eq_of_sum_eq
  exact ⟨h₀'.comp h₀, fun a b => (h₁' _ _).comp (h₁ a b), fun a b f g =>
    (h₂' _ _ _ _).comp (h₂ a b f g)⟩

/-- The first 2-functor is linear on 2-morphisms. -/
theorem tupleFunctor_map₂_smul_add {a b : CategorifiedGl.Diagrams k m} {f g : a ⟶ b} (r : k)
    (η θ : f ⟶ g) : (tupleFunctor k m).map₂ (r • η + θ) =
      r • (tupleFunctor k m).map₂ η + (tupleFunctor k m).map₂ θ :=
  functor_map₂_smul_add _ _ r η θ

/-- The second 2-functor is linear on 2-morphisms. -/
theorem splitFunctor_map₂_smul_add {a b : TupleDiagrams k m} {f g : a ⟶ b} (r : k) (η θ : f ⟶ g) :
    (splitFunctor k m).map₂ (r • η + θ) =
      r • (splitFunctor k m).map₂ η + (splitFunctor k m).map₂ θ :=
  copiesFunctor_map₂_smul_add ..

/-- The 2-functor is linear on 2-morphisms. -/
theorem glFunctor_map₂_smul_add {a b : CategorifiedGl.Diagrams k m} {f g : a ⟶ b} (r : k)
    (η θ : f ⟶ g) : (glFunctor k m).map₂ (r • η + θ) =
      r • (glFunctor k m).map₂ η + (glFunctor k m).map₂ θ :=
  (congrArg (splitFunctor k m).map₂ (tupleFunctor_map₂_smul_add r η θ)).trans
    (splitFunctor_map₂_smul_add r _ _)

/-- The first 2-functor preserves degrees. -/
theorem tupleFunctor_map₂_mem_deg {a b : CategorifiedGl.Diagrams k m} {f g : a ⟶ b} {η : f ⟶ g}
    {n : ℤ} (hη : η ∈ Grading.deg f g n) : (tupleFunctor k m).map₂ η ∈
      Grading.deg ((tupleFunctor k m).map f) ((tupleFunctor k m).map g) n :=
  functor_map₂_mem_deg fits_gl _ (glCartan m) _ (fun _ => rfl) _ hη

/-- The second 2-functor preserves degrees. -/
theorem splitFunctor_map₂_mem_deg {a b : TupleDiagrams k m} {f g : a ⟶ b} {η : f ⟶ g} {n : ℤ}
    (hη : η ∈ Grading.deg f g n) : (splitFunctor k m).map₂ η ∈
      Grading.deg ((splitFunctor k m).map f) ((splitFunctor k m).map g) n :=
  copiesFunctor_map₂_mem_deg _ _ _ _ (isSimplyLaced_of_eq fun _ _ => rfl) hη

/-- The 2-functor preserves degrees. -/
theorem glFunctor_map₂_mem_deg {a b : CategorifiedGl.Diagrams k m} {f g : a ⟶ b} {n : ℤ}
    {η : f ⟶ g} (hη : η ∈ Grading.deg f g n) :
    (glFunctor k m).map₂ η ∈ Grading.deg ((glFunctor k m).map f) ((glFunctor k m).map g) n :=
  splitFunctor_map₂_mem_deg (tupleFunctor_map₂_mem_deg hη)

/-- The 2-functor is additive on 2-morphisms. -/
theorem glFunctor_map₂_add {a b : CategorifiedGl.Diagrams k m} {f g : a ⟶ b} (η θ : f ⟶ g) :
    (glFunctor k m).map₂ (η + θ) = (glFunctor k m).map₂ η + (glFunctor k m).map₂ θ := by
  simpa using glFunctor_map₂_smul_add 1 η θ

end Diagrams

section Completion

/-- The scalars on the 2-morphisms of `CategorifiedGl`. -/
instance (a b : CategorifiedGl k m) : Linear k (a ⟶ b) := (CategorifiedGl k m).str.linear a b

/-- The scalars on the matrices of diagrams in a sum of copies. -/
instance {B ι : Type} {n : B → ι} {F : B → SlDiagrams k m}
    (a b : FormalSums (Shifted (Copies n F))) : Linear k (a ⟶ b) :=
  Shifted.formalSumsHomLinear k (Copies n F) (fun r _ hx => Submodule.smul_mem _ r hx) a b

variable (k m) in
/-- **The categorified quantum group of `gl_m` is the sum over `N` of copies of `U_Q(sl_m)`.** The
right side is made of the diagrams that Cautis and Lauda present, with the scalars `t i (i+1) = -1`
and `1` otherwise: the tuple `a` stands for the weight with the coordinates `a_i - a_{i+1}` in the
copy `N = ∑ a_i`, the 1-morphisms are the formal sums of shifted words, and the 2-morphisms the
matrices of diagrams that respect the shifts.

The isomorphism `Φ` is linear and the identity on tuples, words and shifts, and it redraws the
entries of matrices by `θ`: dots, crossings, the cup into `F_i E_i` and the cap on `E_i F_i` stay
as they are, the cup into `E_i F_i` becomes `glBubble` times the cup of Cautis and Lauda, and the
cap on `F_i E_i` becomes their cap divided by `glBubble`. -/
theorem exists_isIsomorphism_copies :
    ∃ (Φ : StrictPseudofunctor (CategorifiedGl k m) (FormalSums (Shifted (Copies
        (fun a : Fin m → ℤ => ∑ i, a i) fun a => (mk fun i => (ReductiveDatum.gl m).coroot i a :
          CautisLauda.Diagrams k (fun j i => (glCartan m).cartan i j)
            (Pi.evalAddMonoidHom fun _ => ℤ) (glScalar k m))))))
      (e : ∀ {a b} (f : a ⟶ b), (Φ.map f).ι ≃ f.ι)
      (θ : CategorifiedGl k m → PreCell k _ _ →ₐ[k] PreCell k _ _),
    Φ.IsIsomorphism ∧ (∀ a, Φ.obj (FormalSums.of ⟨mk a⟩) = FormalSums.of ⟨⟨a⟩⟩) ∧
      (∀ {a b} (f : a ⟶ b) i, ((Φ.map f).X i).hom.hom.1 = (f.X (e f i)).hom.1 ∧
        ((Φ.map f).X i).shift = (f.X (e f i)).shift) ∧
      (∀ {a b} {f g : a ⟶ b} (r : k) (η ζ : f ⟶ g),
        Φ.map₂ (r • η + ζ) = r • Φ.map₂ η + Φ.map₂ ζ) ∧
      (∀ {a b} {f g : a ⟶ b} (η : f ⟶ g) i j ρ hρ, (η (e f i) (e g j)).1 = cell _ _ ρ hρ → ∃ h,
        (Φ.map₂ η i j).1 = cell ((Φ.map f).X i).hom.hom ((Φ.map g).X j).hom.hom (θ a ρ) h) ∧
      ∀ a b, (∀ i, b i = (ReductiveDatum.gl m).coroot i a) → ∀ i j,
        ∀ x ∈ [(Gen.dot i a, Piece.dotE i, 1), (Gen.cross i j a, .crossE i j, 1),
          (Gen.unit i a, .cupFE i, 1), (Gen.counit i a, .capEF i, 1),
          (Gen.lunit i a, .cupEF i, glBubble k m a i),
          (Gen.lcounit i a, .capFE i, (glBubble k m a i)⁻¹)],
        θ (FormalSums.of ⟨mk a⟩) (FreeAlgebra.ι k ([], x.1, [])) =
          x.2.2 • FreeAlgebra.ι k ([], (x.2.1, b), []) := by
  refine ⟨strictFormalSums (F := strictShifted (F := glFunctor k m) glFunctor_map₂_mem_deg)
      fun η θ => Subtype.ext (glFunctor_map₂_add η.1 θ.1), fun _ => Equiv.refl _,
    fun a => glDraw k m (FormalSums.as (C := Shifted (CategorifiedGl.Diagrams k m)) a).as.as,
    isIsomorphism_strictFormalSums _ (isIsomorphism_strictShifted _ glFunctor_isIsomorphism
      glFunctor_map₂_add), fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun r η ζ => funext fun i =>
      funext fun j => Subtype.ext (glFunctor_map₂_smul_add r (η i j).1 (ζ i j).1),
    fun η i j ρ hρ h => ⟨_, congrArg (glFunctor k m).map₂ h⟩, fun a b hb i j x hx => ?_⟩
  obtain rfl : differences m a = b := funext fun i => (hb i).symm
  refine (glDraw_ι a x.1).trans ?_
  revert x
  simp [bubbleScale, ofGen, Gen.dot, Gen.cross, Gen.unit, Gen.counit, Gen.lunit, Gen.lcounit,
    Gen.extra]

end Completion

end FoamCat.CautisLauda
