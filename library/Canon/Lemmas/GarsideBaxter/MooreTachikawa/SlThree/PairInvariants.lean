/-
The functions on two glued trinions of SL₃ fixed by the glued group.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Bracket
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CoordRelations
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.LegAction
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PairPoints
import Canon.Lemmas.InvariantTheory.Comodule.InvariantQuotient

/-!
# The invariant functions on two glued trinions of `SL₃`

`SL₃` acts on the last leg of the first trinion and through the inverse transpose on the first
leg of the second.  Modulo an ideal stable under this action that holds the differences of the
glued moments, every fixed function is a polynomial in the four moments left and the two
contractions of the glued index.  When moreover the glued pairs of translates of the plane with
distinct eigenvalues are dense, every permutation of the four legs left gives an endomorphism of
the invariant quotient.

## Main definitions

* `SlThree.GluedFunctions`: the functions on two trinions.
* `SlThree.pairEval`: the evaluation at two translates of the plane.
* `SlThree.fourGenerator`: the generators of the invariants.

## Main results

* `SlThree.exists_aeval_fourGenerator_sub_mem`: the generators generate.
* `SlThree.exists_algHom_perm`: the endomorphism of a permutation of the legs left.
-/

noncomputable section

open Matrix Function TensorProduct MvPolynomial

-- the default of Mathlib, needed for the instances of a tensor product of quotient algebras
set_option maxSynthPendingDepth 3

namespace GarsideBaxter.MooreTachikawa.SlThree

/-- The functions on two trinions. -/
abbrev GluedFunctions : Type :=
  PantsFunctions ⊗[ℂ] PantsFunctions

/-- A coordinate of the first trinion. -/
def leftCoord (x : Var) : GluedFunctions :=
  coord x ⊗ₜ 1

/-- A coordinate of the second trinion. -/
def rightCoord (x : Var) : GluedFunctions :=
  1 ⊗ₜ coord x

/-- The coordinates of the two trinions generate. -/
theorem adjoin_leftCoord_rightCoord :
    Algebra.adjoin ℂ (Set.range leftCoord ∪ Set.range rightCoord) = ⊤ := by
  refine eq_top_iff.2 fun z hz ↦ ?_
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | tmul a b =>
    have h : ∀ (φ : PantsFunctions →ₐ[ℂ] GluedFunctions) c,
        φ c ∈ Algebra.adjoin ℂ (Set.range fun x ↦ φ (coord x)) := fun φ c ↦ by
      rw [show (fun x ↦ φ (coord x)) = φ ∘ coord from rfl, Set.range_comp, ← AlgHom.map_adjoin,
        adjoin_range_coord]
      exact Subalgebra.mem_map.2 ⟨c, Algebra.mem_top, rfl⟩
    rw [show a ⊗ₜ[ℂ] b = (a ⊗ₜ[ℂ] (1 : PantsFunctions)) * ((1 : PantsFunctions) ⊗ₜ[ℂ] b) by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]]
    exact mul_mem (Algebra.adjoin_mono Set.subset_union_left
        (h Algebra.TensorProduct.includeLeft a))
      (Algebra.adjoin_mono Set.subset_union_right (h Algebra.TensorProduct.includeRight b))

/-- The evaluation at two translates of points of the plane. -/
def pairEval (g g' : Fin 3 → SpecialLinearGroup (Fin 3) ℂ) (s s' : Fin 3 → ℂ)
    (hs : ∑ m, s m = 0) (hs' : ∑ m, s' m = 0) : GluedFunctions →ₐ[ℂ] ℂ :=
  Algebra.TensorProduct.productMap (orbitEval g s hs) (orbitEval g' s' hs')

/-- The value of a coordinate of the first trinion. -/
@[simp]
theorem pairEval_leftCoord (g g' : Fin 3 → SpecialLinearGroup (Fin 3) ℂ) (s s' : Fin 3 → ℂ)
    (hs : ∑ m, s m = 0) (hs' : ∑ m, s' m = 0) (x : Var) :
    pairEval g g' s s' hs hs' (leftCoord x) = orbitPoint g s x := by
  simp [pairEval, leftCoord]

/-- The value of a coordinate of the second trinion. -/
@[simp]
theorem pairEval_rightCoord (g g' : Fin 3 → SpecialLinearGroup (Fin 3) ℂ) (s s' : Fin 3 → ℂ)
    (hs : ∑ m, s m = 0) (hs' : ∑ m, s' m = 0) (x : Var) :
    pairEval g g' s s' hs hs' (rightCoord x) = orbitPoint g' s' x := by
  simp [pairEval, rightCoord]

/-- The index of a generator of the invariants. -/
abbrev FourIndex : Type :=
  (Fin 4 × Fin 3 × Fin 3) ⊕ (Bool × (Fin 4 → Fin 3))

/-- The generators of the invariants: the four moments left and the two contractions. -/
def fourGenerator : FourIndex → GluedFunctions
  | .inl (b, i, j) => ![leftCoord (.moment 0 i j), leftCoord (.moment 1 i j),
      rightCoord (.moment 1 i j), rightCoord (.moment 2 i j)] b
  | .inr (false, u) =>
      ∑ k, leftCoord (.tensor ![u 0, u 1, k]) * rightCoord (.tensor ![k, u 2, u 3])
  | .inr (true, u) =>
      ∑ k, leftCoord (.cotensor ![u 0, u 1, k]) * rightCoord (.cotensor ![k, u 2, u 3])

/-- The values of the generators at a pair of points. -/
def fourValue (w z : Var → ℂ) : FourIndex → ℂ
  | .inl (b, i, j) => gluedMoment w z b i j
  | .inr (false, u) => gluedTensor w z u
  | .inr (true, u) => gluedCotensor w z u

/-- The evaluation of the generators. -/
theorem pairEval_fourGenerator (g g' : Fin 3 → SpecialLinearGroup (Fin 3) ℂ) (s s' : Fin 3 → ℂ)
    (hs : ∑ m, s m = 0) (hs' : ∑ m, s' m = 0) (x : FourIndex) :
    pairEval g g' s s' hs hs' (fourGenerator x) =
      fourValue (orbitPoint g s) (orbitPoint g' s') x := by
  rcases x with ⟨b, i, j⟩ | ⟨_ | _, u⟩
  · fin_cases b <;> simp [fourGenerator, fourValue, gluedMoment]
  all_goals simp [fourGenerator, fourValue, gluedTensor, gluedCotensor, map_sum]

/-- A permutation of the four legs left, on the indices of the generators. -/
def fourPerm (σ : Equiv.Perm (Fin 4)) : FourIndex → FourIndex :=
  Sum.map (fun p ↦ (σ p.1, p.2)) fun p ↦ (p.1, p.2 ∘ σ.symm)

/-- The quadrics hold on the trinion with the first and the second leg exchanged. -/
theorem relations_rotLast_swapLast {B : Type} [CommRing B] [Algebra ℂ B]
    (φ : PantsFunctions →ₐ[ℂ] B) :
    (Triple.ofCoord (φ ∘ coord)).rotLast.swapLast.Relations :=
  relations_op φ (fun x ↦ x.rotLast.swapLast)
    (fun f x ↦ by rw [Triple.map_swapLast, Triple.map_rotLast]) fun g s hs ↦ by
      rw [rotLast_orbitPoint, swapLast_orbitPoint]
      exact relations_orbitPoint _ s hs

/-- Two maps from the functions on the trinion with transposed glued moments give glued triples
when the matrices act on the glued legs as on the trinion, inverse transposed on the second. -/
theorem gluedTriples_ofCoord {A : Type} [CommRing A] [Algebra ℂ A]
    (φ ψ : PantsFunctions →ₐ[ℂ] A) (c : Matrix (Fin 3) (Fin 3) ℂ → A →ₐ[ℂ] A)
    (hglue : ∀ i j, φ (coord (.moment 2 i j)) = ψ (coord (.moment 0 j i)))
    (hl : ∀ g : Matrix (Fin 3) (Fin 3) ℂ, g.det = 1 → ∀ v, c g (φ (coord v)) =
      legVar 2 (g.adjugate.map (algebraMap ℂ A)) (φ ∘ coord) v)
    (hr : ∀ g : Matrix (Fin 3) (Fin 3) ℂ, g.det = 1 → ∀ v, c g (ψ (coord v)) =
      legVar 0 (gᵀ.map (algebraMap ℂ A)) (ψ ∘ coord) v) :
    GluedTriples c (Triple.ofCoord (φ ∘ coord)) (Triple.ofCoord (ψ ∘ coord)).rotLast := by
  have hinv : ∀ g : Matrix (Fin 3) (Fin 3) ℂ, g.det = 1 → g⁻¹ = g.adjugate := fun g hg ↦ by
    simp [Matrix.inv_def, hg]
  have hadj : ∀ g : Matrix (Fin 3) (Fin 3) ℂ, g.det = 1 → g.adjugate.adjugate = g := fun g hg ↦ by
    rw [adjugate_adjugate _ (by simp), hg, one_pow, one_smul]
  have hmap : ∀ g : Matrix (Fin 3) (Fin 3) ℂ,
      (g.map (algebraMap ℂ A)).adjugate = g.adjugate.map (algebraMap ℂ A) := fun g ↦
    ((algebraMap ℂ A).map_adjugate g).symm
  have h2 : ∀ i j k a : Fin 3,
      update ![i, j, k] 2 a = ![i, j, a] ∧ update ![k, i, j] 0 a = ![a, i, j] := fun i j k a ↦
    ⟨(update_legs i j k a).2.2, (update_legs k i j a).1⟩
  refine ⟨symmRelations_ofCoord φ, ⟨(relations_ofCoord ψ).2.1, relations_rotLast_swapLast ψ,
      (relations_ofCoord ψ).2.2⟩, ?_, fun g hg r hr' ↦ ?_, fun g hg r hr' ↦ ?_, fun g hg ↦ ?_,
    fun g hg i j ↦ funext fun k ↦ ?_, fun g hg i j ↦ funext fun k ↦ ?_,
    fun g hg i j ↦ funext fun k ↦ ?_, fun g hg i j ↦ funext fun k ↦ ?_⟩
  · ext i j
    exact (hglue j i).symm
  · ext i j
    refine (hl g hg _).trans ?_
    simp only [legVar, if_neg hr']
    rfl
  · ext i j
    have : (![1, 2, 0] : Fin 3 → Fin 3) r ≠ 0 := by revert hr'; revert r; decide
    have e : (Triple.ofCoord (ψ ∘ coord)).rotLast.moment r i j =
        ψ (coord (.moment (![1, 2, 0] r) i j)) := by
      fin_cases r <;> rfl
    rw [Matrix.map_apply, e]
    refine (hr g hg _).trans ?_
    simp only [legVar, if_neg this]
    rfl
  · ext i j
    refine (hl g hg _).trans ?_
    simp only [legVar, if_true, hmap, hadj g hg, hinv g hg]
    rfl
  · refine (hl g hg _).trans ?_
    simp only [legVar, hmap, hadj g hg]
    simp [mulVec, dotProduct, h2, Triple.ofCoord]
  · refine (hl g hg _).trans ?_
    simp only [legVar, hinv g hg]
    simp [vecMul, dotProduct, h2, Triple.ofCoord]
  · refine (hr g hg _).trans ?_
    simp only [legVar, hmap, hinv g hg, ← adjugate_transpose]
    simp [vecMul, dotProduct, h2, Triple.ofCoord, Triple.rotLast, mul_comm]
  · refine (hr g hg _).trans ?_
    simp only [legVar]
    simp [mulVec, dotProduct, h2, Triple.ofCoord, Triple.rotLast, mul_comm]

section Generators

variable {ρ : SpecialLinearGroup (Fin 3) ℂ → GluedFunctions →ₐ[ℂ] GluedFunctions}
  {I : Ideal GluedFunctions} {R : GluedFunctions →ₗ[ℂ] GluedFunctions}

/-- **The generators generate.**  A function fixed by the glued group is a polynomial in the
generators modulo a stable ideal holding the differences of the glued moments. -/
theorem exists_aeval_fourGenerator_sub_mem
    (hl : ∀ M x, ρ M (leftCoord x) =
      legVar 2 (M.1.map (algebraMap ℂ GluedFunctions)) leftCoord x)
    (hr : ∀ M x, ρ M (rightCoord x) =
      legVar 0 (M.1.adjugateᵀ.map (algebraMap ℂ GluedFunctions)) rightCoord x)
    (hI : ∀ M, ∀ a ∈ I, ρ M a ∈ I)
    (hglue : ∀ i j, leftCoord (.moment 2 i j) - rightCoord (.moment 0 j i) ∈ I)
    (hRfix : ∀ a M, ρ M (R a) = R a)
    (hRstable : ∀ W : Submodule ℂ GluedFunctions,
      (∀ M, ∀ a ∈ W, ρ M a ∈ W) → ∀ a ∈ W, R a ∈ W)
    (hRsub : ∀ W : Submodule ℂ GluedFunctions, (∀ M, ∀ a ∈ W, ρ M a ∈ W) →
      ∀ a, (∀ M, ρ M a - a ∈ W) → R a - a ∈ W)
    {f : GluedFunctions} (hf : ∀ M, ρ M f = f) :
    ∃ P : MvPolynomial FourIndex ℂ, aeval fourGenerator P - f ∈ I := by
  let A := GluedFunctions ⧸ I
  let mk : GluedFunctions →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ I
  have hmk : ∀ a b, mk a = mk b ↔ a - b ∈ I := fun a b ↦ Ideal.Quotient.mk_eq_mk_iff_sub_mem a b
  let φl : PantsFunctions →ₐ[ℂ] A := mk.comp Algebra.TensorProduct.includeLeft
  let φr : PantsFunctions →ₐ[ℂ] A := mk.comp Algebra.TensorProduct.includeRight
  let x : Triple A := Triple.ofCoord (φl ∘ coord)
  let y : Triple A := (Triple.ofCoord (φr ∘ coord)).rotLast
  -- the action on the quotient
  let inv : (g : Matrix (Fin 3) (Fin 3) ℂ) → g.det = 1 → SpecialLinearGroup (Fin 3) ℂ :=
    fun g hg ↦ ⟨g.adjugate, by rw [det_adjugate, hg, one_pow]⟩
  let c : Matrix (Fin 3) (Fin 3) ℂ → A →ₐ[ℂ] A := fun g ↦
    if hg : g.det = 1 then
      Ideal.Quotient.liftₐ I (mk.comp (ρ (inv g hg))) fun a ha ↦
        Ideal.Quotient.eq_zero_iff_mem.2 (hI _ a ha)
    else AlgHom.id ℂ A
  have hc : ∀ g (hg : g.det = 1) a, c g (mk a) = mk (ρ (inv g hg) a) := fun g hg a ↦ by
    simp only [c, dif_pos hg]
    rfl
  have hadj : ∀ g : Matrix (Fin 3) (Fin 3) ℂ, g.det = 1 → g.adjugate.adjugate = g := fun g hg ↦ by
    rw [adjugate_adjugate _ (by simp), hg, one_pow, one_smul]
  have hglued : GluedTriples c x y := by
    refine gluedTriples_ofCoord φl φr c (fun i j ↦ (hmk _ _).2 (hglue i j)) (fun g hg v ↦ ?_)
      fun g hg v ↦ ?_
    · refine (hc g hg (leftCoord v)).trans ?_
      rw [hl, map_legVar, Matrix.map_map]
      exact congrArg (fun N ↦ legVar 2 N _ v) (Matrix.ext fun i j ↦ mk.commutes _)
    · refine (hc g hg (rightCoord v)).trans ?_
      rw [hr, map_legVar, Matrix.map_map, show (inv g hg).1.adjugate = g from hadj g hg]
      exact congrArg (fun N ↦ legVar 0 N _ v) (Matrix.ext fun i j ↦ mk.commutes _)
  -- the averaging on the quotient
  have hRI : I.restrictScalars ℂ ≤ LinearMap.ker (mk.toLinearMap ∘ₗ R) := fun a ha ↦
    Ideal.Quotient.eq_zero_iff_mem.2 (hRstable (I.restrictScalars ℂ) hI a ha)
  let RA : A →ₗ[ℂ] A := (Submodule.liftQ (I.restrictScalars ℂ) (mk.toLinearMap ∘ₗ R) hRI).comp
    (Submodule.Quotient.restrictScalarsEquiv ℂ I).symm.toLinearMap
  have hRA : ∀ a, RA (mk a) = mk (R a) := fun a ↦ rfl
  have hsurj : ∀ z, ∃ a, mk a = z := Ideal.Quotient.mk_surjective
  have hfix : ∀ a, (∀ g, g.det = 1 → c g (mk a) = mk a) ↔ ∀ M, ρ M a - a ∈ I := fun a ↦ by
    refine ⟨fun h M ↦ ?_, fun h g hg ↦ by rw [hc g hg, hmk]; exact h _⟩
    have hd : M.1.adjugate.det = 1 := by rw [det_adjugate, M.2, one_pow]
    have := h _ hd
    rwa [hc _ hd, show inv _ hd = M from Subtype.ext (hadj _ M.2), hmk] at this
  have hmem := hglued.mem_adjoin RA (fun z hz ↦ ?_) (fun z g hg ↦ ?_) (fun W hW z hz ↦ ?_) ?_
    (a := mk f) fun g hg ↦ by rw [hc g hg, hf]
  · let F : MvPolynomial FourIndex ℂ →ₐ[ℂ] A := mk.comp (aeval fourGenerator)
    have hle : Algebra.adjoin ℂ (pairGenerators x y) ≤ F.range := by
      have hF : ∀ γ, mk (fourGenerator γ) ∈ F.range := fun γ ↦ ⟨X γ, by simp [F]⟩
      refine Algebra.adjoin_le ?_
      rintro _ ((h | ⟨u, rfl⟩) | ⟨u, rfl⟩)
      · obtain ⟨r, ⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩⟩ := Set.mem_iUnion.1 h
        · fin_cases r
          exacts [hF (.inl (0, i, j)), hF (.inl (1, i, j))]
        · fin_cases r
          exacts [hF (.inl (2, i, j)), hF (.inl (3, i, j))]
      · convert hF (.inr (false, u))
        simp only [fourGenerator, Triple.productTensor, dotProduct, map_sum, map_mul]
        rfl
      · convert hF (.inr (true, u))
        simp only [fourGenerator, Triple.productCotensor, dotProduct, map_sum, map_mul]
        rfl
    obtain ⟨P, hP⟩ := hle hmem
    exact ⟨P, (hmk _ _).1 hP⟩
  · obtain ⟨a, rfl⟩ := hsurj z
    rw [hRA, hmk]
    exact hRsub (I.restrictScalars ℂ) hI a ((hfix a).1 hz)
  · obtain ⟨a, rfl⟩ := hsurj z
    rw [hRA, hc g hg, hRfix]
  · obtain ⟨a, rfl⟩ := hsurj z
    rw [hRA]
    refine hRstable (W.comap mk.toLinearMap) (fun M b hb ↦ ?_) a hz
    have hd : M.1.adjugate.det = 1 := by rw [det_adjugate, M.2, one_pow]
    have := hW _ hd _ hb
    rwa [AlgHom.toLinearMap_apply, hc _ hd, show inv _ hd = M from Subtype.ext (hadj _ M.2)]
      at this
  · refine eq_top_iff.2 ?_
    rw [← AlgHom.range_eq_top mk |>.2 Ideal.Quotient.mk_surjective, ← Algebra.map_top,
      ← adjoin_leftCoord_rightCoord, AlgHom.map_adjoin]
    refine Algebra.adjoin_mono ?_
    rintro _ ⟨_, ⟨v, rfl⟩ | ⟨v, rfl⟩, rfl⟩
    · rcases v with ⟨l, i, j⟩ | u | u
      · exact Or.inl (Set.mem_iUnion.2 ⟨l, Or.inl ⟨(i, j), rfl⟩⟩)
      all_goals
        obtain ⟨a, b, d, rfl⟩ := eq_legs u
        refine Or.inr (Or.inl (Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨b, ?_⟩⟩))
      exacts [Or.inl ⟨d, rfl⟩, Or.inr ⟨d, rfl⟩]
    · rcases v with ⟨l, i, j⟩ | u | u
      · refine Or.inl (Set.mem_iUnion.2 ⟨![2, 0, 1] l, Or.inr ⟨(i, j), ?_⟩⟩)
        fin_cases l <;> rfl
      all_goals
        obtain ⟨a, b, d, rfl⟩ := eq_legs u
        refine Or.inr (Or.inr (Set.mem_iUnion.2 ⟨b, Set.mem_iUnion.2 ⟨d, ?_⟩⟩))
      exacts [Or.inl ⟨a, rfl⟩, Or.inr ⟨a, rfl⟩]

end Generators

/-- **The endomorphism of a permutation of the legs left** of an invariant quotient by an ideal
for which the glued pairs of translates with distinct eigenvalues are dense, with the criterion
for the image of an invariant. -/
theorem exists_algHom_perm {Q : Type} [CommRing Q] [Algebra ℂ Q]
    {S : Subalgebra ℂ GluedFunctions} {I : Ideal GluedFunctions} {π : S →ₐ[ℂ] Q}
    (hπ : RightComodule.IsInvariantQuotient S I.radical π) (hgen : ∀ x, fourGenerator x ∈ S)
    (hspan : ∀ f ∈ S, ∃ P : MvPolynomial FourIndex ℂ, aeval fourGenerator P - f ∈ I.radical)
    (hI : ∀ g g' s s' hs hs', IsGluedPoint (orbitPoint g s) (orbitPoint g' s') →
      ∀ a ∈ I, pairEval g g' s s' hs hs' a = 0)
    (hdense : ∀ f, (∀ g g' s s' hs hs', Injective s →
      IsGluedPoint (orbitPoint g s) (orbitPoint g' s') → pairEval g g' s s' hs hs' f = 0) →
        f ∈ I.radical) (σ : Equiv.Perm (Fin 4)) :
    Algebra.adjoin ℂ (Set.range fun x ↦ π ⟨_, hgen x⟩) = ⊤ ∧
      ∃ φ : Q →ₐ[ℂ] Q, ∀ a a' : S,
        (∀ g g' s s' g₁ g₁' hs hs', IsGluedPoint (orbitPoint g s) (orbitPoint g' s') →
          IsGluedPoint (orbitPoint g₁ s) (orbitPoint g₁' s) →
          (∀ x, fourValue (orbitPoint g₁ s) (orbitPoint g₁' s) x =
            fourValue (orbitPoint g s) (orbitPoint g' s') (fourPerm σ x)) →
          pairEval g₁ g₁' s s hs hs a.1 = pairEval g g' s s' hs hs' a'.1) →
        φ (π a) = π a' := by
  let ev : MvPolynomial FourIndex ℂ →ₐ[ℂ] S := aeval fun x ↦ ⟨_, hgen x⟩
  have hval : ∀ P, (ev P : GluedFunctions) = aeval fourGenerator P := fun P ↦
    DFunLike.congr_fun (f := S.val.comp ev) (g := aeval fourGenerator)
      (algHom_ext fun x ↦ by simp [ev]) P
  have heval : ∀ g g' s s' hs hs' P, pairEval g g' s s' hs hs' (ev P).1 =
      aeval (fourValue (orbitPoint g s) (orbitPoint g' s')) P := fun g g' s s' hs hs' P ↦ by
    rw [hval, ← AlgHom.comp_apply, comp_aeval]
    exact congrArg (fun v ↦ aeval v P) (funext (pairEval_fourGenerator g g' s s' hs hs'))
  have hkill : ∀ g g' s s' hs hs', IsGluedPoint (orbitPoint g s) (orbitPoint g' s') →
      ∀ a ∈ I.radical, pairEval g g' s s' hs hs' a = 0 := fun g g' s s' hs hs' h a ⟨k, hk⟩ ↦
    eq_zero_of_pow_eq_zero ((map_pow _ a k).symm.trans (hI g g' s s' hs hs' h _ hk))
  have hzero : ∀ a a' : S, π a = π a' → ∀ g g' s s' hs hs',
      IsGluedPoint (orbitPoint g s) (orbitPoint g' s') →
        pairEval g g' s s' hs hs' a.1 = pairEval g g' s s' hs hs' a'.1 :=
    fun a a' h g g' s s' hs hs' hg ↦ sub_eq_zero.1 <| by
      rw [← map_sub]
      exact hkill g g' s s' hs hs' hg _ ((hπ.2 (a - a')).1 (by rw [map_sub, h, sub_self]))
  have hrep : ∀ a : S, ∃ P, π (ev P) = π a := fun a ↦ by
    obtain ⟨P, hP⟩ := hspan a.1 a.2
    refine ⟨P, sub_eq_zero.1 ?_⟩
    rw [← map_sub, hπ.2]
    rwa [Subalgebra.coe_sub, hval]
  have hsurj : Surjective (π.comp ev) := fun w ↦ by
    obtain ⟨a, rfl⟩ := hπ.1 w
    exact hrep a
  have hperm : ∀ P (a' : S), (∀ g g' s s' g₁ g₁' hs hs',
      IsGluedPoint (orbitPoint g s) (orbitPoint g' s') →
      IsGluedPoint (orbitPoint g₁ s) (orbitPoint g₁' s) →
      (∀ x, fourValue (orbitPoint g₁ s) (orbitPoint g₁' s) x =
        fourValue (orbitPoint g s) (orbitPoint g' s') (fourPerm σ x)) →
      pairEval g₁ g₁' s s hs hs (ev P).1 = pairEval g g' s s' hs hs' a'.1) →
      π (ev (rename (fourPerm σ) P)) = π a' := fun P a' h ↦ sub_eq_zero.1 <| by
    rw [← map_sub, hπ.2]
    refine hdense _ fun g g' s s' hs hs' hinj hg ↦ ?_
    obtain ⟨F, D, d, hD, hM, hT, hP⟩ := exists_frames_of_glued hinj hg
    obtain ⟨pM, pT, pP⟩ := frames_perm (s := s) F hD σ
    have hg₁ := isGluedPoint_frames (s := s) (F ∘ σ) hD
    have hv : ∀ x, fourValue (orbitPoint ![F (σ 0), F (σ 1), D] s)
        (orbitPoint ![1, F (σ 2), F (σ 3)] s) x =
          fourValue (orbitPoint g s) (orbitPoint g' s') (fourPerm σ x) := by
      rintro (⟨b, i, j⟩ | ⟨_ | _, u⟩) <;>
        simp only [fourValue, fourPerm, Sum.map_inl, Sum.map_inr]
      exacts [(pM b i j).trans (by rw [hM]), (pT u).trans (by rw [hT]), (pP u).trans (by rw [hP])]
    rw [Subalgebra.coe_sub, map_sub, sub_eq_zero, ← h g g' s s' _ _ hs hs' hg hg₁ hv, heval,
      heval, aeval_rename]
    exact congrArg (fun v ↦ aeval v P) (funext fun x ↦ (hv x).symm)
  have hker : ∀ P, π (ev P) = 0 → π (ev (rename (fourPerm σ) P)) = 0 := fun P hP ↦ by
    refine (hperm P 0 fun g g' s s' g₁ g₁' hs hs' _ hg₁ _ ↦ ?_).trans (map_zero π)
    rw [hzero _ _ (hP.trans (map_zero π).symm) g₁ g₁' s s hs hs hg₁]
    simp
  let q := π.comp (ev.comp (rename (fourPerm σ)))
  let φ : Q →ₐ[ℂ] Q := (Ideal.Quotient.liftₐ (RingHom.ker (π.comp ev)) q fun P hP ↦ hker P hP).comp
    (Ideal.quotientKerAlgEquivOfSurjective hsurj).symm.toAlgHom
  have hφ : ∀ P, φ (π (ev P)) = q P := fun P ↦ by
    have : (Ideal.quotientKerAlgEquivOfSurjective hsurj).symm (π (ev P)) = Ideal.Quotient.mk _ P :=
      (Ideal.quotientKerAlgEquivOfSurjective hsurj).injective
        (((Ideal.quotientKerAlgEquivOfSurjective hsurj).apply_symm_apply _).trans rfl)
    simp only [φ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, this]
    rfl
  refine ⟨?_, φ, fun a a' h ↦ ?_⟩
  · rw [Algebra.adjoin_range_eq_range_aeval]
    refine eq_top_iff.2 fun w _ ↦ ?_
    obtain ⟨P, rfl⟩ := hsurj w
    exact ⟨P, DFunLike.congr_fun (f := aeval fun x ↦ π ⟨_, hgen x⟩) (g := π.comp ev)
      (algHom_ext fun x ↦ by simp [ev]) P⟩
  · obtain ⟨P, hP⟩ := hrep a
    rw [← hP, hφ]
    refine hperm P a' fun g g' s s' g₁ g₁' hs hs' hg hg₁ hv ↦ ?_
    rw [hzero _ _ hP g₁ g₁' s s hs hs hg₁]
    exact h g g' s s' g₁ g₁' hs hs' hg hg₁ hv

end GarsideBaxter.MooreTachikawa.SlThree
