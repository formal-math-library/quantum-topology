import Canon.FoamCategories.Webster.Decategorification
import Canon.Lemmas.FloerLinks.Webster.ClassEulerComplex

/-!
# Euler characteristics of objects of `𝒱^λ`

The Euler characteristic `eulerCoeff` of an object is invariant under isomorphisms, is computed
by the dimensions of the graded pieces of the terms of a complex that represents it, is the list
of coefficients of a Laurent series, and adds up on exact triangles.
-/

universe u v

open CategoryTheory

namespace FloerLinks.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

/-- The space of the degree `j` part of `e(s) M` has finite dimension. -/
instance finite_pieceSubspace (s : StendhalTriple ls ν) (j : ℤ) (M : Mod C Q D ls ν) :
    Module.Finite k ((piece C Q D ls s j).obj M) := by
  have : Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) M.obj) := M.property
  have : Module.Finite k ((toVector C Q D ls).obj M) :=
    Module.Finite.of_surjective
      ({ toFun := fun x : RestrictScalars k (TensorProductAlgebra Q ls ν) M.obj =>
          ((show M.obj.carrier from x) : (toVector C Q D ls).obj M)
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } :
        RestrictScalars k (TensorProductAlgebra Q ls ν) M.obj →ₗ[k] (toVector C Q D ls).obj M)
      fun x => ⟨x, rfl⟩
  exact inferInstanceAs (Module.Finite k (pieceSubspace C Q D ls s j M))

/-- A piece of a module whose part of that degree is zero is zero. -/
theorem subsingleton_piece_of_deg (s : StendhalTriple ls ν) (j : ℤ) (M : Mod C Q D ls ν)
    (h : M.obj.deg j = ⊥) : Subsingleton ((piece C Q D ls s j).obj M) :=
  ⟨fun x y => Subtype.ext (((AddSubgroup.eq_bot_iff_forall _).1 h _ x.2.1).trans
    ((AddSubgroup.eq_bot_iff_forall _).1 h _ y.2.1).symm)⟩

/-- For a complex in `C↑` only finitely many terms meet a given internal degree. -/
theorem finite_deg_ne_bot [NeZero D] (K : Cplx C Q D ls ν) (j : ℤ) :
    {i | (K.obj.X i).obj.deg j ≠ ⊥}.Finite := by
  obtain ⟨M, N, h⟩ := K.property
  refine (Set.finite_Icc (-|M - j|) N).subset fun i hi => ?_
  have hi' : ¬(N ≤ i ∨ D * i + j ≤ M) := fun hh => hi (h i j hh)
  push Not at hi'
  refine ⟨?_, hi'.1.le⟩
  by_contra hlt
  push Not at hlt
  have hD : (1 : ℤ) ≤ D := by exact_mod_cast NeZero.one_le
  nlinarith [le_abs_self (M - j), neg_abs_le (M - j), abs_nonneg (M - j)]

/-- The Euler characteristic of the image of a complex is computed by the dimensions of the
pieces of its terms. -/
theorem eulerCoeff_Q_obj [NeZero D] (s : StendhalTriple ls ν) (K : Cplx C Q D ls ν) (j : ℤ) :
    eulerCoeff C Q D ls s ((scaledQuasiIso C Q D ls ν).Q.obj K) j =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) *
        (Module.finrank k ((piece C Q D ls s j).obj (K.obj.X i)) : ℤ) := by
  have : ∀ i, Module.Finite k ((((piece C Q D ls s j).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K.obj).X i) := fun i =>
    finite_pieceSubspace s j (K.obj.X i)
  exact finsum_finrank_homology
    (((piece C Q D ls s j).mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj)
    ((finite_deg_ne_bot K j).subset fun i hi hb => hi (subsingleton_piece_of_deg s j _ hb))

/-- The Euler characteristic only depends on the isomorphism class. -/
theorem eulerCoeff_congr (s : StendhalTriple ls ν) {X Y : ScaledDerivedCategory C Q D ls ν}
    (e : X ≅ Y) (j : ℤ) : eulerCoeff C Q D ls s X j = eulerCoeff C Q D ls s Y j :=
  finsum_congr fun i => by rw [((cohomology C Q D ls s i j).mapIso e).toLinearEquiv.finrank_eq]

/-- In low internal degrees the Euler characteristic vanishes. -/
theorem exists_eulerCoeff_eq_zero [NeZero D] (s : StendhalTriple ls ν)
    (X : ScaledDerivedCategory C Q D ls ν) :
    ∃ B : ℤ, ∀ j ≤ B, eulerCoeff C Q D ls s X j = 0 := by
  obtain ⟨K, rfl⟩ := (Localization.Construction.objEquiv (scaledQuasiIso C Q D ls ν)).surjective X
  obtain ⟨M, N, h⟩ := K.property
  refine ⟨M - D * N, fun j hj => (eulerCoeff_Q_obj s K j).trans
    (finsum_eq_zero_of_forall_eq_zero fun i => ?_)⟩
  have hb : (K.obj.X i).obj.deg j = ⊥ := h i j <| by
    rcases le_or_gt N i with hi | hi
    · exact Or.inl hi
    · exact Or.inr (by nlinarith [Int.mul_le_mul_of_nonneg_left hi.le (Int.natCast_nonneg D)])
  have := subsingleton_piece_of_deg s j _ hb
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

open scoped Classical in
/-- The Laurent series of the Euler characteristics of an object. -/
noncomputable def eulerSeries [NeZero D] (s : StendhalTriple ls ν)
    (X : ScaledDerivedCategory C Q D ls ν) : QSeries :=
  (⟨fun j => eulerCoeff C Q D ls s X j, by
    obtain ⟨B, hB⟩ := exists_eulerCoeff_eq_zero s X
    exact (BddBelow.isWF ⟨B, fun j hj => le_of_not_gt fun hlt =>
      Function.mem_support.1 hj (hB j hlt.le)⟩).isPWO⟩ : LaurentSeries ℤ)

/-- Its coefficients are the Euler characteristics. -/
theorem coeff_eulerSeries [NeZero D] (s : StendhalTriple ls ν)
    (X : ScaledDerivedCategory C Q D ls ν) (j : ℤ) :
    QSeries.coeff (eulerSeries s X) j = eulerCoeff C Q D ls s X j := rfl

/-- The Euler characteristic of a cone is that of the target less that of the source. -/
theorem eulerCoeff_cone [NeZero D] (s : StendhalTriple ls ν) {K L : Cplx C Q D ls ν} (f : K ⟶ L)
    (j : ℤ) :
    eulerCoeff C Q D ls s ((scaledQuasiIso C Q D ls ν).Q.obj K) j +
        eulerCoeff C Q D ls s ((scaledQuasiIso C Q D ls ν).Q.obj (cone C Q D f)) j =
      eulerCoeff C Q D ls s ((scaledQuasiIso C Q D ls ν).Q.obj L) j := by
  rw [eulerCoeff_Q_obj, eulerCoeff_Q_obj, eulerCoeff_Q_obj]
  let d : Cplx C Q D ls ν → ℤ → ℤ := fun K i =>
    (i.negOnePow : ℤ) * (Module.finrank k ((piece C Q D ls s j).obj (K.obj.X i)) : ℤ)
  have hfin : ∀ K : Cplx C Q D ls ν, (Function.support (d K)).Finite := fun K =>
    (finite_deg_ne_bot K j).subset fun i hi hb => hi (by
      have := subsingleton_piece_of_deg s j _ hb
      show _ * _ = (0 : ℤ)
      rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero])
  have hK : (Function.support fun i => d K (i + 1)).Finite :=
    (hfin K).preimage (add_left_injective (1 : ℤ)).injOn
  have hd : ∀ i, d (cone C Q D f) i + d K (i + 1) = d L i := fun i => by
    have h := finrank_map_mappingCone (piece C Q D ls s j) f.hom i
    show (i.negOnePow : ℤ) * (Module.finrank k ((piece C Q D ls s j).obj
      ((CochainComplex.mappingCone f.hom).X i)) : ℤ) + _ = _
    rw [h]
    simp only [d, Int.negOnePow_succ, Units.val_neg]
    push_cast
    ring
  show (∑ᶠ i, d K i) + ∑ᶠ i, d (cone C Q D f) i = ∑ᶠ i, d L i
  have hshift : (∑ᶠ i, d K (i + 1)) = ∑ᶠ i, d K i := finsum_comp_equiv (Equiv.addRight (1 : ℤ))
  rw [← hshift, add_comm, ← finsum_add_distrib (hfin _) hK]
  exact finsum_congr hd

/-- The Euler characteristic adds up on exact triangles. -/
theorem eulerCoeff_of_isExactTriangle [NeZero D] {X Y Z : Cat C Q D ls} {a : X ⟶ Y} {b : Y ⟶ Z}
    {c : Z ⟶ (shiftAll C Q D ls 0 1).obj X} (h : IsExactTriangle C Q D a b c)
    (s : StendhalTriple ls ν) (j : ℤ) :
    eulerCoeff C Q D ls s (Y ν) j =
      eulerCoeff C Q D ls s (X ν) j + eulerCoeff C Q D ls s (Z ν) j := by
  obtain ⟨K, L, f, eX, eY, eZ, -⟩ := h
  rw [eulerCoeff_congr s (Pi.isoApp eX ν), eulerCoeff_congr s (Pi.isoApp eY ν),
    eulerCoeff_congr s (Pi.isoApp eZ ν), eulerCoeff_cone]

end FloerLinks.Webster
