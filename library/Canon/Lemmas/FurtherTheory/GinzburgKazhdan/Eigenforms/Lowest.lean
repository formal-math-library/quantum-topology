/-
The vector of lowest weight of an irreducible representation and its dual linear form.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Characters.DominantSystem
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Eigenforms.Weights
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Weights.Lowest

/-!
# The lowest weight for a principal triple

Let `(h, e, f)` be a principal triple with `h` in the Lie algebra of a torus.  An irreducible
representation has, up to multiples, one vector of lowest weight.  The elements of negative degree
kill it, and the dual linear form vanishes on the images of the elements of positive degree.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.IsLowestForm φ y m x ψ`: the vector and the linear form.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_isLowestForm`: they exist.
-/

noncomputable section

open CategoryTheory HopfAlgebra LieAlgebra Module RootPairing

universe u

namespace FurtherTheory.GinzburgKazhdan

open KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k H X : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {ι Y : Type*} [AddCommGroup Y] {R : RootDatum ι X Y} {F : RootDecomposition φ R}
  {b : R.Base} {y : PointDerivation k (AddMonoidAlgebra k X)} {e : PointDerivation k H}

omit [IsAlgClosed k] [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- The value at the neutral element of a sum of simple roots. -/
theorem exists_characterDifferential_eq (hF : IsPrincipalFrame F b y e) {q : X}
    (hq : q ∈ b.flip.corootCone) : ∃ n : ℕ, characterDifferential q y = (2 * n : k) := by
  change ∃ n : ℕ, differentialHom k X q y = 2 * n
  induction hq using AddSubmonoid.closure_induction with
  | mem q hq =>
    obtain ⟨i, hi, rfl⟩ := hq
    exact ⟨1, (hF.root_eq i hi).trans (by norm_num)⟩
  | zero => exact ⟨0, by simp⟩
  | add q q' _ _ h h' =>
    obtain ⟨n, hn⟩ := h
    obtain ⟨n', hn'⟩ := h'
    exact ⟨n + n', by rw [map_add, LinearMap.add_apply, hn, hn']; push_cast; ring⟩

omit [IsAlgClosed k] [Module.Finite ℤ X] in
/-- An element of degree `n` moves the weights by `2 n` at the neutral element. -/
theorem act_weightFunctional_lieAction_eq_zero {M : FDComod k H} {n : ℤ} {u : PointDerivation k H}
    (hu : u ∈ weightPiece (k := k) (halfNeutral k (PointDerivation.map φ y)) n) {χ χ' : X} {v : M}
    (hv : v ∈ FDComod.weightSpace φ M χ)
    (h : characterDifferential χ' y ≠ characterDifferential χ y + (2 * n : k)) :
    FDComod.act (FDComod.weightFunctional φ χ') M (M.lieAction u v) = 0 := by
  have h1 := act_weightFunctional_lieAction (φ := φ) M χ' y (M.lieAction u v)
  have h2 : M.lieAction (PointDerivation.map φ y) (M.lieAction u v) =
      (characterDifferential χ y + (2 * n : k)) • M.lieAction u v := by
    have h3 := TriangularFrame.lieAction_lie_apply M (PointDerivation.map φ y) u v
    rw [mem_weightPiece_halfNeutral.1 hu, map_smul, LinearMap.smul_apply,
      lieAction_map_of_mem M hv, map_smul, eq_sub_iff_add_eq] at h3
    rw [← h3, add_smul, add_comm]
  rw [h2, map_smul, ← sub_eq_zero, ← sub_smul] at h1
  exact (smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 h.symm)

variable (φ y) in
/-- A vector `x` of lowest weight `m` of a representation, unique up to multiples, and the linear
form `ψ` of this weight with the value one at `x`: the elements of negative degree kill `x`, and
`ψ` vanishes on the images of those of positive degree. -/
structure IsLowestForm {V : FDComod k H} (m : X) (x : V) (ψ : V →ₗ[k] k) : Prop where
  /-- The linear form is one at the vector. -/
  apply_eq_one : ψ x = 1
  /-- The elements of negative degree kill the vector. -/
  lieAction_eq_zero : ∀ u ∈ lowerPart (k := k) (halfNeutral k (PointDerivation.map φ y)) (-1),
    V.lieAction u x = 0
  /-- The linear form vanishes on the images of the elements of positive degree. -/
  apply_lieAction_eq_zero : ∀ u ∈ lowerPart (k := k)
    (halfNeutral k (-PointDerivation.map φ y)) (-1), ∀ v, ψ (V.lieAction u v) = 0
  /-- The linear form has the weight `m`. -/
  apply_lieAction_map : ∀ z v, ψ (V.lieAction (PointDerivation.map φ z) v) =
    characterDifferential m z * ψ v
  /-- The vectors of weight `m` are the multiples of `x`. -/
  weightSpace_le : FDComod.weightSpace φ V m ≤ Submodule.span k {x}

omit [Module.Finite ℤ X] in
/-- **The lowest weight of an irreducible representation.** -/
theorem exists_isLowestForm [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Finite ι]
    [R.IsReduced] (hF : IsPrincipalFrame F b y e) {T : TriangularFrame φ b} {V : FDComod k H}
    [Simple V] {l : X} {v : V} (hv : (T.weightRep V).IsSingular l v) (hv0 : v ≠ 0) :
    ∃ w ∈ b.flip.coweightWeyl, ∃ (m : X) (x : V) (ψ : V →ₗ[k] k), w m = l ∧
      IsLowestForm φ y m x ψ := by
  classical
  have := Fintype.ofFinite ι
  have hρ : (T.weightRep V).IsSimple := TriangularFrame.simple_iff_isSimple.1 ‹Simple V›
  obtain ⟨w, hw, m, x, hm, hx, hx0⟩ := exists_isSingular_opposite hρ hv hv0
  have hρ' := isSimple_opposite hρ
  have hxm : x ∈ FDComod.weightSpace φ V m := by
    have h := hx.mem
    rwa [show (T.weightRep V).opposite.wt (-m) = FDComod.weightSpace φ V (- -m) from rfl,
      neg_neg] at h
  have hle : ∀ χ, FDComod.weightSpace φ V χ ≠ ⊥ →
      ∃ n : ℕ, characterDifferential χ y = characterDifferential m y + (2 * n : k) := fun χ hχ ↦ by
    have h := sub_mem_corootCone_of_wt_ne_bot hρ' hx hx0 (x := -χ) (by
      rwa [show (T.weightRep V).opposite.wt (-χ) = FDComod.weightSpace φ V (- -χ) from rfl,
        neg_neg])
    rw [neg_sub_neg] at h
    obtain ⟨n, hn⟩ := exists_characterDifferential_eq hF h
    refine ⟨n, ?_⟩
    rw [← hn, ← LinearMap.add_apply]
    change differentialHom k X χ y = (differentialHom k X m + differentialHom k X (χ - m)) y
    rw [← map_add, add_sub_cancel]
  have hne : ∀ (N : ℕ) (n : ℤ), n ≤ -1 → ∀ {a b : k}, a = b + (2 * N : k) → a ≠ b + (2 * n : k) :=
    fun N n hn a b h h' ↦ by
      have h1 : ((N : ℤ) : k) = n := by
        rw [Int.cast_natCast]
        exact mul_left_cancel₀ two_ne_zero (add_left_cancel (h.symm.trans h'))
      have h2 := Int.cast_injective h1
      omega
  obtain ⟨η, hη⟩ := Module.Projective.exists_dual_ne_zero k hx0
  refine ⟨w, hw, m, x, (η x)⁻¹ • η ∘ₗ FDComod.act (FDComod.weightFunctional φ m) V, hm, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.comp_apply, FDComod.act_weightFunctional_eq φ V hxm,
      if_pos rfl, smul_eq_mul, inv_mul_cancel₀ hη]
  · intro u hu
    refine weightPart_induction _ (k := k) (p := fun u ↦ V.lieAction u x = 0)
      (fun n hn u hu ↦ ?_) (by simp) (fun u u' h h' ↦ by
        rw [map_add, LinearMap.add_apply, h, h', add_zero]) hu
    rw [← sum_act_weightFunctional (φ := φ) V (V.lieAction u x)]
    refine Finset.sum_eq_zero fun χ hχ ↦ act_weightFunctional_lieAction_eq_zero hu hxm ?_
    obtain ⟨N, hN⟩ := hle χ (by simpa using hχ)
    exact hne _ _ (Set.mem_Iic.1 hn) hN
  · intro u hu v
    have hv : v ∈ ⨆ χ, FDComod.weightSpace φ V χ :=
      FDComod.iSup_weightSpace φ V ▸ Submodule.mem_top
    rw [LinearMap.smul_apply, LinearMap.comp_apply]
    suffices h : FDComod.act (FDComod.weightFunctional φ m) V (V.lieAction u v) = 0 by
      rw [h, map_zero, smul_zero]
    induction hv using Submodule.iSup_induction' with
    | mem χ v hv =>
      refine weightPart_induction _ (k := k) (p := fun u ↦
        FDComod.act (FDComod.weightFunctional φ m) V (V.lieAction u v) = 0) (fun n hn u hu ↦ ?_)
        (by simp) (fun u u' h h' ↦ by
          rw [map_add, LinearMap.add_apply, map_add, h, h', add_zero]) hu
      rw [weightPiece_halfNeutral_neg] at hu
      by_cases hχ : FDComod.weightSpace φ V χ = ⊥
      · have h0 : v = 0 := (Submodule.mem_bot k).1 (hχ ▸ hv)
        rw [h0, map_zero, map_zero]
      obtain ⟨N, hN⟩ := hle χ hχ
      refine act_weightFunctional_lieAction_eq_zero hu hv fun h ↦ hne N n (Set.mem_Iic.1 hn) hN ?_
      rw [h]
      push_cast
      ring
    | zero => simp only [map_zero]
    | add v w _ _ hv hw => rw [map_add, map_add, hv, hw, add_zero]
  · intro z v
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, act_weightFunctional_lieAction,
      map_smul, smul_eq_mul]
    ring
  · intro u hu
    have hu' : u ∈ (T.weightRep V).opposite.wt (-m) := by
      change u ∈ FDComod.weightSpace φ V (- -m)
      rwa [neg_neg]
    rcases Base.WeightRep.lowerSpan_component hx.mem le_rfl
      (hρ'.lowerSpan_eq_top hx hx0 ▸ Submodule.mem_top) hu' with h | ⟨-, h⟩
    · exact h ▸ zero_mem _
    · exact h

end FurtherTheory.GinzburgKazhdan
