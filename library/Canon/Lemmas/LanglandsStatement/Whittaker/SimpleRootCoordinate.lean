import Canon.LanglandsStatement.ExtensionCharacter
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelRetraction
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.CorootUnique
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.ClassicalLanglands.SquareRoot.RhoPositive

/-!
# The coordinates of the simple roots on a Borel subgroup

Write a point of the Borel subgroup `B = T N` as `t n`.  If `u` is a function on `N` of weight `α`
with `u (n n') = u (n) + u (n')`, the function `α (t) u (n)` is a crossed homomorphism for the
character `α (t)`.  In the grading of the functions on `N` by the height, twice over, the degree
of a simple root is the least positive one, so every function of that weight is such a `u`.

## Main results

* `HopfAlgebra.BorelTorus.exists_crossedHom_of_primitive`: the crossed homomorphism.
* `LanglandsStatement.exists_isSimpleRootCoordinate`: the coordinates of a simple root.
* `LanglandsStatement.finsum_positiveCoroots_eq_two`: `⟨α, 2ρ̌⟩ = 2` at a simple root.
-/

noncomputable section

universe u

open Coalgebra TensorProduct PositiveGradedBialgebra

namespace HopfAlgebra.BorelTorus

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [DecidableEq X]
  (P : BorelTorus k H X) [P.borel.IsHopfIdeal k] [P.radical.IsHopfIdeal k]

/-- A function of weight `α` on the radical that is a homomorphism to the additive group gives a
crossed homomorphism on the Borel subgroup for the character `α`. -/
theorem exists_crossedHom_of_primitive (hinj : Function.Injective P.productHom) {deg : X →+ ℤ}
    (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)
    {α : X} {u : H ⧸ P.radical}
    (hu : u ∈ (CharacterAction.conjugation P.isNormalised_radical).grading α)
    (hprim : comul (R := k) u = 1 ⊗ₜ[k] u + u ⊗ₜ[k] 1) :
    ∃ ξ a : H ⧸ P.borel,
      comul (R := k) ξ = ξ ⊗ₜ[k] ξ ∧
      Ideal.Quotient.liftₐ P.borel (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
        P.borel_le_ker_torus ξ = AddMonoidAlgebra.single α 1 ∧
      comul (R := k) a = ξ ⊗ₜ[k] a + a ⊗ₜ[k] 1 ∧
      Ideal.Quotient.liftₐ P.borel (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
        P.borel_le_ker_torus a = 0 ∧
      (∀ b : H, Ideal.Quotient.mk P.borel b = a → Ideal.Quotient.mk P.radical b = u) ∧
      ∃ r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel,
        (∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) ∧ ξ = r (AddMonoidAlgebra.single α 1) := by
  obtain ⟨r, hr'⟩ := P.exists_torusRetraction hinj hA
  let rA : AddMonoidAlgebra k X →ₐ[k] H ⧸ P.borel := r
  have hr : ∀ f, P.productHom (rA f) = f ⊗ₜ[k] 1 := hr'
  obtain ⟨n₀, hn₀⟩ := P.exists_subgroupPoints_mul_eq hinj hr (universalPoint k (H ⧸ P.borel))
  let ρ : H ⧸ P.radical →ₐ[k] H ⧸ P.borel := pointHom n₀
  let ξ : H ⧸ P.borel := rA (AddMonoidAlgebra.single α 1)
  let a : H ⧸ P.borel := ξ * ρ u
  have hval : ∀ {R : Type u} [CommRing R] [Algebra k R] {g : Points k (H ⧸ P.borel) R}
      {t : Multiplicative X →* R} {n : Points k (H ⧸ P.radical) R},
      subgroupPoints P.borel g = HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X) t *
        subgroupPoints P.radical n →
      pointHom g ξ = t (Multiplicative.ofAdd α) ∧
        pointHom g a = t (Multiplicative.ofAdd α) * pointHom n u := by
    intro R _ _ g t n hg
    have hξ : pointHom g ξ = t (Multiplicative.ofAdd α) :=
      (P.pointHom_eq_lift hr hg (AddMonoidAlgebra.single α 1)).trans (by simp)
    refine ⟨hξ, ?_⟩
    have ht : (((pointHom g).comp rA :
        AddMonoidAlgebra k X →* R).comp (AddMonoidAlgebra.of k X)) = t :=
      MonoidHom.ext fun x => (P.pointHom_eq_lift hr hg _).trans (AddMonoidAlgebra.lift_of ..)
    have e := congrArg (pointsMap k H (pointHom g)) hn₀
    rw [map_mul, pointsMap_torusPoint, pointsMap_subgroupPoints, pointsMap_subgroupPoints] at e
    have hu' : pointsMap k (H ⧸ P.borel) (pointHom g) (universalPoint k (H ⧸ P.borel)) = g :=
      Units.ext (WithConv.ext (AlgHom.ext fun _ => rfl))
    have ht' : ((pointHom g : H ⧸ P.borel →* R)).comp
        (((pointHom (universalPoint k (H ⧸ P.borel))).comp
          rA :
            AddMonoidAlgebra k X →* H ⧸ P.borel).comp (AddMonoidAlgebra.of k X)) = t := by
      rw [← ht]; rfl
    rw [hu', ht', hg, mul_left_cancel_iff] at e
    have hn : pointHom g (ρ u) = pointHom n u := by
      rw [subgroupPoints_injective _ e]; rfl
    rw [show a = ξ * ρ u from rfl, map_mul, hξ, hn]
  have hlift : ∀ f : H ⧸ P.borel,
      Ideal.Quotient.liftₐ P.borel (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
        P.borel_le_ker_torus f = pointHom (Points.ofAlgHom k (H ⧸ P.borel)
          (Ideal.Quotient.liftₐ P.borel (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
            P.borel_le_ker_torus)) f := fun f => rfl
  have hT : subgroupPoints P.borel (Points.ofAlgHom k (H ⧸ P.borel)
      (Ideal.Quotient.liftₐ P.borel (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
        P.borel_le_ker_torus)) = HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
          (AddMonoidAlgebra.of k X) *
        subgroupPoints P.radical (1 : Points k (H ⧸ P.radical) (AddMonoidAlgebra k X)) := by
    rw [map_one, mul_one]
    refine Units.ext (WithConv.ext (AlgHom.ext fun b => ?_))
    change (P.torus : H →ₐ[k] AddMonoidAlgebra k X) b =
      AddMonoidAlgebra.lift k (AddMonoidAlgebra k X) X (AddMonoidAlgebra.of k X)
        ((P.torus : H →ₐ[k] AddMonoidAlgebra k X) b)
    have hid : AddMonoidAlgebra.lift k (AddMonoidAlgebra k X) X (AddMonoidAlgebra.of k X) =
        AlgHom.id k _ := algHom_ext_single fun x => by simp
    exact (DFunLike.congr_fun hid _).symm
  have hcounit : pointHom (1 : Points k (H ⧸ P.radical) (AddMonoidAlgebra k X)) u = 0 := by
    have h := pointHom_mul (1 : Points k (H ⧸ P.radical) (AddMonoidAlgebra k X)) 1 u
    rw [mul_one, hprim, map_add, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul,
      map_one, one_mul, mul_one] at h
    exact left_eq_add.mp h
  refine ⟨ξ, a, ?_, ?_, ?_, ?_, fun b hb => ?_, r, hr', rfl⟩
  · exact (CoalgHomClass.map_comp_comul_apply r _).symm.trans (by simp [ξ, rA])
  · rw [hlift, (hval hT).1]; simp
  · let g₁ : Points k (H ⧸ P.borel) ((H ⧸ P.borel) ⊗[k] (H ⧸ P.borel)) :=
      Points.ofAlgHom k _ Algebra.TensorProduct.includeLeft
    let g₂ : Points k (H ⧸ P.borel) ((H ⧸ P.borel) ⊗[k] (H ⧸ P.borel)) :=
      Points.ofAlgHom k _ Algebra.TensorProduct.includeRight
    obtain ⟨n₁, h₁⟩ := P.exists_subgroupPoints_mul_eq hinj hr g₁
    obtain ⟨n₂, h₂⟩ := P.exists_subgroupPoints_mul_eq hinj hr g₂
    set t₁ := (((pointHom g₁).comp rA :
      AddMonoidAlgebra k X →* (H ⧸ P.borel) ⊗[k] (H ⧸ P.borel)).comp (AddMonoidAlgebra.of k X))
    set t₂ := (((pointHom g₂).comp rA :
      AddMonoidAlgebra k X →* (H ⧸ P.borel) ⊗[k] (H ⧸ P.borel)).comp (AddMonoidAlgebra.of k X))
    let t₃ := t₂.comp invMonoidHom
    let m := (CharacterAction.conjugation P.isNormalised_radical).act t₃ n₁
    have ht₃ : t₂ * t₃ = 1 := MonoidHom.ext fun y => by
      change t₂ y * t₂ y⁻¹ = 1
      rw [← map_mul, mul_inv_cancel, map_one]
    have hinv : HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X) t₃ =
        (HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X) t₂)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by rw [← torusPoint_mul, ht₃, torusPoint_one])
    have h12 : subgroupPoints P.borel (g₁ * g₂) =
        HopfAlgebra.torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k X) (t₁ * t₂) *
          subgroupPoints P.radical (m * n₂) := by
      rw [map_mul, h₁, h₂, map_mul,
        CharacterAction.subgroupPoints_act P.isNormalised_radical t₃ n₁, hinv, torusPoint_mul]
      group
    have e := (hval h12).2
    rw [pointHom_mul, pointHom_mul, hprim, map_add, Algebra.TensorProduct.lift_tmul,
      Algebra.TensorProduct.lift_tmul, map_one, map_one, one_mul, mul_one,
      CharacterAction.pointHom_act_apply, (CharacterAction.mem_grading _).mp hu,
      AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)] at e
    have hid : Algebra.TensorProduct.lift (pointHom g₁) (pointHom g₂)
        (fun _ _ => Commute.all _ _) = AlgHom.id k _ :=
      Algebra.TensorProduct.ext (AlgHom.ext fun y => by
          simp [g₁, pointHom, Points.ofAlgHom, pointsMap, universalPoint])
        (AlgHom.ext fun y => by simp [g₂, pointHom, Points.ofAlgHom, pointsMap, universalPoint])
    rw [hid, AlgHom.id_apply] at e
    have l1 : ∀ y, pointHom g₁ y = y ⊗ₜ[k] (1 : H ⧸ P.borel) := fun y => by
      simp [g₁, pointHom, Points.ofAlgHom, pointsMap, universalPoint]
    have l2 : ∀ y, pointHom g₂ y = (1 : H ⧸ P.borel) ⊗ₜ[k] y := fun y => by
      simp [g₂, pointHom, Points.ofAlgHom, pointsMap, universalPoint]
    have hc : t₂ (Multiplicative.ofAdd α) * t₃ (Multiplicative.ofAdd α) = 1 :=
      DFunLike.congr_fun ht₃ (Multiplicative.ofAdd α)
    rw [e, MonoidHom.mul_apply]
    calc _ = t₁ (Multiplicative.ofAdd α) * (t₂ (Multiplicative.ofAdd α) * pointHom n₂ u) +
          (t₁ (Multiplicative.ofAdd α) * pointHom n₁ u) *
            (t₂ (Multiplicative.ofAdd α) * t₃ (Multiplicative.ofAdd α)) := by ring
      _ = _ := by
        rw [hc, mul_one, ← (hval h₁).2, ← (hval h₂).2, ← (hval h₁).1, l1, l2, l1,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  · rw [hlift, (hval hT).2, hcounit, mul_zero]
  · let N : Points k (H ⧸ P.radical) (H ⧸ P.radical) := universalPoint k _
    obtain ⟨g, hg⟩ := exists_subgroupPoints_eq P.borel (g := subgroupPoints P.radical N)
      fun c hc => subgroupPoints_vanish P.radical N (P.isUnipotentRadical.1.1 hc)
    have e := (hval (g := g) (t := 1) (n := N) (by rw [torusPoint_one, one_mul, hg])).2
    rw [MonoidHom.one_apply, one_mul] at e
    have eb := congrArg (fun p : Points k H (H ⧸ P.radical) => pointHom p b) hg
    simp only [pointHom, subgroupPoints_apply] at eb
    rw [← hb] at e
    exact eb.symm.trans e

end HopfAlgebra.BorelTorus

namespace LanglandsStatement

open HopfAlgebra

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (P : Pinning k H X)

/-- A simple root of a pinning has its character and its additive coordinate, the character
coming from a retraction of the functions to those of the torus. -/
theorem exists_isSimpleRootCoordinate (hH : IsReductive k H) {α : X}
    (hα : α ∈ P.simpleRoots) :
    ∃ ξ a, IsSimpleRootCoordinate P α ξ a ∧
      ∃ r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel,
        (∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) ∧ ξ = r (AddMonoidAlgebra.single α 1) := by
  classical
  have : P.borel.IsHopfIdeal k := P.isBorel.prop.1.1
  have : P.radical.IsHopfIdeal k := P.isUnipotentRadical.1.2.1.1
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hH hξ
  obtain ⟨b, hb⟩ := F.exists_base_borel_eq
  let deg : X →+ ℤ := (R.toLinearMap.flip (∑ᶠ (i) (_ : b.IsPos i), R.coroot i)).toAddMonoidHom
  have hdeg : ∀ i, deg (R.root i) = 2 * b.height i := fun i => b.toLinearMap_root_sum_posCoroot i
  let T := CharacterAction.conjugation P.isNormalised_radical
  have hA : IsPositiveGrading deg T.grading :=
    P.isPositiveGrading_radical fun x hx => P.degreeDerivations_eq_bot F hb fun i hi e => by
      subst e
      have hpos : 0 < b.height i := hi
      rw [hdeg] at hx
      omega
  obtain ⟨I, ⟨G⟩⟩ := exists_generators (k := k) T.grading
  have hlow : ∀ x, x ≠ 0 → deg x < 2 → T.grading x = ⊥ := by
    intro x hx hd
    have key := G.induction hA (fun y => if y = 0 ∨ 2 ≤ deg y then ⊤ else ⊥) (by simp)
      (fun i => by
        obtain ⟨ξ, hξ, h1, -⟩ := G.exists_derivation_form hA i
        obtain ⟨j, hj, hji⟩ : ∃ j, b.IsPos j ∧ R.root j = G.degree i := by
          by_contra hno
          push Not at hno
          rw [P.degreeDerivations_eq_bot F hb hno, Submodule.mem_bot] at hξ
          rw [hξ, map_zero, LinearMap.zero_apply] at h1
          exact zero_ne_one h1
        have hpos : 0 < b.height j := hj
        have := hdeg j
        rw [if_pos (Or.inr (by rw [← hji]; omega))]
        exact Submodule.mem_top)
      (fun y z p hp q hq => by
        by_cases hy : y = 0 ∨ 2 ≤ deg y
        · by_cases hz : z = 0 ∨ 2 ≤ deg z
          · rw [if_pos]
            · exact Submodule.mem_top
            rcases hy with rfl | hy
            · simpa using hz
            rcases hz with rfl | hz
            · simpa using Or.inr hy
            right; rw [map_add]; omega
          · rw [if_neg hz, Submodule.mem_bot] at hq
            rw [hq, mul_zero]; exact zero_mem _
        · rw [if_neg hy, Submodule.mem_bot] at hp
          rw [hp, zero_mul]; exact zero_mem _) x
    rw [if_neg fun h => h.elim hx fun h => absurd hd (not_lt.mpr h)] at key
    exact le_bot_iff.mp key
  obtain ⟨i, hi, rfl⟩ := F.simpleRoots_eq hb ▸ hα
  have hipos : b.IsPos i := RootPairing.Base.isPos_of_mem_support hi
  have hdα : deg (R.root i) = 2 := by rw [hdeg, b.height_one_of_mem_support hi, mul_one]
  have hred : reducedTensorSpan T.grading (R.root i) = ⊥ := by
    refine Submodule.span_eq_bot.mpr ?_
    rintro _ ⟨y, z, hyz, hy, hz, p, hp, q, hq, rfl⟩
    have hsum : deg y + deg z = 2 := by rw [← map_add, hyz, hdα]
    by_cases hyd : deg y < 2
    · rw [hlow y hy hyd, Submodule.mem_bot] at hp
      rw [hp, TensorProduct.zero_tmul]
    · rw [hlow z hz (by omega), Submodule.mem_bot] at hq
      rw [hq, TensorProduct.tmul_zero]
  obtain ⟨η, hη⟩ : P.rootVector (R.root i) ∈ LinearMap.range P.radicalTangent := by
    rw [P.range_radicalTangent F hb]
    by_cases h0 : P.rootVector (R.root i) = 0
    · rw [h0]; exact zero_mem _
    rcases F.eigen_cases h0 (P.mem_weightSpace_iff_forall_lie.1 (P.rootVector_mem _)) with
      ⟨h, -⟩ | ⟨j, hj, hmem⟩
    · exact absurd h (R.ne_zero i)
    rw [R.root.injective hj] at hmem
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr (F.rootVec_mem_rootSpan hipos) hmem
  have hηd : η ∈ degreeDerivations T.grading (R.root i) :=
    (P.mem_degreeDerivations_radical_iff _ η).2 (hη ▸ P.rootVector_mem _)
  have hη0 : η ≠ 0 := fun h =>
    (P.rootVector_ne_zero_iff _).2 hα (by rw [← hη, h, map_zero])
  obtain ⟨h, hh, hh0⟩ : ∃ h ∈ T.grading (R.root i),
      PointDerivation.toForm k (H ⧸ P.radical) η h ≠ 0 := by
    by_contra hno
    push Not at hno
    refine hη0 (PointDerivation.ext fun a => ?_)
    rw [map_zero, LinearMap.zero_apply]
    induction a using DirectSum.Decomposition.inductionOn T.grading with
    | zero => rw [map_zero]
    | add p q hp hq => rw [map_add, hp, hq, add_zero]
    | @homogeneous y a =>
      by_cases hy : y = R.root i
      · subst hy; exact hno a a.2
      · exact hηd y hy a a.2
  have hu := Submodule.smul_mem _ (PointDerivation.toForm k (H ⧸ P.radical) η h)⁻¹ hh
  have hprim := hA.comul_sub_mem (R.ne_zero i) hu
  rw [hred, Submodule.mem_bot, sub_eq_zero] at hprim
  obtain ⟨ξ, a, h₁, h₂, h₃, h₄, h₅, hr⟩ := P.exists_crossedHom_of_primitive
    (P.productHom_injective (P.injective_torus_radical hH)) hA hu hprim
  refine ⟨ξ, a, ⟨h₁, h₂, h₃, h₄, fun c hc => ?_⟩, hr⟩
  rw [← hη, P.toForm_radicalTangent, h₅ c hc, map_smul, smul_eq_mul, inv_mul_cancel₀ hh0]

/-- The sum of the positive coroots takes the value `2` at a simple root. -/
theorem finsum_positiveCoroots_eq_two (hH : IsReductive k H) {α : X}
    (hα : α ∈ P.simpleRoots) : ∑ᶠ l ∈ P.positiveCoroots, l α = 2 := by
  classical
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hH hξ
  obtain ⟨b, hb⟩ := F.exists_base_borel_eq
  let l : ι → X →+ ℤ := fun i => (R.toLinearMap.flip (R.coroot i)).toAddMonoidHom
  have hl : Function.Injective l := fun i j h => R.coroot.injective <|
    (LinearMap.IsPerfPair.bijective_right R.toLinearMap).1 <| LinearMap.ext fun x =>
      DFunLike.congr_fun h x
  have hset : P.positiveCoroots = l '' {i | b.IsPos i} := by
    ext m
    constructor
    · rintro ⟨β, hβ, hm⟩
      obtain ⟨i, hi, rfl⟩ := F.positiveRoots_eq hb ▸ hβ
      exact ⟨i, hi, BorelTorus.IsCoroot.unique _ ((F.hasBasedRootDatum hb).isCoroot i) hm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨R.root i, F.positiveRoots_eq hb ▸ Set.mem_image_of_mem _ hi,
        (F.hasBasedRootDatum hb).isCoroot i⟩
  obtain ⟨i, hi, rfl⟩ := F.simpleRoots_eq hb ▸ hα
  rw [hset, finsum_mem_image hl.injOn]
  have h2 := b.toLinearMap_simpleRoot_sum_posCoroot hi
  change R.toLinearMap (R.root i) (∑ᶠ (j) (_ : j ∈ {j | b.IsPos j}), R.coroot j) = 2 at h2
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)] at h2 ⊢
  rwa [map_sum] at h2

end LanglandsStatement
