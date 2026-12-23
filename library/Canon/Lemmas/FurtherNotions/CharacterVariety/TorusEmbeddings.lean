import Canon.ChainFactorization.HamiltonianReduction
import Canon.Lemmas.ChainFactorization.CharacterVariety.TorusMomentMap
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.DiagonalPoint
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.InvariantMatrix
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.LoopLift
import Canon.Lemmas.FurtherNotions.CharacterVariety.TorusFunctions

/-!
# Central embeddings for a torus

For `GL₁` with trivial braiding the functions on the framed character variety embed into the centre
of the moduli algebra by the map of the quantum Frobenius.  Composed with the exchange of `x` and
`y` this is another central embedding, and both descend to the closed surface.

## Main results

* `FurtherNotions.TorusEmbeddings.exists_centralEmbedding`: the embedding.
* `FurtherNotions.TorusEmbeddings.nontrivial_centralDescents`: their descents are different.
-/

open Coalgebra TensorProduct QuantumGroup QuantumGroup.ReductiveDatum
open ChainFactorization ChainFactorization.ClassicalCharacterVariety FurtherNotions.TorusFunctions

noncomputable section

namespace FurtherNotions.TorusEmbeddings

/-- The characters of `ℤ` that take the value `s (inl n)` at `b n` and `s (inr n)` at the inverse
of `a n`. -/
def torusValue {g : ℕ} (s : Fin g ⊕ Fin g → ℂˣ) : SurfaceLoop g → ℤ → ℂˣ
  | .a n, x => (s (.inr n) ^ x)⁻¹
  | .b n, x => s (.inl n) ^ x
  | .aInv n, x => s (.inr n) ^ x
  | .bInv n, x => (s (.inl n) ^ x)⁻¹

/-- The functionals on the endomorphisms of a line are invariant. -/
theorem coadjointAction_complex {H : Type*} [Ring H] [HopfAlgebra ℂ H]
    (ρ : H →ₐ[ℂ] Module.End ℂ ℂ) (h : H) (ξ : Module.Dual ℂ (Module.End ℂ ℂ)) :
    coadjointAction ρ h ξ = counit (R := ℂ) h • ξ := by
  refine LinearMap.ext fun M => ?_
  have hM : M = M 1 • (1 : Module.End ℂ ℂ) := LinearMap.ext_ring (by simp)
  have h1 : conjMap ρ h 1 = counit (R := ℂ) h • 1 := by
    rw [conjMap_apply ρ _ _ _ (ℛ ℂ h).eq]
    simp only [mul_one, ← map_mul, ← map_sum, HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit]
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  rw [coadjointAction_apply, hM, map_smul, h1]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]

variable {g : ℕ}

/-- The basis of the functions on `GL₁ ^ (2 g)` given by the products of characters. -/
def framedBasis (g : ℕ) :
    Module.Basis (Fin g ⊕ Fin g → ℤ) ℂ (FramedRing (ClassicalFunctions (torus ℤ)) g) :=
  Basis.piTensorProduct fun _ => charBasis ℤ

theorem framedBasis_apply (m : Fin g ⊕ Fin g → ℤ) :
    framedBasis g m = ∏ i, (universalPoint (ClassicalFunctions (torus ℤ)) g i).hom
      (char (m i)) := by
  classical
  rw [framedBasis, Basis.piTensorProduct_apply]
  simp only [universalPoint, AffineGroup.Points.hom_of, PiTensorProduct.singleAlgHom_apply,
    charBasis_apply]
  rw [← PiTensorProduct.tprod_prod]
  congr 1
  funext j
  simp

variable {q : ℂˣ}

/-- The values of the maps of `2 g` loops at a diagonal point. -/
theorem apply_coef_torusChar {P : moduliAlgebra (flatDatum q) g →ₐ[ℂ] ℂ}
    {u : SurfaceLoop g → ℤ → ℂˣ} (hq : (torus ℤ).IsFrobeniusOrder q)
    (hP : ∀ (l : SurfaceLoop g) (V : FreeLusztigRep (torus ℤ) ℂ q)
      (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)), P (entriesOf (loopMatrix (flatDatum q) g l V) ξ) =
        ξ (V.obj.degreeScale fun x => (u l x : ℂ))) (l : SurfaceLoop g) (x : ℤ) :
    P (coef (loopMatrix (flatDatum q) g l (pullObj hq
      ⟨(ClassicalRep.torusChar ℂ x).V, (ClassicalRep.torusChar ℂ x).ρ⟩
        (isGroupRep_of_classicalRep (torus ℤ) _))) (unitVec x)
          (unitForm x)) = u l (orderOf q • x) := by
  have hmem : unitVec x ∈ IsQuantumFrobenius.pullbackWeight q
      (ClassicalRep.torusChar ℂ x).ρ (orderOf q • x) :=
    IsQuantumFrobenius.weightSpace_le_pullbackWeight _ _
      (envelopingAlgebra.mem_weightSpace.2 fun μ => envelopingAlgebra.torusRep_h ℂ _ μ _)
  refine (hP l _ _).trans ?_
  refine (congrArg (unitForm x)
    (LusztigRep.degreeScale_of_mem _ _ hmem)).trans ?_
  exact mul_one (u l (orderOf q • x) : ℂ)

/-- For `GL₁` with trivial braiding the functions on the framed character variety embed into the
centre of the moduli algebra, with invariant values. -/
theorem exists_centralEmbedding (h1 : 1 < orderOf q) (h2 : Odd (orderOf q)) :
    ∃ Fr : FramedRing (ClassicalFunctions (torus ℤ)) g →ₐ[ℂ] moduliAlgebra (flatDatum q) g,
      Function.Injective Fr ∧ Fr.range ≤ Subalgebra.center ℂ (moduliAlgebra (flatDatum q) g) ∧
        ∀ f h, (moduliAlgebra.action (flatDatum q) g).act h (Fr f) = counit (R := ℂ) h • Fr f := by
  classical
  have hq : (torus ℤ).IsFrobeniusOrder q := ⟨h1, h2, fun i => i.elim0⟩
  obtain ⟨Fr, hZ, hFr⟩ := exists_framedMap_range_le_center (D := flatDatum q) (g := g) hq
    (fun x y => bicharacter_flatDatum q _ y) (Sum.elim SurfaceLoop.b SurfaceLoop.aInv)
  refine ⟨Fr, (injective_iff_map_eq_zero Fr).2 fun f hf => ?_, hZ, ?_⟩
  · -- the diagonal points separate the images of the products of characters
    let χ : (Fin g ⊕ Fin g → ℤ) → (Fin g ⊕ Fin g → ℂˣ) →* ℂ := fun m =>
      { toFun := fun s => ((∏ i, s i ^ (orderOf q • m i) : ℂˣ) : ℂ)
        map_one' := by simp
        map_mul' := fun s t => by simp [mul_zpow, Finset.prod_mul_distrib] }
    have hχ : Function.Injective χ := by
      intro m m' h
      funext i
      have h2 := DFunLike.congr_fun h (Pi.mulSingle i (Units.mk0 2 two_ne_zero))
      have hv : ∀ m, χ m (Pi.mulSingle i (Units.mk0 2 two_ne_zero)) =
          (((2 : ℝ) ^ (orderOf q • m i) : ℝ) : ℂ) := fun m => by
        refine (congrArg Units.val (Finset.prod_eq_single i (fun j _ hj => ?_) fun h =>
          absurd (Finset.mem_univ i) h)).trans ?_
        · rw [Pi.mulSingle_eq_of_ne hj, one_zpow]
        · rw [Pi.mulSingle_eq_same]
          push_cast
          rfl
      rw [hv, hv, Complex.ofReal_inj] at h2
      exact nsmul_right_injective (by omega) (zpow_right_injective₀ two_pos (by norm_num) h2)
    have hli := (linearIndependent_monoidHom (Fin g ⊕ Fin g → ℂˣ) ℂ).comp χ hχ
    have hpt : ∀ s : Fin g ⊕ Fin g → ℂˣ, ∃ P : moduliAlgebra (flatDatum q) g →ₐ[ℂ] ℂ,
        ∀ m, P (Fr (framedBasis g m)) = χ m s := by
      intro s
      obtain ⟨P, hP⟩ := exists_diagonalPoint (D := flatDatum q) (bicharacter_flatDatum q)
        (torusValue s) (fun l x y => by cases l <;> simp [torusValue, zpow_add, mul_comm])
        (fun l x => by cases l <;> simp [torusValue, SurfaceLoop.inv])
      refine ⟨P, fun m => ?_⟩
      rw [framedBasis_apply]
      refine (map_prod (P.comp Fr) _ _).trans ?_
      refine (Finset.prod_congr rfl fun i _ => (congrArg P (hFr i _ _ _)).trans
        (apply_coef_torusChar hq hP _ _)).trans ?_
      refine (Finset.prod_congr rfl fun i _ => ?_).trans (Units.coe_prod _ _).symm
      rcases i with n | n <;> rfl
    refine (framedBasis g).repr.map_eq_zero_iff.1 (linearIndependent_iff.1 hli _ ?_)
    funext s
    obtain ⟨P, hP⟩ := hpt s
    have h0 := congrArg (fun y => P (Fr y)) ((framedBasis g).linearCombination_repr f)
    simp only [hf, map_zero, Finsupp.linearCombination_apply, map_finsuppSum, map_smul, hP] at h0
    rw [Finsupp.linearCombination_apply, Finsupp.sum_apply']
    exact h0
  · -- the invariants are closed under products and contain the entries of a line
    let act := moduliAlgebra.action (flatDatum q) g
    suffices H : ∀ m h, act.act h (Fr (framedBasis g m)) =
        counit (R := ℂ) h • Fr (framedBasis g m) from fun f h =>
      LinearMap.congr_fun ((framedBasis g).ext (f₁ := act.act h ∘ₗ Fr.toLinearMap)
        (f₂ := counit (R := ℂ) h • Fr.toLinearMap) fun m => H m h) f
    intro m
    rw [framedBasis_apply]
    refine Finset.prod_induction _ (fun f => ∀ h, act.act h (Fr f) = counit (R := ℂ) h • Fr f)
      (fun a b ha hb h => ?_) (fun h => ?_) fun i _ h => ?_
    · rw [map_mul]
      have := act_mul_sub_mem (act := act) (J := ⊥) (a := Fr a) (b := Fr b)
        (fun h => by rw [ha, sub_self]; exact zero_mem _)
        (fun h => by rw [hb, sub_self]; exact zero_mem _) (fun i hi => by
          rw [(Submodule.mem_bot _).1 hi, zero_mul]; exact zero_mem _) h
      exact sub_eq_zero.1 ((Submodule.mem_bot _).1 this)
    · rw [map_one, act.act_one]
    · rw [hFr i, act_entriesOf_loopMatrix]
      refine (congrArg _ (coadjointAction_complex _ h _)).trans ?_
      exact map_smul _ _ _

/-- For `GL₁` a map with invariant values descends to the closed surface. -/
theorem exists_descent {Fr : FramedRing (ClassicalFunctions (torus ℤ)) g →ₐ[ℂ]
      moduliAlgebra (flatDatum q) g}
    (h : ∀ f h, (moduliAlgebra.action (flatDatum q) g).act h (Fr f) =
      counit (R := ℂ) h • Fr f) :
    ∃ FrS : CoordinateRing (ClassicalFunctions (torus ℤ)) g →ₐ[ℂ]
        quantumCharacterVariety (flatDatum q) g,
      ∀ f hf, (FrS ⟨RepRing.mk (ClassicalFunctions (torus ℤ)) g f, hf⟩).1 =
        Submodule.Quotient.mk (Fr f) := by
  let H := ClassicalFunctions (torus ℤ)
  have hR : relationIdeal H g = ⊥ := by
    have h1 : commutatorProduct (universalPoint H g) = 1 := List.prod_eq_one fun c hc => by
      obtain ⟨n, rfl⟩ := List.mem_ofFn.1 hc
      exact commutatorElement_eq_one_iff_mul_comm.2 (points_mul_comm _ _)
    refine Ideal.span_eq_bot.2 ?_
    rintro _ ⟨f, rfl⟩
    rw [momentMap, h1, sub_eq_zero]
    exact AffineGroup.Points.one_hom_apply f
  let φ : FramedRing H g →ₐ[ℂ] quantumCharacterVariety (flatDatum q) g :=
    { toFun := fun f => ⟨Submodule.Quotient.mk (Fr f), mk_mem_invariantsModulo_iff.2 fun a => by
        rw [h, sub_self]; exact zero_mem _⟩
      map_one' := Subtype.ext (congrArg Submodule.Quotient.mk (map_one Fr))
      map_mul' := fun a b => Subtype.ext (congrArg Submodule.Quotient.mk (map_mul Fr a b))
      map_zero' := Subtype.ext (congrArg Submodule.Quotient.mk (map_zero Fr))
      map_add' := fun a b => Subtype.ext (congrArg Submodule.Quotient.mk (map_add Fr a b))
      commutes' := fun c => Subtype.ext (by
        change Submodule.Quotient.mk (Fr _) = _
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
        rfl) }
  exact ⟨(Ideal.Quotient.liftₐ (relationIdeal H g) φ fun a ha => by
    rw [hR, Submodule.mem_bot] at ha
    rw [ha, map_zero]).comp (Subalgebra.val _), fun f hf => rfl⟩

/-- **Central embeddings do not determine the map of the closed surface**: for `GL₁` with trivial
braiding and one handle, several maps come from embeddings into the centre. -/
theorem nontrivial_centralDescents (h1 : 1 < orderOf q) (h2 : Odd (orderOf q)) :
    {FrS : CoordinateRing (ClassicalFunctions (torus ℤ)) 1 →ₐ[ℂ]
        quantumCharacterVariety (flatDatum q) 1 |
      ∃ Fr : FramedRing (ClassicalFunctions (torus ℤ)) 1 →ₐ[ℂ] moduliAlgebra (flatDatum q) 1,
        (Function.Injective Fr ∧ Fr.range ≤ Subalgebra.center ℂ (moduliAlgebra (flatDatum q) 1)) ∧
          ∀ f hf, (FrS ⟨RepRing.mk (ClassicalFunctions (torus ℤ)) 1 f, hf⟩).1 =
            Submodule.Quotient.mk (Fr f)}.Nontrivial := by
  let H := ClassicalFunctions (torus ℤ)
  obtain ⟨Fr, hi, hZ, hinv⟩ := exists_centralEmbedding (g := 1) h1 h2
  let σ : FramedRing H 1 →ₐ[ℂ] FramedRing H 1 := framedLift fun i => universalPoint H 1 i.swap
  have hσ : ∀ i, σ.comp (universalPoint H 1 i).hom = (universalPoint H 1 i.swap).hom := fun i =>
    congrArg AffineGroup.Points.hom
      (map_framedLift_universalPoint (fun i => universalPoint H 1 i.swap) i)
  have hσσ : σ.comp σ = AlgHom.id ℂ _ := PiTensorProduct.algHom_ext fun i => by
    change (σ.comp σ).comp (universalPoint H 1 i).hom = (universalPoint H 1 i).hom
    rw [AlgHom.comp_assoc, hσ, hσ, Sum.swap_swap]
  have hσi : Function.Injective σ := fun a b h => by
    have := congrArg σ h
    exact (DFunLike.congr_fun hσσ a).symm.trans (this.trans (DFunLike.congr_fun hσσ b))
  obtain ⟨F, hF⟩ := exists_descent hinv
  obtain ⟨F', hF'⟩ := exists_descent (Fr := Fr.comp σ) fun f => hinv (σ f)
  refine ⟨F, ⟨Fr, ⟨hi, hZ⟩, hF⟩, F', ⟨Fr.comp σ, ⟨hi.comp hσi, ?_⟩, hF'⟩, fun h => ?_⟩
  · rintro _ ⟨f, rfl⟩
    exact hZ ⟨σ f, rfl⟩
  · subst h
    -- the two maps differ at the character of weight one at `x`
    have hm : ∀ m, σ (framedBasis 1 m) = framedBasis 1 fun i => m i.swap := fun m => by
      rw [framedBasis_apply, framedBasis_apply, map_prod]
      refine (Finset.prod_congr rfl fun i _ => DFunLike.congr_fun (hσ i) _).trans ?_
      exact Fintype.prod_equiv (Equiv.sumComm _ _) _ _ fun i => by rcases i with i | i <;> rfl
    let m : Fin 1 ⊕ Fin 1 → ℤ := Sum.elim 1 0
    have hmem : RepRing.mk H 1 (framedBasis 1 m) ∈ CoordinateRing H 1 :=
      mem_coordinateRing points_mul_comm _
    have hd := (Submodule.Quotient.eq _).1 ((hF _ hmem).symm.trans (hF' _ hmem))
    have hI : momentIdeal (flatDatum q) 1 = ⊥ := Ideal.span_eq_bot.2 (by
      rintro _ ⟨V, ξ, rfl⟩
      rw [TorusMomentMap.momentMatrix_eq_one, sub_self, map_zero, LinearMap.zero_apply])
    rw [hI, Submodule.mem_bot, sub_eq_zero, AlgHom.comp_apply, hm] at hd
    exact one_ne_zero (congrFun ((framedBasis 1).injective (hi hd)) (.inl 0))

end FurtherNotions.TorusEmbeddings

end
