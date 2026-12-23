import Canon.Lemmas.AGS.CiliumOrder
import Canon.Lemmas.FurtherNotions.Proofs.ModuliAlgebra.BoundaryLoop
import Canon.Lemmas.FurtherNotions.Proofs.ModuliAlgebra.EntryMatrix
import Canon.Lemmas.FurtherNotions.Proofs.ModuliAlgebra.PatternAlgebra

/-!
# The boundary of the surface acts by the boundary matrix

On the surface of genus `g` with one disk removed, whose gluing pattern has the moduli algebra as
its algebra, a framed point that goes once round the boundary acts on the free modules of the moduli
algebra.  The matrix of this map is the boundary matrix `momentMatrix`.

## Main definitions

* `FurtherNotions.ModuliAlgebra.boundaryWord`: the jumps in the order of the boundary.
* `FurtherNotions.ModuliAlgebra.IsTwistOf`: the twist is the one of the data.

## Main results

* `FurtherNotions.ModuliAlgebra.exists_boundary_isMatrixOf`: the matrix of the boundary.
-/

open CategoryTheory MonoidalCategory MonObj TensorProduct QuantumGroup ChainFactorization
open Canon Canon.GluingPattern

noncomputable section

namespace FurtherNotions.ModuliAlgebra

section Word

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {a : Mon A}

/-- The jumps at the handles `2 i` and `2 i + 1` for `i < k`, in the order in which the boundary of
the surface meets them. -/
def boundaryWord (J : ℕ → (freeModule a ≅ freeModule a)) : ℕ → (freeModule a ≅ freeModule a)
  | 0 => Iso.refl _
  | k + 1 => boundaryWord J k ≪≫ J (2 * k) ≪≫ (J (2 * k + 1)).symm ≪≫ (J (2 * k)).symm ≪≫
      J (2 * k + 1)

/-- The part of the word of the boundary before the leg `k`. -/
def wordBefore (J : ℕ → (freeModule a ≅ freeModule a)) (k : ℕ) : freeModule a ≅ freeModule a :=
  boundaryWord J (k / 4) ≪≫
    match k % 4 with
    | 0 => Iso.refl _
    | 1 => J (2 * (k / 4)) ≪≫ (J (2 * (k / 4) + 1)).symm ≪≫ (J (2 * (k / 4))).symm
    | 2 => J (2 * (k / 4)) ≪≫ (J (2 * (k / 4) + 1)).symm
    | _ => J (2 * (k / 4))

/-- At the two feet of a handle the word changes by its jump. -/
theorem wordBefore_foot (J : ℕ → (freeModule a ≅ freeModule a)) (b : ℕ) :
    wordBefore J (4 * (b / 2) + b % 2 + 2) = wordBefore J (4 * (b / 2) + b % 2 + 1) ≪≫ J b ∧
      wordBefore J (4 * (b / 2) + b % 2 + 2 + 1) = wordBefore J (4 * (b / 2) + b % 2) ≪≫ J b := by
  obtain ⟨i, r, hr, rfl⟩ : ∃ i r, r < 2 ∧ b = 2 * i + r := ⟨b / 2, b % 2, by omega, by omega⟩
  rw [show (2 * i + r) / 2 = i by omega, show (2 * i + r) % 2 = r by omega]
  have h : ∀ s < 4, (4 * i + s) / 4 = i ∧ (4 * i + s) % 4 = s := fun s hs => by omega
  have h4 : wordBefore J (4 * i + 4) = boundaryWord J (i + 1) := by
    rw [wordBefore, show (4 * i + 4) / 4 = i + 1 by omega, show (4 * i + 4) % 4 = 0 by omega]
    exact Iso.trans_refl _
  have h0 : wordBefore J (4 * i) = boundaryWord J i := by
    rw [wordBefore, show 4 * i / 4 = i by omega, show 4 * i % 4 = 0 by omega]
    exact Iso.trans_refl _
  have h1 : wordBefore J (4 * i + 1) =
      boundaryWord J i ≪≫ J (2 * i) ≪≫ (J (2 * i + 1)).symm ≪≫ (J (2 * i)).symm := by
    rw [wordBefore, (h 1 (by omega)).1, (h 1 (by omega)).2]
    rfl
  have h2 : wordBefore J (4 * i + 2) = boundaryWord J i ≪≫ J (2 * i) ≪≫ (J (2 * i + 1)).symm := by
    rw [wordBefore, (h 2 (by omega)).1, (h 2 (by omega)).2]
    rfl
  have h3 : wordBefore J (4 * i + 3) = boundaryWord J i ≪≫ J (2 * i) := by
    rw [wordBefore, (h 3 (by omega)).1, (h 3 (by omega)).2]
    rfl
  interval_cases r <;> simp only [add_assoc, add_zero, Nat.reduceAdd, h0, h1, h2, h3, h4,
    boundaryWord, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl, and_self]

end Word

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

section Loops

open FactorizationHomology.Bridge ShortProofs.CharacterVariety.Model

variable (D : RibbonDatum G ℂ q) {g : ℕ} (V : LocallyFiniteLusztigRep G ℂ q) [HasRightDual V]

/-- The matrix of a loop, with values in the moduli algebra as an algebra of `Rep_q(G)`. -/
abbrev objectMatrix (l : SurfaceLoop g) :
    Module.End ℂ V.obj.V ⊗[ℂ] Carrier (Mon.mk (moduliObject D g)).X :=
  onEntries (carrierEquiv D g).toAlgHom (freeObj V) (loopMatrix D g l (freeObj V))

variable {V}

/-- The matrix of the map of free modules that a loop gives. -/
theorem isMatrixOf_loopLeg (l : SurfaceLoop g) :
    IsMatrixOf V (objectMatrix D V l) (freeModuleExtend (Mon.mk (moduliObject D g))
      (tensorRightHomEquiv (Vᘁ) V (Vᘁ) _ (loopLeg D l V))) := fun f v => by
  rw [entryMap, freeModuleValue_extend, Equiv.symm_apply_apply]
  exact (loopLeg_tmul D l V f v).trans (entriesOf_map (carrierEquiv D g).toAlgHom _ _).symm

variable {D} [BraidedCategory (LocallyFiniteLusztigRep G ℂ q)]
  [∀ Y : LocallyFiniteLusztigRep G ℂ q, (tensorLeft Y).IsLeftAdjoint]
  [IsLocallyFinitelyPresentable.{0} (LocallyFiniteLusztigRep G ℂ q)] (hβ : IsRBraiding D)
  (F : BraidedCategory.CoendAlgebra (LocallyFiniteLusztigRep G ℂ q))
  (hd : ∀ x : LocallyFiniteLusztigRep G ℂ q, IsFinitelyPresentable.{0} x →
    Nonempty (HasLeftDual x))

/-- The matrix of the jump round a handle is that of its loop. -/
theorem isMatrixOf_jumpIso (p : Fin (2 * g)) : IsMatrixOf V (objectMatrix D V (orderedLoop p))
    ((Canon.CoendAlgebra.jumpIso (loopHom hβ F p) hd).hom.app (Vᘁ)) := by
  have h : (Canon.CoendAlgebra.jumpIso (loopHom hβ F p) hd).hom.app (Vᘁ) =
      freeModuleExtend (Mon.mk (moduliObject D g))
        (tensorRightHomEquiv (Vᘁ) V (Vᘁ) _ (loopLeg D (orderedLoop p) V)) := by
    rw [Canon.CoendAlgebra.jumpIso_app _ hd V, Canon.CoendAlgebra.freeJump, ← ι_loopMap,
      tensorRightHomEquiv_naturality]
    rfl
  rw [h]
  exact isMatrixOf_loopLeg D _

/-- The twist of the category is the one of the data `D`: its inverse square on the dual of `V` is
the transpose of `twistSqInv` on `V`. -/
def IsTwistOf (D : RibbonDatum G ℂ q) [BalancedBraided (LocallyFiniteLusztigRep G ℂ q)] : Prop :=
  ∀ (V : LocallyFiniteLusztigRep G ℂ q) [HasRightDual V]
    (f : (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V) (v : V.obj.V),
    toForm V (lin (twistPower (-2) (Vᘁ : LocallyFiniteLusztigRep G ℂ q)).hom f) v =
      toForm V f (twistSqInv D (freeObj V) v)

include hβ F hd in
/-- The matrix of the boundary. -/
theorem isMatrixOf_boundaryWord [BalancedBraided (LocallyFiniteLusztigRep G ℂ q)]
    (hθ : IsTwistOf D)
    {J : ℕ → (freeModule (Mon.mk (moduliObject D g)) ≅ freeModule (Mon.mk (moduliObject D g)))}
    (hJ : ∀ p : Fin (2 * g), J p = Canon.CoendAlgebra.jumpIso (loopHom hβ F p) hd) :
    ∀ k (hk : k ≤ g), IsMatrixOf V (onEntries (carrierEquiv D g).toAlgHom (freeObj V)
      (List.ofFn fun i : Fin k => handleMatrix D g (i.castLE hk) (freeObj V)).prod)
        ((freeTwist (Mon.mk (moduliObject D g)) (-2 * k) ≪≫ boundaryWord J k).hom.app (Vᘁ))
  | 0, _ => by
    have h1 : freeTwist (Mon.mk (moduliObject D g)) (-2 * (0 : ℕ)) ≪≫ boundaryWord J 0 =
        Iso.refl _ := by
      rw [Nat.cast_zero, mul_zero, freeTwist_zero]
      exact Iso.trans_refl _
    have h2 := (onEntries (carrierEquiv D g).toAlgHom (freeObj V)).map_one'
    rw [h1, List.ofFn_zero, List.prod_nil]
    exact (congrArg (fun M => IsMatrixOf V M (𝟙 _)) h2).mpr isMatrixOf_id
  | k + 1, hk => by
    have ih := isMatrixOf_boundaryWord hθ hJ k (Nat.le_of_succ_le hk)
    have h1 : freeTwist (Mon.mk (moduliObject D g)) (-2 * (k + 1 : ℕ)) ≪≫ boundaryWord J (k + 1) =
        (freeTwist (Mon.mk (moduliObject D g)) (-2 * k) ≪≫ boundaryWord J k) ≪≫
          freeTwist (Mon.mk (moduliObject D g)) (-2) ≪≫ J (2 * k) ≪≫ (J (2 * k + 1)).symm ≪≫
            (J (2 * k)).symm ≪≫ J (2 * k + 1) := by
      rw [show (-2 * (k + 1 : ℕ) : ℤ) = -2 * k + -2 by push_cast; ring, freeTwist_add, boundaryWord]
      simp only [Iso.trans_assoc]
      rw [← Iso.trans_assoc (freeTwist _ (-2)) (boundaryWord J k),
        freeTwist_comm (-2) (boundaryWord J k), Iso.trans_assoc]
    rw [h1, List.ofFn_succ_last, List.prod_append, List.prod_singleton, map_mul]
    refine ih.comp ?_
    have h2 : 2 * k + 1 < 2 * g := by omega
    have hB := isMatrixOf_jumpIso (V := V) hβ F hd ⟨2 * k, Nat.lt_of_succ_lt h2⟩
    have hA := isMatrixOf_jumpIso (V := V) hβ F hd ⟨2 * k + 1, h2⟩
    rw [← hJ, show orderedLoop (g := g) ⟨2 * k, _⟩ = .b ⟨k, hk⟩ by
      rw [orderedLoop, if_pos (by simp)]; congr 2; simp] at hB
    rw [← hJ, show orderedLoop (g := g) ⟨2 * k + 1, _⟩ = .a ⟨k, hk⟩ by
      rw [orderedLoop, if_neg (by simp)]; congr 2; simp; omega] at hA
    have hinv : ∀ l : SurfaceLoop g, objectMatrix D V l * objectMatrix D V l.inv = 1 := fun l =>
      (map_mul _ _ _).symm.trans ((congrArg _ (loopMatrix_mul_loopMatrix_inv l _)).trans
        (onEntries (carrierEquiv D g).toAlgHom (freeObj V)).map_one')
    have hT : IsMatrixOf V (onEntries (carrierEquiv D g).toAlgHom (freeObj V)
        (twistSqInv D (freeObj V) ⊗ₜ[ℂ] 1))
        ((freeTwist (Mon.mk (moduliObject D g)) (-2)).hom.app (Vᘁ)) := by
      rw [show onEntries (carrierEquiv D g).toAlgHom (freeObj V)
        (twistSqInv D (freeObj V) ⊗ₜ[ℂ] 1) = twistSqInv D (freeObj V) ⊗ₜ[ℂ] 1 from map_sc _ _]
      exact isMatrixOf_map (hθ V)
    have h3 := (((hT.comp hB).comp (hA.inv (φ := (J (2 * k + 1)).app (Vᘁ))
      (isMatrixOf_loopLeg D _) (hinv _))).comp (hB.inv (φ := (J (2 * k)).app (Vᘁ))
        (isMatrixOf_loopLeg D _) (hinv _))).comp hA
    have hM : onEntries (carrierEquiv D g).toAlgHom (freeObj V)
        (handleMatrix D g ⟨k, hk⟩ (freeObj V)) = _ :=
      (map_mul _ _ _).trans (congrArg (· * _) ((map_mul _ _ _).trans (congrArg (· * _)
        ((map_mul _ _ _).trans (congrArg (· * _) (map_mul _ _ _))))))
    simp only [Category.assoc] at h3
    exact (congrArg (fun M => IsMatrixOf V M _) hM).mpr h3

section Boundary

variable (g)

/-- The jumps at the handles of the surface exchange in the order of its gluing pattern. -/
theorem jumpsExchange_loopHom : (ofPattern (AGS.graphPattern g 0)).JumpsExchange
    fun b : Fin (2 * g) => Canon.CoendAlgebra.jumpIso (loopHom hβ F b) hd :=
  jumpsExchange_jumpIso hd (isPatternAlgebra_moduliObject hβ F).exchange

variable {g} [BalancedBraided (LocallyFiniteLusztigRep G ℂ q)]

/-- **A framed point that goes once round the end of the surface acts by the boundary matrix.** -/
theorem exists_boundary_isMatrixOf (hβ : IsRBraiding D)
    (F : BraidedCategory.CoendAlgebra (LocallyFiniteLusztigRep G ℂ q))
    (hd : ∀ x : LocallyFiniteLusztigRep G ℂ q, IsFinitelyPresentable.{0} x →
      Nonempty (HasLeftDual x)) (hθ : IsTwistOf D)
    {c : (ofPattern (AGS.graphPattern g 0)).PointFamily 1} {p : Path c c}
    (hp : GoesRound p (-2 * g)) :
    ∃ B : freeModule (Mon.mk (moduliObject D g)) ≅ freeModule (Mon.mk (moduliObject D g)),
      (patternValue _ (jumpsExchange_loopHom g hβ F hd) 1).map (pathHom p) ≫
          (onePointIso c).hom = (onePointIso c).hom ≫ (onLabel B).hom ∧
        ∀ (V : LocallyFiniteLusztigRep G ℂ q) [HasRightDual V],
          IsMatrixOf V (onEntries (carrierEquiv D g).toAlgHom (freeObj V)
            (momentMatrix D g (freeObj V))) (B.hom.app (Vᘁ)) := by
  let J : ℕ → (freeModule (Mon.mk (moduliObject D g)) ≅ freeModule (Mon.mk (moduliObject D g))) :=
    fun b => if h : b < 2 * g then Canon.CoendAlgebra.jumpIso (loopHom hβ F ⟨b, h⟩) hd else
      Iso.refl _
  have hJ : ∀ b : Fin (2 * g), J b = Canon.CoendAlgebra.jumpIso (loopHom hβ F b) hd := fun b =>
    dif_pos b.2
  have hW : ∀ b : Fin (2 * g + 0), let P := ofPattern (AGS.graphPattern g 0)
      wordBefore J (P.snd b) = wordBefore J (P.fst b + 1) ≪≫
          Canon.CoendAlgebra.jumpIso (loopHom hβ F b) hd ∧
        wordBefore J (P.snd b + 1) = wordBefore J (P.fst b) ≪≫
          Canon.CoendAlgebra.jumpIso (loopHom hβ F b) hd := fun b => by
    have hf := AGS.foot_rep_puncturedTorus g b
    have h1 : ((ofPattern (AGS.graphPattern g 0)).fst b : ℕ) = 4 * (b / 2) + b % 2 := hf.1
    have h2 : ((ofPattern (AGS.graphPattern g 0)).snd b : ℕ) = 4 * (b / 2) + b % 2 + 2 := hf.2
    simp only [← hJ, h1, h2]
    exact wordBefore_foot J b
  have h0 : wordBefore J 0 = Iso.refl _ := Iso.trans_refl _
  have h1 : wordBefore J (2 * (2 * g + 0)) = boundaryWord J g := by
    rw [wordBefore, show 2 * (2 * g + 0) / 4 = g by omega, show 2 * (2 * g + 0) % 4 = 0 by omega]
    exact Iso.trans_refl _
  refine ⟨_, patternValue_map_of_goesRound (jumpsExchange_loopHom g hβ F hd) hW hp, fun V _ => ?_⟩
  rw [h0, h1, Iso.refl_symm, Iso.refl_trans]
  exact isMatrixOf_boundaryWord hβ F hd hθ hJ g le_rfl

end Boundary

end Loops

end FurtherNotions.ModuliAlgebra

end
