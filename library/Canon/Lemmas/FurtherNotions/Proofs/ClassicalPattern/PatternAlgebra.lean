/-
The functions on a power of a reductive group are the algebra of a gluing pattern.
-/
import Canon.AGS.Monodromy
import Canon.Lemmas.InvariantTheory.Comodule.Integral
import Canon.Lemmas.FurtherNotions.Proofs.ClassicalPattern.CoendFunctions
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.SurfaceModel

/-!
# `O(G ^ (2 g))` is the algebra of a gluing pattern

The functions on `G ^ (2 g)`, on which the connected reductive group `G` acts by conjugation, are
the algebra of the gluing pattern of the surface of genus `g` with one disk removed, for the
coefficients `Rep(G)`.

## Main definitions and results

* `FurtherNotions.ClassicalPattern.loopPoint`: the point of a loop.
* `FurtherNotions.ClassicalPattern.pointHom`: the map of algebras of a loop.
* `FurtherNotions.ClassicalPattern.isPatternAlgebra_framedObject`.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup AffineGroup
open ChainFactorization ChainFactorization.ClassicalCharacterVariety ShortProofs.GoodLocus
open FactorizationHomology.Bridge ShortProofs.CharacterVariety.Model

noncomputable section

namespace FurtherNotions.ClassicalPattern

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {g : ℕ}

section Crossings

variable (F : Canon.CoendAlgebra (ClassicalRep G ℂ))

/-- The linked crossing is the exchange of the factors. -/
theorem isLinkedCrossing_braiding : Canon.IsLinkedCrossing F (β_ F.pt F.pt) := fun V W _ _ => by
  rw [BraidedCategory.braiding_naturality]
  congr 1
  exact ClassicalRep.hom_ext (TensorProduct.ext (TensorProduct.ext' fun φ w =>
    TensorProduct.ext' fun ψ v => rfl))

/-- The nested crossing is the exchange of the factors. -/
theorem isNestedCrossing_braiding : Canon.IsNestedCrossing F (β_ F.pt F.pt) := fun V W _ _ => by
  rw [BraidedCategory.braiding_naturality]
  congr 1
  exact ClassicalRep.hom_ext (TensorProduct.ext (TensorProduct.ext' fun φ w =>
    TensorProduct.ext' fun ψ v => rfl))

/-- All crossings are the exchange of the factors. -/
theorem isCrossing_braiding {n : ℕ} (P : Canon.GluingPattern n) {i j : Fin n} (h : i ≠ j) :
    P.IsCrossing F i j (β_ F.pt F.pt).hom := by
  have hs := SymmetricCategory.braiding_swap_eq_inv_braiding F.pt F.pt
  have hne (x y : Bool) : P.place (i, x) ≠ P.place (j, y) := fun e =>
    h (congrArg Prod.fst (P.place.injective e))
  rcases lt_or_gt_of_ne (hne false false) with h1 | h1
  · rcases lt_or_gt_of_ne (hne true false) with h2 | h2
    · exact .inr (.inr (.inr (.inr (.inl ⟨h2, rfl⟩))))
    · rcases lt_or_gt_of_ne (hne true true) with h3 | h3
      · exact .inl ⟨⟨h1, h2, h3⟩, _, isLinkedCrossing_braiding F, rfl⟩
      · exact .inr (.inr (.inl ⟨⟨h1, h3⟩, _, isNestedCrossing_braiding F, rfl⟩))
  · rcases lt_or_gt_of_ne (hne false true) with h2 | h2
    · rcases lt_or_gt_of_ne (hne true true) with h3 | h3
      · exact .inr (.inr (.inr (.inl ⟨⟨h1, h3⟩, _, isNestedCrossing_braiding F, hs⟩)))
      · exact .inr (.inl ⟨⟨h1, h2, h3⟩, _, isLinkedCrossing_braiding F, hs⟩)
    · exact .inr (.inr (.inr (.inr (.inr ⟨h2, hs⟩))))

end Crossings

section OrderedProduct

/-- A factor splits off a tensor power. -/
theorem exists_consEquiv (M : Type) [AddCommGroup M] [Module ℂ M] (n : ℕ) :
    ∃ e : (⨂[ℂ] _ : Fin (n + 1), M) ≃ₗ[ℂ] M ⊗[ℂ] (⨂[ℂ] _ : Fin n, M),
      ∀ x : Fin (n + 1) → M, e (PiTensorProduct.tprod ℂ x) =
        x 0 ⊗ₜ PiTensorProduct.tprod ℂ (Fin.tail x) := by
  let s : Fin (n + 1) ≃ Fin n ⊕ PUnit.{1} :=
    (finSuccEquiv n).trans (Equiv.optionEquivSumPUnit (Fin n))
  refine ⟨PiTensorProduct.reindex ℂ (fun _ => M) s ≪≫ₗ
    (PiTensorProduct.tmulEquiv ℂ M).symm ≪≫ₗ TensorProduct.comm ℂ _ _ ≪≫ₗ
      TensorProduct.congr (PiTensorProduct.subsingletonEquiv PUnit.unit) (LinearEquiv.refl ℂ _),
    fun x => ?_⟩
  simp only [LinearEquiv.trans_apply, PiTensorProduct.reindex_tprod,
    PiTensorProduct.tmulEquiv_symm_apply, TensorProduct.comm_tmul, TensorProduct.congr_tmul,
    PiTensorProduct.subsingletonEquiv_apply_tprod]
  rfl

/-- A map to the functions on `G ^ (2 g)`. -/
def toFunctions {X : ClassicalRep G ℂ} (f : X ⟶ framedObject G g) :
    X.V →ₗ[ℂ] FramedRing (ClassicalFunctions G) g :=
  f.1

/-- The ordered product of maps to the functions on `G ^ (2 g)` is the product. -/
theorem exists_orderedProd_eq (X : ClassicalRep G ℂ) : ∀ n : ℕ,
    ∃ e : (⨂[ℂ] _ : Fin n, X.V) ≃ₗ[ℂ] (Canon.tensorPow X n).V,
      ∀ (f : Fin n → (X ⟶ framedObject G g)) (x : Fin n → X.V),
        toFunctions (Canon.orderedProd (Mon.mk (framedObject G g)) f)
          (e (PiTensorProduct.tprod ℂ x)) = ∏ i, toFunctions (f i) (x i)
  | 0 => ⟨PiTensorProduct.isEmptyEquiv (Fin 0), fun f x =>
      (congrArg (algebraMap ℂ (FramedRing (ClassicalFunctions G) g))
        (PiTensorProduct.isEmptyEquiv_apply_tprod (Fin 0) x)).trans (map_one _)⟩
  | n + 1 => by
    obtain ⟨e, he⟩ := exists_orderedProd_eq X n
    obtain ⟨c, hc⟩ := exists_consEquiv X.V n
    refine ⟨c ≪≫ₗ TensorProduct.congr (LinearEquiv.refl ℂ X.V) e, fun f x => ?_⟩
    let p := toFunctions (Canon.orderedProd (Mon.mk (framedObject G g)) f)
    refine (congrArg (fun t => p (TensorProduct.congr (.refl ℂ X.V) e t)) (hc x)).trans ?_
    rw [Fin.prod_univ_succ]
    exact congrArg (toFunctions (f 0) (x 0) * ·) (he (fun i => f i.succ) (Fin.tail x))

end OrderedProduct

section Loops

/-- The coordinate of `G ^ (2 g)` of a loop: `x n` for `b n` and `y n` for `a n`. -/
def loopCoordinate : SurfaceLoop g → Loops g
  | .a n | .aInv n => .inr n
  | .b n | .bInv n => .inl n

variable (G) in
/-- The point of a loop: the coordinates `x n` and `y n` are the loop `b n` and the inverse of
`a n`. -/
def loopPoint (l : SurfaceLoop g) :
    Points ℂ (ClassicalFunctions G) (FramedRing (ClassicalFunctions G) g) :=
  match l with
  | .b n => universalPoint _ g (.inl n)
  | .bInv n => (universalPoint _ g (.inl n))⁻¹
  | .aInv n => universalPoint _ g (.inr n)
  | .a n => (universalPoint _ g (.inr n))⁻¹

/-- The points of the loops are equivariant. -/
theorem isEquivariantPoint_loopPoint (l : SurfaceLoop g) : IsEquivariantPoint G g (loopPoint G l) :=
  match l with
  | .b _ | .aInv _ => isEquivariantPoint_universalPoint _
  | .bInv _ | .a _ => (isEquivariantPoint_universalPoint _).inv

/-- The functions of a loop are those of its coordinate. -/
theorem exists_loopPoint_hom (l : SurfaceLoop g) :
    ∃ σ : ClassicalFunctions G ≃ₗ[ℂ] ClassicalFunctions G, ∀ f,
      (loopPoint G l).hom f =
        (universalPoint (ClassicalFunctions G) g (loopCoordinate l)).hom (σ f) := by
  have h : Function.Involutive (HopfAlgebra.antipode ℂ (A := ClassicalFunctions G)) :=
    RightComodule.antipode_antipode_of_commRing
  cases l with
  | b n | aInv n => exact ⟨LinearEquiv.refl ℂ _, fun f => rfl⟩
  | a n | bInv n => exact ⟨LinearEquiv.ofInvolutive _ h, fun f => Points.inv_hom_apply _ f⟩

/-- The map of algebras of the `p`-th of the loops `b 0, a 0, b 1, a 1, …`. -/
def pointHom (F : Canon.CoendAlgebra (ClassicalRep G ℂ)) (p : Fin (2 * g)) :
    F.toMon ⟶ Mon.mk (framedObject G g) :=
  pointMap (isEquivariantPoint_loopPoint (orderedLoop p)) F

/-- The map of a loop sends a representation to its entries at the point of the loop. -/
theorem ι_pointHom_tmul (F : Canon.CoendAlgebra (ClassicalRep G ℂ)) (p : Fin (2 * g))
    (V : ClassicalRep G ℂ) [HasRightDual V] [Module.Finite ℂ V.V] (φ : (Vᘁ : ClassicalRep G ℂ).V)
    (v : V.V) : (F.ι V ≫ (pointHom F p).hom).1 (φ ⊗ₜ v) =
      (loopPoint G (orderedLoop p)).hom (ClassicalFunctions.coeff V v (dualFunctional V φ)) :=
  LinearMap.congr_fun (congrArg Subtype.val
    (ι_pointDesc (isEquivariantPoint_loopPoint (orderedLoop p)) F V)) (φ ⊗ₜ v)

/-- The loops `b 0, a 0, b 1, a 1, …` are the coordinates of `G ^ (2 g)`. -/
theorem bijective_loopCoordinate :
    Function.Bijective fun p : Fin (2 * g) => loopCoordinate (orderedLoop p) := by
  have h (l : SurfaceLoop g) : Sum.elim (fun n => loopPosition (.b n))
      (fun n => loopPosition (.a n)) (loopCoordinate l) = loopPosition l := by
    cases l <;> rfl
  exact (Fintype.bijective_iff_injective_and_card _).2
    ⟨Function.LeftInverse.injective fun p => (h _).trans (loopPosition_orderedLoop p),
      by simp [two_mul]⟩

/-- A pure tensor is the product of the functions on the factors. -/
theorem tprod_eq_prod (f : Loops g → ClassicalFunctions G) :
    PiTensorProduct.tprod ℂ f = ∏ i, (universalPoint (ClassicalFunctions G) g i).hom (f i) := by
  have h := map_prod
    (PiTensorProduct.tprodMonoidHom ℂ (A := fun _ : Loops g => ClassicalFunctions G))
    (fun i => Pi.mulSingle i (f i)) Finset.univ
  rwa [Finset.univ_prod_mulSingle] at h

variable (F : Canon.CoendAlgebra (ClassicalRep G ℂ))

/-- The functions on `G ^ (2 g)` are a power of the coend. -/
theorem isIso_orderedProd_pointHom : IsIso
    (Canon.orderedProd (Mon.mk (framedObject G g)) fun p => (pointHom F p).hom) := by
  obtain ⟨e, he⟩ := exists_orderedProd_eq (G := G) (g := g) F.pt (2 * g)
  choose σ hσ using fun p : Fin (2 * g) => exists_loopPoint_hom (G := G) (orderedLoop p)
  let ψ := LinearEquiv.ofBijective _ (bijective_coendFunction F)
  let c := Equiv.ofBijective _ (bijective_loopCoordinate (g := g))
  let Θ : (⨂[ℂ] _ : Fin (2 * g), F.pt.V) ≃ₗ[ℂ] FramedRing (ClassicalFunctions G) g :=
    PiTensorProduct.congr (fun p => ψ ≪≫ₗ σ p) ≪≫ₗ
      PiTensorProduct.reindex ℂ (fun _ => ClassicalFunctions G) c
  have h : toFunctions (Canon.orderedProd (Mon.mk (framedObject G g)) fun p =>
      (pointHom F p).hom) ∘ₗ e.toLinearMap = Θ.toLinearMap := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun x => (he _ x).trans ?_)
    have h1 (p : Fin (2 * g)) : toFunctions (pointHom F p).hom (x p) =
        (universalPoint (ClassicalFunctions G) g (c p)).hom (σ p (ψ (x p))) :=
      (pointDesc_apply F _ (x p)).trans (hσ p _)
    rw [Finset.prod_congr rfl fun p _ => h1 p, ← c.symm.prod_comp]
    simp [Θ, tprod_eq_prod]
  refine ClassicalRep.isIso_of_bijective _ ((Function.Bijective.of_comp_iff _ e.bijective).1 ?_)
  exact (congrArg Function.Bijective (funext (LinearMap.congr_fun h))).mpr Θ.bijective

/-- **The functions on `G ^ (2 g)` are the algebra of the gluing pattern** of the standard graph,
with the maps of the loops. -/
theorem isPatternAlgebra_framedObject :
    Canon.IsPatternAlgebra (ofPattern (AGS.graphPattern g 0)) F (Mon.mk (framedObject G g))
      (pointHom F) where
  isIso_orderedProd := isIso_orderedProd_pointHom F
  exchange i j hij := ⟨_, isCrossing_braiding F _ hij.ne, by
    rw [← BraidedCategory.braiding_naturality_assoc, IsCommMonObj.mul_comm]⟩

end Loops

end FurtherNotions.ClassicalPattern

end
