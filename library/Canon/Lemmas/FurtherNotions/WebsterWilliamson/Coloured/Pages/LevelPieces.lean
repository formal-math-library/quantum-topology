import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClosedClassMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.CrossingClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.LevelOverlaps

/-!
# The classes of the pieces of the weight filtration

For given levels of the letters of a coloured diagram, the maps from the regular sheaf to the
constant sheaf on the closed substack where the first columns of the square blocks vanish are the
cohomology classes of the web for the levels. They are determined by their inverse images on the
open cell where the minors for the first columns are invertible.

## Main results

* `WebsterWilliamson.injective_restrictPull_levelMap`: the classes of the web are determined by
  their inverse images on the closed part of the cell.
* `FurtherNotions.WebsterWilliamson.exists_levelEquiv`: the maps are the classes of the web.
-/

universe w

open CategoryTheory Abelian DerivedCategory WebsterWilliamson QuotientStack
open _root_.StatementNotions.EtaleCohomology _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ)

include c in
/-- The inverse image for the web in which all strands have the colour one is injective. -/
theorem Web.Hom.IsFlag.injective_extMap {N : ℕ} {W W' : Web N} [Finite W.Vertex] [Finite W.Edge]
    {f : W'.Hom W} (hf : f.IsFlag) (b : ℤ) (n : ℕ) : Function.Injective (extMap ℤ_[ℓ]
      (inverseImage (F := F) (hf.isSmooth (k := k)) ℤ_[ℓ]) (regularIso F hf.isSmooth ℓ)
        (constantIso F hf.isSmooth ℓ b) n) := by
  have := Fintype.ofFinite W.Edge
  have key {b b' : ℤ} {ε m n : ℕ} (hb : b + m = b') (hn : 2 * m + ε = n) (hε : ε ≤ 1) :
      Function.Injective (extMap ℤ_[ℓ] (inverseImage (F := F) (hf.isSmooth (k := k)) ℤ_[ℓ])
        (regularIso F hf.isSmooth ℓ) (constantIso F hf.isSmooth ℓ b') n) := by
    subst hb hn
    refine fun x y hxy ↦ DirectSum.of_injective (β := Piece F ℓ (W.stack k) b ε) m
      ((c.flagTheory b hε).injective_pull hf ?_)
    exact (pullSum_lof F ℓ hf.isSmooth m x).trans ((congrArg _ hxy).trans
      (pullSum_lof F ℓ hf.isSmooth m y).symm)
  exact key (sub_add_cancel b (n / 2 : ℕ)) (Nat.div_add_mod n 2)
    (Nat.lt_succ_iff.1 (n.mod_lt two_pos))

section Level

open Soergel Braid.BraidGroup FurtherNotions.WebsterWilliamson

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)} (I : Levels μ w)

include c in
theorem injective_restrictPull_levelMap (b : ℤ) (m : ℕ) : Function.Injective
    (restrictPull F ℓ (isSmooth_levelMap I k) (openPreimage (levelToKernel I k)
      (levelOpen k (injective_letterCorner μ w) 1 (fun t ↦ I t) 1)) b m) := by
  have : Finite (LevelWebs.closed.web I).Vertex := inferInstanceAs (Finite (Fin _))
  have : Finite (LevelWebs.closed.web I).Edge := inferInstanceAs (Finite (Fin _))
  have h := (bijective_restrictPull_levelCut (F := F) (ℓ := ℓ) (k := k) I b m).1.comp
    ((isFlag_toLevelWeb I).injective_extMap (k := k) (F := F) (ℓ := ℓ) c b m)
  exact (congrArg Function.Injective (funext fun y ↦
    (restrictPull_extMap (isSmooth_levelMap I k) y).symm)).mpr h

end Level

end WebsterWilliamson

namespace FurtherNotions.WebsterWilliamson

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

section General

variable {S T R : QuotientStack k} {φ : Map S T} {ψ : Map S R} (hφ : φ.IsSmooth) (hψ : ψ.IsSmooth)
  {U : OpenPart S} {V : OpenPart T} (h : φ.RespectsClosed U V) {b : ℤ}

/-- An equality of inverse images of classes gives one of maps. -/
theorem classPull_eq_classPull {s : ℤ} {n : ℕ} (hs : s + n = 2 * b) {x : ClosedClass F ℓ V b n}
    {y : Ext (C := Sheaf (etaleTopology R F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf R F ℓ)
      (constantSheaf F ℓ ∅ b) n}
    (H : closedPull F ℓ hφ h b n x = restrictPull F ℓ hψ U b n y) :
    classPull hφ (mapClosed hφ h (twistIso (constantIso F hφ ℓ) b).hom) (closedClass hs V x) =
      classPull hψ ((twistIso (constantIso F hψ ℓ) b).hom ≫
        (toClosed F ℤ_[ℓ] U).app (constantTwist F ℓ S b)) (extShift y hs) :=
  (closedClass_closedPull hs hφ h x).symm.trans
    ((congrArg (closedClass hs U) H).trans (closedClass_restrictPull hs hψ y))

/-- Inverse images of maps are injective if those of classes are. -/
theorem injective_classPull (H : ∀ n, Function.Injective (restrictPull F ℓ hψ U b n)) (s : ℤ) :
    Function.Injective fun y : regularShift F ℓ R s ⟶ constantTwist F ℓ R b ↦
      classPull hψ ((twistIso (constantIso F hψ ℓ) b).hom ≫
        (toClosed F ℤ_[ℓ] U).app (constantTwist F ℓ S b)) y := by
  obtain hs | hs := le_or_gt s (2 * b)
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hs)
    have hs' : s + n = 2 * b := by lia
    intro y y' hy
    obtain ⟨x, rfl⟩ := (bijective_extShift hs').2 y
    obtain ⟨x', rfl⟩ := (bijective_extShift hs').2 y'
    refine congrArg (extShift · hs') (H n ((closedClass hs' U).injective ?_))
    exact (closedClass_restrictPull hs' hψ x).trans (Eq.trans hy
      (closedClass_restrictPull hs' hψ x').symm)
  · exact fun y y' _ ↦
      (eq_zero_of_single_shift_lt hs y).trans (eq_zero_of_single_shift_lt hs y').symm

/-- Classes on a closed substack that are the classes of another quotient stack, as maps. -/
theorem exists_classEquiv {e : ∀ n, ClosedClass F ℓ V b n ≃ₗ[ℤ_[ℓ]]
      Ext (C := Sheaf (etaleTopology R F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf R F ℓ)
        (constantSheaf F ℓ ∅ b) n}
    (H : ∀ n x, closedPull F ℓ hφ h b n x = restrictPull F ℓ hψ U b n (e n x))
    (H' : ∀ n, Function.Injective (restrictPull F ℓ hψ U b n)) (s : ℤ) :
    ∃ e : (regularShift F ℓ T s ⟶ (closedPart F ℤ_[ℓ] V false).obj (constantTwist F ℓ T b)) ≃+
        (regularShift F ℓ R s ⟶ constantTwist F ℓ R b), ∀ z y, e z = y ↔
      classPull hφ (mapClosed hφ h (twistIso (constantIso F hφ ℓ) b).hom) z =
        classPull hψ ((twistIso (constantIso F hψ ℓ) b).hom ≫
          (toClosed F ℤ_[ℓ] U).app (constantTwist F ℓ S b)) y := by
  suffices h' : ∃ e : (regularShift F ℓ T s ⟶ (closedPart F ℤ_[ℓ] V false).obj
      (constantTwist F ℓ T b)) ≃+ (regularShift F ℓ R s ⟶ constantTwist F ℓ R b), ∀ z,
      classPull hφ (mapClosed hφ h (twistIso (constantIso F hφ ℓ) b).hom) z =
        classPull hψ ((twistIso (constantIso F hψ ℓ) b).hom ≫
          (toClosed F ℤ_[ℓ] U).app (constantTwist F ℓ S b)) (e z) by
    obtain ⟨e, he⟩ := h'
    exact ⟨e, fun z y ↦ ⟨fun h ↦ h ▸ he z,
      fun h ↦ injective_classPull hψ H' s ((he z).symm.trans h)⟩⟩
  obtain hs | hs := le_or_gt s (2 * b)
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hs)
    have hs' : s + n = 2 * b := by lia
    let e' : Ext (C := Sheaf (etaleTopology R F) (ModuleCat.{0} ℤ_[ℓ])) (regularSheaf R F ℓ)
        (constantSheaf F ℓ ∅ b) n ≃+ (regularShift F ℓ R s ⟶ constantTwist F ℓ R b) :=
      AddEquiv.ofBijective (AddMonoidHom.mk' (fun x ↦ extShift x hs')
        fun x y ↦ extShift_add x y hs') (bijective_extShift hs')
    refine ⟨((closedClass hs' V).symm.trans (e n).toAddEquiv).trans e', fun z ↦ ?_⟩
    obtain ⟨x, rfl⟩ := (closedClass hs' V).surjective z
    refine (classPull_eq_classPull hφ hψ h hs' (H n x)).trans (congrArg (classPull hψ _) ?_)
    exact congrArg (fun x ↦ extShift (e n x) hs') ((closedClass hs' V).symm_apply_apply x).symm
  · refine ⟨⟨⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ (eq_zero_of_lt V hs _).symm,
      fun _ ↦ (eq_zero_of_single_shift_lt hs _).symm⟩, fun _ _ ↦ (add_zero _).symm⟩, fun z ↦ ?_⟩
    rw [eq_zero_of_lt V hs z, map_zero, map_zero, map_zero]

end General

section Level

open Soergel Braid.BraidGroup

variable [IsAlgClosed F] (c : ChernClasses.{w} k F ℓ) {n : ℕ} {μ : Fin n → ℕ}
  {w : List (Fin (n - 1) × Bool)} (I : Levels μ w)

include c in
/-- **The classes of the pieces.** The maps to the constant sheaf on the closed substack where the
first columns of the square blocks vanish are the classes of the web for the levels. The inverse
images on the cell agree. -/
theorem exists_levelEquiv (s b : ℤ) : ∃ e : (regularShift F ℓ
      ((Web.kernelWeb (letterCorner μ w) fun t ↦ (I t : ℕ)).stack k) s ⟶
        (closedPart F ℤ_[ℓ] (levelOpen k (injective_letterCorner μ w) 1 (fun t ↦ I t) 1) false).obj
          (constantTwist F ℓ ((Web.kernelWeb (letterCorner μ w) fun t ↦ (I t : ℕ)).stack k) b)) ≃+
      (regularShift F ℓ ((LevelWebs.closed.web I).stack k) s ⟶
        constantTwist F ℓ ((LevelWebs.closed.web I).stack k) b), ∀ z y, e z = y ↔
    classPull (isSmooth_levelToKernel I k) (mapClosed (isSmooth_levelToKernel I k)
        (respectsClosed_openPreimage _ _)
          (twistIso (constantIso F (isSmooth_levelToKernel I k) ℓ) b).hom) z =
      classPull (isSmooth_levelMap I k)
        ((twistIso (constantIso F (isSmooth_levelMap I k) ℓ) b).hom ≫
          (toClosed F ℤ_[ℓ] (openPreimage (levelToKernel I k)
            (levelOpen k (injective_letterCorner μ w) 1 (fun t ↦ I t) 1))).app
              (constantTwist F ℓ ((levelCut I).cell k) b)) y :=
  exists_classEquiv _ _ _ (e := levelClass I F ℓ b) (closedPull_levelToKernel I b)
    (injective_restrictPull_levelMap c I b) s

end Level

end FurtherNotions.WebsterWilliamson
