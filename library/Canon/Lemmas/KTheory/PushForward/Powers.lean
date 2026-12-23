/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.ExteriorProduct
import Canon.Lemmas.KTheory.PushForward.MiddleExchange
import Canon.Lemmas.KTheory.PushForward.ProductsAlong
import Canon.Lemmas.KTheory.PushForward.PointTwistings
import Canon.KTheory.TwistingPower.Product
import Canon.Lemmas.KTheory.PushForward.CircleBlocks
import Canon.Lemmas.FurtherNotions.TwistedDegree.Pullback
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.FramesProduct
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.Pullback
import Canon.Lemmas.FurtherProofs.PushForward.Localise.Basic
import Canon.Lemmas.FurtherProofs.PushPull.Powers

/-!
# Powers of a multiple of a twisting

The exterior powers of a twisting `τ` of a group, multiplied with twistings of points, are the
powers of a multiple `τ'` of `τ`, and products of classes correspond.

## Main results

* `KTheory.exists_power`: the powers of a multiple.
-/

open Topology

noncomputable section

namespace KTheory

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

namespace CompactOperatorBundle

/-- Where the constant function one is a section, its class is that of the trivial representation,
if a frame is invariant. -/
theorem isSplitRepresentationClass_oneClass {Γ Y Q : Type*} [Group Γ] [TopologicalSpace Γ]
    [TopologicalSpace Y] [Unique Y] [MulAction Γ Y] [ContinuousSMul Γ Y] [TopologicalSpace Q]
    [MulAction Γ Q] (σ : CompactOperatorBundle Γ Y ℂ Q) (h : σ.IsSection 1) {p : Q}
    (hp : ∀ g : Γ, g • p = p) :
    σ.IsSplitRepresentationClass (1 : Γ →* Matrix (Fin 1) (Fin 1) ℂ) (σ.oneClass h) := by
  have hsum : ∀ (x : Fin 1 → ℂ) (i : Fin 1), ∑ j, ((σ.oneIdempotent h).matrix i j).snd.1 p (x j) =
      x i := fun x i => by
    obtain rfl := Subsingleton.elim (0 : Fin 1) i
    exact Fin.sum_univ_one _
  refine ⟨p, 1, σ.oneIdempotent h, LinearMap.id, fun v => continuous_const, fun g => ?_,
    fun i j => rfl, rfl, Function.injective_id, ?_, fun g w i => ?_⟩
  · rw [hp, MonoidHom.one_apply, σ.act_one]
  · exact congrArg Set.range (funext fun x => funext fun i => (hsum x i).symm)
  · obtain rfl := Subsingleton.elim (0 : Fin 1) i
    change (1 : Matrix (Fin 1) (Fin 1) ℂ).mulVec w 0 =
      ∑ j : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 j • w j
    rw [Matrix.one_mulVec, Fin.sum_univ_one, Matrix.one_apply_eq, one_smul]

/-- **The algebra of a one-dimensional space is a unit** for products of twistings of points. -/
theorem nonempty_pairing_unit {Γ Y Z Z' K A B : Type} [Group Γ] [TopologicalSpace Γ]
    [TopologicalSpace Y] [Subsingleton Y] [MulAction Γ Y] [ContinuousSMul Γ Y] [TopologicalSpace Z]
    [Subsingleton Z] [MulAction Γ Z] [ContinuousSMul Γ Z] [TopologicalSpace Z'] [MulAction Γ Z']
    [ContinuousSMul Γ Z'] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [Nontrivial K] [TopologicalSpace A] [MulAction Γ A] [TopologicalSpace B] [MulAction Γ B]
    (α : CompactOperatorBundle Γ Y ℂ A) {a : A} (ha : ∀ g : Γ, g • a = a)
    (β : CompactOperatorBundle Γ Z K B) (i : EquivariantMap Γ Z' Z)
    (f : EquivariantMap Γ (Y × Z') Z) :
    Nonempty (Pairing α (β.pullback i) β f) := by
  have := subsingleton_frame_complex
  obtain ⟨F, hF, -⟩ := exists_isBundleMap_of_smul_eq α (trivialTwisting Γ Y ℂ) ha
    (q' := (α.proj a, Frame.one)) (fun g => Prod.ext (Subsingleton.elim _ _)
      (Subsingleton.elim _ _)) id
  let e : EquivariantMap Γ (Z' × Y) (Z' × Y) := ⟨ContinuousMap.id _, fun _ _ => rfl⟩
  exact ⟨(((β.scalarPairing (V := Y) i).exchange (f' := EquivariantMap.flip e) fun _ _ =>
    rfl).mapSource
    hF (β.pullback i).isBundleMap_id (f' := EquivariantMap.flip e) fun _ => rfl).mapTarget
      (β.isBundleMap_pullback (compFst (V := Y) i)) fun _ => Subsingleton.elim _ _⟩

section suspension

variable {Γ X H P : Type*} [Group Γ] [TopologicalSpace Γ] {G : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (τ : CompactOperatorBundle G X H P) (φ : Γ →ₜ* G) (d : ℕ)

/-- The suspension of a twisting read for another group maps to that of the twisting. -/
theorem isBundleMapAlong_suspension : IsBundleMapAlong φ.toMonoidHom ((τ.along φ).suspension d)
    (τ.suspension d) (fun y => (y.1.out, WithTrivialAction.mk y.2.out))
    (fun q => ⟨((q.1.1.1.out, WithTrivialAction.mk q.1.1.2.out), q.1.2.out), q.2⟩) :=
  FurtherNotions.TwistedDegree.isBundleMapAlong_out (IsBundleMap.suspension (τ := τ) (σ := τ.along φ)
    (f := id) (F := id) ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      continuous_id d)

variable [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup Γ] [CompactSpace Γ]

/-- The restriction of a class to another group, as a pull-back. -/
theorem val_alongClass (x : τ.TwistedKDegree d) : (τ.alongClass φ d x).val =
    (τ.isBundleMapAlong_suspension φ d).pullClass isProperMap_id φ.continuous x.val :=
  FurtherNotions.TwistedDegree.k0Map_eq_pullClass (IsBundleMap.suspension (τ := τ) (σ := τ.along φ)
    (f := id) (F := id) ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      continuous_id d) (isProperMap_id.prodMap isProperMap_id) x.val

end suspension

/-- The suspension of the product of a twisting with one of a point. -/
abbrev Pairing.suspension {G X Y H₁ H₂ H P Q P' : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [Nontrivial H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [Nontrivial H₂] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
    [TopologicalSpace P'] [MulAction G P'] {τ : CompactOperatorBundle G X H₁ P}
    {σ : CompactOperatorBundle G Y H₂ Q} {τ' : CompactOperatorBundle G X H P'}
    (ν : Pairing τ σ τ' EquivariantMap.fst) (d : ℕ) :
    Pairing (τ.suspension d) σ (τ'.suspension d) EquivariantMap.fst :=
  ν.comap (EquivariantMap.fst : EquivariantMap G (Suspended G X d) X)

end CompactOperatorBundle

open CompactOperatorBundle

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **The powers of a multiple** `τ'` of a twisting `τ` are multiples of the powers of `τ` by
twistings of points with invariant frames, and products of classes correspond. -/
theorem exists_power (τ : Twisting G (Conjugation G)) {K P' Q : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] [TopologicalSpace P'] [MulAction G P']
    [TopologicalSpace Q] [MulAction G Q] {τ' : CompactOperatorBundle G (Conjugation G) K P'}
    {κ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q}
    (ν : CompactOperatorBundle.Pairing τ.bundle κ τ' EquivariantMap.fst) {q : Q}
    (hq : ∀ g : G, g • q = q) {c : equivariantK0 κ.action}
    (hc : κ.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c)
    {T : K →ₗ[ℂ] K →ₗ[ℂ] K}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (Set.range fun q : K × K => T q.1 q.2)).topologicalClosure = ⊤) {d : ℕ}
    (T' : ConjugationTwisting.PowerSystem τ' d) (k : ℕ) :
    ∃ (R : Type) (_ : TopologicalSpace R) (_ : MulAction (Fin k → G) R)
      (σ : CompactOperatorBundle (Fin k → G) (WithTrivialAction (Fin k → G) PUnit.{1}) K R) (r : R)
      (e : equivariantK0 σ.action)
      (ρ : CompactOperatorBundle.Pairing ((τ.power k).bundle.suspension (d * k)) σ (T'.twisting k)
        ((circlesMap G d k).compMap EquivariantMap.fst)),
      (∀ g : Fin k → G, g • r = r) ∧
      σ.IsSplitRepresentationClass (1 : (Fin k → G) →* Matrix (Fin 1) (Fin 1) ℂ) e ∧
      ∀ (x : Fin k → τ.bundle.TwistedKDegree d) (x' : Fin k → τ'.TwistedKDegree d),
        (∀ i, (ν.suspension d).IsProduct (x i).val c (x' i).val) →
        ∀ z, T'.IsPowerClass k x' z → ρ.IsProduct (τ.powerProduct d k x).val e z.val := by
  have hk : ∀ k, IsHomeomorph ((circlesMap G d k).compMap EquivariantMap.fst :
      EquivariantMap (Fin k → G) (_ × WithTrivialAction (Fin k → G) PUnit.{1}) _).1 := fun k =>
    (isHomeomorph_circlesMap G d k).comp (Homeomorph.prodUnique _ _).isHomeomorph
  induction k with
  | zero =>
    have : Unique (CirclePower G d 0) := Pi.uniqueOfIsEmpty _
    have : Subsingleton (Suspended (Fin 0 → G) (Fin 0 → Conjugation G) (d * 0)) :=
      (isHomeomorph_circlesMap G d 0).injective.subsingleton
    have : Unique (Suspended (Fin 0 → G) (Fin 0 → Conjugation G) (d * 0)) :=
      ⟨⟨(default, WithTrivialAction.mk 0)⟩, fun _ => Subsingleton.elim _ _⟩
    let i : EquivariantMap (Fin 0 → G) (WithTrivialAction (Fin 0 → G) PUnit.{1})
        (CirclePower G d 0) :=
      ⟨⟨fun _ => default, continuous_const⟩, fun _ _ => Subsingleton.elim _ _⟩
    have hg : ∀ {S : Type} [MulAction (Fin 0 → G) S] (g : Fin 0 → G) (s : S), g • s = s :=
      fun g s => by rw [Subsingleton.elim g 1, one_smul]
    obtain ⟨a, -⟩ := ((τ.power 0).bundle.suspension (d * 0)).surjective_proj default
    obtain ⟨r, -⟩ := ((T'.twisting 0).pullback i).surjective_proj default
    obtain ⟨ρ⟩ := nonempty_pairing_unit ((τ.power 0).bundle.suspension (d * 0)) (a := a)
      (fun g => hg g a) (T'.twisting 0) i ((circlesMap G d 0).compMap EquivariantMap.fst)
    obtain ⟨e, he, -⟩ := ((T'.twisting 0).pullback i).existsUnique_isSplitRepresentationClass
      (1 : (Fin 0 → G) →* Matrix (Fin 1) (Fin 1) ℂ) continuous_const
    refine ⟨_, _, _, (T'.twisting 0).pullback i, r, e, ρ, fun g => hg g r, he,
      fun x x' _ z hz => ?_⟩
    have h₁ : ((τ.power 0).bundle.suspension (d * 0)).IsSplitRepresentationClass
        (1 : (Fin 0 → G) →* Matrix (Fin 1) (Fin 1) ℂ) (τ.powerProduct d 0 x).val :=
      isSplitRepresentationClass_oneClass _ _ (p := a) fun g => hg g a
    obtain ⟨z', hz', hr'⟩ := ρ.exists_isProduct_one (hk 0) h₁ he
    obtain rfl := ((T'.twisting 0).existsUnique_isSplitRepresentationClass
      (1 : (Fin 0 → G) →* Matrix (Fin 1) (Fin 1) ℂ) continuous_const).unique hr' hz
    exact hz'
  | succ k ih =>
    obtain ⟨R, _, _, σ, r, e, ρ, hr, he, hρ⟩ := ih
    let φ := powerHom G (Fin.castSucc (n := k))
    let ψ := factorHom G (Fin.last k)
    let m : EquivariantMap (Fin (k + 1) → G) (Along φ (WithTrivialAction (Fin k → G) PUnit.{1}) ×
        Along ψ (WithTrivialAction G PUnit.{1})) (WithTrivialAction (Fin (k + 1) → G) PUnit.{1}) :=
      ⟨⟨fun _ => default, continuous_const⟩, fun _ _ => Subsingleton.elim _ _⟩
    have hm : IsHomeomorph m.1 :=
      (Homeomorph.prodUnique _ (WithTrivialAction G PUnit.{1})).isHomeomorph
    obtain ⟨R', _, _, σ', ⟨κ'⟩⟩ := exists_pairing_of_tensor (σ.along φ) (κ.along ψ) hT hd m hm
    have he' := he.pullClass (σ.isBundleMapAlong_along φ) isProperMap_id φ.continuous
    have hc' := hc.pullClass (κ.isBundleMapAlong_along ψ) isProperMap_id ψ.continuous
    obtain ⟨e', hee, he''⟩ := κ'.exists_isProduct_one hm he' hc'
    let g₁ : EquivariantMap (Fin (k + 1) → G) (Suspended (Fin (k + 1) → G)
        (Along φ (Fin k → Conjugation G)) (d * k) ×
          Along φ (WithTrivialAction (Fin k → G) PUnit.{1})) (Along φ (CirclePower G d k)) :=
      ⟨⟨fun y => Along.mk φ ((circlesMap G d k).1 (y.1.1.out, WithTrivialAction.mk y.1.2.out)),
        (circlesMap G d k).1.continuous.comp continuous_fst⟩, fun _ _ => rfl⟩
    let g₂ : EquivariantMap (Fin (k + 1) → G) (Suspended (Fin (k + 1) → G)
        (Along ψ (Conjugation G)) d × Along ψ (WithTrivialAction G PUnit.{1}))
        (Along ψ (Suspended G (Conjugation G) d)) :=
      ⟨⟨fun y => Along.mk ψ (y.1.1.out, WithTrivialAction.mk y.1.2.out), continuous_fst⟩,
        fun _ _ => rfl⟩
    let ν₁ := ρ.along (f' := g₁) ((τ.power k).bundle.isBundleMapAlong_suspension φ (d * k))
      (σ.isBundleMapAlong_along φ) fun _ => rfl
    let ν₂ := (ν.suspension d).along (f' := g₂) (τ.bundle.isBundleMapAlong_suspension ψ d)
      (κ.isBundleMapAlong_along ψ) fun _ => rfl
    have hf : IsHomeomorph ((Twisting.snocMap G (Conjugation G) k).suspended (d * k) d).1 :=
      ((Twisting.isHomeomorph_snocMap k).prodMap
        EuclideanSpace.finAddEquivProd.symm.toHomeomorph.isHomeomorph).comp
          (Homeomorph.prodProdProdComm _ _ _ _).isHomeomorph
    obtain ⟨ρ', hρ'⟩ := Pairing.exists_middleExchange hf
      (FurtherProofs.PushPull.isHomeomorph_snocMap d k)
      (g₁ := g₁) ((isHomeomorph_circlesMap G d k).comp (Homeomorph.prodUnique _ _).isHomeomorph)
      (g₂ := g₂) (Homeomorph.prodUnique _ _).isHomeomorph hm (hk (k + 1)) (fun x₁ x₂ _ _ => by
        refine funext fun i => ?_
        change (Fin.snoc (α := fun _ => Conjugation G) x₁.1.out x₂.1.out i, WithTrivialAction.mk
          (vectorBlocks d (k + 1) (EuclideanSpace.finAddEquivProd.symm (x₁.2.out, x₂.2.out)) i)) =
          Fin.snoc (α := fun _ => Suspended G (Conjugation G) d) (fun j => (x₁.1.out j,
            WithTrivialAction.mk (vectorBlocks d k x₁.2.out j)))
              (x₂.1.out, WithTrivialAction.mk x₂.2.out) i
        rw [vectorBlocks_symm_prod]
        induction i using Fin.lastCases with
        | last => simp only [Fin.snoc_last]
        | cast i => simp only [Fin.snoc_castSucc])
      ((τ.powerPairing k).suspended (d * k) d) (T'.pairing k) ν₁ ν₂ κ'
    refine ⟨R', _, _, σ', κ'.frame (Along.mk φ r) (Along.mk ψ q), e', ρ', fun g => ?_, he'',
      fun x x' hx z hz => ?_⟩
    · exact (κ'.frame_smul g (Along.mk φ r) (Along.mk ψ q)).symm.trans
        (congrArg₂ κ'.frame (hr (φ g)) (hq (ψ g)))
    · obtain ⟨w, hw, hz⟩ := hz
      have p₁ := (hρ (Fin.init x) (Fin.init x') (fun i => hx i.castSucc) w hw).pullClass
        φ.continuous ((τ.power k).bundle.isBundleMapAlong_suspension φ (d * k)) isProperMap_id
        (σ.isBundleMapAlong_along φ) isProperMap_id ((T'.twisting k).isBundleMapAlong_along φ)
        isProperMap_id (hk k) (μ' := ν₁) rfl rfl fun _ _ => rfl
      have p₂ := (hx (Fin.last k)).pullClass ψ.continuous
        (τ.bundle.isBundleMapAlong_suspension ψ d) isProperMap_id
        (κ.isBundleMapAlong_along ψ) isProperMap_id ((τ'.suspension d).isBundleMapAlong_along ψ)
        isProperMap_id (Homeomorph.prodUnique _ _).isHomeomorph (μ' := ν₂) rfl rfl fun _ _ => rfl
      have hp : ((τ.powerPairing k).suspended (d * k) d).IsProduct
          ((τ.power k).bundle.alongClass φ (d * k) (τ.powerProduct d k (Fin.init x))).val
          (τ.bundle.alongClass ψ d (x (Fin.last k))).val (τ.powerProduct d (k + 1) x).val :=
        ((τ.powerPairing k).suspended (d * k) d).isProduct_exteriorProduct hf
          ((τ.power k).bundle.alongClass φ (d * k) (τ.powerProduct d k (Fin.init x)))
          (τ.bundle.alongClass ψ d (x (Fin.last k)))
      rw [← val_alongClass] at p₁ p₂
      rw [← pullClass_along, ← pullClass_along] at hz
      exact hρ' hp p₁ p₂ hee hz

end KTheory
