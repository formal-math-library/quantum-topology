/-
Composition with the forgetful 1-morphism of the free augmented object is full.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Anisotropy.Grouplike
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Receive

/-!
# The free augmented object and the orbit of the unit

Let a commutative monad `A` on the unit be split through `z`, with `g : z ⟶ I` the forgetful
1-morphism, and let `J` be the free augmented object on `z`. Between compatible 1-morphisms into
`J` every 2-morphism after composition with `g` comes from one before it. Hence the multiplicity
of an endomorphism `γ` of the unit in `A` is at most that of the orbit of `γ` at `J` in the
identity of `J`, and every nonzero endomorphism of `J` receives a nonzero 2-morphism from an
orbit.

* `HigherFusion.Reduction.Splitting.exists_whiskerRight_eq`: 2-morphisms linear for the actions
  are composites with the forgetful 1-morphism.
* `HigherFusion.Reduction.exists_whiskerRight_eq_freeAlg`: fullness at the free augmented object.
* `HigherFusion.Reduction.finrank_hom_le_finrank_orbit`: the multiplicities.
* `HigherFusion.Reduction.exists_orbit_to_ne_zero`: orbits generate the endomorphisms of `J`.
-/

universe w₀ w v u

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

namespace Splitting

variable {D : Type u} [Bicategory.{w, v} D] {X Z : D} {tX : X ⟶ X} {μX : tX ≫ tX ⟶ tX}
  {ηX : 𝟙 X ⟶ tX} (S : Splitting μX ηX Z)

/-- A 2-morphism commuting with the actions is a composite with the forgetful 1-morphism. -/
theorem exists_whiskerRight_eq {W : D} {p q : W ⟶ Z} (ψ : p ≫ S.G ⟶ q ≫ S.G)
    (h : ψ ▷ tX ≫ (α_ q S.G tX).hom ≫ q ◁ S.act = (α_ p S.G tX).hom ≫ p ◁ S.act ≫ ψ) :
    ∃ χ : p ⟶ q, χ ▷ S.G = ψ := by
  refine ⟨(ρ_ p).inv ≫ p ◁ S.s ≫ (α_ _ _ _).inv ≫ ψ ▷ S.F ≫ (α_ _ _ _).hom ≫ q ◁ S.r ≫
    (ρ_ q).hom, ?_⟩
  calc _ = 𝟙 _ ⊗≫ p ◁ S.s ▷ S.G ⊗≫ ψ ▷ (S.F ≫ S.G) ⊗≫ q ◁ S.G ◁ (S.e.hom ≫ S.e.inv) ⊗≫
        q ◁ S.r ▷ S.G ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ p ◁ S.s ▷ S.G ⊗≫ (ψ ▷ (S.F ≫ S.G) ≫ (q ≫ S.G) ◁ S.e.hom) ⊗≫
        q ◁ S.act ⊗≫ 𝟙 _ := by unfold act; bicategory
    _ = 𝟙 _ ⊗≫ p ◁ S.lift ⊗≫ (ψ ▷ tX ≫ (α_ q S.G tX).hom ≫ q ◁ S.act) := by
      rw [← whisker_exchange]; unfold lift; bicategory
    _ = p ◁ (S.lift ≫ S.act) ≫ ψ := by rw [h]; bicategory
    _ = _ := by rw [S.lift_act]; simp

/-- A 2-morphism into the monad is determined by the action it induces on `G`. -/
theorem whiskerLeft_act_injective (hη : ηX ▷ tX ≫ μX = (λ_ tX).hom) {γ : X ⟶ X} {φ φ' : γ ⟶ tX}
    (h : S.G ◁ φ ≫ S.act = S.G ◁ φ' ≫ S.act) : φ = φ' := by
  have key : ∀ x : γ ⟶ tX, x = (λ_ γ).inv ≫ S.u ▷ γ ≫ (α_ S.F S.G γ).hom ≫
      S.F ◁ (S.G ◁ x ≫ S.act) ≫ S.e.hom := by
    intro x
    symm
    calc _ = (λ_ γ).inv ≫ (S.u ▷ γ ≫ (S.F ≫ S.G) ◁ x) ≫
          ((α_ S.F S.G tX).hom ≫ S.F ◁ S.act ≫ S.e.hom) := by bicategory
      _ = (λ_ γ).inv ≫ 𝟙 X ◁ x ≫ ((S.u ≫ S.e.hom) ▷ tX ≫ μX) := by
        rw [← whisker_exchange, S.free]
        simp only [comp_whiskerRight, Category.assoc]
      _ = _ := by rw [S.u_e, hη]; simp
  rw [key φ, h, ← key φ']

/-- A natural 2-morphism after compatible 1-morphisms is linear, hence a composite with the
forgetful 1-morphism. -/
theorem exists_whiskerRight_eq_of_natural {W : D} {tW : W ⟶ W} {tZ : Z ⟶ Z} {εW : tW ⟶ 𝟙 W}
    {εZ : tZ ⟶ 𝟙 Z} {σG : S.G ≫ tX ≅ tZ ≫ S.G} (hG : leftAct σG εZ = S.act) {p q : W ⟶ Z}
    {σp : p ≫ tZ ≅ tW ≫ p} {σq : q ≫ tZ ≅ tW ≫ q} (hp : Compat εW εZ σp)
    (hq : Compat εW εZ σq) {ψ : p ≫ S.G ⟶ q ≫ S.G}
    (hψ : IsNatural (pasteSquare σp σG) (pasteSquare σq σG) ψ) :
    ∃ χ : p ⟶ q, χ ▷ S.G = ψ := by
  refine S.exists_whiskerRight_eq ψ ?_
  have h : leftAct (pasteSquare σp σG) εW ≫ ψ =
      ψ ▷ tX ≫ leftAct (pasteSquare σq σG) εW := by
    unfold leftAct
    rw [← Category.assoc (ψ ▷ tX), hψ]
    simp only [Category.assoc]
    rw [whisker_exchange_assoc, leftUnitor_naturality]
  rw [leftAct_pasteSquare σG hp, leftAct_pasteSquare σG hq, hG, Category.assoc] at h
  exact h.symm

end Splitting

variable {M : Type u} [Bicategory.{w, v} M] (MC : MonoidalBicategory M)
  {A : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit} (μ : A ≫ A ⟶ A)
  (η : 𝟙 MC.tensorUnit.unit ⟶ A) {z : M} (Sp : Splitting μ η z)
  (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)
  (hcomm : (MC.tensorUnit.endSwap θ A A).hom ≫ μ = μ)

/-- **Between compatible 1-morphisms into the free augmented object, composition with its
forgetful 1-morphism is full.** -/
theorem exists_whiskerRight_eq_freeAlg {m : (endMonad MC.toTensorAssociator μ η).Alg}
    {x y : m ⟶ freeAlg MC.tensorUnit μ η Sp θ hcomm} (ψ : x.1 ≫ Sp.G ⟶ y.1 ≫ Sp.G) :
    ∃ χ : x.1 ⟶ y.1, χ ▷ Sp.G = ψ := by
  let T := endMonad MC.toTensorAssociator μ η
  let P := partialObj MC.tensor MC.tensorUnit.unit
  let S' := unitSplitting MC.tensorUnit μ η Sp θ
  let i : P.map x.1 ≫ P.map Sp.G ⟶ P.map y.1 ≫ P.map Sp.G :=
    (P.mapComp x.1 Sp.G).inv ≫ P.map₂ ψ ≫ (P.mapComp y.1 Sp.G).hom
  have hn : IsNatural (pasteSquare (T.t.naturality x.1) (T.t.naturality Sp.G))
      (pasteSquare (T.t.naturality y.1) (T.t.naturality Sp.G)) i :=
    (T.isNatural_mapComp x.1 Sp.G).inv.comp
      ((T.isNatural_map₂ ψ).comp (T.isNatural_mapComp y.1 Sp.G))
  obtain ⟨χ', hχ'⟩ := S'.exists_whiskerRight_eq_of_natural
    (σG := T.t.naturality Sp.G) (freeAlg_leftAct MC.tensorUnit μ η Sp θ hcomm) x.2 y.2 hn
  have hE := isEquivalence_partialObj_mapFunctor MC
  obtain ⟨χ, hχ⟩ := (P.mapFunctor m.obj z).map_surjective χ'
  refine ⟨χ, (P.mapFunctor m.obj MC.tensorUnit.unit).map_injective ?_⟩
  change P.map₂ (χ ▷ Sp.G) = P.map₂ ψ
  have hχ₂ : P.map₂ χ ▷ P.map Sp.G = i := (congrArg (· ▷ _) hχ).trans hχ'
  refine (P.map₂_whisker_right χ Sp.G).trans ?_
  refine (congrArg (fun t => _ ≫ t ≫ _) hχ₂).trans ?_
  simp [i]

variable {k : Type w₀} [Field k] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M]

/-- **An endomorphism of the unit has at most as many morphisms to `A` as its orbit at the free
augmented object has to the identity.** -/
theorem finrank_hom_le_finrank_orbit (hη : η ▷ A ≫ μ = (λ_ A).hom)
    (γ : EndMonoidal MC.tensorUnit.unit) :
    Module.finrank k (γ ⟶ A) ≤ Module.finrank k
      ((orbitFunctor (algModule MC μ η) (freeAlg MC.tensorUnit μ η Sp θ hcomm)).obj γ ⟶
        𝟙 (freeAlg MC.tensorUnit μ η Sp θ hcomm)) := by
  let J := freeAlg MC.tensorUnit μ η Sp θ hcomm
  let x : J ⟶ J := (orbitFunctor (algModule MC μ η) J).obj γ
  let x₀ : z ⟶ z := x.1
  let e : Sp.G ≫ γ ≅ x₀ ≫ Sp.G := compUnitIso θ Sp.G γ
  let F : (γ ⟶ A) →ₗ[k] (x₀ ≫ Sp.G ⟶ 𝟙 z ≫ Sp.G) :=
    { toFun := fun φ => e.inv ≫ (Sp.G ◁ φ ≫ Sp.act) ≫ (λ_ Sp.G).inv
      map_add' := fun φ φ' => by
        simp [LocallyLinear.whiskerLeft_add k, Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun c φ => by
        simp [LocallyLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul] }
  have hF : Function.Injective F := fun φ φ' h => Sp.whiskerLeft_act_injective hη
    ((cancel_mono _).1 ((cancel_epi _).1 h))
  let W : (x₀ ⟶ 𝟙 z) →ₗ[k] (x₀ ≫ Sp.G ⟶ 𝟙 z ≫ Sp.G) :=
    { toFun := fun χ => χ ▷ Sp.G
      map_add' := fun χ χ' => LocallyLinear.add_whiskerRight (k := k) χ χ' Sp.G
      map_smul' := fun c χ => LocallyLinear.smul_whiskerRight (k := k) c χ Sp.G }
  have hW : Function.Surjective W := fun ψ =>
    exists_whiskerRight_eq_freeAlg MC μ η Sp θ hcomm (x := x) (y := 𝟙 J) ψ
  have := (LocallyLinear.homFinite (k := k) z MC.tensorUnit.unit).finiteDimensional_hom
    (x₀ ≫ Sp.G) (𝟙 z ≫ Sp.G)
  have := (LocallyLinear.homFinite (k := k) z z).finiteDimensional_hom x₀ (𝟙 z)
  calc Module.finrank k (γ ⟶ A) ≤ Module.finrank k (x₀ ≫ Sp.G ⟶ 𝟙 z ≫ Sp.G) :=
        LinearMap.finrank_le_finrank_of_injective hF
    _ ≤ Module.finrank k (x₀ ⟶ 𝟙 z) := by
      exact W.finrank_le_finrank_of_surjective hW
    _ = _ := rfl

include k in
/-- **A nonzero endomorphism of the free augmented object receives a nonzero 2-morphism from an
orbit of the unit.** -/
theorem exists_orbit_to_ne_zero (Y : freeAlg MC.tensorUnit μ η Sp θ hcomm ⟶
      freeAlg MC.tensorUnit μ η Sp θ hcomm) (hY : 𝟙 Y ≠ 0) :
    ∃ (γ : EndMonoidal MC.tensorUnit.unit) (χ : (orbitFunctor (algModule MC μ η)
      (freeAlg MC.tensorUnit μ η Sp θ hcomm)).obj γ ⟶ Y), χ ≠ 0 := by
  let J := freeAlg MC.tensorUnit μ η Sp θ hcomm
  let y : z ⟶ z := Y.1
  let γ : EndMonoidal MC.tensorUnit.unit := Sp.F ≫ y ≫ Sp.G
  let x : J ⟶ J := (orbitFunctor (algModule MC μ η) J).obj γ
  let x₀ : z ⟶ z := x.1
  let e : Sp.G ≫ γ ≅ x₀ ≫ Sp.G := compUnitIso θ Sp.G γ
  obtain ⟨χ, hχ⟩ := exists_whiskerRight_eq_freeAlg MC μ η Sp θ hcomm (x := x) (y := Y)
    (e.inv ≫ (α_ _ _ _).inv ≫ Sp.r ▷ (y ≫ Sp.G) ≫ (λ_ _).hom : x₀ ≫ Sp.G ⟶ y ≫ Sp.G)
  refine ⟨γ, χ, fun h0 => hY (show 𝟙 y = 0 from Sp.eq_of_whiskerRight ?_)⟩
  have := postcomp_additive k z (b := z) Sp.G
  have hzero : ∀ p q : z ⟶ z, (0 : p ⟶ q) ▷ Sp.G = 0 := fun p q =>
    (postcomp z Sp.G).map_zero p q
  have hz : Sp.r ▷ (y ≫ Sp.G) ≫ (λ_ _).hom = 0 := by
    have h1 : (0 : x₀ ⟶ y) ▷ Sp.G =
        e.inv ≫ (α_ _ _ _).inv ≫ Sp.r ▷ (y ≫ Sp.G) ≫ (λ_ _).hom :=
      (congrArg (· ▷ Sp.G) h0.symm).trans hχ
    rw [hzero] at h1
    simpa using (congrArg (fun t => (α_ _ _ _).hom ≫ e.hom ≫ t) h1).symm
  calc 𝟙 y ▷ Sp.G = (λ_ (y ≫ Sp.G)).inv ≫ (Sp.s ≫ Sp.r) ▷ (y ≫ Sp.G) ≫ (λ_ _).hom := by
        rw [Sp.s_r]; simp
    _ = 0 := by rw [comp_whiskerRight, Category.assoc, hz, comp_zero, comp_zero]
    _ = (0 : y ⟶ y) ▷ Sp.G := (hzero y y).symm

end HigherFusion.Reduction

end
