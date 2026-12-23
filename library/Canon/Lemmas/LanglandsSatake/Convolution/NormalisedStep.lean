/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.ClassTransport
import Canon.Lemmas.LanglandsSatake.Convolution.PushedEffect

/-!
# The step of the transition, normalised at a point

Let `p` be universal classes `G P ⟶ F` and `κ : F ⟶ F'` classes restricting to a point, through
which every class into `F'` factors.  Let `τ : G H ⟶ I` and `σ : R ⟶ I` be the retraction classes
of the slice at the point and `c : R ⟶ F'` the classes of the point.  Then one natural isomorphism
`P ≅ Φ ⋙ H` makes `p` followed by `κ` move a pushed class `γ · H z` to the product of the class of
the point and `z`.

## Main results

* `LanglandsSatake.exists_natural_iso_comp_eq`
* `LanglandsSatake.exists_normalised_step`
-/

noncomputable section

universe w w₁ w₂ v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits Abelian

namespace LanglandsSatake

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A]
  {S : Type u₂} [Category.{v₂} S] [Abelian S] [HasExt.{w₂} S]
  (k : Type*) [Field k] [Linear k A] {J : Type u₃} [Category.{v₃} J] (Φ : J ⥤ A)
  (R : A ⥤ S) [R.Additive] (I : A ⥤ S) (F' : A ⥤ S) {d' : ℕ}
  (σ : ∀ M, Ext.{w₂} (R.obj M) (I.obj M) d')
  (c : ∀ M, Ext.{w₂} (R.obj M) (F'.obj M) d')

omit [HasExt.{w} A] in
/-- **The values of the classes of the point are those of the retraction, naturally.** -/
theorem exists_natural_iso_comp_eq [∀ j, FiniteDimensional k (Φ.obj j ⟶ Φ.obj j)]
    (hσ : ∀ {M N : A} (f : M ⟶ N), (Ext.mk₀ (R.map f)).comp (σ N) (zero_add d') =
      (σ M).comp (Ext.mk₀ (I.map f)) (add_zero d'))
    (hσb : ∀ i j, Function.Bijective fun g : Φ.obj i ⟶ Φ.obj j =>
      (Ext.mk₀ (R.map g)).comp (σ (Φ.obj j)) (zero_add d'))
    (hc : ∀ {M N : A} (f : M ⟶ N), (Ext.mk₀ (R.map f)).comp (c N) (zero_add d') =
      (c M).comp (Ext.mk₀ (F'.map f)) (add_zero d'))
    (hcinj : ∀ j, Function.Injective fun z : Φ.obj j ⟶ Φ.obj j =>
      (Ext.mk₀ (R.map z)).comp (c (Φ.obj j)) (zero_add d'))
    (θ : ∀ j, F'.obj (Φ.obj j) ≅ I.obj (Φ.obj j))
    (hfull : ∀ i j, Function.Surjective fun f : Φ.obj i ⟶ Φ.obj j => I.map f) :
    ∃ θ' : Φ ⋙ F' ≅ Φ ⋙ I,
      ∀ j, (c (Φ.obj j)).comp (Ext.mk₀ (θ'.hom.app j)) (add_zero d') = σ (Φ.obj j) := by
  choose t ht using fun j => exists_iso_comp_eq k (σ (Φ.obj j)) (c (Φ.obj j)) hσ (hσb j j)
    (hcinj j) (θ j)
  refine ⟨NatIso.ofComponents t fun {i j} f => ?_, ht⟩
  obtain ⟨g, hg⟩ := hfull i j ((t i).inv ≫ F'.map (Φ.map f) ≫ (t j).hom)
  dsimp only at hg
  suffices h : g = Φ.map f by
    rw [h] at hg
    simp only [Functor.comp_map]
    rw [hg, Iso.hom_inv_id_assoc]
  refine (hσb i j).1 ?_
  dsimp only
  rw [hσ g, hg, ← Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀, ← ht i,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id,
    Ext.mk₀_id_comp, ← Ext.comp_assoc_of_third_deg_zero, ← hc,
    Ext.comp_assoc_of_third_deg_zero, ht j]

variable [EnoughInjectives A] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  [I.Additive] [PreservesFiniteLimits I] [PreservesFiniteColimits I]
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  {T : Type u₁} [Category.{v₁} T] [Abelian T] [HasExt.{w₁} T] [Linear k T]
  (G : T ⥤ S) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (H : A ⥤ T) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (P : J ⥤ T) (F : J ⥤ S) {n m d e : ℕ}

/-- **The normalised step.** -/
theorem exists_normalised_step [∀ j, FiniteDimensional k (Φ.obj j ⟶ Φ.obj j)]
    [∀ j, FiniteDimensional k (H.obj (Φ.obj j) ⟶ H.obj (Φ.obj j))]
    -- the universal classes of the product and their restriction to the point
    (p : ∀ j, Ext.{w₂} (G.obj (P.obj j)) (F.obj j) n)
    (κ : ∀ j, Ext.{w₂} (F.obj j) (F'.obj (Φ.obj j)) m) (hnm : n + m = d)
    (hp : ∀ j, Function.Surjective fun g : H.obj (Φ.obj j) ⟶ P.obj j =>
      (Ext.mk₀ (G.map g)).comp (p j) (zero_add n))
    (hpn : ∀ {i j : J} (f : i ⟶ j), (Ext.mk₀ (G.map (P.map f))).comp (p j) (zero_add n) =
      (p i).comp (Ext.mk₀ (F.map f)) (add_zero n))
    (hκn : ∀ {i j : J} (f : i ⟶ j), (Ext.mk₀ (F.map f)).comp (κ j) (zero_add m) =
      (κ i).comp (Ext.mk₀ (F'.map (Φ.map f))) (add_zero m))
    (hlift : ∀ (j : J) (χ : Ext.{w₂} (G.obj (H.obj (Φ.obj j))) (F'.obj (Φ.obj j)) d),
      ∃ φ : Ext.{w₂} (G.obj (H.obj (Φ.obj j))) (F.obj j) n, φ.comp (κ j) hnm = χ)
    (hiso : ∀ j, Nonempty (P.obj j ≅ H.obj (Φ.obj j)))
    -- the retraction classes of the slice
    (hd : Even d) (τ : ∀ M, Ext.{w₂} (G.obj (H.obj M)) (I.obj M) d)
    (hτ : ∀ {M N : A} (f : M ⟶ N), (Ext.mk₀ (G.map (H.map f))).comp (τ N) (zero_add d) =
      (τ M).comp (Ext.mk₀ (I.map f)) (add_zero d))
    (hτs : ∀ {X : ShortComplex A} (hX : X.ShortExact),
      ((hX.extClass.mapExactFunctor H).mapExactFunctor G).comp (τ X.X₁) (add_comm 1 d) =
        ((-1 : ℤ) ^ d) • (τ X.X₃).comp (hX.extClass.mapExactFunctor I) rfl)
    (hτb : ∀ (j : J) (W : T), Function.Bijective fun g : W ⟶ H.obj (Φ.obj j) =>
      (Ext.mk₀ (G.map g)).comp (τ (Φ.obj j)) (zero_add d))
    (hσ : ∀ {M N : A} (f : M ⟶ N), (Ext.mk₀ (R.map f)).comp (σ N) (zero_add d') =
      (σ M).comp (Ext.mk₀ (I.map f)) (add_zero d'))
    (hσs : ∀ {X : ShortComplex A} (hX : X.ShortExact),
      (hX.extClass.mapExactFunctor R).comp (σ X.X₁) (add_comm 1 d') =
        ((-1 : ℤ) ^ d') • (σ X.X₃).comp (hX.extClass.mapExactFunctor I) rfl)
    (hσb : ∀ i j, Function.Bijective fun g : Φ.obj i ⟶ Φ.obj j =>
      (Ext.mk₀ (R.map g)).comp (σ (Φ.obj j)) (zero_add d'))
    -- the classes of the point
    (hc : ∀ {M N : A} (f : M ⟶ N), (Ext.mk₀ (R.map f)).comp (c N) (zero_add d') =
      (c M).comp (Ext.mk₀ (F'.map f)) (add_zero d'))
    (hcs : ∀ {M N : A} {l q : ℕ} (z : Ext.{w} M N l) (h : l + d' = q),
      (z.mapExactFunctor R).comp (c N) h =
        ((-1 : ℤ) ^ (d' * l)) • (c M).comp (z.mapExactFunctor F') ((add_comm d' l).trans h))
    (hcinj : ∀ j, Function.Injective fun z : Φ.obj j ⟶ Φ.obj j =>
      (Ext.mk₀ (R.map z)).comp (c (Φ.obj j)) (zero_add d'))
    (θ : ∀ j, F'.obj (Φ.obj j) ≅ I.obj (Φ.obj j))
    (hfull : ∀ i j, Function.Surjective fun f : Φ.obj i ⟶ Φ.obj j => I.map f)
    -- the fundamental class and the normalisation
    {OW : T} {O : A} (u : G.obj OW ⟶ R.obj O) (γ : Ext.{w₁} OW (H.obj O) e) (he : e + d = d')
    (η : I ⟶ I) [∀ j, IsIso (η.app (Φ.obj j))]
    (hη : ((γ.mapExactFunctor G).comp (τ O) he).comp (Ext.mk₀ (η.app O)) (add_zero d') =
      (Ext.mk₀ u).comp (σ O) (zero_add d')) :
    ∃ ε : P ≅ Φ ⋙ H, ∀ (j : J) {l r q : ℕ} (z : Ext.{w} O (Φ.obj j) l) (hr : e + l = r)
      (hq : r + d = q),
      ((γ.comp (z.mapExactFunctor H) hr).mapExactFunctor G).comp
          ((Ext.mk₀ (G.map (ε.inv.app j))).comp ((p j).comp (κ j) hnm) (zero_add d)) hq =
        (Ext.mk₀ u).comp ((c O).comp (z.mapExactFunctor F') (rfl : d' + l = d' + l))
          (show 0 + (d' + l) = q by omega) := by
  obtain ⟨θ', hθ'⟩ := exists_natural_iso_comp_eq k Φ R I F' σ c hσ hσb hc hcinj θ hfull
  let τ' : ∀ j, Ext.{w₂} (G.obj ((Φ ⋙ H).obj j)) ((Φ ⋙ F').obj j) d := fun j =>
    ((τ (Φ.obj j)).comp (Ext.mk₀ (η.app (Φ.obj j))) (add_zero d)).comp
      (Ext.mk₀ (θ'.inv.app j)) (add_zero d)
  have : ∀ j, FiniteDimensional k ((Φ ⋙ H).obj j ⟶ (Φ ⋙ H).obj j) := fun j =>
    inferInstanceAs (FiniteDimensional k (H.obj (Φ.obj j) ⟶ H.obj (Φ.obj j)))
  have hb : ∀ j W, Function.Bijective fun g : W ⟶ (Φ ⋙ H).obj j =>
      (Ext.mk₀ (G.map g)).comp (τ' j) (zero_add d) := fun j W => by
    let i := asIso (η.app (Φ.obj j)) ≪≫ (θ'.app j).symm
    have hi : Function.Bijective fun x : Ext.{w₂} (G.obj W) (I.obj (Φ.obj j)) d =>
        x.comp (Ext.mk₀ i.hom) (add_zero d) := by
      refine Function.bijective_iff_has_inverse.2
        ⟨fun y => y.comp (Ext.mk₀ i.inv) (add_zero d), fun x => ?_, fun y => ?_⟩
      · dsimp only
        rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.comp_mk₀_id]
      · dsimp only
        rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.comp_mk₀_id]
    refine Eq.mpr (congrArg Function.Bijective (funext fun g => ?_)) (hi.comp (hτb j W))
    simp only [τ', i, Function.comp, Iso.trans_hom, asIso_hom, Iso.symm_hom, Iso.app_inv,
      ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero]
  obtain ⟨ε, hε⟩ := exists_natural_comparison G P (Φ ⋙ H) F (Φ ⋙ F') p τ' κ k hnm hp hb hpn
    (fun {i j} f => by
      simp only [τ', Functor.comp_map, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
      rw [← Ext.comp_assoc_of_third_deg_zero, hτ, Ext.comp_assoc_of_third_deg_zero,
        Ext.mk₀_comp_mk₀]
      congr 2
      rw [Category.assoc, η.naturality_assoc]
      exact congrArg _ (θ'.inv.naturality f)) hκn (fun j => hlift j (τ' j)) hiso
  refine ⟨ε, fun j {l r q} z hr hq => ?_⟩
  have hs : ((-1 : ℤ) ^ (d' * l)) * ((-1 : ℤ) ^ (d' * l)) = 1 := by
    rw [← mul_pow]
    simp
  have h1 : ((σ O).comp (z.mapExactFunctor I) (rfl : d' + l = d' + l)).comp
      (Ext.mk₀ (θ'.inv.app j)) (add_zero _) =
        (c O).comp (z.mapExactFunctor F') (rfl : d' + l = d' + l) := by
    have h2 := comp_commutes_signed R I σ hσ hσs z (add_comm l d')
    have h3 := hcs z (add_comm l d')
    have h4 : (σ O).comp (z.mapExactFunctor I) (rfl : d' + l = d' + l) =
        ((-1 : ℤ) ^ (d' * l)) • (z.mapExactFunctor R).comp (σ (Φ.obj j)) (add_comm l d') := by
      rw [h2, smul_smul, hs, one_smul]
    have h5 : (c O).comp (z.mapExactFunctor F') (rfl : d' + l = d' + l) =
        ((-1 : ℤ) ^ (d' * l)) • (z.mapExactFunctor R).comp (c (Φ.obj j)) (add_comm l d') := by
      rw [h3, smul_smul, hs, one_smul]
    have h6 : (σ (Φ.obj j)).comp (Ext.mk₀ (θ'.inv.app j)) (add_zero d') = c (Φ.obj j) := by
      rw [← hθ' j, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
      exact (congrArg (fun f : F'.obj (Φ.obj j) ⟶ F'.obj (Φ.obj j) =>
        (c (Φ.obj j)).comp (Ext.mk₀ f) (add_zero d')) (θ'.hom_inv_id_app j)).trans
          (Ext.comp_mk₀_id _)
    rw [h4, h5, ExtExternal.zsmul_comp, Ext.comp_assoc_of_third_deg_zero]
    exact congrArg (_ • ·) (congrArg ((z.mapExactFunctor R).comp · _) h6)
  rw [show (Ext.mk₀ (G.map (ε.inv.app j))).comp ((p j).comp (κ j) hnm) (zero_add d) = τ' j from
      hε j,
    ← Ext.comp_assoc _ _ _ hq (add_zero d) (by omega),
    mapExactFunctor_pushed_comp G H I hd τ hτ hτs η γ he
      ((Ext.mk₀ u).comp (σ O) (zero_add d')) hη z hr hq,
    Ext.comp_assoc _ _ _ (zero_add d') (rfl : d' + l = d' + l) (by omega),
    Ext.comp_assoc _ _ _ _ (add_zero (d' + l)) (by omega), h1]

end LanglandsSatake

end
