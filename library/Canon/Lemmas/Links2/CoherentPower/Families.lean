import Canon.Lemmas.HigherCat.CoherentBarTranspose
import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.HigherCat.CoherentNatZero

/-!
# Coherent families out of the product of a diagram with a simplicial set

A coherent family out of the product of a diagram `F` with a simplicial set `K` is the same as a
coherent family out of `F` with `K` among its parameters.

## Main definitions

* `Published2.CoherentPower.toParameter`: moves `K` to the parameters.
* `Published2.CoherentPower.ofParameter`: moves it back.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HigherCat Simplicial

namespace Published2.CoherentPower

/-- The interchange of the factors `B` and `K` in a product of four simplicial sets. -/
def interchange (A B K L : SSet.{u}) : A ⊗ B ⊗ K ⊗ L ≅ (A ⊗ K) ⊗ B ⊗ L where
  hom := lift (A ◁ (snd B (K ⊗ L) ≫ fst K L)) (snd A (B ⊗ K ⊗ L) ≫ B ◁ snd K L)
  inv := lift (fst (A ⊗ K) (B ⊗ L) ≫ fst A K)
    (lift (snd (A ⊗ K) (B ⊗ L) ≫ fst B L) (snd A K ⊗ₘ snd B L))

variable {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{u}} {K L L' : SSet.{u}}

/-- The family classified by the map of a coherent family is the family. -/
theorem universal_comap_ofFamily (φ : CoherentFamily F G K) (h : φ.IsCoherent) :
    (coherentNat.universal F G).comap (coherentNat.ofFamily φ h) = φ :=
  funext fun m => funext fun σ => SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun p =>
    congrArg (fun x => (φ m σ).app q ⟨p.1, p.2.1, x⟩)
      ((SSet.yonedaEquiv_symm_app_objEquiv_symm p.2.2 (𝟙 q.unop)).trans
        (ConcreteCategory.congr_hom (K.map_id q) p.2.2))

/-- A family out of `F × K`, read as a family out of `F` with `K` among its parameters. -/
def toParameter (φ : CoherentFamily (F ⊗ (Functor.const D).obj K) G L) :
    CoherentFamily F G (K ⊗ L) :=
  fun _ σ => (interchange (F.obj σ.left) _ K L).hom ≫ φ _ σ

/-- A family out of `F` with `K` among its parameters, read as a family out of `F × K`. -/
def ofParameter (φ : CoherentFamily F G (K ⊗ L)) :
    CoherentFamily (F ⊗ (Functor.const D).obj K) G L :=
  fun _ σ => (interchange (F.obj σ.left) _ K L).inv ≫ φ _ σ

theorem isCoherent_toParameter {φ : CoherentFamily (F ⊗ (Functor.const D).obj K) G L}
    (h : φ.IsCoherent) : (toParameter φ).IsCoherent := by
  intro k n θ σ
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun ⟨x, t, p⟩ => ?_
  exact h.app_apply θ σ ⟨x, p.1⟩ t p.2

theorem isCoherent_ofParameter {φ : CoherentFamily F G (K ⊗ L)} (h : φ.IsCoherent) :
    (ofParameter φ).IsCoherent := by
  intro k n θ σ
  refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun ⟨x, t, p⟩ => ?_
  exact h.app_apply θ σ x.1 t ⟨x.2, p⟩

/-- Moving `K` to the parameters commutes with reparametrisation. -/
theorem comap_toParameter (φ : CoherentFamily (F ⊗ (Functor.const D).obj K) G L) (κ : L' ⟶ L) :
    (toParameter φ).comap (K ◁ κ) = toParameter (φ.comap κ) :=
  rfl

/-- Moving `K` from the parameters commutes with reparametrisation. -/
theorem comap_ofParameter (φ : CoherentFamily F G (K ⊗ L)) (κ : L' ⟶ L) :
    (ofParameter φ).comap κ = ofParameter (φ.comap (K ◁ κ)) :=
  rfl

/-- With `K` among the parameters, the value at a vertex `x` for the parameter `k` is the value at
`(x, k)`. -/
theorem lift_const_ofFamily_toParameter_evalAt (d : D) (x : F.obj d _⦋0⦌) (k : K _⦋0⦌) :
    lift (SSet.const k) (𝟙 _) ≫ coherentNat.ofFamily (toParameter (coherentNat.universal _ G))
        (isCoherent_toParameter (coherentNat.universal_isCoherent _ G)) ≫ coherentNat.evalAt d x =
      coherentNat.evalAt (F := F ⊗ (Functor.const D).obj K) d ⟨x, k⟩ := by
  refine Eq.trans ?_ (coherentNat.universal_evalAt (F := F ⊗ (Functor.const D).obj K) (G := G)
    d ⟨x, k⟩)
  rw [← coherentNat.universal_evalAt d x]
  change _ ≫ _ ≫ (coherentNat.universal F G).evalAt d x = _
  rw [← CoherentFamily.evalAt_comap, universal_comap_ofFamily, ← CoherentFamily.evalAt_comap]
  rfl

end Published2.CoherentPower
