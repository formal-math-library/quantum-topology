import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.CoherentYoneda

/-!
# Homotopy coherent transformations with a parameter

Let `h : A ⟶ H` and `m : E ⊗ H ⟶ E'` be maps of diagrams of simplicial sets.  A homotopy coherent
transformation `φ` from `A` to `E` gives the transformation `a ↦ m (φ a, h a)` from `A` to `E'`.

## Main definition

* `HigherCat.coherentNat.withParameter h m`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace HigherCat

variable {D : Type} [SmallCategory D] {A A' E E' E₁ E₁' H H' : D ⥤ SSet.{u}} {K K' : SSet.{u}}

/-- A family of maps, paired with a map to a diagram of parameters. -/
def CoherentFamily.withParameter (h : A ⟶ H) (m : E ⊗ H ⟶ E') (φ : CoherentFamily A E K) :
    CoherentFamily A E' K :=
  fun n σ => lift (φ n σ) (fst _ _ ≫ h.app σ.left ≫ H.map σ.hom) ≫ m.app σ.right

/-- Pairing with a parameter keeps families coherent. -/
theorem CoherentFamily.IsCoherent.withParameter (h : A ⟶ H) (m : E ⊗ H ⟶ E')
    {φ : CoherentFamily A E K} (hφ : φ.IsCoherent) : (φ.withParameter h m).IsCoherent := by
  intro k n θ σ
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun z => ?_
  let a := σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))
  let b := σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))
  have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (hφ k n θ σ) l) z
  have e₂ (x) := ConcreteCategory.congr_hom (NatTrans.congr_app (m.naturality b) l) x
  refine (e₂ _).symm.trans (congrArg ((m.app σ.right).app l) (Prod.ext e₁ ?_))
  let c : σ.obj (θ.toOrderHom 0) ⟶ σ.obj (θ.toOrderHom (Fin.last k)) :=
    σ.map (homOfLE (θ.toOrderHom.monotone (Fin.zero_le _)))
  have e₃ : A.map a ≫ h.app _ ≫ H.map c ≫ H.map b = h.app σ.left ≫ H.map σ.hom := by
    rw [h.naturality_assoc, ← H.map_comp, ← H.map_comp]
    exact congrArg (fun t => h.app σ.left ≫ H.map t)
      (map_comp_map_comp_map σ (Fin.zero_le _) _ (Fin.le_last _))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e₃ l) z.1

namespace coherentNat

/-- Transformations from `A` to `E`, paired with a map from `A` to a diagram of parameters. -/
def withParameter (h : A ⟶ H) (m : E ⊗ H ⟶ E') : coherentNat A E ⟶ coherentNat A E' where
  app _ := ↾fun φ => ⟨φ.1.withParameter h m, φ.2.withParameter h m⟩
  naturality _ _ _ := rfl

/-- Transformations with a parameter restrict along maps of their source. -/
theorem withParameter_precomp (a : A' ⟶ A) (h : A ⟶ H) (m : E ⊗ H ⟶ E') :
    withParameter h m ≫ precomp a E' = precomp a E ≫ withParameter (a ≫ h) m := by
  exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext
    (funext fun _ => funext fun _ => rfl)

/-- Transformations with a parameter compose with maps of their target. -/
theorem withParameter_postcomp (h : A ⟶ H) (m : E ⊗ H ⟶ E') (q : E' ⟶ E₁') :
    withParameter h m ≫ postcomp A q = withParameter h (m ≫ q) := by
  exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext
    (funext fun _ => funext fun _ => rfl)

/-- The parameter may be added after a map of targets. -/
theorem postcomp_withParameter (e : E₁ ⟶ E) (h : A ⟶ H) (m : E ⊗ H ⟶ E') :
    postcomp A e ≫ withParameter h m = withParameter h (e ▷ H ≫ m) := by
  exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext
    (funext fun _ => funext fun _ => rfl)

/-- A map of parameters may be applied before or after. -/
theorem withParameter_comp (h : A ⟶ H) (k : H ⟶ H') (m : E ⊗ H' ⟶ E') :
    withParameter (h ≫ k) m = withParameter h (E ◁ k ≫ m) := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext
    (funext fun n => funext fun σ => ?_)
  refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun z => ?_
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (k.naturality σ.hom) q)
    ((h.app σ.left).app q z.1)
  exact congrArg ((m.app σ.right).app q) (Prod.ext rfl e.symm)

/-- A parameter that is not used changes nothing. -/
theorem withParameter_fst (h : A ⟶ H) (e : E ⟶ E') :
    withParameter h (fst _ _ ≫ e) = postcomp A e := by
  exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext
    (funext fun _ => funext fun _ => rfl)

/-- A strict transformation with a parameter is strict. -/
theorem withParameter_ofNatTrans (h : A ⟶ H) (m : E ⊗ H ⟶ E') (α : A ⟶ E) :
    (withParameter h m).app _ (ofNatTrans α) = ofNatTrans (lift α h ≫ m) := by
  refine Subtype.ext (funext fun n => funext fun σ => ?_)
  refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun z => ?_
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (h.naturality σ.hom) q) z.1
  exact congrArg ((m.app σ.right).app q) (Prod.ext rfl e.symm)

end coherentNat

end HigherCat

end
