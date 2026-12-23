/-
When the map from a free spectrum to a spectrum is an isomorphism.
-/
import Canon.Lemmas.Links2.SimplicialSphere
import Canon.Published2.FreeSpectrumMap

/-!
# Spectra whose levels are the suspensions of the level `0`

If every level of a spectrum is the suspension of the one before, a pointed isomorphism from `K` to
the level `0` extends to an isomorphism from the free spectrum on `K` at the level `0`.

## Main results

* `Published2.FreeSpectrum.isIso_of_isIso_app`: a map is an isomorphism if all its levels are.
* `Published2.FreeSpectrum.isIso_ofLevel`: the isomorphism from the free spectrum.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits

universe u

namespace Published2.FreeSpectrum

variable {K : PointedSSet.{u}} {E : SSet.Spectrum.{u}}

/-- The part of the product of the level `n` with the interval that the suspension collapses. -/
noncomputable abbrev collapsedPart (E : SSet.Spectrum.{u}) (n : ℕ) : (E.X n ⊗ Δ[1]).Subcomplex :=
  (SSet.Subcomplex.range (E.base n)).unionProd ∂Δ[1]

/-- A map of spectra is an isomorphism if it is one at every level. -/
theorem isIso_of_isIso_app {F : SSet.Spectrum.{u}} (f : E ⟶ F)
    (h : ∀ n, IsIso (SSet.Spectrum.Hom.app f n)) : IsIso f := by
  refine ⟨SSet.Spectrum.Hom.mk (fun n => inv (SSet.Spectrum.Hom.app f n)) (fun n => ?_)
    (fun n => ?_), SSet.Spectrum.Hom.ext (funext fun n => IsIso.hom_inv_id _),
      SSet.Spectrum.Hom.ext (funext fun n => IsIso.inv_hom_id _)⟩
  · exact (IsIso.comp_inv_eq _).2 (SSet.Spectrum.Hom.base f n).symm
  · refine (IsIso.comp_inv_eq _).2 (Eq.symm ?_)
    have h1 : inv (SSet.Spectrum.Hom.app f n) ▷ Δ[1] ≫ SSet.Spectrum.Hom.app f n ▷ Δ[1] = 𝟙 _ :=
      (comp_whiskerRight _ _ _).symm.trans
        ((congrArg (· ▷ Δ[1]) (IsIso.inv_hom_id _)).trans (id_whiskerRight _ _))
    exact (Category.assoc _ _ _).trans ((congrArg _ (SSet.Spectrum.Hom.σ f n)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.σ n) h1).trans (Category.id_comp _))))

/-- If the level `n + 1` is the suspension of the level `n`, it is the suspension of any pointed
simplicial set isomorphic to the level `n`. -/
theorem isPushout_suspend (n : ℕ)
    (hp : IsPushout (toUnit _) (collapsedPart E n).ι (E.base (n + 1)) (E.σ n))
    (f : K ≅ (evaluation n).obj E) :
    IsPushout (SSet.circleCollapse K.right K.hom) (toUnit _)
      (f.hom.right ▷ Δ[1] ≫ E.σ n) (E.base (n + 1)) := by
  have hf : f.inv.right ≫ f.hom.right = 𝟙 (E.X n) := congrArg CommaMorphism.right f.inv_hom_id
  have hf' : f.hom.right ≫ f.inv.right = 𝟙 _ := congrArg CommaMorphism.right f.hom_inv_id
  have hb : E.base n ≫ f.inv.right = K.hom := Under.w f.inv
  have key : ∀ {Z : SSet.{u}} (g : K.right ⊗ Δ[1] ⟶ Z) (z : 𝟙_ SSet ⟶ Z),
      SSet.circleCollapse K.right K.hom ≫ g = toUnit _ ≫ z →
        toUnit _ ≫ z = (collapsedPart E n).ι ≫ f.inv.right ▷ Δ[1] ≫ g := by
    intro Z g z h
    have ha : (K.right ◁ (∂Δ[1]).ι) ≫ g = toUnit _ ≫ z :=
      (congrArg (· ≫ g) (coprod.inl_desc _ _).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (coprod.inl ≫ ·) h).trans (comp_toUnit_assoc _ _)))
    have hb' : (K.hom ▷ Δ[1]) ≫ g = toUnit _ ≫ z :=
      (congrArg (· ≫ g) (coprod.inr_desc _ _).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (coprod.inr ≫ ·) h).trans (comp_toUnit_assoc _ _)))
    refine (SimplicialSphere.ι_comp_eq_iff.2 ?_).symm
    rintro k ⟨x, e⟩ hx
    rcases (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 hx with hx | ⟨u, rfl⟩
    · have ha' := ConcreteCategory.congr_hom (NatTrans.congr_app ha k)
      exact ha' (f.inv.right.app k x, ⟨e, hx⟩)
    · have hb'' := ConcreteCategory.congr_hom (NatTrans.congr_app hb' k)
      refine Eq.trans ?_ (hb'' (u, e))
      exact congrArg (fun a => g.app k (a, e))
        (ConcreteCategory.congr_hom (NatTrans.congr_app hb k) u)
  have h1 : f.hom.right ▷ Δ[1] ≫ f.inv.right ▷ Δ[1] = 𝟙 _ :=
    (comp_whiskerRight _ _ _).symm.trans ((congrArg (· ▷ Δ[1]) hf').trans (id_whiskerRight _ _))
  have h2 : f.inv.right ▷ Δ[1] ≫ f.hom.right ▷ Δ[1] = 𝟙 _ :=
    (comp_whiskerRight _ _ _).symm.trans ((congrArg (· ▷ Δ[1]) hf).trans (id_whiskerRight _ _))
  refine ⟨⟨circleCollapse_comp f.hom.right (Under.w f.hom) _ (E.σ_base n) (E.σ_boundary n)⟩,
    ⟨PushoutCocone.IsColimit.mk _ (fun s => hp.desc s.inr _ (key s.inl s.inr s.condition))
      (fun s => ?_) (fun s => hp.inl_desc _ _ _) (fun s m h₁ h₂ => ?_)⟩⟩
  · exact (Category.assoc _ _ _).trans ((congrArg _ (hp.inr_desc _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s.inl) h1).trans (Category.id_comp _))))
  · refine hp.hom_ext (h₂.trans (hp.inl_desc _ _ _).symm) (Eq.trans ?_ (hp.inr_desc _ _ _).symm)
    rw [← h₁]
    exact (Category.id_comp _).symm.trans ((congrArg (· ≫ E.σ n ≫ m) h2.symm).trans
      ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm)))

/-- If every level is the suspension of the one before, a pointed isomorphism to the level `0`
extends to isomorphisms to all levels. -/
theorem isIso_extend
    (hE : ∀ n, IsPushout (toUnit _) (collapsedPart E n).ι (E.base (n + 1)) (E.σ n))
    (f : K ⟶ (evaluation 0).obj E) [IsIso f] (j : ℕ) : IsIso (extend f j) := by
  induction j with
  | zero => exact ‹IsIso f›
  | succ j ih =>
    have hp := isPushout_suspend j (hE j) (asIso (extend f j))
    have h : (suspend (extend f j)).right = hp.isoPushout.inv := pushout.hom_ext
      ((pushout.inl_desc _ _ _).trans hp.inl_isoPushout_inv.symm)
      ((pushout.inr_desc _ _ _).trans hp.inr_isoPushout_inv.symm)
    have h' : IsIso ((Under.forget (𝟙_ SSet.{u})).map (suspend (extend f j))) :=
      (congrArg (fun g => IsIso g) h).mpr (Iso.isIso_inv hp.isoPushout)
    exact @isIso_of_reflects_iso _ _ _ _ _ _ (suspend (extend f j)) (Under.forget _) h' _

/-- The map of spectra that extends a pointed map to the level `0`. -/
theorem ofLevel_zero
    (f : K ⟶ (evaluation 0).obj E) :
    FreeSpectrumMap.ofLevel 0 f = (suspensionHomEquiv K E).symm f := by
  have h : suspensionAdjunction.homEquiv K E = suspensionHomEquiv K E := by
    unfold suspensionAdjunction
    rw [Adjunction.mkOfHomEquiv_homEquiv]
  exact congrArg (fun e => e.symm f) h

/-- If every level is the suspension of the one before, a pointed isomorphism to the level `0`
extends to an isomorphism from the free spectrum. -/
theorem isIso_ofLevel
    (hE : ∀ n, IsPushout (toUnit _) (collapsedPart E n).ι (E.base (n + 1)) (E.σ n))
    (f : K ⟶ (evaluation 0).obj E) [IsIso f] : IsIso (FreeSpectrumMap.ofLevel 0 f) :=
  isIso_of_isIso_app _ fun n => by
    have h := isIso_extend hE f n
    rw [ofLevel_zero]
    exact (inferInstance : IsIso ((Under.forget (𝟙_ SSet)).map (extend f n)))

end Published2.FreeSpectrum
