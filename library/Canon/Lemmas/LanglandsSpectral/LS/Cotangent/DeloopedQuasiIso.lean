import Canon.Lemmas.ClassicalLanglands.KProjectiveResolution
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.AcyclicModules

/-!
# Deloopings of quasi-isomorphisms

A quasi-isomorphism of complexes of modules in all degrees delooped is one in natural degrees,
hence one on the normalised chains of the simplicial modules.

## Main results

* `LanglandsSpectral.quasiIso_deloopedChains`.
* `LanglandsSpectral.quasiIso_normalisedChains_deloopedModules`.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry

namespace LanglandsSpectral

variable {R : Type u} [CommRing R]

/-- A quasi-isomorphism of short complexes of modules is bijective on cycles modulo boundaries. -/
theorem elementwise_of_quasiIso {S₁ S₂ : ShortComplex (ModuleCat.{u} R)} (φ : S₁ ⟶ S₂)
    [ShortComplex.QuasiIso φ] :
    (∀ y, S₂.g y = 0 → ∃ x, S₁.g x = 0 ∧ ∃ w, φ.τ₂ x - y = S₂.f w) ∧
      ∀ x, S₁.g x = 0 → ∀ w, φ.τ₂ x = S₂.f w → ∃ v, S₁.f v = x := by
  have hc (x : S₁.X₂) (hx : S₁.g x = 0) : S₂.g (φ.τ₂ x) = 0 := by
    rw [← ConcreteCategory.comp_apply, φ.comm₂₃, ConcreteCategory.comp_apply, hx, map_zero]
  let γ : ShortComplex.LeftHomologyMapData φ S₁.moduleCatLeftHomologyData
      S₂.moduleCatLeftHomologyData := default
  have hK : ∀ x : LinearMap.ker S₁.g.hom,
      (γ.φK.hom x : LinearMap.ker S₂.g.hom).1 = φ.τ₂ x.1 := fun x =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom γ.commi) x
  have hH : ∀ x : LinearMap.ker S₁.g.hom,
      γ.φH.hom (Submodule.Quotient.mk x) = Submodule.Quotient.mk (γ.φK.hom x) := fun x =>
    ConcreteCategory.congr_hom γ.commπ x
  have hiso : IsIso γ.φH := γ.quasiIso_iff.1 inferInstance
  obtain ⟨hinj, hsurj⟩ := (ConcreteCategory.isIso_iff_bijective γ.φH).1 hiso
  refine ⟨fun y hy => ?_, fun x hx w hw => ?_⟩
  · obtain ⟨a, ha⟩ := hsurj (Submodule.Quotient.mk (⟨y, hy⟩ : LinearMap.ker S₂.g.hom))
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨w, hw⟩ := (Submodule.Quotient.eq _).1 ((hH x).symm.trans ha)
    exact ⟨x.1, x.2, w, ((congrArg (· - y) (hK x)).symm.trans (congrArg Subtype.val hw).symm)⟩
  · have h0 : γ.φH.hom (Submodule.Quotient.mk ⟨x, hx⟩) = 0 :=
      (hH _).trans ((Submodule.Quotient.mk_eq_zero _).2
        ⟨w, Subtype.ext (hw.symm.trans (hK ⟨x, hx⟩).symm)⟩)
    obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).1 (hinj (h0.trans (map_zero _).symm))
    exact ⟨v, congrArg Subtype.val hv⟩

/-- A quasi-isomorphism of complexes is bijective on cycles modulo boundaries in each degree. -/
theorem elementwise_of_quasiIsoAt {ι : Type} {c : ComplexShape ι}
    {E E' : HomologicalComplex (ModuleCat.{u} R) c} (f : E ⟶ E') (i j l : ι) (hi : c.prev j = i)
    (hl : c.next j = l) [QuasiIsoAt f j] :
    (∀ y, (E'.d j l).hom y = 0 → ∃ x, (E.d j l).hom x = 0 ∧
      ∃ w, (f.f j).hom x - y = (E'.d i j).hom w) ∧
      ∀ x, (E.d j l).hom x = 0 → ∀ w, (f.f j).hom x = (E'.d i j).hom w →
        ∃ v, (E.d i j).hom v = x := by
  have := (quasiIsoAt_iff' f i j l hi hl).1 inferInstance
  exact elementwise_of_quasiIso
    ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R) c i j l).map f)

/-- A map of complexes is a quasi-isomorphism in a degree if it is bijective there on cycles
modulo boundaries. -/
theorem quasiIsoAt_of_elementwise {ι : Type} {c : ComplexShape ι}
    {E E' : HomologicalComplex (ModuleCat.{u} R) c} (f : E ⟶ E') (i j l : ι) (hi : c.prev j = i)
    (hl : c.next j = l)
    (hs : ∀ y, (E'.d j l).hom y = 0 → ∃ x, (E.d j l).hom x = 0 ∧
      ∃ w, (f.f j).hom x - y = (E'.d i j).hom w)
    (hinj : ∀ x, (E.d j l).hom x = 0 → ∀ w, (f.f j).hom x = (E'.d i j).hom w →
      ∃ v, (E.d i j).hom v = x) : QuasiIsoAt f j :=
  (quasiIsoAt_iff' f i j l hi hl).2 (CategoryTheory.ShortComplex.quasiIso_of_elementwise
    ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} R) c i j l).map f) hs hinj)

/-- **The delooping of a quasi-isomorphism is one.** -/
theorem quasiIso_deloopedChains {E E' : ChainComplex (ModuleCat.{u} R) ℤ} (f : E ⟶ E')
    [QuasiIso f] : QuasiIso ((deloopedChains (R := R)).map f) := by
  have hd : ∀ (F : ChainComplex (ModuleCat.{u} R) ℤ) (n : ℕ),
      ((deloopedChains (R := R)).obj F).d (n + 1) n = deloopD F n := deloopObj_d
  refine ⟨fun j => ?_⟩
  obtain _ | j := j
  · obtain ⟨hs, hinj⟩ := elementwise_of_quasiIsoAt f ((0 : ℕ) : ℤ) (-1) (-2) (by simp) (by simp)
    refine quasiIsoAt_of_elementwise _ 1 0 0 (by simp) (by simp) (fun y _ => ?_)
      (fun x _ w hw => ?_)
    · obtain ⟨x, hx, w, hw⟩ := hs y.1 y.2
      refine ⟨⟨x, hx⟩, by rw [HomologicalComplex.shape _ _ _ (by simp)]; rfl, -w, Subtype.ext ?_⟩
      rw [hd]
      change (f.f (-1)).hom x - y.1 = -(E'.d _ _).hom (-w)
      rw [hw, map_neg, neg_neg]
    · rw [hd] at hw
      have h' : (f.f (-1)).hom x.1 = (E'.d _ _).hom (-w) :=
        (congrArg Subtype.val hw).trans (by
          change -(E'.d _ _).hom w = _
          exact (map_neg (E'.d _ _).hom w).symm)
      obtain ⟨v, hv⟩ := hinj x.1 x.2 (-w) h'
      refine ⟨-v, Subtype.ext ?_⟩
      rw [hd]
      change -(E.d _ _).hom (-v) = x.1
      rw [map_neg, neg_neg, hv]
  · obtain ⟨hs, hinj⟩ := elementwise_of_quasiIsoAt f ((j + 1 : ℕ) : ℤ) (j : ℤ) ((j : ℤ) - 1)
      (by simp) (by simp)
    have hker : ∀ (F : ChainComplex (ModuleCat.{u} R) ℤ) (x : F.X (j : ℤ)),
        (((deloopedChains (R := R)).obj F).d (j + 1) j).hom x = 0 ↔
          (F.d (j : ℤ) ((j : ℤ) - 1)).hom x = 0 := by
      intro F x
      rw [hd]
      obtain _ | j := j
      · refine Subtype.ext_iff.trans ?_
        change -(F.d _ _).hom x = 0 ↔ _
        rw [neg_eq_zero]
        rfl
      · change -(F.d _ _).hom x = 0 ↔ _
        rw [neg_eq_zero, show (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) by simp]
    refine quasiIsoAt_of_elementwise _ (j + 2) (j + 1) j (by simp) (by simp) (fun y hy => ?_)
      (fun x hx w hw => ?_)
    · obtain ⟨x, hx, w, hw⟩ := hs y ((hker E' y).1 hy)
      refine ⟨x, (hker E x).2 hx, -w, ?_⟩
      rw [hd]
      change (f.f (j : ℤ)).hom x - (show E'.X (j : ℤ) from y) = -(E'.d _ _).hom (-w)
      rw [map_neg, neg_neg]
      exact hw
    · rw [hd] at hw
      have h' : (f.f (j : ℤ)).hom x = (E'.d _ _).hom (-w) :=
        hw.trans (by
          change -(E'.d _ _).hom w = _
          exact (map_neg (E'.d _ _).hom w).symm)
      obtain ⟨v, hv⟩ := hinj x ((hker E x).1 hx) (-w) h'
      refine ⟨-v, ?_⟩
      rw [hd]
      change -(E.d _ _).hom (-v) = x
      rw [map_neg, neg_neg]
      exact hv

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

/-- **The normalised chains of the delooped modules of a quasi-isomorphism are one.** -/
theorem quasiIso_normalisedChains_deloopedModules {E E' : ChainComplex (ModuleCat.{u} K) ℤ}
    (f : E ⟶ E') [QuasiIso f] :
    QuasiIso ((normalisedChains K).map ((deloopedModules K).map f)) := by
  let e := CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)
  have h := quasiIso_deloopedChains f
  have h' : QuasiIso (e.functor.map (e.inverse.map ((deloopedChains (R := K)).map f))) :=
    quasiIso_of_arrow_mk_iso ((deloopedChains (R := K)).map f) _
      (Arrow.isoMk (e.counitIso.app _).symm (e.counitIso.app _).symm
        (by exact (e.counitIso.inv.naturality _).symm))
  exact (HomologicalComplex.quasiIso_extendMap_iff _ natDegrees).2 h'

end LanglandsSpectral

end
