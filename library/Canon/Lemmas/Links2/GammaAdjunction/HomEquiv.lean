import Canon.Published2.GammaSpace.Unit

/-!
# The adjunction between Γ-spaces and spectra

The maps of Γ-spaces from `A` to the Γ-space of a spectrum `K` correspond to the maps of spectra from
the spectrum of `A` to `K`.

## Main definitions

* `Published2.GammaAdjunction.homEquiv`: the correspondence.
* `Published2.GammaAdjunction.adjunction`: the adjunction.
-/

universe u

open CategoryTheory HigherCat Opposite CobordismProgram MonoidalCategory CartesianMonoidalCategory
  Simplicial

noncomputable section

namespace Published2.GammaAdjunction

open RepresentableGamma functionSpectrum

variable {A B : SegalGamma ⥤ SSet.{u}} {K : SSet.Spectrum.{u}}

variable (φ : A ⟶ GammaSpace.ofSpectrum.obj K)

/-- The map out of the spectrum of `Γ^r` that a map of Γ-spaces gives at a simplex. -/
abbrev member {r : SegalGamma} {k : SimplexCategoryᵒᵖ} (a : (A.obj r).obj k) :
    spectrum.obj (op r) ⟶ functionSpectrum K (SSet.stdSimplex.obj k.unop) :=
  (φ.app r).app k a

/-- The members of a map of Γ-spaces are natural in the simplex and the pointed set. -/
theorem member_act {r : SegalGamma} {k : SimplexCategoryᵒᵖ} (a : (A.obj r).obj k)
    (p : SegalGamma × SimplexCategoryᵒᵖ) (f : ((gammaSpace.{u}.obj (op r)).obj p.1).obj p.2)
    (κ : (SSet.stdSimplex.{u}.obj k.unop).obj p.2) :
    member φ (act a p f κ) = spectrum.map f.down.op ≫ member φ a ≫
      (functionSpectrumFunctor.obj K).map
        (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv κ)).op := by
  have h1 := NatTrans.naturality_apply (φ.app r) (SSet.stdSimplex.objEquiv κ).op a
  have h2 := ConcreteCategory.congr_hom (congrArg (fun t => t.app p.2) (φ.naturality f.down))
    ((A.obj r).map (SSet.stdSimplex.objEquiv κ).op a)
  exact h2.trans (congrArg (spectrum.map f.down.op ≫ ·) h1)

/-- The values of the members are values at the identities. -/
theorem value_act {r : SegalGamma} {k : SimplexCategoryᵒᵖ} (a : (A.obj r).obj k) (n : ℕ)
    {l : SimplexCategoryᵒᵖ} (f : ((gammaSpace.{u}.obj (op r)).obj ((sphereIndex n).obj l)).obj l)
    (κ : (SSet.stdSimplex.{u}.obj k.unop).obj l) :
    (value (member φ (act a ((sphereIndex n).obj l, l) f κ)) n).app l
        (SSet.stdSimplex.objEquiv.symm (𝟙 l.unop), generic n l) =
      (value (member φ a) n).app l (κ, Quot.mk _ (some f)) := by
  have h := (congrArg (fun t => value t n) (member_act φ a ((sphereIndex n).obj l, l) f κ)).trans
    ((value_comp _ _ n).trans (congrArg (_ ≫ ·) (value_comp_map _ _ n)))
  exact (ConcreteCategory.congr_hom (congr_app h l) _).trans (congrArg
    (fun p : ((spectrum.obj (op r)).X n ⊗ SSet.stdSimplex.obj k.unop : SSet.{u}).obj l =>
      (value (member φ a) n).app l (p.2, p.1)) (generic_act n f κ))

/-- The value of the map of spectra of a map of Γ-spaces at a level. -/
def levelValue (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : ((deloopingSpectrumSSet A).X n).obj k) : (K.X n).obj k :=
  Quot.lift (fun o : Option ((A.obj ((sphereIndex n).obj k)).obj k) =>
    o.elim (CoherentSpectrumMap.baseAt K n k) fun a => (value (member φ a) n).app k
      (SSet.stdSimplex.objEquiv.symm (𝟙 k.unop), generic n k)) (by
    rintro _ _ ⟨rfl, x, rfl⟩
    exact (congrArg (fun b => (value (member φ b) n).app k
        (SSet.stdSimplex.objEquiv.symm (𝟙 k.unop), generic n k)) (act_generic x _)).symm.trans
      ((value_act φ x n ⟨fromZero ((sphereIndex n).obj k)⟩
        (SSet.stdSimplex.objEquiv.symm (𝟙 k.unop))).trans
      ((congrArg (fun y => (value (member φ x) n).app k (SSet.stdSimplex.objEquiv.symm (𝟙 k.unop), y))
        (mk_fromZero n k)).trans (value_base_apply _ n k _)))) x

/-- On the image of a simplex of `A` the value is that of its member. -/
theorem levelValue_classify {r : SegalGamma} {k : SimplexCategoryᵒᵖ} (a : (A.obj r).obj k) (n : ℕ)
    {l : SimplexCategoryᵒᵖ} (x : ((spectrum.obj (op r)).X n).obj l)
    (κ : (SSet.stdSimplex.{u}.obj k.unop).obj l) :
    levelValue φ n l ((classify a n).app l (x, κ)) = (value (member φ a) n).app l (κ, x) := by
  obtain ⟨_ | f⟩ := x
  · exact (value_base_apply _ n l κ).symm
  · exact value_act φ a n f κ

/-- The values at a level are natural. -/
theorem levelValue_map (n : ℕ) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (x : ((deloopingSpectrumSSet A).X n).obj k) :
    levelValue φ n l (((deloopingSpectrumSSet A).X n).map θ x) =
      (K.X n).map θ (levelValue φ n k x) := by
  obtain rfl | ⟨r, a, y, rfl⟩ := exists_classify_eq n k x
  · exact NatTrans.naturality_apply (K.base n) θ PUnit.unit
  · rw [classify_map, levelValue_classify, levelValue_classify]
    exact value_map (member φ a) n θ _ y

/-- The map of spectra of a map of Γ-spaces. -/
def toMap : deloopingSpectrumSSet A ⟶ K where
  app n :=
    { app := fun k => ↾fun x => levelValue φ n k x
      naturality := fun k l θ => by
        ext x
        exact levelValue_map φ n θ x }
  base n := rfl
  σ n := by
    ext l ⟨x, e⟩
    obtain rfl | ⟨r, a, y, rfl⟩ := exists_classify_eq n l x
    · exact (CoherentSpectrumMap.σ_base_apply K n l e).symm
    · refine (congrArg (levelValue φ (n + 1) l) (classify_σ a n y _ e)).symm.trans
        ((levelValue_classify φ a (n + 1) _ _).trans (Eq.trans ?_ (congrArg
          (fun z => (K.σ n).app l (z, e)) (levelValue_classify φ a n y _)).symm))
      exact value_σ_apply (member φ a) n l _ y e

/-- The members of the map of Γ-spaces of a map of spectra. -/
theorem member_unit_comp (ψ : deloopingSpectrumSSet A ⟶ K) {r : SegalGamma} {k : SimplexCategoryᵒᵖ}
    (a : (A.obj r).obj k) :
    member (GammaSpace.unit.app A ≫ GammaSpace.ofSpectrum.map ψ) a =
      classifyMap a ≫ (functionSpectrumFunctor.map ψ).app (op (SSet.stdSimplex.obj k.unop)) :=
  rfl

/-- The values of the map of Γ-spaces of a map of spectra. -/
theorem value_unit_comp (ψ : deloopingSpectrumSSet A ⟶ K) {r : SegalGamma} {k : SimplexCategoryᵒᵖ}
    (a : (A.obj r).obj k) (n : ℕ) {l : SimplexCategoryᵒᵖ} (x : ((spectrum.obj (op r)).X n).obj l)
    (κ : (SSet.stdSimplex.{u}.obj k.unop).obj l) :
    (value (member (GammaSpace.unit.app A ≫ GammaSpace.ofSpectrum.map ψ) a) n).app l (κ, x) =
      (ψ.app n).app l ((classify a n).app l (x, κ)) := by
  have h : value (member (GammaSpace.unit.app A ≫ GammaSpace.ofSpectrum.map ψ) a) n =
      ((β_ _ _).hom ≫ classify a n) ≫ ψ.app n :=
    (congrArg (fun t => value t n) (member_unit_comp ψ a)).trans
      ((value_comp_app (classifyMap a) ψ n).trans (congrArg (· ≫ ψ.app n) (value_classifyMap a n)))
  rw [h]
  rfl

/-- **The adjunction.**  The maps of spectra from the spectrum of `A` to `K` are the maps of Γ-spaces
from `A` to the Γ-space of `K`: a map of spectra is applied to the unit. -/
def homEquiv : (deloopingSpectrumSSet A ⟶ K) ≃ (A ⟶ GammaSpace.ofSpectrum.obj K) where
  toFun ψ := GammaSpace.unit.app A ≫ GammaSpace.ofSpectrum.map ψ
  invFun φ := toMap φ
  left_inv ψ := by
    refine SSet.Spectrum.Hom.ext (funext fun n => ?_)
    ext k x
    obtain rfl | ⟨r, a, y, rfl⟩ := exists_classify_eq n k x
    · exact (ConcreteCategory.congr_hom (congr_app (ψ.base n) k) PUnit.unit).symm
    · exact (levelValue_classify _ a n y _).trans (value_unit_comp ψ a n y _)
  right_inv φ := by
    ext r k a
    refine ext_value fun n => ?_
    refine (value_comp_app (classifyMap a) (toMap φ) n).trans
      ((congrArg (· ≫ (toMap φ).app n) (value_classifyMap a n)).trans ?_)
    ext l ⟨κ, x⟩
    exact levelValue_classify φ a n x κ

/-- The correspondence is natural in the Γ-space. -/
theorem homEquiv_naturality_left (f : A ⟶ B) (ψ : deloopingSpectrumSSet B ⟶ K) :
    homEquiv (deloopingSpectrumSSet.map f ≫ ψ) = f ≫ homEquiv ψ :=
  (congrArg (GammaSpace.unit.app A ≫ ·)
      (GammaSpace.ofSpectrum.map_comp (deloopingSpectrumSSet.map f) ψ)).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ GammaSpace.ofSpectrum.map ψ) (GammaSpace.unit.naturality f).symm).trans
        (Category.assoc _ _ _)))

/-- The correspondence is natural in the spectrum. -/
theorem homEquiv_naturality_right {K' : SSet.Spectrum.{u}} (ψ : deloopingSpectrumSSet A ⟶ K)
    (g : K ⟶ K') : homEquiv (ψ ≫ g) = homEquiv ψ ≫ GammaSpace.ofSpectrum.map g :=
  (congrArg (GammaSpace.unit.app A ≫ ·) (GammaSpace.ofSpectrum.map_comp ψ g)).trans
    (Category.assoc _ _ _).symm

/-- **The adjunction** between the spectrum of a Γ-space and the Γ-space of a spectrum. -/
def adjunction : deloopingSpectrumSSetFunctor.{u} ⊣ GammaSpace.ofSpectrum.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ => homEquiv
      homEquiv_naturality_left_symm := fun f g => (homEquiv.symm_apply_eq).2
        ((homEquiv_naturality_left f _).trans
          (congrArg (f ≫ ·) (homEquiv.apply_symm_apply g))).symm
      homEquiv_naturality_right := homEquiv_naturality_right }

/-- The unit of the adjunction. -/
theorem adjunction_unit : adjunction.{u}.unit = GammaSpace.unit := by
  ext A : 2
  refine (congrArg (GammaSpace.unit.app A ≫ ·) (GammaSpace.ofSpectrum.map_id _)).trans ?_
  exact Category.comp_id _

end Published2.GammaAdjunction
