import Canon.Lemmas.CobordismProgram.SpectrumMaps.HomotopyCategory
import Canon.Lemmas.CobordismProgram.SpectrumMaps.SmashParameters
import Canon.Lemmas.CobordismProgram.SpectrumMaps.Strictification
import Canon.Lemmas.FurtherTheory.StolzTeichner.SuspensionLevels

/-!
# The suspension spectrum of the realisation of a simplicial set
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open CobordismProgram CobordismProgram.CoherentSpectrumMap SequentialSpectrum
open scoped unitInterval

noncomputable section

namespace FurtherTheory

namespace FreeSuspension

variable {P P' : SSet.{0}} {X : SSet.Spectrum.{0}}

variable (P) in
/-- The suspension spectrum of a simplicial set with a point added. -/
abbrev spectrum : SSet.Spectrum.{0} := SpectrumSmash.obj (FreeSpectrum.obj 0) P

/-- The map of spectra out of a suspension spectrum given by a map to the level zero. -/
def desc (f : P ⟶ X.X 0) : spectrum P ⟶ X :=
  SSet.Spectrum.Hom.mk
    (fun n =>
      { app := fun k => ↾(Quot.lift
          (Sum.elim (fun p => (iterateMap n f).app k p) fun _ => baseAt X n k) (by
            rintro _ _ ⟨p, rfl, rfl⟩
            rfl) : Quot (SpectrumSmash.Rel (FreeSpectrum.obj 0) P n k) → (X.X n).obj k)
        naturality := fun k l θ => by
          refine ConcreteCategory.hom_ext _ _ fun q => ?_
          obtain ⟨p | p⟩ := q
          · exact NatTrans.naturality_apply (iterateMap n f) θ p
          · exact NatTrans.naturality_apply (X.base n) θ PUnit.unit })
    (fun _ => rfl)
    (fun n => by
      ext k ⟨⟨p | p⟩, e⟩
      · obtain ⟨⟨_ | w⟩, p⟩ := p
        · exact (σ_base_apply X n k e).symm
        · exact FreeSpectrum.iterate_snoc X (f.app k p) w.2 w.1 e
      · exact (σ_base_apply X n k e).symm)

variable (P)

/-- The space `|P|` with a point added. -/
abbrev Plus : Type := SSet.toTop.obj P ⊕ PUnit.{1}

/-- The inclusion of `|P|` in the level zero of its suspension spectrum. -/
def zeroMap : SSet.toTop.obj P ⟶ TopCat.of (SmashSphere 0 (Plus P) (.inr .unit)) :=
  TopCat.ofHom ⟨fun x => .mk default (.inl x),
    continuous_quotient_mk'.comp (continuous_const.prodMk continuous_inl)⟩

/-- The inclusion of `P` in the singular complex of the level zero. -/
def zeroSimplices : P ⟶ (singularSpectrum.obj (suspensionSpectrum (Plus P) (.inr .unit))).X 0 :=
  sSetTopAdj.unit.app P ≫ TopCat.toSSet.map (zeroMap P)

/-- The comparison of the realisation of the suspension spectrum of `P` with the suspension spectrum
of `|P|`. -/
def comparison :
    spectrumRealisation.obj (spectrum P) ⟶ suspensionSpectrum (Plus P) (.inr .unit) :=
  spectrumRealisation.map (desc (zeroSimplices P)) ≫ realisationCounit.app _

/-- The inclusion of `P` in the level zero of its suspension spectrum. -/
def inclusion : P ⟶ (spectrum P).X 0 where
  app k := ↾fun p => (SpectrumSmash.incl (FreeSpectrum.obj 0) P 0).app k
    (FreeSpectrum.cell le_rfl (FreeSpectrum.Cube.empty 0 k), p)
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    exact (congrArg (fun w => (SpectrumSmash.incl (FreeSpectrum.obj 0) P 0).app l
      (FreeSpectrum.cell le_rfl w, P.map θ p)) (FreeSpectrum.Cube.eq_empty _)).symm

theorem inclusion_desc (f : P ⟶ X.X 0) : inclusion P ≫ (desc f).app 0 = f := by
  ext k p
  exact FreeSpectrum.iterate_self X _ _ _

theorem comparison_inclusion (x : SSet.toTop.obj P) :
    (comparison P).app 0 (SSet.toTop.map (inclusion P) x) = .mk default (.inl x) := by
  have h₁ : SSet.toTop.map (inclusion P) ≫ SSet.toTop.map ((desc (zeroSimplices P)).app 0) =
      SSet.toTop.map (zeroSimplices P) :=
    (SSet.toTop.map_comp _ _).symm.trans (congrArg SSet.toTop.map (inclusion_desc P _))
  have h₂ : SSet.toTop.map (zeroSimplices P) ≫ sSetTopAdj.counit.app _ = zeroMap P :=
    (sSetTopAdj.homEquiv_counit _ _ _).symm.trans ((sSetTopAdj.homEquiv _ _).symm_apply_eq.2
      (sSetTopAdj.homEquiv_unit _ _ _).symm)
  exact (congrArg (sSetTopAdj.counit.app (TopCat.of (SmashSphere 0 (Plus P) (.inr .unit))))
    (ConcreteCategory.congr_hom h₁ x)).trans (ConcreteCategory.congr_hom h₂ x)

theorem toTopSimplexMap_baseAt (X : SSet.Spectrum.{0}) (n : ℕ) (k : SimplexCategory)
    (z : _root_.stdSimplex ℝ (Fin (k.len + 1))) :
    SSet.toTopSimplexMap (baseAt X n (op k)) z = (spectrumRealisation.obj X).base n := by
  have h : baseAt X n (op k) = (X.X n).map (SimplexCategory.const k ⦋0⦌ 0).op
      ((X.base n).app (op ⦋0⦌) PUnit.unit) := NatTrans.naturality_apply (X.base n) _ PUnit.unit
  rw [h, SSet.toTopSimplexMap_map]
  exact congrArg _ (Subsingleton.elim (α := _root_.stdSimplex ℝ (Fin 1)) _ _)

theorem exists_σ_eq (n : ℕ) {k : SimplexCategoryᵒᵖ} (y : ((spectrum P).X (n + 1)).obj k) :
    ∃ x e, ((spectrum P).σ n).app k (x, e) = y := by
  have hb : ∃ x e, ((spectrum P).σ n).app k (x, e) = baseAt (spectrum P) (n + 1) k :=
    ⟨_, intervalEnd 0 k, σ_base_apply (spectrum P) n k _⟩
  obtain ⟨⟨⟨_ | w⟩, p⟩ | y⟩ := y
  · obtain ⟨x, e, h⟩ := hb
    exact ⟨x, e, h.trans (SpectrumSmash.incl_base (FreeSpectrum.obj 0) P (n + 1) k p).symm⟩
  · refine ⟨(SpectrumSmash.incl (FreeSpectrum.obj 0) P n).app k
      (FreeSpectrum.cell n.zero_le w.1.init, p), w.1 ⟨n, n.zero_le, n.lt_succ_self⟩, ?_⟩
    refine congrArg (fun v => Quot.mk _ (Sum.inl (Quot.mk _ (some v), p)))
      (Subtype.ext (funext fun i => ?_))
    simp only [FreeSpectrum.Cube.snoc, FreeSpectrum.Cube.init]
    split_ifs with h
    · exact congrArg w.1 (Subtype.ext h.symm)
    · rfl
  · exact hb

/-- The points of the higher levels are suspensions. -/
theorem surjective_structMap (n : ℕ) :
    Function.Surjective ((spectrumRealisation.obj (spectrum P)).structMap n) := by
  intro a
  obtain ⟨k, y, z, rfl⟩ := SSet.exists_toTopSimplexMap_eq a
  obtain ⟨x, e, rfl⟩ := exists_σ_eq P n y
  exact ⟨_, structMap_spectrumRealisation_toTopSimplexMap _ n x e z⟩

/-- The points of the level zero are those of `|P|` and the base point. -/
theorem exists_inclusion_eq (a : (spectrumRealisation.obj (spectrum P)).space 0) :
    (∃ x, SSet.toTop.map (inclusion P) x = a) ∨
      a = (spectrumRealisation.obj (spectrum P)).base 0 := by
  obtain ⟨k, y, z, rfl⟩ := SSet.exists_toTopSimplexMap_eq a
  have hb := toTopSimplexMap_baseAt (spectrum P) 0 k z
  obtain ⟨⟨⟨_ | w⟩, p⟩ | y⟩ := y
  · exact .inr ((congrArg (SSet.toTopSimplexMap · z)
      (SpectrumSmash.incl_base (FreeSpectrum.obj 0) P 0 (op k) p)).trans hb)
  · refine .inl ⟨SSet.toTopSimplexMap p z, (SSet.toTop_map_toTopSimplexMap _ _ _).trans ?_⟩
    refine congrArg (SSet.toTopSimplexMap · z) ?_
    exact congrArg (fun w => (SpectrumSmash.incl (FreeSpectrum.obj 0) P 0).app (op k)
      (FreeSpectrum.cell le_rfl w, p)) (FreeSpectrum.Cube.eq_empty w.1).symm
  · exact .inr hb

theorem isHomeomorph_comparison_zero : IsHomeomorph ((comparison P).app 0) := by
  let R := spectrumRealisation.obj (spectrum P)
  let j : Plus P → R.space 0 := Sum.elim (SSet.toTop.map (inclusion P)) fun _ => R.base 0
  have hj : Continuous j := (map_continuous (SSet.toTop.map (inclusion P)).hom).sumElim
    continuous_const
  have hs : Function.Surjective j := fun a => by
    rcases exists_inclusion_eq P a with ⟨x, rfl⟩ | rfl
    exacts [⟨.inl x, rfl⟩, ⟨.inr .unit, rfl⟩]
  have h : (comparison P).app 0 ∘ j = fun z => .mk default z := by
    funext z
    rcases z with z | z
    · exact comparison_inclusion P z
    · exact ((comparison P).app_base 0).trans (SmashSphere.mk_eq_base_iff.2 (Or.inr rfl)).symm
  have h' := isHomeomorph_mk_zero (Z := Plus P) (z₀ := .inr .unit) default
  rw [← h] at h'
  refine isHomeomorph_of_isQuotientMap
    (.of_comp hj (map_continuous _) h'.isQuotientMap) fun a b e => ?_
  obtain ⟨a, rfl⟩ := hs a
  obtain ⟨b, rfl⟩ := hs b
  rw [h'.injective e]

/-- The realisation of the suspension spectrum of `P` is the suspension spectrum of `|P|`. -/
instance : IsIso (comparison P) :=
  isIso_of_isHomeomorph _ (isHomeomorph_toSuspensionSpectrum _ (isHomeomorph_comparison_zero P)
    (surjective_structMap P))

variable {P}

/-- The map of suspension spectra given by a map of simplicial sets. -/
abbrev plusMap (ψ : P ⟶ P') : suspensionSpectrum (Plus P) (.inr .unit) ⟶
    suspensionSpectrum (Plus P') (.inr .unit) :=
  suspensionSpectrumMap ⟨Sum.map (SSet.toTop.map ψ) id,
    (map_continuous (SSet.toTop.map ψ).hom).sumMap continuous_id⟩ rfl

/-- The comparison is natural. -/
theorem comparison_naturality (ψ : P ⟶ P') :
    spectrumRealisation.map (SpectrumSmash.map (𝟙 _) ψ) ≫ comparison P' =
      comparison P ≫ plusMap ψ := by
  refine hom_ext_zero (surjective_structMap P) fun a => ?_
  rcases exists_inclusion_eq P a with ⟨x, rfl⟩ | rfl
  · have h : inclusion P ≫ (SpectrumSmash.map (𝟙 (FreeSpectrum.obj 0)) ψ).app 0 =
        ψ ≫ inclusion P' := rfl
    have h' := (SSet.toTop.map_comp _ _).symm.trans
      ((congrArg SSet.toTop.map h).trans (SSet.toTop.map_comp _ _))
    refine (congrArg ((comparison P').app 0) (ConcreteCategory.congr_hom h' x)).trans ?_
    refine (comparison_inclusion P' _).trans ?_
    exact (congrArg ((plusMap ψ).app 0) (comparison_inclusion P x)).symm
  · exact (Hom.app_base _ 0).trans (Hom.app_base _ 0).symm

end FreeSuspension

end FurtherTheory
