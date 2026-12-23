import Canon.CobordismProgram.SpectrumStabilisation

/-!
# The colimit of a sequence of spectra of simplicial sets

For a sequence `S 0 ⟶ S 1 ⟶ ⋯` of spectra of simplicial sets this file makes the colimits of the
levels into a spectrum.

* `Published2.SpectrumColimit.spectrum S s`: the colimit.
* `Published2.SpectrumColimit.desc`: the map out of the colimit.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial CobordismProgram
open SSet (loopEval)

noncomputable section

namespace Published2.SpectrumColimit

variable (S : ℕ → SSet.Spectrum.{u}) (s : ∀ q, S q ⟶ S (q + 1))

/-- The sequence of the levels of index `m`. -/
abbrev system (m : ℕ) : ℕ ⥤ SSet.{u} :=
  Functor.ofSequence (X := fun q => (S q).X m) fun q => (s q).app m

/-- The colimit of the levels of index `m`. -/
abbrev level (m : ℕ) : SSet.{u} := colimit (system S s m)

/-- The map of a level to the colimit. -/
abbrev incl (q m : ℕ) : (S q).X m ⟶ level S s m := colimit.ι (system S s m) q

/-- The maps to the colimit commute with the maps of the sequence. -/
theorem app_incl (q m : ℕ) : (s q).app m ≫ incl S s (q + 1) m = incl S s q m :=
  (congrArg (· ≫ _) (Functor.ofSequence_map_homOfLE_succ _ q).symm).trans
    (colimit.w (system S s m) (homOfLE q.le_succ))

/-- The base point of the colimit of the levels of index `m`. -/
def base (m : ℕ) : 𝟙_ SSet.{u} ⟶ level S s m := (S 0).base m ≫ incl S s 0 m

/-- The maps to the colimit keep the base points. -/
theorem base_incl (q m : ℕ) : (S q).base m ≫ incl S s q m = base S s m := by
  induction q with
  | zero => rfl
  | succ q ih => rw [← ih, ← app_incl S s q m, ← Category.assoc, (s q).base m]

/-- The adjoint structure map of a term of the sequence, with values in the loops of the colimit. -/
abbrev inclLoop (q m : ℕ) : (S q).X m ⟶
    SSet.SymmetricSpectrum.loopLevel (level S s (m + 1)) (base S s (m + 1)) :=
  (S q).adjointStructureMap m ≫ LoopLevel.map (incl S s q (m + 1)) (base_incl S s q (m + 1))

/-- The adjoint structure maps commute with the maps of the sequence. -/
theorem app_inclLoop (q m : ℕ) : (s q).app m ≫ inclLoop S s (q + 1) m = inclLoop S s q m := by
  rw [← Category.assoc, SimplicialStabilisation.adjointStructureMap_naturality, Category.assoc]
  exact congrArg (_ ≫ ·) (LoopLevel.map_map _ _ _ _ (app_incl S s q (m + 1)) _)

/-- The adjoint structure map of the colimit. -/
def adjoint (m : ℕ) : level S s m ⟶
    SSet.SymmetricSpectrum.loopLevel (level S s (m + 1)) (base S s (m + 1)) :=
  colimit.desc (system S s m)
    { pt := _
      ι := NatTrans.ofSequence (fun q => inclLoop S s q m) fun q =>
        (congrArg (· ≫ _) (Functor.ofSequence_map_homOfLE_succ _ q)).trans
          ((app_inclLoop S s q m).trans (Category.comp_id _).symm) }

/-- The adjoint structure map of the colimit on a term of the sequence. -/
theorem incl_adjoint (q m : ℕ) : incl S s q m ≫ adjoint S s m = inclLoop S s q m :=
  colimit.ι_desc _ _

/-- The adjoint structure map of the colimit keeps the base point. -/
theorem base_adjoint (m : ℕ) : base S s m ≫ adjoint S s m =
    SimplicialStabilisation.baseLoop (base S s (m + 1)) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (incl_adjoint S s 0 m)).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (SimplicialStabilisation.base_adjointStructureMap (S 0) m)).trans
        (SimplicialStabilisation.baseLoop_map _ _))))

/-- The colimit of a sequence of spectra: its levels are the colimits of the levels. -/
def spectrum : SSet.Spectrum.{u} :=
  SSet.Spectrum.mk (level S s) (base S s) (fun m => (adjoint S s m ▷ Δ[1]) ≫ loopEval)
    (fun m => by
      rw [← comp_whiskerRight_assoc, base_adjoint]
      exact SimplicialStabilisation.baseLoop_eval _)
    (fun m => LoopLevel.boundary_eval _)

/-- The map of a term of the sequence to the colimit. -/
def ι (q : ℕ) : S q ⟶ spectrum S s :=
  SSet.Spectrum.Hom.mk (fun m => incl S s q m) (base_incl S s q) fun m => by
    change _ = (incl S s q m ▷ Δ[1]) ≫ (adjoint S s m ▷ Δ[1]) ≫ loopEval
    rw [← comp_whiskerRight_assoc, incl_adjoint, LoopLevel.comp_map_loopEval,
      SimplicialStabilisation.adjointStructureMap_eval]
    rfl

/-- The maps to the colimit commute with the maps of the sequence. -/
theorem comp_ι (q : ℕ) : s q ≫ ι S s (q + 1) = ι S s q :=
  SSet.Spectrum.Hom.ext (funext fun m => app_incl S s q m)

/-- Two maps out of the colimit are equal if they agree on the terms of the sequence. -/
theorem hom_ext {X : SSet.Spectrum.{u}} {f g : spectrum S s ⟶ X}
    (h : ∀ q, ι S s q ≫ f = ι S s q ≫ g) : f = g :=
  SSet.Spectrum.Hom.ext (funext fun m => colimit.hom_ext fun q =>
    congrArg (fun φ => SSet.Spectrum.Hom.app φ m) (h q))

section Desc

variable {X : SSet.Spectrum.{u}} (f : ∀ q, S q ⟶ X) (hf : ∀ q, s q ≫ f (q + 1) = f q)

/-- The map out of a level of the colimit given by maps of the terms of the sequence. -/
def descApp (m : ℕ) : level S s m ⟶ X.X m :=
  colimit.desc (system S s m)
    { pt := _
      ι := NatTrans.ofSequence (fun q => (f q).app m) fun q =>
        (congrArg (· ≫ _) (Functor.ofSequence_map_homOfLE_succ _ q)).trans
          ((congrArg (fun φ => SSet.Spectrum.Hom.app φ m) (hf q)).trans (Category.comp_id _).symm) }

/-- The map out of a level of the colimit, on a term of the sequence. -/
theorem incl_descApp (q m : ℕ) : incl S s q m ≫ descApp S s f hf m = (f q).app m :=
  colimit.ι_desc _ _

/-- The map out of a level of the colimit keeps the base point. -/
theorem base_descApp (m : ℕ) : base S s m ≫ descApp S s f hf m = X.base m :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (incl_descApp S s f hf 0 m)).trans ((f 0).base m))

/-- The maps out of the levels commute with the adjoint structure maps. -/
theorem adjoint_descApp (m : ℕ) :
    adjoint S s m ≫ LoopLevel.map (descApp S s f hf (m + 1)) (base_descApp S s f hf (m + 1)) =
      descApp S s f hf m ≫ X.adjointStructureMap m := by
  refine colimit.hom_ext fun q => ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (incl_adjoint S s q m)).trans ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) (incl_descApp S s f hf q m).symm)
  refine Eq.trans ?_ (SimplicialStabilisation.adjointStructureMap_naturality (f q) m).symm
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (LoopLevel.map_map _ _ _ _ (incl_descApp S s f hf q (m + 1)) _))

/-- The map out of the colimit given by maps of the terms of the sequence. -/
def desc : spectrum S s ⟶ X :=
  SSet.Spectrum.Hom.mk (descApp S s f hf) (base_descApp S s f hf) fun m => by
    change ((adjoint S s m ▷ Δ[1]) ≫ loopEval) ≫ descApp S s f hf (m + 1) =
      (descApp S s f hf m ▷ Δ[1]) ≫ X.σ m
    rw [← LoopLevel.comp_map_loopEval _ _ (base_descApp S s f hf (m + 1)), adjoint_descApp,
      comp_whiskerRight, Category.assoc, SimplicialStabilisation.adjointStructureMap_eval]

/-- The map out of the colimit, on a term of the sequence. -/
theorem ι_desc (q : ℕ) : ι S s q ≫ desc S s f hf = f q :=
  SSet.Spectrum.Hom.ext (funext fun m => incl_descApp S s f hf q m)

end Desc

end Published2.SpectrumColimit
