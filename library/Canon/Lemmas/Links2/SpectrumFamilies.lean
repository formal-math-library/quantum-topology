import Canon.Lemmas.CobordismProgram.InfiniteLoop.Stages
import Canon.Published2.Spectrum.SphereLevels

/-!
# Families of points of a spectrum and the infinite loop space

For a sequential spectrum `F` and a space `T` the continuous maps from `T` to the spaces of `F` form a
spectrum.  A simplex of dimension `k` of the infinite loop space of the spectrum of families over the
topological simplex of dimension `k` has a diagonal, a simplex of the infinite loop space of `F`.

* `Published2.SpectrumFamilies.families T F`: the spectrum of families.
* `Published2.SpectrumFamilies.diagonal F k`: the diagonal.
-/

open CategoryTheory Limits CobordismProgram SequentialSpectrum
open scoped unitInterval Topology

namespace Published2.SpectrumFamilies

section Families

variable (T : Type) [TopologicalSpace T] [LocallyCompactSpace T]

/-- The spectrum of the families of points of `F` with parameters in `T`. -/
def families (F : SequentialSpectrum.{0}) : SequentialSpectrum.{0} where
  space q := C(T, F.space q)
  base q := .const T (F.base q)
  structMap q := ⟨fun p => (F.structMap q).comp ((ContinuousMap.const T p.1).prodMk p.2),
    ContinuousMap.continuous_of_continuous_uncurry _ ((F.structMap q).continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk
        (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))⟩
  structMap_zero q _ := ContinuousMap.ext fun _ => F.structMap_zero q _
  structMap_one q _ := ContinuousMap.ext fun _ => F.structMap_one q _
  structMap_base q t := ContinuousMap.ext fun _ => F.structMap_base q t

variable {T} in
/-- A map of spectra acts on families. -/
def familiesMap {F F' : SequentialSpectrum.{0}} (f : F ⟶ F') : families T F ⟶ families T F' where
  app q := ⟨(f.app q).comp, ContinuousMap.continuous_postcomp _⟩
  app_base q := ContinuousMap.ext fun _ => f.app_base q
  app_structMap q s _ := ContinuousMap.ext fun _ => f.app_structMap q s _

variable {T} in
/-- A map of parameter spaces acts on families. -/
def familiesComap {T' : Type} [TopologicalSpace T'] [LocallyCompactSpace T'] (θ : C(T', T))
    (F : SequentialSpectrum.{0}) : families T F ⟶ families T' F where
  app _ := ⟨fun γ => γ.comp θ, ContinuousMap.continuous_precomp θ⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

variable {T} in
/-- The constant families. -/
def constant (F : SequentialSpectrum.{0}) : F ⟶ families T F where
  app _ := ⟨ContinuousMap.const T, ContinuousMap.continuous_const'⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

/-- The value of a family at a parameter. -/
def value (F : SequentialSpectrum.{0}) (q : ℕ) : C((families T F).space q × T, F.space q) :=
  ⟨fun p => (show C(T, F.space q) from p.1) p.2,
    continuous_eval (F := C(T, F.space q)) (X := T) (Y := F.space q)⟩

end Families

section Wedge

variable {E G : SequentialSpectrum.{0}} {m : ℕ} (ψ : Fin m → (E ⟶ G))

/-- The value of a family of `m` maps of spectra at a point and an element of `⟨m⟩`, which is the base
point for the element `0`. -/
def wedgeValue (q : ℕ) (p : E.space q × Fin (m + 1)) : G.space q :=
  Fin.cases (G.base q) (fun i => Hom.app (ψ i) q p.1) p.2

/-- The collapsed points of `E ∧ ⟨m⟩` go to the base point. -/
theorem wedgeValue_eq_base {q : ℕ} {p : E.space q × Fin (m + 1)}
    (hp : E.IsCollapsed (Fin (m + 1)) {0} q p) : wedgeValue ψ q p = G.base q := by
  obtain ⟨x, i⟩ := p
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    rcases hp with h | h
    · exact (congrArg (Hom.app (ψ i) q) h).trans ((ψ i).app_base q)
    · exact absurd h (Fin.succ_ne_zero i)

/-- The map of spectra out of the wedge `E ∧ ⟨m⟩` of `m` copies of `E` that `m` maps of spectra out
of `E` give. -/
def wedgeDesc : E.smash (Fin (m + 1)) 0 ⟶ G where
  app q := ⟨Quot.lift (wedgeValue ψ q) fun _ _ h =>
      (wedgeValue_eq_base ψ h.1).trans (wedgeValue_eq_base ψ h.2).symm,
    continuous_quot_lift _ (continuous_prod_of_discrete_right.2 fun i => by
      induction i using Fin.cases with
      | zero => exact continuous_const
      | succ i => exact (Hom.app (ψ i) q).continuous)⟩
  app_base _ := rfl
  app_structMap q t := Quot.ind fun (x, i) => by
    induction i using Fin.cases with
    | zero => exact (G.structMap_base q t).symm
    | succ i => exact (ψ i).app_structMap q t x

end Wedge

section Diagonal

variable (F : SequentialSpectrum.{0}) (k : SimplexCategoryᵒᵖ)

/-- The topological simplex. -/
abbrev Simplex : Type := stdSimplex ℝ (Fin (k.unop.len + 1))

variable {F k} in
/-- The diagonal `t ↦ (x ↦ γ(t)(x)(t))` of a family `γ` of loops in the spaces of families. -/
def diagonalLoop {q : ℕ} (γ : C(Simplex k, loopStage (families (Simplex k) F) q)) :
    C(Simplex k, loopStage F q) :=
  have h : Continuous fun p : Simplex k × (Fin q → I) => value (Simplex k) F q ((γ p.1).1 p.2, p.1) :=
    (value (Simplex k) F q).continuous.comp ((continuous_eval.comp ((continuous_subtype_val.comp
      (γ.continuous.comp continuous_fst)).prodMk continuous_snd)).prodMk continuous_fst)
  ⟨fun t => ⟨⟨fun x => value (Simplex k) F q ((γ t).1 x, t), h.comp (.prodMk_right t)⟩,
      fun x hx => congrArg (fun f => value (Simplex k) F q (f, t)) ((γ t).2 x hx)⟩,
    Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ h) _⟩

/-- The diagonal on the simplices of a loop space. -/
noncomputable def diagonalStage (q : ℕ) :
    ((loopSystem (families (Simplex k) F)).obj q).obj k ⟶ ((loopSystem F).obj q).obj k :=
  ↾fun γ => (TopCat.toSSetObjEquiv (loopStage F q) k).symm
    (diagonalLoop (TopCat.toSSetObjEquiv (loopStage (families (Simplex k) F) q) k γ))

/-- The diagonal commutes with the suspension of loops. -/
theorem diagonalStage_succ (q : ℕ) :
    ((loopSystem (families (Simplex k) F)).map (homOfLE q.le_succ)).app k ≫
        diagonalStage F k (q + 1) =
      diagonalStage F k q ≫ ((loopSystem F).map (homOfLE q.le_succ)).app k := by
  rw [SphereGamma.loopSystem_map_succ, SphereGamma.loopSystem_map_succ]
  rfl

/-- The diagonal of a simplex of the infinite loop space of the spectrum of families. -/
noncomputable def diagonal :
    (infiniteLoop.obj (families (Simplex k) F)).obj k ⟶ (infiniteLoop.obj F).obj k :=
  (isColimitOfPreserves ((evaluation _ _).obj k)
    (colimit.isColimit (loopSystem (families (Simplex k) F)))).desc
    { pt := _
      ι := NatTrans.ofSequence
        (fun q => diagonalStage F k q ≫ (colimit.ι (loopSystem F) q).app k) fun q =>
          (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (diagonalStage_succ F k q)).trans
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
              (congr_app (colimit.w (loopSystem F) (homOfLE q.le_succ)) k)).trans
                (Category.comp_id _).symm))) }

/-- The diagonal of a simplex that comes from a loop space. -/
theorem diagonal_ι {q : ℕ} (γ : ((loopSystem (families (Simplex k) F)).obj q).obj k) :
    diagonal F k ((colimit.ι (loopSystem (families (Simplex k) F)) q).app k γ) =
      (colimit.ι (loopSystem F) q).app k (diagonalStage F k q γ) :=
  ConcreteCategory.congr_hom ((isColimitOfPreserves ((evaluation _ _).obj k)
    (colimit.isColimit (loopSystem (families (Simplex k) F)))).fac _ q) γ

variable {F k}

/-- The diagonal is natural in the spectrum. -/
theorem diagonal_map {F' : SequentialSpectrum.{0}} (f : F ⟶ F')
    (a : (infiniteLoop.obj (families (Simplex k) F)).obj k) :
    diagonal F' k ((infiniteLoop.map (familiesMap f)).app k a) =
      (infiniteLoop.map f).app k (diagonal F k a) := by
  obtain ⟨q, γ, rfl⟩ := exists_eq_ι_infiniteLoop a
  rw [infiniteLoop_map_ι, diagonal_ι, diagonal_ι, infiniteLoop_map_ι]
  rfl

/-- The diagonal is natural in the simplex. -/
theorem map_diagonal {l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (a : (infiniteLoop.obj (families (Simplex k) F)).obj k) :
    (infiniteLoop.obj F).map θ (diagonal F k a) =
      diagonal F l ((infiniteLoop.map (familiesComap
        ⟨stdSimplex.map θ.unop, stdSimplex.continuous_map _⟩ F)).app l
          ((infiniteLoop.obj (families (Simplex k) F)).map θ a)) := by
  obtain ⟨q, γ, rfl⟩ := exists_eq_ι_infiniteLoop a
  have h (G : SequentialSpectrum.{0}) (x : ((loopSystem G).obj q).obj k) :
      (infiniteLoop.obj G).map θ ((colimit.ι (loopSystem G) q).app k x) =
        (colimit.ι (loopSystem G) q).app l (((loopSystem G).obj q).map θ x) :=
    (NatTrans.naturality_apply (colimit.ι (loopSystem G) q) θ x).symm
  rw [diagonal_ι, h, h, infiniteLoop_map_ι, diagonal_ι]
  rfl

end Diagonal

section Slide

variable {T : Type} [TopologicalSpace T] [LocallyCompactSpace T]

/-- A function `w` from `T` to the interval suspends the families with parameters in `T`: the family
`f` goes to `t ↦ [f(t), w(t)]`. -/
def slide (F : SequentialSpectrum.{0}) (w : C(T, I)) :
    families T F ⟶ families T (suspensionFunctor.obj F) where
  app q := ⟨fun f => (F.suspensionMk q).comp (ContinuousMap.prodMk f w),
    ContinuousMap.continuous_of_continuous_uncurry _ ((F.suspensionMk q).continuous.comp
      ((value T F q).continuous.prodMk (w.continuous.comp continuous_snd)))⟩
  app_base _ := ContinuousMap.ext fun _ => F.smashSpace_eq_base 0 (Or.inl rfl)
  app_structMap _ _ _ := rfl

open MonoidalCategory Simplicial in
/-- The structure maps of the spectrum of infinite loop spaces of suspensions, on diagonals. -/
theorem sphereLevels_σ_diagonal (E : SequentialSpectrum.{0}) (m : ℕ) {k : SimplexCategoryᵒᵖ}
    (a : (infiniteLoop.obj (families (Simplex k) ((Spectrum.sphereSmash m).obj E))).obj k)
    (e : (Δ[1] : SSet.{0}).obj k) :
    ((Spectrum.sphereLevels.obj E).σ m).app k (diagonal _ k a, e) =
      diagonal _ k ((infiniteLoop.map (slide _ (intervalWeight e))).app k a) := by
  obtain ⟨q, γ, rfl⟩ := exists_eq_ι_infiniteLoop a
  rw [diagonal_ι, infiniteLoop_map_ι, diagonal_ι]
  let F := fun m => (Spectrum.sphereSmash m).obj E
  let x : ((LoopLevels.stages F (fun _ => 𝟙 _) q).X m ⊗ Δ[1]).obj k := (diagonalStage _ k q γ, e)
  exact (congrArg (fun f => f.app k x) ((LoopLevels.ι F (fun _ => 𝟙 _) q).σ m)).symm

end Slide

end Published2.SpectrumFamilies
