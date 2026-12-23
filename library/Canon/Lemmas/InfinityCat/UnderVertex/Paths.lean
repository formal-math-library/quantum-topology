import Canon.Lemmas.InfinityCat.Filtered.PathFibration
import Canon.Lemmas.InfinityCat.CompactObjects.PathModel
import Canon.Lemmas.InfinityCat.UnderVertex.Subtraction

/-!
# Paths over the legs of a cocone, as maps into the total space

For a map `π : U ⟶ X` and a cylinder `h : K ⊗ Δ[1] ⟶ X` ending at a vertex `y` let `z` be the
pullback of `π` to the cylinder and `L` the fibre over `y`.  A family of paths of `z` is a map
`Φ : A ⊗ Δ[1] ⟶ U` over the legs at a map `s : A ⟶ K`, and its end is `ι₁ ≫ Φ` with `s`.
Horns and homotopies of ends are lifted in this language, and a difference of two families over
the same legs is again one.

## Main definitions and results

* `InfinityCat.legPullback`, `InfinityCat.endFibre`, `InfinityCat.isPullback_legEndIncl`.
* `InfinityCat.mkPath`, `InfinityCat.legPathMap`, `InfinityCat.pathShape`: the dictionary.
* `InfinityCat.exists_path_horn`, `InfinityCat.exists_path_homotopy`: lifting against ends.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits SSet
open SSet.Eventual (pathSpace pathEval pathBase pathMk pathEnd)

namespace InfinityCat

variable {U X K A B : SSet.{u}} (π : U ⟶ X) (h : K ⊗ Δ[1] ⟶ X) {y : X _⦋0⦌}

/-- The pullback of `π` to the cylinder of a cocone. -/
noncomputable abbrev legPullback : pullback π (legMap h) ⟶ ((Δ[0] : SSet.{u}) ⊗ K) ⊗ Δ[1] :=
  pullback.snd π (legMap h)

/-- The fibre of `π` over a vertex. -/
noncomputable abbrev endFibre (y : X _⦋0⦌) : SSet.{u} :=
  pullback π (const (X := (Δ[0] : SSet.{u})) y)

/-- Maps into the fibre over a vertex agree if they agree in the total space. -/
theorem endFibre_hom_ext {f g : A ⟶ endFibre π y}
    (e : f ≫ pullback.fst _ _ = g ≫ pullback.fst _ _) : f = g :=
  pullback.hom_ext e (stdSimplex.isTerminalObj₀.hom_ext _ _)

variable {π h} (hy : ι₁ ≫ h = const y)

/-- The fibre over the apex, times the base, maps to the pullback to the cylinder. -/
noncomputable def legEndIncl : endFibre π y ⊗ K ⟶ pullback π (legMap h) :=
  pullback.lift (fst _ _ ≫ pullback.fst _ _)
    (pullback.snd π (const (X := (Δ[0] : SSet.{u})) y) ▷ K ≫ ι₁) (by
      rw [Category.assoc, pullback.condition, comp_const, comp_const, Category.assoc,
        ι₁_comp_assoc, hy, comp_const, comp_const])

/-- The inclusion in the total space. -/
@[reassoc (attr := simp)]
theorem legEndIncl_fst : legEndIncl (π := π) hy ≫ pullback.fst _ _ = fst _ _ ≫ pullback.fst _ _ :=
  pullback.lift_fst _ _ _

/-- The fibre over the apex, times the base, is the end `1` of the pullback to the cylinder. -/
theorem isPullback_legEndIncl :
    IsPullback (legEndIncl (π := π) hy)
      (pullback.snd π (const (X := (Δ[0] : SSet.{u})) y) ▷ K) (legPullback π h) ι₁ := by
  refine ⟨⟨pullback.lift_snd _ _ _⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ lift (pullback.lift (s.fst ≫ pullback.fst _ _) (stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc s.fst, s.condition, Category.assoc,
        ι₁_comp_assoc, hy, comp_const, comp_const, comp_const]))
      (s.snd ≫ snd _ _)) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m h₁ h₂ ↦ ?_)⟩⟩
  · refine pullback.hom_ext (by rw [Category.assoc, legEndIncl_fst, lift_fst_assoc, pullback.lift_fst])
      ?_
    rw [Category.assoc, legEndIncl, pullback.lift_snd]
    refine Eq.trans ?_ s.condition.symm
    rw [lift_whiskerRight_assoc]
    refine congrArg (· ≫ ι₁) ?_
    exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  · exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  · apply CartesianMonoidalCategory.hom_ext
    · refine endFibre_hom_ext π ?_
      rw [lift_fst, pullback.lift_fst, ← h₁, Category.assoc, Category.assoc, legEndIncl_fst]
    · rw [lift_snd, ← h₂]
      simp

variable (π h)

/-- The pullback of a left fibration to the cylinder is a left fibration. -/
theorem leftFibrations_legPullback (hπ : leftFibrations π) : leftFibrations (legPullback π h) :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback π (legMap h)) hπ

/-- `Φ` is a family of paths over the legs at `s`. -/
def IsPath (s : A ⟶ K) (Φ : A ⊗ Δ[1] ⟶ U) : Prop :=
  Φ ≫ π = s ▷ Δ[1] ≫ h

variable {π h} {s : A ⟶ K} {Φ : A ⊗ Δ[1] ⟶ U}

/-- Restriction of a family of paths. -/
theorem IsPath.restrict (hΦ : IsPath π h s Φ) (j : B ⟶ A) :
    IsPath π h (j ≫ s) (j ▷ Δ[1] ≫ Φ) := by
  rw [IsPath, Category.assoc, hΦ, comp_whiskerRight_assoc]

include hy in
/-- The end of a family of paths lies over the apex. -/
theorem IsPath.end_comp (hΦ : IsPath π h s Φ) : (ι₁ ≫ Φ) ≫ π = const y := by
  rw [Category.assoc, hΦ, ι₁_comp_assoc, hy, comp_const]

/-- The start of a family of paths lies over the diagram. -/
theorem IsPath.start_comp (hΦ : IsPath π h s Φ) : (ι₀ ≫ Φ) ≫ π = s ≫ ι₀ ≫ h := by
  rw [Category.assoc, hΦ, ι₀_comp_assoc]

variable (π h) in
/-- The zero family over given legs. -/
theorem isPath_zero (G : SubtractionOver π) (s : A ⟶ K) :
    IsPath π h s ((s ▷ Δ[1] ≫ h) ≫ G.zero) :=
  G.zero_over _

/-- The family of paths given by a map into the total space. -/
noncomputable def mkPath (s : A ⟶ K) (Φ : A ⊗ Δ[1] ⟶ U) (hΦ : IsPath π h s Φ) :
    A ⟶ pathSpace (legPullback π h) :=
  pathMk (pullback.lift Φ (lift (stdSimplex.isTerminalObj₀.from A) s ▷ Δ[1]) (by
      rw [hΦ, ← comp_whiskerRight_assoc, lift_snd]))
    (lift (stdSimplex.isTerminalObj₀.from A) s) (pullback.lift_snd _ _ _)

/-- The map into the total space of a family of paths. -/
noncomputable def legPathMap (f : A ⟶ pathSpace (legPullback π h)) : A ⊗ Δ[1] ⟶ U :=
  pathEval f ≫ pullback.fst _ _

/-- The legs of a family of paths. -/
noncomputable def pathShape (f : A ⟶ pathSpace (legPullback π h)) : A ⟶ K :=
  f ≫ pathBase _ ≫ snd _ _

/-- The map of a family of paths lies over its legs. -/
theorem isPath_legPathMap (f : A ⟶ pathSpace (legPullback π h)) :
    IsPath π h (pathShape f) (legPathMap f) := by
  rw [IsPath, legPathMap, Category.assoc, pullback.condition, reassoc_of% (Eventual.pathEval_comp f),
    ← comp_whiskerRight_assoc, pathShape, Category.assoc]

/-- The dictionary returns the map. -/
@[simp]
theorem legPathMap_mkPath (hΦ : IsPath π h s Φ) : legPathMap (mkPath s Φ hΦ) = Φ := by
  rw [legPathMap, mkPath, Eventual.pathEval_pathMk, pullback.lift_fst]

/-- The dictionary returns the legs. -/
@[simp]
theorem pathShape_mkPath (hΦ : IsPath π h s Φ) : pathShape (mkPath s Φ hΦ) = s := by
  rw [pathShape, mkPath, ← Category.assoc, Eventual.pathMk_base, lift_snd]

/-- Families of paths agree if their maps and legs do. -/
theorem legPath_ext {f g : A ⟶ pathSpace (legPullback π h)} (e : legPathMap f = legPathMap g)
    (e' : pathShape f = pathShape g) : f = g := by
  have hb : f ≫ pathBase _ = g ≫ pathBase _ :=
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by simpa [pathShape] using e')
  exact Eventual.path_hom_ext (pullback.hom_ext e
    (by rw [Eventual.pathEval_comp, Eventual.pathEval_comp, hb])) hb

/-- Restriction of the family of paths of a map. -/
theorem comp_mkPath (j : B ⟶ A) (hΦ : IsPath π h s Φ) :
    j ≫ mkPath s Φ hΦ = mkPath (j ≫ s) (j ▷ Δ[1] ≫ Φ) (hΦ.restrict j) := by
  apply legPath_ext
  · rw [legPathMap, ← Eventual.pathEval_naturality, Category.assoc, legPathMap_mkPath]
    exact congrArg _ (legPathMap_mkPath hΦ)
  · rw [pathShape, Category.assoc, pathShape_mkPath]
    exact congrArg _ (pathShape_mkPath hΦ)

/-- Equal data give equal families. -/
theorem mkPath_congr {s' : A ⟶ K} {Φ' : A ⊗ Δ[1] ⟶ U} (e : s = s') (e' : Φ = Φ')
    (hΦ : IsPath π h s Φ) : mkPath s Φ hΦ = mkPath s' Φ' (e ▸ e' ▸ hΦ) := by
  subst e e'; rfl

/-- The projection of paths to their ends. -/
noncomputable abbrev endMap (hy : ι₁ ≫ h = const y) :
    pathSpace (legPullback π h) ⟶ endFibre π y ⊗ K :=
  pathEnd _ (isPullback_legEndIncl (π := π) hy)

/-- The ends of a family of paths, in the total space. -/
theorem endMap_fst (f : A ⟶ pathSpace (legPullback π h)) :
    f ≫ endMap hy ≫ fst _ _ ≫ pullback.fst _ _ = ι₁ ≫ legPathMap f := by
  rw [← legEndIncl_fst hy, legPathMap, endMap, Eventual.pathEnd_comp_assoc]

/-- The legs of the ends of a family of paths. -/
theorem endMap_snd (f : A ⟶ pathSpace (legPullback π h)) :
    f ≫ endMap hy ≫ snd _ _ = pathShape f := by
  rw [pathShape, endMap, ← Eventual.pathEnd_base (isPullback_legEndIncl (π := π) hy), Category.assoc,
    whiskerRight_snd]

/-- The ends of a family of paths are given by its map and its legs. -/
theorem endMap_eq {f : A ⟶ pathSpace (legPullback π h)} {σ : A ⟶ endFibre π y} {s : A ⟶ K}
    (e : ι₁ ≫ legPathMap f = σ ≫ pullback.fst _ _) (e' : pathShape f = s) :
    f ≫ endMap hy = lift σ s := by
  apply CartesianMonoidalCategory.hom_ext
  · refine endFibre_hom_ext π ?_
    rw [lift_fst, ← e, ← endMap_fst hy, Category.assoc, Category.assoc]
  · rw [lift_snd, ← e', ← endMap_snd hy, Category.assoc]

/-- The end of a family lying over given ends. -/
theorem ι₁_legPathMap_of_endMap {f : A ⟶ pathSpace (legPullback π h)} {σ : A ⟶ endFibre π y}
    {s : A ⟶ K} (e : f ≫ endMap hy = lift σ s) :
    ι₁ ≫ legPathMap f = σ ≫ pullback.fst _ _ ∧ pathShape f = s := by
  constructor
  · rw [← endMap_fst hy, reassoc_of% e, lift_fst_assoc]
  · rw [← endMap_snd hy, reassoc_of% e, lift_snd]

/-- The point of the fibre over `y` given by a map into the total space. -/
noncomputable abbrev toEndFibre (σ : A ⟶ U) (hσ : σ ≫ π = const y) : A ⟶ endFibre π y :=
  pullback.lift σ (stdSimplex.isTerminalObj₀.from A) (by rw [hσ, comp_const])

include hy in
/-- A left horn of paths with given ends extends. -/
theorem exists_path_horn (hπ : leftFibrations π) {n : ℕ} {i : Fin (n + 2)}
    (hi : i < Fin.last (n + 1)) (s : Δ[n + 1] ⟶ K) (τ : Δ[n + 1] ⟶ U) (hτ : τ ≫ π = const y)
    (Φ : (Λ[n + 1, i] : SSet.{u}) ⊗ Δ[1] ⟶ U) (hΦ : IsPath π h (Λ[n + 1, i].ι ≫ s) Φ)
    (hΦτ : ι₁ ≫ Φ = Λ[n + 1, i].ι ≫ τ) :
    ∃ Ψ : Δ[n + 1] ⊗ Δ[1] ⟶ U,
      IsPath π h s Ψ ∧ Λ[n + 1, i].ι ▷ Δ[1] ≫ Ψ = Φ ∧ ι₁ ≫ Ψ = τ := by
  have hz := leftFibrations_legPullback π h hπ
  have hl : HasLiftingProperty Λ[n + 1, i].ι (endMap (π := π) hy) :=
    Eventual.leftFibrations_pathEnd (isPullback_legEndIncl (π := π) hy) hz _
      (leftHornInclusions.intro i hi)
  have sq : CommSq (mkPath _ Φ hΦ) Λ[n + 1, i].ι (endMap (π := π) hy)
      (lift (toEndFibre τ hτ) s) := ⟨by
    rw [endMap_eq hy (σ := Λ[n + 1, i].ι ≫ toEndFibre τ hτ)
      (by rw [legPathMap_mkPath, Category.assoc, pullback.lift_fst, hΦτ]) (pathShape_mkPath hΦ),
      comp_lift]⟩
  obtain ⟨he, hs⟩ := ι₁_legPathMap_of_endMap hy sq.fac_right
  refine ⟨legPathMap sq.lift, (by have := isPath_legPathMap (π := π) sq.lift; rwa [IsPath, hs] at this), ?_, by rw [he, pullback.lift_fst]⟩
  rw [legPathMap, Eventual.pathEval_naturality_assoc, sq.fac_left]
  exact legPathMap_mkPath hΦ

include hy in
/-- A homotopy of ends lifts to paths, relative to a monomorphism. -/
theorem exists_path_homotopy (hπ : leftFibrations π) (j : B ⟶ A) [Mono j]
    (s : A ⊗ Δ[1] ⟶ K) (τ : A ⊗ Δ[1] ⟶ U) (hτ : τ ≫ π = const y)
    (Φ : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ U) (Φ₀ : A ⊗ Δ[1] ⟶ U)
    (hΦ : IsPath π h (j ▷ Δ[1] ≫ s) Φ) (hΦτ : ι₁ ≫ Φ = j ▷ Δ[1] ≫ τ)
    (hΦ₀ : IsPath π h (ι₀ ≫ s) Φ₀) (hΦ₀τ : ι₁ ≫ Φ₀ = ι₀ ≫ τ)
    (hc : j ▷ Δ[1] ≫ Φ₀ = (ι₀ : B ⟶ B ⊗ Δ[1]) ▷ Δ[1] ≫ Φ) :
    ∃ Ψ : (A ⊗ Δ[1]) ⊗ Δ[1] ⟶ U, IsPath π h s Ψ ∧ (j ▷ Δ[1]) ▷ Δ[1] ≫ Ψ = Φ ∧
      (ι₀ : A ⟶ A ⊗ Δ[1]) ▷ Δ[1] ≫ Ψ = Φ₀ ∧ ι₁ ≫ Ψ = τ := by
  have hz := leftFibrations_legPullback π h hπ
  have hq := Eventual.leftFibrations_pathEnd (isPullback_legEndIncl (π := π) hy) hz
  obtain ⟨L, hL, hLu, hL₀⟩ := hq.exists_homotopy_lift j (lift (toEndFibre τ hτ) s)
    (mkPath _ Φ hΦ) (mkPath _ Φ₀ hΦ₀)
    (by
      rw [comp_lift]
      exact endMap_eq hy (by rw [legPathMap_mkPath, Category.assoc, pullback.lift_fst, hΦτ])
        (pathShape_mkPath hΦ))
    (by
      rw [comp_lift]
      exact endMap_eq hy (by rw [legPathMap_mkPath, Category.assoc, pullback.lift_fst, hΦ₀τ])
        (pathShape_mkPath hΦ₀))
    (by
      rw [comp_mkPath, comp_mkPath]
      exact mkPath_congr (by rw [← ι₀_comp_assoc]) hc _)
  obtain ⟨he, hs⟩ := ι₁_legPathMap_of_endMap hy hL
  refine ⟨legPathMap L, (by have := isPath_legPathMap (π := π) L; rwa [IsPath, hs] at this), ?_, ?_, by rw [he, pullback.lift_fst]⟩
  · rw [legPathMap, Eventual.pathEval_naturality_assoc, hLu]
    exact legPathMap_mkPath hΦ
  · rw [legPathMap, Eventual.pathEval_naturality_assoc, hL₀]
    exact legPathMap_mkPath hΦ₀

end InfinityCat
