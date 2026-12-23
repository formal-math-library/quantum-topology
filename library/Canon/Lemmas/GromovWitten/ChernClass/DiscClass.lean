import Canon.Lemmas.GromovWitten.ChernClass.TorusQuotient
import Canon.Lemmas.GromovWitten.ChernClass.Transport

/-!
# The relative class of the divisor at infinity

A class of the projective completion of a bundle relative to the finite part is a disc class when it
is the class of the origin on the disc of every vector. It is then a relative form of the class of
the divisor at infinity. An orbibundle of weights one has exactly one disc class.

## Main definitions

* `GromovWitten.IsDiscClass`: disc classes.

## Main results

* `AlgebraicTopology.injective_relative_map`: relative classes along a map.
* `GromovWitten.Orbibundle.existsUnique_isDiscClass`: there is exactly one disc class.
-/

open Set OpenCochains StableMappingClass.Recon AlgebraicTopology

noncomputable section

namespace AlgebraicTopology

variable {R : Type} [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Relative classes are determined by their pull-backs** along a map that is injective in the
cohomology of the spaces, surjective in the degree below and injective there on the subsets. -/
theorem injective_relative_map (f : C(X, Y)) (S : Set Y) {n : ℕ}
    (h₁ : Function.Injective (singularCohomologyB.map R R (n + 2) f))
    (h₂ : Function.Surjective (singularCohomologyB.map R R (n + 1) f))
    (h₃ : Function.Injective (singularCohomologyB.map R R (n + 1) (f.restrictPreimage S))) :
    Function.Injective (relativeCohomology.map R R (n + 2) f (mapsTo_preimage f S)) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  let i : C(↥S, Y) := (ContinuousMap.id Y).restrict S
  let j : C(↥(f ⁻¹' S), X) := (ContinuousMap.id X).restrict (f ⁻¹' S)
  have hi : Function.Injective i := restrict_id_injective S
  have hij : ∀ {m : ℕ} (a : singularCochain Y R m),
      singularCochainMap R R m (f.restrictPreimage S) (singularCochainMap R R m i a) =
        singularCochainMap R R m j (singularCochainMap R R m f a) := fun a => by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCochainMap_comp,
      ← singularCochainMap_comp]
    rfl
  -- a primitive on the source, zero on the subset
  rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff] at hc
  obtain ⟨η, hηS, hη⟩ := mem_relativeCoboundaries_succ_iff.1 hc
  have hη' : singularCochainMap R R (n + 1) j η = 0 := hηS
  have hη'' : singularCoboundary R X R (n + 1) η = singularCochainMap R R (n + 2) f u.1 := hη
  have huS : singularCochainMap R R (n + 2) i u.1 = 0 := u.2.1
  -- a primitive on the target
  obtain ⟨θ, hθ⟩ : ∃ θ, singularCoboundary R Y R (n + 1) θ = u.1 := by
    have h0 : (Submodule.Quotient.mk ⟨u.1, u.2.2⟩ : singularCohomologyB R Y R (n + 2)) = 0 :=
      (injective_iff_map_eq_zero _).1 h₁ _ ((singularCohomologyB.map_mk ..).trans
        ((singularCohomologyB.mk_eq_zero_iff ..).2 (mem_singularCoboundaries_succ_iff.2 ⟨η, hη''⟩)))
    exact mem_singularCoboundaries_succ_iff.1 ((singularCohomologyB.mk_eq_zero_iff ..).1 h0)
  -- the difference comes from the target
  have hκ : singularCochainMap R R (n + 1) f θ - η ∈ singularCocyclesB R X R (n + 1) := by
    change singularCoboundary R _ R (n + 1) _ = 0
    rw [map_sub, ← singularCochainMap_singularCoboundary, hθ, hη'', sub_self]
  obtain ⟨b, hb⟩ := h₂ (Submodule.Quotient.mk ⟨_, hκ⟩)
  obtain ⟨l, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [singularCohomologyB.map_mk, singularCohomologyB.mk_eq_mk_iff, coe_singularCocycleMap] at hb
  obtain ⟨μ, hμ⟩ := mem_singularCoboundaries_succ_iff.1 hb
  have hl : singularCoboundary R _ R (n + 1) l.1 = 0 := l.2
  -- the corrected primitive is exact on the subset
  have hd : singularCoboundary R Y R (n + 1) (θ - l.1) = u.1 := by rw [map_sub, hl, sub_zero, hθ]
  obtain ⟨ν, hν⟩ : ∃ ν, singularCoboundary R _ R n ν =
      singularCochainMap R R (n + 1) i (θ - l.1) := by
    have hc : singularCochainMap R R (n + 1) i (θ - l.1) ∈ singularCocyclesB R _ R (n + 1) := by
      change singularCoboundary R _ R (n + 1) _ = 0
      rw [← singularCochainMap_singularCoboundary, hd, huS]
    have h0 : (Submodule.Quotient.mk ⟨_, hc⟩ : singularCohomologyB R _ R (n + 1)) = 0 := by
      refine (injective_iff_map_eq_zero _).1 h₃ _ ((singularCohomologyB.map_mk ..).trans
        ((singularCohomologyB.mk_eq_zero_iff ..).2 (mem_singularCoboundaries_succ_iff.2
          ⟨-singularCochainMap R R n j μ, ?_⟩)))
      refine Eq.trans ?_ ((coe_singularCocycleMap ..).trans (hij _)).symm
      rw [map_neg, ← singularCochainMap_singularCoboundary, hμ]
      simp only [map_sub, hη']
      abel
    exact mem_singularCoboundaries_succ_iff.1 ((singularCohomologyB.mk_eq_zero_iff ..).1 h0)
  refine (relativeCohomology.mk_eq_zero_iff ..).2 (mem_relativeCoboundaries_succ_iff.2
    ⟨θ - l.1 - singularCoboundary R Y R n (singularCochainExtend R R n i ν), ?_, ?_⟩)
  · change singularCochainMap R R (n + 1) i _ = 0
    rw [map_sub, singularCochainMap_singularCoboundary,
      singularCochainMap_singularCochainExtend _ _ hi, hν, sub_self]
  · rw [map_sub, singularCoboundary_sq_apply, sub_zero, hd]

end AlgebraicTopology

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

section

variable {V : Type} [MulAction ℂ V] [TopologicalSpace V]

/-- A class relative to the finite part is a **disc class** when it is the class of the origin on
the disc of every vector. -/
def IsDiscClass (c : relativeCohomology ℂ _ ℂ (ProjectiveCompletion.finitePart V) 2) : Prop :=
  ∀ x, relativeCohomology.map ℂ ℂ 2 (infinityDisc x) (mapsTo_infinityDisc x) c = complexClass ℂ

/-- There is exactly one disc class when the homotopy quotient of the cone has the cohomology of the
projective completion. -/
theorem existsUnique_isDiscClass [T2Space V] [ContinuousSMul ℂ V] (h : ∀ n, Function.Bijective
    (singularCohomologyB.map ℂ ℂ n (CompletionCone.borelToCompletion V))) :
    ∃! c : relativeCohomology ℂ _ ℂ (ProjectiveCompletion.finitePart V) 2, IsDiscClass c := by
  obtain ⟨ζ, hζ⟩ := exists_isInfinityClass (h 2).2
  obtain ⟨c, hc, -⟩ := isInfinityClass_iff.1 hζ
  refine ⟨c, hc, fun c' hc' => ?_⟩
  exact injective_relative_map (n := 0) (CompletionCone.borelToCompletion V)
    (ProjectiveCompletion.finitePart V) (h 2).1 (h 1).2 (bijective_map_restrictPreimage V ℂ 1).1
      (eq_of_forall_discFibre
        (fun x e => (relativeCohomology.map_map ℂ ℂ 2 _ _ _ _ _ _).trans (hc' x))
        fun x e => (relativeCohomology.map_map ℂ ℂ 2 _ _ _ _ _ _).trans (hc x))

variable {W : Type} [MulAction ℂ W] [TopologicalSpace W] (F : C(V, W))
  (h : ∀ (a : ℂ) x, F (a • x) = a • F x) (h0 : ∀ x, (0 : ℂ) • F x = F x → (0 : ℂ) • x = x)

/-- The map of the projective completions respects the finite parts. -/
theorem mapsTo_completionMap : MapsTo (completionMap F h h0) (ProjectiveCompletion.finitePart V)
    (ProjectiveCompletion.finitePart W) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨F x, rfl⟩

/-- Disc classes are natural. -/
theorem IsDiscClass.map {c : relativeCohomology ℂ _ ℂ (ProjectiveCompletion.finitePart W) 2}
    (hc : IsDiscClass c) : IsDiscClass
      (relativeCohomology.map ℂ ℂ 2 (completionMap F h h0) (mapsTo_completionMap F h h0) c) :=
  fun x => by
    have hx : MapsTo ((completionMap F h h0).comp (infinityDisc x)) ({0}ᶜ : Set ℂ)
        (ProjectiveCompletion.finitePart W) :=
      (mapsTo_completionMap F h h0).comp (mapsTo_infinityDisc x)
    exact (relativeCohomology.map_map ℂ ℂ 2 _ _ _ _ _ hx).trans (hc ⟨F x.1, mt (h0 x.1) x.2⟩)

end

/-- **The disc class** of an orbibundle of weights one exists and is unique. -/
theorem Orbibundle.existsUnique_isDiscClass {D m : ℕ} {B : Type} [TopologicalSpace B] [T2Space B]
    {chart : B → StableMappingClass.Moduli.OrbifoldChart D B} {w : Fin (m + 1) → ℕ}
    (E : Orbibundle chart w) (hw : ∀ i, w i = 1) :
    ∃! c : relativeCohomology ℂ _ ℂ (ProjectiveCompletion.finitePart E.Total) 2, IsDiscClass c :=
  have := E.t2Space
  GromovWitten.existsUnique_isDiscClass (E.bijective_map_borelToCompletion hw)

end GromovWitten
