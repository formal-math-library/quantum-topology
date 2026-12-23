/-
Maps into a local object that agree on the source of the map are equivalent.
-/
import Canon.Lemmas.InfinityCat.UniversalMapFactor
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.KanEdges

/-!
# Restriction along a map for which a left fibration is local is injective

If a left fibration `W` over a quasicategory is local along `g : T ⟶ T'`, two maps `T' ⟶ W` over
the base with naturally equivalent restrictions to `T` are naturally equivalent over the base. In
particular two maps out of the target of a universal map agree as soon as they agree on its source.

## Main results

* `SSet.IsLocalAlong.areNaturallyEquivalentOver`
* `SSet.IsUniversalMapTo.areNaturallyEquivalentOver`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat

noncomputable section

namespace SSet

variable {B : SSet.{u}} [Quasicategory B]

/-- Maps into a left fibration that is local along `g` are naturally equivalent over the base when
their restrictions along `g` are. -/
theorem IsLocalAlong.areNaturallyEquivalentOver {T T' W : Over B} {g : T ⟶ T'}
    (hW : leftFibrations W.hom) (h : IsLocalAlong g W) {f f' : T' ⟶ W}
    (e : AreNaturallyEquivalentOver W.hom (g ≫ f).left (g ≫ f').left) :
    AreNaturallyEquivalentOver W.hom f.left f'.left := by
  rw [isLocalAlong_iff_isEquivalence_precomp] at h
  obtain ⟨-, -, G, hG, -⟩ := h
  obtain ⟨K, K₀, K₁, hK, -⟩ := e.exists_invertibleTransformation
  have := hW.kanComplex_mapOver T.hom
  have := hW.kanComplex_mapOver T'.hom
  let pre : mapOver T'.hom W.hom ⟶ mapOver T.hom W.hom :=
    mapOver.precomp g.left (Over.w g) W.hom
  let x (φ : T' ⟶ W) : Δ[0] ⟶ mapOver T'.hom W.hom :=
    mapOver.curry T'.hom W.hom (fst T'.left Δ[0] ≫ φ.left) (by rw [Category.assoc, Over.w φ])
  have hx (φ : T' ⟶ W) :
      (T.left ◁ (x φ ≫ pre)) ≫ mapOver.ev T.hom W.hom = fst T.left Δ[0] ≫ (g ≫ φ).left := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev, whiskerRight_fst_assoc,
      Over.comp_left]
  let P : T.left ⊗ (Δ[0] ⊗ Δ[1]) ⟶ W.left := (T.left ◁ snd Δ[0] Δ[1]) ≫ K
  have hP : P ≫ W.hom = fst T.left _ ≫ T.hom := by
    simp only [P, Category.assoc, hK, whiskerLeft_fst_assoc, Over.w (g ≫ f)]
  have e₁ : AreNaturallyEquivalent (x f ≫ pre) (x f' ≫ pre) := by
    refine ⟨mapOver.curry T.hom W.hom P hP, ?_, ?_, fun _ => isInvertibleEdge_of_kanComplex _⟩
    · apply mapOver.hom_ext
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev, hx,
        ← K₀, ← Category.assoc, ← Category.assoc]
      congr 1
    · apply mapOver.hom_ext
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev, hx,
        ← K₁, ← Category.assoc, ← Category.assoc]
      congr 1
  have e₂ : AreNaturallyEquivalent (x f) (x f') :=
    ((hG.comp_left (x f)).trans (e₁.comp_right G)).trans (hG.comp_left (x f')).symm
  obtain ⟨L, L₀, L₁, -⟩ := e₂
  let pt (X : SSet.{u}) : X ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from X
  let Φ : T'.left ⊗ Δ[1] ⟶ W.left :=
    (T'.left ◁ (lift (pt Δ[1]) (𝟙 Δ[1]) ≫ L)) ≫ mapOver.ev T'.hom W.hom
  have hΦ (φ : T' ⟶ W) (ι : T'.left ⟶ T'.left ⊗ Δ[1]) (ι' : Δ[0] ⟶ Δ[0] ⊗ Δ[1])
      (hι : ι ≫ fst _ _ = 𝟙 _)
      (hι' : ι ≫ snd _ _ = pt T'.left ≫ ι' ≫ snd _ _) (hι'' : ι' ≫ fst _ _ = 𝟙 _)
      (hL : ι' ≫ L = x φ) : ι ≫ Φ = φ.left := by
    have : ι ≫ (T'.left ◁ lift (pt Δ[1]) (𝟙 Δ[1])) =
        lift (𝟙 T'.left) (pt T'.left) ≫ (T'.left ◁ ι') := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [hι]
      · apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp [hι']
    simp only [Φ, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% this, ← MonoidalCategory.whiskerLeft_comp_assoc, hL,
      mapOver.whiskerLeft_curry_ev, lift_fst_assoc, Category.id_comp]
  refine areNaturallyEquivalentOver_of_overHomotopy hW Φ
    (hΦ f ι₀ ι₀ (ι₀_fst _) ?_ (ι₀_fst _) L₀) (hΦ f' ι₁ ι₁ (ι₁_fst _) ?_ (ι₁_fst _) L₁) ?_
  · simp
  · simp
  · simp only [Φ, Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc]

/-- Two maps out of the target of a universal map agree when they agree on its source. -/
theorem IsUniversalMapTo.areNaturallyEquivalentOver {P : ObjectProperty (Over B)}
    {T U W : Over B} {η : T ⟶ U} (hη : IsUniversalMapTo P η) (hW : leftFibrations W.hom)
    (hP : P W) {f f' : U ⟶ W}
    (e : AreNaturallyEquivalentOver W.hom (η ≫ f).left (η ≫ f').left) :
    AreNaturallyEquivalentOver W.hom f.left f'.left :=
  (hη.2.2 W hW hP).areNaturallyEquivalentOver hW e

end SSet

end
