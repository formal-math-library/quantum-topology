import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.Levels
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.SplitBases
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebCohomology

/-!
# Maps between the pieces of the weight filtration

The pieces of the weight filtration for neighbouring levels of a letter have a correspondence, which
is a projective bundle over one of them. It gives a map between the pieces. The maps of two letters
commute. The direct images have to commute with the restrictions to closed parts.

## Main definitions

* `FurtherNotions.WebsterWilliamson.ClosedBaseChange N k F ℓ`: direct images commute with restrictions.
* `FurtherNotions.WebsterWilliamson.stepDegree σ n`: the exponent of the last power of a Chern class.
* `FurtherNotions.WebsterWilliamson.stepArrow`: the map for a change of the level of a letter.

## Main results

* `FurtherNotions.WebsterWilliamson.stepArrow_comp_stepArrow`: the maps of two letters commute.
-/

open CategoryTheory DerivedCategory Functor Limits Abelian WebsterWilliamson QuotientStack Web
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

variable {N : ℕ} {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ)

/-- The powers of the Chern class of an index that is split off are a basis of extensions. -/
theorem isExtBasis_of_card_eq [IsAlgClosed F] {V V' : Web N} {f : V'.Hom V} {x : V.Edge}
    {p : Fin N} (h : f.IsSplit x p) {d : ℕ} (hd : Fintype.card {q // V.edge x q = V.edge x p} = d)
    (hf : (f.map k).IsSmooth) (b : ℤ)
    (X : Sheaf (etaleTopology (V.stack k) F) (ModuleCat.{0} ℤ_[ℓ])) (n : ℕ) :
    IsExtBasis (inverseImage hf ℤ_[ℓ])
      (fun i : Fin d ↦ c.inverseImagePow h.character hf b i) X n := by
  subst hd
  exact h.isSplitting.isExtBasis c (V.surjective_value_blockBundle k x _) hf
    ((V.blockBundle k x _).isExtBasis_projection c b n _)

section Sources

variable {c} {S T T' : QuotientStack k} {P Q : ClosedOver S} {f : P.Hom Q} {d : ℕ}

/-- The powers of a Chern class are a basis for a direct image, if they are one for the inverse
images under the map of the sources. The sources are given by equations. -/
theorem ClosedOver.Hom.isSplit_of_heq (hs : ∀ (A : Type) [CommRing A] [Algebra k A]
      (x : P.source.Points A), f.toMap.onPoints x ∈ Q.support.1 A → x ∈ P.support.1 A)
    (hc : ∀ (A : Type) [CommRing A] [Algebra k A] (x : P.source.Points A),
      x ∈ P.closed.1 A → f.toMap.onPoints x ∈ Q.closed.1 A)
    (hP : P.source = T) (hQ : Q.source = T') {φ : Map T T'} (hφ : φ.IsSmooth) (e : HEq f.toMap φ)
    {χ : Character P.source} {χ' : Character T} (eχ : HEq χ χ')
    (h : ∀ (b : ℤ) (X : Sheaf (etaleTopology T' F) (ModuleCat.{0} ℤ_[ℓ])) (m : ℕ),
      IsExtBasis (inverseImage hφ ℤ_[ℓ]) (fun i : Fin (d + 1) ↦ c.inverseImagePow χ' hφ b i) X m)
    (hN : ∀ (U : OpenPart T') (b : ℤ), IsIso ((closedPart F ℤ_[ℓ] U false).map
      ((inverseImage (F := F) hφ ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.map
        ((toClosed F ℤ_[ℓ] (openPreimage φ U)).app (constantTwist F ℓ T b))))) :
    f.IsSplit c χ d := by
  subst hP hQ
  obtain rfl := eq_of_heq e
  obtain rfl := eq_of_heq eχ
  obtain rfl : @hφ = @f.isSmooth := rfl
  have e : openPreimage f.toMap Q.closed = P.closed := by
    refine Subtype.ext (funext fun A ↦ funext fun _ ↦ funext fun _ ↦ SetLike.ext fun x ↦ ?_)
    exact ⟨f.mem_closed A x, hc A x⟩
  exact fun b _ ht ↦ f.isImageBasis_pull c ht hs hc χ (h b) (e ▸ hN Q.closed b)

/-- The powers of a Chern class are a basis for the direct image of a smooth quotient stack with the
inverse images of two open parts. -/
theorem isSplit_fromPullback {ψ : Map T Q.source} {hψ : ψ.IsSmooth} (hQ : Q.source = T')
    {φ : Map T T'} (hφ : φ.IsSmooth) (e : HEq ψ φ) {χ : Character T}
    (h : ∀ (b : ℤ) (X : Sheaf (etaleTopology T' F) (ModuleCat.{0} ℤ_[ℓ])) (m : ℕ),
      IsExtBasis (inverseImage hφ ℤ_[ℓ]) (fun i : Fin (d + 1) ↦ c.inverseImagePow χ hφ b i) X m)
    (hN : ∀ (U : OpenPart T') (b : ℤ), IsIso ((closedPart F ℤ_[ℓ] U false).map
      ((inverseImage (F := F) hφ ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.map
        ((toClosed F ℤ_[ℓ] (openPreimage φ U)).app (constantTwist F ℓ T b))))) :
    (Q.fromPullback hψ).IsSplit c χ d :=
  ClosedOver.Hom.isSplit_of_heq (T := T) (T' := T') (fun _ _ _ _ hx ↦ hx) (fun _ _ _ _ hx ↦ hx) rfl
    hQ hφ e .rfl h hN

end Sources

variable (k F ℓ N) in
/-- The direct image of the constant sheaf commutes with the restriction to closed parts, for webs
with finitely many vertices and edges. -/
def ClosedBaseChange : Prop :=
  ∀ (V : Web N) [Finite V.Vertex] [Finite V.Edge] (D : V.Edge → Set (Fin N))
    (U : OpenPart (V.stack k)) (b : ℤ),
    IsIso ((closedPart F ℤ_[ℓ] U false).map ((inverseImage (F := F) (V.isSmooth_fromRefined D k)
      ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.map
        ((toClosed F ℤ_[ℓ] (openPreimage ((V.fromRefined D).map k) U)).app
          (constantTwist F ℓ ((V.refined D).stack k) b))))

variable {W : Web N} {ι : Type} {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)}

section Split

variable (hκ : Function.Injective fun t ↦ W.right (κ t).vertex) {σ : ι → ℤˣ} {A B L : ι → ℕ} {t : ι}
  {n : Fin (m t)} {d : ℕ} (hd : σ t = 1 ∧ d = n ∨ σ t = -1 ∧ d + 1 + n = m t)
  (hs : ∀ i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
    W.edge (W.right (κ t).vertex) ((κ t).col j)) (hN : ClosedBaseChange N k F ℓ)

section Pull

variable {V V' : Web N} {a' : V'.Hom (kernelWeb κ B)} (ha' : (a'.map k).IsSmooth) {g : V.Hom V'}
  (hg : (g.map k).IsSmooth) (h : ((a'.comp g).map k).IsSmooth) {χ : Character (V.stack k)} {c}

/-- The powers of a Chern class are a basis for a direct image over the one of a level. -/
theorem isSplit_pullKernelOver (hX : ∀ (b : ℤ) (X : Sheaf (etaleTopology (V'.stack k) F)
      (ModuleCat.{0} ℤ_[ℓ])) (m : ℕ), IsExtBasis (inverseImage hg ℤ_[ℓ])
        (fun i : Fin (d + 1) ↦ c.inverseImagePow χ hg b i) X m)
    (hN : ∀ (U : OpenPart (V'.stack k)) (b : ℤ), IsIso ((closedPart F ℤ_[ℓ] U false).map
      ((inverseImage (F := F) hg ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.map ((toClosed F ℤ_[ℓ]
        (openPreimage (g.map k) U)).app (constantTwist F ℓ (V.stack k) b))))) :
    (pullKernelOver (σ := σ) hκ ha' hg h).IsSplit c χ d :=
  ClosedOver.Hom.isSplit_of_heq (T := V.stack k) (T' := V'.stack k)
    (fun _ _ _ _ ↦ mem_support_pullKernelOver hκ ha' h)
    (fun _ _ _ _ ↦ mem_closed_pullKernelOver hκ ha' h) rfl rfl hg .rfl .rfl hX hN

end Pull

include hd in
/-- The level and the exponent of the last power. -/
theorem IsStep.eq_or_degree (h : IsStep σ t n A B) :
    B t = n + 1 ∧ d = n ∨ B t = n ∧ d + 1 + n = m t := by
  obtain ⟨hσ, hA, hB⟩ | ⟨hσ, hA, hB⟩ := h.eq_or
  · exact .inl ⟨hB, (hd.resolve_right fun h ↦ by simp [hσ] at h).2⟩
  · exact .inr ⟨hB, (hd.resolve_left fun h ↦ by simp [hσ] at h).2⟩

variable [IsAlgClosed F] [Finite W.Vertex] [Finite W.Edge]

include hd hs hN

/-- The powers of a Chern class are a basis for the correspondence of neighbouring levels. -/
theorem isSplit_right_levelCorrespondence (h : IsStep σ t n A B) :
    (levelCorrespondence (k := k) hκ h).right.IsSplit c (levelCorrespondence hκ h).character d :=
  isSplit_fromPullback (Q := kernelOver k hκ σ B) (T' := (kernelWeb κ B).stack k)
    (hψ := (kernelWeb κ B).isSmooth_fromRefined (kernelColumns (W := W) κ A) k) rfl
    ((kernelWeb κ B).isSmooth_fromRefined (kernelColumns (W := W) κ A) k) .rfl
    (fun b X m ↦ isExtBasis_of_card_eq c (isSplit_fromMiddleWeb hκ h.neighbours h.eq_of_ne)
      (card_kernelWeb_edge_eq hκ (h.eq_or_degree hd) hs) _ b X m)
    fun U b ↦ @hN (kernelWeb κ B) ‹Finite W.Vertex› ‹Finite W.Edge› _ U b

/-- The powers of a Chern class are a basis for the correspondence of several levels. -/
theorem isSplit_second_levelSquare {s : ι} {n' : Fin (m s)} {B' : ι → ℕ} (hst : s ≠ t)
    (h₁ : IsStep σ t n A B) (h₁' : IsStep σ s n' B L) (h₂ : IsStep σ s n' A B')
    (h₂' : IsStep σ t n B' L) :
    (levelSquare (k := k) hκ hst h₁ h₁' h₂ h₂').second₁.IsSplit c
      ((levelCorrespondence hκ h₁).character.pullback
        (levelSquare hκ hst h₁ h₁' h₂ h₂').first₁.toMap) d := by
  have h₃ := isSplit_fromRefined_middleWeb (I := L) hκ h₁.neighbours h₁.eq_of_ne
  have e : (levelCorrespondence hκ h₁).character.pullback
      (levelSquare hκ hst h₁ h₁' h₂ h₂').first₁.toMap = h₃.character (k := k) :=
    pullback_character_eq (isSplit_fromMiddleWeb hκ h₁.neighbours h₁.eq_of_ne)
      h₃ (fromTotalWeb hκ _ _) rfl
  rw [e]
  exact isSplit_pullKernelOver (V' := middleWeb κ L B) hκ
    (a' := (kernelWeb κ L).fromRefined (kernelColumns (W := W) κ B))
    (g := (middleWeb κ L B).fromRefined (kernelColumns (W := W) κ A)) (isSmooth_fromRefined _ _ k)
      (isSmooth_fromRefined _ _ k) isSmooth_totalToLevel (fun b X m ↦ isExtBasis_of_card_eq c h₃
        (card_middleWeb_edge_eq hκ (h₁.eq_or_degree hd) hs (h₁'.eq_of_ne t hst.symm).symm)
          (isSmooth_fromRefined _ _ k) b X m)
    fun U b ↦ @hN (middleWeb κ L B) ‹Finite W.Vertex› ‹Finite W.Edge› _ U b

end Split

section Arrows

variable [IsAlgClosed F] [Finite W.Vertex] [Finite W.Edge]
  (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)
  (hs : ∀ t i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
    W.edge (W.right (κ t).vertex) ((κ t).col j)) (hN : ClosedBaseChange N k F ℓ)
  {σ : ι → ℤˣ} {A B B' L : ι → ℕ} {s t : ι} {n : Fin (m t)} {n' : Fin (m s)}

variable (σ) in
/-- The exponent of the last power of a Chern class for a change of the level. -/
def stepDegree (n : Fin (m t)) : ℕ :=
  if σ t = 1 then n else m t - 1 - n

/-- The exponent of the last power is one less than the rank of the vector bundle. -/
theorem stepDegree_eq (n : Fin (m t)) : σ t = 1 ∧ stepDegree σ n = n ∨
    σ t = -1 ∧ stepDegree σ n + 1 + n = m t := by
  obtain h | h := Int.units_eq_one_or (σ t)
  · exact .inl ⟨h, if_pos h⟩
  · refine .inr ⟨h, ?_⟩
    rw [stepDegree, if_neg (by simp [h])]
    lia

/-- The map for a change of the level of one letter. -/
def stepArrow (h : IsStep σ t n A B) {b b' : ℤ} (e : b' + stepDegree σ n = b) :
    (kernelOver k hκ σ A).image F ℓ b ⟶ (kernelOver k hκ σ B).image F ℓ b' :=
  Correspondence.arrow (isSplit_right_levelCorrespondence c hκ (stepDegree_eq n) (hs t) hN h) e

/-- The maps for two letters commute. -/
theorem stepArrow_comp_stepArrow (hst : s ≠ t) (h₁ : IsStep σ t n A B) (h₁' : IsStep σ s n' B L)
    (h₂ : IsStep σ s n' A B') (h₂' : IsStep σ t n B' L) {b b₁ b₂ b' : ℤ}
    (e₁ : b₁ + stepDegree σ n = b) (e₁' : b' + stepDegree σ n' = b₁)
    (e₂ : b₂ + stepDegree σ n' = b) (e₂' : b' + stepDegree σ n = b₂) :
    stepArrow c hκ hs hN h₁ e₁ ≫ stepArrow c hκ hs hN h₁' e₁' =
      stepArrow c hκ hs hN h₂ e₂ ≫ stepArrow c hκ hs hN h₂' e₂' :=
  Correspondence.arrow_comp_arrow (levelSquare hκ hst h₁ h₁' h₂ h₂') _ _ _ _
    (isSplit_second_levelSquare c hκ (stepDegree_eq n) (hs t) hN hst h₁ h₁' h₂ h₂') e₁ e₁' e₂ e₂'

end Arrows

end FurtherNotions.WebsterWilliamson
