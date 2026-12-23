/-
Two unions with a common part have a common subgroup that keeps the types of its fibre classes.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.CommonParts
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.Exchange
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Proofs.PartTypes

/-!
# Unions that can be compared, with types

Two three-manifolds have the same incompressible boundary, and the path classes in the pieces that
meet it correspond.  Let this correspondence extend to larger parts that are bounded by bands, so
that the ends of these bands correspond and lead to free Seifert pieces.  Then any two unions with a
common part have a common subgroup which keeps the types of the fibre classes that come from this
part.  So the unions can be compared in the sense of `UniversalPairing.UnionMarks.HasTypedParts`.

## Main results

* `UniversalPairing.keepsTypes_unionMarks`: the types of the marks of a part.
* `UniversalPairing.exists_keepsVisibleTypes`: the common subgroup.
* `UniversalPairing.hasTypedParts_unionMarks`: the unions can be compared.
-/

open Function Set MulAction BordismB FieldTheoryResults.UniversalPairing
open NormalSurfaces.TorusUniqueness (TopBandFamily)

noncomputable section

namespace UniversalPairing

/-- Isomorphisms of the two groups keep the types, too. -/
theorem KeepsVisibleTypes.comp {H Γ Γ' Δ Δ' : Type} [Group H] [Group Γ] [Group Γ'] [Group Δ]
    [Group Δ'] {K : Subgroup Γ} {f : H →* Γ} {f' : H →* Γ'} (h : KeepsVisibleTypes K f f')
    (e : Γ ≃* Δ) (e' : Γ' ≃* Δ') :
    KeepsVisibleTypes (K.map e.toMonoidHom) (e.toMonoidHom.comp f) (e'.toMonoidHom.comp f') := by
  intro t u hv ε g r α β ht
  have h1 : HasSeifertType ε g α β (f t) (f u) := by simpa using ht.map e.symm
  have he : Injective e.toMonoidHom := e.injective
  refine (h (hv.imp (fun ⟨_, ⟨k, hk, rfl⟩, h2⟩ => ⟨k, hk, PowerClass.map_injective he h2⟩)
    fun h2 => (isLarge_map_iff he).1 ?_) h1).map e'
  rw [Subgroup.map_inf _ _ _ he, ← PowerClass.stabilizer_map_equiv]
  exact h2

section Arcs

variable {N O O' P P' E E' : Type} [TopologicalSpace N] [TopologicalSpace O] [TopologicalSpace O']
  [TopologicalSpace P] [TopologicalSpace P'] [TopologicalSpace E] [TopologicalSpace E']
  {σ : C(N, O)} {σ' : C(N, O')} {ε : C(O, P)} {ε' : C(O', P')} {e : C(E, P)} {e' : C(E', P')}
  {φ : ArcEquiv σ σ'} {ψ : ArcEquiv (ε.comp σ) (ε'.comp σ')}

/-- The inverse correspondence of larger parts extends that of smaller ones. -/
theorem ArcEquiv.Extends.symm (h : ψ.Extends φ) :
    ArcEquiv.Extends (ε := ε') (ε' := ε) ψ.symm φ.symm := fun s t p p' hp =>
  (ψ.toEquiv s t).symm_apply_eq.2 (h p' p ((φ.toEquiv s t).symm_apply_eq.1 hp).symm).symm

/-- The correspondence of a larger part with itself extends that of a smaller one. -/
theorem ArcEquiv.extends_refl :
    ArcEquiv.Extends (ε := ε) (ε' := ε) (.refl (ε.comp σ)) (.refl σ) := fun _ _ _ _ hp =>
  congrArg (FundamentalGroupoid.map ε).map hp

/-- If a correspondence carries the subgroups of a subspace to those of another one, then so does
its inverse. -/
theorem ArcEquiv.map_symm_mem_arcSubgroups_iff {φ : ArcEquiv σ σ'} {e : C(E, O)} {e' : C(E', O')}
    (h : ∀ s D, D.map (φ.groupEquiv s).toMonoidHom ∈ arcSubgroups e' (σ' s) ↔
      D ∈ arcSubgroups e (σ s)) (s : N) (D : Subgroup (FundamentalGroup O' (σ' s))) :
    D.map (φ.symm.groupEquiv s).toMonoidHom ∈ arcSubgroups e (σ s) ↔
      D ∈ arcSubgroups e' (σ' s) := by
  rw [← h, Subgroup.map_map, show (φ.groupEquiv s).toMonoidHom.comp
    (φ.symm.groupEquiv s).toMonoidHom = MonoidHom.id _ from
      MonoidHom.ext (φ.groupEquiv s).apply_symm_apply, Subgroup.map_id]

end Arcs

variable {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S} {a : ∀ x, (A x).carrier}
  {g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))}
  {hA : MarksAgree A} {hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s)}
  {hfin : ∀ x, Finite (orbitRel.Quotient (FundamentalGroup (A x).carrier (a x)) (sideMarks a x))}

/-- **The types of the marks of a part** are types of visible fibre classes. -/
theorem keepsTypes_unionMarks {R : Type} {s t : R → ConnectedComponents S.carrier}
    {outer : ∀ x, R → FundamentalGroup (A x).carrier (a x)} {hglue} {x : Bool}
    {X X' : ClosedOrientedManifold 3} {i : C((A x).carrier, X.carrier)}
    {i' : C((A x).carrier, X'.carrier)} (hi : IsPart A x i) {H : Type} [Group H]
    {f : H →* FundamentalGroup X.carrier (i (a x))}
    {f' : H →* FundamentalGroup X'.carrier (i' (a x))}
    (h : KeepsVisibleTypes (FundamentalGroup.map i (a x)).range f f') :
    (unionMarks (g := g) (hA := hA) (hinj := hinj) (hfin := hfin) (s := s) (t := t)
      (outer := outer) hglue).KeepsTypes hi f f' := by
  rintro u v w ⟨hc, hw⟩ _ _ _ _ _ huv
  have h1 := (Mark.isVisible_footprint_iff (hA.injective_map hi _)).1
    ((footprint_sideMark hA hi w).symm ▸ w.2.1)
  rw [show sideMark hA hi w = _ from hw] at h1
  exact h h1 huv

section Parts

variable [∀ x, ConnectedSpace (A x).carrier] {F E : ∀ x, TopBandFamily (A x).carrier}
  {φ : ArcEquiv (boundaryPartMap (A false) (F false)) (boundaryPartMap (A true) (F true))}
  {ψ : ArcEquiv (boundaryPartMap (A false) (E false)) (boundaryPartMap (A true) (E true))}
  (hFE : ∀ x, boundaryPart (A x) (F x) ⊆ boundaryPart (A x) (E x))
  (hψ : ArcEquiv.Extends (σ := boundaryPartMap (A false) (F false))
    (σ' := boundaryPartMap (A true) (F true)) (ε := .inclusion (hFE false))
    (ε' := .inclusion (hFE true)) ψ φ)
  (hends : ∀ s D, D.map (ψ.groupEquiv s).toMonoidHom ∈
      arcSubgroups (interMap (E true).ends (boundaryPart (A true) (E true)))
        (boundaryPartMap (A true) (E true) s) ↔
    D ∈ arcSubgroups (interMap (E false).ends (boundaryPart (A false) (E false)))
      (boundaryPartMap (A false) (E false) s))
include hψ hends

/-- **A common subgroup** of two unions with a common part keeps the types of visible classes. -/
theorem exists_keepsVisibleTypes {x y y' : Bool} {X X' a b a' b' i j i' j'}
    (h : (A y).IsUnionAlong (A x) a b X i j) (h' : (A y').IsUnionAlong (A x) a' b' X' i' j')
    [ConnectedSpace X.carrier] [ConnectedSpace X'.carrier] {hi hi'} {p : (A x).carrier}
    (hE : HasFreeSides h (E y) hi p) (hE' : HasFreeSides h' (E y') hi' p) :
    ∃ (H : Type) (_ : Group H) (k : FundamentalGroup (A x).carrier p →* H)
      (f : H →* FundamentalGroup X.carrier (unionRight h p))
      (f' : H →* FundamentalGroup X'.carrier (unionRight h' p)),
      f.comp k = FundamentalGroup.map (unionRight h) p ∧
      f'.comp k = FundamentalGroup.map (unionRight h') p ∧
      (∃ (V : Type) (_ : MulAction (FundamentalGroup X.carrier (unionRight h p)) V)
        (T : SimpleGraph V) (v : V), IsVertexMap T v f) ∧
      (∃ (V : Type) (_ : MulAction (FundamentalGroup X'.carrier (unionRight h' p)) V)
        (T : SimpleGraph V) (v : V), IsVertexMap T v f') ∧
      (KeepsVisibleTypes (FundamentalGroup.map (unionRight h) p).range f f' ∧
        KeepsVisibleTypes (FundamentalGroup.map (unionRight h') p).range f' f) ∧
      ∀ {G : Type} [Group G] (ρ : PathTransport X.carrier G) (ρ' : PathTransport X'.carrier G),
        ρ.comap (unionRight h) = ρ'.comap (unionRight h') →
        (φ.between y y').SameMark ((ρ.comap (unionLeft h)).comap (inclusionMap _))
          ((ρ'.comap (unionLeft h')).comap (inclusionMap _)) →
        ∀ x, ρ.holonomyHom _ (f x) = ρ'.holonomyHom _ (f' x) := by
  refine exists_typedCommonPart h h' hi hi' (hFE y) (hFE y') (φ := φ.between y y')
    (ψ := ψ.between y y') ?_ ?_ hE hE'
  · cases y <;> cases y'
    exacts [ArcEquiv.extends_refl, hψ, hψ.symm, ArcEquiv.extends_refl]
  · have key (x : Bool) (s : S.carrier) (D) : D.map ((ArcEquiv.refl (boundaryPartMap (A x)
        (E x))).groupEquiv s).toMonoidHom ∈ arcSubgroups (interMap (E x).ends (boundaryPart (A x)
          (E x))) (boundaryPartMap (A x) (E x) s) ↔ D ∈ arcSubgroups (interMap _ _) _ :=
      iff_of_eq (congrArg (· ∈ _) (Subgroup.map_id D))
    cases y <;> cases y'
    exacts [key _, hends, ArcEquiv.map_symm_mem_arcSubgroups_iff hends, key _]

/-- **The unions of two manifolds can be compared, with types.** -/
theorem hasTypedParts_unionMarks {hglue}
    (htoral : ∀ {x : Bool} {X : ClosedOrientedManifold 3} {i : C((A x).carrier, X.carrier)},
      IsPart A x i → IsToral X)
    (hT : ∀ {x y a' b' X i j} (h : (A x).IsUnionAlong (A y) a' b' X i j),
      IsTiedTree (FundamentalGroup X.carrier (unionLeft h (a x)))
        (seamGraph (range (unionLeft h)) (range (unionRight h)) (unionLeft h (a x))))
    (htf : ∀ {x y a' b' X i j} (h : (A x).IsUnionAlong (A y) a' b' X i j)
      (γ : FundamentalGroup X.carrier (unionLeft h (a x))), IsOfFinOrder γ → γ = 1)
    (hfree : ∀ {x y a' b' X i j} (h : (A x).IsUnionAlong (A y) a' b' X i j),
      HasFreeSides h (E x) (injective_map_union h (hinj x) (hinj y)).1 (a y)) :
    (unionMarks (g := g) (hA := hA) (hinj := hinj) (hfin := hfin) (s := fun r => r.2.1)
      (t := fun r => r.1) (outer := outerLoop φ g) hglue).HasTypedParts where
  toHasCommonParts := hasCommonParts_unionMarks φ htoral hT htf
  exists_keepsTypes_left {x _ _ _ _ _ _ _ _ _ _ _ _} h h' := by
    have hX := htoral (isPart_left h)
    have hX' := htoral (isPart_left h')
    obtain ⟨y, Y, _, _, _, _, _, h₁, e, he⟩ :=
      (isPart_left h).exists_mulEquiv hX.connectedSpace (a x)
    obtain ⟨y', Y', _, _, _, _, _, h₂, e', he'⟩ :=
      (isPart_left h').exists_mulEquiv hX'.connectedSpace (a x)
    obtain ⟨H, _, k, f, f', hk, hk', ⟨_, _, _, _, hf⟩, ⟨_, _, _, _, hf'⟩, ⟨h3, h4⟩, -⟩ :=
      exists_keepsVisibleTypes hFE hψ hends h₁ h₂ (hfree h₁) (hfree h₂)
    refine ⟨H, _, e.toMonoidHom.comp f, e'.toMonoidHom.comp f',
      isCommonPart_unionMarks _ _ hX hX' (k := k) (by rw [MonoidHom.comp_assoc, hk, he])
        (by rw [MonoidHom.comp_assoc, hk', he']) (hf.exists_comp e) (hf'.exists_comp e'),
      keepsTypes_unionMarks _ ?_, keepsTypes_unionMarks _ ?_⟩
    · rw [← he, MonoidHom.range_comp]
      exact h3.comp e e'
    · rw [← he', MonoidHom.range_comp]
      exact h4.comp e' e
  exists_keepsTypes_right {_ _ x x' y _ _ _ _ _ _ _ _ _ _} h h' ρ ρ' hρ harc := by
    have hX := htoral (isPart_right h)
    have hX' := htoral (isPart_right h')
    have := hX.connectedSpace
    have := hX'.connectedSpace
    obtain ⟨H, _, k, f, f', hk, hk', hf, hf', ⟨h3, h4⟩, hol⟩ :=
      exists_keepsVisibleTypes hFE hψ hends h h' (hfree h) (hfree h')
    exact ⟨H, _, f, f', isCommonPart_unionMarks _ _ hX hX' hk hk' hf hf',
      ⟨keepsTypes_unionMarks _ h3, keepsTypes_unionMarks _ h4⟩,
      hol ρ ρ' hρ (sameMark_of_isUnionAlong φ g h h' hρ harc)⟩

end Parts

end UniversalPairing
