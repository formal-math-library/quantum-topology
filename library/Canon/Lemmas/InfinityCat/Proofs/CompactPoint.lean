import Canon.Lemmas.InfinityCat.CocontinuousFunctors
import Canon.Lemmas.InfinityCat.IndPreservation.RightExact
import Canon.Lemmas.InfinityCat.Stable.ExactAdjoint
import Canon.InfinityCat.IndCompletionPredicate
import Canon.Lemmas.InfinityCat.PresentableGenerators.Generators
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors
import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence

/-!
# Points of stable infinity-categories

When evaluation at an object `s` of `X` identifies the colimit preserving functors `X ⟶ D` with
`D`, every object `c` of `D` is the value at `s` of such a functor `j`.  For spectra and the
sphere this is the point `S ↦ c`.  A right adjoint `m` of `j` between stable infinity-categories
is right exact; so if `D` is a cocomplete Ind-completion of a small infinity-category and `m`
preserves filtered colimits, as it does for compact `c`, it preserves all small colimits: the
compact objects that generate `D` are then taken closed under finite colimits.

See more: Gaitsgory–Rozenblyum, Chapter 1, proof of Proposition 7.3.2.

## Main results

* `InfinityCat.exists_cocontinuous_of_isEquivalence_evalAt`: the point.
* `InfinityCat.Adjunction.preservesSmallColimits_of_isIndCompletion`: the right adjoint is cocontinuous.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- If evaluation at `s` is an equivalence from the colimit preserving functors `X ⟶ D` to `D`,
every object of `D` is, up to an invertible edge, the value at `s` of such a functor. -/
theorem exists_cocontinuous_of_isEquivalence_evalAt {X D : SSet.{u}} (s : X _⦋0⦌)
    (hev : IsEquivalence ((cocontinuousFunctors.{w} X D).ι ≫ SSet.evalAt D s)) (c : D _⦋0⦌) :
    ∃ j : X ⟶ D, SSet.PreservesSmallColimits.{w} j ∧
      ∃ e : Edge (j.app _ s) c, IsInvertibleEdge e := by
  obtain ⟨-, -, G, -, h, h₀, h₁, hh⟩ := hev
  let v := (cocontinuousFunctors.{w} X D).ι.app _ (G.app _ c)
  refine ⟨(homVertexEquiv X D).symm v, (mem_cocontinuousFunctors_iff _).1 (G.app _ c).2, ?_⟩
  have hv : ((homVertexEquiv X D).symm v).app _ s = (SSet.evalAt D s).app _ v :=
    (congrArg (fun φ : X ⟶ D => φ.app _ s) rfl).trans (evalAt_app_eq_homOfVertex_app v s).symm
  refine ⟨(MapEdge.component h h₀ h₁ c).ofEq hv.symm rfl, ?_⟩
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' (SSet.yonedaEquiv
    (lift (SSet.const c) (𝟙 Δ[1]) ≫ h))) (f' := (MapEdge.component h h₀ h₁ c).ofEq hv.symm rfl)
    rfl (hh c)

namespace Adjunction

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- A right adjoint between stable infinity-categories whose source is a cocomplete Ind-completion
of a small infinity-category preserves small colimits if it preserves filtered colimits. -/
theorem preservesSmallColimits_of_isIndCompletion (adj : InfinityCat.Adjunction F G)
    (hC : SSet.IsStableCategory C.obj) (hD : SSet.IsStableCategory D.obj)
    (hCfill : HasSmallFillers.{w} C.obj) (hDcocomplete : SSet.IsCocomplete.{w} D.obj)
    (hDloc : ∀ a b : D.obj _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ homSpace D.obj a b), SSet.IsWeakEquivalence f)
    {A : SSet.{u}} (hA : ∀ n, Small.{w} (A.obj n)) {j : A ⟶ D.obj}
    (hj : IsIndCompletion.{w} j)
    (hG : PreservesFilteredColimits.{w} G.hom) :
    SSet.PreservesSmallColimits.{w} G.hom := by
  have := C.property
  have := D.property
  obtain ⟨_, -, -, -, hjcompact, hjgen⟩ := hj
  obtain ⟨z, hz⟩ := hD.exists_zero
  obtain ⟨z', hz'⟩ := hC.exists_zero
  have hex := adj.isRightExact_of_pullback_iff_pushout hz hz'
    (isPullbackSquare_iff_isPushoutSquare_of_stable hC)
    (isPullbackSquare_iff_isPushoutSquare_of_stable hD)
    (hasColimitsOfShape_of_isCocomplete hDcocomplete fun n => inferInstance)
  have : Small.{w} (A _⦋0⦌) := hA _
  let G₀ := Set.range fun a : A _⦋0⦌ => j.app _ a
  have hdet : DetectsInvertible G₀ := DetectsInvertible.of_closure
    (fun K => (∀ n, Small.{w} (K.obj n)) ∧ SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K)
    fun P hP hclosed => hjgen (· ∈ P) (fun a => hP ⟨a, rfl⟩) fun K hK p c hfil hc hk => by
      refine hclosed K ⟨hK, hfil⟩ _ _ (isColimitCocone_of_sset hc) fun k => ?_
      rw [ι₀_coconeCylinder]
      exact hk k
  obtain ⟨S, _, -, hS, hfin, hgen⟩ := exists_filteredGenerators hDcocomplete hDloc
    Cardinal.isRegular_aleph0 G₀ (by rintro _ ⟨a, rfl⟩; exact hjcompact a) hdet
  rw [preservesSmallColimits_iff]
  intro K _ h x hh
  refine hh.map_of_rightExact (hasSmallFillers_of_locallySmall hDloc) hCfill S hS hgen
    (fun K _ _ => hasColimitsOfShape_of_isCocomplete hDcocomplete inferInstance)
    (fun K hK hfil h x hh => ?_) fun N _ p hp => ?_
  · obtain ⟨c, hc, hx⟩ := SSet.exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
    rw [← hc, ← hx] at hh ⊢
    exact (mapsToColimit_iff_isColimitCocone G.hom c).1 (hG K hK _ c hfil hh.sset)
  have : Finite (Σ n, N.nonDegenerate n) :=
    Finite.of_injective (fun b => (SSet.N.mk _ b.2.2 : N.N)) fun b b' e => by
      obtain ⟨n, b⟩ := b
      obtain ⟨m, b'⟩ := b'
      obtain rfl : n = m := congrArg (fun v : N.N => v.dim) e
      exact congrArg (Sigma.mk n) (Subtype.ext ((SSet.S.ext_iff _ _).1 (congrArg SSet.N.toS e)))
  obtain ⟨h, x, h₀, hh, hx⟩ := hfin N ((hasCardinalLT_aleph0_iff _).2 inferInstance) p hp
  exact ⟨h, x, h₀, hh, hx, (isRightExact_iff_isColimitCocone G.hom).1 hex N h x hh⟩

end Adjunction

end InfinityCat
