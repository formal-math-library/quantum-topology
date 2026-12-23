/-
Open sets of a curve and of the surface of its points.
-/
import Canon.Lemmas.ComplementaryLemmas.KTwo.FunctionField
import Canon.Lemmas.GromovWitten.PointSurface.Basic
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.ComponentPoints

/-!
# Open sets of a curve and of the surface of its points

The complement of finitely many complex points of a curve is open.  An open set of the curve that
meets a component of the surface of its points contains all but finitely many points of it.

## Main results

* `GromovWitten.exists_pointsIn_eq_compl`: the complement of finitely many points is open.
* `GromovWitten.IsPointSurface.isOpen_preimage_and_finite`: the surface over an open set.
-/

open CategoryTheory AlgebraicGeometry Function Set Filter TopologicalSpace StableMappingClass.Moduli
open AlgebraicGeometry.Scheme.ValuedPoints (evalOrZero)
open FurtherNotions.StableMap (HasAxesChart)
open StatementNotions.SchemePoints
open scoped Manifold Topology

namespace GromovWitten

/-- An open set in a space of dimension at most one has a finite boundary. -/
theorem finite_closure_diff {T : Type*} [TopologicalSpace T] [NoetherianSpace T] [T0Space T]
    (hdim : topologicalKrullDim T ≤ 1) {U : Set T} (hU : IsOpen U) : (closure U \ U).Finite := by
  have h (Z) (hZ : Z ∈ irreducibleComponents T) : (Z ∩ (closure U \ U)).Finite := by
    have : IrreducibleSpace Z := Subtype.irreducibleSpace hZ.1
    have : NoetherianSpace Z := Topology.IsInducing.subtypeVal.noetherianSpace
    have h := StatementNotions.GromovWitten.finite_of_isClosed (X := Z)
      (Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans hdim)
      (Z := Subtype.val ⁻¹' (closure U \ U))
      ((isClosed_closure.sdiff hU).preimage continuous_subtype_val) fun h => ?_
    · rw [← Subtype.image_preimage_coe]
      exact h.image _
    obtain ⟨o, ho, ⟨x, hx⟩, hoZ⟩ :=
      NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ hZ
    have h (y : T) (hy : y ∈ o) : y ∈ closure U \ U := h.ge (mem_univ (⟨y, hoZ hy⟩ : Z))
    obtain ⟨y, hyo, hyU⟩ := mem_closure_iff.1 (h x hx).1 o ho hx
    exact (h y hyo).2 hyU
  refine (NoetherianSpace.finite_irreducibleComponents.biUnion h).subset fun x hx => ?_
  exact mem_biUnion (irreducibleComponent_mem_irreducibleComponents x)
    ⟨mem_irreducibleComponent, hx⟩

variable {n : ℕ} {N : NodalCurve n} {X : Over (Spec (CommRingCat.of ℂ))}
  {q : N.carrier → analyticPoints X}

/-- The point of the scheme under a complex point. -/
theorem toHom_closedPoint (p : analyticPoints X) :
    toHom p (IsLocalRing.closedPoint ℂ) = basePoint p :=
  congrArg (toHom p) (@Subsingleton.elim (PrimeSpectrum ℂ) _ _ _)

/-- A complex point is determined by its point of the scheme. -/
theorem injective_basePoint [LocallyOfFiniteType X.hom] :
    Function.Injective (basePoint (X := X)) :=
  fun p p' h => toHom_injective (ext_of_apply_closedPoint_eq X.hom (toHom_comp p) (toHom_comp p')
    ((toHom_closedPoint p).trans (h.trans (toHom_closedPoint p').symm)))

/-- Complex points are closed. -/
theorem isClosed_singleton_basePoint [LocallyOfFiniteType X.hom] (p : analyticPoints X) :
    IsClosed {basePoint p} :=
  toHom_closedPoint p ▸ (pointEquivClosedPoint X.hom ⟨toHom p, toHom_comp p⟩).2

/-- The complement of finitely many points is open. -/
theorem exists_pointsIn_eq_compl [LocallyOfFiniteType X.hom] {T : Set (analyticPoints X)}
    (hT : T.Finite) : ∃ U : X.left.Opens, pointsIn U = Tᶜ := by
  refine ⟨⟨(⋃ p ∈ T, {basePoint p})ᶜ, (hT.isClosed_biUnion fun p _ =>
    isClosed_singleton_basePoint p).isOpen_compl⟩, ?_⟩
  ext p
  rw [mem_pointsIn_iff, mem_compl_iff]
  refine not_congr ?_
  simp only [mem_iUnion, mem_singleton_iff, exists_prop]
  exact ⟨fun ⟨p', h, h'⟩ => injective_basePoint h' ▸ h, fun h => ⟨p, h, rfl⟩⟩

/-- A regular function on two disjoint open sets that is zero on one and one on the other. -/
theorem exists_section_eq_zero_and_one {Y : Scheme.{0}} {U V : Y.Opens} (h : U ⊓ V = ⊥) :
    ∃ s : Γ(Y, U ⊔ V), Y.presheaf.map (homOfLE le_sup_left).op s = 0 ∧
      Y.presheaf.map (homOfLE le_sup_right).op s = 1 := by
  let t : ∀ b : Bool, Γ(Y, if b then U else V)
    | true => 0
    | false => 1
  have hs {W : Y.Opens} (hW : W = ⊥) : Subsingleton Γ(Y, W) := by
    subst hW
    infer_instance
  obtain ⟨s, hs, -⟩ := Y.sheaf.existsUnique_gluing' (fun b : Bool => if b then U else V) (U ⊔ V)
    (fun b => homOfLE (by cases b; exacts [le_sup_right, le_sup_left]))
    (sup_le (le_iSup_of_le true le_rfl) (le_iSup_of_le false le_rfl)) t (by
      rintro (_ | _) (_ | _)
      · rfl
      · exact (hs ((inf_comm V U).trans h)).elim _ _
      · exact (hs h).elim _ _
      · rfl)
  exact ⟨s, hs true, hs false⟩

/-- Over a point there are finitely many points of the surface. -/
theorem IsPointSurface.finite_fibre (h : IsPointSurface N q) (p : analyticPoints X) :
    (q ⁻¹' {p}).Finite := by
  rcases (q ⁻¹' {p}).eq_empty_or_nonempty with hp | ⟨x, rfl⟩
  · exact hp ▸ finite_empty
  refine ((finite_range N.branch).insert x).subset fun y hy => ?_
  rcases h.apply_eq_iff.1 hy with rfl | ⟨k, hk⟩
  · exact mem_insert _ _
  · rcases Sym2.mem_iff.1 (hk ▸ Sym2.mem_mk_left y x) with h | h
    · exact .inr ⟨(k, false), h.symm⟩
    · exact .inr ⟨(k, true), h.symm⟩

/-- The part of the surface over an open set is open; it contains all but finitely many points of
each component that it meets. -/
theorem IsPointSurface.isOpen_preimage_and_finite [IsProper X.hom]
    (hX : ∀ x, HasAxesChart X.hom x) (h : IsPointSurface N q) (U : X.left.Opens) :
    IsOpen (q ⁻¹' pointsIn U) ∧ ∀ x, q x ∈ pointsIn U →
      {y ∈ connectedComponent x | q y ∉ pointsIn U}.Finite := by
  suffices hfin : ∀ x, q x ∈ pointsIn U →
      {y ∈ connectedComponent x | q y ∉ pointsIn U}.Finite by
    have := ChartedSpace.locallyConnectedSpace ℂ N.carrier
    refine ⟨isOpen_iff_mem_nhds.2 fun x hx => ?_, hfin⟩
    filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := x)),
      (hfin x hx).isClosed.isOpen_compl.mem_nhds fun h => h.2 hx] with y hy hy'
    exact not_not.1 fun h => hy' ⟨hy, h⟩
  have := FurtherNotions.StableMap.noetherianSpace_of_isProper X.hom
  let V : X.left.Opens := ⟨(closure (U : Set X.left))ᶜ, isClosed_closure.isOpen_compl⟩
  obtain ⟨s, hsU, hsV⟩ := exists_section_eq_zero_and_one (U := U) (V := V)
    (Opens.ext (eq_empty_of_forall_notMem fun x hx => hx.2 (subset_closure hx.1)))
  obtain ⟨F, hF, hFs⟩ := h.exists_function s
  have hE : {x | q x ∉ pointsIn (U ⊔ V)}.Finite := by
    refine Set.Finite.preimage' (s := {p | p ∉ pointsIn (U ⊔ V)}) ?_ fun p _ => ?_
    · refine ((finite_closure_diff (FurtherNotions.StableMap.topologicalKrullDim_le_of_hasAxesChart hX)
        U.2).preimage injective_basePoint.injOn).subset fun p hp => ?_
      rw [mem_ofPred_eq, mem_pointsIn_iff] at hp
      exact ⟨not_not.1 fun h => hp (.inr h), fun h => hp (.inl h)⟩
    · exact h.finite_fibre p
  have hU {x} (hx : q x ∈ pointsIn U) : F x = 0 := by
    have hW := pointsIn_mono (le_sup_left : U ≤ U ⊔ V) hx
    rw [(hFs x hW).2, show evalOrZero s (q x) = evalHom (q x) hW s from dif_pos hW,
      ← evalHom_res le_sup_left (q x) hx s, hsU, map_zero]
  have hV {x} (hx : q x ∈ pointsIn V) : F x = 1 := by
    have hW := pointsIn_mono (le_sup_right : V ≤ U ⊔ V) hx
    rw [(hFs x hW).2, show evalOrZero s (q x) = evalHom (q x) hW s from dif_pos hW,
      ← evalHom_res le_sup_right (q x) hx s, hsV, map_one]
  have hUV {x} (hx : q x ∈ pointsIn (U ⊔ V)) : q x ∈ pointsIn U ∨ q x ∈ pointsIn V :=
    (mem_pointsIn_iff.1 hx).imp mem_pointsIn_iff.2 mem_pointsIn_iff.2
  have hnear (x) : ∀ᶠ y in 𝓝[≠] x, q y ∈ pointsIn (U ⊔ V) := by
    filter_upwards [nhdsWithin_le_nhds ((hE.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
      (fun h => h.2 rfl : x ∈ ({x | q x ∉ pointsIn (U ⊔ V)} \ {x})ᶜ)), self_mem_nhdsWithin]
      with y hy hyx
    exact not_not.1 fun h => hy ⟨h, hyx⟩
  have hcont {x} (hx : q x ∈ pointsIn (U ⊔ V)) : ContinuousAt F x := (hFs x hx).1.continuousAt
  intro x hx
  have h₀ : RiemannSurface.order F x = ⊤ := by
    rw [ComplementaryLemmas.order_eq_top_iff]
    have hx' := pointsIn_mono (le_sup_left : U ≤ U ⊔ V) hx
    filter_upwards [hnear x, nhdsWithin_le_nhds ((hcont hx').eventually_ne
      (hU hx ▸ zero_ne_one : F x ≠ 1))] with y hy hy'
    exact hU ((hUV hy).resolve_right fun h => hy' (hV h))
  refine hE.subset fun y hy h => ?_
  have hy' := (hUV h).resolve_left hy.2
  have h₁ := (ComplementaryLemmas.order_eq_top_iff y).1 (order_eq_top_of_mem_connectedComponent hF h₀ hy.1)
  have h₂ := nhdsWithin_le_nhds (s := {y}ᶜ)
    ((hcont h).eventually_ne (hV hy' ▸ one_ne_zero : F y ≠ 0))
  have h₃ : 𝓝[≠] y = ⊥ := by
    rw [← eventually_false_iff_eq_bot]
    filter_upwards [h₁, h₂] with z h h' using h' h
  have h₄ := (chartAt ℂ y).isOpen_image_of_subset_source
    ((isOpen_singleton_iff_punctured_nhds y).2 h₃) (singleton_subset_iff.2 (mem_chart_source ℂ y))
  rw [image_singleton] at h₄
  exact not_isOpen_singleton _ h₄

end GromovWitten
