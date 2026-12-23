/-
Tracks of isotopies: composition, the sphere, and the Euler characteristic.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Knot.CobordismCylinder
import Canon.Knot.CobordismStack
import Canon.Lemmas.Knot.Cobordism.IsotopyTrack
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.SingularHomology.EulerOpenUnion

/-!
# Tracks of isotopies

What a functor on cobordisms needs to be one on isotopies: rest has the cylinder as track, a
composite the stack of the tracks, isotopic isotopies stay so in the sphere, and the surface of a
track is that of finitely many circles times an interval, of Euler characteristic zero.

## Main results

* `Lasagna.GlTwo.isTrackOf_cylinder`, `Lasagna.GlTwo.isTrackOf_stack`;
* `Lasagna.GlTwo.isIsotopic_toSphere`;
* `Lasagna.GlTwo.eulerCharacteristic_track`.
-/

open scoped Manifold ContDiff Real
open Knot Set Function

noncomputable section

namespace Lasagna.GlTwo

variable {n : ℕ} {L L' L'' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- An isotopy is isotopic to itself. -/
theorem isIsotopic_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] {K K' : Link I X n} (f : K.Isotopy K') : f.IsIsotopic f :=
  ⟨fun _ => f, rfl, rfl, fun i => (f.contMDiff' i).comp contMDiff_snd⟩

/-- Isotopies of isotopies pass to the sphere. -/
theorem isIsotopic_toSphere {f g : L.Isotopy L'} (h : f.IsIsotopic g) :
    f.toSphere.IsIsotopic g.toSphere := by
  obtain ⟨F, hf, hg, hF⟩ := h
  exact ⟨fun u => (F u).toSphere, congrArg _ hf, congrArg _ hg, fun i =>
    (contMDiff_stereoInv.comp (hF i)).congr fun p => Link.Isotopy.associatedSphereLink_coe _ i _⟩

/-- Rest sweeps out the cylinder. -/
theorem isTrackOf_cylinder (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    (LinkCobordism.cylinder L).IsTrackOf (Link.Isotopy.refl L) :=
  ⟨⟨Equiv.refl _, fun _ _ => rfl⟩, fun _ _ => Iff.rfl⟩

/-- A composite sweeps out the stack of what its parts sweep out. -/
theorem isTrackOf_stack {S : LinkCobordism L L'} {T : LinkCobordism L' L''} {f : L.Isotopy L'}
    {g : L'.Isotopy L''} (hS : S.IsTrackOf f) (hT : T.IsTrackOf g) :
    (S.stack T).IsTrackOf (f.trans g) := by
  refine ⟨⟨Equiv.refl _, fun _ _ => rfl⟩, fun t x => ?_⟩
  obtain ⟨ε, hε, hg⟩ := g.start'
  have hfollow : (f.follow g (2 * t - 1)).carrier = (g.toFun (2 * t - 1)).carrier :=
    (Link.carrier_reparam _ _ _ _ _).trans (Link.carrier_reindex _ _)
  have hseam : t = 1 / 2 → (f.toFun (2 * t)).carrier = (g.toFun (2 * t - 1)).carrier := by
    rintro rfl
    rw [hg _ (by norm_num [hε]), show (2 : ℝ) * (1 / 2) = 1 by norm_num, f.carrier_toFun_one]
  show (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ S.carrier ∨ 1 / 2 ≤ t ∧ (x, 2 * t - 1) ∈ T.carrier) ↔
    x ∈ (if t ≤ 1 / 2 then f.toFun (2 * t) else f.follow g (2 * t - 1)).carrier
  rw [hS.2, hT.2]
  by_cases ht : t ≤ 1 / 2
  · rw [if_pos ht]
    refine ⟨?_, fun hx => Or.inl ⟨ht, hx⟩⟩
    rintro (⟨-, hx⟩ | ⟨ht', hx⟩)
    · exact hx
    · rwa [hseam (le_antisymm ht ht')]
  · rw [if_neg ht, hfollow]
    exact ⟨fun h => h.elim (fun h => absurd h.1 ht) And.right,
      fun hx => Or.inr ⟨(not_le.1 ht).le, hx⟩⟩

/-- **A track has Euler characteristic zero.** -/
theorem eulerCharacteristic_track {m m' : ℕ} {A : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {B : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {f : L.Isotopy L'} {S : LinkCobordism A B}
    (hS : S.IsTrackOf f) : AlgebraicTopology.eulerCharacteristic S.surface = 0 := by
  have : Fact ((0 : ℝ) < 2 * π) := ⟨by positivity⟩
  let P : AddCircle (2 * π) × (Fin n × unitInterval) → EuclideanSpace ℝ (Fin 3) × ℝ := fun z =>
    (((f.toFun z.2.2).periodic z.2.1).lift z.1, z.2.2)
  have hP : ∀ z, P z ∈ S.surface := by
    rintro ⟨a, i, t⟩
    obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective a
    exact ⟨(hS.2 _ _).2 (Link.mem_carrier.2
      ⟨i, θ, (((f.toFun t).periodic i).lift_coe θ).symm⟩), t.2⟩
  have hc : Continuous P := by
    refine Continuous.prodMk ?_ (by fun_prop)
    refine (QuotientAddGroup.isOpenQuotientMap_mk.prodMap
      IsOpenQuotientMap.id).continuous_comp_iff.1 ?_
    show Continuous fun z : ℝ × (Fin n × unitInterval) => f.toFun z.2.2 z.2.1 z.1
    refine (Homeomorph.prodComm _ _).comp_continuous_iff'.1 ?_
    refine (Homeomorph.prodAssoc _ _ _).symm.comp_continuous_iff'.1 ?_
    refine continuous_prod_of_discrete_left.2 fun i => ?_
    exact (f.contDiff_apply i).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hbij : Bijective (fun z => (⟨P z, hP z⟩ : S.surface)) := by
    refine ⟨fun ⟨a, i, t⟩ ⟨b, j, u⟩ h => ?_, fun ⟨⟨x, t⟩, hx, ht⟩ => ?_⟩
    · obtain rfl : t = u := Subtype.ext (congrArg (fun q => q.1.2) h)
      obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective a
      obtain ⟨θ', rfl⟩ := QuotientAddGroup.mk_surjective b
      obtain ⟨rfl, l, hl⟩ := (f.toFun t).injective (congrArg (fun q => q.1.1) h :)
      refine Prod.ext (QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-l, ?_⟩)) rfl
      rw [zsmul_eq_mul]
      push_cast
      linarith
    · obtain ⟨i, θ, hθ⟩ := Link.mem_carrier.1 ((hS.2 t x).1 hx)
      exact ⟨((θ : AddCircle (2 * π)), i, ⟨t, ht⟩), Subtype.ext (Prod.ext hθ rfl)⟩
  let e : AddCircle (2 * π) × (Fin n × unitInterval) ≃ₜ S.surface :=
    (hc.subtype_mk hP).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
  have hI : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨-, h⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
    (AlgebraicTopology.IsHomologyFinite.fin_prod
      (AlgebraicTopology.isHomologyFinite_of_contractibleSpace (X := unitInterval)) n).1
  rw [← h]
  exact AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
    (e.symm.trans ((AddCircle.homeomorphCircle (by positivity)).prodCongr (Homeomorph.refl _)))

end Lasagna.GlTwo

end
