import Canon.Bridge.Proofs.Surface.DehnLickorish.Pushing
import Canon.Lemmas.SharedLemmasB.PointPushes
import Canon.Lemmas.Surface.PointPush.Hom

/-!
# Pushes by the members of a group of homeomorphisms

The proof that Dehn twists generate the mapping class group asks along which loops a point `x` can
be pushed by an isotopy that ends in a given group `Γ` of homeomorphisms.  On an oriented manifold
without boundary these are the loops whose official point push is the mapping class of a member of
`Γ`.

## Main results

* `Published2.Links.Pushes.isPush_iff`: pushes in terms of the official relation
  `Surface.HomeoMod.IsPush`.
* `Published2.Links.Pushes.pushes_eq_comap`: the subgroup of pushes is a preimage under the official
  map `Surface.Mod.pointPush`.
-/

open scoped Manifold ContDiff unitInterval
open Set Surface
open Homeomorph (fixing IsotopicThrough)

namespace Published2.Links.Pushes

section

variable {X : Type*} [TopologicalSpace X] {Γ : Subgroup (X ≃ₜ X)} {x : X}

/-- An isotopy along which `x` runs through a loop, followed by an isotopy that fixes `x` and ends
in `Γ`, pushes `x` along the same loop. -/
theorem isPush_of_isotopicThrough {F : I → X ≃ₜ X} (hF : Continuous fun p : I × X => F p.1 p.2)
    (hF0 : F 0 = 1) {q : Path x x} (hq : ∀ t, q t = F t x) {G : Subgroup (X ≃ₜ X)}
    (hG : G ≤ fixing {x}) {f : X ≃ₜ X} (hf : IsotopicThrough G (F 1) f) (hΓ : f ∈ Γ) :
    DehnLickorish.IsPush Γ x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) := by
  obtain ⟨K, hK0, hK1, hK⟩ := Homeomorph.isotopicThrough_iff.1 hf
  choose k hk hkK using hK
  set π' : ℝ → I := projIcc 0 1 zero_le_one
  have hc : Continuous π' := continuous_projIcc
  refine ⟨fun t => if (t : ℝ) ≤ 1 / 2 then F (π' (2 * t)) else k (π' (2 * t - 1)), ?_, ?_, ?_,
    q.trans (Path.refl x), fun t => ?_, ?_⟩
  · have e : (fun p : I × X =>
        (if (p.1 : ℝ) ≤ 1 / 2 then F (π' (2 * p.1)) else k (π' (2 * p.1 - 1))) p.2) =
        fun p : I × X => if (p.1 : ℝ) ≤ 1 / 2 then F (π' (2 * p.1)) p.2
          else K (π' (2 * p.1 - 1), p.2) := by
      funext p
      split_ifs
      exacts [rfl, hkK _ _]
    rw [e]
    have h2 : Continuous fun p : I × X => 2 * (p.1 : ℝ) := by fun_prop
    refine Continuous.if_le (hF.comp ((hc.comp h2).prodMk continuous_snd))
      (K.continuous.comp ((hc.comp (h2.sub continuous_const)).prodMk continuous_snd))
      (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp => ?_
    norm_num [π', hp, hK0]
  · simp [π', hF0]
  · have e : k 1 = f := Homeomorph.ext fun z => (hkK 1 z).trans (hK1 z)
    norm_num [π', e, hΓ]
  · rw [Path.trans_apply]
    beta_reduce
    by_cases h1 : (t : ℝ) ≤ 1 / 2
    · rw [dif_pos h1, if_pos h1, ← hq]
      exact congrArg q (projIcc_of_mem zero_le_one _).symm
    · rw [dif_neg h1, if_neg h1]
      exact (hG (hk _) x rfl).symm
  · exact FundamentalGroup.fromPath_mk_eq_iff.2 ⟨Path.Homotopy.transRefl q⟩

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S] [IsManifold J ∞ S]
  [BoundarylessManifold J S] (o : Manifold.Orientation J S) (Γ : Subgroup (S ≃ₜ S)) {x : S}

/-- **Pushes by the members of a group**: on an oriented manifold without boundary, `γ` is a push of
`Γ` exactly when the mapping class of some member of `Γ` is a push along `γ` in the sense of the
official relation `Surface.HomeoMod.IsPush`. -/
theorem isPush_iff {γ : FundamentalGroup S x} :
    DehnLickorish.IsPush Γ x γ ↔
      ∃ f : homeoGroup o {x}, (f : S ≃ₜ S) ∈ Γ ∧ HomeoMod.IsPush o x γ (QuotientGroup.mk f) := by
  constructor
  · rintro ⟨F, hF, hF0, hF1, q, hq, rfl⟩
    have hb : ∀ t, F t ∈ fixing (J.boundary S) := fun t y hy => by
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
      exact hy.elim
    have h₁ : F 1 ∈ homeoGroup o {x} := by
      rw [← homeoGroup_inf_fixing x]
      refine ⟨mem_homeoGroup_of_isotopy hF hF0 hb 1, fun y hy => ?_⟩
      obtain rfl : y = x := hy
      rw [← hq, q.target]
    exact ⟨⟨F 1, h₁⟩, hF1, F, hF, hb, hF0, h₁, q, hq, rfl, rfl⟩
  · rintro ⟨f, hf, F, hF, -, hF0, h₁, q, hq, e, rfl⟩
    refine isPush_of_isotopicThrough hF hF0 hq ?_ (HomeoMod.mk_eq_mk_iff.1 e) hf
    rw [← homeoGroup_inf_fixing x]
    exact inf_le_right

/-- **The subgroup of pushes** of `Γ` is the preimage, under the official point-pushing map
`Surface.Mod.pointPush`, of the mapping classes of the members of `Γ`. -/
theorem pushes_eq_comap :
    DehnLickorish.pushes Γ x =
      ((Γ.subgroupOf (homeoGroup o {x})).map (QuotientGroup.mk' _)).comap
        ((Mod.toHomeoMod o {x}).comp
          (Mod.pointPushHom o x BoundarylessManifold.isInteriorPoint)) := by
  ext γ
  refine (isPush_iff o Γ).trans ?_
  simp only [SharedLemmasB.PointPushes.isPush_iff o BoundarylessManifold.isInteriorPoint]
  exact exists_congr fun f => and_congr_right' eq_comm

end Published2.Links.Pushes
