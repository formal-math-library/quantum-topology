import Canon.Lemmas.Links2.DehnTwist.TorusBands
import Canon.Lemmas.Surface.TorusShear

/-!
# The mapping class of a Dehn twist of the torus

## Main results

* `Published2.DehnTwist.AnnularBand.mk_twist_eq`: the mapping class of the twist along a band does
  not depend on the angle function.
* `Published2.DehnTwist.AnnularBand.mk_twist_of_eq_band`: the twist by `n` turns along a band round
  the first factor of the torus has the mapping class of the linear map `(z, w) ↦ (z wⁿ, w)`.
-/

namespace Published2.DehnTwist.AnnularBand

open scoped Manifold ContDiff
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- The mapping class of the twist along a band does not depend on the angle function. -/
theorem mk_twist_eq (b : AnnularBand I S) (o : Manifold.Orientation I S) {P : Set S}
    (hP : Disjoint (range b) P) (f g : Profile) (n : ℤ) :
    (QuotientGroup.mk ⟨b.twist f n, b.twist_mem_diffeoGroup o hP f n⟩ : Surface.Mod o P) =
      QuotientGroup.mk ⟨b.twist g n, b.twist_mem_diffeoGroup o hP g n⟩ := by
  obtain ⟨F, hF, hFs, h0, h1⟩ := b.exists_isotopy o hP f g n
  exact Surface.Mod.mk_eq_mk_iff.2 ⟨F, hF, hFs, h0, h1⟩

/-- The mapping class of the twist by `n` turns along a band round the first factor of the
torus. -/
theorem mk_twist_of_eq_band {b : AnnularBand ((𝓡 1).prod (𝓡 1)) (Circle × Circle)} {a : ℝ}
    (hb : ∀ p, b p = Surface.TorusShear.band a p) (f : Profile) (n : ℤ) :
    (QuotientGroup.mk ⟨b.twist f n,
        b.twist_mem_diffeoGroup Surface.torusOrientation (disjoint_empty _) f n⟩ :
      Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle))) =
      Torus.modHom Surface.torusOrientation (Surface.TorusShear.shearMatrix n) := by
  obtain ⟨g, hg, hg', hgn⟩ := Surface.TorusShear.exists_twist_band n a
  rw [← hgn, mk_twist_eq b _ (disjoint_empty _) f
    { toFun := Surface.AnnulusTwist.profile
      contDiff := Surface.AnnulusTwist.contDiff_profile
      monotone := fun _ _ h => Real.smoothTransition.monotone (by linarith)
      eq_zero := ⟨1 / 3, by norm_num, fun _ h => Surface.AnnulusTwist.profile_of_le h⟩
      eq_one := ⟨2 / 3, by norm_num, fun _ h => Surface.AnnulusTwist.profile_of_ge h⟩ }]
  have hr : range b = range (Surface.TorusShear.band a) := congrArg range (funext hb)
  refine congrArg _ (Subtype.ext (AnnularBand.eq_twist (fun p => ?_) fun x hx =>
    hg' x (hr ▸ hx)).symm)
  rw [hb, hb, hg]
  refine congrArg _ (Prod.ext ?_ rfl)
  change p.1 * Circle.exp (2 * Real.pi * n * Surface.AnnulusTwist.profile p.2) =
    p.1 * Circle.exp (2 * Real.pi * Surface.AnnulusTwist.profile p.2) ^ n
  rw [← Circle.exp_intCast_mul]
  ring_nf

end Published2.DehnTwist.AnnularBand
