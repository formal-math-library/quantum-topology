/-
The lasagna machine without quantum degrees: values of readings of diagrams
(Reading, RadialValue).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.BallProduct
import Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.ShellSphere
import Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.StandardCarry
import Canon.Lemmas.FloerLinks.LasagnaMachine.SpaceTheory
import Canon.Lemmas.Lasagna.GlTwo.Reading.RadialValue

/-!
# Without quantum degrees: values of readings of diagrams

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Reading.RadialValue`,
whose other lemmas are used as they are.

## Main definitions and results

* `standardValue_radial`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

open Lasagna Lasagna.GlTwo

namespace FloerLinks.LasagnaMachine

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) (Bp : BallProduct A)

/-- **The standard value of a radial diagram is the identity**, if shells have the values of their
readings for standard values. -/
theorem standardValue_radial (hA : A.SignBlind)
    (hshell : ∀ {K T : SphereLink} {E : Lasagna.Diagram (fun _ : Unit => K) T} {r : ℝ}
      {L M : SpaceLink} {S : Knot.LinkCobordism L.2 M.2} (hE : IsShellOver E r S)
      {d : Unit → ℤ} {m : ℤ} (e : ∑ i, d i = m),
        Reading.sphereValue (hE.reading ℝ) B Bp (0 : ℝ) e = standardValue E B Bp e)
    {K : SphereLink} (D : Lasagna.Diagram (fun _ : Unit => K) K) (hD : D.IsRadial) (h : ℤ)
    (x : B.space (mirrorRound K) h) :
    standardValue D B Bp (Fintype.sum_unique fun _ : Unit => h) (fun _ => x) = x := by
  obtain ⟨q, hq, -⟩ := exists_notMem_carrier_of_finite K finite_empty
  obtain ⟨K', D', f, hD', hK, hf⟩ := exists_carries_radial hD q
  set i := isImage_mirrorRound hK
  set τ := B.transport (mirrorConj (Pole.sphereTurn q))
    (preserves_mirrorConj (Pole.preserves_sphereTurn q)) _ _ i h
  have key := standardValue_carries B Bp hf (fun _ => i) i
    (h' := fun _ => h) (Fintype.sum_unique _) (Fintype.sum_unique _) (fun _ => x) (fun _ => τ x)
    fun _ => rfl
  simp only [koszulSign_refl, Units.val_one, one_smul] at key
  refine τ.injective (key.symm.trans ?_)
  have hpole : Pole.pole ∉ K'.carrier := fun hm => by
    rw [OrientedFramedLink.carrier_eq_image hK] at hm
    obtain ⟨y, hy, e⟩ := hm
    exact hq (((Pole.sphereTurn q).injective (e.trans (Pole.sphereTurn_self q).symm)) ▸ hy)
  have hrad := hD'
  obtain ⟨r, h0, h1, hb, hc, -⟩ := hrad
  obtain ⟨L, hL, hcar⟩ := exists_isSkyImage hpole
  have hE := isShellOver_cylinder h0 h1 hb hc hcar
  obtain ⟨s, -, hs, hval⟩ := IsShellOver.exists_sphereValue_eq hE (P := ℝ) hL hL B Bp hA
  rw [← hshell hE, hval, hs fun _ _ => Iff.rfl, one_smul, SpaceTheory.castDeg_rfl,
    A.map_cylinder']
  simp

end FloerLinks.LasagnaMachine

end
