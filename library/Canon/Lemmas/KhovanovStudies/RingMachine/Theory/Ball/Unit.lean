/-
The lasagna machine over a commutative ring: unit (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.Ball.Unit
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Ball.Sweep

/-!
# Over a commutative ring: unit

The statements of
`Canon.Lemmas.Lasagna.GlTwo.Ball.Unit`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `SphereTheory.act_of_empty_fixed`: a diffeomorphism that fixes the pole acts trivially on the
  empty link.
* `SphereTheory.act_of_empty_family`: a family from rest ends with a map that acts trivially on
  the empty link.
* `SphereTheory.act_turn_south_of_empty`: the turn of the south pole acts trivially on the empty
  link.
* `SphereTheory.act_turn_step_of_empty`: the turns of two points differ by a family from rest.
-/

open Set Filter
open scoped Manifold ContDiff Topology TensorProduct DirectSum

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

namespace SphereTheory

open Lasagna.GlTwo.SphereTheory

variable {k : Type} [CommRing k] {A : SpaceTheory k} (B : SphereTheory A)
  {L K : SpaceLink}

/-- A diffeomorphism that fixes the pole acts trivially on the empty link. -/
theorem act_of_empty_fixed {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hpole : g Pole.pole = Pole.pole) (hL0 : L.1 = 0)
    (hi : RoundLink.IsImage g L.round L.round) (n : ℤ) (x : A.space L n) :
    B.act g hg L L hi n x = x := by
  obtain ⟨G, h0, h1⟩ := exists_motion_fixed g hg hpole
  have h := B.transport_motion' g hg hpole G h0 (fun u => (h1 u).symm) L L hi
    (Knot.LinkCobordism.cylinder L.2) (fun _ _ z => ⟨fun hz => absurd hz
      (SpaceLink.not_mem_of_empty hL0 z), fun ⟨y, hy, _⟩ => absurd hy
      (SpaceLink.not_mem_of_empty hL0 y)⟩) n ((B.chart L n).symm x)
  simpa [act, A.map_cylinder'] using h

/-- A family from rest ends with a map that acts trivially on the empty link. -/
theorem act_of_empty_family {G : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => G q.1 q.2)
    (h0 : ∀ z, G 0 z = z)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (G 1))
    (hL0 : L.1 = 0) (n : ℤ) (x : A.space L n) :
    B.act (G 1) hg L L (isImage_of_empty hL0 _) n x = x := by
  refine (B.act_eq_map_track hG h0 hg (isImage_of_empty hL0 _)
    (Knot.LinkCobordism.cylinder L.2) (fun t _ z => ⟨fun hz => absurd hz
      (SpaceLink.not_mem_of_empty hL0 z), fun ⟨_, ⟨y, hy, _⟩, _⟩ => absurd hy
      (SpaceLink.not_mem_of_empty hL0 y)⟩) n x).trans ?_
  rw [A.map_cylinder']
  rfl

/-- The turn of the south pole acts trivially on the empty link. -/
theorem act_turn_south_of_empty (hL0 : L.1 = 0) (n : ℤ) (x : A.space L n) :
    B.act (Pole.sphereTurn (Knot.stereoInv 0)) (Pole.preserves_sphereTurn _) L L
      (isImage_of_empty hL0 _) n x = x := by
  set Q : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := fun t =>
    pencilTurn (Real.sin (Real.pi * t)) (Real.cos (Real.pi * t)) with hQdef
  have hab : ∀ t : ℝ, 0 < Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2 := fun t => by
    rw [Real.sin_sq_add_cos_sq]; exact one_pos
  have hQ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => Q q.1 q.2 :=
    contMDiff_pencilTurn_family (a := fun t => Real.sin (Real.pi * t))
      (b := fun t => Real.cos (Real.pi * t))
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)) hab
  have hQ0 : ∀ z, Q 0 z = z := fun z => by
    simp [Q, pencilTurn_eq_refl one_pos]
  have hp : pencilPoint 0 (-1) = Knot.stereoInv 0 := by
    refine Subtype.ext ?_
    rw [coe_pencilPoint (by norm_num)]
    ext i
    fin_cases i <;> simp [Knot.stereoInv_apply]
  have hQ1 : Q 1 = Pole.sphereTurn (Knot.stereoInv 0) := by
    simp only [hQdef, mul_one, Real.sin_pi, Real.cos_pi, pencilTurn, hp]
  have key := B.act_of_empty_family hQ hQ0 (preserves_pencilTurn _ _) hL0 n x
  simp only [hQ1] at key
  exact key

/-- The turns of two points differ by a family from rest. -/
theorem act_turn_step_of_empty (v : R3) (hL0 : L.1 = 0) (n : ℤ) (x : A.space L n)
    (h : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      ((Pole.sphereTurn (Knot.stereoInv 0)).symm.trans (Pole.sphereTurn (Knot.stereoInv v)))) :
    B.act ((Pole.sphereTurn (Knot.stereoInv 0)).symm.trans (Pole.sphereTurn (Knot.stereoInv v))) h
      L L (isImage_of_empty hL0 _) n x = x := by
  set R : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := fun t =>
    (Pole.sphereTurn (Knot.stereoInv 0)).symm.trans (Pole.sphereTurn (Knot.stereoInv (t • v)))
    with hRdef
  have hp : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t : ℝ => Knot.stereoInv (t • v) :=
    Knot.contMDiff_stereoInv.comp (contDiff_id.smul contDiff_const).contMDiff
  have hR : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => R q.1 q.2 :=
    ((contMDiff_turn_family (p := fun t => Knot.stereoInv (t • v)) hp).comp
        (f := fun q : ℝ × S3 => (q.1, (Pole.sphereTurn (Knot.stereoInv 0)).symm q.2))
        (contMDiff_fst.prodMk
          ((Pole.sphereTurn (Knot.stereoInv 0)).symm.contMDiff.comp contMDiff_snd)) :)
  have hR0 : ∀ z, R 0 z = z := fun z => by simp [R]
  have hR1 : R 1 = (Pole.sphereTurn (Knot.stereoInv 0)).symm.trans
      (Pole.sphereTurn (Knot.stereoInv v)) := by
    simp only [hRdef, one_smul]
  have key := B.act_of_empty_family hR hR0 (hR1 ▸ h) hL0 n x
  simp only [hR1] at key
  exact key

/-- The turn of a point acts trivially on the empty link. -/
theorem act_turn_of_empty (a : S3) (hL0 : L.1 = 0) (n : ℤ) (x : A.space L n) :
    B.act (Pole.sphereTurn a) (Pole.preserves_sphereTurn a) L L (isImage_of_empty hL0 _) n x = x :=
        by
  by_cases ha : a = Knot.spherePole
  · exact B.act_of_empty_fixed _ (by rw [ha, spherePole_eq_pole, Pole.sphereTurn_pole]) hL0 _ n x
  obtain ⟨v, rfl⟩ : ∃ v, Knot.stereoInv v = a :=
    ⟨_, Knot.stereoInv_stereoProj_of_ne_spherePole ha⟩
  have hs := Pole.preserves_sphereTurn (Knot.stereoInv 0)
  have hR := hs.diffeomorph_symm.diffeomorph_trans (Pole.preserves_sphereTurn (Knot.stereoInv v))
  have e : Pole.sphereTurn (Knot.stereoInv v) = (Pole.sphereTurn (Knot.stereoInv 0)).trans
      ((Pole.sphereTurn (Knot.stereoInv 0)).symm.trans (Pole.sphereTurn (Knot.stereoInv v))) :=
    Diffeomorph.ext fun z => by simp
  have key := B.act_trans hs hR (hs.diffeomorph_trans hR) (isImage_of_empty hL0 _)
    (isImage_of_empty hL0 _) (isImage_of_empty hL0 _) n x
  rw [B.act_turn_south_of_empty hL0 n x, B.act_turn_step_of_empty v hL0 n x hR] at key
  simp only [← e] at key
  exact key

/-- **Every diffeomorphism acts trivially on the empty link.** -/
theorem act_of_empty {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hL0 : L.1 = 0) (hi : RoundLink.IsImage g L.round L.round) (n : ℤ) (x : A.space L n) :
    B.act g hg L L hi n x = x := by
  set T := Pole.sphereTurn (g.symm Pole.pole)
  have hT := Pole.preserves_sphereTurn (g.symm Pole.pole)
  set g₀ := T.symm.trans g
  have hg₀ := hT.diffeomorph_symm.diffeomorph_trans hg
  have hpole : g₀ Pole.pole = Pole.pole := by
    show g (T.symm Pole.pole) = Pole.pole
    rw [show T.symm Pole.pole = g.symm Pole.pole from
      T.injective ((T.apply_symm_apply _).trans (Pole.sphereTurn_self _).symm),
      Diffeomorph.apply_symm_apply]
  have e : g = T.trans g₀ := Diffeomorph.ext fun z => by simp [g₀]
  have hcomp := hT.diffeomorph_trans hg₀
  have key : B.act (T.trans g₀) hcomp L L (isImage_of_empty hL0 _) n x = x := by
    rw [B.act_trans hT hg₀ hcomp (isImage_of_empty hL0 _) (isImage_of_empty hL0 _)
      (isImage_of_empty hL0 _), B.act_turn_of_empty (g.symm Pole.pole) hL0 n x]
    exact B.act_of_empty_fixed hg₀ hpole hL0 _ n x
  simp only [← e] at key
  exact key

end SphereTheory

end KhovanovStudies.RingMachine

end
