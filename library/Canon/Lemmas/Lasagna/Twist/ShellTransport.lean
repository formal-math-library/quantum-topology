/-
Cobordisms in shells carried by compactly supported isotopies of space.
-/
import Canon.Lasagna.KhovanovRozanskyTheory
import Canon.Lemmas.Knot.Cobordism.SpaceMap
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Lasagna.CableBraid.Model.Transfer
import Canon.Lemmas.Lasagna.Transport.SkeinModule
import Canon.Lemmas.Manifold.SupportedFamily

/-!
# Shells carried by isotopies of space

The end `h` of a compactly supported isotopy of space extends to the sphere, fixing the pole, and
from there to the ball, radially on the shell `1/2 ≤ ‖v‖ ≤ 1`.  So it carries the shell over a
cobordism to a shell over its image under `h × id`, and the maps of the two shells correspond
under the isomorphisms of the diffeomorphism of the sphere.

## Main results

* `Manifold.IsSupportedFamily.exists_sphereFamily`, `Manifold.IsSupportedFamily.exists_sphereEnd`:
  the extension to the sphere.
* `Lasagna.Diagram.exists_carried_of_norm_eq`, `Lasagna.Diagram.exists_carried_radial`: diagrams
  with a centred ball are carried.
* `Lasagna.Diagram.IsShellOver.exists_carried`: shells are carried to shells, their maps to maps.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function

noncomputable section

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere `S³`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace Manifold

/-- A supported family of space extends to a family of diffeomorphisms of the sphere, fixing
the pole. -/
theorem IsSupportedFamily.exists_sphereFamily {Θ : ℝ → E3 → E3}
    (hΘ : IsSupportedFamily univ Θ) :
    ∃ Ψ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × S3 => Ψ p.1 p.2) ∧
      (∀ y, Ψ 0 y = y) ∧ (∀ s, Ψ s Knot.spherePole = Knot.spherePole) ∧
      ∀ s x, Ψ s (Knot.stereoInv x) = Knot.stereoInv (Θ s x) := by
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨hsm, h0, -, C, hC, -, hfix⟩ := id hΘ
  let ψ : ℝ → E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3 := fun s =>
    { toFun := Θ s
      invFun := Θ' s
      left_inv := fun x => (hinv s x).1
      right_inv := fun x => (hinv s x).2
      contMDiff_toFun := (hΘ.contDiff s).contMDiff
      contMDiff_invFun := (hΘ'.contDiff s).contMDiff }
  refine ⟨fun s => Knot.stereoExtendDiffeo (ψ s) hC (hfix s),
    Knot.contMDiff_stereoExtend_family hsm hC hfix, fun y => ?_,
    fun s => Knot.stereoExtend_spherePole _, fun s x => Knot.stereoExtend_stereoInv _ x⟩
  show Knot.stereoExtend (Θ 0) y = y
  rw [show Θ 0 = id from funext h0, Knot.stereoExtend_id]

/-- The end of a supported family of space is a diffeomorphism `h`, and it extends to one of the
sphere that is smoothly isotopic to the identity. -/
theorem IsSupportedFamily.exists_sphereEnd {Θ : ℝ → E3 → E3}
    (hΘ : IsSupportedFamily univ Θ) :
    ∃ (h : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) (Ξ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3),
      (∀ x, h x = Θ 1 x) ∧ IsSmoothlyIsotopicRefl Ξ ∧
      ∀ x, Ξ (Knot.stereoInv x) = Knot.stereoInv (Θ 1 x) := by
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨Ψ, hΨ, h0, -, hΨΘ⟩ := hΘ.exists_sphereFamily
  exact ⟨{ toFun := Θ 1
           invFun := Θ' 1
           left_inv := fun x => (hinv 1 x).1
           right_inv := fun x => (hinv 1 x).2
           contMDiff_toFun := (hΘ.contDiff 1).contMDiff
           contMDiff_invFun := (hΘ'.contDiff 1).contMDiff },
    Ψ 1, fun _ => rfl, .of_family (Ψ := Ψ) hΨ h0 fun _ => rfl, hΨΘ 1⟩

end Manifold

namespace Lasagna

variable {K K' K₁ K₁' : SphereLink} {m m' : ℕ}
  {L L₁ : Knot.Link (𝓡 3) E3 m} {L' L₁' : Knot.Link (𝓡 3) E3 m'}
  {S : Knot.LinkCobordism L L'} {S₁ : Knot.LinkCobordism L₁ L₁'}
  {h : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3} {Ξ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}

/-- **Diagrams with a centred ball are carried** by norm preserving diffeomorphisms: one that acts
by `Ξ` on the sphere of the radius of the ball and by `Ξ'` on the unit sphere carries a diagram to
one with the same ball, between the images of the links. -/
theorem Diagram.exists_carried_of_norm_eq {Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4}
    {Ξ' : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {r : ℝ} (hr : 0 < r) (hn : ∀ x, ‖Φ x‖ = ‖x‖)
    (hΦr : ∀ p : S3, Φ (r • (p : E4)) = r • (Ξ p : E4)) (hΦ1 : ∀ p : S3, Φ p = Ξ' p)
    (hΞ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ)
    (hK : K.IsMappedTo Ξ K₁) (hK' : K'.IsMappedTo Ξ' K₁') (E : Diagram (fun _ : Unit => K) K')
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = r • p) :
    ∃ E₁ : Diagram (fun _ : Unit => K₁) K₁', E₁.ball = E.ball ∧
      Φ '' closedBall (0 : E4) 1 = closedBall 0 1 ∧
      IsCarriedTo Φ (Equiv.refl Unit) (fun _ => Ξ) E.ball (fun _ : Unit => K) E.surface
        E₁.ball (fun _ : Unit => K₁) E₁.surface := by
  have hn' : ∀ x, ‖Φ.symm x‖ = ‖x‖ := fun x => by rw [← hn (Φ.symm x), Φ.apply_symm_apply]
  have hcl : ∀ c : ℝ, Φ '' closedBall (0 : E4) c = closedBall 0 c := fun c =>
    Subset.antisymm (image_subset_iff.2 fun x hx => by
        simpa [mem_closedBall_zero_iff, hn] using hx)
      fun x hx => ⟨Φ.symm x, by simpa [mem_closedBall_zero_iff, hn'] using hx,
        Φ.apply_symm_apply x⟩
  have hΦr' : ∀ p : S3, Φ.symm (r • (p : E4)) = r • (Ξ.symm p : E4) := fun p => by
    conv_lhs => rw [← Ξ.apply_symm_apply p, ← hΦr, Φ.symm_apply_apply]
  have hΦ1' : ∀ p : S3, Φ.symm ((1 : ℝ) • (p : E4)) = (1 : ℝ) • (Ξ'.symm p : E4) := fun p => by
    conv_lhs => rw [← Ξ'.apply_symm_apply p, one_smul, ← hΦ1, Φ.symm_apply_apply]
    rw [one_smul]
  have hbs : (E.ball ()).sphereMap = fun q : S3 => r • (q : E4) :=
    funext fun q => hb q (sphere_subset_closedBall q.2)
  have himg : (E.ball ()).image = closedBall 0 r := by
    rw [Ball.image, image_congr hb, image_smul, smul_closedBall r (0 : E4) zero_le_one]
    simp [abs_of_pos hr]
  have himg' : Φ '' (E.ball ()).image = (E.ball ()).image := by rw [himg, hcl]
  let E₁ : Diagram (fun _ : Unit => K₁) K₁' :=
    { ball := E.ball
      surface := E.surface.push Φ
      disjoint' := fun i j h => absurd (Subsingleton.elim i j) h
      inter_image' := fun u => by
        change Φ '' E.surface.carrier ∩ (E.ball ()).image = _
        rw [← himg', ← image_inter (f := ⇑Φ) Φ.injective, E.inter_image' (), hbs,
          OrientedFramedLink.carrier_eq_image hK, image_image, image_image]
        exact image_congr fun q _ => hΦr q
      crosses' := fun u =>
        (E.crosses' ()).symm_push_sphere (Φ := Φ.symm) hr hΦr' hn' hb hK.symm
      image_subset' := E.image_subset'
      carrier_subset' := by
        rintro _ ⟨x, hx, rfl⟩
        simpa [mem_closedBall_zero_iff, hn] using E.carrier_subset' hx
      crosses_standard' := E.crosses_standard'.symm_push_sphere (Φ := Φ.symm) one_pos hΦ1' hn'
        (fun p _ => (one_smul ℝ p).symm) hK'.symm
      boundary_eq' := by
        change Φ '' E.surface.boundary = _
        rw [E.boundary_eq', image_union, image_iUnion]
        refine congrArg₂ (· ∪ ·) ?_ (iUnion_congr fun u => ?_)
        · rw [OrientedFramedLink.carrier_eq_image hK', image_image, image_image]
          exact image_congr fun q _ => hΦ1 q
        · rw [OrientedFramedLink.carrier_eq_image hK, image_image, image_image]
          exact image_congr fun q _ => by rw [hbs]; exact hΦr q }
  exact ⟨E₁, rfl, hcl 1, rfl, rfl, rfl, fun _ => himg', fun _ p => by
    show Φ ((E.ball ()).sphereMap p) = (E.ball ()).sphereMap (Ξ p)
    rw [hbs]
    exact hΦr p, fun _ => hΞ, fun _ => hK⟩

/-- **Diagrams with a centred ball of radius `1/2` are carried** by the end of an isotopy of the
sphere: the surface is pushed by an extension radial outside radius `1/2`, and the maps
correspond. -/
theorem Diagram.exists_carried_radial (hi : Manifold.IsSmoothlyIsotopicRefl Ξ)
    (hK : K.IsMappedTo Ξ K₁) (hK' : K'.IsMappedTo Ξ K₁') (E : Diagram (fun _ : Unit => K) K')
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = (1 / 2 : ℝ) • p) :
    ∃ (Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4) (E₁ : Diagram (fun _ : Unit => K₁) K₁'),
      (∀ x, ‖Φ x‖ = ‖x‖) ∧ (∀ (p : S3) (ρ : ℝ), 1 / 2 ≤ ρ → Φ (ρ • (p : E4)) = ρ • (Ξ p : E4)) ∧
      E₁.ball = E.ball ∧ E₁.surface.carrier = Φ '' E.surface.carrier ∧
      ∀ {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N) (p : ℤ × ℤ) (x : A.space K p),
        DirectSum.of (fun q => A.space K₁' q) (E₁.surface.degree N fun _ => p)
            (A.evaluate E₁ (fun _ => p) fun _ =>
              A.transport Ξ (preserves_of_isotopicRefl hi) K K₁ hK p x) =
          DirectSum.of (fun q => A.space K₁' q) (E.surface.degree N fun _ => p)
            (A.transport Ξ (preserves_of_isotopicRefl hi) K' K₁' hK' _
              (A.evaluate E (fun _ => p) fun _ => x)) := by
  obtain ⟨Φ, hΦo, hn, hΦ⟩ := exists_shellExtension hi
  have hΦ1 : ∀ p : S3, Φ p = Ξ p := fun p => by simpa using hΦ p 1 (by norm_num)
  have hΞo := preserves_of_isotopicRefl hi
  obtain ⟨E₁, hball, hcl, hc⟩ := E.exists_carried_of_norm_eq (Φ := Φ) (Ξ' := Ξ) (r := 1 / 2)
    (by norm_num) hn (fun p => hΦ p _ le_rfl) hΦ1 hΞo hK hK' hb
  refine ⟨Φ, E₁, hn, hΦ, hball, hc.1.symm, fun A p x => ?_⟩
  have key := A.evaluate_natural' E E₁ Φ (Equiv.refl Unit) (fun _ => Ξ) Ξ hc hΦo hcl hΦ1 hΞo hK'
    (fun _ => p) (fun _ => p) (fun _ => x) (fun _ => A.transport Ξ hΞo K K₁ hK p x) fun _ => rfl
  rwa [koszulSign_of_subsingleton, Units.val_one, one_smul] at key

/-- **Shells are carried to shells**, and their maps correspond: if `Ξ` extends `h` to the sphere
and is isotopic to the identity, a shell over `S` gives one over the image of `S` under
`h × id`. -/
theorem Diagram.IsShellOver.exists_carried (hi : Manifold.IsSmoothlyIsotopicRefl Ξ)
    (hΞh : ∀ x, Ξ (Knot.stereoInv x) = Knot.stereoInv (h x))
    (hK : K.IsMappedTo Ξ K₁) (hK' : K'.IsMappedTo Ξ K₁')
    (hS : S₁.carrier = Knot.spaceProd h '' S.carrier)
    {E : Diagram (fun _ : Unit => K) K'} (hE : E.IsShellOver S) :
    ∃ E₁ : Diagram (fun _ : Unit => K₁) K₁', E₁.IsShellOver S₁ ∧
      ∀ {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N) (p : ℤ × ℤ) (x : A.space K p),
        DirectSum.of (fun q => A.space K₁' q) (E₁.surface.degree N fun _ => p)
            (A.evaluate E₁ (fun _ => p) fun _ =>
              A.transport Ξ (preserves_of_isotopicRefl hi) K K₁ hK p x) =
          DirectSum.of (fun q => A.space K₁' q) (E.surface.degree N fun _ => p)
            (A.transport Ξ (preserves_of_isotopicRefl hi) K' K₁' hK' _
              (A.evaluate E (fun _ => p) fun _ => x)) := by
  obtain ⟨Φ, E₁, hn, hΦ, hball, hcar, hsq⟩ := E.exists_carried_radial hi hK hK' hE.1
  have hrad : ∀ q : E3 × ℝ, 0 ≤ q.2 → Φ (radialPoint q) = radialPoint (Knot.spaceProd h q) :=
    fun q hq => by
      rw [radialPoint, radialPoint, hΦ _ _ (by linarith), hΞh, Knot.spaceProd_apply]
  refine ⟨E₁, ⟨hball.symm ▸ hE.1, ?_⟩, hsq⟩
  rw [hcar, hE.2, Knot.LinkCobordism.surface, Knot.LinkCobordism.surface, hS]
  ext y
  constructor
  · rintro ⟨_, ⟨q, ⟨hq, hq'⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨mem_image_of_mem _ hq, hq'⟩, (hrad q hq'.1).symm⟩
  · rintro ⟨_, ⟨⟨q, hq, rfl⟩, hq'⟩, rfl⟩
    exact ⟨_, ⟨q, ⟨hq, hq'⟩, rfl⟩, hrad q hq'.1⟩

end Lasagna

end
