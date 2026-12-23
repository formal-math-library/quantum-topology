/-
The lasagna machine without quantum degrees: values of readings of diagrams
(Reading, FrameValue).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.BallProduct
import Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.Agree
import Canon.Lemmas.FloerLinks.LasagnaMachine.SpaceTheory
import Canon.Lemmas.Lasagna.GlTwo.Reading.FrameValue

/-!
# Without quantum degrees: values of readings of diagrams

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Reading.FrameValue`,
whose other lemmas are used as they are.

## Main definitions and results

* `BallFrame.frameValue`
* `BallFrame.frameValue_comap`
* `BallFrame.frameValue_eq_of_agreesAt`
* `BallFrame.frameValue_path`
* `BallFrame.sphereValue_toReading`
* `sphereValue_setup_eq`
* `sphereValue_toReading_congr`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

open Lasagna Lasagna.GlTwo

namespace FloerLinks.LasagnaMachine

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P']

variable {ι : Type} [Fintype ι] {L : ι → SphereLink} {T : SphereLink} {D : Lasagna.Diagram L T}

namespace BallFrame

open Lasagna.GlTwo.BallFrame

variable {F : BallFrame P D} {F' : BallFrame P' D}

end BallFrame

section Values

variable [LinearOrder ι] {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A)
  (Bp : BallProduct A) {d : ι → ℤ} {m : ℤ} (e : ∑ i, d i = m)
  {F : BallFrame P D} {F' : BallFrame P' D} {Tw : ι → Twist P} {Tw' : ι → Twist P'}

/-- Two setups for one frame and twists have one value. -/
theorem sphereValue_setup_eq [FiniteDimensional ℝ P] (X₀ X₁ : ConeSetup F Tw)
    (hfit : ∀ i p, (Tw i).Fits p (F.coneDir i p ⁻¹' (L i).carrier))
    (hpole : ∀ p, F.view.output p Pole.pole ∉ T.carrier) (p : P) :
    Reading.sphereValue (X₀.toReading hfit hpole) B Bp p e =
      Reading.sphereValue (X₁.toReading hfit hpole) B Bp p e := by
  have h₀ := Reading.sphereValue_comap B Bp (X₀.blendReading X₁ hfit hpole)
    (φ := fun p : P => (p, (0 : ℝ))) (contDiff_id.prodMk contDiff_const) p e
  have h₁ := Reading.sphereValue_comap B Bp (X₀.blendReading X₁ hfit hpole)
    (φ := fun p : P => (p, (1 : ℝ))) (contDiff_id.prodMk contDiff_const) p e
  rw [X₀.comap_blendReading_of_nonpos X₁ hfit hpole le_rfl] at h₀
  rw [X₀.comap_blendReading_of_one_le X₁ hfit hpole le_rfl] at h₁
  rw [h₀, h₁]
  exact Reading.sphereValue_eq _ B Bp _ _ e

/-- **Readings through agreeing frames with twists of one aim and scale have one value.** -/
theorem sphereValue_toReading_congr [FiniteDimensional ℝ P] [FiniteDimensional ℝ P'] {p : P}
    {p' : P'} (hA : F.AgreesAt F' p p')
    (hrc : ∀ i, AgreeRound (F.sphereCoord i p) (F'.sphereCoord i p')
      (F'.sphereCoord i p' ⁻¹' (L i).carrier))
    (hro : AgreeRound (F.view.output p) (F'.view.output p') (F'.view.output p' ⁻¹' T.carrier))
    (hT : ∀ i, (Tw' i).aim p' = (Tw i).aim p ∧ (Tw' i).scale p' = (Tw i).scale p)
    (X : ConeSetup F Tw) (X' : ConeSetup F' Tw')
    (hfit : ∀ i p, (Tw i).Fits p (F.coneDir i p ⁻¹' (L i).carrier))
    (hpole : ∀ p, F.view.output p Pole.pole ∉ T.carrier)
    (hfit' : ∀ i p, (Tw' i).Fits p (F'.coneDir i p ⁻¹' (L i).carrier))
    (hpole' : ∀ p, F'.view.output p Pole.pole ∉ T.carrier) :
    Reading.sphereValue (X'.toReading hfit' hpole') B Bp p' e =
      Reading.sphereValue (X.toReading hfit hpole) B Bp p e := by
  obtain ⟨Y, Y', -, hS, he⟩ := exists_setups_agree hA hT
  rw [sphereValue_setup_eq B Bp e X' Y' hfit' hpole' p', sphereValue_setup_eq B Bp e X Y hfit hpole
      p]
  refine Reading.sphereValue_congr (Ψ := Y.toReading hfit hpole) (Ψ' := Y'.toReading hfit' hpole')
    B Bp (fun i => (hA.place_eq i).symm) (fun z => (hS z).symm) he
    (fun i => ?_) hro e
  show AgreeRound (((Tw i).gamma p).symm.trans (F.coneDir i p))
    (((Tw' i).gamma p').symm.trans (F'.coneDir i p'))
    (((Tw' i).gamma p').symm.trans (F'.coneDir i p') ⁻¹' (L i).carrier)
  rw [Twist.gamma_eq_of_eq (hT i).1 (hT i).2]
  simp only [BallFrame.coneDir, hA.coneLinear_eq i]
  exact (hrc i).comp_right (f := ((Tw i).gamma p).symm.trans (dirDiffeo (F.coneLinear i p)))
    (((Tw i).preserves_gamma p).diffeomorph_symm.diffeomorph_trans
      (preserves_dirDiffeo _ (by rw [F.coneLinear_coe]; exact F.det_coneMapLinear_pos i p)))

namespace BallFrame

open Lasagna.GlTwo.BallFrame

/-- **The value of a frame at a parameter**, its pole off the link. -/
def frameValue (F : BallFrame P D) (p : P) (hp : F.view.output p Pole.pole ∉ T.carrier) :
    MultilinearMap k (fun i => B.space (mirrorRound (L i)) (d i)) (B.space (mirrorRound T) m) :=
  Reading.sphereValue ((exists_coneSetup (F.still p) (F.fitTwist p)).some.toReading
    (fun i u => F.fits_fitTwist p i u) fun _ => hp) B Bp (0 : ℝ) e

/-- **Every reading through a frame has its value.** -/
theorem sphereValue_toReading [FiniteDimensional ℝ P] (X : ConeSetup F Tw)
    (hfit : ∀ i p, (Tw i).Fits p (F.coneDir i p ⁻¹' (L i).carrier))
    (hpole : ∀ p, F.view.output p Pole.pole ∉ T.carrier) (p : P) :
    Reading.sphereValue (X.toReading hfit hpole) B Bp p e = BallFrame.frameValue (F := F) B Bp e p
        (hpole p) := by
  have h : ∀ i, ∃ W : Twist ℝ, (∀ u, W.Fits u (F.coneDir i p ⁻¹' (L i).carrier)) ∧
      (W.aim 0 = (Tw i).aim p ∧ W.scale 0 = (Tw i).scale p) ∧
      W.aim 1 = (F.fitTwist p i).aim 0 ∧ W.scale 1 = (F.fitTwist p i).scale 0 := fun i => by
    obtain ⟨n, K, -, hK, -⟩ := F.exists_coneLink i
    obtain ⟨W, hW, η, hη, h₀, h₁⟩ := Twist.exists_along (L := fun _ => K p)
      (fun j => ((K p).contMDiff j).comp contMDiff_snd) one_pos (fun _ _ => rfl) (fun _ _ => rfl)
      (c₀ := (Tw i).aim p) (s₀ := (Tw i).scale p) ((Tw i).scale_pos' p)
      (c₁ := (F.fitTwist p i).aim 0) (s₁ := (F.fitTwist p i).scale 0)
      ((F.fitTwist p i).scale_pos' 0) (hK p ▸ (hfit i p).of_eq rfl rfl)
      (hK p ▸ (F.fits_fitTwist p i 0).of_eq rfl rfl)
    exact ⟨W, fun u => hK p ▸ hW u, h₀ 0 hη, h₁ 1 (by linarith)⟩
  choose W hW hW₀ hW₁ using h
  obtain ⟨Z⟩ := exists_coneSetup (F.still p) W
  have hstart := sphereValue_toReading_congr B Bp e (p := p) (p' := (0 : ℝ))
    (F' := F.still p) (Tw' := W) (F.agreesAt_comap (φ := fun _ : ℝ => p) contDiff_const 0)
    (fun i => .refl_preimage_carrier (F.sphereCoord i p) (L i))
    (.refl_preimage_carrier (F.view.output p) T) hW₀ X Z hfit hpole (fun i u => hW i u)
    fun _ => hpole p
  have hend := sphereValue_toReading_congr B Bp e (F := F.still p) (F' := F.still p)
    (Tw := F.fitTwist p) (Tw' := W) (p := (0 : ℝ)) (p' := (1 : ℝ))
    (((agreesAt_self F p).comap (φ := fun _ : ℝ => p) (φ' := fun _ : ℝ => p) contDiff_const
      contDiff_const))
    (fun i => .refl_preimage_carrier (F.sphereCoord i p) (L i))
    (.refl_preimage_carrier (F.view.output p) T) hW₁
    (exists_coneSetup (F.still p) (F.fitTwist p)).some Z (fun i u => F.fits_fitTwist p i u)
    (fun _ => hpole p) (fun i u => hW i u) fun _ => hpole p
  rw [frameValue, ← hend, ← hstart]
  exact Reading.sphereValue_eq _ B Bp _ _ e

/-- **Frames that agree near the content and round the links have one value.** -/
theorem frameValue_eq_of_agreesAt {p : P} {p' : P'} (hA : F.AgreesAt F' p p')
    (hrc : ∀ i, AgreeRound (F.sphereCoord i p) (F'.sphereCoord i p')
      (F'.sphereCoord i p' ⁻¹' (L i).carrier))
    (hro : AgreeRound (F.view.output p) (F'.view.output p') (F'.view.output p' ⁻¹' T.carrier))
    (hp : F.view.output p Pole.pole ∉ T.carrier) (hp' : F'.view.output p' Pole.pole ∉ T.carrier) :
    BallFrame.frameValue (F := F') B Bp e p' hp' = BallFrame.frameValue (F := F) B Bp e p hp := by
  have hfit : ∀ i (u : ℝ), (F.fitTwist p i).Fits u ((F'.still p').coneDir i u ⁻¹' (L i).carrier) :=
    fun i u => by
      show (F.fitTwist p i).Fits u (F'.coneDir i p' ⁻¹' (L i).carrier)
      rw [hA.coneDir_preimage i]
      exact F.fits_fitTwist p i u
  obtain ⟨Z⟩ := exists_coneSetup (F'.still p') (F.fitTwist p)
  have hcomap : BallFrame.frameValue (F := (F'.still p')) B Bp e (0 : ℝ) hp' = BallFrame.frameValue
      (F := F') B Bp e p' hp' := rfl
  rw [← hcomap, ← sphereValue_toReading B Bp e Z hfit (fun _ => hp') 0]
  exact sphereValue_toReading_congr B Bp e (F := F.still p) (F' := F'.still p') (p := (0 : ℝ))
    (p' := (0 : ℝ)) (hA.comap (φ := fun _ : ℝ => p) (φ' := fun _ : ℝ => p') contDiff_const
      contDiff_const) hrc hro (fun _ => ⟨rfl, rfl⟩) _ Z (fun i u => F.fits_fitTwist p i u)
    (fun _ => hp) hfit fun _ => hp'

/-- A pulled back frame has the value at the image parameter. -/
theorem frameValue_comap {φ : P' → P} (hφ : ContDiff ℝ ∞ φ) (p' : P')
    (hp : F.view.output (φ p') Pole.pole ∉ T.carrier) :
    BallFrame.frameValue (F := (F.comap hφ)) B Bp e p' hp = BallFrame.frameValue (F := F) B Bp e (φ
        p') hp :=
  frameValue_eq_of_agreesAt B Bp e (F := F) (F' := F.comap hφ)
    (F.agreesAt_comap hφ p')
    (fun i => .refl_preimage_carrier (F.sphereCoord i (φ p')) (L i))
    (.refl_preimage_carrier (F.view.output (φ p')) T) hp hp

/-- **The value is constant along paths of frames.** -/
theorem frameValue_path {G : BallFrame ℝ D}
    (hG : ∀ u, G.view.output u Pole.pole ∉ T.carrier) :
    BallFrame.frameValue (F := G) B Bp e 1 (hG 1) =
        BallFrame.frameValue (F := G) B Bp e 0 (hG 0) := by
  set G' := G.comap (φ := restProfile) contDiff_restProfile
  have h : ∀ i, ∃ W : Twist ℝ, ∀ u, W.Fits u (G'.coneDir i u ⁻¹' (L i).carrier) := fun i => by
    obtain ⟨n, K, hKf, hK, hKe⟩ := G'.exists_coneLink i
    obtain ⟨c₀, s₀, hs₀, h₀⟩ := Twist.exists_fits (0 : ℝ) (K 0)
    obtain ⟨c₁, s₁, hs₁, h₁⟩ := Twist.exists_fits (1 : ℝ) (K 1)
    obtain ⟨W, hW, -⟩ := Twist.exists_along hKf (δ := 1 / 8) (by norm_num)
      (fun u hu => hKe u 0 (by
        show G.coneDir i (restProfile u) = G.coneDir i (restProfile 0)
        rw [restProfile_of_le hu.le, restProfile_of_le (by norm_num)]))
      (fun u hu => hKe u 1 (by
        show G.coneDir i (restProfile u) = G.coneDir i (restProfile 1)
        rw [restProfile_of_ge (by linarith), restProfile_of_ge (by norm_num)]))
      hs₀ hs₁ h₀ h₁
    exact ⟨W, fun u => hK u ▸ hW u⟩
  choose W hW using h
  obtain ⟨Z⟩ := exists_coneSetup G' W
  have hp : ∀ u, G'.view.output u Pole.pole ∉ T.carrier := fun u => hG (restProfile u)
  have h₀ := sphereValue_toReading B Bp e Z hW hp 0
  have h₁ := sphereValue_toReading B Bp e Z hW hp 1
  rw [Reading.sphereValue_eq _ B Bp 1 0 e, h₀] at h₁
  rw [frameValue_comap B Bp e contDiff_restProfile 0 (hp 0),
    frameValue_comap B Bp e contDiff_restProfile 1 (hp 1)] at h₁
  simp only [restProfile_of_le (show (0 : ℝ) ≤ 1 / 8 by norm_num),
    restProfile_of_ge (show (7 / 8 : ℝ) ≤ 1 by norm_num)] at h₁
  exact h₁.symm

end BallFrame

end Values

end FloerLinks.LasagnaMachine

end
