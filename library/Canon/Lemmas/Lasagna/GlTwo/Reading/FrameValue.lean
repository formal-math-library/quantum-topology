/-
The value of a frame of a diagram at a parameter.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Lasagna.GlTwo.Coned.SetupAgree
import Canon.Lemmas.Lasagna.GlTwo.Reading.Agree
import Canon.Lemmas.Lasagna.GlTwo.Twist.Exists

/-!
# Values of frames

A frame of a diagram whose image of the pole is off the output link has one value at a parameter,
whatever fitting twists and setup read the diagram through it.  The value is constant along paths
of frames, and two frames that agree near the content and, in the spheres, round the links, have
the same value.

## Main definitions and results

* `Lasagna.GlTwo.sphereValue_toReading_congr`: setups of agreeing frames, twists of one aim and
  scale.
* `BallFrame.frameValue F p`: the value.
* `BallFrame.sphereValue_toReading`: every reading through the frame has it.
* `BallFrame.frameValue_eq_of_agreesAt`, `BallFrame.frameValue_path`: agreement and paths.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P']

/-- Twists of one aim and scale at two parameters end in one diffeomorphism there. -/
theorem Twist.gamma_eq_of_eq {T : Twist P} {T' : Twist P'} {p : P} {p' : P'}
    (ha : T'.aim p' = T.aim p) (hs : T'.scale p' = T.scale p) : T'.gamma p' = T.gamma p := by
  have e : T'.comap (φ := fun _ : P => p') contDiff_const =
      T.comap (φ := fun _ : P => p) contDiff_const := by
    simp only [Twist.comap, ha, hs]
  have h := congrArg (fun S : Twist P => S.view 0 1) e
  simp only [Twist.view_comap] at h
  exact h

/-- A twist with the same aim and scale fits the same sets. -/
theorem Twist.Fits.of_eq {T : Twist P} {T' : Twist P'} {p : P} {p' : P'} {C : Set S3}
    (h : T.Fits p C) (ha : T'.aim p' = T.aim p) (hs : T'.scale p' = T.scale p) : T'.Fits p' C :=
  fun x hx => by rw [Twist.gamma_eq_of_eq ha hs]; exact h x hx

variable {ι : Type} [Fintype ι] {L : ι → SphereLink} {T : SphereLink} {D : Lasagna.Diagram L T}

namespace BallFrame

variable {F : BallFrame P D} {F' : BallFrame P' D}

theorem agreesAt_self (F : BallFrame P D) (p : P) : F.AgreesAt F p p where
  view _ _ := Eventually.of_forall fun _ => rfl
  content_iff _ := Iff.rfl
  preimage _ := rfl
  coord _ _ _ := Eventually.of_forall fun _ => rfl

/-- A pulled back frame agrees with the frame at the image parameter. -/
theorem agreesAt_comap (F : BallFrame P D) {φ : P' → P} (hφ : ContDiff ℝ ∞ φ) (q : P') :
    F.AgreesAt (F.comap hφ) (φ q) q :=
  ⟨(agreesAt_self F (φ q)).view, fun _ => Iff.rfl, fun _ => rfl,
    (agreesAt_self F (φ q)).coord⟩

/-- Pulled back frames agree as the frames do at the image parameters. -/
theorem AgreesAt.comap {Q Q' : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup Q'] [NormedSpace ℝ Q'] {φ : Q → P} {φ' : Q' → P'} (hφ : ContDiff ℝ ∞ φ)
    (hφ' : ContDiff ℝ ∞ φ') {q : Q} {q' : Q'} (h : F.AgreesAt F' (φ q) (φ' q')) :
    (F.comap hφ).AgreesAt (F'.comap hφ') q q' :=
  ⟨h.view, h.content_iff, h.preimage, h.coord⟩

theorem exists_coneLink (F : BallFrame P D) (i : ι) :
    ∃ (n : ℕ) (K : P → Knot.Link (𝓡 3) S3 n), Knot.Link.IsLinkFamily K ∧
      (∀ p, (K p).carrier = F.coneDir i p ⁻¹' (L i).carrier) ∧
      ∀ p p', F.coneDir i p = F.coneDir i p' → K p = K p' := by
  obtain ⟨n, K, hK⟩ := exists_link_carrier (L i)
  refine ⟨n, fun p => K.mapDiffeo (F.coneDir i p).symm, fun j =>
    (ContMDiff.comp (g := fun q : P × S3 => (F.coneDir i q.1).symm q.2)
      (f := fun q : P × ℝ => (q.1, K j q.2)) (F.contMDiff_coneDir_symm i)
      (contMDiff_fst.prodMk ((K.contMDiff j).comp contMDiff_snd))).congr fun q =>
        Knot.Link.mapDiffeo_apply K (F.coneDir i q.1).symm j q.2,
    fun p => ?_, fun p p' h => by simp only [h]⟩
  rw [Knot.Link.carrier_mapDiffeo, hK]
  ext x
  exact ⟨fun ⟨y, hy, e⟩ => by rw [← e]; simpa using hy, fun hx => ⟨_, hx, by simp⟩⟩

/-- A constant twist fits the directions at a place. -/
theorem exists_fitting (F : BallFrame P D) (p : P) (i : ι) :
    ∃ (c : R3) (s : ℝ) (hs : 0 < s),
      (Twist.const c s hs : Twist ℝ).Fits 0 (F.coneDir i p ⁻¹' (L i).carrier) := by
  obtain ⟨n, K, -, hK, -⟩ := F.exists_coneLink i
  exact hK p ▸ Twist.exists_fits (0 : ℝ) (K p)

/-- The chosen constant twist at a parameter. -/
def fitTwist (F : BallFrame P D) (p : P) (i : ι) : Twist ℝ :=
  Twist.const (F.exists_fitting p i).choose (F.exists_fitting p i).choose_spec.choose
    (F.exists_fitting p i).choose_spec.choose_spec.choose

theorem fits_fitTwist (F : BallFrame P D) (p : P) (i : ι) (u : ℝ) :
    (F.fitTwist p i).Fits u (F.coneDir i p ⁻¹' (L i).carrier) :=
  (F.exists_fitting p i).choose_spec.choose_spec.choose_spec.of_eq rfl rfl

/-- The constant path at a frame. -/
abbrev still (F : BallFrame P D) (p : P) : BallFrame ℝ D :=
  F.comap (φ := fun _ : ℝ => p) contDiff_const

end BallFrame

section Values

variable [LinearOrder ι] {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A)
  (Bp : BallProduct A) {d : ι → ℤ} {m : ℤ} (e : ∑ i, d i = m)
  {F : BallFrame P D} {F' : BallFrame P' D} {Tw : ι → Twist P} {Tw' : ι → Twist P'}

/-- Two setups for one frame and twists have one value. -/
theorem sphereValue_setup_eq [FiniteDimensional ℝ P] (X₀ X₁ : ConeSetup F Tw)
    (hfit : ∀ i p, (Tw i).Fits p (F.coneDir i p ⁻¹' (L i).carrier))
    (hpole : ∀ p, F.view.output p Pole.pole ∉ T.carrier) (p : P) :
    (X₀.toReading hfit hpole).sphereValue B Bp p e =
      (X₁.toReading hfit hpole).sphereValue B Bp p e := by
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
    (X'.toReading hfit' hpole').sphereValue B Bp p' e =
      (X.toReading hfit hpole).sphereValue B Bp p e := by
  obtain ⟨Y, Y', -, hS, he⟩ := exists_setups_agree hA hT
  rw [sphereValue_setup_eq B Bp e X' Y' hfit' hpole' p', sphereValue_setup_eq B Bp e X Y hfit hpole p]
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

/-- **The value of a frame at a parameter**, its pole off the link. -/
def frameValue (F : BallFrame P D) (p : P) (hp : F.view.output p Pole.pole ∉ T.carrier) :
    MultilinearMap k (fun i => B.space (mirrorRound (L i)) (d i)) (B.space (mirrorRound T) m) :=
  ((exists_coneSetup (F.still p) (F.fitTwist p)).some.toReading
    (fun i u => F.fits_fitTwist p i u) fun _ => hp).sphereValue B Bp (0 : ℝ) e

/-- **Every reading through a frame has its value.** -/
theorem sphereValue_toReading [FiniteDimensional ℝ P] (X : ConeSetup F Tw)
    (hfit : ∀ i p, (Tw i).Fits p (F.coneDir i p ⁻¹' (L i).carrier))
    (hpole : ∀ p, F.view.output p Pole.pole ∉ T.carrier) (p : P) :
    (X.toReading hfit hpole).sphereValue B Bp p e = F.frameValue B Bp e p (hpole p) := by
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
    F'.frameValue B Bp e p' hp' = F.frameValue B Bp e p hp := by
  have hfit : ∀ i (u : ℝ), (F.fitTwist p i).Fits u ((F'.still p').coneDir i u ⁻¹' (L i).carrier) :=
    fun i u => by
      show (F.fitTwist p i).Fits u (F'.coneDir i p' ⁻¹' (L i).carrier)
      rw [hA.coneDir_preimage i]
      exact F.fits_fitTwist p i u
  obtain ⟨Z⟩ := exists_coneSetup (F'.still p') (F.fitTwist p)
  have hcomap : (F'.still p').frameValue B Bp e (0 : ℝ) hp' = F'.frameValue B Bp e p' hp' := rfl
  rw [← hcomap, ← sphereValue_toReading B Bp e Z hfit (fun _ => hp') 0]
  exact sphereValue_toReading_congr B Bp e (F := F.still p) (F' := F'.still p') (p := (0 : ℝ))
    (p' := (0 : ℝ)) (hA.comap (φ := fun _ : ℝ => p) (φ' := fun _ : ℝ => p') contDiff_const
      contDiff_const) hrc hro (fun _ => ⟨rfl, rfl⟩) _ Z (fun i u => F.fits_fitTwist p i u)
    (fun _ => hp) hfit fun _ => hp'

/-- A pulled back frame has the value at the image parameter. -/
theorem frameValue_comap {φ : P' → P} (hφ : ContDiff ℝ ∞ φ) (p' : P')
    (hp : F.view.output (φ p') Pole.pole ∉ T.carrier) :
    (F.comap hφ).frameValue B Bp e p' hp = F.frameValue B Bp e (φ p') hp :=
  frameValue_eq_of_agreesAt B Bp e (F := F) (F' := F.comap hφ)
    (F.agreesAt_comap hφ p')
    (fun i => .refl_preimage_carrier (F.sphereCoord i (φ p')) (L i))
    (.refl_preimage_carrier (F.view.output (φ p')) T) hp hp

/-- **The value is constant along paths of frames.** -/
theorem frameValue_path {G : BallFrame ℝ D}
    (hG : ∀ u, G.view.output u Pole.pole ∉ T.carrier) :
    G.frameValue B Bp e 1 (hG 1) = G.frameValue B Bp e 0 (hG 0) := by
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

end Lasagna.GlTwo

end
