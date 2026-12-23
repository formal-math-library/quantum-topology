/-
The standard value of a split diagram, read on its two sides.
-/
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.BesideEnds
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.CentredFrame
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.SideFrame
import Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.Standard
import Canon.Lemmas.Lasagna.GlTwo.Reading.ShellSphere

/-!
# The standard value of a split diagram

The diagram of a split union, read in the affine coordinates of its two balls, is parted, and each
side is read as the diagram of that side alone.  When these act as the identity, the standard value
is the product of the classes.

## Main results

* `FurtherProofs.LasagnaAlgebra.exists_standardValue_eq`: the standard value of a split diagram.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter
open Lasagna Lasagna.GlTwo FloerLinks

noncomputable section

namespace FurtherProofs.LasagnaAlgebra

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

section Frames

variable {L : Bool → SphereLink} {T : SphereLink} {E : Lasagna.Diagram L T}
  (hball : ∀ b, ∀ q ∈ closedBall (0 : E4) 1,
    (E.ball b).toFun q = splitCentre b + (1 / 4 : ℝ) • q)
  {b : Bool} {D : Lasagna.Diagram (fun _ : Unit => L b) (L b)} (hD : D.ball () = E.ball b)

include hball hD

theorem centred_side : ∀ u : Unit, ∀ q ∈ closedBall (0 : E4) 1,
    (D.ball u).toFun q = splitCentre b + (1 / 4 : ℝ) • q := fun _ q hq => by
  rw [show D.ball _ = E.ball b from hD]
  exact hball b q hq

/-- The frame of a side sees its ball as the frame of the diagram. -/
theorem sameBall_side : SameBall (centredFrame E id hball)
    (centredFrame D (fun _ => b) (centred_side hball hD)) b () := by
  have key : ∀ {β β' : Ball (Manifold.Orientation.euclidean 4)}, β' = β →
      ∀ (h : ∀ q ∈ closedBall (0 : E4) 1, β.toFun q = splitCentre b + (1 / 4 : ℝ) • q)
        (h' : ∀ q ∈ closedBall (0 : E4) 1, β'.toFun q = splitCentre b + (1 / 4 : ℝ) • q),
      (affineChange β' (splitCentre b) h').chart.trans
          ((OpenPartialHomeomorph.refl ℝ).prod (ballChart β')) =
        (affineChange β (splitCentre b) h).chart.trans
          ((OpenPartialHomeomorph.refl ℝ).prod (ballChart β)) ∧
      (affineChange β' (splitCentre b) h').sphereDiffeo =
        (affineChange β (splitCentre b) h).sphereDiffeo := by
    rintro β β' rfl h h'
    exact ⟨rfl, rfl⟩
  exact ⟨rfl, (key hD (hball b) (centred_side hball hD ())).1,
    (key hD (hball b) (centred_side hball hD ())).2⟩

variable {Tw : Bool → Twist ℝ} (X : ConeSetup (centredFrame E id hball) Tw)

/-- The setup of the diagram, at the ball of a side. -/
def sideSetup :
    ConeSetup (centredFrame D (fun _ => b) (centred_side hball hD)) fun _ => Tw b where
  width := X.width
  isWidth' :=
    { pos := X.isWidth'.pos
      contDiff := X.isWidth'.contDiff
      mem := fun _ p q hq => by
        rw [(sameBall_side hball hD).chart, (sameBall_side hball hD).coord_eq]
        exact X.isWidth'.mem b p q hq
      apart := fun i j _ _ _ h => absurd (Subsingleton.elim i j) h }
  radius _ := X.radius b
  isRadius' _ := by
    rw [(sameBall_side hball hD).chartMap_eq, (sameBall_side hball hD).chartDom_eq]
    exact X.isRadius' b

/-- On the side the two maps are one. -/
theorem coneMap_sideSetup {q : ℝ × (R3 × ℝ)} (hq : 0 < sideCoord b q.2.1) :
    (sideSetup hball hD X).coneMap q = X.coneMap q := by
  refine (sameBall_side hball hD).coneMap_eq (X := X) (X' := sideSetup hball hD X) rfl rfl rfl
    (fun k hk => ?_) fun k _ => Subsingleton.elim _ _
  by_contra hne
  obtain rfl : b = !k := by cases b <;> cases k <;> simp_all
  have h := inSplitHemisphere_of_mem_collarDom (fun b => hball b) X hk
  rw [centredFrame_view, inSplitHemisphere_spaceToBall_iff] at h
  rw [sideCoord_not, neg_pos] at hq
  exact lt_asymm h hq

theorem ballRadius_le_sideSetup (p : ℝ) :
    X.ballRadius p ≤ (sideSetup hball hD X).ballRadius p := by
  have hpos : ∀ i, 0 ≤ (X.radius i p)⁻¹ + (-((centredFrame E id hball).place i p).2)⁻¹ :=
    fun i => add_nonneg (inv_nonneg.2 ((X.isRadius' i).pos p).le)
      (inv_nonneg.2 (neg_nonneg.2 ((centredFrame E id hball).place_spec i p).1.le))
  simp only [ConeSetup.ballRadius, sideSetup, (sameBall_side hball hD).place_eq,
    Fintype.sum_unique]
  refine inv_anti₀ (mul_pos four_pos (by linarith [hpos b])) ?_
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) zero_le_four
  let := Fintype.ofFinite Bool
  exact Finset.single_le_sum (fun i _ => hpos i) (Finset.mem_univ b)

theorem isOff_sideSetup_iff {q : ℝ × (R3 × ℝ)} (hq : 0 < sideCoord b q.2.1) :
    ConeSetup.IsOff (centredFrame D (fun _ => b) (centred_side hball hD)) q ↔
      ConeSetup.IsOff (centredFrame E id hball) q := by
  refine ⟨fun h k e => ?_, fun h u e => h b (by rwa [(sameBall_side hball hD).place_eq] at e)⟩
  rcases eq_or_ne k b with rfl | hne
  · exact h () (by rwa [(sameBall_side hball hD).place_eq])
  · obtain rfl : b = !k := by cases b <;> cases k <;> simp_all
    have hk := sideCoord_centredFrame_place E id hball k q.1
    rw [sideCoord_not, neg_pos, e] at hq
    exact lt_asymm hk hq

end Frames

section Readings

variable {L : Bool → SphereLink} {T : SphereLink} {E : Lasagna.Diagram L T}
  (hball : ∀ b, ∀ q ∈ closedBall (0 : E4) 1,
    (E.ball b).toFun q = splitCentre b + (1 / 4 : ℝ) • q)
  {Tw : Bool → Twist ℝ} (X : ConeSetup (centredFrame E id hball) Tw)
  (hfit : ∀ b p, (Tw b).Fits p ((centredFrame E id hball).coneDir b p ⁻¹' (L b).carrier))
  (hpole : ∀ p, (centredFrame E id hball).view.output p Pole.pole ∉ T.carrier)

theorem centredFrame_output {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}
    (D : Lasagna.Diagram L T) (σ : ι → Bool)
    (hc : ∀ i, ∀ q ∈ closedBall (0 : E4) 1,
      (D.ball i).toFun q = splitCentre (σ i) + (1 / 4 : ℝ) • q) (u : ℝ) (x : S3) :
    (centredFrame D σ hc).view.output u x = x :=
  Subtype.ext rfl

/-- **The reading of a split diagram is parted.** -/
theorem isParted_toConed (hsplit : ∀ x ∈ E.surface.carrier, ∃ b, InSplitHemisphere b x) :
    IsParted (X.toReading hfit hpole).toConed where
  centre p b := sideCoord_centredFrame_place E id hball b p
  ne_zero q hq h0 := by
    obtain ⟨b, hb⟩ := hsplit _ hq.2
    have h := (inSplitHemisphere_coneMap_iff (fun b => hball b) X b _).1 hb
    rw [Reading.spacePoint_apply] at h
    cases b <;> simp [sideCoord, h0] at h

variable {b : Bool} {D : Lasagna.Diagram (fun _ : Unit => L b) (L b)} (hD : D.ball () = E.ball b)
  (hfit' : ∀ u p, (Tw b).Fits p
    ((centredFrame D (fun _ => b) (centred_side hball hD)).coneDir u p ⁻¹' (L b).carrier))
  (hpole' : ∀ p, (centredFrame D (fun _ => b) (centred_side hball hD)).view.output p Pole.pole ∉
    (L b).carrier)

include hD in
/-- A side of the reading is the reading of the diagram of the side. -/
theorem agreeAt_side (hP : IsParted (X.toReading hfit hpole).toConed)
    (hcar : D.surface.carrier = {x ∈ E.surface.carrier | InSplitHemisphere b x})
    (hfr : D.surface.frames ⊆ E.surface.frames) (p : ℝ) :
    (hP.side b).toCapped.AgreeAt
      (((sideSetup hball hD X).toReading hfit' hpole').toConed).toCapped p p := by
  refine ConedSurface.agreeAt_toCapped
    (fun _ => ((congrFun (sameBall_side hball hD).place_eq p)).symm) (fun z => ?_) ?_
  · constructor
    · rintro ⟨⟨hd, hS⟩, hb⟩
      rw [Reading.spacePoint_apply] at hd hS
      refine ⟨(isOff_sideSetup_iff hball hD hb).2 hd, ?_⟩
      show (sideSetup hball hD X).coneMap (p, z) ∈ D.surface.carrier
      rw [hcar, coneMap_sideSetup hball hD X hb]
      exact ⟨hS, (inSplitHemisphere_coneMap_iff (fun b => hball b) X b _).2 hb⟩
    · rintro ⟨hd, hS⟩
      change (sideSetup hball hD X).coneMap (p, z) ∈ D.surface.carrier at hS
      rw [hcar] at hS
      have hb : 0 < sideCoord b z.1 :=
        (inSplitHemisphere_coneMap_iff _ (sideSetup hball hD X) b (p, z)).1 hS.2
      refine ⟨⟨(isOff_sideSetup_iff hball hD hb).1 hd, ?_⟩, hb⟩
      show X.coneMap (p, z) ∈ E.surface.carrier
      rw [← coneMap_sideSetup hball hD X hb]
      exact hS.1
  · rintro _ _ _ _ ⟨_, ⟨U, g, hg, rfl, rfl⟩, rfl⟩ ⟨U', g', hg', rfl, rfl⟩ z hz hU hU' v w hv hw
    have hb : 0 < sideCoord b z.1 := hz.2
    set Ψ := X.toReading hfit hpole
    set Ψ' := (sideSetup hball hD X).toReading hfit' hpole'
    have hev : Ψ'.toFun =ᶠ[𝓝 (p, z)] Ψ.toFun :=
      Filter.mem_of_superset ((isOpen_lt continuous_const
        ((continuous_sideCoord b).comp (continuous_fst.comp continuous_snd))).mem_nhds hb)
        fun q hq => coneMap_sideSetup hball hD X hq
    have hres : ∀ {c U g}, IsSurfaceEquation E.surface c U g →
        IsSurfaceEquation D.surface ∅ U g := fun h =>
      ⟨h.isOpen, h.contDiffOn, fun _ hy => absurd hy.2 (notMem_empty _),
        fun y hy hyS => h.surjective y hy (hcar ▸ hyS : y ∈ {x ∈ E.surface.carrier | _}).1,
        fun q hq => h.tangent q (hfr hq), fun q hq => h.positive q (hfr hq)⟩
    have hres' : ∀ {c U g}, IsSurfaceEquation D.surface c U g →
        IsSurfaceEquation D.surface ∅ U g := fun h =>
      ⟨h.isOpen, h.contDiffOn, fun _ hy => absurd hy.2 (notMem_empty _), h.surjective, h.tangent,
        h.positive⟩
    have he : Ψ'.toFun (p, z) = Ψ.toFun (p, z) := hev.self_of_nhds
    rw [Ψ.fderiv_pulled hg hU.1.1 hU.1.2] at hv hw
    rw [Ψ'.fderiv_pulled hg' hU'.1 hU'.2, Ψ'.fderiv_pulled hg' hU'.1 hU'.2]
    simp only [Reading.spacePoint_apply, timePoint] at hv hw ⊢
    rw [hev.fderiv_eq, he]
    have hy : Ψ.toFun (p, z) ∈ D.surface.carrier := by
      rw [hcar]
      exact ⟨hz.1.2, (inSplitHemisphere_coneMap_iff (fun b => hball b) X b _).2 hb⟩
    have h := (hres hg).pairDet_pos (hres' hg') hy hU.1.2 (he ▸ hU'.2)
      (a := fderiv ℝ Ψ.toFun (p, z) (0, (w.1, w.2))) (b := fderiv ℝ Ψ.toFun (p, z) (0, (v.1, v.2)))
      (by rw [← Prod.swap_swap (fderiv ℝ g _ _), hw]; rfl)
      (by rw [← Prod.swap_swap (fderiv ℝ g _ _), hv]; rfl)
    simp only [pairDet, Prod.fst_swap, Prod.snd_swap] at h ⊢
    linarith

theorem mem_sect_side {t p : ℝ}
    (ht : (p, t) ∈ ((X.toReading hfit hpole).toConed.toCapped.sect b).dom) :
    (p, t) ∈ (((sideSetup hball hD X).toReading hfit' hpole').toConed.toCapped.sect ()).dom := by
  obtain ⟨h1, h2⟩ := ht
  have e : ((sideSetup hball hD X).toReading hfit' hpole').centre () p =
      (X.toReading hfit hpole).centre b p := congrFun (sameBall_side hball hD).place_eq p
  refine ⟨lt_of_eq_of_lt (congrArg Prod.snd e) h1, h2.trans_le (add_le_add
    (le_of_eq (congrArg Prod.snd e).symm) ?_)⟩
  show X.ballRadius p * min 1 1 / 8 ≤ (sideSetup hball hD X).ballRadius p * min 1 1 / 8
  simp only [min_self]
  linarith [ballRadius_le_sideSetup hball hD X p]

theorem inputView_side (p t : ℝ) (z : S3) :
    ((sideSetup hball hD X).toReading hfit' hpole').inputView () (p, t) z =
      (X.toReading hfit hpole).inputView b (p, t) z := by
  have hc : ((sideSetup hball hD X).toReading hfit' hpole').centre () p =
      (X.toReading hfit hpole).centre b p := congrFun (sameBall_side hball hD).place_eq p
  have hi : ((sideSetup hball hD X).toReading hfit' hpole').input () p =
      (X.toReading hfit hpole).input b p :=
    congrArg (((Tw b).gamma p).symm.trans) ((sameBall_side hball hD).coneDir_eq p)
  simp only [Reading.inputView, Reading.sectionView, hc, hi]

end Readings

section Value

variable {L : Bool → SphereLink} {T : SphereLink} {E : Lasagna.Diagram L T}
  {k : Type} [Field k] {A : SpaceTheory k}

open LasagnaMachine.CappedSystem.SphereEnds in
/-- **The standard value of a split diagram is the product of the classes of its sides.** -/
theorem exists_standardValue_eq
    (hball : ∀ b, ∀ q ∈ closedBall (0 : E4) 1,
      (E.ball b).toFun q = splitCentre b + (1 / 4 : ℝ) • q)
    (hsplit : ∀ x ∈ E.surface.carrier, ∃ b, InSplitHemisphere b x)
    (hT : Pole.pole ∉ T.carrier) (hL : ∀ b, Pole.pole ∉ (L b).carrier)
    (B : SphereTheory A) (S : LasagnaMachine.SplitProduct A) {Bp : LasagnaMachine.BallProduct A}
    (hP : RefinesSplit Bp S)
    (hone : ∀ (M : SpaceLink) (hM : M.1 = 0), Bp.one M hM = S.one M hM)
    (hside : ∀ b, ∃ D : Lasagna.Diagram (fun _ : Unit => L b) (L b), D.ball () = E.ball b ∧
      D.surface.carrier = {x ∈ E.surface.carrier | InSplitHemisphere b x} ∧
      D.surface.frames ⊆ E.surface.frames ∧
      ∀ (h : ℤ) (x : B.space (mirrorRound (L b)) h),
        LasagnaMachine.standardValue D B Bp (Fintype.sum_unique fun _ : Unit => h) (fun _ => x) = x)
    {d : Bool → ℤ} {m : ℤ} (e : ∑ b, d b = m) (e' : d false + d true = m)
    (v : ∀ b, B.space (mirrorRound (L b)) (d b)) {M₀ M₁ MT : SpaceLink}
    (hr₁ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Diffeomorph.refl (𝓡 3) S3 ∞))
    (i₀ : RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) (mirrorRound (L false)) M₀.round)
    (i₁ : RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) (mirrorRound (L true)) M₁.round)
    (iT : RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) (mirrorRound T) MT.round) :
    ∃ (hs : IsSeparated M₀ M₁) (C : Knot.LinkCobordism (M₀.join M₁ hs).2 MT.2),
      IsUnionOf (L := M₀) (L' := M₀) (K := M₁) (K' := M₁) C
          (Knot.LinkCobordism.cylinder M₀.2) (Knot.LinkCobordism.cylinder M₁.2) ∧
        B.chart MT m (B.transport _ hr₁ _ _ iT m
            (LasagnaMachine.standardValue E B Bp e v)) =
          A.map C m (S.mul hs e' (B.chart M₀ _ (B.transport _ hr₁ _ _ i₀ _ (v false)))
            (B.chart M₁ _ (B.transport _ hr₁ _ _ i₁ _ (v true)))) := by
  choose D hDb hDc hDf hDv using hside
  set F := centredFrame E id hball with hF
  have hfit : ∀ b p, (F.fitTwist 0 b).Fits p (F.coneDir b p ⁻¹' (L b).carrier) := fun b p =>
    F.fits_fitTwist 0 b p
  have hpole : ∀ p, F.view.output p Pole.pole ∉ T.carrier := fun p => by
    rwa [centredFrame_output]
  obtain ⟨X⟩ := exists_coneSetup F fun b => F.fitTwist 0 b
  have hfit' : ∀ b u p, (F.fitTwist 0 b).Fits p ((centredFrame (D b) (fun _ => b)
      (centred_side hball (hDb b))).coneDir u p ⁻¹' (L b).carrier) := fun b u p => by
    rw [(sameBall_side hball (hDb b)).coneDir_eq]
    exact hfit b p
  have hpole' : ∀ b p, (centredFrame (D b) (fun _ => b)
      (centred_side hball (hDb b))).view.output p Pole.pole ∉ (L b).carrier := fun b p => by
    rw [centredFrame_output]
    exact hL b
  set Ψ := X.toReading hfit hpole
  set Φ := fun b => (sideSetup hball (hDb b) X).toReading (hfit' b) (hpole' b)
  have hsv : LasagnaMachine.standardValue E B Bp e = LasagnaMachine.Reading.sphereValue Ψ B Bp 0 e :=
    ((LasagnaMachine.BallFrame.sphereValue_toReading B Bp e X hfit hpole 0).trans
      (LasagnaMachine.frameValue_frameOf E B Bp e _ _ 0 (hpole 0))).symm
  have hval : ∀ b, LasagnaMachine.Reading.sphereValue (Φ b) B Bp 0
      (Fintype.sum_unique fun _ : Unit => d b) (fun _ => v b) = v b := fun b =>
    (DFunLike.congr_fun ((LasagnaMachine.BallFrame.sphereValue_toReading B Bp
      (Fintype.sum_unique fun _ : Unit => d b) (sideSetup hball (hDb b) X) (hfit' b) (hpole' b)
      0).trans (LasagnaMachine.frameValue_frameOf (D b) B Bp
        (Fintype.sum_unique fun _ : Unit => d b) _ _ 0 (hpole' b 0))) fun _ => v b).trans
      (hDv b (d b) (v b))
  have hid : ∀ z, Ψ.ends.output 0 z = z := fun z => by
    show mirrorSphere (F.view.output 0 (mirrorSphere z)) = z
    rw [centredFrame_output, mirrorSphere_mirrorSphere]
  have hid' : ∀ b z, (Φ b).ends.output 0 z = z := fun b z => by
    show mirrorSphere ((centredFrame (D b) (fun _ => b)
      (centred_side hball (hDb b))).view.output 0 (mirrorSphere z)) = z
    rw [centredFrame_output, mirrorSphere_mirrorSphere]
  rw [hsv]
  exact IsParted.exists_sphereValue_eq (isParted_toConed hball X hfit hpole hsplit) S B hP hone
    Ψ.ends (centredFrame_place_snd E id hball false true 0) (fun b => (Φ b).ends)
    (fun b => agreeAt_side hball X hfit hpole (hDb b) (hfit' b) (hpole' b)
      (isParted_toConed hball X hfit hpole hsplit) (hDc b) (hDf b) 0)
    (fun b _ ht => mem_sect_side hball X hfit hpole (hDb b) (hfit' b) (hpole' b) ht)
    (fun b t z => inputView_side hball X hfit hpole (hDb b) (hfit' b) (hpole' b) 0 t z)
    hid hid' (orderRank_lt_orderRank.2 (by decide)) e e' v hval hr₁ i₀ i₁ iT

end Value

end FurtherProofs.LasagnaAlgebra

end
