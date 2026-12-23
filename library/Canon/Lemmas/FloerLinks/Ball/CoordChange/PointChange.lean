/-
Readings of one map of the shell with different points left out.
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.ChartMove
import Canon.Lemmas.FloerLinks.Ball.CoordChange.ReadingMaps
import Canon.Lemmas.FloerLinks.Ball.CoordChange.Rotation
import Canon.Lemmas.Lasagna.GlTwo.Ball.Straighten

/-!
# The point left out does not matter

Seen in the standard charts at two points, a reading of a map of the shell is the image of the
other under the rotation between the points, height by height and with orientation.  Link homology
is natural under rotations, so any two readings of one map agree.

## Main results

* `FloerLinks.Ball.standardChart`: the standard chart at a point.
* `FloerLinks.Ball.ShellFrame.agree_of_readings`: any two readings of one map agree.
-/

open FoamCat Set Function Metric Filter Module Lasagna.GlTwo
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

/-- The projection from the pole, turned to a point. -/
def standardChart (v : S₃) (x : R3) : S₃ :=
  (Lasagna.Pole.sphereTurn v).symm (Knot.stereoInv x)

/-- It is a chart of the sphere less the point. -/
theorem isSphereChart_standardChart (v : S₃) : IsSphereChart v (standardChart v) :=
  isSphereChart_sphereTurn_symm v

namespace ShellFrame

variable {X Y : BallLink} {R : ShellFrame X Y} {D : E₄ → E₄} {v w : S₃} {N : ℕ} {k : Type}
  [CommRing k] (hrot : RotationsAgree N k)
include hrot

/-- **Readings of one map in the standard charts at two points agree.** -/
theorem agree_of_standardCharts {a a' : LinkChart X} {b b' : LinkChart Y}
    {T : Knot.LinkCobordism a.link b.link} {T' : Knot.LinkCobordism a'.link b'.link}
    (hT : R.IsShellReading D v (standardChart v) T)
    (hT' : R.IsShellReading D w (standardChart w) T') : Agree N k T T' := by
  obtain ⟨hD, hτ, hq, hab, hTc⟩ := hT
  obtain ⟨_, hτ', hq', hab', hTc'⟩ := hT'
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- the parametrisations moved by the map
  have hbd : ∀ {Z : BallLink} {j : S₃ → Z.space} {t : ℝ}, t = 0 ∨ t = 1 →
      ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j → (Manifold.sphereOrientation 3).IsBoundary j Z.orientation →
      ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (j ∘ endMap D t) ∧
        (Manifold.sphereOrientation 3).IsBoundary (j ∘ endMap D t) Z.orientation := by
    intro Z j t ht hjs hjb
    have hs := hD.contMDiff_endMap (t := t) (by rcases ht with rfl | rfl <;> norm_num)
    exact ⟨hjs.comp hs, hjb.comp_of_preserves (hs.of_le (by simp))
      (hs.continuous.isClosedEmbedding (hD.bijective_endMap ht).injective).isEmbedding
      (hD.bijective_endMap ht).surjective (hD.preserves_endMap ht)⟩
  obtain ⟨hjs, hjb⟩ := hbd (Or.inl rfl) R.contMDiff_bottom' R.isBoundary_bottom'
  obtain ⟨hjs', hjb'⟩ := hbd (Or.inr rfl) R.contMDiff_top' R.isBoundary_top'
  -- the rotation between the two points
  set g : S₃ ≃ₘ⟮𝓡 3, 𝓡 3⟯ S₃ :=
    (Lasagna.Pole.sphereTurn v).symm.trans (Lasagna.Pole.sphereTurn w) with hg
  have hgp : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g :=
    (Lasagna.Pole.preserves_sphereTurn v).diffeomorph_symm.diffeomorph_trans
      (Lasagna.Pole.preserves_sphereTurn w)
  have hgσ : ∀ y, (Lasagna.Pole.sphereTurn w).symm (g (Knot.stereoInv y)) = standardChart v y :=
    fun y => (Lasagna.Pole.sphereTurn w).symm_apply_apply _
  have hgne : ∀ y, g (Knot.stereoInv y) = Knot.spherePole ↔ standardChart v y = w := fun y => by
    rw [Lasagna.spherePole_eq_pole]
    exact Lasagna.Pole.sphereTurn_eq_pole_iff w (standardChart v y)
  set G := diffeoMotion g with hG
  have hGσ : ∀ {u : ℝ} {y}, standardChart v y ≠ w →
      (u, y) ∈ G.source ∧ standardChart w (G.toFun (u, y)) = standardChart v y :=
    fun {u y} hy => by
      have hne : g (Knot.stereoInv y) ≠ Knot.spherePole := fun e => hy ((hgne y).1 e)
      refine ⟨hne, ?_⟩
      rw [standardChart, stereoInv_diffeoMotion (u := u) hne]
      exact hgσ y
  -- the first reading where the second segment is off, too
  set W := R.family hD.isShellFamily hτ
  set W₂ := R.family hD.isShellFamily hτ'
  have hco : ∀ U f, W.IsEquation U f → ∀ p ∈ (univ : Set ((ℝ × ℝ) × R3)), id p ∈ U →
      id p ∈ W.carrier → Function.Surjective (fderiv ℝ (f ∘ id) p) := fun U f hf p _ hp hc =>
    (W.isEquation' U f hf).2.2.2 p ⟨hp, hc⟩
  set W₁ : LevelFamily (ℝ × ℝ) := W.comap univ isOpen_univ id contDiff_id.contDiffOn
    (W.dom ∩ W₂.dom) (W.isOpen_dom'.inter W₂.isOpen_dom') (fun _ _ hp => hp.1) hco
    fun K hK hKc => by simpa using W.proper' K (hK.trans inter_subset_left) hKc
  set γ : ℝ → ℝ × ℝ := fun t => (0, restProfile t)
  have tγ : W.IsTransversal γ := isTransversal_restProfile hD.isShellFamily hτ I0 hq
  have tγ' : W₂.IsTransversal γ := isTransversal_restProfile hD.isShellFamily hτ' I0 hq'
  have tγ₁ : W₁.IsTransversal γ := ⟨tγ.1, tγ.2.1, fun t => ⟨tγ.2.2.1 t, tγ'.2.2.1 t⟩, by
    rintro _ _ ⟨U, f, hf, rfl, rfl⟩ z ⟨⟨-, hU⟩, -, hc⟩
    exact tγ.2.2.2 U f hf z ⟨hU, hc⟩⟩
  have hA : ∀ u ∈ (univ : Set ℝ), ∀ p ∈ W₁.dom, ∀ y, (p, y) ∈ W₁.carrier → (u, y) ∈ G.source := by
    rintro u - p hp y ⟨-, hy⟩
    refine (hGσ fun e => hp.2.2.2 ?_).1
    have hy' : D (shellAt (standardChart v y) p.2) ∈ R.cone := ⟨hy.1.2.2, hy.2⟩
    rwa [e] at hy'
  set M := LevelFamily.moved W₁ G univ isOpen_univ hA
  have hT₁ : W₁.IsPathCobordism (L := ⟨_, a.link⟩) (M := ⟨_, b.link⟩) γ T :=
    hTc.congr tγ tγ₁ (LevelFamily.agreeAlong_comap tγ.1 tγ.1 (fun _ _ => mem_univ _)
      fun _ _ => rfl)
  have tM : M.IsTransversal fun t => ((1 : ℝ), γ t) :=
    LevelFamily.isTransversal_moved_const tγ₁ (mem_univ _)
  have hoff : ∀ y t, ((γ t), y) ∈ W.carrier → standardChart v y ≠ w := fun y t hy e =>
    hq' _ (restProfile_mem_Icc t)
      (e ▸ (mem_pulledFamily_iff I0 (restProfile_mem_Icc t)).1 hy)
  -- the second reading is the moved first one
  have hcar : ∀ z, pathPoint (fun t => ((1 : ℝ), γ t)) z ∈ M.carrier ↔
      pathPoint γ z ∈ W₂.carrier := fun z => by
    refine ((LevelFamily.mem_moved_iff (mem_univ _) (tγ₁.2.2.1 z.2)).trans ?_).trans
      (mem_pulledFamily_iff I0 (restProfile_mem_Icc z.2)).symm
    constructor
    · rintro ⟨y, ⟨-, hy⟩, hyz⟩
      obtain ⟨-, e⟩ := hGσ (u := (1 : ℝ)) (hoff y z.2 hy)
      rw [← hyz]
      show D (shellAt (standardChart w _) _) ∈ R.cone
      rw [e]
      exact (mem_pulledFamily_iff I0 (restProfile_mem_Icc z.2)).1 hy
    · intro h
      have hne : standardChart w z.1 ≠ v := fun e =>
        hq _ (restProfile_mem_Icc z.2) (e ▸ h)
      obtain ⟨y, hy⟩ := hτ.2.2.1.ge hne
      have hy' : (γ z.2, y) ∈ W.carrier := (mem_pulledFamily_iff I0 (restProfile_mem_Icc z.2)).2
        (show D (shellAt (standardChart v y) _) ∈ R.cone from hy.symm ▸ h)
      exact ⟨y, ⟨mem_univ _, hy'⟩,
        hτ'.2.1 ((hGσ (hoff y z.2 hy')).2.trans hy)⟩
  have hback : ∀ x, ((1 : ℝ), x) ∈ G.target →
      standardChart v (G.inv (1, x)) = standardChart w x := fun x hx => by
    obtain ⟨hs, he⟩ := G.inv_spec hx
    exact ((hGσ fun e => hs ((hgne _).2 e)).2).symm.trans (congrArg (standardChart w) he)
  have hpull : LevelFamily.IsPulled W₂ γ W₁ γ fun z => (G.inv (1, z.1), z.2) := by
    intro z hz
    have hm := (hcar z).2 hz
    obtain ⟨hd, hmem, -⟩ := LevelFamily.isPulled_moved (W := W₁) (G := G) (hD := isOpen_univ)
      (hA := hA) (r := fun _ => (1 : ℝ)) contDiff_const γ z hm
    refine ⟨hd, hmem, ?_⟩
    rintro _ _ ⟨U, f, hf, rfl, rfl⟩ hU
    have htz : ((1 : ℝ), z.1) ∈ G.target := hm.1
    refine ⟨_, _, ⟨_, _, ⟨U, f, hf, rfl, rfl⟩, rfl, rfl⟩, ⟨mem_univ _, ⟨hU.1.1, ?_, ?_⟩, ?_⟩, ?_⟩
    · show (_, shellAt (standardChart v (G.inv (1, z.1))) _) ∈ shellRegion _
      rw [hback _ htz]
      exact hU.1.2.1
    · show D (shellAt (standardChart v (G.inv (1, z.1))) _) ∈ polarDomain _
      rw [hback _ htz]
      exact hU.1.2.2
    · show polarChart R.chart (D (shellAt (standardChart v (G.inv (1, z.1))) _)) ∈ U
      rw [hback _ htz]
      exact hU.2
    · filter_upwards [(G.isOpen_target.preimage
        (continuous_const.prodMk continuous_fst)).mem_nhds htz] with x hx
      show f (polarChart R.chart (D (shellAt (standardChart w x.1) (γ x.2).2))) =
        f (polarChart R.chart (D (shellAt (standardChart v (G.inv (1, x.1))) (γ x.2).2)))
      rw [hback _ hx]
  have hS' : M.IsPathCobordism (L := ⟨_, a'.link⟩) (M := ⟨_, b'.link⟩)
      (fun t => ((1 : ℝ), γ t)) T' :=
    hTc'.congr tγ' tM (hpull.agreeAlong (LevelFamily.isPulled_moved contDiff_const γ) tγ.1 hcar)
  have hne : ∀ p ∈ T.carrier, g (Knot.stereoInv p.1) ≠ Knot.spherePole := fun p hp e =>
    hoff p.1 p.2 ((Set.ext_iff.1 hTc.1 p).1 hp) ((hgne _).1 e)
  have hcarried : IsCarried (L := ⟨_, a.link⟩) (M := ⟨_, b.link⟩) (L' := ⟨_, a'.link⟩)
      (M' := ⟨_, b'.link⟩) (sweep G fun _ => 1) T T' :=
    ⟨injOn_sweep.mono fun z hz => hne z hz,
      LevelFamily.carrier_sweep (fun _ => mem_univ _) tγ₁.2.2.1 hT₁ hS',
      fun V φ hφ => LevelFamily.isPositiveChart_sweep contDiff_const (fun _ => mem_univ _) tγ₁ tM
        hT₁ hS' (fun z hz => Motion.spaceDet_ofDiffeos_pos hgp (hne z hz)) hφ⟩
  exact hrot hjs hjb hjs' hjb' (v := v) (w := w) hab.1 hab'.1 hab.2.2.1 hab'.2.2.1
    (fun x p hp => by
      rw [hab.2.1]
      exact congrArg (R.bottom ∘ endMap D 0) (Subtype.ext hp.symm))
    (fun x p hp => by
      rw [hab'.2.1]
      exact congrArg (R.bottom ∘ endMap D 0) (Subtype.ext hp.symm))
    (fun x p hp => by
      rw [hab.2.2.2]
      exact congrArg (R.top ∘ endMap D 1) (Subtype.ext hp.symm))
    (fun x p hp => by
      rw [hab'.2.2.2]
      exact congrArg (R.top ∘ endMap D 1) (Subtype.ext hp.symm))
    (g := g) (fun p => rfl) (isImageCobordism_of_carried hne hcarried)

/-- **Any two readings of one map of the shell agree.** -/
theorem agree_of_readings (hM : HasLinkMaps N k) (hP : HasChartPaths)
    (hind : IsPathIndependent N k) {q q' : S₃} {τ τ' : R3 → S₃} {a a' : LinkChart X}
    {b b' : LinkChart Y} {T : Knot.LinkCobordism a.link b.link}
    {T' : Knot.LinkCobordism a'.link b'.link}
    (hT : R.IsShellReading D q τ T) (hT' : R.IsShellReading D q' τ' T') : Agree N k T T' := by
  have hD := hT.1
  obtain ⟨c, d, U, hU⟩ := exists_isShellReading (R := R) hD (isSphereChart_standardChart q)
    hT.2.2.1
  obtain ⟨c', d', U', hU'⟩ := exists_isShellReading (R := R) hD (isSphereChart_standardChart q')
    hT'.2.2.1
  exact Agree.trans hM hP hind (agree_of_same_point hM hP hind hT hU)
    (Agree.trans hM hP hind (agree_of_standardCharts hrot hU hU')
      (agree_of_same_point hM hP hind hU' hT'))

end ShellFrame

end FloerLinks.Ball

end
