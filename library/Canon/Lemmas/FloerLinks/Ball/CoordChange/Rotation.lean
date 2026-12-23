/-
Readings whose omitted points differ, related by a rotation of the sphere, agree.
-/
import Canon.Lemmas.FloerLinks.Ball.ChartPaths
import Canon.Lemmas.FloerLinks.Ball.CoordChange.Agree
import Canon.Lemmas.FloerLinks.Ball.CoordChange.LinkTheory
import Canon.Lemmas.FloerLinks.BallCoordinates.EndCharts
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Lasagna.GlTwo.Natural.IsNatural
import Canon.Lemmas.Lasagna.GlTwo.SphereTheoryExistence
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Change of the point left out, at one pair of ends

A point off the link moves to any other along a path off the link, and the rotations that follow
it are a family of diffeomorphisms of the sphere from the identity.  So the comparison of the two
rotated charts is the isomorphism of the last rotation on the homology of the sphere, which is
natural in cobordisms: readings that are images of one another under that rotation agree.

## Main definitions and results

* `FloerLinks.Ball.exists_rotations`: the comparison is the map of a track of rotations.
* `FloerLinks.Ball.comparison_eq_act`: the comparison is the isomorphism of the rotation.
* `FloerLinks.Ball.RotationsAgree`, `FloerLinks.Ball.rotationsAgree`: images under the
  rotation agree.
-/

open FoamCat Knot Set Metric Manifold Lasagna.GlTwo
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean space of four dimensions. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

/-- Stereographic projection turned to leave out a point is a chart of the sphere. -/
theorem isSphereChart_sphereTurn_symm (v : S₃) :
    IsSphereChart v fun x => (Lasagna.Pole.sphereTurn v).symm (stereoInv x) := by
  set R := (Lasagna.Pole.sphereTurn v).symm
  have hR : ContMDiff (𝓡 3) (𝓡 3) ∞ R := R.contMDiff
  refine ⟨hR.comp contMDiff_stereoInv, R.injective.comp stereoInv_injective, ?_,
    (Lasagna.Pole.preserves_sphereTurn v).diffeomorph_symm.comp preserves_stereoInv
      (hR.mdifferentiable (by simp)) (contMDiff_stereoInv.mdifferentiable (by simp))⟩
  show range (R ∘ stereoInv) = {v}ᶜ
  rw [range_comp, range_stereoInv_eq_compl_pole, image_compl_eq (f := R) R.bijective,
    image_singleton, Lasagna.spherePole_eq_pole, ← Lasagna.Pole.sphereTurn_self v]
  simp [R]

/-- The comparison of two rotated charts is the map of the track of a family of rotations from the
identity to the rotation between their points. -/
theorem exists_rotations (hP : HasChartPaths) {X : BallLink} {j : S₃ → X.space}
    (hjs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) (hjb : (sphereOrientation 3).IsBoundary j X.orientation)
    {v w : S₃} {a b : LinkChart X} (hav : a.point = j v) (hbw : b.point = j w)
    (ha : ∀ x, a.toFun x = j ((Lasagna.Pole.sphereTurn v).symm (stereoInv x)))
    (hb : ∀ x, b.toFun x = j ((Lasagna.Pole.sphereTurn w).symm (stereoInv x)))
    {g : S₃ ≃ₘ⟮𝓡 3, 𝓡 3⟯ S₃}
    (hg : g = (Lasagna.Pole.sphereTurn v).symm.trans (Lasagna.Pole.sphereTurn w)) :
    RoundLink.IsImage g (SpaceLink.round ⟨_, a.link⟩) (SpaceLink.round ⟨_, b.link⟩) ∧
      ∃ (G : ℝ → S₃ ≃ₘ⟮𝓡 3, 𝓡 3⟯ S₃) (S : LinkCobordism a.link b.link),
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × S₃ => G q.1 q.2) ∧
        (∀ x, G 0 x = x) ∧ G 1 = g ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ y, (y, t) ∈ S.carrier ↔
          stereoInv y ∈ G t '' (stereoInv '' a.link.carrier)) ∧
        (∃ φ : a.link.Isotopy b.link, S.IsTrackOf φ) ∧
        ∀ {N : ℕ} {k : Type} [CommRing k], IsPathIndependent N k →
          ∀ u, IsComparison (N := N) (k := k) a b u → IsKhRMap N k S u := by
  set Rv := Lasagna.Pole.sphereTurn v
  have hj : Function.Injective j := hjb.2.1.injective
  -- the link in the sphere
  set γ : Fin X.numComponents → ℝ → S₃ := fun i s => Rv.symm (stereoInv (a.link i s))
  have hγe : ∀ i s, j (γ i s) = X.link i s := fun i s => (ha _).symm.trans (a.isLinkInChart'.2 i s)
  have hper : ∀ i, Function.Periodic (γ i) (2 * Real.pi) := fun i s =>
    congrArg (fun y => Rv.symm (stereoInv y)) (a.link.periodic i s)
  have hoff : ∀ {c : LinkChart X} {p : S₃}, c.point = j p → ∀ i s, γ i s ≠ p :=
    fun {c p} hc i s e =>
      c.isChart'.2.1 (mem_iUnion.2 ⟨i, s, by rw [← hγe, e, hc]⟩)
  obtain ⟨v', hv', hv0, hv1, hvoff⟩ := exists_path_off_curves γ
    (fun i => Rv.symm.contMDiff.comp (contMDiff_stereoInv.comp (a.link.contMDiff i)))
    Real.two_pi_pos hper (hoff hav) (hoff hbw)
  set r : ℝ → S₃ := fun t => v' (3 * t - 1)
  have hr : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ r :=
    hv'.comp ((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff
  have hr0 : ∀ t ≤ 1 / 3, r t = v := fun t ht => hv0 _ (by linarith)
  have hr1 : ∀ t, 2 / 3 ≤ t → r t = w := fun t ht => hv1 _ (by linarith)
  let χ : ℝ → EuclideanSpace ℝ (Fin 3) → X.space := fun t x =>
    j ((Lasagna.Pole.sphereTurn (r t)).symm (stereoInv x))
  have hp₁ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
      fun q : ℝ × EuclideanSpace ℝ (Fin 3) => (r q.1, stereoInv q.2) :=
    (hr.comp contMDiff_fst).prodMk (contMDiff_stereoInv.comp contMDiff_snd)
  have hp₂ := Lasagna.Pole.contMDiff_sphereTurn_symm.comp hp₁
  have hpath : BallLink.IsChartPath a b (fun t => j (r t)) χ := by
    refine ⟨hjs.comp hr, hjs.comp hp₂,
      fun t => isChart_comp_sphereChart hjs hjb (isSphereChart_sphereTurn_symm (r t)) fun hm => ?_,
      ⟨1 / 3, by norm_num, fun t ht => ?_⟩, 1 / 3, by norm_num, fun t ht => ?_⟩
    · obtain ⟨i, s, hs⟩ := mem_iUnion.1 hm
      exact hvoff _ i s (hj ((hγe i s).trans hs))
    · simp only [χ, hr0 t ht.le]
      exact ⟨hav.symm, funext fun x => (ha x).symm⟩
    · simp only [χ, hr1 t (by linarith : 2 / 3 ≤ t)]
      exact ⟨hbw.symm, funext fun x => (hb x).symm⟩
  obtain ⟨φ, hφ⟩ := ((hP X a b).2 _ χ hpath).1
  obtain ⟨S, hSφ⟩ := ((hP X a b).2 _ χ hpath).2 φ hφ
  -- the rotations along the path
  let G : ℝ → S₃ ≃ₘ⟮𝓡 3, 𝓡 3⟯ S₃ := fun t => Rv.symm.trans (Lasagna.Pole.sphereTurn (r t))
  have hφG : ∀ t i s, stereoInv (φ.toFun t i s) = G t (stereoInv (a.link i s)) := fun t i s => by
    show _ = Lasagna.Pole.sphereTurn (r t) (γ i s)
    rw [← hj (((hφ t).2 i s).trans (hγe i s).symm), Diffeomorph.apply_symm_apply]
  have hp₃ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) ∞
      fun q : ℝ × S₃ => (r q.1, Rv.symm q.2) :=
    ContMDiff.prodMk (hr.comp contMDiff_fst) (Rv.symm.contMDiff.comp contMDiff_snd)
  have hp₄ := Lasagna.Pole.contMDiff_sphereTurn.comp hp₃
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S₃ => G q.1 q.2 := hp₄
  have hG0 : ∀ x, G 0 x = x := fun x => by simp [G, Rv, hr0 0 (by norm_num)]
  have hG1 : g = G 1 := hg.trans (by simp [G, Rv, hr1 1 (by norm_num)])
  subst hG1
  have hend : φ.toFun 1 = b.link := by
    refine link_eq_of_isLinkInChart b.isChart' ⟨⟨_, b.isChart'⟩, fun i s => ?_⟩ b.isLinkInChart'
    rw [hb, ← hr1 1 (by norm_num)]
    exact (hφ 1).2 i s
  have hI : RoundLink.IsImage (G 1) (SpaceLink.round ⟨_, a.link⟩)
      (SpaceLink.round ⟨_, b.link⟩) := by
    refine ⟨Equiv.refl _, fun _ s => s, fun i => ⟨contDiff_id, fun s => by simp, fun _ => rfl,
      fun s => ?_⟩⟩
    simp only [SpaceLink.round, Link.Isotopy.associatedSphereLink_coe, Equiv.refl_apply]
    rw [← hφG, hend]
  refine ⟨hI, G, S, hG, hG0, rfl, fun t _ y => (hSφ.2 t y).trans ?_, ⟨φ, hSφ⟩,
    fun hind u hu => hu.isKhRMap hind hpath hφ hSφ⟩
  simp only [mem_image, Link.mem_carrier]
  constructor
  · rintro ⟨i, s, rfl⟩
    exact ⟨_, ⟨_, ⟨i, s, rfl⟩, rfl⟩, (hφG t i s).symm⟩
  · rintro ⟨_, ⟨_, ⟨i, s, rfl⟩, rfl⟩, e⟩
    exact ⟨i, s, stereoInv_injective ((hφG t i s).trans e)⟩

variable (N : ℕ) (k : Type) [CommRing k] in
/-- Cobordisms between the links in the standard charts at two points agree when the rotation
between the points carries one to the other. -/
def RotationsAgree : Prop :=
  ∀ {X Y : BallLink} {j : S₃ → X.space}, ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j →
    (sphereOrientation 3).IsBoundary j X.orientation → ∀ {j' : S₃ → Y.space},
    ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j' → (sphereOrientation 3).IsBoundary j' Y.orientation →
    ∀ {v w : S₃} {a b : LinkChart X} {a' b' : LinkChart Y}, a.point = j v → b.point = j w →
    a'.point = j' v → b'.point = j' w →
    (∀ x (p : S₃), (p : E₄) = poleRot v (stereoInv x : E₄) → a.toFun x = j p) →
    (∀ x (p : S₃), (p : E₄) = poleRot w (stereoInv x : E₄) → b.toFun x = j p) →
    (∀ x (p : S₃), (p : E₄) = poleRot v (stereoInv x : E₄) → a'.toFun x = j' p) →
    (∀ x (p : S₃), (p : E₄) = poleRot w (stereoInv x : E₄) → b'.toFun x = j' p) →
    ∀ {T : LinkCobordism a.link a'.link} {T' : LinkCobordism b.link b'.link}
      {g : S₃ ≃ₘ⟮𝓡 3, 𝓡 3⟯ S₃}, (∀ p, (g p : E₄) = (poleRot w).symm (poleRot v (p : E₄))) →
      IsImageCobordism g (L := ⟨_, a.link⟩) (M := ⟨_, a'.link⟩) (L' := ⟨_, b.link⟩)
        (M' := ⟨_, b'.link⟩) T T' → Agree N k T T'

variable {N : ℕ} {k : Type} [Field k] {hN : 2 ≤ N} {hM : HasLinkMaps N k}
  {hS : ∀ n, Lasagna.SphereBlind (linkFunctor hM n)}
  {hT : ∀ n, Lasagna.ForgetsTurns (linkFunctor hM n)}

/-- The comparison of two rotated charts is the isomorphism of the rotation between their
points. -/
theorem comparison_eq_act (B : SphereTheory (linkTheory hM hN hS hT))
    (hind : IsPathIndependent N k) (hP : HasChartPaths) {X : BallLink} {j : S₃ → X.space}
    (hjs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j) (hjb : (sphereOrientation 3).IsBoundary j X.orientation)
    {v w : S₃} {a b : LinkChart X} (hav : a.point = j v) (hbw : b.point = j w)
    (ha : ∀ x, a.toFun x = j ((Lasagna.Pole.sphereTurn v).symm (stereoInv x)))
    (hb : ∀ x, b.toFun x = j ((Lasagna.Pole.sphereTurn w).symm (stereoInv x)))
    {g : S₃ ≃ₘ⟮𝓡 3, 𝓡 3⟯ S₃}
    (hg : g = (Lasagna.Pole.sphereTurn v).symm.trans (Lasagna.Pole.sphereTurn w))
    (hgo : (sphereOrientation 3).Preserves (sphereOrientation 3) g) :
    ∃ hI : RoundLink.IsImage g (SpaceLink.round ⟨_, a.link⟩) (SpaceLink.round ⟨_, b.link⟩),
      ∀ u, IsComparison a b u → ∀ h x,
        u x.1 = (B.act g hgo ⟨_, a.link⟩ ⟨_, b.link⟩ hI h x).1 := by
  obtain ⟨hI, G, S, hG, hG0, hG1, hS', -, hu⟩ := exists_rotations hP hjs hjb hav hbw ha hb hg
  subst hG1
  refine ⟨hI, fun u hc h x => ?_⟩
  have key := B.transport_track' G hG hG0 hgo ⟨_, a.link⟩ ⟨_, b.link⟩ hI S hS' h
    ((B.chart ⟨_, a.link⟩ h).symm x)
  rw [← linkMap_eq hM (hu hind u hc)]
  exact ((congrArg (fun z => ((linkTheory hM hN hS hT).map (L := ⟨_, a.link⟩) (M := ⟨_, b.link⟩)
      S h z).1) ((B.chart ⟨_, a.link⟩ h).apply_symm_apply x)).symm.trans
    (congrArg Subtype.val key).symm)

/-- **Cobordisms that are images of one another under the rotation between the points left out
agree.** -/
theorem rotationsAgree (hN : 2 ≤ N) (hM : HasLinkMaps N k) (hP : HasChartPaths)
    (hind : IsPathIndependent N k) (hS : ∀ n, Lasagna.SphereBlind (linkFunctor hM n))
    (hT : ∀ n, Lasagna.ForgetsTurns (linkFunctor hM n)) : RotationsAgree N k := by
  intro X Y j hjs hjb j' hjs' hjb' v w a b a' b' hav hbw hav' hbw' ha hb ha' hb' T T' g hg himg
  have hg' : g = (Lasagna.Pole.sphereTurn v).symm.trans (Lasagna.Pole.sphereTurn w) :=
    Diffeomorph.ext fun p => Subtype.ext ((hg p).trans rfl)
  have hgo : (sphereOrientation 3).Preserves (sphereOrientation 3) g := hg' ▸
    (Lasagna.Pole.preserves_sphereTurn v).diffeomorph_symm.diffeomorph_trans
      (Lasagna.Pole.preserves_sphereTurn w)
  obtain ⟨B⟩ := nonempty_sphereTheory (linkTheory hM hN hS hT)
  obtain ⟨hI, hX⟩ := comparison_eq_act B hind hP hjs hjb hav hbw (fun x => ha x _ rfl)
    (fun x => hb x _ rfl) hg' hgo
  obtain ⟨hI', hY⟩ := comparison_eq_act B hind hP hjs' hjb' hav' hbw' (fun x => ha' x _ rfl)
    (fun x => hb' x _ rfl) hg' hgo
  intro u u' f f' hu hu' hf hf'
  refine linkKhR_hom_ext fun h x hx => ?_
  have key := congrArg Subtype.val (B.isNatural g hgo ⟨_, a.link⟩ ⟨_, a'.link⟩ ⟨_, b.link⟩
    ⟨_, b'.link⟩ hI hI' T T' himg h ((B.chart ⟨_, a.link⟩ h).symm ⟨x, hx⟩))
  rw [← linkMap_eq hM hf, ← linkMap_eq hM hf', LinearMap.comp_apply, LinearMap.comp_apply,
    hX u hu h ⟨x, hx⟩]
  exact (hY u' hu' h ⟨_, linkMap_mem_column hM T h x hx⟩).trans (Eq.trans
    (congrArg (fun z => (B.act g hgo ⟨_, a'.link⟩ ⟨_, b'.link⟩ hI' h
        ((linkTheory hM hN hS hT).map (L := ⟨_, a.link⟩) (M := ⟨_, a'.link⟩) T h z)).1)
      ((B.chart ⟨_, a.link⟩ h).apply_symm_apply ⟨x, hx⟩).symm) key.symm)

end FloerLinks.Ball

end
