/-
Strips along families of framed curves, on the side of the framing.
-/
import Canon.Bridge.Proofs.Skein.Marked.Crossing
import Canon.Lemmas.Links2.Proofs.StatedTangle.Curves
import Canon.Lemmas.Links2.Proofs.StatedTangle.Motions

/-!
# Strips along families of framed curves

A smooth family of framed curves with the properties of a tangle is the family of core lines of a
smooth family of germs of bands, whose velocities across the bands lie on the same side as the
framings.  The bands are swept out by a motion of the surface which spans at the points of the
curves; its coefficients are chosen by partitions of unity, first for a field transversal to the
framing, then for one transversal to that field.  They are vertical at the ends, and over any
closed set over which the framings point upwards.

## Main definitions and results

* `Published2.Links.StatedTangle.exists_periodic_selection_prod`: smooth periodic selections.
* `Published2.Links.StatedTangle.familyStrip`: the strips along a family of curves.
* `Published2.Links.StatedTangle.exists_sideCoeff`: coefficients on the side of a framing.
* `Published2.Links.StatedTangle.isTangleGermFamily_familyStrip`: when the strips are germs of bands.
* `Published2.Links.StatedTangle.exists_isTangleGermFamily_strips`: the family of germs of bands.
* `Published2.Links.StatedTangle.exists_isTangleGermFamily_vertical`: the same with vertical bands
  over a closed set.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

/-! ### Smooth selections with a parameter -/

/-- **Smooth periodic selections with a parameter.**  From convex sets `C (u, t)` of period `b` in
`t`, which are locally nonempty in common, one can choose smoothly and with period `b` in `t`.  For
`b = 0` the periods are no condition. -/
theorem exists_periodic_selection_prod {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (b : ℝ)
    {C : ℝ × ℝ → Set W} (hC : ∀ z, Convex ℝ (C z)) (hper : ∀ u t, C (u, t + b) = C (u, t))
    (h : ∀ z, ∃ c, ∀ᶠ y in 𝓝 z, c ∈ C y) :
    ∃ f : ℝ × ℝ → W, ContDiff ℝ ∞ f ∧ (∀ u t, f (u, t + b) = f (u, t)) ∧ ∀ z, f z ∈ C z := by
  rcases eq_or_ne b 0 with rfl | hb
  · obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := (⊤ : ℕ∞))
      𝓘(ℝ, ℝ × ℝ) hC h
    exact ⟨f, contMDiff_iff_contDiff.1 f.contMDiff, fun u t => by rw [add_zero], hf⟩
  have h0 : 2 * Real.pi / b ≠ 0 := div_ne_zero Real.two_pi_pos.ne' hb
  set e : ℝ × ℝ → ℝ × Circle := fun p => (p.1, Circle.exp (p.2 * (2 * Real.pi / b))) with he
  have heo : IsOpenMap e :=
    IsOpenMap.id.prodMap (isLocalHomeomorph_circleExp.isOpenMap.comp
      (Homeomorph.mulRight₀ _ h0).isOpenMap)
  have hes : Surjective e := Surjective.prodMap surjective_id
    (Circle.exp_surjective.comp (Homeomorph.mulRight₀ _ h0).surjective)
  have hfib : ∀ p q, e p = e q → C p = C q := by
    rintro ⟨u, t⟩ ⟨u', t'⟩ hpq
    obtain ⟨rfl, h2⟩ : u = u' ∧ _ := Prod.ext_iff.1 hpq
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h2
    have hp : Periodic (fun t => C (u, t)) b := hper u
    have e1 : t = t' + k * b := by
      field_simp at hk
      rw [hk, mul_comm]
    rw [e1]
    exact hp.int_mul k t'
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := (⊤ : ℕ∞))
    (𝓘(ℝ).prod (𝓡 1)) (M := ℝ × Circle) (t := fun q => {c | ∀ p, e p = q → c ∈ C p})
    (fun q c hc d hd α β hα hβ hαβ p hp => hC p (hc p hp) (hd p hp) hα hβ hαβ) fun q => by
      obtain ⟨p, rfl⟩ := hes q
      obtain ⟨c, hc⟩ := h p
      refine ⟨c, mem_of_superset (heo.image_mem_nhds hc) ?_⟩
      rintro _ ⟨p', hp', rfl⟩ p'' hpp
      exact (hfib _ _ hpp).symm ▸ hp'
  refine ⟨g ∘ e, contMDiff_iff_contDiff.1 (g.contMDiff.comp ?_), fun u t => ?_,
    fun z => hg (e z) z rfl⟩
  · exact contDiff_fst.contMDiff.prodMk
      (contMDiff_circleExp.comp (contDiff_snd.mul contDiff_const).contMDiff)
  · simp [he, add_mul, Circle.exp_add, mul_div_cancel₀ _ hb]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : V × F → F}

/-! ### Strips along families of curves -/

/-- The strips across the curves of a family `G` with the coefficients `f`. -/
def familyStrip (P : V × F → F) (f : ℝ × ℝ → V × ℝ) (G : ℝ × ℝ → FramedPoint F) (u : ℝ) :
    ℝ × ℝ → F × ℝ :=
  moved P (fun t => f (u, t)) (fun _ => 0) 0 ((fun t => (G (u, t)).proj) ∘ Prod.fst)

theorem familyStrip_apply (P : V × F → F) (f : ℝ × ℝ → V × ℝ) (G : ℝ × ℝ → FramedPoint F)
    (u t s : ℝ) : familyStrip P f G u (t, s) =
      (P (s • (f (u, t)).1, (G (u, t)).proj.1), (G (u, t)).proj.2 + s * (f (u, t)).2) := by
  simp [familyStrip, moved, pushMap]

theorem familyStrip_zero (hP : IsMotion P) (f : ℝ × ℝ → V × ℝ) (G : ℝ × ℝ → FramedPoint F)
    (u t : ℝ) : familyStrip P f G u (t, 0) = (G (u, t)).proj := by
  rw [familyStrip_apply, zero_smul, hP.zero, zero_mul, add_zero]

theorem contMDiffOn_familyStrip (hP : IsMotion P) {f : ℝ × ℝ → V × ℝ} (hf : ContDiff ℝ ∞ f)
    {G : ℝ × ℝ → FramedPoint F} {D : Set ℝ}
    (hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (fun z => (G z).proj) (univ ×ˢ D)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞
      (fun q : ℝ × ℝ × ℝ => familyStrip P f G q.1 q.2) (univ ×ˢ (D ×ˢ univ)) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.1) := by fun_prop
  refine (contMDiff_pushMap hP).comp_contMDiffOn (ContMDiffOn.prodMk ?_
    (hG.comp h1.contMDiff.contMDiffOn fun q hq => ⟨mem_univ _, hq.2.1⟩))
  refine (((contDiff_const.mul ((contDiff_snd.comp contDiff_snd).sub contDiff_const)).smul
    (hf.comp h1)).contMDiff).contMDiffOn

section Loop

variable {f : ℝ × ℝ → V × ℝ} {G : ℝ × ℝ → FramedPoint F} (hP : IsMotion P)
  (hf : ContDiff ℝ ∞ f)

include hP hf

/-- The velocity along the strip of a family of closed curves is that of the curve. -/
theorem loopVel_familyStrip
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ fun z => (G z).proj) (u t : ℝ) :
    loopVel (familyStrip P f G u) (t, 0) =
      curveVelocity thickeningModel (fun x => (G (u, x)).proj) t := by
  have h := contMDiffOn_familyStrip hP hf (D := univ) (by simpa using hG.contMDiffOn)
  refine (curveVelocity_of_core ?_ (fun x => (familyStrip_zero hP f G u x).symm) t).symm
  rw [← contMDiffOn_univ]
  exact h.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun p _ => by simp

/-- The velocity across the strip of a family of closed curves. -/
theorem loopAcross_familyStrip
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ fun z => (G z).proj) (u t : ℝ) :
    loopAcross (familyStrip P f G u) (t, 0) = (liftVec P (G (u, t)).proj (f (u, t))).vector := by
  have hγ : ContMDiff 𝓘(ℝ) thickeningModel ∞ fun x => (G (u, x)).proj :=
    hG.comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hfu : ContDiff ℝ ∞ fun x => f (u, x) := hf.comp (contDiff_const.prodMk contDiff_id)
  rw [familyStrip, loopAcross_moved hP hfu 0 (hγ.comp contDiff_fst.contMDiff),
    loopAcross_comp_fst hγ, zero_add, sub_zero, one_smul]
  rfl

end Loop

section Arc

variable {f : ℝ × ℝ → V × ℝ} {G : ℝ × ℝ → FramedPoint F} (hP : IsMotion P)
  (hf : ContDiff ℝ ∞ f)

include hP hf

/-- The velocity along the strip of a family of arcs is that of the arc. -/
theorem bandVel_familyStrip
    (hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (fun z => (G z).proj) (univ ×ˢ Icc 0 1))
    (u : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    bandVel (familyStrip P f G u) (t, 0) = arcVelocity (fun x => (G (u, x)).proj) t := by
  have h : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (familyStrip P f G u) bandRect :=
    (contMDiffOn_familyStrip hP hf hG).comp
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      fun p hp => ⟨mem_univ _, hp.1, mem_univ _⟩
  rw [← arcVelocity_core h ht]
  simp only [familyStrip_zero hP]

/-- The velocity across the strip of a family of arcs. -/
theorem bandAcross_familyStrip
    (hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (fun z => (G z).proj) (univ ×ˢ Icc 0 1))
    (u : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    bandAcross (familyStrip P f G u) (t, 0) = (liftVec P (G (u, t)).proj (f (u, t))).vector := by
  have hγ : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ (fun x => (G (u, x)).proj) (Icc 0 1) :=
    hG.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun x hx => ⟨mem_univ _, hx⟩
  have hp : (t, (0 : ℝ)) ∈ bandRect := ⟨ht, by norm_num, zero_le_one⟩
  have hfu : ContDiff ℝ ∞ fun x => f (u, x) := hf.comp (contDiff_const.prodMk contDiff_id)
  refine (bandAcross_moved hP hfu (L := fun _ => 0) contDiff_const 0
    (hγ.comp contDiff_fst.contMDiff.contMDiffOn fun p hp => hp.1) hp).trans ?_
  rw [bandAcross_comp_fst hγ hp, zero_add, sub_zero, one_smul]
  rfl

end Arc

/-! ### Coefficients on the side of a framing -/

section Coeff

variable [IsManifold (𝓡∂ 2) ∞ F] (o : ManifoldOrientation (𝓡∂ 2) F)

/-- **Coefficients on the side of a framing.**  Along a family of curves with the velocities `A`
and the framings `W`, given over `D`, there are smooth coefficients of a spanning motion whose
velocity is on the same side of a strip along the curves as the framing.  Over a closed set `E`
that contains the ends, where the framing points upwards, they are vertical. -/
theorem exists_sideCoeff (hP : IsMotion P) (b : ℝ) {D E : Set (ℝ × ℝ)} (hD : IsClosed D)
    (hE : IsClosed E) (hDb : ∀ u t, (u, t + b) ∈ D ↔ (u, t) ∈ D)
    (hEb : ∀ u t, (u, t + b) ∈ E ↔ (u, t) ∈ E) {A W : ℝ × ℝ → FramedPoint F}
    (hA : ContinuousOn A D) (hW : ContinuousOn W D) (hAW : ∀ z, (W z).proj = (A z).proj)
    (hAb : ∀ u t, A (u, t + b) = A (u, t)) (hWb : ∀ u t, W (u, t + b) = W (u, t))
    (hspan : ∀ z ∈ D, IsSpanningAt P (A z).proj.1)
    (hind : ∀ z ∈ D, LinearIndependent ℝ ![(A z).vector, (W z).vector])
    (hbd : ∀ z ∈ D, (𝓡∂ 2).IsBoundaryPoint (A z).proj.1 → z ∈ E ∧ (A z).vector.1 0 ≠ 0)
    (hup : ∀ z ∈ D, z ∈ E → ∃ k > (0 : ℝ), (W z).vector = (0, k)) :
    ∃ f : ℝ × ℝ → V × ℝ, ContDiff ℝ ∞ f ∧ (∀ u t, f (u, t + b) = f (u, t)) ∧
      (∀ z ∈ D, z ∈ E → (f z).1 = 0 ∧ 0 < (f z).2) ∧ ∀ z ∈ D, ∃ w : Vec3,
        0 < vol o (A z).proj.1 (A z).vector w (liftVec P (A z).proj (f z)).vector ∧
        0 < vol o (A z).proj.1 (A z).vector w (W z).vector := by
  have hproj : ContinuousOn (fun z => (A z).proj) D :=
    (FiberBundle.continuous_proj _ _).comp_continuousOn hA
  have hlift : Continuous fun z : (F × ℝ) × (V × ℝ) => liftVec P z.1 z.2 :=
    (contMDiff_liftVec hP).continuous
  have hint : ∀ z ∈ D, z ∉ E → (𝓡∂ 2).IsInteriorPoint (A z).proj.1 := fun z hz hzE =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h => hzE (hbd z hz h).1
  -- first a field transversal to the framing
  obtain ⟨g, hg, hgb, hgC⟩ := exists_periodic_selection_prod (W := V × ℝ) b
    (C := fun z => {c | z ∈ D → c ∈ {c : V × ℝ | 0 < vol o (A z).proj.1 (A z).vector
      (pushVec P (A z).proj.1 c.1, c.2) (W z).vector}})
    (fun z c hc d hd α β hα hβ hαβ hz =>
      convex_setOf_vol_middle_pos o P _ _ _ (hc hz) (hd hz) hα hβ hαβ)
    (fun u t => by simp only [hDb, hAb, hWb]) fun z => by
      by_cases hz : z ∈ D
      swap
      · exact ⟨0, mem_of_superset (hD.isOpen_compl.mem_nhds hz) fun y hy h => absurd h hy⟩
      obtain ⟨c, hc⟩ : ∃ c : V × ℝ, 0 < vol o (A z).proj.1 (A z).vector
          (pushVec P (A z).proj.1 c.1, c.2) (W z).vector := by
        rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint (A z).proj.1 with h | h
        · exact exists_coeff_of_isInteriorPoint o h (hspan z hz) (hind z hz)
        · obtain ⟨hzE, h1⟩ := hbd z hz h
          obtain ⟨k, hk, h2⟩ := hup z hz hzE
          obtain ⟨c, -, hc⟩ := exists_coeff_of_isBoundaryPoint o hP h (hspan z hz) h1 hk.ne'
          exact ⟨c, h2 ▸ hc⟩
      exact ⟨c, eventually_nhdsWithin_iff.1 (eventually_vol_middle_pos o hP (hA z hz) (hW z hz)
        (fun y _ => hAW y) c hc)⟩
  -- then a field transversal to that one, on the side of the framing
  have hB : ContinuousOn (fun z => liftVec P (A z).proj (g z)) D :=
    hlift.comp_continuousOn (hproj.prodMk hg.continuous.continuousOn)
  have hconv : ∀ z, Convex ℝ {c : V × ℝ | 0 < vol o (A z).proj.1 (A z).vector
      (liftVec P (A z).proj (g z)).vector (liftVec P (A z).proj c).vector} := fun z => by
    simpa only [one_mul] using convex_setOf_vol_liftVec_pos o P (A z).proj (A z).vector
      (liftVec P (A z).proj (g z)).vector 1
  have e1 : ∀ r : ℝ, ((0, r) : Vec3) = r • ((0, 1) : Vec3) := fun r => by simp
  have e2 : ∀ z (r : ℝ), (liftVec P (A z).proj ((0, r) : V × ℝ)).vector = (0, r) := fun z r =>
    Prod.ext (map_zero _) rfl
  have hone : ∀ z ∈ D, z ∈ E → 0 < vol o (A z).proj.1 (A z).vector
      (liftVec P (A z).proj (g z)).vector (0, 1) := fun z hz hzE => by
    obtain ⟨k, hk, h⟩ := hup z hz hzE
    have h' : 0 < vol o _ _ (liftVec P (A z).proj (g z)).vector (W z).vector := hgC z hz
    rw [h, e1, vol_smul_right] at h'
    exact (pos_iff_pos_of_mul_pos h').1 hk
  obtain ⟨f, hf, hfb, hfC⟩ := exists_periodic_selection_prod (W := V × ℝ) b
    (C := fun z => {c | (z ∈ D → c ∈ {c : V × ℝ | 0 < vol o (A z).proj.1 (A z).vector
      (liftVec P (A z).proj (g z)).vector (liftVec P (A z).proj c).vector}) ∧ (z ∈ E → c.1 = 0)})
    (fun z c hc d hd α β hα hβ hαβ => ⟨fun hz => hconv z (hc.1 hz) (hd.1 hz) hα hβ hαβ,
      fun hz => by simp [hc.2 hz, hd.2 hz]⟩)
    (fun u t => by simp only [hDb, hEb, hAb, hgb]) fun z => by
      by_cases hz : z ∈ D
      swap
      · exact ⟨0, mem_of_superset (hD.isOpen_compl.mem_nhds hz) fun y hy =>
          ⟨fun h => absurd h hy, fun _ => rfl⟩⟩
      have key : ∀ c : V × ℝ, 0 < vol o (A z).proj.1 (A z).vector
          (liftVec P (A z).proj (g z)).vector (liftVec P (A z).proj c).vector →
          ∀ᶠ y in 𝓝 z, y ∈ D → 0 < vol o (A y).proj.1 (A y).vector
            (liftVec P (A y).proj (g y)).vector (liftVec P (A y).proj c).vector := fun c hc =>
        eventually_nhdsWithin_iff.1 (eventually_vol_pos o (hA z hz) (hB z hz)
          (C := fun y => liftVec P (A y).proj c)
          (hlift.comp_continuousOn (hproj.prodMk continuousOn_const) z hz)
          (fun _ _ => rfl) (fun _ _ => rfl) hc)
      by_cases hzE : z ∈ E
      · exact ⟨(0, 1), (key (0, 1) ((e2 z 1).symm ▸ hone z hz hzE)).mono fun y hy =>
          ⟨hy, fun _ => rfl⟩⟩
      · obtain ⟨v, hv⟩ := (hspan z hz).1 (hint z hz hzE) (W z).vector.1
        have e : (liftVec P (A z).proj (v, (W z).vector.2)).vector = (W z).vector :=
          Prod.ext hv rfl
        refine ⟨(v, (W z).vector.2), ?_⟩
        filter_upwards [key _ (e.symm ▸ hgC z hz), hE.isOpen_compl.mem_nhds hzE] with y hy hyE
        exact ⟨hy, fun h => absurd h hyE⟩
  refine ⟨f, hf, hfb, fun z hz hzE => ⟨(hfC z).2 hzE, ?_⟩, fun z hz =>
    ⟨(liftVec P (A z).proj (g z)).vector, (hfC z).1 hz, hgC z hz⟩⟩
  have h : 0 < vol o _ _ _ (liftVec P (A z).proj (f z)).vector := (hfC z).1 hz
  rw [show f z = (0, (f z).2) from Prod.ext ((hfC z).2 hzE) rfl, e2, e1, vol_smul_right] at h
  exact (pos_iff_pos_of_mul_pos h).2 (hone z hz hzE)

variable {S : Set (F × ℝ)} (hS : IsClosed S) {G : ℝ × ℝ → FramedPoint F}

include hS

/-- **Coefficients along a family of framed loops**, on the side of the framing, and vertical over
a closed set over which the framing points upwards. -/
theorem exists_loopCoeff (hP : IsMotion P)
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ G) (hper : ∀ u t, G (u, t + 1) = G (u, t))
    (hspan : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, IsSpanningAt P (G (u, t)).proj.1)
    (hint : ∀ u t, (𝓡∂ 2).IsInteriorPoint (G (u, t)).proj.1)
    (hind : ∀ u t, LinearIndependent ℝ
      ![(curveVelocity thickeningModel (fun x => (G (u, x)).proj) t : Vec3), (G (u, t)).vector])
    (hup : ∀ u t, (G (u, t)).proj ∈ S → ∃ k > (0 : ℝ), (G (u, t)).vector = (0, k)) :
    ∃ f : ℝ × ℝ → V × ℝ, ContDiff ℝ ∞ f ∧ (∀ u t, f (u, t + 1) = f (u, t)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t, (G (u, t)).proj ∈ S → (f (u, t)).1 = 0 ∧ 0 < (f (u, t)).2) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ∃ w : Vec3,
        0 < vol o (G (u, t)).proj.1 (curveVelocity thickeningModel (fun x => (G (u, x)).proj) t) w
          (liftVec P (G (u, t)).proj (f (u, t))).vector ∧
        0 < vol o (G (u, t)).proj.1 (curveVelocity thickeningModel (fun x => (G (u, x)).proj) t) w
          (G (u, t)).vector := by
  have hp : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ fun z => (G z).proj :=
    (Bundle.contMDiff_proj _).comp hG
  have hpu : ∀ u, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞
      ((fun x => (G (u, x)).proj) ∘ Prod.fst) := fun u =>
    hp.comp (contDiff_const.prodMk contDiff_fst).contMDiff
  have hvel : ∀ u t, (curveVelocity thickeningModel (fun x => (G (u, x)).proj) t : Vec3) =
      loopVel ((fun x => (G (u, x)).proj) ∘ Prod.fst) (t, 0) := fun u t =>
    curveVelocity_of_core (hpu u) (fun _ => rfl) t
  have hA : Continuous fun z : ℝ × ℝ => (⟨(G z).proj,
      loopVel ((fun x => (G (z.1, x)).proj) ∘ Prod.fst) (z.2, 0)⟩ : FramedPoint F) :=
    (contMDiff_loopDir (C := fun u => (fun x => (G (u, x)).proj) ∘ Prod.fst)
      (hp.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contMDiff)
      (q := fun z => (z.1, z.2, 0)) (by fun_prop) (1, 0)).continuous
  have hpp : ∀ u t, (G (u, t + 1)).proj = (G (u, t)).proj := fun u t => by rw [hper]
  obtain ⟨f, hf, hfp, hfS, hpos⟩ := exists_sideCoeff o hP 1 (D := Icc 0 1 ×ˢ univ)
    (E := (fun z => (G z).proj) ⁻¹' S) (isClosed_Icc.prod isClosed_univ)
    (hS.preimage hp.continuous) (by simp) (fun u t => by simp only [mem_preimage, hpp])
    hA.continuousOn hG.continuous.continuousOn (fun _ => rfl)
    (fun u t => MarkedBridge.framedPoint_ext (hpp u t)
      (mfderiv_band_add_one (hpu u) (fun s _ => hpp u s) (t, 0) (1, 0))) hper
    (fun z hz => hspan z.1 hz.1 z.2) (fun z _ => by rw [← hvel] at *; exact hind z.1 z.2)
    (fun z _ h => absurd (hint z.1 z.2) (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 h))
    (fun z _ h => hup z.1 z.2 h)
  refine ⟨f, hf, hfp, fun u hu t h => hfS (u, t) ⟨hu, mem_univ _⟩ h, fun u hu t => ?_⟩
  rw [hvel]
  exact hpos (u, t) ⟨hu, mem_univ _⟩

/-- **Coefficients along a family of framed arcs**, on the side of the framing, and vertical over
a closed set over which the framing points upwards and which contains the ends. -/
theorem exists_arcCoeff (hP : IsMotion P)
    (hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ G (univ ×ˢ Icc 0 1))
    (hspan : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, IsSpanningAt P (G (u, t)).proj.1)
    (hint : ∀ u, ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (G (u, t)).proj.1)
    (htr : ∀ u b, (arcVelocity (fun x => (G (u, x)).proj) (endTime b)).1 0 ≠ 0)
    (hind : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![arcVelocity (fun x => (G (u, x)).proj) t, (G (u, t)).vector])
    (hend : ∀ u b, (G (u, endTime b)).proj ∈ S)
    (hup : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, (G (u, t)).proj ∈ S →
      ∃ k > (0 : ℝ), (G (u, t)).vector = (0, k)) :
    ∃ f : ℝ × ℝ → V × ℝ, ContDiff ℝ ∞ f ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (G (u, t)).proj ∈ S →
        (f (u, t)).1 = 0 ∧ 0 < (f (u, t)).2) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : Vec3,
        0 < vol o (G (u, t)).proj.1 (arcVelocity (fun x => (G (u, x)).proj) t) w
          (liftVec P (G (u, t)).proj (f (u, t))).vector ∧
        0 < vol o (G (u, t)).proj.1 (arcVelocity (fun x => (G (u, x)).proj) t) w
          (G (u, t)).vector := by
  have hp : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (fun z => (G z).proj) (univ ×ˢ Icc 0 1) :=
    (Bundle.contMDiff_proj _).comp_contMDiffOn hG
  have hvel : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, arcVelocity (fun x => (G (u, x)).proj) t =
      bandVel ((fun x => (G (u, x)).proj) ∘ Prod.fst) (t, 0) := fun u t ht =>
    arcVelocity_core (a := (fun x => (G (u, x)).proj) ∘ Prod.fst)
      (hp.comp (contDiff_const.prodMk contDiff_fst).contMDiff.contMDiffOn
        fun p hp => ⟨mem_univ _, hp.1⟩) ht
  have hD : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ univ ×ˢ Icc 0 1 := prod_mono_left (subset_univ _)
  have hA : ContinuousOn (fun z : ℝ × ℝ => (⟨(G z).proj,
      bandVel ((fun x => (G (z.1, x)).proj) ∘ Prod.fst) (z.2, 0)⟩ : FramedPoint F))
      (univ ×ˢ Icc 0 1) :=
    (contMDiffOn_bandDir (A := fun u => (fun x => (G (u, x)).proj) ∘ Prod.fst)
      (hp.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contMDiff.contMDiffOn
        fun q hq => ⟨mem_univ _, hq.2.1⟩)
      (q := fun z : ℝ × ℝ => (z.1, z.2, 0)) (by fun_prop)
      (fun z hz => ⟨hz.2, by norm_num, zero_le_one⟩) (1, 0)).continuousOn
  obtain ⟨f, hf, -, hfS, hpos⟩ := exists_sideCoeff o hP 0 (D := Icc 0 1 ×ˢ Icc 0 1)
    (E := univ ×ˢ Icc 0 1 ∩ (fun z => (G z).proj) ⁻¹' S) (isClosed_Icc.prod isClosed_Icc)
    (hp.continuousOn.preimage_isClosed_of_isClosed (isClosed_univ.prod isClosed_Icc) hS)
    (by simp) (by simp) (hA.mono hD)
    (hG.continuousOn.mono hD) (fun _ => rfl) (fun u t => by rw [add_zero]) (by simp)
    (fun z hz => hspan z.1 hz.1 z.2 hz.2)
    (fun z hz => by
      have := hind z.1 z.2 hz.2
      rwa [hvel z.1 z.2 hz.2] at this)
    (fun z hz h => by
      obtain ⟨u, t⟩ := z
      obtain ⟨b, rfl⟩ : ∃ b, endTime b = t := by
        by_contra! hne
        exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 h
          (hint u t ⟨hz.2.1.lt_of_ne (hne false), hz.2.2.lt_of_ne' (hne true)⟩)
      have := htr u b
      rw [hvel u _ hz.2] at this
      exact ⟨⟨⟨mem_univ _, hz.2⟩, hend u b⟩, this⟩)
    (fun z hz h => hup z.1 z.2 hz.2 h.2)
  refine ⟨f, hf, fun u hu t ht h => hfS (u, t) ⟨hu, ht⟩ ⟨⟨mem_univ _, ht⟩, h⟩,
    fun u hu t ht => ?_⟩
  rw [hvel u t ht]
  exact hpos (u, t) ⟨hu, ht⟩

end Coeff

/-! ### The strips of a family of framed curves -/

section Family

variable [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F) {n m : ℕ}
  {Φ : Fin n → ℝ × ℝ → FramedPoint F} {Ψ : Fin m → ℝ × ℝ → FramedPoint F}
  (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Φ i))
  (hΨ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Ψ j) (univ ×ˢ Icc 0 1))
  (h : ∀ u, IsMarkedCurves univ (fun i t => Φ i (u, t)) fun j t => Ψ j (u, t))
  (hh : ∀ u, ∀ p q : Fin m × Bool, p ≠ q →
    SameBoundaryEdge (Ψ p.1 (u, endTime p.2)).proj.1 (Ψ q.1 (u, endTime q.2)).proj.1 →
    (Ψ p.1 (u, endTime p.2)).proj.2 ≠ (Ψ q.1 (u, endTime q.2)).proj.2)

include hΦ hΨ h hh

omit [T2Space F] in
/-- **The strips of a family of framed curves are germs of bands** when the velocities across them
are transversal to the curves and point upwards at the ends. -/
theorem isTangleGermFamily_familyStrip (hP : IsMotion P) {f : Fin n → ℝ × ℝ → V × ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hfper : ∀ i u t, f i (u, t + 1) = f i (u, t))
    (hfpos : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, ∃ w : Vec3, 0 < vol o (Φ i (u, t)).proj.1
      (curveVelocity thickeningModel (fun x => (Φ i (u, x)).proj) t) w
      (liftVec P (Φ i (u, t)).proj (f i (u, t))).vector)
    {g : Fin m → ℝ × ℝ → V × ℝ} (hg : ∀ j, ContDiff ℝ ∞ (g j))
    (hgpos : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : Vec3,
      0 < vol o (Ψ j (u, t)).proj.1 (arcVelocity (fun x => (Ψ j (u, x)).proj) t) w
        (liftVec P (Ψ j (u, t)).proj (g j (u, t))).vector)
    (hgend : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ b,
      (g j (u, endTime b)).1 = 0 ∧ 0 < (g j (u, endTime b)).2) :
    IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary F) (fun u i => familyStrip P (f i) (Φ i) u)
      fun u j => familyStrip P (g j) (Ψ j) u := by
  have hΦp : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ fun z => (Φ i z).proj := fun i =>
    (Bundle.contMDiff_proj _).comp (hΦ i)
  have hΨp : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (fun z => (Ψ j z).proj)
      (univ ×ˢ Icc 0 1) := fun j => (Bundle.contMDiff_proj _).comp_contMDiffOn (hΨ j)
  have hE : ∀ t, t = 0 ∨ t = 1 → ∃ b, endTime b = t := by
    rintro t (rfl | rfl)
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  have hbd : ∀ u j, ∀ t ∈ Icc (0 : ℝ) 1,
      ((𝓡∂ 2).IsBoundaryPoint (Ψ j (u, t)).proj.1 ↔ t = 0 ∨ t = 1) := fun u j t ht => by
    refine ⟨fun hb => ?_, fun ht' => ?_⟩
    · by_contra! hne
      exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
        ((h u).arc_interior j t ⟨ht.1.lt_of_ne' hne.1, ht.2.lt_of_ne hne.2⟩)
    · obtain ⟨b, rfl⟩ := hE t ht'
      exact (h u).end_boundary j b
  set C : ℝ → Fin n → ℝ × ℝ → F × ℝ := fun u i => familyStrip P (f i) (Φ i) u
  set A : ℝ → Fin m → ℝ × ℝ → F × ℝ := fun u j => familyStrip P (g j) (Ψ j) u
  have hC0 : ∀ u i t, C u i (t, 0) = (Φ i (u, t)).proj := fun u i t => familyStrip_zero hP _ _ u t
  have hA0 : ∀ u j t, A u j (t, 0) = (Ψ j (u, t)).proj := fun u j t => familyStrip_zero hP _ _ u t
  have hAend : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j b s, A u j (endTime b, s) =
      ((Ψ j (u, endTime b)).proj.1,
        (Ψ j (u, endTime b)).proj.2 + s * (g j (u, endTime b)).2) := fun u hu j b s => by
    simp only [A, familyStrip_apply, (hgend j u hu b).1, smul_zero, hP.zero]
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) thickeningModel ∞
      fun q : ℝ × ℝ × ℝ => C q.1 i q.2 := fun i => by
    rw [← contMDiffOn_univ]
    simpa using contMDiffOn_familyStrip hP (hf i) (D := univ) (by simpa using (hΦp i).contMDiffOn)
  refine ⟨hsm, fun j => contMDiffOn_familyStrip hP (hg j) (hΨp j), fun u hu =>
    { closed := ⟨fun i => ?_, fun i s t => ?_, fun i s => ?_, fun i j s s' e => ?_, fun i s => ?_⟩
      contMDiffOn := fun j => ?_
      injective_mfderivWithin := fun j t ht => ?_
      arc_injective := fun i j s hs t ht e => ?_
      closed_ne_arc := fun i s j t ht e => ?_
      mem_boundary_iff := fun j t ht s => ?_
      end_vertical := fun j t ht s => ?_
      end_upward := fun j t ht => ?_
      end_height := fun i j s hs t ht e e' => ?_ }⟩
  · exact (hsm i).comp (contDiff_const.prodMk contDiff_id).contMDiff
  · have hper : Φ i (u, s + 1) = Φ i (u, s) := (h u).loops.periodic i s
    simp only [C, familyStrip_apply, hfper, hper]
  · obtain ⟨w, hw⟩ := hfpos i u hu s
    rw [← loopVel_familyStrip hP (hf i) (hΦp i), ← loopAcross_familyStrip hP (hf i) (hΦp i)] at hw
    exact injective_of_linearIndependent_basis _
      (linearIndependent_pair_of_triple (linearIndependent_of_vol_ne_zero o hw.ne'))
  · rw [hC0, hC0] at e
    exact (h u).loops.injective i j s s' e
  · rw [hC0]
    exact isInteriorPoint_prod_real_iff.2 ((h u).loop_interior i s)
  · exact (contMDiffOn_familyStrip hP (hg j) (hΨp j)).comp
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun p hp => ⟨mem_univ _, hp⟩
  · obtain ⟨w, hw⟩ := hgpos j u hu t ht
    rw [← bandVel_familyStrip hP (hg j) (hΨp j) u ht,
      ← bandAcross_familyStrip hP (hg j) (hΨp j) u ht] at hw
    rw [← mfderivWithin_bandRect_eq_strip]
    exact injective_of_linearIndependent_basis _
      (linearIndependent_pair_of_triple (linearIndependent_of_vol_ne_zero o hw.ne'))
  · rw [hA0, hA0] at e
    exact (h u).injective i j s hs t ht e
  · rw [hC0, hA0] at e
    exact (h u).disjoint i j s t ht e
  · simp only [A, familyStrip_apply]
    exact TangleStack.mem_boundary_prod_real_iff.trans
      ((hP.isBoundaryPoint_iff _ _).trans (hbd u j t ht))
  · obtain ⟨b, rfl⟩ := hE t ht
    rw [hAend u hu, hA0]
    exact ⟨rfl, (h u).end_boundary j b⟩
  · obtain ⟨b, rfl⟩ := hE t ht
    have hd : HasDerivAt (fun s : ℝ => (Ψ j (u, endTime b)).proj.2 + s * (g j (u, endTime b)).2)
        (g j (u, endTime b)).2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add (Ψ j (u, endTime b)).proj.2
    simp only [hAend u hu, hd.deriv, (hgend j u hu b).2]
  · obtain ⟨b, rfl⟩ := hE s hs
    obtain ⟨b', rfl⟩ := hE t ht
    rw [hA0, hA0] at e e'
    by_contra hne
    refine hh u (i, b) (j, b') (fun hp => hne ?_) ?_ e'
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hp
      exact ⟨rfl, rfl⟩
    · exact e.ge (mem_connectedComponentIn ((h u).end_boundary j b'))

/-- **Strips with vertical parts.**  A smooth family of framed curves with the properties of a
tangle is the family of core lines of a smooth family of germs of bands, with the velocities across
the bands on the side of the framings.  Over a closed set `W` over which the framings point upwards
the bands are vertical. -/
theorem exists_isTangleGermFamily_vertical {W : Set (F × ℝ)} (hW : IsClosed W)
    (hΦW : ∀ i u t, (Φ i (u, t)).proj ∈ W → ∃ k > (0 : ℝ), (Φ i (u, t)).vector = (0, k))
    (hΨW : ∀ j u, ∀ t ∈ Icc (0 : ℝ) 1, (Ψ j (u, t)).proj ∈ W →
      ∃ k > (0 : ℝ), (Ψ j (u, t)).vector = (0, k)) :
    ∃ (C : ℝ → Fin n → ℝ × ℝ → F × ℝ) (A : ℝ → Fin m → ℝ × ℝ → F × ℝ),
      IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary F) C A ∧
      (∀ u i t, C u i (t, 0) = (Φ i (u, t)).proj) ∧
      (∀ u j, ∀ t ∈ Icc (0 : ℝ) 1, A u j (t, 0) = (Ψ j (u, t)).proj) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, ∃ w : Vec3,
        0 < vol o (C u i (t, 0)).1 (loopVel (C u i) (t, 0)) w (loopAcross (C u i) (t, 0)) ∧
        0 < vol o (C u i (t, 0)).1 (loopVel (C u i) (t, 0)) w (Φ i (u, t)).vector) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : Vec3,
        0 < vol o (A u j (t, 0)).1 (bandVel (A u j) (t, 0)) w (bandAcross (A u j) (t, 0)) ∧
        0 < vol o (A u j (t, 0)).1 (bandVel (A u j) (t, 0)) w (Ψ j (u, t)).vector) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, (Φ i (u, t)).proj ∈ W → ∃ k > (0 : ℝ), ∀ s,
        C u i (t, s) = ((Φ i (u, t)).proj.1, (Φ i (u, t)).proj.2 + s * k)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (Ψ j (u, t)).proj ∈ W → ∃ k > (0 : ℝ), ∀ s,
        A u j (t, s) = ((Ψ j (u, t)).proj.1, (Ψ j (u, t)).proj.2 + s * k) := by
  have hΦp : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ fun z => (Φ i z).proj := fun i =>
    (Bundle.contMDiff_proj _).comp (hΦ i)
  have hΨp : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (fun z => (Ψ j z).proj)
      (univ ×ˢ Icc 0 1) := fun j => (Bundle.contMDiff_proj _).comp_contMDiffOn (hΨ j)
  have hper : ∀ i u t, Φ i (u, t + 1) = Φ i (u, t) := fun i u t => (h u).loops.periodic i t
  have hE : ∀ t, t = 0 ∨ t = 1 → ∃ b, endTime b = t := by
    rintro t (rfl | rfl)
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  have hbd : ∀ u j, ∀ t ∈ Icc (0 : ℝ) 1,
      ((𝓡∂ 2).IsBoundaryPoint (Ψ j (u, t)).proj.1 ↔ t = 0 ∨ t = 1) := fun u j t ht => by
    refine ⟨fun hb => ?_, fun ht' => ?_⟩
    · by_contra! hne
      exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
        ((h u).arc_interior j t ⟨ht.1.lt_of_ne' hne.1, ht.2.lt_of_ne hne.2⟩)
    · obtain ⟨b, rfl⟩ := hE t ht'
      exact (h u).end_boundary j b
  -- a motion which spans at all points of the curves during the time `[0, 1]`
  have hsq : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨N, P, hP, hspan⟩ := exists_motion_spanning o
    (K := (⋃ i, (fun z => (Φ i z).proj.1) '' (Icc 0 1 ×ˢ Icc 0 1)) ∪
      ⋃ j, (fun z => (Ψ j z).proj.1) '' (Icc 0 1 ×ˢ Icc 0 1))
    ((isCompact_iUnion fun i => hsq.image (continuous_fst.comp (hΦp i).continuous)).union
      (isCompact_iUnion fun j => hsq.image_of_continuousOn (continuous_fst.comp_continuousOn
        ((hΨp j).continuousOn.mono (prod_mono_left (subset_univ _))))))
  have hspanl : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, IsSpanningAt P (Φ i (u, t)).proj.1 :=
    fun i u hu t => by
      have hp : Periodic (fun t => Φ i (u, t)) 1 := hper i u
      have e : Φ i (u, t) = Φ i (u, Int.fract t) := by
        rw [Int.fract, ← mul_one (⌊t⌋ : ℝ)]
        exact (hp.sub_int_mul_eq ⌊t⌋).symm
      rw [e]
      exact hspan _ (.inl (mem_iUnion.2 ⟨i, (u, Int.fract t),
        ⟨hu, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, rfl⟩))
  choose f hf hfper hfW hfpos using fun i => exists_loopCoeff o hW hP (hΦ i) (hper i) (hspanl i)
    (fun u t => (h u).loop_interior i t) (fun u t => (h u).loops.independent i t) (hΦW i)
  choose g hg hgW hgpos using fun j => exists_arcCoeff o
    (S := W ∪ Prod.fst ⁻¹' (𝓡∂ 2).boundary F)
    (hW.union (((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).preimage continuous_fst)) hP (hΨ j)
    (fun u hu t ht => hspan _ (.inr (mem_iUnion.2 ⟨j, (u, t), ⟨hu, ht⟩, rfl⟩)))
    (fun u t ht => (h u).arc_interior j t ht) (fun u b => (h u).transverse j b)
    (fun u t ht => (h u).independent j t ht) (fun u b => .inr ((h u).end_boundary j b))
    fun u t ht hS => hS.elim (hΨW j u t ht) fun hb => by
      obtain ⟨b, rfl⟩ := hE t ((hbd u j t ht).1 hb)
      exact (h u).vertical j b
  set C : ℝ → Fin n → ℝ × ℝ → F × ℝ := fun u i => familyStrip P (f i) (Φ i) u
  set A : ℝ → Fin m → ℝ × ℝ → F × ℝ := fun u j => familyStrip P (g j) (Ψ j) u
  have hC0 : ∀ u i t, C u i (t, 0) = (Φ i (u, t)).proj := fun u i t => familyStrip_zero hP _ _ u t
  have hA0 : ∀ u j t, A u j (t, 0) = (Ψ j (u, t)).proj := fun u j t => familyStrip_zero hP _ _ u t
  have hposl : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, ∃ w : Vec3,
      0 < vol o (C u i (t, 0)).1 (loopVel (C u i) (t, 0)) w (loopAcross (C u i) (t, 0)) ∧
      0 < vol o (C u i (t, 0)).1 (loopVel (C u i) (t, 0)) w (Φ i (u, t)).vector :=
    fun u hu i t => by
      rw [hC0, loopVel_familyStrip hP (hf i) (hΦp i), loopAcross_familyStrip hP (hf i) (hΦp i)]
      exact hfpos i u hu t
  have hposa : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : Vec3,
      0 < vol o (A u j (t, 0)).1 (bandVel (A u j) (t, 0)) w (bandAcross (A u j) (t, 0)) ∧
      0 < vol o (A u j (t, 0)).1 (bandVel (A u j) (t, 0)) w (Ψ j (u, t)).vector :=
    fun u hu j t ht => by
      rw [hA0, bandVel_familyStrip hP (hg j) (hΨp j) u ht,
        bandAcross_familyStrip hP (hg j) (hΨp j) u ht]
      exact hgpos j u hu t ht
  have hAS : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      (Ψ j (u, t)).proj ∈ W ∪ Prod.fst ⁻¹' (𝓡∂ 2).boundary F → ∃ k > (0 : ℝ), ∀ s,
        A u j (t, s) = ((Ψ j (u, t)).proj.1, (Ψ j (u, t)).proj.2 + s * k) :=
    fun u hu j t ht hS => by
      obtain ⟨h0, hk⟩ := hgW j u hu t ht hS
      exact ⟨_, hk, fun s => by simp only [A, familyStrip_apply, h0, smul_zero, hP.zero]⟩
  refine ⟨C, A, isTangleGermFamily_familyStrip o hΦ hΨ h hh hP hf hfper
    (fun i u hu t => (hfpos i u hu t).imp fun w hw => hw.1) hg
    (fun j u hu t ht => (hgpos j u hu t ht).imp fun w hw => hw.1)
    (fun j u hu b => hgW j u hu _ (endTime_mem_Icc b) (.inr ((h u).end_boundary j b))), hC0,
    fun u j t _ => hA0 u j t, hposl, hposa, fun u hu i t hiW => ?_,
    fun u hu j t ht hjW => hAS u hu j t ht (.inl hjW)⟩
  obtain ⟨h0, hk⟩ := hfW i u hu t hiW
  exact ⟨_, hk, fun s => by simp only [C, familyStrip_apply, h0, smul_zero, hP.zero]⟩

/-- **A smooth family of framed curves with the properties of a tangle is the family of core lines
of a smooth family of germs of bands**, with the velocities across the bands on the side of the
framings. -/
theorem exists_isTangleGermFamily_strips :
    ∃ (C : ℝ → Fin n → ℝ × ℝ → F × ℝ) (A : ℝ → Fin m → ℝ × ℝ → F × ℝ),
      IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary F) C A ∧
      (∀ u i t, C u i (t, 0) = (Φ i (u, t)).proj) ∧
      (∀ u j, ∀ t ∈ Icc (0 : ℝ) 1, A u j (t, 0) = (Ψ j (u, t)).proj) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, ∃ w : Vec3,
        0 < vol o (C u i (t, 0)).1 (loopVel (C u i) (t, 0)) w (loopAcross (C u i) (t, 0)) ∧
        0 < vol o (C u i (t, 0)).1 (loopVel (C u i) (t, 0)) w (Φ i (u, t)).vector) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : Vec3,
        0 < vol o (A u j (t, 0)).1 (bandVel (A u j) (t, 0)) w (bandAcross (A u j) (t, 0)) ∧
        0 < vol o (A u j (t, 0)).1 (bandVel (A u j) (t, 0)) w (Ψ j (u, t)).vector := by
  obtain ⟨C, A, h1, h2, h3, h4, h5, -⟩ := exists_isTangleGermFamily_vertical o hΦ hΨ h hh
    isClosed_empty (fun _ _ _ h => absurd h (notMem_empty _))
    fun _ _ _ _ h => absurd h (notMem_empty _)
  exact ⟨C, A, h1, h2, h3, h4, h5⟩

end Family

end Published2.Links.StatedTangle
