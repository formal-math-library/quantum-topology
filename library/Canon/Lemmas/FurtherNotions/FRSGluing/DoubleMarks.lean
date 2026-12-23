/-
The marked points of the double of a cut world sheet.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Exists
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.GluingUnique.EndNormal
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.PartialLift
import Canon.Lemmas.DefectTQFT.FRS.FlatDouble
import Canon.Lemmas.DefectTQFT.FRS.FoldedData
import Canon.Lemmas.DefectTQFT.FRS.Lift
import Canon.Lemmas.FurtherTheory.FRSGluing.CutMarks
import Canon.Lemmas.FurtherTheory.FRSGluing.DoublePieces
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds

/-!
# The marked points of the double of a cut world sheet

The ribbons of a gluing cobordism run from the marked points of the double of a cut world sheet
off the hemispheres to those of the double of the old sheet, so the pieces of the first double
carry the marked points of the second one and one more at each pole.

## Main results

* `FurtherTheory.FRSGluing.exists_mark_below`: the end of a ribbon of a gluing cobordism.
* `FurtherTheory.FRSGluing.isMarked_of_isFoldedCobordism`: the marked points of pieces that a
  gluing cobordism closes.
* `FurtherTheory.FRSGluing.IsIntervalPieces.exists_equiv`,
  `FurtherTheory.FRSGluing.IsCirclePieces.exists_equiv`: the pieces of the doubles are the caps and
  what the gluing map embeds.
* `FurtherTheory.FRSGluing.IsIntervalPieces.isMarked`,
  `FurtherTheory.FRSGluing.IsCirclePieces.isMarked`: the marked points of the doubles.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Manifold Set Filter
open TensorCat
open DefectTQFT DefectTQFT.FRS
open DefectTQFT.RoundSphere (S2 ofSpace sqLength)
open DefectTQFT.RoundSheets (spacePoint)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheory.FRSGluing

section Cobordism

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}
  {N : DecoratedCobordism S T}

/-- **The end of a ribbon**: a marked point off the closed caps is carried to a marked point of the
same colour. -/
theorem exists_mark_below {q : Icc (0 : ℝ) 1 × S.surface.carrier → N.toBordismB.carrier} {δ : ℝ}
    (h : IsGluingParam P glue N q δ) {m : MarkedPoint C S.surface} (hm : m ∈ S.marks)
    (hmc : m.pt ∉ P.closedCaps) : ∃ p ∈ T.marks, p.pt = glue m.pt ∧ p.colour = m.colour := by
  obtain ⟨ε, hε, hstr⟩ := N.graph.exists_isStraightBelow_outCollar
  set c : ℝ × T.surface.carrier → N.toBordismB.carrier :=
    fun a => N.toBordismB.outCollar (halfLineMk a.1, a.2)
  have hc : Continuous c := N.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
    ((continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd)
  have hZ : IsClosed (c '' (Icc 0 ε ×ˢ (MarkedPoint.pt '' {p ∈ T.marks | p.colour = m.colour}))) :=
    ((isCompact_Icc.prod ((T.finite_marks.subset (sep_subset _ _)).image _).isCompact).image
      hc).isClosed
  have hlim : Tendsto (fun v : ℝ => cylinderLift q (v, m.pt)) (𝓝[<] 1)
      (𝓝 (N.toBordismB.outEnd (glue m.pt))) := by
    have h1 : Continuous fun v : ℝ => cylinderLift q (v, m.pt) :=
      h.continuous.comp (continuous_projIcc.prodMk continuous_const)
    have h2 := (h1.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rwa [cylinderLift, projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one),
      h.outEnd _ fun h' => hmc (P.openCaps_subset_closedCaps h')] at h2
  have hO : N.toBordismB.outCollar '' {a | halfLineCoord a.1 < ε} ∈
      𝓝 (N.toBordismB.outEnd (glue m.pt)) :=
    (IsLocalDiffeomorphAt.map_nhds_eq'
      (N.toBordismB.isLocalDiffeomorph_outCollar (halfLineMk 0, glue m.pt))).ge
        (image_mem_map ((isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
          continuous_const).mem_nhds ((halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε)))
  have hev : ∀ᶠ v in 𝓝[<] (1 : ℝ), cylinderLift q (v, m.pt) ∈
      c '' (Icc 0 ε ×ˢ (MarkedPoint.pt '' {p ∈ T.marks | p.colour = m.colour})) := by
    filter_upwards [Ioo_mem_nhdsLT one_pos, hlim.eventually_mem hO] with v hv hvO
    have hz := h.figure_fst_eq.ge (mem_iUnion₂.2 ⟨m, hm, mem_iUnion₂.2
      ⟨v, ⟨hv, fun _ ⟨a, ha⟩ => hmc (ha ▸ P.cap_mem_closedCaps a.1 (pole_mem a.2))⟩,
        1, one_pos, 1, one_pos, 0, rfl⟩⟩)
    obtain ⟨p, hp, t, ht, α, -, β, -, κ, e⟩ := mem_ribbonsOver_iff.1 (hstr.2.1.le ⟨hz, hvO⟩)
    exact ⟨(-outward true * t, p.pt), ⟨Ioo_subset_Icc_self ht, p,
      ⟨hp, (congrArg (fun z => z.2.2.2) e).symm⟩, rfl⟩, (congrArg Sigma.fst e).symm⟩
  obtain ⟨a, ⟨-, p, ⟨hp, hcol⟩, hpa⟩, ha⟩ := hZ.mem_of_tendsto hlim hev
  exact ⟨p, hp, hpa.trans (congrArg Prod.snd (N.toBordismB.injective_outCollar ha)), hcol⟩

/-- The differentials of the two maps of a hemisphere agree along the sphere. -/
theorem mfderiv_comp_ofSpace_pole {M : ClosedOrientedManifold 2} {g : S2 → M.carrier}
    {g' : ℝ × ℝ × ℝ → M.carrier} {b : Bool}
    (hg : MDifferentiableAt (𝓡 2) (𝓡 2) g (ofSpace (pole b)))
    (hg' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) g' (pole b))
    (h : ∀ u, 0 ≤ side b * height u → g u = g' (spacePoint u)) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (g ∘ ofSpace) (pole b) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) :
      EuclideanSpace ℝ (Fin 2)) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) g' (pole b) (0, 1, 0) := by
  have hq : sqLength (pole b) = 1 := (pole_mem b).1
  have hs : spacePoint (ofSpace (pole b)) = pole b := spacePoint_ofSpace_of_sqLength hq
  have he : g =ᶠ[𝓝 (ofSpace (pole b))] g' ∘ spacePoint := by
    have h1 : ∀ᶠ u in 𝓝 (ofSpace (pole b)), 0 < side b * height u :=
      (continuous_const.mul continuous_height).continuousAt.eventually (lt_mem_nhds (by
        change 0 < side b * (spacePoint (ofSpace (pole b))).2.2
        rw [hs]
        cases b <;> simp [side, pole]))
    exact h1.mono fun u hu => h u hu.le
  refine (mfderiv_comp_apply (pole b) hg ((DefectTQFT.RoundSphere.contMDiffAt_ofSpace
    (hq.symm ▸ one_pos)).mdifferentiableAt (by simp)) _).trans ?_
  rw [he.mfderiv_eq]
  refine (mfderiv_comp_apply (ofSpace (pole b)) (by rwa [hs])
    (DefectTQFT.RoundSheets.contMDiff_spacePoint.mdifferentiable (by simp) _) _).trans ?_
  have hr := DefectTQFT.FlatDisc.spaceRate_ofSpace (v := ((0 : ℝ), (1 : ℝ), (0 : ℝ))) hq
    (by simp [pole])
  rw [DefectTQFT.FlatDisc.spaceRate] at hr
  rw [hr, hs]

section Pieces

variable {ι : Type} {F : ι → S2 → T.surface.carrier} {ε : ℝ}
  (K : CutPieces (M := T.surface) F ε S.surface) (e : ι ≃ Fin P.num)
  (hcap : ∀ i b u, 0 ≤ side b * height u → K.cap i b u = P.cap (e i) b (spacePoint u))

include hcap

/-- What is left of the old surface avoids the closed caps. -/
theorem rest_notMem_closedCaps {x : T.surface.carrier} (hx : x ∉ equators F) :
    K.rest x ∉ P.closedCaps := fun h => by
  obtain ⟨j, b, p, hp, hpx⟩ := P.exists_of_mem_closedCaps h
  obtain ⟨i, rfl⟩ := e.surjective j
  have hs : spacePoint (ofSpace p) = p := spacePoint_ofSpace_of_sqLength hp.1
  have hu : 0 ≤ side b * height (ofSpace p) := by rw [height, hs]; exact hp.2
  exact K.rest_ne_cap hx hu (by rw [hcap i b _ hu, hs, hpx])

/-- **The marked points of pieces that a gluing cobordism closes.** -/
theorem isMarked_of_isFoldedCobordism (h : IsFoldedCobordism P glue N)
    (hg : ∀ x ∉ equators F, glue (K.rest x) = x)
    (hS : ∀ m ∈ S.marks, m.positive = false) (hT : ∀ m ∈ T.marks, m.positive = false) :
    CutPieces.IsMarked (E := T) K (fun _ => false) fun i b => P.colour (e i) b := by
  obtain ⟨-, q, δ, hq⟩ := h.exists_param
  have hrest : ∀ x ∉ equators F, K.rest x ∉ P.closedCaps := fun _ =>
    rest_notMem_closedCaps K e hcap
  have hmem : ∀ {b : Bool} {u : S2}, 0 ≤ side b * height u → spacePoint u ∈ hemisphere b :=
    fun hu => ⟨DefectTQFT.RoundSheets.sqLength_spacePoint _, hu⟩
  have hover : ∀ p ∈ T.marks, p.pt ∉ equators F ∧ ∃ m ∈ S.marks, m.pt = K.rest p.pt ∧
      m.colour = p.colour := fun p hp => by
    obtain ⟨m, hm, hmc, hmp⟩ := hq.exists_mark_over (fun p hp h' => by
      obtain ⟨i, b, x, hx, hxp⟩ := P.exists_of_mem_closedCaps h'
      obtain rfl := P.mark_unique i b x hx p hp hxp.symm
      exact ⟨(i, b), hxp⟩) hp
    rcases K.rest_or_cap m.pt with ⟨x, hx, hxm⟩ | ⟨i, b, u, hu, hum⟩
    · have hxp : x = p.pt := by rw [← hmp, ← hxm, hg x hx]
      subst hxp
      obtain ⟨p', hp', h1, h2⟩ := exists_mark_below hq hm hmc
      obtain rfl := T.injOn_pt hp' hp (h1.trans hmp)
      exact ⟨hx, m, hm, hxm.symm, h2.symm⟩
    · exact absurd (hum ▸ hcap i b u hu ▸ P.cap_mem_closedCaps (e i) (hmem hu)) hmc
  refine ⟨fun p hp => (hover p hp).1, fun p hp => ?_, fun i b => ?_, fun m hm => ?_⟩
  · obtain ⟨hpe, m, hm, hmp, hcol⟩ := hover p hp
    obtain ⟨c, hc, hv⟩ := h.exists_pos_vec hm (hmp ▸ hrest _ hpe) hp (by rw [hmp, hg _ hpe])
    have hl := K.isLocalDiffeomorphAt_rest hpe
    have hinv : K.rest ∘ glue =ᶠ[𝓝 (K.rest p.pt)] id := by
      rw [← IsLocalDiffeomorphAt.map_nhds_eq' hl]
      exact (K.isClosed_equators.isOpen_compl.eventually_mem hpe).mono fun x hx =>
        congrArg K.rest (hg x hx)
    have hid : (mfderiv (𝓡 2) (𝓡 2) K.rest p.pt (mfderiv (𝓡 2) (𝓡 2) glue (K.rest p.pt) m.vec) :
        EuclideanSpace ℝ (Fin 2)) = m.vec := by
      have h1 := mfderiv_comp_apply (K.rest p.pt) (g := K.rest) (f := glue)
        ((hg _ hpe).symm ▸ hl.mdifferentiableAt (by simp))
        ((h.glue_germ (hrest _ hpe)).1.mdifferentiableAt (by simp)) m.vec
      rw [hinv.mfderiv_eq, mfderiv_id, hg _ hpe] at h1
      exact h1.symm
    refine ⟨m, hm, hmp, (hS m hm).trans (hT p hp).symm, hcol, c⁻¹, inv_pos.2 hc, ?_⟩
    rw [hv, hmp]
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡 2) (𝓡 2) K.rest p.pt
    exact ((congrArg (c⁻¹ • ·) ((map_smul A c _).trans (congrArg (c • ·) hid))).trans
      (inv_smul_smul₀ hc.ne' _)).symm
  · have hu := (pole_mem b).2
    have hs : spacePoint (ofSpace (pole b)) = pole b :=
      spacePoint_ofSpace_of_sqLength (pole_mem b).1
    obtain ⟨m, hm, hmp, hpos, hcol, a, ha, hv⟩ := P.exists_mark_scale (e i) b
    obtain ⟨O, hO, hsub, hsm⟩ := P.contMDiffOn_cap (e i) b
    refine ⟨m, hm, ?_, hpos, hcol, a, ha, hv.trans (congrArg (a • ·) ?_)⟩
    · rw [hmp, hcap i b _ (by rw [height, hs]; exact hu), hs]
    · exact (mfderiv_comp_ofSpace_pole
        ((K.isLocalDiffeomorphAt_cap (pole_mem_polarCap K.width.1 b)).mdifferentiableAt (by simp))
        ((hsm.contMDiffAt (hO.mem_nhds (hsub (pole_mem b)))).mdifferentiableAt (by simp))
        (hcap i b)).symm
  · rcases K.rest_or_cap m.pt with ⟨x, hx, hxm⟩ | ⟨i, b, u, hu, hum⟩
    · obtain ⟨p, hp, h1, -⟩ := exists_mark_below hq hm (hxm ▸ hrest x hx)
      exact Or.inl ⟨p, hp, by rw [h1, ← hxm, hg x hx]⟩
    · refine Or.inr ⟨i, b, ?_⟩
      rw [← hum, ← P.mark_unique (e i) b _ (hmem hu) m hm (by rw [← hum, hcap i b u hu]),
        DefectTQFT.RoundSheets.ofSpace_spacePoint]

end Pieces

end Cobordism

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {ε : ℝ}

/-- The marked points of a double have one sign. -/
theorem positive_eq_false (D : Double X) {m : MarkedPoint C D.surface.surface}
    (hm : m ∈ D.surface.marks) : m.positive = false := by
  have hl := D.incl_level m.pt
  rcases D.marks_over m hm with ⟨b, hb⟩ | ⟨b, hb⟩
  · rw [← hb, ← Real.sq_sqrt (D.isBoundaryDefining.nonneg _)] at hl
    obtain ⟨above, ha⟩ : ∃ above : Bool, (D.incl m.pt).2 =
        (if above then 1 else -1) * √(D.height (X.bulkPt b)) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hl with h | h
      · exact ⟨true, by simp [h]⟩
      · exact ⟨false, by simp [h]⟩
    obtain ⟨m', hm', h, hp, -⟩ := D.marks_bulk b above
    rwa [D.surface.injOn_pt hm hm' (D.injective_incl (Eq.trans (Prod.ext hb.symm ha) h.symm))]
  · rw [← hb, (D.isBoundaryDefining.eq_zero_iff _).2 (X.bdryPt_boundary b), sq_eq_zero_iff] at hl
    obtain ⟨m', hm', h, hp, -⟩ := D.marks_bdry b
    rwa [D.surface.injOn_pt hm hm' (D.injective_incl (Eq.trans (Prod.ext hb.symm hl) h.symm))]

theorem sign_sign (x : ℝ) : SignType.sign (Real.sign x) = SignType.sign x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sign_of_neg h, sign_neg h, sign_neg neg_one_lt_zero]
  · rw [Real.sign_zero]
  · rw [Real.sign_of_pos h, sign_pos h, sign_pos one_pos]

/-- The point over `x` on the sheet of the sign of `σ` lies on that sheet. -/
theorem sign_sheetPoint (D : Double X) {x : X.carrier} {σ : ℝ}
    (h : x ∈ (𝓡∂ 2).boundary X.carrier → σ = 0) :
    SignType.sign (sheetPoint D x σ).2 = SignType.sign σ := by
  by_cases hx : x ∈ (𝓡∂ 2).boundary X.carrier
  · simp [sheetPoint, h hx]
  · have h1 : 0 < √(D.height x) := Real.sqrt_pos.2 ((D.isBoundaryDefining.nonneg x).lt_of_ne
      fun e => hx ((D.isBoundaryDefining.eq_zero_iff x).1 e.symm))
    rw [sheetPoint, sign_mul, sign_pos h1, mul_one, sign_sign]

section Interval

variable {f : ℝ × ℝ → X.carrier} {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U}
  {ψ' : boundaryFields k N M U'} {Y : IntervalCut X f ε M N U U' ψ ψ'} {D : Double X}
  {D' : Double Y.sheet} {F : Unit → S2 → D.surface.surface.carrier}
  {K : CutPieces (M := D.surface.surface) F ε D'.surface.surface}

/-- What lies over the interval is on the circle. -/
theorem IsIntervalPieces.notMem_chord (hK : IsIntervalPieces Y D D' K)
    {s : D.surface.surface.carrier} (hs : s ∉ equators F) : (D.incl s).1 ∉ f '' chord := by
  rintro ⟨⟨x, z⟩, ⟨hx, rfl⟩, hxs⟩
  have hx1 : 0 ≤ 1 - x ^ 2 := by
    have h : x ^ 2 + (0 : ℝ) ^ 2 ≤ 1 := hx
    linarith
  have hb : (D.incl s).2 = 0 ↔ x ^ 2 = 1 := by
    rw [D.isDoubling.snd_eq_zero_iff, ← hxs, Y.collar.boundary _ ⟨hx, by simp [Y.collar.width.1]⟩]
    simp
  set y := Real.sign (D.incl s).2 * √(1 - x ^ 2)
  obtain ⟨hy, hq⟩ : SignType.sign y = SignType.sign (D.incl s).2 ∧
      sqLength (x, y, 0) = 1 := by
    rcases eq_or_ne (D.incl s).2 0 with h | h
    · simp [y, h, sqLength, hb.1 h]
    · have h1 : 0 < 1 - x ^ 2 := hx1.lt_of_ne fun h' => h (hb.2 (by linarith))
      refine ⟨by rw [sign_mul, sign_sign, sign_pos (Real.sqrt_pos.2 h1), mul_one], ?_⟩
      have h2 : Real.sign (D.incl s).2 ^ 2 = 1 := by
        rcases Real.sign_apply_eq_of_ne_zero _ h with h | h <;> simp [h]
      simp only [sqLength, y, mul_pow, h2, Real.sq_sqrt hx1]
      ring
  have hu := spacePoint_ofSpace_of_sqLength hq
  have h0 : height (ofSpace (x, y, 0)) = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hu
  have h := hK.collar () (ofSpace (x, y, 0)) (by rw [h0, abs_zero]; exact Y.collar.width.1)
  simp only [hu] at h
  refine hs (mem_equators_iff.2 ⟨(), _, h0, D.isDoubling.eq_of (by rw [h, ← hxs]; rfl) ?_⟩)
  rw [h, sign_sheetPoint, hy]
  exact fun h' => by simp [y, (D.isDoubling.snd_eq_zero_iff s).2 (hxs ▸ h')]

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {e : U ≅ U'ᘁ} {P : ArcPairs D'.surface}
  {glue : D'.surface.surface.carrier → D.surface.surface.carrier}

/-- The pieces of the double are the caps over the cut interval and what `glue` embeds. -/
theorem IsIntervalPieces.exists_equiv (hK : IsIntervalPieces Y D D' K)
    (hH : Y.IsFoldedData θ e D D' P glue) : ∃ σ : Unit ≃ Fin P.num,
      (∀ i b u, 0 ≤ side b * height u → K.cap i b u = P.cap (σ i) b (spacePoint u)) ∧
      (∀ x ∉ equators F, glue (K.rest x) = x) ∧
      ∀ i b, P.colour (σ i) b = if b then U else U' := by
  obtain ⟨hn, hcap, -, -, hglue⟩ := hH
  have h : ∀ (i : Unit) b u, 0 ≤ side b * height u →
      K.cap i b u = P.cap (Fin.cast hn.symm 0) b (spacePoint u) := fun i b u hu =>
    D'.injective_incl ((hK.cap i b u (mem_polarCap_of_nonneg K.width.1 hu)).trans
      (hcap b _ ⟨DefectTQFT.RoundSheets.sqLength_spacePoint _, hu⟩).symm)
  refine ⟨(Equiv.ofUnique Unit (Fin 1)).trans (finCongr hn.symm), h, fun x hx => ?_,
    fun i b => ?_⟩
  · have h1 := hK.rest x hx
    have h2 := hK.notMem_chord hx
    obtain ⟨h3, h4⟩ := hglue _ (fun h' => rest_notMem_closedCaps (T := D.surface) K
      ((Equiv.ofUnique Unit (Fin 1)).trans (finCongr hn.symm)) h hx
        (P.openCaps_subset_closedCaps h')) _ h2 (congrArg Prod.fst h1)
    refine D.isDoubling.eq_of h3 (h4.trans ?_)
    rw [h1, sign_sheetPoint]
    exact fun hb => (D.isDoubling.snd_eq_zero_iff x).2 ((Y.rest_smooth _ h2).2.2.1 hb)
  · obtain ⟨m, hm, hmp, -, hcol, -⟩ := P.exists_mark_scale (Fin.cast hn.symm 0) b
    obtain ⟨m', hm', hmp', -, hcol', -⟩ := D'.marks_bdry (Y.bdryEquiv (Sum.inr b))
    obtain rfl : m = m' := D'.surface.injOn_pt hm hm' (D'.injective_incl (by
      rw [hmp, hcap b _ (pole_mem b), hmp', (Y.bdry_new b).1]
      cases b <;> simp [pole, side]))
    refine hcol.symm.trans (hcol'.trans ?_)
    cases b
    exacts [Y.lower_field.1, Y.upper_field.1]

/-- **The marked points of the double of a sheet cut along an interval.** -/
theorem IsIntervalPieces.isMarked (hK : IsIntervalPieces Y D D' K)
    (hH : Y.IsFoldedData θ e D D' P glue) {W : DecoratedCobordism D'.surface D.surface}
    (hW : IsFoldedCobordism P glue W) :
    CutPieces.IsMarked (E := D.surface) K (fun _ => false) fun _ b => if b then U else U' := by
  obtain ⟨σ, h1, h2, h3⟩ := hK.exists_equiv hH
  simpa only [h3] using isMarked_of_isFoldedCobordism (T := D.surface) K σ h1 hW h2
    (fun _ => positive_eq_false D') fun _ => positive_eq_false D

end Interval

section Circle

variable {f : ℝ × ℝ × ℝ → X.carrier} {i j i' j' : C} {φ : bulkFields k A i j}
  {φ' : bulkFields k A i' j'} {Y : CircleCut X f ε i j i' j' φ φ'} {D : Double X}
  {D' : Double Y.sheet} {F : Fin 2 → S2 → D.surface.surface.carrier}
  {K : CutPieces (M := D.surface.surface) F ε D'.surface.surface}

/-- What lies over the circle is on the two circles. -/
theorem IsCirclePieces.notMem_equator (hK : IsCirclePieces Y D D' K)
    {s : D.surface.surface.carrier} (hs : s ∉ equators F) : (D.incl s).1 ∉ f '' equator := by
  rintro ⟨⟨x, y, z⟩, ⟨hp, rfl⟩, hps⟩
  have hb : f (x, y, 0) ∉ (𝓡∂ 2).boundary X.carrier :=
    Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary
      (Y.collar.interior ⟨_, ⟨hp, by simp [Y.collar.width.1]⟩, rfl⟩)
  have hi : (D.incl s).2 ≠ 0 := fun h => hb (hps ▸ (D.isDoubling.snd_eq_zero_iff s).1 h)
  have key : ∀ y', sqLength (x, y', 0) = 1 → ∃ u, height u = 0 ∧
      D.incl (F 0 u) = sheetPoint D (f (x, y', 0)) 1 ∧
        D.incl (F 1 u) = sheetPoint D (f (x, -y', 0)) (-1) := fun y' hq => by
    have hu := spacePoint_ofSpace_of_sqLength hq
    have h0 : height (ofSpace (x, y', 0)) = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hu
    have hc := hK.collar (ofSpace (x, y', 0)) (by rw [h0, abs_zero]; exact Y.collar.width.1)
    simp only [hu] at hc
    exact ⟨_, h0, hc⟩
  rcases lt_or_gt_of_ne hi with h | h
  · obtain ⟨u, hu, -, h1⟩ := key (-y) (by rw [← show _ = (1 : ℝ) from hp]; simp [sqLength])
    rw [neg_neg] at h1
    refine hs (mem_equators_iff.2 ⟨1, u, hu, D.isDoubling.eq_of (by rw [h1, ← hps]; rfl) ?_⟩)
    rw [h1, sign_sheetPoint D fun h' => absurd h' hb, sign_neg h, sign_neg neg_one_lt_zero]
  · obtain ⟨u, hu, h1, -⟩ := key y hp
    refine hs (mem_equators_iff.2 ⟨0, u, hu, D.isDoubling.eq_of (by rw [h1, ← hps]; rfl) ?_⟩)
    rw [h1, sign_sheetPoint D fun h' => absurd h' hb, sign_pos h, sign_pos one_pos]

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {e : i ≅ i'ᘁ} {e' : j ≅ j'ᘁ}
  {P : ArcPairs D'.surface} {glue : D'.surface.surface.carrier → D.surface.surface.carrier}

/-- The pieces of the double are the caps over the cut circle and what `glue` embeds. -/
theorem IsCirclePieces.exists_equiv (hK : IsCirclePieces Y D D' K)
    (hH : Y.IsFoldedData θ e e' D D' P glue) : ∃ σ : Fin 2 ≃ Fin P.num,
      (∀ n b u, 0 ≤ side b * height u → K.cap n b u = P.cap (σ n) b (spacePoint u)) ∧
      (∀ x ∉ equators F, glue (K.rest x) = x) ∧
      ∀ n b, P.colour (σ n) b = if b then ![i, j] n else ![i', j'] n := by
  obtain ⟨hn, hcap, -, -, -, hglue⟩ := hH
  have h : ∀ n b u, 0 ≤ side b * height u →
      K.cap n b u = P.cap (finCongr hn.symm n) b (spacePoint u) := fun n b u hu => by
    have h1 := hK.cap b u (mem_polarCap_of_nonneg K.width.1 hu)
    have h2 := hcap b _ ⟨DefectTQFT.RoundSheets.sqLength_spacePoint _, hu⟩
    simp only [sheetPoint, Real.sign_one, Real.sign_neg, one_mul, neg_mul] at h1
    refine D'.injective_incl ?_
    fin_cases n
    exacts [h1.1.trans h2.1.symm, h1.2.trans h2.2.symm]
  refine ⟨finCongr hn.symm, h, fun x hx => ?_, fun n b => ?_⟩
  · have h1 := hK.rest x hx
    have h2 := hK.notMem_equator hx
    obtain ⟨h3, h4⟩ := hglue _ (fun h' => rest_notMem_closedCaps (T := D.surface) K _ h hx
      (P.openCaps_subset_closedCaps h')) _ h2 (congrArg Prod.fst h1)
    refine D.isDoubling.eq_of h3 (h4.trans ?_)
    rw [h1, sign_sheetPoint]
    exact fun hb => (D.isDoubling.snd_eq_zero_iff x).2 ((Y.rest_smooth _ h2).2.2.1 hb)
  · obtain ⟨m, hm, hmp, -, hcol, -⟩ := P.exists_mark_scale (Fin.cast hn.symm n) b
    obtain ⟨m', hm', hmp', -, hcol', -⟩ := D'.marks_bulk (Y.bulkEquiv (Sum.inr b)) (n = 0)
    have hp : ((pole b).1, -(pole b).2.1, (pole b).2.2) = pole b := by simp [pole]
    obtain ⟨h1, h2⟩ := hcap b _ (pole_mem b)
    rw [hp] at h2
    obtain rfl : m = m' := D'.surface.injOn_pt hm hm' (D'.injective_incl (by
      rw [hmp, hmp', (Y.bulk_new b).1]
      fin_cases n
      exacts [h1.trans (by simp), h2.trans (by simp)]))
    refine hcol.symm.trans (hcol'.trans ?_)
    fin_cases n <;> cases b <;> simp [Y.upper_field, Y.lower_field]

/-- **The marked points of the double of a sheet cut along a circle.** -/
theorem IsCirclePieces.isMarked (hK : IsCirclePieces Y D D' K)
    (hH : Y.IsFoldedData θ e e' D D' P glue) {W : DecoratedCobordism D'.surface D.surface}
    (hW : IsFoldedCobordism P glue W) :
    CutPieces.IsMarked (E := D.surface) K (fun _ => false)
      fun n b => if b then ![i, j] n else ![i', j'] n := by
  obtain ⟨σ, h1, h2, h3⟩ := hK.exists_equiv hH
  simpa only [h3] using isMarked_of_isFoldedCobordism (T := D.surface) K σ h1 hW h2
    (fun _ => positive_eq_false D') fun _ => positive_eq_false D

end Circle

end FurtherTheory.FRSGluing

end
