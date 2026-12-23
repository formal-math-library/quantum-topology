/-
A filling of a piece with one filled suture caps a moved sheet straight.
-/
import Canon.Surgery.ZeroSurgery.Proofs.GenusBound

/-!
# A straight cap over a moved sheet

A sheet with a band rim of a piece with one filled suture is moved until, on the cylinder of the
handle of a filling, it is an angle of the level.  Then the filling caps it straight.  The moves go
both ways, so the children of the two sheets correspond.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isStraightCap`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

/-- Two sets that agree near a closed part of both have the same components of its points. -/
private theorem connectedComponentIn_eq_of_isClosed_inter {X : Type*} [TopologicalSpace X]
    {A B V : Set X} (hV : IsOpen V) (hA : IsClosed (A ∩ V)) (hB : IsClosed (B ∩ V))
    (hAB : A ∩ V = B ∩ V) {x : X} (hx : x ∈ A ∩ V) :
    connectedComponentIn A x = connectedComponentIn B x := by
  have key {A B : Set X} (hA : IsClosed (A ∩ V)) (hAB : A ∩ V = B ∩ V) (hx : x ∈ A ∩ V) :
      connectedComponentIn A x ⊆ connectedComponentIn B x := by
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx.1) fun y hy => ?_
    by_contra hyB
    obtain ⟨z, hz, hzV, hzA⟩ := isPreconnected_connectedComponentIn V (A ∩ V)ᶜ hV
      hA.isOpen_compl (fun z hz => or_iff_not_imp_left.2 fun h h' => h h'.2)
      ⟨x, mem_connectedComponentIn hx.1, hx.2⟩ ⟨y, hy, fun h => hyB (hAB.le h).1⟩
    exact hzA ⟨connectedComponentIn_subset _ _ hz, hzV⟩
  exact (key hA hAB hx).antisymm (key hB hAB.symm (hAB.le hx))

/-- The levels of a straight angle are isolated. -/
private theorem exists_isolating {θ : ℝ → ℝ} (hθ : IsStraightAngle θ) {s : ℝ}
    (hs : Circle.exp (θ s) = 1) :
    ∃ a b, a < s ∧ s < b ∧ ∀ t ∈ Ioo a b, Circle.exp (θ t) = 1 → t = s := by
  have hd : HasDerivAt (fun t => Real.sin (θ t)) (Real.cos (θ s) * deriv θ s) s :=
    ((hθ.contDiff.differentiable (by simp)) s).hasDerivAt.sin
  have hc : Real.cos (θ s) = 1 := by
    simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using
      congrArg (fun z : Circle => (z : ℂ).re) hs
  have hne := hd.eventually_ne (c := 0) (by
    rw [hc, one_mul]
    exact (hθ.deriv_pos _ (abs_lt.1 (hθ.abs_lt_of_exp_eq_one hs))).ne')
  obtain ⟨a, b, hab, h⟩ := mem_nhds_iff_exists_Ioo_subset.1 (eventually_nhdsWithin_iff.1 hne)
  refine ⟨a, b, hab.1, hab.2, fun t ht he => by_contra fun hts => h ht hts ?_⟩
  simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using
    congrArg (fun z : Circle => (z : ℂ).im) he

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {ι : N → M} {P : Piece N} {φ : N → ℂ}

/-- Where two sheets agree near a closed part of the rim they have the same circles parallel to
filled sutures. -/
theorem isParallelToFilled_of_eqOn {φ φ' : N → ℂ} {V : Set N} (hV : IsOpen V)
    (h : EqOn φ φ' V) (hc : IsClosed (P.rim φ ∩ V)) {y : N} (hy : P.IsParallelToFilled φ y)
    (hyV : y ∈ V) : P.IsParallelToFilled φ' y := by
  have heq : P.rim φ ∩ V = P.rim φ' ∩ V :=
    Set.ext fun z => and_congr_left fun hz => by simp [Piece.rim, h hz]
  obtain ⟨hr, c, hc₁, hc₂, hc₃, hc₄, hc₅⟩ := hy
  exact ⟨(heq.le ⟨hr, hyV⟩).1, c, hc₁, hc₂, hc₃, hc₄.trans
    (connectedComponentIn_eq_of_isClosed_inter hV hc (heq ▸ hc) heq ⟨hr, hyV⟩), hc₅⟩

/-- Off the suture the suture function is bounded away from zero on the circles of the cylinder. -/
theorem exists_lt_abs_sign {x : N} {e : ℂ × ℝ → M} {E : OpenPartialHomeomorph (ℂ × ℝ) N}
    (h : IsCollarChart ι P x e E) {t : ℝ} (ht : t ≠ 0) (ht2 : |t| < 2) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ w ∈ sphere (0 : ℂ) 1, r < |P.sign (E (w, t))| := by
  have hm (w) (hw : w ∈ sphere (0 : ℂ) 1) : (w, t) ∈ E.source :=
    h.mem_source_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hw) (abs_lt.1 ht2)
  obtain ⟨b, hb, hbw⟩ := (isCompact_sphere (0 : ℂ) 1).exists_forall_le' (a := 0)
    ((P.continuous_sign.comp_continuousOn (E.continuousOn.comp
      (Continuous.prodMk_left t).continuousOn hm)).abs) fun w hw => abs_pos.2 fun h0 =>
        ht ((h.sign _ (hm w hw) (mem_sphere_zero_iff_norm.1 hw)).2.1 h0)
  filter_upwards [gt_mem_nhds hb] with r hr w hw using hr.trans_le (hbw w hw)

variable [T2Space N]

/-- Where a sheet is a straight angle of the level on the cylinder of a handle, up to a scale, its
levels there are circles parallel to the filled suture. -/
theorem isParallelToFilled_of_level {x : N} {e : ℂ × ℝ → M}
    {E : OpenPartialHomeomorph (ℂ × ℝ) N} (h : IsCollarChart ι P x e E) {θ : ℝ → ℝ}
    (hθ : IsStraightAngle θ) {l : ℝ} (hl : 0 < l) {T : ℝ} (hT : T < 2)
    (hφ : ∀ w : ℂ, ‖w‖ = 1 → ∀ t, |t| < T → φ (E (w, t)) = Circle.exp (θ (t / l))) {w : ℂ}
    (hw : ‖w‖ = 1) {s : ℝ} (hs : |s| < T) (hy : φ (E (w, s)) = 1) :
    P.IsParallelToFilled φ (E (w, s)) := by
  have hsrc {v : ℂ} (hv : ‖v‖ = 1) {t : ℝ} (ht : |t| < T) : (v, t) ∈ E.source :=
    h.mem_source_of_norm_eq_one hv (abs_lt.1 (ht.trans hT))
  have h1 : Circle.exp (θ (s / l)) = 1 := Subtype.ext ((hφ w hw s hs).symm.trans hy)
  have hs0 : s ≠ 0 := fun h0 => hθ.ne_one.2.1 (by simpa [h0] using h1)
  obtain ⟨a, b, has, hsb, hab⟩ : ∃ a b, a < s ∧ s < b ∧
      ∀ t ∈ Ioo a b, Circle.exp (θ (t / l)) = 1 → t = s := by
    obtain ⟨a, b, has, hsb, hab⟩ := exists_isolating hθ h1
    refine ⟨a * l, b * l, (lt_div_iff₀ hl).1 has, (div_lt_iff₀ hl).1 hsb, fun t ht he => ?_⟩
    exact (div_left_inj' hl.ne').1 (hab _ ⟨(lt_div_iff₀ hl).2 ht.1, (div_lt_iff₀ hl).2 ht.2⟩ he)
  have hsT := abs_lt.1 hs
  -- the circle of the level is a component of the rim
  set S := (fun z : Circle => E ((z : ℂ), s)) '' univ
  have hcs : Continuous fun z : Circle => E ((z : ℂ), s) := continuousOn_univ.1 <|
    E.continuousOn.comp (by fun_prop) fun z _ => hsrc (Circle.norm_coe z) hs
  set V := E '' (E.source ∩ univ ×ˢ Ioo (max a (-T)) (min b T))
  have hSV : P.rim φ ∩ V = S := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hr, p, ⟨hp, -, hpt⟩, rfl⟩
      have hn : ‖p.1‖ = 1 := (h.mem_edge p hp).1 hr.1
      have hpT : |p.2| < T := abs_lt.2 ⟨(le_max_right _ _).trans_lt hpt.1,
        hpt.2.trans_le (min_le_right _ _)⟩
      have hps : p.2 = s := hab p.2 ⟨(le_max_left _ _).trans_lt hpt.1,
        hpt.2.trans_le (min_le_left _ _)⟩ (Subtype.ext ((hφ p.1 hn p.2 hpT).symm.trans hr.2))
      exact ⟨⟨p.1, mem_sphere_zero_iff_norm.2 hn⟩, mem_univ _, congrArg E (Prod.ext rfl hps.symm)⟩
    · rintro _ ⟨z, -, rfl⟩
      have hz := Circle.norm_coe z
      exact ⟨⟨(h.mem_edge _ (hsrc hz hs)).2 hz, by rw [hφ z hz s hs, h1, Circle.coe_one]⟩,
        _, ⟨hsrc hz hs, mem_univ _, max_lt has hsT.1, lt_min hsb hsT.2⟩, rfl⟩
  have hSc : IsClosed S := (isCompact_univ.image hcs).isClosed
  have hwS : E (w, s) ∈ S := ⟨⟨w, mem_sphere_zero_iff_norm.2 hw⟩, mem_univ _, rfl⟩
  have hcomp : connectedComponentIn (P.rim φ) (E (w, s)) = S := by
    have hSS : S ∩ V = S := inter_eq_left.2 (hSV.ge.trans inter_subset_right)
    rw [connectedComponentIn_eq_of_isClosed_inter (B := S) (E.isOpen_image_of_subset_source
      (E.open_source.inter (isOpen_univ.prod isOpen_Ioo)) inter_subset_left) (hSV ▸ hSc)
      (hSS.symm ▸ hSc) (hSV.trans hSS.symm) (hSV.ge hwS)]
    have : PreconnectedSpace Circle := inferInstance
    exact (isPreconnected_univ.image _ hcs.continuousOn).connectedComponentIn hwS
  -- the annulus between it and the suture
  have hm (q : Circle × ℝ) (hq : q ∈ univ ×ˢ Icc (0 : ℝ) 1) :
      ((q.1 : ℂ), s * (1 - q.2)) ∈ E.source := hsrc (Circle.norm_coe _) <| by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hq.2.2)]
    exact (mul_le_of_le_one_right (abs_nonneg s) (by linarith [hq.2.1])).trans_lt hs
  refine ⟨(hSV.ge hwS).1, fun q => E ((q.1 : ℂ), s * (1 - q.2)),
    E.continuousOn.comp (by fun_prop) hm, fun q hq q' hq' he => ?_,
    fun q hq => (h.mem_edge _ (hm q hq)).2 (Circle.norm_coe _), ?_, fun z => ?_,
    fun z u hu h0 => ?_⟩
  · have he' := Prod.ext_iff.1 (E.injOn (hm q hq) (hm q' hq') he)
    exact Prod.ext (Subtype.ext he'.1) (by linarith [mul_left_cancel₀ hs0 he'.2])
  · rw [hcomp, prod_singleton, image_image]
    simp [S]
  · refine connectedComponentIn_subset P.filled x (h.circle.le ?_)
    exact ⟨((z : ℂ), 0), ⟨mem_sphere_zero_iff_norm.2 (Circle.norm_coe z), rfl⟩, by simp⟩
  · exact (mul_ne_zero hs0 (sub_ne_zero.2 hu.2.ne'))
      ((h.sign _ (hm (z, u) ⟨mem_univ _, hu.1, hu.2.le⟩) (Circle.norm_coe z)).2.1 h0)

/-- A diffeomorphism that keeps the sets of the piece and scales the level near the cylinder of a
handle. -/
private theorem exists_levelStretch {x : N} {e : ℂ × ℝ → M}
    {E : OpenPartialHomeomorph (ℂ × ℝ) N} (hE : IsCollarChart ι P x e E) {l ν ρ : ℝ}
    (hl : l ∈ Ioo (0 : ℝ) 1) (hν : ν ∈ Ioo (0 : ℝ) 1) (hρ : 0 < ρ) :
    ∃ (Ψ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (r : ℝ), P.HasSameSets (P.comap Ψ) ∧ r ∈ Ioc 0 ρ ∧
      ∀ p ∈ E.source, |‖p.1‖ ^ 2 - 1| ≤ r → |p.2| ≤ 2 - 2 * ν → Ψ (E p) = E (p.1, l * p.2) := by
  obtain ⟨u, v, hu, -, hSu, hIv, huv⟩ := generalized_tube_lemma (isCompact_sphere (0 : ℂ) 1)
    (isCompact_Icc (a := -(2 - ν)) (b := 2 - ν)) E.open_source fun p hp =>
      hE.mem_source_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hp.1)
        ⟨by linarith [hp.2.1, hν.1], by linarith [hp.2.2, hν.1]⟩
  obtain ⟨r, hr, hru⟩ := exists_norm_sq_margin hu hSu
  obtain ⟨g, G, hG, hGr, hfix, hkeep, hgl⟩ := exists_levelSqueeze hl hν (lt_min hρ hr.1)
  have hGs : G ⊆ E.source := fun p hp =>
    huv ⟨hru p.1 ((hGr hp).1.trans (min_le_right _ _)), hIv (abs_le.1 (hGr hp).2)⟩
  obtain ⟨Ψ, hΨE, hΨ⟩ :=
    exists_diffeomorph_transplant hE.contMDiffOn hE.contMDiffOn_symm g hG hGs hfix
  have hcase (y) : Ψ y = y ∨ ∃ p ∈ E.source, ∃ q ∈ E.source, E p = y ∧ Ψ y = E q ∧
      q.1 = p.1 ∧ (q.2 = 0 ↔ p.2 = 0) ∧ (0 < q.2 ↔ 0 < p.2) := by
    by_cases h : y ∈ E '' G
    · obtain ⟨p, hp, rfl⟩ := h
      refine .inr ⟨p, hGs hp, g p, hGs (by_contra fun h => h ?_), rfl, hΨE p (hGs hp), hkeep p⟩
      rwa [show g p = p from g.injective (hfix _ h)]
    · exact .inl (hΨ y h)
  have hfill {p : ℂ × ℝ} (hp : p ∈ E.source) : E p ∈ P.filled ↔ ‖p.1‖ = 1 ∧ p.2 = 0 := by
    refine ⟨fun h => ?_, fun h => connectedComponentIn_subset P.filled x (hE.circle.le
      ⟨p, ⟨mem_sphere_zero_iff_norm.2 h.1, h.2⟩, rfl⟩)⟩
    obtain ⟨h₁, h₂⟩ := P.filled_subset h
    have hn := (hE.mem_edge p hp).1 h₁
    exact ⟨hn, (hE.sign p hp hn).2.1 h₂⟩
  refine ⟨Ψ, min ρ r / 2, .of_side_eq (Set.ext fun y => ?_) (fun y hy => ?_) (Set.ext fun y => ?_),
    ⟨by linarith [lt_min hρ hr.1], by linarith [min_le_left ρ r, lt_min hρ hr.1]⟩,
    fun p hp h₁ h₂ => by rw [hΨE p hp, hgl p h₁ h₂]⟩
  · change Ψ y ∈ P.side ↔ _
    obtain h | ⟨p, hp, q, hq, rfl, h, h₁, -⟩ := hcase y
    · rw [h]
    · rw [h, hE.mem_side p hp, hE.mem_side q hq, h₁]
  · change (0 < P.sign (Ψ y) ↔ _) ∧ (P.sign (Ψ y) = 0 ↔ _)
    obtain h | ⟨p, hp, q, hq, rfl, h, h₁, h₂, h₃⟩ := hcase y
    · simp [h]
    · have hn := (hE.mem_edge p hp).1 hy
      rw [h, (hE.sign p hp hn).1, (hE.sign p hp hn).2, (hE.sign q hq (h₁ ▸ hn)).1,
        (hE.sign q hq (h₁ ▸ hn)).2]
      exact ⟨h₃, h₂⟩
  · change Ψ y ∈ P.filled ↔ _
    obtain h | ⟨p, hp, q, hq, rfl, h, h₁, h₂, -⟩ := hcase y
    · rw [h]
    · rw [h, hfill hp, hfill hq, h₁, h₂]

variable [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- A sheet turned along a path is moved to it, and back. -/
theorem isMovedSheet_turn (hφ : P.IsSheet φ) {D : ℝ × N → ℝ}
    (hD : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ D) (hD0 : ∀ y, D (0, y) = 0)
    (h : ∀ v ∈ Icc (0 : ℝ) 1, P.IsSheet fun y => φ y * (Circle.exp (D (v, y)) : ℂ)) :
    P.IsMovedSheet φ P (fun y => φ y * (Circle.exp (D (1, y)) : ℂ)) ∧
      P.IsMovedSheet (fun y => φ y * (Circle.exp (D (1, y)) : ℂ)) P φ := by
  set Φ : ℝ → N → ℂ := fun v y => φ y * (Circle.exp (D (v, y)) : ℂ)
  have hΦ : P.IsSheetPath Φ := by
    refine ⟨?_, h⟩
    have hF : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1 * Complex.exp (q.2 * Complex.I) :=
      contDiff_fst.mul ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp
    refine (hF.contMDiff.comp ((hφ.contMDiff.comp contMDiff_snd).prodMk_space hD)).congr
      fun p => ?_
    simp [Φ, Circle.coe_exp]
  have h0 : Φ 0 = φ := funext fun y => by simp [Φ, hD0]
  have hc : Continuous fun y => D (1, y) := hD.continuous.comp (by fun_prop)
  have h1 := Piece.IsMovedSheet.of_path (.refl P) hΦ hc.continuousOn fun y _ => by
    rw [h0]
    simp [Φ, Circle.coe_exp]
  have h2 := Piece.IsMovedSheet.of_path (.refl P) hΦ.reverse hc.neg.continuousOn fun y _ => by
    simp [Φ, Circle.coe_exp, mul_assoc, ← Complex.exp_add, hD0]
  simp only [sub_self, sub_zero, h0] at h1 h2
  exact ⟨h1, h2⟩

/-- A sheet read after a diffeomorphism that keeps the sets is moved to it, and back. -/
private theorem isMovedSheet_comp (hφ : P.IsSheet φ) {Ψ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
    (hΨ : P.HasSameSets (P.comap Ψ)) :
    P.IsMovedSheet φ P (φ ∘ Ψ) ∧ P.IsMovedSheet (φ ∘ Ψ) P φ := by
  have h := Piece.IsMovedSheet.of_diffeomorph hφ hΨ
  have hs : P.HasSameSets (P.comap Ψ.symm) := by
    have := (hΨ.comap Ψ.symm).symm
    rwa [Piece.comap_comap_symm] at this
  have h' := Piece.IsMovedSheet.of_diffeomorph h.isSheet hs
  rw [show (φ ∘ Ψ) ∘ Ψ.symm = φ from funext fun y => by simp] at h'
  exact ⟨h, h'⟩

/-- A sheet with a band rim of a piece with one filled suture is moved to one that is an angle of
the level on a collar of the suture and has there all circles parallel to it. -/
private theorem exists_collarSheet {x : N} (hx : x ∈ P.filled) (hf : IsPreconnected P.filled)
    {e : ℂ × ℝ → M} {E : OpenPartialHomeomorph (ℂ × ℝ) N} (hE : IsCollarChart ι P x e E)
    (hφ : P.IsSheet φ) (hb : P.HasBandRim φ) :
    ∃ (φ' : N → ℂ) (θ : ℝ → ℝ) (l ρ : ℝ), P.IsMovedSheet φ P φ' ∧ P.IsMovedSheet φ' P φ ∧
      IsStraightAngle θ ∧ l ∈ Ioo (0 : ℝ) 1 ∧ 0 < ρ ∧
      (∀ p ∈ E.source, 1 ≤ ‖p.1‖ → ‖p.1‖ ^ 2 ≤ 1 + ρ → |p.2| ≤ 2 * l →
        φ' (E p) = Circle.exp (θ (p.2 / l))) ∧
      ∀ y, P.IsParallelToFilled φ' y → y ∈ E '' (sphere 0 1 ×ˢ Ioo (-(l / 2)) (l / 2)) := by
  -- the band squeezed into the middle of the chart
  obtain ⟨η, hη, hηS⟩ := hE.exists_deriv_sign_pos
  obtain ⟨δ, hδ0, hδ1, hδb⟩ := hb
  have hη2 : |η| < 2 := by rw [abs_of_pos hη.1]; linarith [hη.2]
  obtain ⟨r, ⟨⟨hr₁, hr₂⟩, hrδ⟩, hr0⟩ := ((((exists_lt_abs_sign hE hη.1.ne' hη2).and
    (exists_lt_abs_sign hE (neg_ne_zero.2 hη.1.ne') (by rwa [abs_neg]))).and
      (gt_mem_nhds hδ0)).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  obtain ⟨Ψ, hΨ, hband⟩ := P.exists_bandSqueeze ⟨hδ0, hδ1⟩ hδb ⟨hr0, hrδ.le⟩
  have hmv := isMovedSheet_comp hφ hΨ
  -- the sheet turned there to an angle of the level
  obtain ⟨θb, hmono, hcont, hl, hu, heq⟩ := hband.1 x hx
  obtain ⟨θ, hθ, l₀, hl₀, hturn⟩ := hE.exists_levelTurn hx hmv.1.isSheet hη hηS
    ⟨hr0, hrδ.le.trans hδ1⟩ (fun w hw => ⟨hr₁ w hw, hr₂ w hw⟩) hmono hcont hl hu heq
  obtain ⟨l, ⟨hl0, hll⟩, hl1⟩ : ∃ l, l ∈ Ioc 0 l₀ ∧ l < 1 :=
    ⟨min l₀ (1 / 2), ⟨lt_min hl₀ (by norm_num), min_le_left _ _⟩,
      (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨D, K, ρ, hρ, hD, hD0, hK, -, hDK, hsheet, hst, hKC, hBC, -, hCB⟩ := hturn l ⟨hl0, hll⟩
  have hmv' := isMovedSheet_turn hmv.1.isSheet hD hD0 hsheet
  refine ⟨_, θ, l, ρ, hmv.1.trans hmv'.1, hmv'.2.trans hmv.2, hθ, ⟨hl0, hl1⟩, hρ, hst,
    fun y hy => hCB y (by_contra fun hyC => hyC ?_) hy.1.2⟩
  set C := connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ r} x
  have hCc : IsClosed C := TwoSidedLift.isClosed_connectedComponentIn_of_isClosed
    ((isClosed_eq P.continuous_height continuous_const).inter
      (isClosed_le P.continuous_sign.abs continuous_const)) x
  have hsrc {p : ℂ × ℝ} (h1 : ‖p.1‖ = 1) (h2 : |p.2| < l / 2) : p ∈ E.source :=
    hE.mem_source_of_norm_eq_one h1 (abs_lt.1 (h2.trans (by linarith)))
  have hO := E.isOpen_image_of_subset_source (E.open_source.inter
    (isOpen_univ.prod (isOpen_Ioo (a := -(l / 2)) (b := l / 2)))) inter_subset_left
  have hcl : IsClosed ((P.rim fun y => (φ ∘ Ψ) y * (Circle.exp (D (1, y)) : ℂ)) ∩ (C ∪ K)ᶜ) := by
    convert hmv'.1.isSheet.isCompact_rim.isClosed.inter hO.isClosed_compl using 1
    refine Set.ext fun z => and_congr_right fun hz => not_congr ⟨fun h => ?_, ?_⟩
    · obtain ⟨p, ⟨hp₁, hp₂⟩, rfl⟩ := hCB z (h.elim id fun h => hKC z h hz.1) hz.2
      exact ⟨p, ⟨hsrc (mem_sphere_zero_iff_norm.1 hp₁) (abs_lt.2 hp₂), trivial, hp₂⟩, rfl⟩
    · rintro ⟨p, ⟨hp, -, hp₂⟩, rfl⟩
      exact .inl (hBC ⟨p, ⟨mem_sphere_zero_iff_norm.2 ((hE.mem_edge p hp).1 hz.1),
        by linarith [hp₂.1], by linarith [hp₂.2]⟩, rfl⟩)
  obtain ⟨x', hx', hyx'⟩ := hband.2 y (isParallelToFilled_of_eqOn (φ' := φ ∘ Ψ)
    (hCc.union hK.isClosed).isOpen_compl (fun z hz => by simp [hDK 1 z fun h => hz (.inr h)]) hcl hy
    fun h => hyC (h.elim id fun h => hKC y h hy.1.1))
  have hx'C : x' ∈ C := hf.subset_connectedComponentIn hx (fun z hz => by
    obtain ⟨hz₁, hz₂⟩ := P.filled_subset hz
    exact ⟨hz₁, by simp [hz₂, hr0.le]⟩) hx'
  exact (connectedComponentIn_eq hx'C).ge hyx'

variable [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {γ : ℝ → M} {Q : Piece M}

/-- A sheet with a band rim of a piece with one filled suture is moved to one that a filling caps
straight. -/
theorem exists_isStraightCap (hQ : IsFilling ι γ P Q) (hf : IsConnected P.filled)
    (hφ : P.IsSheet φ) (hb : P.HasBandRim φ) :
    ∃ (P₁ : Piece N) (φ₁ : N → ℂ) (Q₁ : Piece M) (ψ : M → ℂ),
      P.IsMovedSheet φ P₁ φ₁ ∧ P₁.IsMovedSheet φ₁ P φ ∧ P₁.HasBandRim φ₁ ∧
      IsStraightCap ι γ P₁ φ₁ Q₁ ψ ∧ Q.HasSameSets Q₁ := by
  obtain ⟨e, τ, E, hch, hconst, -, hcov⟩ := hQ.exists_collarCharts
  obtain ⟨ν, μ, hν, hμ, hμmono, hμlt, hch', hcov'⟩ := IsFilling.exists_levelShrink
    (fun x hx => (hch x hx).1) (fun x hx y hy => ⟨(hconst x hx y hy).1, (hconst x hx y hy).2.1⟩)
    hcov
  obtain ⟨x, hx⟩ := hf.nonempty
  have hE := (hch x hx).2
  have hcomp (y) (hy : y ∈ P.filled) : y ∈ connectedComponentIn P.filled x :=
    hf.isPreconnected.subset_connectedComponentIn hx subset_rfl hy
  obtain ⟨φ₂, θ, l, ρ, hmv, hmv', hθ, hl, hρ, hφ₂, hpar⟩ :=
    exists_collarSheet hx hf.isPreconnected hE hφ hb
  obtain ⟨Ψ, r, hΨ, hr, hΨE⟩ :=
    exists_levelStretch hE hl ⟨hν.1, by linarith [hν.2]⟩ (lt_min hρ one_pos)
  have hmΨ := isMovedSheet_comp hmv.isSheet hΨ
  have hφ₁ {p} (hp : p ∈ (E x).source) (h₁ : 1 ≤ ‖p.1‖) (h₂ : ‖p.1‖ ^ 2 ≤ 1 + r)
      (h₃ : |p.2| ≤ 2 - 2 * ν) : (φ₂ ∘ Ψ) (E x p) = Circle.exp (θ p.2) := by
    obtain ⟨hr₁, hr₂⟩ := le_min_iff.1 hr.2
    have hlp : |l * p.2| ≤ 2 * l := by
      rw [abs_mul, abs_of_pos hl.1]
      nlinarith [hν.1, hl.1]
    have hs := hE.mem_source (p.1, l * p.2) ⟨mem_ball_zero_iff.2 (by nlinarith),
      abs_lt.1 (hlp.trans_lt (by linarith [hl.2]))⟩ h₁
    rw [comp_apply, hΨE p hp (by rw [abs_of_nonneg (by nlinarith)]; linarith) h₃,
      hφ₂ _ hs h₁ (by linarith) hlp, mul_div_cancel_left₀ _ hl.1.ne']
  obtain ⟨U, -, hPU, hU, -⟩ := hQ.exists_nhds
  have hbox {y} (hy : y ∈ P.side) {p} (hp : p ∈ handleBox) (h : ι y = e x (p.1, μ p.2)) :
      (p.1, μ p.2) ∈ (E x).source ∧ 1 ≤ ‖p.1‖ ∧ |μ p.2| < 2 - 2 * ν ∧ E x (p.1, μ p.2) = y := by
    have hq : (p.1, μ p.2) ∈ handleBox :=
      ⟨hp.1, abs_lt.1 ((hμlt p.2 hp.2).trans (by linarith [hν.1]))⟩
    have h₁ := ((hch x hx).1.mem_side _ hq).1 ⟨y, hy, h⟩
    have hs := hE.mem_source _ hq h₁
    exact ⟨hs, h₁, hμlt p.2 hp.2, injOn_iff_injective.2 hU.injective
      (hPU ((hE.mem_side _ hs).2 h₁)) (hPU hy) ((hE.apply_eq _ hs).trans h.symm)⟩
  have hθμ (t) (ht : t ∈ Ioo (-2 : ℝ) 2) : θ (μ t) = θ t := by
    obtain h | h := le_total |t| 1
    · rw [hμ t (abs_le.1 h)]
    obtain h | h := le_abs.1 h
    · have := hμmono.monotoneOn (by norm_num) ht h
      rw [hμ 1 (by norm_num)] at this
      rw [hθ.eq_of_ge _ (by linarith), hθ.eq_of_ge t (by linarith)]
    · have := hμmono.monotoneOn ht (by norm_num) (le_neg.1 h)
      rw [hμ (-1) (by norm_num)] at this
      rw [hθ.eq_of_le _ (by linarith), hθ.eq_of_le t (by linarith)]
  have hwall (y) (hy : y ∈ P.side) (p) (hp : p ∈ handleBox) (hp₁ : ‖p.1‖ < 1 + min (r / 3) 1)
      (h : ι y = e x (p.1, μ p.2)) : (φ₂ ∘ Ψ) y = Circle.exp (θ p.2) := by
    obtain ⟨h₁, h₂, h₃, rfl⟩ := hbox hy hp h
    rw [hφ₁ h₁ h₂ (by nlinarith [lt_min_iff.1 (sub_left_lt_of_lt_add hp₁)]) h₃.le, hθμ _ hp.2]
  have hpar₁ (y) (hy : y ∈ P.rim (φ₂ ∘ Ψ)) : P.IsParallelToFilled (φ₂ ∘ Ψ) y ↔
      ∃ x ∈ P.filled, ι y ∈ (fun p => e x (p.1, μ p.2)) '' handleBox := by
    refine ⟨fun h => ?_, ?_⟩
    · rw [← hΨ.isParallelToFilled_iff, Piece.isParallelToFilled_comap] at h
      obtain ⟨⟨w, t⟩, ⟨hw, ht⟩, he⟩ := hpar _ h
      rw [mem_sphere_zero_iff_norm] at hw
      have htl : |t / l| < 1 / 2 := by
        rw [abs_div, abs_of_pos hl.1, div_lt_iff₀ hl.1]
        linarith [abs_lt.2 ht]
      have hs := hE.mem_source_of_norm_eq_one (p := (w, t / l)) hw
        (abs_lt.1 (htl.trans (by norm_num)))
      have hy' : E x (w, t / l) = y := Ψ.injective <| by
        refine (hΨE _ hs (by simp [hw, hr.1.le]) (by linarith [hν.2])).trans (Eq.trans ?_ he)
        rw [mul_div_cancel₀ _ hl.1.ne']
      refine ⟨x, hx, (w, t / l), ⟨by simp [hw], abs_lt.1 (htl.trans (by norm_num))⟩, ?_⟩
      simp only
      rw [hμ _ (abs_le.1 (by linarith)), ← hE.apply_eq _ hs, hy']
    · rintro ⟨z, hz, p, hp, h⟩
      simp only [(hconst x hx z (hcomp z hz)).1] at h
      obtain ⟨h₁, h₂, h₃, rfl⟩ := hbox hy.1.ge hp h.symm
      exact isParallelToFilled_of_level hE hθ one_pos (by linarith [hν.1]) (fun w hw t ht => by
        rw [div_one]
        exact hφ₁ (hE.mem_source_of_norm_eq_one hw (abs_lt.1 (ht.trans (by linarith [hν.1]))))
          hw.ge (by simp [hw, hr.1.le]) ht.le) ((hE.mem_edge _ h₁).1 hy.1) h₃ hy.2
  have he (y) (hy : y ∈ P.filled) := hconst x hx y (hcomp y hy)
  obtain ⟨P₁, Q₁, ψ, hsets, hb₁, hcap, hside, hsign⟩ := hQ.exists_straightCap (φ := φ₂ ∘ Ψ)
    (e := fun y p => e y (p.1, μ p.2)) (τ := τ) (θ := fun _ => θ) (ρ := min (r / 3) 1)
    hmΨ.1.isSheet (lt_min (by linarith [hr.1]) one_pos)
    (fun y hy => ⟨hch' y hy, hθ, by simpa only [(he y hy).1] using hwall⟩)
    (fun y hy z hz => by
      have hz := connectedComponentIn_subset _ _ hz
      simp [(he y hy).1, (he z hz).1, (he y hy).2.1, (he z hz).2.1])
    (fun y hy z hz h => (h (hf.isPreconnected.subset_connectedComponentIn hy subset_rfl hz)).elim)
    hcov' hpar₁
  refine ⟨P₁, _, Q₁, ψ, (hmv.trans hmΨ.1).trans ?_, ?_, hb₁, hcap, .of_side_eq hside hsign ?_⟩
  · exact .of_path hsets (.const hmΨ.1.isSheet) (F := 0) continuousOn_const fun y _ => by simp
  · exact ((Piece.IsMovedSheet.of_path hsets.symm (.const hcap.isSheet_piece) (F := 0)
      continuousOn_const fun y _ => by simp).trans hmΨ.2).trans hmv'
  · rw [hcap.isFilling.filled, hQ.filled]

end FurtherTheorems.ZeroSurgery
