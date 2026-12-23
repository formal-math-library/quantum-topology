/-
A smooth simple loop that carries a given invariant of loops.
-/
import Canon.Bridge.Proofs.Kuperberg.SurfaceSmoothing
import Canon.Lemmas.BorderedFloer.DiagramExistence.PlaneSmoothing
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.FurtherProofs.TautFoliation.Holonomy.SimpleLoop
import Canon.Lemmas.StableMappingClass.EarleEells.SurfaceModel.InjectiveOpen
import Canon.Lemmas.Surface.LoopHomotopic
import Canon.Lemmas.Surface.SmoothIsotopyHomotopy

/-!
# Smooth simple loops with a given property

A simple loop of a smooth surface, with no smoothness, is the core of an embedded annulus, or of a
Möbius band; then twice the loop is homotopic to such a core.  The annulus becomes smooth near its
core after an isotopy.  So if the values of the loops in a group are multiplicative and invariant
under homotopies, and some value is not one, then neither is the value of some smooth simple loop.

## Main results

* `exists_annulus`: the annulus.
* `exists_smooth_core`: its core becomes smooth.
* `IsPathHom.exists_smooth_loop`: the smooth loop.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherProofs.TautFoliation

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- A simple closed curve of a surface is homotopic to the core of a strip, twisted or not. -/
theorem exists_strip (hX : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source) {γ : ℝ → X}
    (hγ : Continuous γ) (hp : Periodic γ 1) (hi : ∀ s t, γ s = γ t → ∃ n : ℤ, t = s + n) :
    ∃ (ε : ℝ) (Θ : ℝ × ℝ → X), (ε = 1 ∨ ε = -1) ∧ Continuous Θ ∧
      (∀ x y, Θ (x + 1, y) = Θ (x, ε * y)) ∧ (∀ p q : ℝ × ℝ, |p.2| ≤ 1 → |q.2| ≤ 1 → Θ p = Θ q →
        ∃ n : ℤ, q = (p.1 + n, ε ^ n * p.2)) ∧ Surface.LoopHomotopic γ fun t => Θ (t, 0) := by
  let D : Canon.AxisCrossings X Unit Empty :=
    { curve := fun _ => γ
      continuous_curve := fun _ => hγ
      periodic_curve := fun _ => hp
      curve_injective_mod := fun _ => hi
      fst := Empty.elim
      snd := Empty.elim
      fstTime := Empty.elim
      sndTime := Empty.elim
      sign := Empty.elim
      sign_eq := nofun
      fst_ne_snd := nofun
      chart := Empty.elim
      mem_source := nofun
      map_point := nofun
      eq_point := nofun
      im_eq_zero_iff := nofun
      re_eq_zero_iff := nofun
      eventually_re_pos := nofun
      eventually_im_pos := nofun
      point_injective := nofun
      exists_crossing := fun i j h => (h rfl).elim }
  obtain ⟨Θ, -, -, -, hΘ, -⟩ := D.exists_isStraight hX
  obtain ⟨δ, hδ, h⟩ := Surface.LoopHomotopic.of_range_subset_range hγ hp hi (Θ ()).continuous_core
    (Θ ()).periodic_core (Θ ()).core_injective_mod (hΘ ()).ge
  obtain ⟨m, rfl, hm, ht⟩ : ∃ m : ℤ, δ = m ∧ (m * m : ℝ) = 1 ∧ (Θ ()).twist ^ m = (Θ ()).twist := by
    obtain rfl | rfl := hδ
    · exact ⟨1, by simp⟩
    · refine ⟨-1, by simp, by simp, ?_⟩
      obtain h | h := (Θ ()).twist_eq <;> simp [h]
  refine ⟨(Θ ()).twist, fun p => (Θ ()).toFun (m * p.1, p.2), (Θ ()).twist_eq,
    (Θ ()).continuous_toFun.comp (by fun_prop), fun x y => ?_, fun p q h1 h2 h3 => ?_, h⟩
  · dsimp only
    rw [mul_add, mul_one, (Θ ()).map_add_int, ht]
  · obtain ⟨n, hn⟩ := (Θ ()).injective_mod (m * p.1, p.2) (m * q.1, q.2) h1 h2 h3
    obtain ⟨h4, h5⟩ := Prod.ext_iff.1 hn
    refine ⟨m * n, Prod.ext ?_ ?_⟩
    · push_cast
      linear_combination m * h4 + (p.1 - q.1) * hm
    · rw [zpow_mul, ht]
      exact h5

/-- A simple closed curve of a surface, run once or twice, is homotopic to the core of an embedded
annulus. -/
theorem exists_annulus (hX : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source) {γ : ℝ → X}
    (hγ : Continuous γ) (hp : Periodic γ 1) (hi : ∀ s t, γ s = γ t → ∃ n : ℤ, t = s + n) :
    ∃ (m : ℕ) (θ : ℂ → X), (m = 1 ∨ m = 2) ∧ Continuous θ ∧
      (∀ z w, θ z = θ w ↔ ∃ n : ℤ, w = z + n) ∧
      Surface.LoopHomotopic (fun t => γ (m * t)) fun t => θ t := by
  obtain ⟨ε, Θ, hε, hΘ, hΘp, hΘi, h0⟩ := exists_strip hX hγ hp hi
  suffices h : ∃ (m : ℕ) (Φ : ℝ × ℝ → X), (m = 1 ∨ m = 2) ∧ Continuous Φ ∧
      (∀ x y, Φ (x + 1, y) = Φ (x, y)) ∧ (∀ p q : ℝ × ℝ, |p.2| < 1 → |q.2| < 1 → Φ p = Φ q →
        ∃ n : ℤ, q = (p.1 + n, p.2)) ∧
      Surface.LoopHomotopic (fun t => γ (m * t)) fun t => Φ (t, 0) by
    obtain ⟨m, Φ, hm, hΦ, hΦp, hΦi, hh⟩ := h
    let u := OpenPartialHomeomorph.univUnitBall (E := ℝ)
    have hu : ∀ y, |u y| < 1 := fun y => mem_ball_zero_iff.1 (u.map_source (mem_univ y))
    have hper : ∀ y, Periodic (fun x => Φ (x, y)) 1 := fun y x => hΦp x y
    refine ⟨m, fun z => Φ (z.re, u z.im), hm, hΦ.comp (Complex.continuous_re.prodMk
      (u.continuousOn.comp_continuous Complex.continuous_im fun _ => mem_univ _)),
      fun z w => ⟨fun h => ?_, ?_⟩, ?_⟩
    · obtain ⟨n, hn⟩ := hΦi _ _ (hu _) (hu _) h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hn
      exact ⟨n, Complex.ext (by simpa using h1)
        (by simpa using u.injOn (mem_univ _) (mem_univ _) h2)⟩
    · rintro ⟨n, rfl⟩
      simpa using ((hper (u z.im)).int_mul n z.re).symm
    · simpa [u] using hh
  rcases hε with rfl | rfl
  · refine ⟨1, Θ, .inl rfl, hΘ, fun x y => by rw [hΘp, one_mul], fun p q h1 h2 h => ?_, ?_⟩
    · simpa using hΘi p q h1.le h2.le h
    · simpa using h0
  · have h2 : ∀ x y, Θ (2 * (x + 1), y) = Θ (2 * x, y) := fun x y => by
      rw [show 2 * (x + 1) = 2 * x + 1 + 1 by ring, hΘp, hΘp]
      simp
    obtain ⟨H, hH, hH0, hH1, hHp⟩ := h0
    have h3 : Surface.LoopHomotopic (fun t => γ (2 * t)) fun t => Θ (2 * t, 0) :=
      ⟨fun p => H (p.1, 2 * p.2), hH.comp (by fun_prop), fun t => hH0 _, fun t => hH1 _,
        fun u t => by
          dsimp only
          rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, hHp, hHp]⟩
    refine ⟨2, fun p => Θ (2 * p.1, (2 + p.2) / 4), .inr rfl, hΘ.comp (by fun_prop),
      fun x y => h2 _ _, fun p q hp hq h => ?_, h3.trans ⟨fun p => Θ (2 * p.2, p.1 / 2),
      hΘ.comp (by fun_prop), fun t => by simp, fun t => by norm_num, fun u t => h2 _ _⟩⟩
    · rw [abs_lt] at hp hq
      obtain ⟨n, hn⟩ := hΘi (2 * p.1, (2 + p.2) / 4) (2 * q.1, (2 + q.2) / 4)
        (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hn
      obtain ⟨k, rfl⟩ | hodd := n.even_or_odd
      · rw [(Even.add_self k).neg_one_zpow] at h2
        refine ⟨k, Prod.ext ?_ ?_⟩
        · push_cast at h1
          linarith
        · linarith
      · rw [hodd.neg_one_zpow] at h2
        linarith

/-- The core of an embedded annulus of a smooth surface is homotopic to a smooth simple loop. -/
theorem exists_smooth_core [ChartedSpace E2 X] [IsManifold (𝓡 2) ∞ X] {θ : ℂ → X}
    (hθ : Continuous θ) (hi : ∀ z w, θ z = θ w ↔ ∃ n : ℤ, w = z + n) :
    ∃ c : ℝ → X, Surface.LoopHomotopic (fun t => θ t) c ∧
      (∀ s t, c s = c t → ∃ n : ℤ, t = s + n) ∧ ∀ t,
        ContDiffAt ℝ ∞ (fun s => chartAt E2 (c t) (c s)) t ∧
          deriv (fun s => chartAt E2 (c t) (c s)) t ≠ 0 := by
  let U : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let e : ℂ → ℂ := fun z => Complex.exp (2 * Real.pi * Complex.I * z)
  have hpi : 2 * Real.pi * Complex.I ≠ 0 := Complex.two_pi_I_ne_zero
  let E : C(ℂ, U) := ⟨fun z => ⟨e z, Complex.exp_ne_zero _⟩, by fun_prop⟩
  have hEi (z w : ℂ) : E z = E w ↔ ∃ n : ℤ, w = z + n := by
    rw [eq_comm, Subtype.ext_iff]
    refine Complex.exp_eq_exp_iff_exists_int.trans (exists_congr fun n => ?_)
    rw [show 2 * Real.pi * Complex.I * z + n * (2 * Real.pi * Complex.I) =
      2 * Real.pi * Complex.I * (z + n) by ring, mul_right_inj' hpi]
  have hEo : IsOpenMap E := U.isOpenEmbedding'.isOpenMap_iff.2
    (Complex.isOpenMap_exp.comp (Homeomorph.mulLeft₀ _ hpi).isOpenMap)
  have hEs : Surjective E := fun z => ⟨Complex.log z / (2 * Real.pi * Complex.I), Subtype.ext <| by
    show Complex.exp (2 * Real.pi * Complex.I * (Complex.log z / (2 * Real.pi * Complex.I))) = z
    rw [mul_div_cancel₀ _ hpi, Complex.exp_log z.2]⟩
  have hq := hEo.isQuotientMap E.continuous hEs
  have hf : FactorsThrough (⟨θ, hθ⟩ : C(ℂ, X)) E := fun z w h => (hi z w).2 ((hEi z w).1 h)
  let b : C(U, X) := hq.lift ⟨θ, hθ⟩ hf
  have hb (z : ℂ) : b (E z) = θ z := DFunLike.congr_fun (hq.lift_comp ⟨θ, hθ⟩ hf) z
  have hbi : Injective b := fun z w h => by
    obtain ⟨z, rfl⟩ := hEs z
    obtain ⟨w, rfl⟩ := hEs w
    rw [hb, hb] at h
    exact (hEi z w).2 ((hi z w).1 h)
  have hbo : IsOpenEmbedding b := .of_continuous_injective_isOpenMap b.continuous hbi
    (StableMappingClass.EarleEells.isOpenMap_of_injective
      (fun x => ⟨chartAt E2 x, mem_chart_source E2 x⟩) b.continuous hbi)
  let f : ℂ → X := extend Subtype.val b fun _ => θ 0
  have hfb (z : U) : f z = b z := Subtype.val_injective.extend_apply _ _ z
  obtain ⟨H, -, hH, hH0, -, -, -, hHd⟩ := BorderedFloer.exists_isotopy_localDiffeomorphAt U.2
    (f := f) ((funext hfb : (U : Set ℂ).domRestrict f = b) ▸ hbo) isClosed_empty (by simp)
    (isCompact_Icc.image (s := Icc (0 : ℝ) 1) (f := fun t : ℝ => e t) (by fun_prop))
    (image_subset_iff.2 fun t _ => (E t).2)
  have hEp (t : ℝ) : e (t + 1 : ℝ) = e t :=
    congrArg Subtype.val ((hEi _ _).2 ⟨1, by push_cast; rfl⟩).symm
  have hfe (z : ℂ) : f (e z) = θ z := (hfb (E z)).trans (hb z)
  refine ⟨fun t => H 1 (f (e t)), ⟨fun p => H (projIcc 0 1 zero_le_one p.1) (f (e p.2)), ?_,
    fun t => ?_, fun t => ?_, fun u t => ?_⟩, fun s t h => ?_, fun t => ?_⟩
  · simp only [hfe]
    exact hH.comp (((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_fst).prodMk
      (hθ.comp (Complex.continuous_ofReal.comp continuous_snd)))
  · simp [hH0, hfe]
  · simp
  · simp only [hEp]
  · simp only [hfe] at h
    obtain ⟨n, hn⟩ := (hi s t).1 ((H 1).injective h)
    exact ⟨n, by exact_mod_cast hn⟩
  · have hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞
        (chartAt E2 (H 1 (f (e t))) ∘ H 1 ∘ f) (e t) :=
      (hHd (e t) (.inr ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
        congrArg Subtype.val ((hEi _ _).2 ⟨⌊t⌋, by
          exact_mod_cast (Int.fract_add_floor t).symm⟩)⟩)).comp (K := 𝓘(ℝ, E2)) (P := E2)
        (PartialDiffeomorph.isLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, E2) ∞
          (Manifold.partialDiffeomorphOfChartSymm _
            (IsManifold.chart_mem_maximalAtlas _)).symm (mem_chart_source E2 _))
    have he : HasDerivAt (fun s : ℝ => e s) (e t * (2 * Real.pi * Complex.I)) t := by
      simpa using ((hasDerivAt_id (t : ℂ)).const_mul (2 * Real.pi * Complex.I)).cexp.comp_ofReal
    have hc := hd.contMDiffAt.contDiffAt
    refine ⟨hc.comp (f := fun s : ℝ => e s) t
      (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp.contDiffAt, ?_⟩
    have h := (hc.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t he
    rw [← mfderiv_eq_fderiv, ← hd.mfderivToContinuousLinearEquiv_coe (by simp)] at h
    exact h.deriv.trans_ne fun h0 => mul_ne_zero (Complex.exp_ne_zero _) hpi
      ((hd.mfderivToContinuousLinearEquiv (by simp)).map_eq_zero_iff.1 h0)

variable {G : Type*} [Group G] {τ : ∀ ⦃a b : X⦄, Path a b → G}

omit [T2Space X] in
/-- Freely homotopic loops have conjugate values. -/
theorem IsPathHom.eq_one_iff_of_loopHomotopic (hτ : IsPathHom τ) {γ γ' : ℝ → X}
    (h : Surface.LoopHomotopic γ γ') {a b : X} {w : Path a a} {w' : Path b b}
    (hw : ∀ t : I, w t = γ t) (hw' : ∀ t : I, w' t = γ' t) : τ w = 1 ↔ τ w' = 1 := by
  obtain ⟨H, hH, h0, h1, hp⟩ := h
  obtain rfl : H (0, 0) = a := by rw [h0, ← w.source, hw, Icc.coe_zero]
  obtain rfl : H (1, 0) = b := by rw [h1, ← w'.source, hw', Icc.coe_zero]
  have hp0 (u : ℝ) : H (u, 1) = H (u, 0) := by rw [← hp u 0, zero_add]
  have key : τ ((Path.segment ((0 : ℝ), (0 : ℝ)) (0, 1)).map hH) *
      τ ((Path.segment ((0 : ℝ), (1 : ℝ)) (1, 1)).map hH) =
        τ ((Path.segment ((0 : ℝ), (0 : ℝ)) (1, 0)).map hH) *
          τ ((Path.segment ((1 : ℝ), (0 : ℝ)) (1, 1)).map hH) := by
    rw [← hτ.trans, ← hτ.trans, ← Path.map_trans, ← Path.map_trans]
    exact hτ.eq_of_homotopic ((SimplyConnectedSpace.paths_homotopic _ _).map ⟨H, hH⟩)
  have e1 : (Path.segment ((0 : ℝ), (0 : ℝ)) (0, 1)).map hH = w.cast rfl (hp0 0) := by
    ext t
    simp [AffineMap.lineMap_apply, hw, h0]
  have e2 : (Path.segment ((0 : ℝ), (1 : ℝ)) (1, 1)).map hH =
      ((Path.segment (0, 0) (1, 0)).map hH).cast (hp0 0) (hp0 1) := by
    ext t
    simp [AffineMap.lineMap_apply, hp0]
  have e3 : (Path.segment ((1 : ℝ), (0 : ℝ)) (1, 1)).map hH = w'.cast rfl (hp0 1) := by
    ext t
    simp [AffineMap.lineMap_apply, hw', h1]
  rw [e1, e2, e3, cast_eq (τ := τ), cast_eq (τ := τ), cast_eq (τ := τ)] at key
  constructor
  · intro h
    rw [h, one_mul] at key
    exact mul_eq_left.1 key.symm
  · intro h
    rw [h, mul_one] at key
    exact mul_eq_right.1 key

/-- **Smooth simple loops with a given property.**  If the value of some loop of a smooth surface is
not one, then neither is the value of some smooth simple loop. -/
theorem IsPathHom.exists_smooth_loop [ChartedSpace E2 X] [IsManifold (𝓡 2) ∞ X]
    (hτ : IsPathHom τ) (h2 : ∀ g : G, g * g = 1 → g = 1) {a : X} (δ : Path a a) (hδ : τ δ ≠ 1) :
    ∃ c : ℝ → X, Continuous c ∧ Periodic c 1 ∧ (∀ s t, c s = c t → ∃ n : ℤ, t = s + n) ∧
      (∀ t, ContDiffAt ℝ ∞ (fun s => chartAt E2 (c t) (c s)) t ∧
        deriv (fun s => chartAt E2 (c t) (c s)) t ≠ 0) ∧
      ∀ {b : X} (w : Path b b), (∀ t : I, w t = c t) → τ w ≠ 1 := by
  have hX (x : X) : ∃ j : E2 → X, IsOpenEmbedding j ∧ x ∈ range j := by
    obtain ⟨r, hr, hball⟩ :=
      Metric.isOpen_iff.1 (chartAt E2 x).open_target _ (mem_chart_target E2 x)
    let e := (OpenPartialHomeomorph.univBall (chartAt E2 x x) r).trans (chartAt E2 x).symm
    have he : e.source = univ := eq_univ_of_forall fun z => ⟨by simp, hball
      (OpenPartialHomeomorph.univBall_target (chartAt E2 x x) hr ▸
        (OpenPartialHomeomorph.univBall _ r).map_source (by simp))⟩
    exact ⟨e, e.isOpenEmbedding he, 0, by simp [e]⟩
  obtain ⟨b, w, hw, hτw⟩ := hτ.exists_simple_loop hX δ hδ
  let γ : ℝ → X := w.extend ∘ Int.fract
  have hγ : Continuous γ := w.continuous_extend.continuousOn.comp_fract'' (by simp)
  have hγp : Periodic γ 1 := fun t => congrArg w.extend (Int.fract_add_one t)
  have hγw (t : I) : γ t = w t := by
    obtain rfl | ht := eq_or_ne t 1
    · simp [γ]
    · have ht : Int.fract (t : ℝ) = t := Int.fract_eq_self.2
        ⟨t.2.1, t.2.2.lt_of_ne fun h => ht (Subtype.ext h)⟩
      simp [γ, ht]
  have hγi (s t : ℝ) (h : γ s = γ t) : ∃ n : ℤ, t = s + n := by
    have hI (t : ℝ) : Int.fract t ∈ I := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have h1 (t : ℝ) : (⟨_, hI t⟩ : I) ∈ ({1}ᶜ : Set I) := fun h =>
      (Int.fract_lt_one t).ne (congrArg Subtype.val h)
    have h' := hw (h1 s) (h1 t) (by simpa [γ, hI] using h)
    obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 (congrArg Subtype.val h').symm
    exact ⟨n, by linarith⟩
  obtain ⟨m, θ, hm, hθ, hθi, h1⟩ := exists_annulus (fun x =>
    ⟨(chartAt E2 x).transHomeomorph Complex.orthonormalBasisOneI.repr.symm.toHomeomorph,
      mem_chart_source E2 x⟩) hγ hγp hγi
  obtain ⟨c, h3, hci, hcs⟩ := exists_smooth_core hθ hθi
  obtain ⟨v, hv, hτv⟩ : ∃ v : Path b b, (∀ t : I, v t = γ (m * t)) ∧ τ v ≠ 1 := by
    obtain rfl | rfl := hm
    · exact ⟨w, fun t => by simp [hγw], hτw⟩
    · refine ⟨w.trans w, fun t => ?_, fun h => hτw (h2 _ (hτ.trans w w ▸ h))⟩
      rw [Path.trans_apply, Nat.cast_ofNat]
      split_ifs
      · rw [← hγw]
      · rw [← hγw, ← hγp, sub_add_cancel]
  have hc := h1.trans h3
  obtain ⟨H, hH, -, hH1, hHp⟩ := id hc
  exact ⟨c, (hH.comp (continuous_const.prodMk continuous_id)).congr hH1,
    fun t => by rw [← hH1, hHp, hH1], hci, hcs,
    fun w hw h => hτv ((hτ.eq_one_iff_of_loopHomotopic hc hv hw).2 h)⟩

end FurtherProofs.TautFoliation
