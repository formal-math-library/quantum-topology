/-
Geometrically finite groups with full limit set are finitely generated.
-/
import Canon.Lemmas.Kleinian.GeometricallyFinite.CuspFinite
import Canon.Lemmas.Kleinian.GeometricallyFinite.CuspStabiliser
import Canon.Lemmas.Kleinian.Jordan.Growth

/-!
# Finite generation

Let every point of the sphere be radial or bounded parabolic for a discrete group.  One may take
one cusp in each orbit.  Every point of space is near the orbit of the base point or moved little
by a parabolic element at a cusp, and points moved by exactly the threshold lie on horospheres,
which are connected and near the orbit.  Along a segment between two orbit points, replacing the
thin pieces by paths on horospheres, the nearby orbit points change by finitely many elements
only, which therefore generate.

## Main results

* `Kleinian.fg_of_forall_radial_or_boundedParabolic`: finite generation.
-/

open Filter Topology Set Metric
open Hyperbolic Hyperbolic.UpperHalfSpace Kleinian.Jordan
open scoped MatrixGroups OnePoint

noncomputable section

namespace Kleinian

variable {Γ : Subgroup SL(2, ℂ)}

/-- Every point of space lies on a chord of the sphere. -/
theorem mem_chords_univ (p : Hyperbolic.UpperHalfSpace) : p ∈ chords (univ : Set (OnePoint ℂ)) :=
  ⟨rescale p.z p.t p.t_pos, 1, one_pos, trivial, trivial,
    (rescale_smul_basePoint p.z p.t p.t_pos).trans rfl⟩

/-- Hyperbolic cosines determine distances. -/
theorem dist_eq_of_cosh_eq {p q p' q' : Hyperbolic.UpperHalfSpace}
    (h : Real.cosh (dist p q) = Real.cosh (dist p' q')) : dist p q = dist p' q' :=
  le_antisymm (by simpa [abs_of_nonneg dist_nonneg] using Real.cosh_le_cosh.1 h.le)
    (by simpa [abs_of_nonneg dist_nonneg] using Real.cosh_le_cosh.1 h.ge)

/-- The conjugates of a parabolic element by the elements fixing its fixed point move each point
as far as it does. -/
theorem dist_conj_smul_eq [DiscreteTopology Γ] {τ δ : SL(2, ℂ)} (hτ : τ ∈ Γ) (hδ : δ ∈ Γ)
    (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) {x : OnePoint ℂ}
    (hfix : moebiusAtInfinity τ x = x) (hδx : moebiusAtInfinity δ x = x)
    (p : Hyperbolic.UpperHalfSpace) :
    dist p ((δ * τ * δ⁻¹) • p) = dist p (τ • p) := by
  obtain ⟨G, hG⟩ := exists_moebiusAtInfinity_infty_eq x
  change moebiusAtInfinity G ∞ = x at hG
  subst hG
  rw [← dist_smul δ⁻¹ p, show δ⁻¹ • (δ * τ * δ⁻¹) • p = τ • δ⁻¹ • p by simp [mul_smul]]
  refine dist_eq_of_cosh_eq ?_
  rw [cosh_dist_parabolic_smul hpar hfix, cosh_dist_parabolic_smul hpar hfix]
  have hδx' := moebiusAtInfinity_inv_eq_self hδx
  have hd := norm_apply_zero_zero_eq_one hτ (inv_mem hδ) hpar hfix hδx'
  have e : G⁻¹ • δ⁻¹ • p = (G⁻¹ * δ⁻¹ * G) • G⁻¹ • p := by simp [mul_smul]
  have hn : Complex.normSq ((G⁻¹ * δ⁻¹ * G) 0 0) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hd, one_pow]
  rw [e, smul_t_of_lower_left_eq_zero _ (apply_one_zero_eq_zero_of_fixed hδx'), hn, one_mul]

/-- **A discrete group for which every point of the sphere is radial or bounded parabolic is
finitely generated.** -/
theorem fg_of_forall_radial_or_boundedParabolic [DiscreteTopology Γ]
    (h : ∀ x, IsRadialPoint Γ x ∨ IsBoundedParabolicPoint Γ univ x) : Γ.FG := by
  classical
  obtain ⟨X₀, hX₀⟩ :=
    exists_isGeometricallyFiniteOn (Γ := Γ) isClosed_univ (fun _ _ _ _ => trivial) fun x _ => h x
  -- one cusp in each orbit
  let P : OnePoint ℂ → OnePoint ℂ → Prop := fun x z =>
    z ∈ X₀ ∧ ∃ γ ∈ Γ, moebiusAtInfinity γ z = x
  let rep : OnePoint ℂ → OnePoint ℂ := fun x => Classical.epsilon (P x)
  have hrep : ∀ x ∈ X₀, P x (rep x) := fun x hx =>
    Classical.epsilon_spec ⟨x, hx, 1, one_mem Γ, moebiusAtInfinity_one x⟩
  have hrep_eq : ∀ x x', (∃ γ ∈ Γ, moebiusAtInfinity γ x = x') → rep x = rep x' := by
    rintro x _ ⟨γ, hγ, rfl⟩
    refine congrArg Classical.epsilon (funext fun z => propext (and_congr_right' ⟨?_, ?_⟩))
    · rintro ⟨δ, hδ, rfl⟩
      exact ⟨γ * δ, mul_mem hγ hδ, moebiusAtInfinity_mul γ δ z⟩
    · rintro ⟨δ, hδ, e⟩
      exact ⟨γ⁻¹ * δ, mul_mem (inv_mem hγ) hδ, by
        rw [moebiusAtInfinity_mul, e, moebiusAtInfinity_inv_apply]⟩
  set X := rep '' X₀
  have hX : IsGeometricallyFiniteOn Γ univ X := by
    refine ⟨hX₀.finite.image _, ?_, fun y hy => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hX₀.isBoundedParabolicPoint _ (hrep x hx).1
    · refine (hX₀.radial_or_cusp y hy).imp_right fun ⟨x, hx, γ, hγ, e⟩ => ?_
      obtain ⟨δ, hδ, eδ⟩ := (hrep x hx).2
      exact ⟨_, mem_image_of_mem _ hx, γ * δ, mul_mem hγ hδ, by
        rw [moebiusAtInfinity_mul, eδ, e]⟩
  have hone : ∀ x ∈ X, ∀ x' ∈ X, (∃ γ ∈ Γ, moebiusAtInfinity γ x = x') → x = x' := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ ⟨γ, hγ, e⟩
    obtain ⟨-, δ, hδ, ea⟩ := hrep a ha
    obtain ⟨-, δ', hδ', ea'⟩ := hrep a' ha'
    refine hrep_eq a a' ⟨δ' * γ * δ⁻¹, mul_mem (mul_mem hδ' hγ) (inv_mem hδ), ?_⟩
    conv_lhs => rw [← ea]
    rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply, e, ea']
  choose! τ hτ using fun x hx => (hX.isBoundedParabolicPoint x hx).1
  obtain ⟨η₀, hη₀, -, hη₀le⟩ := exists_pos_le_dist_smul Γ 0
  set η := min η₀ (1 / 2)
  have hη : 0 < η := lt_min hη₀ (by norm_num)
  obtain ⟨C, hC⟩ := hX.exists_dist_le_or_dist_smul_lt isClosed_univ (fun _ _ _ _ => trivial) hτ hη
  have hhor : ∀ x ∈ X, ∃ Cx, ∀ p, dist p (τ x • p) = η →
      ∃ δ ∈ Γ, dist (δ • basePoint) p ≤ Cx := fun x hx =>
    (hX.isBoundedParabolicPoint x hx).exists_dist_le_of_dist_smul_eq
      (hτ x hx).1 (hτ x hx).2.1 (hτ x hx).2.2 hη
  choose! Cx hCx using hhor
  obtain ⟨B, hB⟩ := (hX.finite.image Cx).bddAbove
  set C' := max (max C B) 0
  set F := {δ : SL(2, ℂ) | δ ∈ Γ ∧ dist basePoint (δ • basePoint) ≤ 2 * C' + 1}
  set Γ' := Subgroup.closure F
  refine (Subgroup.fg_iff _).2 ⟨F, ?_, finite_dist_basePoint_le Γ _⟩
  refine le_antisymm ((Subgroup.closure_le _).2 fun δ hδ => hδ.1) fun γ hγ => ?_
  -- the elements near a point
  let R : Hyperbolic.UpperHalfSpace → Prop := fun p => ∃ δ ∈ Γ', dist (δ • basePoint) p ≤ C'
  have hsub : Γ' ≤ Γ := (Subgroup.closure_le _).2 fun δ hδ => hδ.1
  have hstep : ∀ p q, dist p q ≤ 1 → R p → (∃ δ ∈ Γ, dist (δ • basePoint) q ≤ C') → R q := by
    rintro p q hpq ⟨δ, hδ, hd⟩ ⟨δ', hδ', hd'⟩
    refine ⟨δ', ?_, hd'⟩
    rw [← mul_inv_cancel_left δ δ']
    refine mul_mem hδ (Subgroup.subset_closure ⟨mul_mem (inv_mem (hsub hδ)) hδ', ?_⟩)
    rw [mul_smul, ← dist_smul δ, smul_inv_smul]
    linarith [dist_triangle (δ • basePoint) p (δ' • basePoint), dist_triangle p q (δ' • basePoint),
      dist_comm q (δ' • basePoint)]
  -- thin points
  let thin : Hyperbolic.UpperHalfSpace → Prop := fun p =>
    ∃ x ∈ X, ∃ k ∈ Γ, dist p ((k * τ x * k⁻¹) • p) < η
  have hnear : ∀ p, ¬thin p → ∃ δ ∈ Γ, dist (δ • basePoint) p ≤ C' := fun p hp => by
    obtain ⟨δ, hδ, hd⟩ := (hC p (mem_chords_univ p)).resolve_right hp
    exact ⟨δ, hδ, hd.trans (le_trans (le_max_left _ _) (le_max_left _ _))⟩
  have hconj : ∀ x ∈ X, ∀ k ∈ Γ, k * τ x * k⁻¹ ∈ Γ ∧
      ((k * τ x * k⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧
      moebiusAtInfinity (k * τ x * k⁻¹) (moebiusAtInfinity k x) = moebiusAtInfinity k x :=
    fun x hx k hk => ⟨mul_mem (mul_mem hk (hτ x hx).1) (inv_mem hk), by
      simpa using (isParabolic_conj_iff' k⁻¹ (τ x)).2 (hτ x hx).2.1, by
      rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply,
        (hτ x hx).2.2]⟩
  have horbit : ∀ δ ∈ Γ, ¬thin (δ • basePoint) := by
    rintro δ hδ ⟨x, hx, k, hk, hlt⟩
    obtain ⟨h1, h2, h3⟩ := hconj x hx k hk
    refine absurd (hlt.trans_le (min_le_left _ _)) (not_lt.2 ?_)
    have := hη₀le _ (mul_mem (mul_mem (inv_mem hδ) h1) hδ) ((isParabolic_conj_iff' δ _).2 h2)
      ⟨moebiusAtInfinity δ⁻¹ (moebiusAtInfinity k x), by
        rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_apply_inv, h3]⟩
      basePoint (dist_self _).le
    rwa [mul_smul, mul_smul, ← dist_smul δ, smul_inv_smul] at this
  -- along one horosphere
  have hlevel : ∀ x ∈ X, ∀ k ∈ Γ, ∀ p q, dist p ((k * τ x * k⁻¹) • p) = η →
      dist q ((k * τ x * k⁻¹) • q) = η → R p → R q := by
    intro x hx k hk p q hp hq hRp
    set σ := k * τ x * k⁻¹
    obtain ⟨-, h2, h3⟩ := hconj x hx k hk
    obtain ⟨G, hG⟩ := exists_moebiusAtInfinity_infty_eq (moebiusAtInfinity k x)
    change moebiusAtInfinity G ∞ = moebiusAtInfinity k x at hG
    rw [← hG] at h3
    set a := G⁻¹ • p with ha
    set b := G⁻¹ • q with hb
    have hab : a.t = b.t := by
      have e1 := cosh_dist_parabolic_smul h2 h3 p
      have e2 := cosh_dist_parabolic_smul h2 h3 q
      rw [hp] at e1
      rw [hq] at e2
      have hv : Complex.normSq ((G⁻¹ * σ * G) 0 0 * (G⁻¹ * σ * G) 0 1) ≠ 0 := by
        rw [ne_eq, Complex.normSq_eq_zero]
        exact (parabolic_coordinates h2 h3).2.2
      have e := e1.symm.trans e2
      rw [add_right_inj, div_eq_mul_inv, div_eq_mul_inv, mul_right_inj' hv, inv_inj,
        mul_right_inj' two_ne_zero] at e
      exact (pow_left_inj₀ a.t_pos.le b.t_pos.le two_ne_zero).1 e
    let path : ℝ → Hyperbolic.UpperHalfSpace := fun u =>
      G • Hyperbolic.UpperHalfSpace.mk (a.z + (u : ℂ) * (b.z - a.z)) a.t a.t_pos
    have hpc : Continuous path := (isometry_smul Hyperbolic.UpperHalfSpace G).continuous.comp
      (Hyperbolic.UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff.2
        (show Continuous fun u : ℝ => ((a.z + (u : ℂ) * (b.z - a.z), a.t) : ℂ × ℝ) by fun_prop))
    have hon : ∀ u, dist (path u) (σ • path u) = η := fun u => by
      rw [← hp]
      refine dist_eq_of_cosh_eq ?_
      rw [cosh_dist_parabolic_smul h2 h3, cosh_dist_parabolic_smul h2 h3]
      simp [path, ha]
    have hnp : ∀ u, ∃ δ ∈ Γ, dist (δ • basePoint) (path u) ≤ C' := fun u => by
      obtain ⟨δ, hδ, hd⟩ := hCx x hx (k⁻¹ • path u) (by
        rw [← hon u, ← dist_smul k, smul_inv_smul]
        simp [σ, mul_smul])
      refine ⟨k * δ, mul_mem hk hδ, ?_⟩
      rw [mul_smul, ← dist_smul k⁻¹, inv_smul_smul]
      exact hd.trans ((hB (mem_image_of_mem _ hx)).trans
        ((le_max_right C B).trans (le_max_left _ _)))
    have hlc : IsLocallyConstant fun u => R (path u) := by
      refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun u => ?_
      filter_upwards [hpc.continuousAt.eventually (closedBall_mem_nhds (path u) one_pos)] with v hv
      exact propext ⟨fun hR => hstep _ _ hv hR (hnp u),
        fun hR => hstep _ _ (by rwa [dist_comm]) hR (hnp v)⟩
    have e0 : path 0 = p := by
      simp only [path, Complex.ofReal_zero, zero_mul, add_zero]
      exact smul_inv_smul G p
    have e1 : path 1 = q := by
      simp only [path, Complex.ofReal_one, one_mul, add_sub_cancel]
      rw [show Hyperbolic.UpperHalfSpace.mk b.z a.t a.t_pos = b from
        Hyperbolic.UpperHalfSpace.ext rfl hab, hb,
        smul_inv_smul]
    have := hlc.apply_eq_of_preconnectedSpace (0 : ℝ) 1
    simp only [e0, e1] at this
    exact this ▸ hRp
  -- along the segment
  obtain ⟨f, hf, hf0, hfd⟩ := exists_geodesic basePoint (γ • basePoint)
  set d := dist basePoint (γ • basePoint)
  have hd0 : 0 ≤ d := dist_nonneg
  have hfc := hf.continuous
  set K := {s | s ∈ Icc 0 d ∧ ¬thin (f s)}
  have hK : IsClosed K := by
    have : K = Icc 0 d ∩ ⋂ x ∈ X, ⋂ k ∈ Γ, {s | η ≤ dist (f s) ((k * τ x * k⁻¹) • f s)} := by
      ext s
      simp [K, thin]
    rw [this]
    exact isClosed_Icc.inter (isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_le continuous_const
        (hfc.dist ((isometry_smul Hyperbolic.UpperHalfSpace _).continuous.comp hfc)))
  have hnearK : ∀ s ∈ K, ∃ δ ∈ Γ, dist (δ • basePoint) (f s) ≤ C' := fun s hs => hnear _ hs.2
  set L := {s | s ∈ K ∧ R (f s)}
  have hL0 : (0 : ℝ) ∈ L := ⟨⟨⟨le_rfl, hd0⟩, by
    rw [hf0]; simpa using horbit 1 (one_mem Γ)⟩, 1, one_mem _, by
    rw [hf0, one_smul, dist_self]; exact le_max_right _ _⟩
  have hdist : ∀ s t, dist (f s) (f t) = |s - t| := fun s t => by
    rw [hf.dist_eq, Real.dist_eq]
  have hLc : IsClosed L := by
    refine isClosed_iff_clusterPt.2 fun s hs => ?_
    have hsK : s ∈ K := isClosed_iff_clusterPt.1 hK s (hs.mono (principal_mono.2 fun t ht => ht.1))
    obtain ⟨t, ht, htL⟩ := mem_closure_iff_nhds.1 (mem_closure_iff_clusterPt.2 hs) _
      (closedBall_mem_nhds s one_pos)
    exact ⟨hsK, hstep _ _ (by rw [hdist, ← Real.dist_eq]; exact ht) htL.2 (hnearK s hsK)⟩
  have hLb : BddAbove L := ⟨d, fun s hs => hs.1.1.2⟩
  obtain ⟨hsK, hsR⟩ := hLc.csSup_mem ⟨0, hL0⟩ hLb
  set s := sSup L
  have hdK : d ∈ K := ⟨⟨hd0, le_rfl⟩, by rw [hfd]; exact horbit γ hγ⟩
  suffices hsd : s = d by
    rw [hsd, hfd] at hsR
    obtain ⟨δ, hδ, hdist'⟩ := hsR
    rw [← mul_inv_cancel_left δ γ]
    refine mul_mem hδ (Subgroup.subset_closure ⟨mul_mem (inv_mem (hsub hδ)) hγ, ?_⟩)
    rw [mul_smul, ← dist_smul δ, smul_inv_smul]
    linarith [le_max_right (max C B) (0 : ℝ)]
  by_contra hne
  have hlt : s < d := lt_of_le_of_ne hsK.1.2 hne
  -- nothing of `K` just after the last point
  have hgap1 : ∀ t ∈ K, s < t → s + 1 < t := fun t ht hst => by
    by_contra hle
    exact not_lt.2 (le_csSup hLb (show t ∈ L from ⟨ht, hstep _ _ (by
      rw [hdist, abs_of_neg (sub_neg.2 hst)]; linarith) hsR (hnearK t ht)⟩)) hst
  set T := K ∩ Icc (s + 1) d
  have hsd1 : s + 1 < d := hgap1 d hdK hlt
  obtain ⟨htK, ht1⟩ := (hK.inter isClosed_Icc).csInf_mem (s := T) ⟨d, hdK, hsd1.le, le_rfl⟩
    ⟨s + 1, fun u hu => hu.2.1⟩
  set t := sInf T
  have hst : s < t := by linarith [ht1.1]
  have hgap : ∀ u ∈ Ioo s t, thin (f u) := fun u hu => by
    by_contra hu'
    have huK : u ∈ K := ⟨⟨hsK.1.1.trans hu.1.le, hu.2.le.trans htK.1.2⟩, hu'⟩
    exact not_lt.2 (csInf_le ⟨s + 1, fun v hv => hv.2.1⟩
      (show u ∈ T from ⟨huK, (hgap1 u huK hu.1).le, huK.1.2⟩)) hu.2
  -- one cusp on the gap
  choose xs hxs ks hks hlts using fun u : Ioo s t => hgap u u.2
  set y : Ioo s t → OnePoint ℂ := fun u => moebiusAtInfinity (ks u) (xs u)
  have hsame : ∀ u v : Ioo s t, ∀ q, dist q ((ks u * τ (xs u) * (ks u)⁻¹) • q) < η →
      dist q ((ks v * τ (xs v) * (ks v)⁻¹) • q) < η → y v = y u := fun u v q hu hv => by
    obtain ⟨a1, a2, a3⟩ := hconj _ (hxs u) _ (hks u)
    obtain ⟨b1, b2, b3⟩ := hconj _ (hxs v) _ (hks v)
    exact eq_of_dist_smul_lt a1 b1 a2 b2 a3 b3 (hu.trans_le (min_le_right _ _))
      (hv.trans_le (min_le_right _ _))
  have hlc : IsLocallyConstant y := by
    refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun u => ?_
    have hcont : Continuous fun v : Ioo s t =>
        dist (f v) ((ks u * τ (xs u) * (ks u)⁻¹) • f v) :=
      (hfc.comp continuous_subtype_val).dist
        ((isometry_smul Hyperbolic.UpperHalfSpace _).continuous.comp
          (hfc.comp continuous_subtype_val))
    filter_upwards [(hcont.tendsto u).eventually (eventually_lt_nhds (hlts u))] with v hv
    exact hsame u v _ hv (hlts v)
  have : PreconnectedSpace (Ioo s t) := Subtype.preconnectedSpace isPreconnected_Ioo
  set u₀ : Ioo s t := ⟨(s + t) / 2, by linarith, by linarith⟩
  set σ := ks u₀ * τ (xs u₀) * (ks u₀)⁻¹
  have hσ : ∀ u : Ioo s t, dist (f u) (σ • f u) < η := fun u => by
    have hy : moebiusAtInfinity (ks u) (xs u) = moebiusAtInfinity (ks u₀) (xs u₀) :=
      hlc.apply_eq_of_preconnectedSpace u u₀
    set g := (ks u₀)⁻¹ * ks u
    have hgm : g ∈ Γ := mul_mem (inv_mem (hks u₀)) (hks u)
    have hg : moebiusAtInfinity g (xs u) = xs u₀ := by
      rw [moebiusAtInfinity_mul, hy, moebiusAtInfinity_inv_apply]
    have ex : xs u = xs u₀ := hone _ (hxs u) _ (hxs u₀) ⟨g, hgm, hg⟩
    rw [ex] at hg
    refine lt_of_eq_of_lt ?_ (hlts u)
    rw [ex]
    obtain ⟨b1, b2, b3⟩ := hτ _ (hxs u₀)
    have := dist_conj_smul_eq b1 hgm b2 b3 hg ((ks u₀)⁻¹ • f u)
    rw [← dist_smul (ks u₀) _ ((g * _ * g⁻¹) • _), ← dist_smul (ks u₀) _ (τ _ • _),
      smul_inv_smul] at this
    simpa [σ, g, mul_smul] using this.symm
  have hends : ∀ u ∈ Icc s t, u ∈ K → dist (f u) (σ • f u) = η := fun u hu huK => by
    refine le_antisymm ?_ (not_lt.1 fun hlt' => huK.2 ⟨_, hxs u₀, _, hks u₀, hlt'⟩)
    have hsub' : Ioo s t ⊆ {v | dist (f v) (σ • f v) ≤ η} := fun v hv => (hσ ⟨v, hv⟩).le
    exact closure_minimal hsub' (isClosed_le
      (hfc.dist ((isometry_smul Hyperbolic.UpperHalfSpace _).continuous.comp hfc)) continuous_const)
      (by rwa [closure_Ioo hst.ne])
  have htR : R (f t) := hlevel _ (hxs u₀) _ (hks u₀) _ _
    (hends s ⟨le_rfl, hst.le⟩ hsK) (hends t ⟨hst.le, le_rfl⟩ htK) hsR
  exact not_lt.2 (le_csSup hLb (show t ∈ L from ⟨htK, htR⟩)) hst

end Kleinian

end
