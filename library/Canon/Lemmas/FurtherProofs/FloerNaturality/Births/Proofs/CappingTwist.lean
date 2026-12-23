/-
Diffeomorphisms that become isotopic to the identity after surgery on a circle.
-/
import Canon.Lemmas.Analysis.SmoothClamp
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BendTheory
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CapMotions

/-!
# The kernel of capping

A diffeomorphism of a based surface that is the identity near a circle, and becomes isotopic to the
identity on the capped surface with the basepoint and the two new points at rest, is a power of the
twist about the circle, up to isotopy off the basepoint.

Route: only the fundamental group matters. Loops off the circle keep their classes. The ends of a
loop that crosses the circle are moved round it, so the loop is multiplied by a power of the circle,
which a twist undoes.

## Main results

* `FurtherProofs.FloerNaturality.Cut.exists_twist_isTrivial`
-/

noncomputable section

open Set Filter Function Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff Topology unitInterval

open Homeomorph (fixing IsotopicThrough)
open Path.Homotopic.Quotient renaming mk → qmk

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface}

/-- Paths in a band are determined by the ends of their lifts. -/
private theorem mk_trans_eq_of_lift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace Y] (G : C(Y, X)) {a b b' c : X} {p : Path a b} {q : Path b c}
    {p' : Path a b'} {q' : Path b' c} {u v v' w : Y} (P : Path u v) (Q : Path v w) (P' : Path u v')
    (Q' : Path v' w) (hp : ∀ t, p t = G (P t)) (hq : ∀ t, q t = G (Q t))
    (hp' : ∀ t, p' t = G (P' t)) (hq' : ∀ t, q' t = G (Q' t)) :
    (qmk p).trans (qmk q) = (qmk p').trans (qmk q') := by
  obtain rfl : G u = a := by rw [← p.source, hp, P.source]
  obtain rfl : G v = b := by rw [← p.target, hp, P.target]
  obtain rfl : G v' = b' := by rw [← p'.target, hp', P'.target]
  obtain rfl : G w = c := by rw [← q.target, hq, Q.target]
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.eq, show p = P.map G.continuous from Path.ext (funext hp),
    show q = Q.map G.continuous from Path.ext (funext hq),
    show p' = P'.map G.continuous from Path.ext (funext hp'),
    show q' = Q'.map G.continuous from Path.ext (funext hq'), ← Path.map_trans, ← Path.map_trans]
  exact (SimplyConnectedSpace.paths_homotopic _ _).map G

/-- The map of the fundamental groups on the class of a path. -/
theorem BasedSurface.Diffeo.loops_fromPath {F' : BasedSurface} (g : Diffeo F F')
    {p : Path F.point F.point} {p' : Path F'.point F'.point} (h : ∀ t, p' t = g (p t)) :
    g.loops (FundamentalGroup.fromPath (qmk p)) = FundamentalGroup.fromPath (qmk p') := by
  rw [Diffeo.loops, FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg qmk (Path.ext (funext fun t => (h t).symm))

/-- The twist of a band depends on its middle strip only. -/
private theorem twist_comp_height {b : ℝ × ℝ → F} (hb : IsAnnularBand (𝓡 2) b) {s : ℝ → ℝ}
    (hbs : IsAnnularBand (𝓡 2) fun q => b (q.1, s q.2)) (hs : ∀ u, |u| ≤ 1 → s u = u) (n : ℤ)
    (x : F) : Band.twist (fun q => b (q.1, s q.2)) n x = Band.twist b n x := by
  by_cases h : ∃ q : ℝ × ℝ, |q.2| ≤ 1 ∧ b q = x
  · obtain ⟨q, hq, rfl⟩ := h
    have h1 := Band.twist_apply hbs n q
    simp only [Band.shear, hs _ hq] at h1
    exact h1.trans (Band.twist_apply hb n q).symm
  · rw [Band.twist_apply_of_forall_ne hbs n fun u v hv hx => h ⟨(u, v), by dsimp; linarith, ?_⟩,
      Band.twist_apply_of_forall_ne hb n fun u v hv hx => h ⟨(u, v), by dsimp; linarith, hx⟩]
    rwa [hs v (by linarith)] at hx

variable {K : Cut F}

/-- **The kernel of capping.** A diffeomorphism that is the identity near the circle of a cut and
becomes isotopic to the identity, with the basepoint and the centres of the caps at rest, is a power
of the twist about the circle, up to isotopy off the basepoint. -/
theorem Cut.exists_twist_isTrivial {g : Diffeo F F} {h : Diffeo K.base K.base}
    (hK : K.Induces K g h) (hg : ∀ x ∈ K.curve.range, ∀ᶠ y in 𝓝 x, g y = y)
    (hh : IsotopicThrough (fixing (insert K.base.point K.cap.centres))
      h.toDiffeomorph.toHomeomorph 1) :
    ∃ (t : Diffeo F F) (k : Diffeo K.base K.base), K.Induces K t k ∧ K.IsTwist t ∧
      (g.trans t).IsTrivial := by
  obtain ⟨H, hH⟩ := exists_isMotion hK hh
  obtain ⟨r, hr, htrack⟩ := hH.exists_track
  have hb := K.cap.isAnnularBand_band
  -- the band near the circle
  obtain ⟨δ₀, hδ₀, hfix₀⟩ := hb.exists_pos_forall_strip_mem (U := interior {y | g y = y})
    isOpen_interior fun t => mem_interior_iff_mem_nhds.2 (hg _ ⟨t, (K.cap.band_core t).symm⟩)
  set ρ := min r δ₀
  have hρ : 0 < ρ := lt_min hr hδ₀
  have hgb : ∀ q : ℝ × ℝ, |q.2| ≤ ρ → g (K.cap.band q) = K.cap.band q := fun q hq =>
    (interior_subset (hfix₀ q.1 q.2 (hq.trans (min_le_right _ _))) : _ ∈ {y | g y = y})
  -- the surface off the circle
  let ι : Fin 1 → ℝ × ℝ → F := fun _ => K.cap.band
  have hι : ∀ i, IsAnnularBand (𝓡 2) (ι i) := fun _ => hb
  have hd : Pairwise (Disjoint on fun i => range (ι i)) := fun i j h =>
    absurd (Subsingleton.elim i j) h
  have hA : coreCompl ι = K.curve.rangeᶜ := by
    ext y
    exact ⟨fun h ⟨t, ht⟩ => h 0 t ((K.cap.band_core t).trans ht),
      fun h i t ht => h ⟨t, (K.cap.band_core t).symm.trans ht⟩⟩
  have hAc : IsConnected (coreCompl ι) := hA ▸ K.isConnected
  have hx : F.point ∈ coreCompl ι := hA ▸ K.notMem
  have hside : ∀ s, coreSide s * ρ ≠ 0 := fun s => mul_ne_zero (coreSide_ne_zero s) hρ.ne'
  have habs : ∀ s, |coreSide s * ρ| = ρ := fun s => by cases s <;> simp [coreSide, abs_of_pos hρ]
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have hpc := (isOpen_coreCompl hι).isConnected_iff_isPathConnected.1 hAc
  have hj := fun s => hpc.joinedIn F.point hx (K.cap.band (0, coreSide s * ρ))
    (apply_mem_coreCompl hι hd 0 (q := (0, coreSide s * ρ)) (hside s))
  let w : ∀ (i : Fin 1) (s : Bool), Path F.point (ι i (0, coreSide s * ρ)) :=
    fun _ s => (hj s).somePath
  have hw : ∀ i s t, w i s t ∈ coreCompl ι := fun i s t => (hj s).somePath_mem t
  have hw' : ∀ s t, w 0 s t ∉ K.curve.range := fun s t => hA.le (hw 0 s t)
  -- the tracks of the ends
  choose m L hL using fun s => htrack (coreSide s * ρ) (hside s)
    ((habs s).trans_le (min_le_left _ _)) (hgb (0, coreSide s * ρ) (habs s).le)
  let q : ∀ s, Path (K.cap.band (0, coreSide s * ρ)) (K.cap.band (0, coreSide s * ρ)) := fun s =>
    ((L s).map hb.contMDiff.continuous).cast rfl
      (by simpa using (hb.apply_add_int 0 (coreSide s * ρ) (m s)).symm)
  let A : ∀ s, Path F.point (K.cap.band (0, coreSide s * ρ)) := fun s =>
    ((w 0 s).map g.toDiffeomorph.continuous).cast g.map_point.symm
      (hgb (0, coreSide s * ρ) (habs s).le).symm
  have hAw : ∀ s, (qmk (w 0 s)).trans (qmk (q s)) = qmk (A s) := fun s =>
    hH.mk_trans_track (w 0 s) (hw' s) (q s) (hL s) (A s) fun _ => rfl
  -- a twist off all this
  obtain ⟨ε, hε, hstrip⟩ := exists_forall_notMem_strips hι
    (K := {F.point} ∪ ⋃ s, range (A s)) (isCompact_singleton.union
      (isCompact_iUnion fun s => isCompact_range (A s).continuous))
    (union_subset (singleton_subset_iff.2 hx) (iUnion_subset fun s => range_subset_iff.2 fun t =>
      hA.ge (hK.apply_notMem (hw' s t))))
  set δ := min ε ρ / 3 with hδdef
  have hδ : 0 < δ := div_pos (lt_min hε hρ) three_pos
  have hδε' : 3 * δ ≤ ε := by rw [hδdef]; linarith [min_le_left ε ρ]
  have hδε : 2 * δ ≤ ε := by linarith
  have hδρ : 2 * δ ≤ ρ := by linarith [min_le_right ε ρ]
  obtain ⟨t, k, hk, hkt, ht, htout, htb, H', hH'⟩ := K.exists_twist hδ (m true - m false)
    fun q _ hqp => le_of_not_gt fun h => hstrip 0 q.1 q.2 (by
      rw [abs_lt]
      constructor <;> linarith) (.inl hqp)
  obtain ⟨s, hs, hs', hs1, hs2⟩ := SmoothReparam.exists_clamp one_pos one_lt_two
  have hbδ := hb.comp_height (φ := fun s => δ * (s + 1)) (by fun_prop)
    (fun s t h => by simpa [hδ.ne'] using h) fun s => by simp [hδ.ne']
  have hbs := hbδ.comp_height hs (strictMono_of_deriv_pos hs').injective fun u => (hs' u).ne'
  refine ⟨t, k, hk, ⟨_, _, k, hbs, ?_, ?_, fun x => (ht x).trans
    (twist_comp_height hbδ hbs hs1 _ x).symm, hk, hkt⟩, (g.trans t).isTrivial_of_loops_eq ?_⟩
  · exact congrArg range (funext fun t => by simp [hs1, K.cap.band_core])
  · rintro ⟨q, hq⟩
    refine hstrip 0 q.1 (δ * (s q.2 + 1)) ?_ (.inl hq)
    have h1 := abs_lt.1 (hs2 q.2)
    have h2 : |s q.2 + 1| < 3 := abs_lt.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hδ]
    nlinarith
  have hstep1 : ∀ s, 2 * δ ≤ s → Band.step (s / δ - 1) = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by
      have : 2 ≤ s / δ := (le_div_iff₀ hδ).2 hs
      linarith)
  have hstep0 : ∀ s, s ≤ 0 → Band.step (s / δ - 1) = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by
      have : s / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs hδ.le
      linarith)
  have htA : ∀ s u, t (A s u) = A s u := fun s u => by
    by_cases h : A s u ∈ range K.cap.band
    · obtain ⟨p, hp⟩ := h
      have h1 : ε ≤ |p.2| := le_of_not_gt fun h => hstrip 0 p.1 p.2 h
        (.inr (mem_iUnion.2 ⟨s, u, hp.symm⟩))
      rw [← hp, htb]
      rcases le_total p.2 0 with h2 | h2
      · rw [hstep0 _ h2, mul_zero, add_zero]
      · rw [abs_of_nonneg h2] at h1
        rw [hstep1 _ (hδε.trans h1), mul_one, hb.apply_add_int]
    · exact htout _ h
  refine MonoidHom.eq_of_eqOn_dense (closure_crossings_eq_top hι hd hAc hx hρ w hw) ?_
  rintro _ (⟨d, rfl⟩ | ⟨i, rfl⟩)
  · induction d using Path.Homotopic.Quotient.ind with | mk p => ?_
    have hp : ∀ s, (p s : F) ∉ K.curve.range := fun s => hA.le (p s).2
    let p₁ : Path F.point F.point := p.map continuous_subtype_val
    let p₂ : Path F.point F.point := (p₁.map g.toDiffeomorph.continuous).cast g.map_point.symm
      g.map_point.symm
    let p₃ : Path F.point F.point := (p₂.map t.toDiffeomorph.continuous).cast t.map_point.symm
      t.map_point.symm
    have h1 := hH.mk_trans_track p₁ hp (Path.refl _)
      (fun u => by rw [hH.point, K.cap.leftInvOn K.notMem]; rfl) p₂ fun _ => rfl
    have h2 := hH'.mk_trans_track p₂ (fun s => hK.apply_notMem (hp s)) (Path.refl _)
      (fun u => by rw [hH'.point, K.cap.leftInvOn K.notMem]; rfl) p₃ fun _ => rfl
    rw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl] at h1 h2
    show (g.trans t).loops (FundamentalGroup.fromPath (qmk p₁)) =
      FundamentalGroup.fromPath (qmk p₁)
    rw [(g.trans t).loops_fromPath (p' := p₃) fun _ => rfl, ← h2, ← h1]
  · obtain rfl := Subsingleton.elim i 0
    have hts : ∀ s, t (K.cap.band (0, coreSide s * ρ)) = K.cap.band (0, coreSide s * ρ) :=
      fun s => by simpa using htA s 1
    let v : I → ℝ := fun u => AffineMap.lineMap (coreSide false * ρ) (coreSide true * ρ) (u : ℝ)
    have hv : ∀ u, |v u| ≤ ρ := fun u => by
      have h0 := u.2.1
      have h1 := u.2.2
      simp only [v, coreSide, AffineMap.lineMap_apply_module, smul_eq_mul, cond_true, cond_false]
      rw [abs_le]
      constructor <;> nlinarith
    have hvc : Continuous v := AffineMap.lineMap_continuous.comp continuous_subtype_val
    let σ₀ := bandSeg hb (coreSide false * ρ) (coreSide true * ρ)
    let σ₁ : Path (K.cap.band (0, coreSide false * ρ)) (K.cap.band (0, coreSide true * ρ)) :=
      (σ₀.map t.toDiffeomorph.continuous).cast (hts _).symm (hts _).symm
    let P : Path ((0 : ℝ), coreSide false * ρ) ((0 : ℝ), coreSide true * ρ) :=
      { toFun := fun u => (0, v u)
        continuous_toFun := by fun_prop
        source' := by simp [v]
        target' := by simp [v] }
    let Q : Path ((m false : ℝ), coreSide false * ρ) ((m true : ℝ), coreSide true * ρ) :=
      { toFun := fun u => ((m true - m false : ℤ) * Band.step (v u / δ - 1) + m false, v u)
        continuous_toFun := by
          have := Band.contDiff_step.continuous
          fun_prop
        source' := by
          have h : v 0 = coreSide false * ρ := by simp [v]
          rw [h, hstep0 _ (by simp [coreSide, hρ.le]), mul_zero, zero_add]
        target' := by
          have h : v 1 = coreSide true * ρ := by simp [v]
          rw [h, hstep1 _ (by simpa [coreSide] using hδρ)]
          push_cast
          rw [mul_one, sub_add_cancel] }
    have h3 : (qmk (q false)).trans (qmk σ₁) = (qmk σ₀).trans (qmk (q true)) :=
      mk_trans_eq_of_lift ⟨K.cap.band, hb.contMDiff.continuous⟩ (L false) Q P (L true)
        (fun _ => rfl) (fun u => by
          refine (htb (0, v u)).trans ?_
          rw [zero_add]
          exact (hb.apply_add_int _ _ _).symm) (fun _ => rfl) fun _ => rfl
    show (g.trans t).loops (FundamentalGroup.fromPath (((qmk (w 0 false)).trans (qmk σ₀)).trans
      (qmk (w 0 true)).symm)) = FundamentalGroup.fromPath (((qmk (w 0 false)).trans (qmk σ₀)).trans
        (qmk (w 0 true)).symm)
    have h4 : (qmk (A false)).trans (qmk σ₁) = (((qmk (w 0 false)).trans (qmk σ₀)).trans
        (qmk (w 0 true)).symm).trans (qmk (A true)) := by
      have h5 : ∀ z : Path.Homotopic.Quotient (K.cap.band (0, coreSide true * ρ))
          (K.cap.band (0, coreSide true * ρ)),
          (qmk (w 0 true)).symm.trans ((qmk (w 0 true)).trans z) = z := fun z => by
        rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.refl_trans]
      rw [← hAw false, ← hAw true, Path.Homotopic.Quotient.trans_assoc, h3]
      simp only [Path.Homotopic.Quotient.trans_assoc, h5]
    have h6 := congrArg (fun z => z.trans (qmk (A true)).symm) h4
    simp only [Path.Homotopic.Quotient.trans_assoc _ (qmk (A true)),
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl] at h6
    refine Eq.trans ?_ (congrArg FundamentalGroup.fromPath h6)
    simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
    refine (g.trans t).loops_fromPath fun u => ?_
    have h7 : ∀ s u, A s u = t (g (w 0 s u)) := fun s u => (htA s u).symm
    have h8 : ∀ u, σ₁ u = t (g (σ₀ u)) := fun u => congrArg t (hgb (0, v u) (hv u)).symm
    simp only [Path.trans_apply]
    split_ifs
    exacts [h7 _ _, h8 _, h7 _ _]

end FurtherProofs.FloerNaturality

end
