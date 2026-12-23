/-
The linking number of closed curves of the 3-sphere, seen from a point off them.
-/
import Canon.Knot.LinkingNumber
import Canon.Lemmas.Analysis.SphereGeneralPosition
import Canon.Lemmas.Lasagna.DiffeoIsotopy.SpaceMap

/-!
# Linking of curves of the sphere

Two closed curves of the 3-sphere, seen in space from a point off both, have a Gauss linking
integral.  It does not depend on the point, since any two such points are joined by arcs off the
curves, and it is kept by a diffeomorphism of positive orientation, which is joined in space to
the identity.  The curves may have double points.

## Main definitions

* `Lasagna.GlTwo.seenCurve`: a curve of the sphere seen from a turned pole.
* `Lasagna.GlTwo.curvesLinking`: the linking number of two curves of the sphere.

## Main results

* `Lasagna.GlTwo.linkingIntegral_seenCurve_eq`: it does not depend on the pole.
* `Lasagna.GlTwo.linkingIntegral_seenCurve_diffeo`: positive diffeomorphisms keep it.
* `Lasagna.GlTwo.curvesLinking_diffeo`: so they keep the linking number.
-/

open scoped Manifold ContDiff
open Metric Set Function Knot

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The unit 3-sphere, as a set of four-space. -/
private abbrev Sph : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A smooth closed curve of the sphere, of period `2π`. -/
structure IsSphereLoop (a : ℝ → Sph) : Prop where
  /-- It is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ a
  /-- It is periodic. -/
  periodic : Periodic a (2 * Real.pi)

/-- A curve of the sphere seen in space from the turned pole of `c`. -/
def seenCurve (c : E3) (a : ℝ → Sph) (s : ℝ) : E3 :=
  stereoProj (Manifold.sphereEquiv (poleTurn c).symm (a s) : E4)

/-- The turned pole of `c` is off both curves. -/
def IsFreePole (c : E3) (a b : ℝ → Sph) : Prop :=
  ∀ s, a s ≠ turnedPole c ∧ b s ≠ turnedPole c

variable {a b : ℝ → Sph} {c c' : E3}

theorem IsSphereLoop.contDiff_coe (ha : IsSphereLoop a) : ContDiff ℝ ∞ fun s => (a s : E4) :=
  ((contMDiff_coe_sphere (n := 3)).comp ha.contMDiff).contDiff

theorem IsSphereLoop.comp_diffeo (ha : IsSphereLoop a) (g : Sph ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Sph) :
    IsSphereLoop fun s => g (a s) :=
  ⟨g.contMDiff.comp ha.contMDiff, fun s => congrArg g (ha.periodic s)⟩

theorem turn_symm_ne_spherePole {y : Sph} (h : y ≠ turnedPole c) :
    Manifold.sphereEquiv (poleTurn c).symm y ≠ spherePole := by
  rw [← Manifold.sphereEquiv_symm, ne_eq, Equiv.symm_apply_eq, poleTurn_spherePole]
  exact h

theorem turn_stereoInv_seenCurve {s : ℝ} (h : a s ≠ turnedPole c) :
    Manifold.sphereEquiv (poleTurn c) (stereoInv (seenCurve c a s)) = a s := by
  rw [seenCurve, stereoInv_stereoProj_of_ne_spherePole (turn_symm_ne_spherePole h),
    ← Manifold.sphereEquiv_symm, Equiv.apply_symm_apply]

theorem periodic_seenCurve (ha : IsSphereLoop a) : Periodic (seenCurve c a) (2 * Real.pi) :=
  fun s => by simp [seenCurve, ha.periodic s]

/-- Curves seen from moving poles off them form smooth families. -/
theorem contDiff_seenCurve_family {γ : ℝ → E3} (hγ : ContDiff ℝ ∞ γ) (ha : IsSphereLoop a)
    (hoff : ∀ u s, a s ≠ turnedPole (γ u)) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => seenCurve (γ p.1) a p.2 :=
  contMDiff_iff_contDiff.1 (contMDiffOn_stereoProj_coe.comp_contMDiff
    (contMDiff_sphereEquiv_family (X := ℝ × ℝ) (J := 𝓘(ℝ, ℝ × ℝ))
      (T := fun c => (poleTurn c).symm) contDiff_poleTurn_symm
      (hγ.comp contDiff_fst).contMDiff (ha.contMDiff.comp contDiff_snd.contMDiff))
    fun p => turn_symm_ne_spherePole (hoff p.1 p.2))

theorem contDiff_seenCurve (ha : IsSphereLoop a) (hc : ∀ s, a s ≠ turnedPole c) :
    ContDiff ℝ ∞ (seenCurve c a) :=
  (contDiff_seenCurve_family (γ := fun _ => c) contDiff_const ha fun _ => hc).comp
    (f := fun s : ℝ => ((0 : ℝ), s)) (contDiff_const.prodMk contDiff_id)

theorem seenCurve_ne (hc : IsFreePole c a b) (hne : ∀ s t, a s ≠ b t) (s t : ℝ) :
    seenCurve c a s ≠ seenCurve c b t := fun h => hne s t <| by
  rw [← turn_stereoInv_seenCurve (hc s).1, h, turn_stereoInv_seenCurve (hc t).2]

/-- A motion of space keeps the linking integral. -/
theorem linkingIntegral_spaceMotion (G : SpaceMotion ℝ) {α β : ℝ → E3} (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) (hpα : Periodic α (2 * Real.pi)) (hpβ : Periodic β (2 * Real.pi))
    (hne : ∀ s t, α s ≠ β t) (u u' : ℝ) :
    linkingIntegral (fun s => G.toFun u (α s)) (fun t => G.toFun u (β t)) =
      linkingIntegral (fun s => G.toFun u' (α s)) (fun t => G.toFun u' (β t)) :=
  linkingIntegral_eq_of_contDiff_family (g₁ := fun u s => G.toFun u (α s))
    (g₂ := fun u t => G.toFun u (β t))
    ((G.contDiff'.comp (contDiff_fst.prodMk (hα.comp contDiff_snd))).of_le ENat.LEInfty.out)
    ((G.contDiff'.comp (contDiff_fst.prodMk (hβ.comp contDiff_snd))).of_le ENat.LEInfty.out)
    (fun u s => congrArg (G.toFun u) (hpα s)) (fun u t => congrArg (G.toFun u) (hpβ t))
    (fun u s t h => hne s t (G.injective' u h)) u u'

/-- A unit vector of last coordinate `-1` is the south pole. -/
theorem eq_south_of_norm_eq_one {z : E4} (hz : ‖z‖ = 1) (h3 : z 3 = -1) :
    z = EuclideanSpace.single 3 (-1 : ℝ) := by
  have h := EuclideanSpace.real_norm_sq_eq z
  rw [hz, one_pow, Fin.sum_univ_four, h3] at h
  have h0 : ∀ i : Fin 4, i ≠ 3 → z i = 0 := fun i hi => by
    fin_cases i <;> simp at hi ⊢ <;> nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]
  ext i
  by_cases hi : i = 3
  · subst hi
    simp [h3]
  · simp [h0 i hi, hi]

/-- The curves that an arc of poles has to miss, and the origin. -/
def avoided (a b : ℝ → Sph) : Fin 4 → ℝ → E4 :=
  ![fun s => a s, fun s => b s, fun _ => EuclideanSpace.single 3 (-1 : ℝ), fun _ => 0]

/-- Poles off two curves are joined to a third by arcs of poles off them. -/
theorem exists_arcs (ha : IsSphereLoop a) (hb : IsSphereLoop b) (hc : IsFreePole c a b)
    (hc' : IsFreePole c' a b) :
    ∃ γ γ' : ℝ → E3, ContDiff ℝ ∞ γ ∧ ContDiff ℝ ∞ γ' ∧ γ 0 = c ∧ γ' 0 = c' ∧ γ 1 = γ' 1 ∧
      (∀ u, IsFreePole (γ u) a b) ∧ ∀ u, IsFreePole (γ' u) a b := by
  let G : Fin 4 × Bool → ℝ × ℝ → E4 := fun i q =>
    q.1 • (turnedPole (bif i.2 then c else c') : E4) + avoided a b i.1 q.2
  have hv : ∀ i, ContDiff ℝ 1 (avoided a b i) := by
    intro i
    fin_cases i
    exacts [ha.contDiff_coe.of_le (by simp), hb.contDiff_coe.of_le (by simp), contDiff_const,
      contDiff_const]
  have hG : ∀ i, ContDiff ℝ 1 (G i) := fun i =>
    (contDiff_fst.smul contDiff_const).add ((hv i.1).comp contDiff_snd)
  have hdimH : dimH (⋃ i, range fun q : ℝ × (ℝ × ℝ) => q.1 • G i q.2) < Module.finrank ℝ E4 := by
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (iSup_le fun i => GeneralPosition.dimH_range_smul_le (hG i)) ?_
    simp only [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    exact Nat.cast_lt.2 (by norm_num)
  obtain ⟨m, hm⟩ := (dense_compl_of_dimH_lt_finrank hdimH).nonempty
  have hm' : ∀ i q, ∀ r : ℝ, m ≠ r • G i q := fun i q r h =>
    hm (mem_iUnion.2 ⟨i, (r, q), h.symm⟩)
  let w : E3 → ℝ → E4 := fun e u =>
    (1 - Real.smoothTransition u) • (turnedPole e : E4) + Real.smoothTransition u • m
  have key : ∀ e (k : Bool), (bif k then c else c') = e → IsFreePole e a b → ∀ u,
      w e u ≠ 0 ∧ ∀ (i : Fin 4) (s : ℝ), i ≠ 3 → ‖w e u‖⁻¹ • w e u ≠ avoided a b i s := by
    intro e k hk he u
    set σ := Real.smoothTransition u
    have hscale : ∀ (i : Fin 4) (s κ : ℝ), σ ≠ 0 → (κ ≠ 0 ∨ i = 3) →
        w e u ≠ κ • avoided a b i s := by
      intro i s κ hσ hκ h
      have hm0 : m = σ⁻¹ • (κ • avoided a b i s - (1 - σ) • (turnedPole e : E4)) := by
        rw [← h]
        simp [w, σ, smul_smul, inv_mul_cancel₀ hσ]
      rcases eq_or_ne κ 0 with rfl | hκ0
      · obtain rfl := hκ.resolve_left (by simp)
        refine hm' (3, k) (1, 0) (-(σ⁻¹ * (1 - σ))) ?_
        rw [hm0]
        simp [G, hk, avoided, smul_smul]
      · refine hm' (i, k) (-(1 - σ) / κ, s) (σ⁻¹ * κ) ?_
        rw [hm0]
        simp only [G, hk]
        rw [smul_add, smul_smul, smul_sub, smul_smul, smul_smul,
          show σ⁻¹ * κ * (-(1 - σ) / κ) = -(σ⁻¹ * (1 - σ)) by field_simp]
        module
    have h0 : w e u ≠ 0 := fun h => by
      rcases eq_or_ne σ 0 with hσ | hσ
      · rw [show w e u = (turnedPole e : E4) by simp [w, σ, hσ]] at h
        simpa [h] using norm_eq_of_mem_sphere (turnedPole e)
      · exact hscale 3 0 0 hσ (Or.inr rfl) (by simpa using h)
    refine ⟨h0, fun i s hi h => ?_⟩
    rcases eq_or_ne σ 0 with hσ | hσ
    · have hw : ‖w e u‖⁻¹ • w e u = (turnedPole e : E4) := by
        rw [show w e u = (turnedPole e : E4) by simp [w, σ, hσ], norm_eq_of_mem_sphere]
        simp
      rw [hw] at h
      fin_cases i
      · exact (he s).1 (Subtype.ext h.symm)
      · exact (he s).2 (Subtype.ext h.symm)
      · refine turnedPole_apply_three_ne e ?_
        rw [h]
        simp [avoided]
      · simp at hi
    · refine hscale i s ‖w e u‖ hσ (Or.inl (norm_ne_zero_iff.2 h0)) ?_
      rw [← h, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]
  let γ : E3 → ℝ → E3 := fun e u => poleCoord (‖w e u‖⁻¹ • w e u)
  have hfree : ∀ e (k : Bool), (bif k then c else c') = e → IsFreePole e a b →
      ContDiff ℝ ∞ (γ e) ∧ ∀ u, IsFreePole (γ e u) a b := by
    intro e k hk he
    have hne := key e k hk he
    have hn : ∀ u, ‖‖w e u‖⁻¹ • w e u‖ = 1 := fun u => norm_smul_inv_norm (hne u).1
    have h3 : ∀ u, (‖w e u‖⁻¹ • w e u) 3 ≠ -1 := fun u h =>
      (hne u).2 2 0 (by decide) (eq_south_of_norm_eq_one (hn u) h)
    have hw : ContDiff ℝ ∞ (w e) :=
      ((contDiff_const.sub Real.smoothTransition.contDiff).smul contDiff_const).add
        (Real.smoothTransition.contDiff.smul contDiff_const)
    refine ⟨contDiff_iff_contDiffAt.2 fun u => ContDiffAt.comp (g := poleCoord)
      (f := fun u => ‖w e u‖⁻¹ • w e u) u (contDiffAt_poleCoord (h3 u))
      (((hw.contDiffAt.norm ℝ (hne u).1).inv (norm_ne_zero_iff.2 (hne u).1)).smul hw.contDiffAt),
      fun u s => ?_⟩
    have hb' : turnedPole (γ e u) = (⟨_, mem_sphere_zero_iff_norm.2 (hn u)⟩ : Sph) :=
      turnedPole_poleCoord (b := ⟨_, mem_sphere_zero_iff_norm.2 (hn u)⟩) (h3 u)
    rw [hb']
    exact ⟨fun h => (hne u).2 0 s (by decide) (congrArg Subtype.val h).symm,
      fun h => (hne u).2 1 s (by decide) (congrArg Subtype.val h).symm⟩
  obtain ⟨hγ, hγf⟩ := hfree c true rfl hc
  obtain ⟨hγ', hγ'f⟩ := hfree c' false rfl hc'
  have hstart : ∀ e, γ e 0 = e := fun e => by
    simp [γ, w, norm_eq_of_mem_sphere, poleCoord_turnedPole]
  exact ⟨γ c, γ c', hγ, hγ', hstart c, hstart c', by simp [γ, w], hγf, hγ'f⟩

/-- Seen from the ends of an arc of poles off them, curves have one linking integral. -/
theorem linkingIntegral_seenCurve_arc (ha : IsSphereLoop a) (hb : IsSphereLoop b)
    (hne : ∀ s t, a s ≠ b t) {γ : ℝ → E3} (hγ : ContDiff ℝ ∞ γ)
    (hfree : ∀ u, IsFreePole (γ u) a b) (u u' : ℝ) :
    linkingIntegral (seenCurve (γ u) a) (seenCurve (γ u) b) =
      linkingIntegral (seenCurve (γ u') a) (seenCurve (γ u') b) :=
  linkingIntegral_eq_of_contDiff_family (g₁ := fun u => seenCurve (γ u) a)
    (g₂ := fun u => seenCurve (γ u) b)
    ((contDiff_seenCurve_family hγ ha fun u s => (hfree u s).1).of_le ENat.LEInfty.out)
    ((contDiff_seenCurve_family hγ hb fun u s => (hfree u s).2).of_le ENat.LEInfty.out)
    (fun _ => periodic_seenCurve ha) (fun _ => periodic_seenCurve hb)
    (fun u => seenCurve_ne (hfree u) hne) u u'

/-- **The linking integral does not depend on the pole.** -/
theorem linkingIntegral_seenCurve_eq (ha : IsSphereLoop a) (hb : IsSphereLoop b)
    (hne : ∀ s t, a s ≠ b t) (hc : IsFreePole c a b) (hc' : IsFreePole c' a b) :
    linkingIntegral (seenCurve c a) (seenCurve c b) =
      linkingIntegral (seenCurve c' a) (seenCurve c' b) := by
  obtain ⟨γ, γ', hγ, hγ', h0, h0', h1, hf, hf'⟩ := exists_arcs ha hb hc hc'
  rw [← h0, ← h0', linkingIntegral_seenCurve_arc ha hb hne hγ hf 0 1,
    linkingIntegral_seenCurve_arc ha hb hne hγ' hf' 0 1, h1]

/-- There are poles off two curves whose turned pole is also off a given point. -/
theorem exists_freePole (ha : IsSphereLoop a) (hb : IsSphereLoop b) (y : Sph) :
    ∃ c, IsFreePole c a b ∧ turnedPole c ≠ y := by
  let v : Fin 4 → ℝ → E4 :=
    ![fun s => a s, fun s => b s, fun _ => EuclideanSpace.single 3 (-1 : ℝ), fun _ => y]
  have hv : ∀ i, ContDiff ℝ 1 (v i) := by
    intro i
    fin_cases i
    exacts [ha.contDiff_coe.of_le (by simp), hb.contDiff_coe.of_le (by simp), contDiff_const,
      contDiff_const]
  obtain ⟨p, hp, -, hoff⟩ := GeneralPosition.exists_mem_sphere_notMem_range hv (by simp)
    (norm_eq_of_mem_sphere y) one_pos
  obtain ⟨c, hc⟩ := exists_turnedPole_eq (b := ⟨p, mem_sphere_zero_iff_norm.2 hp⟩) fun h =>
    hoff 2 ⟨0, (eq_south_of_norm_eq_one hp h).symm⟩
  refine ⟨c, fun s => ⟨fun h => hoff 0 ⟨s, ?_⟩, fun h => hoff 1 ⟨s, ?_⟩⟩,
    fun h => hoff 3 ⟨0, ?_⟩⟩
  · exact congrArg Subtype.val (h.trans hc)
  · exact congrArg Subtype.val (h.trans hc)
  · exact congrArg Subtype.val (h.symm.trans hc)

/-- **Orientation-preserving diffeomorphisms keep the linking integral**, seen from any poles off
the curves. -/
theorem linkingIntegral_seenCurve_diffeo (ha : IsSphereLoop a) (hb : IsSphereLoop b)
    (hne : ∀ s t, a s ≠ b t) (g : Sph ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Sph)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    (hc : IsFreePole c a b) (hc' : IsFreePole c' (fun s => g (a s)) fun t => g (b t)) :
    linkingIntegral (seenCurve c' fun s => g (a s)) (seenCurve c' fun t => g (b t)) =
      linkingIntegral (seenCurve c a) (seenCurve c b) := by
  let south : Sph := ⟨EuclideanSpace.single 3 (-1 : ℝ), by simp⟩
  obtain ⟨e, he, hey⟩ := exists_freePole ha hb (g.symm south)
  obtain ⟨d, hd⟩ : ∃ d, turnedPole d = g (turnedPole e) := exists_turnedPole_eq fun h => by
    refine hey ?_
    rw [← show g (turnedPole e) = south from
      Subtype.ext (eq_south_of_norm_eq_one (norm_eq_of_mem_sphere _) h), g.symm_apply_apply]
  have hgd : g (turnedPole e) = turnedPole d := hd.symm
  have hd' : IsFreePole d (fun s => g (a s)) fun t => g (b t) := fun s =>
    ⟨fun h => (he s).1 (g.injective (h.trans hd)), fun h => (he s).2 (g.injective (h.trans hd))⟩
  have hseen : ∀ {x : ℝ → Sph}, (∀ s, x s ≠ turnedPole e) →
      seenCurve d (fun s => g (x s)) = fun s => spaceMap g e d (seenCurve e x s) := fun hx =>
    funext fun s => by
      simp only [spaceMap, turn_stereoInv_seenCurve (hx s)]
      rfl
  obtain ⟨G, hG0, hG1⟩ := exists_motion_spaceMap hg hgd
  have h := linkingIntegral_spaceMotion G (contDiff_seenCurve ha fun s => (he s).1)
    (contDiff_seenCurve hb fun s => (he s).2) (periodic_seenCurve ha) (periodic_seenCurve hb)
    (seenCurve_ne he hne) 1 0
  rw [linkingIntegral_seenCurve_eq (ha.comp_diffeo g) (hb.comp_diffeo g)
      (fun s t h => hne s t (g.injective h)) hc' hd',
    linkingIntegral_seenCurve_eq ha hb hne hc he, hseen fun s => (he s).1,
    hseen fun s => (he s).2]
  simpa only [hG0, hG1] using h

open scoped Classical in
/-- The linking number of two closed curves of the sphere: that of the curves seen from a pole
off both. -/
def curvesLinking (a b : ℝ → Sph) : ℤ :=
  if h : ∃ c, IsFreePole c a b then curveLinkingNumber (seenCurve h.choose a) (seenCurve h.choose b)
  else 0

/-- The linking number is read from every pole off the curves. -/
theorem curvesLinking_eq (ha : IsSphereLoop a) (hb : IsSphereLoop b) (hne : ∀ s t, a s ≠ b t)
    (hc : IsFreePole c a b) :
    curvesLinking a b = curveLinkingNumber (seenCurve c a) (seenCurve c b) := by
  have h : ∃ c, IsFreePole c a b := ⟨c, hc⟩
  rw [curvesLinking, dif_pos h, curveLinkingNumber, curveLinkingNumber,
    linkingIntegral_seenCurve_eq ha hb hne h.choose_spec hc]

/-- The linking number of curves that miss the pole is that of their stereographic images. -/
theorem curvesLinking_eq_stereoProj (ha : IsSphereLoop a) (hb : IsSphereLoop b)
    (hne : ∀ s t, a s ≠ b t) (hpa : ∀ s, a s ≠ spherePole) (hpb : ∀ t, b t ≠ spherePole) :
    curvesLinking a b =
      curveLinkingNumber (fun s => stereoProj (a s : E4)) fun t => stereoProj (b t : E4) := by
  have h0 : turnedPole 0 = spherePole := turnedPole_zero.trans spherePole_eq_pole.symm
  rw [curvesLinking_eq ha hb hne (c := 0) fun s => h0 ▸ ⟨hpa s, hpb s⟩]
  unfold seenCurve
  simp only [Manifold.coe_sphereEquiv, poleTurn_zero]
  rfl

/-- **Orientation-preserving diffeomorphisms keep linking numbers.** -/
theorem curvesLinking_diffeo (ha : IsSphereLoop a) (hb : IsSphereLoop b) (hne : ∀ s t, a s ≠ b t)
    (g : Sph ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Sph)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g) :
    curvesLinking (fun s => g (a s)) (fun t => g (b t)) = curvesLinking a b := by
  obtain ⟨c, hc, -⟩ := exists_freePole ha hb spherePole
  obtain ⟨c', hc', -⟩ := exists_freePole (ha.comp_diffeo g) (hb.comp_diffeo g) spherePole
  rw [curvesLinking_eq (ha.comp_diffeo g) (hb.comp_diffeo g)
      (fun s t h => hne s t (g.injective h)) hc', curvesLinking_eq ha hb hne hc,
    curveLinkingNumber, curveLinkingNumber, linkingIntegral_seenCurve_diffeo ha hb hne g hg hc hc']

end Lasagna.GlTwo

end
