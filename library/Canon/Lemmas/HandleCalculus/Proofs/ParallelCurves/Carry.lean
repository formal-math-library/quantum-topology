/-
Two curves parallel to a given one and crossed once by a second curve are carried to one another.
-/
import Canon.Bridge.Proofs.HandleCalculus.ParallelCurves.HalfTurn
import Canon.Lemmas.HandleCalculus.Proofs.ParallelCurves.Across
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Parallels of a curve that is crossed once

Two annuli start at one curve `b`, and a second curve `a` meets each of them in one fibre.  An
orientation preserving diffeomorphism which keeps `a` and `b` carries the far circle of the one
annulus to that of the other.  If the annuli leave `b` on the same side, both circles are moved to
one circle near `b`; otherwise a half turn about the crossing of `a` and `b` comes first.

## Main results

* `HandleCalculus.exists_diffeomorph_parallel`.
-/

open Set Function Filter Module Metric Canon
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace HandleCalculus

variable {F : Type} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {A A' : Circle × ℝ → F}

/-- The case of annuli on one side of the common curve. -/
theorem exists_diffeomorph_of_common_fibre (o : Manifold.Orientation (𝓡 2) F)
    (hA : IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ A (univ ×ˢ Icc (0 : ℝ) 1))
    (hAi : InjOn A (univ ×ˢ Icc (0 : ℝ) 1))
    (hA' : IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ A' (univ ×ˢ Icc (0 : ℝ) 1))
    (hAi' : InjOn A' (univ ×ˢ Icc (0 : ℝ) 1)) {a : SimpleClosedCurve (𝓡 2) F}
    (ha : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ a.range = A '' ({1} ×ˢ Icc (0 : ℝ) 1))
    (ha' : A' '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ a.range = A' '' ({1} ×ˢ Icc (0 : ℝ) 1))
    (hcore : range (fun z => A' (z, 0)) = range fun z => A (z, 0))
    (hdir : ∀ ε > 0, ∃ h ∈ Ioo 0 ε, ∃ h' ∈ Ioo 0 ε, A' (1, h) = A (1, h'))
    {U : Set F} (hU : IsOpen U) (hAU : A '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ U)
    (hAU' : A' '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ U) :
    ∃ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, o.Preserves o φ ∧ EqOn φ id Uᶜ ∧ φ '' a.range = a.range ∧
      φ '' range (fun z => A (z, 0)) = range (fun z => A (z, 0)) ∧
      φ '' range (fun z => A (z, 1)) = range fun z => A' (z, 1) := by
  obtain ⟨r₁, hr₁, h₁⟩ := exists_isotopy_across o.toOther hA hAi hA' hAi' ha hcore hdir hU hAU
  obtain ⟨r₂, hr₂, h₂⟩ := exists_isotopy_across o.toOther hA' hAi' hA' hAi' ha' rfl
    (fun ε hε => ⟨ε / 2, ⟨by linarith, by linarith⟩, ε / 2, ⟨by linarith, by linarith⟩, rfl⟩)
    hU hAU'
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hr₁ hr₂)
  obtain ⟨_, hg, hg1, hga⟩ := h₁ r ⟨hr, hr'.trans_le (min_le_left _ _)⟩
  obtain ⟨_, hk, hk1, hka⟩ := h₂ r ⟨hr, hr'.trans_le (min_le_right _ _)⟩
  obtain ⟨g, rfl, hgo⟩ := Surface.CutSystem.exists_diffeomorph_eq_of_isTwistGenerated o
    (IsTwistGenerated.of_isotopy hg.isCompactlyIsotopicToId)
  obtain ⟨k, rfl, hko⟩ := Surface.CutSystem.exists_diffeomorph_eq_of_isTwistGenerated o
    (IsTwistGenerated.of_isotopy hk.isCompactlyIsotopicToId)
  have hinv : ∀ {S T : Set F}, g '' S = T → g.symm '' T = S := fun h => by
    rw [← h, image_image]
    simp
  have hgU : ∀ z ∉ U \ range (fun z => A (z, 0)), g.symm z = z := fun z hz =>
    g.symm_apply_eq.2 (hg.apply_of_notMem hz).symm
  refine ⟨g.symm.trans k, ?_, fun z hz => ?_, ?_, ?_, ?_⟩
  · exact hko.comp hgo.diffeomorph_symm (k.mdifferentiable (by simp))
      (g.symm.mdifferentiable (by simp))
  · show k (g.symm z) = z
    rw [hgU z fun h => hz h.1, hk.apply_of_notMem fun h => hz h.1]
  · show (k ∘ g.symm) '' a.range = a.range
    rw [image_comp, hinv hga, hka]
  · refine (image_congr fun z hz => ?_).trans (image_id' _)
    show k (g.symm z) = z
    rw [hgU z fun h => h.2 hz, hk.apply_of_notMem fun h => h.2 (hcore ▸ hz)]
  · show (k ∘ g.symm) '' _ = _
    rw [image_comp, hinv hg1, hk1]

/-- **Parallels of a curve that is crossed once.**  The annuli `A` and `A'` start at one curve, and
the curve `a` meets each of them in one fibre.  An orientation preserving diffeomorphism which
moves no point outside a given open set about the annuli and `a` keeps `a` and the common curve
and carries the far circle of `A` to that of `A'`. -/
theorem exists_diffeomorph_parallel [ConnectedSpace F] (o : Manifold.Orientation (𝓡 2) F)
    (hA : IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ A (univ ×ˢ Icc (0 : ℝ) 1))
    (hAi : InjOn A (univ ×ˢ Icc (0 : ℝ) 1))
    (hA' : IsLocalDiffeomorphOn ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ A' (univ ×ˢ Icc (0 : ℝ) 1))
    (hAi' : InjOn A' (univ ×ˢ Icc (0 : ℝ) 1)) {a : SimpleClosedCurve (𝓡 2) F}
    (ha : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ a.range = A '' ({1} ×ˢ Icc (0 : ℝ) 1))
    (ha' : A' '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ a.range = A' '' ({1} ×ˢ Icc (0 : ℝ) 1))
    (hcore : range (fun z => A' (z, 0)) = range fun z => A (z, 0))
    {U : Set F} (hU : IsOpen U) (hAU : A '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ U)
    (hAU' : A' '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ U) (haU : a.range ⊆ U) :
    ∃ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, o.Preserves o φ ∧ EqOn φ id Uᶜ ∧ φ '' a.range = a.range ∧
      φ '' range (fun z => A (z, 0)) = range (fun z => A (z, 0)) ∧
      φ '' range (fun z => A (z, 1)) = range fun z => A' (z, 1) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- the common curve crosses `a` once
  obtain ⟨b, hb, hbv⟩ := exists_graphCurve hA hAi (φ := id) (η := fun _ => 0) contDiff_id
    contDiff_const (fun _ => rfl) (fun _ => rfl) (fun x => by simp) fun _ => h01
  obtain ⟨hab, hone⟩ := isTransverse_graphCurve hA hAi ha (φ := id) (η := fun _ => 0) rfl
    (fun _ => rfl) (fun x => by simp) (fun _ => h01) hb hbv
  have hbr : b.range = range fun z => A (z, 0) := by
    obtain ⟨b', hb', hbr', -⟩ := exists_circleCurve hA hAi h01 1
    rw [← hbr']
    exact congrArg range (funext fun x => (hb x).trans (by rw [hb']; simp))
  have hp : A (1, 0) ∈ a.range := (ha.ge ⟨(1, 0), ⟨rfl, h01⟩, rfl⟩).2
  have hmeet : a.range ∩ b.range = {A (1, 0)} := by
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨hp, hbr ▸ ⟨1, rfl⟩⟩)
    rintro _ ⟨⟨s, rfl⟩, t, ht⟩
    obtain ⟨m, rfl⟩ := hone s t ht.symm
    have hm : b m = b 0 := by simpa using b.periodic.int_mul m 0
    exact ht.symm.trans (hm.trans ((hb 0).trans (by simp [turnChart])))
  have hp' : A' (1, 0) = A (1, 0) := by
    have : A' (1, 0) ∈ a.range ∩ b.range :=
      ⟨(ha'.ge ⟨(1, 0), ⟨rfl, h01⟩, rfl⟩).2, by rw [hbr, ← hcore]; exact ⟨1, rfl⟩⟩
    rwa [hmeet] at this
  obtain ⟨s₀, hs₀⟩ := hp
  obtain ⟨c, hc, hcr, -⟩ := a.exists_shift s₀
  have hc0 : c 0 = A (1, 0) := by rw [hc, zero_add]; exact hs₀
  replace hab := hab.of_range_eq hcr rfl
  rw [← hcr] at ha ha' haU hmeet ⊢
  obtain ⟨ε, hε, hdir⟩ := exists_direction hA hAi ha hc0
  obtain ⟨ε', hε', hdir'⟩ := exists_direction hA' hAi' ha' (hc0.trans hp'.symm)
  by_cases heq : ε' = ε
  · subst heq
    refine exists_diffeomorph_of_common_fibre o hA hAi hA' hAi' ha ha' hcore (fun δ hδ => ?_) hU
      hAU hAU'
    obtain ⟨s, ⟨h, hh, e⟩, h', hh', e'⟩ := ((hdir' δ hδ).and (hdir δ hδ)).exists
    exact ⟨h, hh, h', hh', e.symm.trans e'⟩
  -- otherwise the half turn brings them to one side
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  set V := connectedComponentIn U (A (1, 0))
  have hV : ∀ {S : Set F}, IsPreconnected S → A (1, 0) ∈ S → S ⊆ U → S ⊆ V := fun h₁ h₂ h₃ =>
    h₁.subset_connectedComponentIn h₂ h₃
  obtain ⟨ρ, f, hρ, hρV, hρc, hρb, hf, hanti, hρf⟩ := exists_halfTurn o hU.connectedComponentIn
    isPreconnected_connectedComponentIn (U := V) ⟨hab, by rw [hmeet, ncard_singleton]⟩
    (hV (isPreconnected_range c.contMDiff_toFun.continuous) ⟨0, hc0⟩ haU)
    (hV (isPreconnected_range b.contMDiff_toFun.continuous) (hbr ▸ ⟨1, rfl⟩) (by
      rw [hbr]
      rintro _ ⟨z, rfl⟩
      exact hAU ⟨_, ⟨mem_univ _, h01⟩, rfl⟩))
  have hρU : EqOn ρ id Uᶜ := hρV.mono (compl_subset_compl.2 (connectedComponentIn_subset _ _))
  have hρ0 : ρ (A (1, 0)) = A (1, 0) := by
    have : ρ (A (1, 0)) ∈ c.range ∩ b.range := ⟨hρc ▸ ⟨_, ⟨0, hc0⟩, rfl⟩,
      hρb ▸ ⟨_, hbr ▸ ⟨1, rfl⟩, rfl⟩⟩
    rwa [hmeet] at this
  have hρA : ∀ h, range (fun z => (ρ ∘ A) (z, h)) = ρ '' range fun z => A (z, h) := fun h =>
    range_comp ρ fun z => A (z, h)
  have hρA0 : range (fun z => (ρ ∘ A) (z, 0)) = range fun z => A (z, 0) := by
    rw [hρA, ← hbr, hρb]
  obtain ⟨m, hm⟩ := c.injective_mod 0 (f 0) (by rw [← hρf, hc0, hρ0])
  rw [zero_add] at hm
  have hε2 : ε' * ε' = 1 ∧ ∀ s > 0, 0 < ε' * (f (ε * s) - m) := by
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl
    · exact absurd rfl heq
    · exact ⟨by norm_num, fun s hs => by linarith [hanti (show (0 : ℝ) < 1 * s by linarith)]⟩
    · exact ⟨by norm_num, fun s hs => by linarith [hanti (show -1 * s < 0 by linarith)]⟩
    · exact absurd rfl heq
  have hlim : Tendsto (fun s => ε' * (f (ε * s) - m)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul ((hf.comp (continuous_const.mul
      continuous_id)).sub continuous_const)).tendsto' 0 0 (by simp [hm])).mono_left
        nhdsWithin_le_nhds, eventually_of_mem self_mem_nhdsWithin hε2.2⟩
  have hside : ∀ δ > 0, ∃ h ∈ Ioo 0 δ, ∃ h' ∈ Ioo 0 δ, A' (1, h) = (ρ ∘ A) (1, h') :=
    fun δ hδ => by
    obtain ⟨s, ⟨h, hh, e⟩, h', hh', e'⟩ := ((hlim.eventually (hdir' δ hδ)).and (hdir δ hδ)).exists
    refine ⟨h, hh, h', hh', e.symm.trans ?_⟩
    rw [← mul_assoc, hε2.1, one_mul, comp_apply, ← e', hρf]
    simpa using c.periodic.sub_int_mul_eq m (x := f (ε * s))
  obtain ⟨φ, hφ, hφU, hφc, hφb, hφ1⟩ := exists_diffeomorph_of_common_fibre (A := ρ ∘ A) (a := c) o
    (fun p => (hA p).comp (𝓡 2) F (ρ.isLocalDiffeomorph _)) (ρ.injective.comp_injOn hAi) hA' hAi'
    (by rw [image_comp, image_comp, ← ha, image_inter (f := ρ) ρ.injective, hρc]) ha'
    (hcore.trans hρA0.symm) hside hU (by
      rintro _ ⟨q, hq, rfl⟩
      by_contra h
      exact h ((show (ρ ∘ A) q = A q from ρ.injective (hρU h)).symm ▸ hAU ⟨q, hq, rfl⟩)) hAU'
  refine ⟨ρ.trans φ, hφ.comp hρ (φ.mdifferentiable (by simp)) (ρ.mdifferentiable (by simp)),
    fun z hz => ?_, ?_, ?_, ?_⟩
  · show φ (ρ z) = z
    rw [hρU hz, id, hφU hz, id]
  · show (φ ∘ ρ) '' c.range = c.range
    rw [image_comp, hρc, hφc]
  · show (φ ∘ ρ) '' _ = _
    rw [image_comp, ← hρA, hφb, hρA0]
  · show (φ ∘ ρ) '' _ = _
    rw [image_comp, ← hρA, hφ1]

end HandleCalculus

end
