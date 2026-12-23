/-
The complex defining function of a slab surface.
-/
import Canon.Lemmas.Analysis.LineDefiningFunction
import Canon.Lemmas.LevineTristram.SlabSurface
import Canon.Lemmas.Topology.PathAvoidBall

/-!
# The defining function of a slab surface

The lines of the section of a slab surface form a line bundle over `ℝ³ × ℝ` which is constant far
away and does not change with the height outside the slab.  So the surface is the zero set of a
smooth complex function with simple zeros, which is `1` far away and does not change with the
height outside the slab.

## Main results

* `Knot.SlabSurface.exists_function`: the function.
-/

open Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace Knot

variable {n₀ n₁ g : ℕ} {L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- The coordinates of `ℝ³ × ℝ` with the last space coordinate put last. -/
def slabCoord : (((ℝ × ℝ) × ℝ) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (!₂[p.1.1.1, p.1.1.2, p.2], p.1.2)
      invFun := fun q => (((q.1 0, q.1 1), q.2), q.1 2)
      map_add' := fun p q => by
        refine Prod.ext ?_ rfl
        ext i; fin_cases i <;> simp
      map_smul' := fun r p => by
        refine Prod.ext ?_ rfl
        ext i; fin_cases i <;> simp
      left_inv := fun p => by simp
      right_inv := fun q => by
        refine Prod.ext ?_ rfl
        ext i; fin_cases i <;> simp }

/-- The value of the coordinates. -/
theorem slabCoord_apply (a b t z : ℝ) : slabCoord (((a, b), t), z) = (!₂[a, b, z], t) := rfl

/-- The inverse of the coordinates. -/
theorem slabCoord_symm_apply (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    slabCoord.symm (x, t) = (((x 0, x 1), t), x 2) := rfl

/-- One large coordinate makes a vector long. -/
theorem le_norm_of_le_abs {a b z R : ℝ} (h : R ≤ |a| ∨ R ≤ |b| ∨ R ≤ |z|) :
    R ≤ ‖(!₂[a, b, z] : EuclideanSpace ℝ (Fin 3))‖ := by
  rcases h with h | h | h
  · exact h.trans (by simpa using PiLp.norm_apply_le (!₂[a, b, z] : EuclideanSpace ℝ (Fin 3)) 0)
  · exact h.trans (by simpa using PiLp.norm_apply_le (!₂[a, b, z] : EuclideanSpace ℝ (Fin 3)) 1)
  · exact h.trans (by simpa using PiLp.norm_apply_le (!₂[a, b, z] : EuclideanSpace ℝ (Fin 3)) 2)

/-- A long vector has a large coordinate. -/
theorem exists_lt_abs_of_two_mul_lt_norm {x : EuclideanSpace ℝ (Fin 3)} {R : ℝ} (hR : 0 ≤ R)
    (h : 2 * R < ‖x‖) : R < |x 0| ∨ R < |x 1| ∨ R < |x 2| := by
  by_contra hcon
  simp only [not_or, not_lt] at hcon
  obtain ⟨h0, h1, h2⟩ := hcon
  have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have e : ∀ y, |y| ≤ R → y ^ 2 ≤ R ^ 2 := fun y hy => by
    rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  nlinarith [e _ h0, e _ h1, e _ h2, pow_lt_pow_left₀ h (by positivity) two_ne_zero, sq_nonneg R]

/-- **The defining function of a slab surface.** -/
theorem SlabSurface.exists_function (T : SlabSurface L₀ L₁ g) :
    ∃ u : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ, ContDiff ℝ ∞ u ∧ (∀ p, u p = 0 ↔ T.sect p = 0) ∧
      (∀ x t, t ≤ 0 → u (x, t) = u (x, 0)) ∧ (∀ x t, 1 ≤ t → u (x, t) = u (x, 1)) ∧
      (∃ R, ∀ x t, R ≤ ‖x‖ → u (x, t) = 1) ∧
      ∀ p, u p = 0 → Function.Surjective (fderiv ℝ u p) := by
  obtain ⟨e, R₀, he, hfar⟩ := T.exists_sect_eq
  obtain ⟨R, hR, hR₀⟩ : ∃ R : ℝ, 0 ≤ R ∧ R₀ ≤ R := ⟨max R₀ 0, le_max_right _ _, le_max_left _ _⟩
  replace hfar : ∀ x t, R ≤ ‖x‖ → T.sect (x, t) = e := fun x t h => hfar x t (hR₀.trans h)
  obtain ⟨s, hs⟩ : ∃ s : ((ℝ × ℝ) × ℝ) × ℝ → EuclideanSpace ℂ (Fin 5),
      s = fun p => T.sect (slabCoord p) := ⟨_, rfl⟩
  let clip : ℝ → ℝ := fun a => max (-R) (min R a)
  let ρ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun y => ((clip y.1.1, clip y.1.2), max 0 (min 1 y.2))
  have hsρ : ∀ y z, s (ρ y, z) = s (y, z) := by
    rintro ⟨⟨a, b⟩, t⟩ z
    simp only [hs, ρ, slabCoord_apply]
    have ht : ∀ x, T.sect (x, max 0 (min 1 t)) = T.sect (x, t) := fun x => by
      rcases le_total t 0 with h | h
      · rw [min_eq_right (by linarith), max_eq_left h, T.sect_of_nonpos x t h]
      · rcases le_total 1 t with h' | h'
        · rw [min_eq_left h', max_eq_right zero_le_one, T.sect_of_one_le x t h']
        · rw [min_eq_right h', max_eq_right h]
    rw [ht]
    by_cases hab : |a| ≤ R ∧ |b| ≤ R
    · obtain ⟨ha, hb⟩ := hab
      rw [abs_le] at ha hb
      simp [clip, min_eq_right ha.2, max_eq_right ha.1, min_eq_right hb.2, max_eq_right hb.1]
    · have key : ∀ c, R < |c| → R ≤ |clip c| := fun c hc => by
        rcases lt_abs.1 hc with h | h
        · simp [clip, min_eq_left h.le, max_eq_right (show -R ≤ R by linarith), abs_of_nonneg hR]
        · simp [clip, min_eq_right (show c ≤ R by linarith), max_eq_left (show c ≤ -R by linarith),
            abs_of_nonneg hR]
      rw [not_and_or, not_le, not_le] at hab
      rw [hfar _ _ (le_norm_of_le_abs (hab.imp (key a) fun h => Or.inl (key b h))),
        hfar _ _ (le_norm_of_le_abs (hab.imp le_of_lt fun h => Or.inl h.le))]
  have hloc : ∀ p, s p = 0 → ∃ (V : Set (((ℝ × ℝ) × ℝ) × ℝ)) (a : ((ℝ × ℝ) × ℝ) × ℝ → ℂ)
      (v : ((ℝ × ℝ) × ℝ) × ℝ → EuclideanSpace ℂ (Fin 5)), IsOpen V ∧ p ∈ V ∧
      ContDiffOn ℝ ∞ a V ∧ ContDiffOn ℝ ∞ v V ∧ (∀ x ∈ V, v x ≠ 0) ∧
      (∀ x ∈ V, s x = a x • v x) ∧ fderiv ℝ a p ≠ 0 := fun p hp => by
    obtain ⟨V, a, v, hV, hpV, ha, hv, hvne, hsv, hda⟩ := T.exists_local (slabCoord p) (by rwa [hs] at hp)
    refine ⟨slabCoord ⁻¹' V, a ∘ slabCoord, v ∘ slabCoord, hV.preimage slabCoord.continuous, hpV,
      ha.comp slabCoord.contDiff.contDiffOn fun _ h => h,
      hv.comp slabCoord.contDiff.contDiffOn fun _ h => h, fun x hx => hvne _ hx,
      fun x hx => by rw [hs]; exact hsv _ hx, fun h0 => ?_⟩
    rw [slabCoord.comp_right_fderiv] at h0
    obtain ⟨w, hw⟩ := hda 1
    have h1 := congrArg (fun L => L (slabCoord.symm w)) h0
    simp [hw] at h1
  let A : Set ((ℝ × ℝ) × ℝ) := (Metric.closedBall (0 : ℝ × ℝ) R)ᶜ ×ˢ univ
  have hA : IsPathConnected ((Metric.closedBall (0 : ℝ × ℝ) R)ᶜ) :=
    isPathConnected_compl_closedBall (by rw [← Module.finrank_eq_rank]; norm_cast; simp) hR
  have hAabs : ∀ a b : ℝ, ∀ t : ℝ, ((a, b), t) ∈ A ↔ R < |a| ∨ R < |b| := fun a b t => by
    simp [A, Prod.norm_def, imp_iff_not_or]
  obtain ⟨u, hus, hu0, ⟨R', hRR', hu1⟩, huB, huloc⟩ := exists_complexDefiningFunction
    (s := s) (hs ▸ T.contDiff_sect.comp slabCoord.contDiff) hloc (ρ := ρ) (by fun_prop)
    (((isCompact_Icc (a := -R) (b := R)).prod (isCompact_Icc (a := -R) (b := R))).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    (fun y => ⟨⟨⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩,
      le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
    hsρ he (R := R) (A := A) (hA.isConnected.isPreconnected.prod isPreconnected_univ)
    (hA.nonempty.prod univ_nonempty) (by
      rintro ⟨⟨a, b⟩, t⟩ z h
      rw [hs]
      simp only [slabCoord_apply]
      refine hfar _ _ (le_norm_of_le_abs ?_)
      rcases h with h | h
      · exact ((hAabs a b t).1 h).imp le_of_lt fun h => Or.inl h.le
      · exact Or.inr (Or.inr h))
  have hprod : ∀ (I : Set ℝ) (c : ℝ), IsPreconnected I → c ∈ I →
      (∀ t ∈ I, max 0 (min 1 t) = max 0 (min 1 c)) → ∀ x t, t ∈ I →
      u (slabCoord.symm (x, t)) = u (slabCoord.symm (x, c)) := fun I c hI hc hconst x t ht => by
    simp only [slabCoord_symm_apply]
    refine huB ({(x 0, x 1)} ×ˢ I) (isPreconnected_singleton.prod hI) ?_
      ((x 0, x 1), t) ⟨rfl, ht⟩ ((x 0, x 1), c) ⟨rfl, hc⟩ _
    rintro ⟨y, t₁⟩ ⟨hy : y = _, h₁⟩ ⟨y', t₂⟩ ⟨hy' : y' = _, h₂⟩
    simp only [ρ, hy, hy', hconst t₁ h₁, hconst t₂ h₂]
  refine ⟨fun p => u (slabCoord.symm p), hus.comp slabCoord.symm.contDiff, fun p => ?_,
    fun x t ht => ?_, fun x t ht => ?_, ⟨2 * R' + 1, fun x t hx => ?_⟩, fun p hp => ?_⟩
  · rw [hu0, hs]; simp
  · exact hprod (Iic 0) 0 isPreconnected_Iic self_mem_Iic
      (fun s (hs : s ≤ 0) => by simp [min_eq_right (hs.trans zero_le_one), hs]) x t ht
  · exact hprod (Ici 1) 1 isPreconnected_Ici self_mem_Ici
      (fun s (hs : 1 ≤ s) => by simp [min_eq_left hs]) x t ht
  · simp only [slabCoord_symm_apply]
    rcases exists_lt_abs_of_two_mul_lt_norm (hR.trans hRR') (x := x) (by linarith) with h | h | h
    · exact hu1 _ _ (Or.inl ((hAabs _ _ _).2 (Or.inl (hRR'.trans_lt h))))
    · exact hu1 _ _ (Or.inl ((hAabs _ _ _).2 (Or.inr (hRR'.trans_lt h))))
    · exact hu1 _ _ (Or.inr h.le)
  · have hs0 : s (slabCoord.symm p) = 0 := (hu0 _).1 hp
    obtain ⟨V, a, v, hV, hpV, ha, hv, hvne, hsv, hda⟩ := T.exists_local p (by simpa [hs] using hs0)
    obtain ⟨c, hc, hcne, huc⟩ := huloc (slabCoord ⁻¹' V) (a ∘ slabCoord) (v ∘ slabCoord)
      (hV.preimage slabCoord.continuous) (hv.comp slabCoord.contDiff.contDiffOn fun _ h => h)
      (fun x hx => hvne _ hx) fun x hx => by rw [hs]; exact hsv _ hx
    have hnn : fderiv ℝ (a ∘ slabCoord) (slabCoord.symm p) ≠ 0 := fun h0 => by
      rw [slabCoord.comp_right_fderiv, slabCoord.apply_symm_apply] at h0
      obtain ⟨w, hw⟩ := hda 1
      have h1 := congrArg (fun L => L (slabCoord.symm w)) h0
      simp [hw] at h1
    have hpV' : slabCoord.symm p ∈ slabCoord ⁻¹' V := by simpa using hpV
    have hc0 : c (slabCoord.symm p) ≠ 0 := hcne _ hpV' hnn
    have ha0 : a p = 0 := by
      have h := hsv p hpV
      rw [(by simpa [hs] using hs0 : T.sect p = 0)] at h
      exact (smul_eq_zero.1 h.symm).resolve_right (hvne p hpV)
    have heq : (fun q => u (slabCoord.symm q)) =ᶠ[𝓝 p] fun q => a q * c (slabCoord.symm q) := by
      filter_upwards [hV.mem_nhds hpV] with q hq
      rw [huc (slabCoord.symm q) (by simpa using hq)]
      simp
    have hdc : DifferentiableAt ℝ (fun q => c (slabCoord.symm q)) p :=
      DifferentiableAt.comp p ((hc.contDiffAt ((hV.preimage slabCoord.continuous).mem_nhds hpV')
        ).differentiableAt (by simp)) slabCoord.symm.differentiableAt
    have hda' : DifferentiableAt ℝ a p :=
      (ha.contDiffAt (hV.mem_nhds hpV)).differentiableAt (by simp)
    intro w
    rw [heq.fderiv_eq, fderiv_fun_mul hda' hdc]
    obtain ⟨q, hq⟩ := hda (w / c (slabCoord.symm p))
    refine ⟨q, ?_⟩
    simp only [add_apply, smul_apply, smul_eq_mul, ha0, zero_mul, zero_add, hq]
    field_simp

end Knot

end
