/-
The framed core lines of the bands of a boundary tangle.
-/
import Canon.Bridge.Proofs.Skein.Marked.AxisFields
import Canon.Bridge.Proofs.Skein.Thicken
import Canon.Lemmas.Links2.Proofs.StatedTangle.Tall
import Canon.Lemmas.Skein.TangleStack
import Canon.Lemmas.Skein.Wall.FramingSide

/-!
# The framed core lines of bands

The core lines of the bands of a boundary tangle, each framed by the velocity across the band, are
framed curves with the properties of a tangle as soon as the bands enter the surface transversally
along their core lines.

## Main definitions and results

* `Published2.Links.StatedTangle.loopCurve`, `Published2.Links.StatedTangle.arcCurve`: the framed
  core lines.
* `Published2.Links.StatedTangle.isTallTangle_core`: they are framed curves with the properties of
  a tangle.
* `Published2.Links.StatedTangle.isIsotopic_core_of_family`: they move by isotopies when the bands
  move.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {n m : ℕ}

/-- The core line of a closed band, framed by the velocity across the band. -/
def loopCurve (c : ℝ × ℝ → F × ℝ) (t : ℝ) : FramedPoint F := ⟨c (t, 0), loopAcross c (t, 0)⟩

/-- The core line of a band with two ends, framed by the velocity across the band. -/
def arcCurve (a : ℝ × ℝ → F × ℝ) (t : ℝ) : FramedPoint F := ⟨a (t, 0), bandAcross a (t, 0)⟩

/-- The bands enter the surface transversally along their core lines. -/
def EntersAcross (a : Fin m → ℝ × ℝ → F × ℝ) : Prop :=
  ∀ j b, (bandVel (a j) (endTime b, 0)).1 0 ≠ 0

theorem endTime_mem_pair (b : Bool) : endTime b ∈ ({0, 1} : Set ℝ) := by
  cases b <;> simp [endTime]

theorem endTime_injective : Injective endTime := by
  intro b b' h
  cases b <;> cases b' <;> simp_all [endTime]

/-- The velocity of a core line is the velocity along the band. -/
theorem arcVelocity_core {a : ℝ × ℝ → F × ℝ}
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ a bandRect) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    arcVelocity (fun u => a (u, 0)) t = bandVel a (t, 0) := by
  have hd : HasDerivWithinAt (fun u : ℝ => (u, (0 : ℝ))) (1, 0) (Icc 0 1) t :=
    (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ 0)
  rw [arcVelocity_comp (γ := fun u => (u, 0)) ha (by fun_prop)
    (fun u hu => ⟨hu, by norm_num, zero_le_one⟩) ht,
    hd.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  simp

/-- The velocity of a closed core line is the velocity along the band. -/
theorem curveVelocity_core {c : ℝ × ℝ → F × ℝ}
    (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ c) (t : ℝ) :
    (curveVelocity thickeningModel (fun u => c (u, 0)) t : Vec3) = loopVel c (t, 0) := by
  have hd : HasDerivAt (fun u : ℝ => (u, (0 : ℝ))) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t 0)
  rw [curveVelocity_comp_band (γ := fun u => (u, 0)) hc hd.differentiableAt, hd.deriv]
  simp
  rfl

variable {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}

/-- Arcs of a germ are smooth on the rectangle. -/
theorem contMDiffOn_bandRect (h : IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (j : Fin m) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (a j) bandRect :=
  (h.contMDiffOn j).mono (prod_mono_right (subset_univ _))

/-- At the ends the framing of a core line is vertical and points upwards. -/
theorem bandAcross_end_eq (h : IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (j : Fin m)
    (b : Bool) : bandAcross (a j) (endTime b, 0) =
      (0, deriv (fun s => (a j (endTime b, s)).2) 0) := by
  have hb := endTime_mem_Icc b
  unfold bandAcross
  rw [mfderivWithin_bandRect_eq_strip]
  exact mfderivWithin_strip_apply_zero_one_of_vertical hb
    ((h.contMDiffOn j).mdifferentiableOn (by simp) _ ⟨hb, mem_univ _⟩)
    fun s => (h.end_vertical j _ (endTime_mem_pair b) s).1

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- **The framed core lines of a germ of a tangle have the properties of a tangle**, when the arcs
enter the surface transversally. -/
theorem isTallTangle_core (h : IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (ht : EntersAcross a) :
    IsTallTangle (fun i => loopCurve (c i)) fun j => arcCurve (a j) := by
  have hIoo : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 := fun h => Ioo_subset_Icc_self h
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  obtain ⟨hl, -⟩ := Skein.OtherBridge.exists_isGermOf_of_isBandGerm h.closed
  refine ⟨⟨hl, fun j => ?_, fun i j s hs t ht' e => h.arc_injective i j s hs t ht' e,
    fun i j s t ht' => h.closed_ne_arc i s j t ht', fun i t => ?_, fun j t ht' => ?_,
    fun j b => ?_, fun _ _ => mem_univ _, fun j b => ?_, fun j t ht' => ?_, fun j b => ?_⟩,
    fun p q hpq he e => ?_⟩
  · exact contMDiffOn_field (W := ℝ) (V := fun _ => (0, 1)) (contMDiffOn_bandRect h j)
      uniqueDiffOn_rect (γ := fun t => (t, 0)) (by fun_prop) contDiffOn_const fun t ht => ⟨ht, h0⟩
  · exact Height.mem_interior_prod_real_iff.1 (h.closed.2.2.2.2 i t)
  · by_contra hb
    have hb' := ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).2 hb
    rcases (h.mem_boundary_iff j t (hIoo ht') 0).1 (TangleStack.mem_boundary_prod_real_iff.2 hb')
      with rfl | rfl <;> simp at ht'
  · exact TangleStack.mem_boundary_prod_real_iff.1
      ((h.mem_boundary_iff j _ (endTime_mem_Icc b) 0).2 (by simpa using endTime_mem_pair b))
  · show (arcVelocity (fun u => a j (u, 0)) (endTime b)).1 0 ≠ 0
    rw [arcVelocity_core (contMDiffOn_bandRect h j) (endTime_mem_Icc b)]
    exact ht j b
  · show LinearIndependent ℝ ![arcVelocity (fun u => a j (u, 0)) t, bandAcross (a j) (t, 0)]
    rw [arcVelocity_core (contMDiffOn_bandRect h j) ht']
    refine linearIndependent_pair_of_injective (v := (1, 0)) (w := (0, 1)) ?_ (by simp)
    have := h.injective_mfderivWithin j t ht'
    rwa [← mfderivWithin_bandRect_eq_strip] at this
  · exact ⟨_, h.end_upward j _ (endTime_mem_pair b), bandAcross_end_eq h j b⟩
  · obtain ⟨h1, h2⟩ := h.end_height p.1 q.1 _ (endTime_mem_pair p.2) _ (endTime_mem_pair q.2)
      (connectedComponentIn_eq he) e
    exact hpq (Prod.ext h1 (endTime_injective h2))

/-- **Families of germs of tangles are isotopies of the framed core lines**, when the arcs enter
the surface transversally all the time. -/
theorem isIsotopic_core_of_family {C : ℝ → Fin n → ℝ × ℝ → F × ℝ} {A : ℝ → Fin m → ℝ × ℝ → F × ℝ}
    (h : IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary F) C A)
    (ht : ∀ u ∈ Icc (0 : ℝ) 1, EntersAcross (A u)) (σ : Fin m → Bool → ℤˣ)
    (h0 : IsTallTangle (fun i => loopCurve (C 0 i)) fun j => arcCurve (A 0 j))
    (h1 : IsTallTangle (fun i => loopCurve (C 1 i)) fun j => arcCurve (A 1 j)) :
    (lower h0 σ).IsIsotopic (lower h1 σ) := by
  refine isIsotopic_lower_of_family (Φ := fun i p => loopCurve (C p.1 i) p.2)
    (Ψ := fun j p => arcCurve (A p.1 j) p.2) (fun i => ?_) (fun j => ?_)
    (fun u hu => isTallTangle_core (h.isTangleGerm hu) (ht u hu)) σ
  · exact (contMDiff_loopDir (C := fun u => C u i) (h.contMDiff i)
      (q := fun x => (x.1, x.2, 0)) (by fun_prop) (0, 1)).contMDiffOn
  · exact contMDiffOn_bandDir (A := fun u => A u j)
      ((h.contMDiffOn j).mono fun z hz => ⟨hz.1, hz.2.1, mem_univ _⟩)
      (q := fun x : ℝ × ℝ => (x.1, x.2, 0)) (by fun_prop)
      (fun x hx => ⟨hx.2, by norm_num, zero_le_one⟩) (0, 1)

end Published2.Links.StatedTangle
