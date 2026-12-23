/-
Handled cylinders over cables, as framed diagrams.
-/
import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.Lemmas.Lasagna.Twist.Handle.Exists.ArcChart
import Canon.Lemmas.Lasagna.Twist.Handle.Exists.FramedShell
import Canon.Lemmas.Lasagna.Twist.Handle.Exists.HandledCylinder
import Canon.Lemmas.Lasagna.Twist.Handle.Exists.UpField

/-!
# The handled cylinder as a shell

For every parallel of a cable of a tubed link there is a handled cylinder and a diagram in the
shell over it, framed by the image of the vector `I` of the discs of the tube: the handle lies
where the disc coordinate is real, so this field is nowhere tangent.

## Main results

* `FoamCat.KirbyColour.exists_isHandledCylinder_shell`: the cylinder and the diagram.
-/

open scoped Manifold ContDiff Topology
open Set Metric
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- A vector of the framing of a cable is the image of the upward field at a point of the cable. -/
theorem exists_upField_of_mem_framing (T : Knot.Tube L) (m : Fin n → ℕ)
    {v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hv : v ∈ (framedCable T m).framing) :
    ∃ x ∈ (alternatingCable T m).carrier,
      v = tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨x, T.upField x⟩ := by
  obtain ⟨k, t, rfl⟩ := hv
  set b := (Fintype.equivFin (Parallel m)).symm k
  set p : ℝ × ℂ := (parallelSign b.2 * t, (copyRadius b.2 : ℂ))
  refine ⟨T b.1 p, (mem_alternatingCable_carrier T).2 ⟨b, t, rfl⟩, ?_⟩
  rw [T.upField_apply, ← Knot.Tube.mfderiv_eq_fderiv_of_euclidean]
  exact tangentMap_comp_at (⟨p, ((0 : ℝ), Complex.I)⟩ :
      TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (ℝ × ℂ))
    (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
    ((T.contMDiff b.1).mdifferentiableAt (by simp))

/-- **The handled cylinder exists**, in the closed solid tori, together with a diagram in the shell
over it. -/
theorem exists_isHandledCylinder_shell (T : Knot.Tube L) (m : Fin n → ℕ) (a : Parallel m) :
    ∃ S, ∃ E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m),
      IsHandledCylinder T m a S ∧ E.IsShellOver S ∧
        ∀ q ∈ S.carrier, ∃ i u w, ‖w‖ ≤ 1 ∧ q.1 = T i (u, w) := by
  obtain ⟨ε, h, hε, hh⟩ := exists_arcChart T a
  have hC := fun x hx => (hh x hx).2.1
  obtain ⟨S, hout, hin⟩ := exists_handledCylinder (alternatingCable T m) h
    (i := Fintype.equivFin (Parallel m) a) hε hC
    (fun x hx h1 h2 => ((hh x hx).2.2 h1 h2).trans (by simp [alternatingCable]))
  obtain ⟨htime, hflat, hdisc⟩ := handleBall_inter_flat (alternatingCable T m) h hC
  have hS : IsHandledCylinder T m a S :=
    ⟨handleBall h, htime, hflat, fun p hp => by
      obtain ⟨x, hx, h1, h2, e⟩ := hdisc p hp
      exact ⟨_, ((hh x hx).2.2 h1 h2).symm.trans e.symm⟩, hout, hin⟩
  have hreal : ∀ q ∈ S.carrier, ∃ i u w, ‖w‖ ≤ 1 ∧ q.1 = T i (u, w) ∧ w.im = 0 := by
    intro q hq
    by_cases hb : q ∈ handleBall h '' HandledUnknot.modelBall
    · obtain ⟨p, hp, rfl⟩ := hin.le ⟨hq, hb⟩
      rw [HandleModel.standardHandle_eq] at hp
      obtain ⟨hn, ht, -⟩ := hp
      have hx := (turnedBall_bounds
        (mem_image_of_mem ballTurn (show p ∈ HandledUnknot.modelBall from ⟨hn, by simp [ht]⟩))).1
      obtain ⟨u, w, hn, e, hw⟩ := (hh _ (mem_closedBall_zero_iff.2 hx.le)).1
      exact ⟨a.1, u, w, hn, e, by rw [hw]; simp [ballTurn_apply, ht]⟩
    · obtain ⟨b, t, e⟩ := (mem_alternatingCable_carrier T).1 (hout.le ⟨hq, hb⟩).1
      refine ⟨b.1, _, _, ?_, e.symm, Complex.ofReal_im _⟩
      rw [Complex.norm_real, Real.norm_of_nonneg (Lasagna.Strand.copyRadius_pos _).le, copyRadius,
        div_le_one (by positivity)]
      linarith
  obtain ⟨E, hE⟩ := Lasagna.exists_isShellOver_of_field S (K := framedCable T m)
    (K' := framedCable T m) rfl rfl (ν := fun q => (T.upField q.1, 0))
    (O := Prod.fst ⁻¹' ⋃ i, range (T i))
    ((isOpen_iUnion fun i => T.isOpen_range i).preimage continuous_fst)
    (fun q hq => by
      obtain ⟨i, u, w, -, e, -⟩ := hreal q hq.1
      exact mem_iUnion.2 ⟨i, (u, w), e.symm⟩)
    ((T.contDiffOn_upField.comp contDiff_fst.contDiffOn fun _ hq => hq).prodMk contDiffOn_const)
    (fun V χ hχ q hq _ => T.upField_notMem_range hχ.isOpen
      (fun r hr => by
        obtain ⟨i, u, w, -, h⟩ := hreal _ (hχ.mapsTo hr)
        exact ⟨i, u, w, h⟩) hq (hχ.differentiableAt hq))
    (fun v hv => by
      obtain ⟨x, hx, e⟩ := exists_upField_of_mem_framing T m hv
      exact ⟨x, hx, rfl, e⟩)
    (fun v hv => by
      obtain ⟨x, hx, e⟩ := exists_upField_of_mem_framing T m hv
      exact ⟨x, hx, rfl, e⟩)
  exact ⟨S, E, hS, hE, fun q hq => by
    obtain ⟨i, u, w, hw, e, -⟩ := hreal q hq
    exact ⟨i, u, w, hw, e⟩⟩

end FoamCat.KirbyColour

end
