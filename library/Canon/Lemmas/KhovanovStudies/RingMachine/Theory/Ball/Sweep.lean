/-
The lasagna machine over a commutative ring: sweep (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.Ball.Sweep
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Ball.Base

/-!
# Over a commutative ring: sweep

The statements of
`Canon.Lemmas.Lasagna.GlTwo.Ball.Sweep`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `SphereTheory.exists_carried_normalize`: **A cobordism has a normalised one, and the ends'
  similarities commute with the two maps.**
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

variable {o : ℝ → R3} {ρ : ℝ → ℝ}

variable {k : Type} [CommRing k] {A : SpaceTheory k} (B : SphereTheory A)

/-- **A cobordism has a normalised one, and the ends' similarities commute with the two maps.** -/
theorem SphereTheory.exists_carried_normalize (ho : ContDiff ℝ ∞ o) (hρ : ContDiff ℝ ∞ ρ)
    (hpos : ∀ t, 0 < ρ t) {o₀ o₁ : R3} {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : 0 < ρ₁)
    (hrest : ∃ ε > 0, (∀ t < ε, o t = o₀ ∧ ρ t = ρ₀) ∧ ∀ t > 1 - ε, o t = o₁ ∧ ρ t = ρ₁)
    {X Y X' Y' : SpaceLink} (R : Knot.LinkCobordism X.2 Y.2)
    (hX : RoundLink.IsImage (similarity o₀ ρ₀⁻¹ (inv_pos.2 hρ₀)) X.round X'.round)
    (hY : RoundLink.IsImage (similarity o₁ ρ₁⁻¹ (inv_pos.2 hρ₁)) Y.round Y'.round) :
    ∃ R' : Knot.LinkCobordism X'.2 Y'.2, IsCarried (normalizeBall o ρ) R R' ∧ ∀ n z,
      A.map R' n (B.act _ (preserves_similarity o₀ (inv_pos.2 hρ₀)) X X' hX n z) =
        B.act _ (preserves_similarity o₁ (inv_pos.2 hρ₁)) Y Y' hY n (A.map R n z) := by
  obtain ⟨ε, hε, hb, he⟩ := hrest
  obtain ⟨c, hc, c0, c1, hmem, ⟨δ, hδ, hcb, hce⟩, hclock⟩ := exists_rested_clock hε
  have hoc : ∀ t, o (c t) = o t ∧ ρ (c t) = ρ t := fun t => by
    rcases hclock t with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h]; exact ⟨rfl, rfl⟩
    · exact ⟨(hb _ h').1.trans (hb _ h).1.symm, (hb _ h').2.trans (hb _ h).2.symm⟩
    · exact ⟨(he _ h').1.trans (he _ h).1.symm, (he _ h').2.trans (he _ h).2.symm⟩
  set M := ballMotion ho hρ hpos
  set G := Motion.ofSpaceMotion M
  set r : ℝ → ℝ := fun t => 2 + c t
  have hval : ∀ t y, G.toFun (r t, y) = (ρ t)⁻¹ • (y - o t) := fun t y => by
    show M.toFun (2 + c t) y = _
    rw [ballMotion_of_one_le ho hρ hpos (by linarith [(hmem t).1]), add_sub_cancel_left,
      (hoc t).1, (hoc t).2]
  have hsweep : sweep G r = normalizeBall o ρ := funext fun p => Prod.ext (hval p.2 p.1) rfl
  have hr : ContDiff ℝ ∞ r := contDiff_const.add hc
  have hrrest : ∃ δ > 0, (∀ t < δ, r t = r 0) ∧ ∀ t > 1 - δ, r t = r 1 :=
    ⟨δ, hδ, fun t h => congrArg (2 + ·) (hcb t h), fun t h => congrArg (2 + ·) (hce t h)⟩
  have hread₀ : ∀ y, Knot.stereoInv (G.toFun (r 0, y)) =
      similarity o₀ ρ₀⁻¹ (inv_pos.2 hρ₀) (Knot.stereoInv y) := fun y => by
    rw [hval, (hb 0 hε).1, (hb 0 hε).2, similarity_stereoInv]
  have hread₁ : ∀ y, Knot.stereoInv (G.toFun (r 1, y)) =
      similarity o₁ ρ₁⁻¹ (inv_pos.2 hρ₁) (Knot.stereoInv y) := fun y => by
    rw [hval, (he 1 (by linarith)).1, (he 1 (by linarith)).2, similarity_stereoInv]
  obtain ⟨τ, -, -, -, -, -, -, -, hτ, hR⟩ := LevelFamily.exists_profile R
  set W := LevelFamily.ofCobordism R
  have hA : ∀ u ∈ (univ : Set ℝ), ∀ q ∈ W.dom, ∀ y, (q, y) ∈ W.carrier → (u, y) ∈ G.source :=
    fun u _ q _ y _ => mem_univ _
  set W' := LevelFamily.moved W G univ isOpen_univ hA
  have hl₀ := hR.isLevelLink_zero hτ
  have hl₁ := hR.isLevelLink_one hτ
  obtain ⟨hr0, hr1⟩ := hτ.isRegular_ends
  have hat : ∀ {q : ℝ}, q ∈ W.dom → ∀ {K}, W.IsLevelLink q K → ∀ {u} {φ : S3 → S3} {K'},
      (∀ y, Knot.stereoInv (G.toFun (u, y)) = φ (Knot.stereoInv y)) →
      RoundLink.IsImage φ K.round K'.round → W'.IsLevelLink (u, q) K' :=
    fun hq _ hK _ _ _ hrd hi => LevelFamily.isLevelLink_moved_of_isImage (mem_univ _) hq hK
      (fun y _ => hrd y) hi fun y _ => spaceDet_ballMotion_pos ho hρ hpos _ y
  have hid : ∀ y, Knot.stereoInv (G.toFun (0, y)) = id (Knot.stereoInv y) := fun y =>
    congrArg Knot.stereoInv (ballMotion_zero ho hρ hpos y)
  have ht : W'.IsTransversal fun t => (r t, τ t) :=
    LevelFamily.isTransversal_moved hτ hr hrrest fun _ => mem_univ _
  have tramp : ∀ {q : ℝ}, W.IsRegular q → ∀ b : ℝ, W'.IsTransversal fun t => (ramp t * b, q) :=
    fun {q} hq b => LevelFamily.isTransversal_moved hq.isTransversal_const
      (contDiff_ramp.mul contDiff_const) ⟨1 / 3, by norm_num,
        fun t ht => by rw [ramp_of_le ht.le, ramp_zero],
        fun t ht => by rw [ramp_of_ge (by linarith), ramp_one]⟩ fun _ => mem_univ _
  obtain ⟨R', hR'⟩ := LevelFamily.exists_pathCobordism ht (L := X') (M := Y')
    (hat hr0.1 hl₀ hread₀ hX) (hat hr1.1 hl₁ hread₁ hY)
  obtain ⟨PL, hPL⟩ := LevelFamily.exists_pathCobordism (tramp hr0 (r 0)) (L := X) (M := X')
    (by simpa using hat hr0.1 hl₀ hid (RoundLink.isImage_id _))
    (by simpa using hat hr0.1 hl₀ hread₀ hX)
  obtain ⟨PM, hPM⟩ := LevelFamily.exists_pathCobordism (tramp hr1 (r 1)) (L := Y) (M := Y')
    (by simpa using hat hr1.1 hl₁ hid (RoundLink.isImage_id _))
    (by simpa using hat hr1.1 hl₁ hread₁ hY)
  have hmove : ∀ {q : ℝ}, q ∈ W.dom → ∀ {K K' : SpaceLink}, W.IsLevelLink q K → ∀ {b : ℝ}
      {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (hg : (Manifold.sphereOrientation 3).Preserves
        (Manifold.sphereOrientation 3) g), g Pole.pole = Pole.pole →
      (∀ y, Knot.stereoInv (G.toFun (b, y)) = g (Knot.stereoInv y)) →
      ∀ (hi : RoundLink.IsImage g K.round K'.round) (P : Knot.LinkCobordism K.2 K'.2),
        W'.IsPathCobordism (fun t => (ramp t * b, q)) P →
        ∀ n z, B.act g hg K K' hi n z = A.map P n z := by
    intro q hq K K' hK b g hg hp hrd hi P hP n z
    have hφ : ContDiff ℝ ∞ fun t => ramp t * b := contDiff_ramp.mul contDiff_const
    have key := B.transport_motion' g hg hp (M.reparam (fun t => ramp t * b) hφ)
      (fun y => by simp [SpaceMotion.reparam, M, ballMotion_zero])
      (fun y => by simpa [SpaceMotion.reparam, G, Motion.ofSpaceMotion] using (hrd y).symm) K K' hi
          P (fun t _ x => ?_) n
      ((B.chart K n).symm z)
    · simpa [SphereTheory.act] using key
    rw [hP.1, hK.1]
    exact LevelFamily.mem_moved_iff (hD := isOpen_univ) (hA := hA) (mem_univ _) hq
  refine ⟨R', ⟨?_, ?_, fun V φ hφ => ?_⟩, fun n z => ?_⟩
  · rw [← hsweep]
    exact injOn_sweep.mono fun p _ => mem_univ _
  · rw [← hsweep]
    exact LevelFamily.carrier_sweep (fun _ => mem_univ _) hτ.2.2.1 hR hR'
  · rw [← hsweep]
    exact LevelFamily.isPositiveChart_sweep hr (fun _ => mem_univ _) hτ ht hR hR'
      (fun z _ => spaceDet_ballMotion_pos ho hρ hpos _ _) hφ
  rw [hmove hr0.1 hl₀ (preserves_similarity _ _) (similarity_pole _ _) hread₀ hX PL hPL,
    hmove hr1.1 hl₁ (preserves_similarity _ _) (similarity_pole _ _) hread₁ hY PM hPM]
  exact DFunLike.congr_fun (A.map_moved_square_along convex_univ (subset_univ _) (mem_univ _)
    (fun y _ => ballMotion_zero ho hρ hpos y) hτ hr hrrest (fun _ => mem_univ _) hl₀
    (hat hr1.1 hl₁ hread₁ hY) hR hR' hPL hPM n) z

end KhovanovStudies.RingMachine

end
