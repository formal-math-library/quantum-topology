/-
Closed braids with the vertical field as companions of satellites.
-/
import Canon.Lemmas.Braid.ClosedBraid.OfConfLoop
import Canon.Lemmas.Homfly.Annulus.SideBySide
import Canon.Lemmas.Homfly.Satellite.ClosureSatellite
import Canon.Lemmas.Homfly.Satellite.TubeIsotopy

/-!
# Closed braids with the vertical field as companions

The closed braid of a word with the vertical field is isotopic, as a framed link, to the closed
curves of a squashed loop that first rests in the slots and then reads the word, and the thin
tubes of these curves are a tubular family of the latter.  So every satellite whose companion is
isotopic to the closed braid is the closure of a cabled braid.

## Main results

* `Homfly.exists_upright_companion`: the squashed companion of a closed braid.
* `Homfly.exists_pushMap_closureLin_of_isotopicB_upright`: the satellite of a framed link
  isotopic to a closed braid with the vertical field, by closures of combinations of braids.
-/

noncomputable section

namespace Homfly

open Set Function Annulus AnnulusLoop
open Braid (IsConfLoop ConfHomotopic IdleOn ReadsOn BraidGroup cableOffset cableBraid
  cableOffset_add_le strandPerm)
open Braid.ClosedBraid (cyl strandLink isConfLoop_strandPos readsOn_strandPos)
open scoped Manifold ContDiff

variable {n m : ℕ} {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- Squashing the radii of a loop gives a homotopic loop. -/
theorem confHomotopic_squash (h : IsConfLoop π r z) :
    ConfHomotopic π r z (fun a θ => squash (r a θ)) z := by
  refine ConfHomotopic.of_pattern h (fun a => contDiff_squash (h.contDiff_r a) (h.pos a))
    h.contDiff_z (fun a θ => zero_lt_one.trans (one_lt_squash (h.pos a θ)))
    (fun a θ => by simp only [h.shift_r]) h.shift_z fun θ a b hab => ?_
  rcases lt_trichotomy (r a θ) (r b θ) with hlt | heq | hgt
  · exact Or.inl (mul_pos_of_neg_of_neg (sub_neg.2 hlt)
      (sub_neg.2 (squash_lt_squash (h.pos a θ) hlt)))
  · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 fun hz => hab (h.inj θ a b heq hz)))
  · exact Or.inl (mul_pos (sub_pos.2 hgt) (sub_pos.2 (squash_lt_squash (h.pos b θ) hgt)))

/-- **The squashed companion of a closed braid.**  The closed braid of `w` with the vertical field
is isotopic to a framed link `K` formed by the closed curves of the squashed strands of a loop
that rests in the slots and then reads `w`; for every `ε > 0` for which the tubes of these strands
are disjoint embeddings they are a tubular family of `K`. -/
theorem exists_upright_companion {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h₀ : Braid.IsClosedBraidFrom w f L₀) :
    ∃ (r z : Fin n → ℝ → ℝ) (_ : IsConfLoop (strandPerm w) r z) (γ : ℝ)
      (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m),
      0 < γ ∧ IdleOn r (Equiv.refl _) 0 γ ∧ ReadsOn r z w (Equiv.refl _) γ (2 * Real.pi) ∧
      K.IsotopicB (Braid.upright L₀ (Braid.IsClosedBraid.isBraided ⟨f, h₀⟩)) ∧
      ∀ ε : ℝ, 0 < ε →
        IsEmbeddingFamily (fun _ => region) univ
          (fun c => cableTube (minimalPeriod (strandPerm w) (f c)) (squashPos r z (f c)) ε) →
        IsTubularFamily K
          fun c => cableTube (minimalPeriod (strandPerm w) (f c)) (squashPos r z (f c)) ε := by
  obtain ⟨r, z, hc, -, hread, hidle, -⟩ := exists_delayed_loop
    (F := univ) (fun _ _ _ => by simp) w Real.pi_pos.le
    (show Real.pi < 2 * Real.pi by linarith [Real.pi_pos]) le_rfl
  let L₁ := strandLink (strandPerm w) (squashPos r z) f h₀.1 (contDiff_squashPos hc)
    (squashPos_add_two_pi hc) (squashPos_injective hc) (squashPos_pos hc)
  have hb₁ : Braid.IsBraided L₁ := Braid.ClosedBraid.isBraided_of_strands _ (squashPos r z)
    (contDiff_squashPos hc) (squashPos_pos hc) f L₁ fun _ _ => rfl
  obtain ⟨Φ, hΦ, hΦs, hhom⟩ := ReadsOn.confHomotopic hc (isConfLoop_strandPos w)
    (hread.extend_left Real.pi_pos.le hidle) (readsOn_strandPos w)
  have hall := ((confHomotopic_squash hc).symm.trans hhom).trans
    (ConfHomotopic.comp_reparam (isConfLoop_strandPos w) hΦ hΦs).symm
  refine ⟨r, z, hc, Real.pi, Braid.upright L₁ hb₁, Real.pi_pos, hidle, hread,
    Braid.ClosedBraid.upright_isotopic_of_confHomotopic hall f h₀.1 L₁ L₀ hb₁ _ (fun _ _ => rfl)
      h₀.2, fun ε hε hE => ⟨hE, fun c t => ⟨?_, ε, 0, hε, ?_⟩⟩⟩
  all_goals have hper := squashPos_add_period hc (f c)
  all_goals beta_reduce
  · rw [cableTube_cyl hper (by norm_num)]
    show cyl _ _ = cyl (squashPos r z (f c) _) _
    simp
  · rw [fderiv_cableTube_vertical (contDiff_squashPos hc (f c)) hper (by norm_num), zero_smul,
      add_zero, zero_pow two_ne_zero, add_zero, div_one]
    show ε • vertical = ε • EuclideanSpace.single 2 1
    congr 1
    ext j
    fin_cases j <;> simp [vertical]

/-- **The satellite of a framed closed braid by closed braids in the skein.**  If `K` is isotopic
to the closed braid of `w` with the vertical field, then along every tubular family of `K` the
closures of combinations `a c` of braids go to the closure of their product in the slots of the
cables of the base slots times the cabled braid of `w`. -/
theorem exists_pushMap_closureLin_of_isotopicB_upright {R : Type*} [CommRing R] (x v : Rˣ) (z : R)
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m}
    {E : Fin m → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hE : IsTubularFamily K E)
    {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (h₀ : Braid.IsClosedBraidFrom w f L₀)
    (hK : K.IsotopicB (Braid.upright L₀ (Braid.IsClosedBraid.isBraided ⟨f, h₀⟩)))
    (s : Fin n → ℕ) (hs : ∀ a, s (strandPerm w a) = s a) {N : ℕ} (hN : ∑ a, s a = N)
    (a : ∀ c, MonoidAlgebra R (BraidGroup (s (f c)))) :
    ClosedSkein.pushMap hE.1 x v z (fun c => closureLin x v z _ (a c)) =
      ClosedSkein.pushMap isEmbeddingFamily_id_univ x v z (fun _ => closureLin x v z N
        ((List.ofFn fun c => MonoidAlgebra.mapDomainAlgHom R R
            (BraidGroup.shiftHom (cableOffset s (Equiv.refl _) (f c))
              (cableOffset_add_le hN _ _)) (a c)).prod *
          MonoidAlgebra.single (cableBraid s hN w (Equiv.refl _)) 1)) := by
  obtain ⟨r, z₀, hc, γ, K₁, hγ, hidle, hread, hiso, htube⟩ := exists_upright_companion h₀
  have hF : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < 2 → w ∈ interior (univ : Set ℂ) := fun _ _ _ => by simp
  obtain ⟨ε₁, hε₁, hemb⟩ := exists_isEmbeddingFamily_cableTube hF hc h₀.1
  obtain ⟨ε₂, hε₂, hpush⟩ := exists_pushMap_closureLin hF x v z hc hγ hidle hread h₀.1 s hs hN
    isEmbeddingFamily_id_univ
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  have hT := htube _ hε (hemb _ hε (min_le_left _ _))
  rw [IsTubularFamily.pushMap_eq_of_isotopicB hE hT (hK.trans hiso.symm)]
  exact hpush _ hε (min_le_right _ _) hT.1 a

end Homfly
