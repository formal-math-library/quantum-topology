/-
Frames of pieces which consist of products of tori and planes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PartFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PeriodicTurn

/-!
# Frames over tori

The quotient of the piece `R` consists of products of a torus and a vector space.  Then every change
of the frame of `R` is homotopic to a standard one, which turns the frame over every torus by an
angle of given degrees.

## Main definitions

* `FurtherProofs.PropertyP.IsTorusAtlas Ψ`: coordinates of such pieces.

## Main results

* `FurtherProofs.PropertyP.IsTorusAtlas.exists_path`
* `FurtherProofs.PropertyP.IsTorusAtlas.exists_isUnitHomotopy`
-/

open scoped Manifold ContDiff Topology Matrix Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {R : Piece G q} {κ B : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The maps `Ψ j` are coordinates of the piece `R`.  Its quotient consists of products of tori and
the vector space `B`. -/
structure IsTorusAtlas (Ψ : κ → (Fin 2 → ℝ) × B → R) : Prop where
  isLocalDiffeomorph (j : κ) : IsLocalDiffeomorph 𝓘(ℝ, (Fin 2 → ℝ) × B) (𝓡 4) ∞ (Ψ j)
  exists_eq (x : R) : ∃ j p, Ψ j p = x
  smul_eq_iff (j j' : κ) (p p' : (Fin 2 → ℝ) × B) : (∃ g : G, g • Ψ j p = Ψ j' p') ↔
    j = j' ∧ ∃ n : Fin 2 → ℤ, p' = p + (fun i => (n i : ℝ), 0)

namespace IsTorusAtlas

variable {Ψ : κ → (Fin 2 → ℝ) × B → R} (h : IsTorusAtlas Ψ)
include h

theorem exists_smul_eq (j : κ) (i : Fin 2) (p : (Fin 2 → ℝ) × B) :
    ∃ g : G, g • Ψ j p = Ψ j (p + (Pi.single i 1, 0)) :=
  (h.smul_eq_iff j j p (p + (Pi.single i 1, 0))).2 ⟨rfl, Pi.single i 1, by
    congr 2
    funext k
    by_cases hk : k = i
    · subst hk
      simp
    · simp [hk]⟩

/-- Periodic functions of the coordinates are invariant functions on the piece. -/
theorem exists_eq_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : κ → ℝ × (Fin 2 → ℝ) × B → V} (hF : ∀ j, ContDiff ℝ ∞ (F j))
    (hper : ∀ j t i, Function.Periodic (fun p => F j (t, p)) (Pi.single i 1, 0)) :
    ∃ f : ℝ × R → V, ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, V) ∞ f ∧
      (∀ j t p, f (t, Ψ j p) = F j (t, p)) ∧ ∀ (g : G) t x, f (t, g • x) = f (t, x) := by
  choose j p hjp using h.exists_eq
  have h3 (g : G) (j') (p') (t) : F (j (g • Ψ j' p')) (t, p (g • Ψ j' p')) = F j' (t, p') := by
    obtain ⟨h4, n, h5⟩ := (h.smul_eq_iff j' (j (g • Ψ j' p')) p' (p (g • Ψ j' p'))).1
      ⟨g, (hjp _).symm⟩
    rw [h5, ← h4]
    exact periodic_int (hper j' t) n p'
  have h4 (j') (p') (t) : F (j (Ψ j' p')) (t, p (Ψ j' p')) = F j' (t, p') := by
    simpa only [one_smul] using h3 1 j' p' t
  refine ⟨fun z => F (j z.2) (z.1, p z.2), ?_, fun j' t p' => h4 j' p' t, fun g t x => ?_⟩
  · rintro ⟨t, x⟩
    obtain ⟨j', p', rfl⟩ := h.exists_eq x
    have hl := h.isLocalDiffeomorph j' p'
    have h5 : ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ × (Fin 2 → ℝ) × B) ∞
        (fun z : ℝ × R => (z.1, hl.localInverse z.2)) (t, Ψ j' p') :=
      contMDiffAt_fst.prodMk_space (ContMDiffAt.comp (f := Prod.snd) (t, Ψ j' p')
        hl.localInverse_contMDiffAt contMDiffAt_snd)
    refine ((hF j').contDiffAt.contMDiffAt.comp _ h5).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually hl.localInverse_eventuallyEq_right]
      with z hz
    have h6 := h4 j' (hl.localInverse z.2) z.1
    rwa [show Ψ j' (hl.localInverse z.2) = z.2 from hz] at h6
  · obtain ⟨j', p', rfl⟩ := h.exists_eq x
    exact (h3 g j' p' t).trans (h4 j' p' t).symm

/-- **Changes of the frame over tori.**  An invariant matrix of positive determinant is homotopic to
the rotation of a plane by an angle of given degrees over every torus. -/
theorem exists_path {M : R → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ i j, ContMDiff (𝓡 4) 𝓘(ℝ) ∞ fun x => M x i j) (hdet : ∀ x, 0 < (M x).det)
    (hG : ∀ (g : G) x, M (g • x) = M x) :
    ∃ (ε : κ → Fin 2 → ZMod 2) (γ : ℝ × R → Matrix (Fin 4) (Fin 4) ℝ),
      (∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ fun p => γ p i j) ∧ (∀ p, 0 < (γ p).det) ∧
      (∀ (g : G) t x, γ (t, g • x) = γ (t, x)) ∧
      (∀ j p, γ (0, Ψ j p) = planeTurn (torusAngle (ε j) p.1)) ∧ ∀ x, γ (1, x) = M x := by
  have h2 (j) := exists_planeTurn_path (M := fun p => M (Ψ j p))
    (fun i k => ((hM i k).comp (h.isLocalDiffeomorph j).contMDiff).contDiff)
    (fun p => hdet _) fun i p => by
      obtain ⟨g, hg⟩ := h.exists_smul_eq j i p
      simp only [← hg, hG]
  choose ε γ hγ hγ1 hγ2 hγ3 hγ4 using h2
  obtain ⟨f, hf, hf1, hf2⟩ := h.exists_eq_apply (V := Fin 4 → Fin 4 → ℝ)
    (F := fun j p => γ j p) (fun j => contDiff_pi.2 fun i => contDiff_pi.2 fun k => hγ j i k) hγ4
  refine ⟨ε, f, fun i k => contMDiff_pi_space.1 (contMDiff_pi_space.1 hf i) k, fun p => ?_, hf2,
    fun j p => (hf1 j 0 p).trans (hγ2 j p), fun x => ?_⟩
  · obtain ⟨j, p', h3⟩ := h.exists_eq p.2
    have h4 := hf1 j p.1 p'
    rw [h3] at h4
    exact (hγ1 j (p.1, p')).trans_eq (congrArg Matrix.det h4.symm)
  · obtain ⟨j, p, rfl⟩ := h.exists_eq x
    exact (hf1 j 1 p).trans (hγ3 j p)

/-- Invariant unit functions over tori are homotopic to one. -/
theorem exists_isUnitHomotopy {w : R → ℍ[ℝ]} (hw : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ w)
    (hw1 : ∀ x, ‖w x‖ = 1) (hG : ∀ (g : G) x, w (g • x) = w x) :
    ∃ H : ℝ × R → ℍ[ℝ], IsUnitHomotopy H w := by
  have h2 (j) := exists_unit_homotopy (A := Fin 2 → ℝ) (B := B) (by simp)
    (hw.comp (h.isLocalDiffeomorph j).contMDiff).contDiff fun p => hw1 _
  choose H hH hH1 hH2 hH3 hH4 using h2
  obtain ⟨f, hf, hf1, hf2⟩ := h.exists_eq_apply (F := H) hH fun j t i p => by
    have h3 := hH4 j (p.1 + Pi.single i 1) p.1 (fun b => by
      obtain ⟨g, hg⟩ := h.exists_smul_eq j i (p.1, b)
      have h4 := (congrArg w hg).symm.trans (hG g (Ψ j (p.1, b)))
      simpa using h4) t p.2
    simpa [Prod.add_def] using h3
  refine ⟨f, ⟨hf, fun p => ?_, hf2, fun x => ?_, fun x => ?_⟩⟩
  · obtain ⟨j, p', h3⟩ := h.exists_eq p.2
    have h4 := hf1 j p.1 p'
    rw [h3] at h4
    exact (congrArg norm h4).trans (hH1 j _)
  · obtain ⟨j, p, rfl⟩ := h.exists_eq x
    exact (hf1 j 0 p).trans (hH2 j p)
  · obtain ⟨j, p, rfl⟩ := h.exists_eq x
    exact (hf1 j 1 p).trans (hH3 j p)

end IsTorusAtlas

end FurtherProofs.PropertyP
