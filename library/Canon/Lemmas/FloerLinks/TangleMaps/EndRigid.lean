/-
Rigidity of one tangle with itself, and moves outside the disc.
-/
import Canon.Lemmas.FloerLinks.TangleMaps.Carried
import Canon.Lemmas.FoamCategories.Lasagna.RenumberMap

/-!
# Rigidity of a tangle with itself

A diagram is rigid with itself over a disc when tangle maps from it to itself whose root values
are one power of the value of a sphere are homotopic.  An equivalence past which the tangle maps
of the disc go carries this.  A tangle map in another disc is one such equivalence by the
interchange of pieces in disjoint discs, the crossings being renumbered so that those of either
disc come last.

## Main definitions

* `FloerLinks.TangleMaps.HasInterchange`: maps in disjoint discs pass each other.

## Main results

* `FloerLinks.TangleMaps.IsRigidAt.of_interchange`: **rigidity of a diagram with itself is
  carried by an equivalence in a disjoint disc.**
-/

noncomputable section

open CategoryTheory GlFoam FoamCat

namespace FloerLinks.TangleMaps

open FoamKom

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' E E' : DrawnDiagram} {d : ℤ} {U W : Set (ℝ × ℝ)} {m m' n : ℕ} {p : ℤ}

/-- The maps of two disjoint discs pass each other: a tangle map of `U` at the far side of a
tangle map of `W` comes back as one at the near side, the crossings in `U` renumbered last at
both. -/
def HasInterchange (N : ℕ) : Prop :=
  ∀ {E E' : DrawnDiagram} {U W : Set (ℝ × ℝ)} {m m' n : ℕ} (σ : Equiv.Perm (Fin E.numCrossings))
    (σ' : Equiv.Perm (Fin E'.numCrossings)), Disjoint U W →
    AgreeOutside (renumber E σ) (renumber E σ) U m →
    AgreeOutside (renumber E' σ') (renumber E' σ') U m' →
    SameInside (renumber E σ) (renumber E' σ') U m m' →
    ∀ {u : GradedChainMap N E (renumber E σ) 0} {v : GradedChainMap N (renumber E σ) E 0}
      {u' : GradedChainMap N E' (renumber E' σ') 0},
      IsTracingMap (D := E) (D' := renumber E σ) PlaneIsotopy.refl σ u →
      IsTracingMap (D := E') (D' := renumber E' σ') PlaneIsotopy.refl σ' u' →
      u.IsHomotopyInverse v →
      ∀ {g : GradedChainMap N E E' 0}, IsTangleMap W n g →
        ∀ {d : ℤ} (f' : GradedChainMap N (renumber E' σ') (renumber E' σ') d),
          IsTangleMap U m' f' →
          ∃ f : GradedChainMap N (renumber E σ) (renumber E σ) d, IsTangleMap U m f ∧
            FoamKom.IsHomotopic (compose f (compose (compose v g) u'))
              (compose (compose (compose v g) u') f')

/-- A map homotopic to a balanced one of a degree written in another way is balanced. -/
theorem IsRootBalanced.of_isHomotopic_of_eq {d' : ℤ} {f : GradedChainMap N D D' d}
    {g : GradedChainMap N D D' d'} (h : FoamKom.IsHomotopic f g) (hg : IsRootBalanced p g) :
    IsRootBalanced p f := by
  obtain rfl := h.1
  exact hg.of_isHomotopic h

/-- Chain maps whose classes are inverse are inverse up to homotopy. -/
theorem isHomotopyInverse_of_homMk {f : GradedChainMap N D D' 0} {g : GradedChainMap N D' D 0}
    (h₁ : homMk (X := ⟨D⟩) (Y := ⟨D'⟩) f ≫ homMk g = 𝟙 _)
    (h₂ : homMk (X := ⟨D'⟩) (Y := ⟨D⟩) g ≫ homMk f = 𝟙 _) : f.IsHomotopyInverse g := by
  rw [← homMk_compose, ← homMk_identity, eq_comm, homMk_eq_iff] at h₁ h₂
  obtain ⟨-, h, h0, hs, he⟩ := h₁
  obtain ⟨-, h', h0', hs', he'⟩ := h₂
  exact ⟨⟨h, h0, fun i i' j x hx => by simpa using hs i i' j x hx, he⟩,
    ⟨h', h0', fun i i' j x hx => by simpa using hs' i i' j x hx, he'⟩⟩

/-- A chain map whose class is inverse to that of one of degree zero gives a homotopy inverse. -/
theorem exists_isHomotopyInverse_of_homMk (f : GradedChainMap N D D' 0) {d' : ℤ}
    (g : GradedChainMap N D' D d') (h₁ : homMk (X := ⟨D⟩) (Y := ⟨D'⟩) f ≫ homMk g = 𝟙 _)
    (h₂ : homMk (X := ⟨D'⟩) (Y := ⟨D⟩) g ≫ homMk f = 𝟙 _) :
    ∃ g₀ : GradedChainMap N D' D 0, f.IsHomotopyInverse g₀ := by
  have hd : d' = 0 := by
    have := h₁
    rw [← homMk_compose, ← homMk_identity, homMk_eq_iff] at this
    have := this.1
    omega
  subst hd
  exact ⟨g, isHomotopyInverse_of_homMk h₁ h₂⟩

/-- **An equivalence in a disjoint disc carries rigidity of a tangle with itself.** -/
theorem IsRigidAt.of_interchange (hI : HasInterchange N) (hE : E.IsUncoloured)
    (hE' : E'.IsUncoloured) {σ : Equiv.Perm (Fin E.numCrossings)}
    {σ' : Equiv.Perm (Fin E'.numCrossings)} (hdisj : Disjoint U W)
    (hA : AgreeOutside (renumber E σ) (renumber E σ) U m)
    (hA' : AgreeOutside (renumber E' σ') (renumber E' σ') U m')
    (hs : SameInside (renumber E σ) (renumber E' σ') U m m')
    {u : GradedChainMap N E (renumber E σ) 0} {v : GradedChainMap N (renumber E σ) E 0}
    {u' : GradedChainMap N E' (renumber E' σ') 0} {v' : GradedChainMap N (renumber E' σ') E' 0}
    (hu : IsTracingMap (D := E) (D' := renumber E σ) PlaneIsotopy.refl σ u)
    (hu' : IsTracingMap (D := E') (D' := renumber E' σ') PlaneIsotopy.refl σ' u')
    (huv : u.IsHomotopyInverse v) (huv' : u'.IsHomotopyInverse v') {g : GradedChainMap N E E' 0}
    {gi : GradedChainMap N E' E 0} (hg : IsTangleMap W n g) (hgi : g.IsHomotopyInverse gi)
    {q q' r : ℤ} (hub : IsRootBalanced q u) (hub' : IsRootBalanced q' u')
    (hgb : IsRootBalanced r g)
    (h : IsRigidAt N (renumber E σ) (renumber E σ) U m d) :
    IsRigidAt N (renumber E' σ') (renumber E' σ') U m' d := by
  have hD := uncoloured_renumber σ hE
  have hD' := uncoloured_renumber σ' hE'
  have hG : (compose (compose v g) u').IsHomotopyInverse (compose (compose v' gi) u) := by
    obtain ⟨a₁, a₂⟩ := homMk_comp_of_isHomotopyInverse (X := ⟨E⟩) (Y := ⟨renumber E σ⟩) huv
    obtain ⟨b₁, b₂⟩ := homMk_comp_of_isHomotopyInverse (X := ⟨E⟩) (Y := ⟨E'⟩) hgi
    obtain ⟨c₁, c₂⟩ := homMk_comp_of_isHomotopyInverse (X := ⟨E'⟩) (Y := ⟨renumber E' σ'⟩) huv'
    refine isHomotopyInverse_of_homMk ?_ ?_
    · rw [homMk_compose (X := ⟨renumber E σ⟩) (Y := ⟨E'⟩) (Z := ⟨renumber E' σ'⟩),
        homMk_compose (X := ⟨renumber E σ⟩) (Y := ⟨E⟩) (Z := ⟨E'⟩),
        homMk_compose (X := ⟨renumber E' σ'⟩) (Y := ⟨E⟩) (Z := ⟨renumber E σ⟩),
        homMk_compose (X := ⟨renumber E' σ'⟩) (Y := ⟨E'⟩) (Z := ⟨E⟩)]
      simp only [Category.assoc, reassoc_of% c₁, reassoc_of% b₁, a₂]
    · rw [homMk_compose (X := ⟨renumber E σ⟩) (Y := ⟨E'⟩) (Z := ⟨renumber E' σ'⟩),
        homMk_compose (X := ⟨renumber E σ⟩) (Y := ⟨E⟩) (Z := ⟨E'⟩),
        homMk_compose (X := ⟨renumber E' σ'⟩) (Y := ⟨E⟩) (Z := ⟨renumber E σ⟩),
        homMk_compose (X := ⟨renumber E' σ'⟩) (Y := ⟨E'⟩) (Z := ⟨E⟩)]
      simp only [Category.assoc, reassoc_of% a₁, reassoc_of% b₂, c₂]
  have hGb := ((hub.inverse huv).compose hE hgb).compose hE' hub'
  exact (Carries.of_natural hG.symm hG.symm hGb (hGb.inverse hG) fun f' hf' =>
    hI σ σ' hdisj hA hA' hs hu hu' huv hg f' hf').isRigidAt hD' hD' hD h

end FloerLinks.TangleMaps

end
