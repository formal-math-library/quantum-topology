/-
The death slab of a concordance, from the birth slab by turning the concordance upside down.
-/
import Canon.Lemmas.Knot.Concordance.UpsideDown
import Canon.Lemmas.Knot.Concordance.Birth
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.PlaneLift

/-!
# The death slab of a concordance

A slab of a slab map whose only critical point is a maximum of the height is a slab with a
minimum of the slab map turned upside down (`Knot.IsSlabMap.rescale_neg_one`).  The statement
about the death of a component of the level link is therefore the statement about the birth of a
component (`Knot.IsSlabMap.exists_birth`), read for the slab map turned upside down: the level
link of the upper level is chosen first, the birth statement gives a level link of the lower
level with one more component, and the uniqueness of level links compares it with the given
level link of the lower level.

## Main results

* `Diagram.PlaneDiagram.IsBirthIn.reindex`: a birth of plane diagrams after a renumbering of the
  components of the larger diagram.
* `Knot.IsSlabMap.exists_death`: in a slab whose only critical point is a maximum, a component
  of the level link dies.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- **Renumbering at a birth.**  If `D'` is `D` together with the new component `j₁`, and the
components of `D'` are renumbered by a permutation `τ`, then the renumbered diagram is a
renumbering of `D` together with the new component `τ⁻¹ j₁`. -/
theorem IsBirthIn.reindex {D : PlaneDiagram n} {D' : PlaneDiagram (n + 1)} {j₁ : Fin (n + 1)}
    {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (h : D.IsBirthIn D' j₁ x r)
    (τ : Equiv.Perm (Fin (n + 1))) :
    ∃ π : Equiv.Perm (Fin n), (∀ i, τ ((τ.symm j₁).succAbove i) = j₁.succAbove (π i)) ∧
      (D.reindex π).IsBirthIn (D'.reindex τ) (τ.symm j₁) x r := by
  have hne : ∀ i, τ ((τ.symm j₁).succAbove i) ≠ j₁ := fun i hi =>
    Fin.succAbove_ne (τ.symm j₁) i (τ.eq_symm_apply.2 hi)
  choose π hπ using fun i => Fin.exists_succAbove_eq (hne i)
  have hinj : Function.Injective π := fun i i' hii' => by
    have h1 : τ ((τ.symm j₁).succAbove i) = τ ((τ.symm j₁).succAbove i') := by
      rw [← hπ i, ← hπ i', hii']
    exact Fin.succAbove_right_injective (τ.injective h1)
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj), fun i => (hπ i).symm,
    fun i t => ?_, fun i t => ?_, fun t => ?_, fun i t => h4 (π i) t, fun s t hst => ?_⟩
  · show D' (τ ((τ.symm j₁).succAbove i)) t = D (π i) t
    rw [← hπ i]
    exact h1 (π i) t
  · show D'.IsOver (τ ((τ.symm j₁).succAbove i)) t ↔ D.IsOver (π i) t
    rw [← hπ i]
    exact h2 (π i) t
  · show D' (τ (τ.symm j₁)) t ∈ Metric.ball x r
    rw [Equiv.apply_symm_apply]
    exact h3 t
  · have hst' : D' (τ (τ.symm j₁)) s = D' (τ (τ.symm j₁)) t := hst
    rw [Equiv.apply_symm_apply] at hst'
    exact h5 s t hst'

end PlaneDiagram

end Diagram

namespace Knot

variable {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {S : Set ℝ}

/-- **The death slab.**  In a slab of a slab map, over heights at which it is an embedding,
whose only critical point, up to deck translations, is a maximum of the height, a level link of
the lower level has `n + 1` components, the upper level has a level link with `n` components,
and suitable plane diagrams of the two differ by the birth of the component `j₀` of the lower
one, read backwards; the surviving components are joined inside the slab to the components of
the upper level with the corresponding numbers, and the component `j₀` is joined to the
maximum. -/
theorem IsSlabMap.exists_death (hF : IsSlabMap F S) {a b : ℝ} (hS : Icc a b ⊆ S) {c : ℝ × ℝ}
    (hc : IsMaxAt (fun p => (F p).2) c) (hac : a < (F c).2) (hcb : (F c).2 < b)
    (huniq : ∀ p, fderiv ℝ (fun p => (F p).2) p = 0 → (F p).2 ∈ Icc a b → ∃ k : ℤ, p = c + deck k)
    {m : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {γ : Fin m → ℝ → ℝ × ℝ} (hL : IsLevelLink F a L γ) :
    ∃ (n : ℕ) (hm : m = n + 1) (j₀ : Fin (n + 1))
      (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (γ' : Fin n → ℝ → ℝ × ℝ) (D : Diagram.PlaneDiagram n) (D' : Diagram.PlaneDiagram (n + 1))
      (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      IsLevelLink F b L' γ' ∧ D'.IsDiagramOf (hm ▸ L) ∧ D.IsDiagramOf L' ∧
      D.IsBirthIn D' j₀ x r ∧
      (∀ j, SlabJoined (fun p => (F p).2) a b (γ (Fin.cast hm.symm (j₀.succAbove j)) 0)
        (γ' j 0)) ∧
      SlabJoined (fun p => (F p).2) a b c (γ (Fin.cast hm.symm j₀) 0) := by
  have hg : ContDiff ℝ ∞ fun p => (F p).2 := hF.isAnnulusHeight.contDiff
  have hgd : Differentiable ℝ fun p => (F p).2 := hg.differentiable (by simp)
  have hdeck : ∀ x (k : ℤ), (F (x + deck k)).2 = (F x).2 := fun x k => by
    rw [hF.apply_add_deck]
  have hab : a ≤ b := (hac.trans hcb).le
  -- the slab map upside down
  have hFs := hF.rescale_neg_one
  have hSs : Icc (1 - b) (1 - a) ⊆ (fun h => 1 - h) ⁻¹' S := fun h hh =>
    hS ⟨by linarith [hh.2], by linarith [hh.1]⟩
  have hsnd := snd_rescale_neg_one F
  have hcs : IsMinAt (fun p => (Annulus.rescale (-1) 1 (-1) 1 F p).2) (flipStrip c) := by
    rw [hsnd]
    exact hc.flipHeight hg
  have hval : (Annulus.rescale (-1) 1 (-1) 1 F (flipStrip c)).2 = 1 - (F c).2 := by
    rw [rescale_neg_one_apply, flipStrip_flipStrip]
  have huniqs : ∀ p, fderiv ℝ (fun p => (Annulus.rescale (-1) 1 (-1) 1 F p).2) p = 0 →
      (Annulus.rescale (-1) 1 (-1) 1 F p).2 ∈ Icc (1 - b) (1 - a) →
      ∃ k : ℤ, p = flipStrip c + deck k := by
    intro p hp hmem
    rw [hsnd, fderiv_flipHeight_eq_zero_iff hgd] at hp
    rw [rescale_neg_one_apply] at hmem
    obtain ⟨k, hk⟩ := huniq (flipStrip p) hp
      ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    exact ⟨k, by rw [← flipStrip_flipStrip p, hk, flipStrip_add_deck]⟩
  -- a level link of the upper level, seen from below
  obtain ⟨n, L₀, γ₀, hL₀⟩ := hFs.exists_isLevelLink (c := 1 - b)
      (hSs ⟨le_refl _, by linarith⟩) fun p hp h0 => by
    obtain ⟨k, rfl⟩ := huniqs p h0 (by rw [hp]; exact ⟨le_refl _, by linarith⟩)
    rw [hFs.apply_add_deck, hval] at hp
    linarith
  obtain ⟨L'', γ'', D, D', x, r, hL'', hD, hD', hbirth', hjoin, hjoinc⟩ :=
    hFs.exists_birth (a := 1 - b) (b := 1 - a) hSs hcs (by rw [hval]; linarith)
      (by rw [hval]; linarith) huniqs hL₀
  -- back to the concordance
  have hL₀' := IsLevelLink.of_rescale_neg_one hgd hL₀
  have hL''' := IsLevelLink.of_rescale_neg_one hgd hL''
  rw [sub_sub_cancel] at hL₀' hL'''
  obtain ⟨e, hiso, hlift⟩ := hL.exists_equiv_isotopic hF (hS ⟨le_refl a, hab⟩) hL'''
  obtain rfl : n + 1 = m := Fin.equiv_iff_eq.1 ⟨e⟩
  obtain ⟨π, hπ, hbirth''⟩ := hbirth'.reindex e.symm
  have hπ' : ∀ j, e (π j).castSucc = (e (Fin.last n)).succAbove j := fun j => by
    have h1 := hπ j
    rw [Equiv.symm_symm, Fin.succAbove_last] at h1
    rw [← h1, Equiv.apply_symm_apply]
  rw [Equiv.symm_symm] at hbirth''
  have hself : ∀ i (s t : ℝ), SlabJoined (fun p => (F p).2) a b (γ i s) (γ i t) :=
    hL.slabJoined ⟨le_refl a, hab⟩
  refine ⟨n, rfl, e (Fin.last n), L₀.reindex π, fun j s => flipStrip (γ₀ (π j) s),
    D.reindex π, D'.reindex e.symm, x, r, hL₀'.reindex π, ?_, hD.reindex π, hbirth'', fun j => ?_,
    ?_⟩
  · have h1 : (D'.reindex e.symm).IsDiagramOf ((L.reindex e).reindex e.symm) :=
      (hD'.of_isotopic hiso.symm).reindex e.symm
    have h2 : (L.reindex e).reindex e.symm = L := Link.ext fun i t => by simp
    rw [h2] at h1
    exact h1
  · have h1 := hjoin (π j)
    rw [hsnd] at h1
    have h2 := h1.of_flipHeight
    obtain ⟨s', k, hs'⟩ := hlift (π j).castSucc 0
    rw [hs', hπ'] at h2
    exact ((hself _ 0 s').add_deck_right k).trans hdeck (h2.symm hdeck)
  · rw [hsnd] at hjoinc
    have h2 := hjoinc.of_flipHeight
    obtain ⟨s', k, hs'⟩ := hlift (Fin.last n) 0
    rw [hs', flipStrip_flipStrip] at h2
    exact h2.trans hdeck (((hself _ 0 s').add_deck_right k).symm hdeck)

end Knot
