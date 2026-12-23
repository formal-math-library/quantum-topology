/-
Anticommuting signs make the odd differential square to zero.
-/
import Canon.Khovanov.Odd.SignAssignment

/-!
# The square of the odd differential

The square of the differential is a sum over pairs of consecutive edges.  Two such edges run
along one side of a square face, and the pair along the other side cancels them when the signed
faces anticommute.
-/

namespace KhovanovOdd

open Diagram OddKhovanov

variable {D : PD}

/-- Two edges that do not follow one another compose to zero. -/
theorem edgeHom_comp_of_ne {R : Type*} [CommRing R] (a : Arrows D) {e e' : OddKhovanov.Edge D}
    (h : e.target ≠ e'.source) : edgeHom R a e' ∘ₗ edgeHom R a e = 0 := by
  refine LinearMap.ext fun f => ?_
  have h0 : (edgeHom R a e f) e'.source = 0 :=
    Pi.single_eq_of_ne (Ne.symm h) (edgeMap R a e (f e.source))
  show LinearMap.single R (CircleExterior R D) e'.target
    (edgeMap R a e' ((edgeHom R a e f) e'.source)) = 0
  rw [h0, map_zero, map_zero]

/-- Two consecutive edges run along one of the two sides of a square face. -/
theorem exists_face_of_target_eq_source {e e' : OddKhovanov.Edge D} (h : e.target = e'.source) :
    ∃ f : Face D, (f.edge₁ = e ∧ f.edge₂ = e') ∨ (f.edge₃ = e ∧ f.edge₄ = e') := by
  obtain ⟨⟨s, c⟩, hs⟩ := e
  obtain ⟨⟨t, c'⟩, ht⟩ := e'
  obtain rfl : t = Function.update s c true := h.symm
  have hne : c ≠ c' := by
    rintro rfl
    simp at ht
  have hs' : s c' = false := by simpa [Function.update_of_ne hne.symm] using ht
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨⟨s, c, c', hlt, hs, hs'⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨⟨s, c', c, hlt, hs', hs⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- The other side of the face of two consecutive edges: it starts at the same state, changes the
two crossings in the other order and cancels the first side when the faces anticommute. -/
theorem exists_other_side {a : Arrows D} {ε : OddKhovanov.Edge D → ℤˣ} (h : IsAnticommuting a ε)
    {e e' : OddKhovanov.Edge D} (he : e.target = e'.source) :
    ∃ d d' : OddKhovanov.Edge D, d.target = d'.source ∧ d.source = e.source ∧
      d.1.2 = e'.1.2 ∧ d'.1.2 = e.1.2 ∧ e.1.2 ≠ e'.1.2 ∧
      ((ε e * ε e' : ℤˣ) : ℤ) • (edgeHom ℤ a e' ∘ₗ edgeHom ℤ a e) +
        ((ε d * ε d' : ℤˣ) : ℤ) • (edgeHom ℤ a d' ∘ₗ edgeHom ℤ a d) = 0 := by
  obtain ⟨f, hf | hf⟩ := exists_face_of_target_eq_source he
  · obtain ⟨rfl, rfl⟩ := hf
    exact ⟨f.edge₃, f.edge₄, rfl, rfl, rfl, rfl, f.fst_ne_snd, h f⟩
  · obtain ⟨rfl, rfl⟩ := hf
    exact ⟨f.edge₁, f.edge₂, rfl, rfl, rfl, rfl, f.fst_ne_snd.symm,
      (add_comm _ _).trans (h f)⟩

/-- **Anticommuting signs make the differential square to zero.** -/
theorem differential_comp_differential {a : Arrows D} {ε : OddKhovanov.Edge D → ℤˣ}
    (h : IsAnticommuting a ε) : differential ℤ a ε ∘ₗ differential ℤ a ε = 0 := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : OddKhovanov.Edge D × OddKhovanov.Edge D →
      ((∀ s, CircleExterior ℤ D s) →ₗ[ℤ] (∀ s, CircleExterior ℤ D s)),
      ∀ p, g p = ((ε p.1 * ε p.2 : ℤˣ) : ℤ) • (edgeHom ℤ a p.2 ∘ₗ edgeHom ℤ a p.1) :=
    ⟨_, fun _ => rfl⟩
  have hexp : differential ℤ a ε ∘ₗ differential ℤ a ε =
      ∑ p ∈ Finset.univ.filter (fun p : OddKhovanov.Edge D × OddKhovanov.Edge D =>
        p.1.target = p.2.source), g p := by
    rw [Finset.sum_filter_of_ne fun p _ hp => by
      by_contra hne
      exact hp (by rw [hg, edgeHom_comp_of_ne a hne, smul_zero])]
    rw [Fintype.sum_prod_type]
    refine LinearMap.ext fun f => ?_
    simp only [differential, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      map_sum, map_smul, hg, Units.val_mul, Int.cast_id, Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => smul_smul _ _ _
  rw [hexp]
  -- the other side of the face of a pair of consecutive edges
  choose d d' hd hsrc hfst hsnd hne hsum using fun (p : OddKhovanov.Edge D × OddKhovanov.Edge D)
    (hp : p ∈ Finset.univ.filter fun p : OddKhovanov.Edge D × OddKhovanov.Edge D =>
      p.1.target = p.2.source) => exists_other_side h (Finset.mem_filter.1 hp).2
  refine Finset.sum_involution (fun p hp => (d p hp, d' p hp)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [hg, hg]
    exact hsum p hp
  · intro p hp _ he
    refine hne p hp ?_
    rw [← hfst p hp, show d p hp = p.1 from congrArg Prod.fst he]
  · intro p hp
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hd p hp⟩
  · intro p hp
    have hp' : (d p hp, d' p hp) ∈ Finset.univ.filter
        fun p : OddKhovanov.Edge D × OddKhovanov.Edge D => p.1.target = p.2.source :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hd p hp⟩
    -- a pair of consecutive edges is fixed by its start and its two crossings
    have h1 : d _ hp' = p.1 :=
      Subtype.ext (Prod.ext ((hsrc _ hp').trans (hsrc p hp)) ((hfst _ hp').trans (hsnd p hp)))
    have h2 : d' _ hp' = p.2 := by
      refine Subtype.ext (Prod.ext ?_ ((hsnd _ hp').trans (hfst p hp)))
      show (d' _ hp').source = p.2.source
      rw [← hd _ hp', h1, (Finset.mem_filter.1 hp).2]
    exact Prod.ext h1 h2

end KhovanovOdd
