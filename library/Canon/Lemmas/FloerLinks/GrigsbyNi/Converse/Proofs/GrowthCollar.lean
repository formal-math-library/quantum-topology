/-
Euler bounds of sets grown by a collar.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.EulerBound
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerAttach

/-!
# Euler bounds of sets grown by a collar

A closed collar that slides into a closed set, fixing what it has in common with it, leaves the
Euler bound of the set unchanged: the slide keeps every closed and relatively open part.

## Main results

* `FloerLinks.GrigsbyNi.eulerBound_union_collar`
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace FloerLinks.GrigsbyNi

open Canon Manifold3.DoubleSum

variable {N : Type} [TopologicalSpace N]

/-- A set with a collar that slides into it has the Euler bound of the set. -/
theorem eulerBound_union_collar {A P : Set N} (hA : IsClosed A) (hP : IsClosed P)
    {H : ℝ × N → N} (hH : ContinuousOn H (Icc 0 1 ×ˢ P))
    (hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ P, H (s, p) ∈ P) (h0 : ∀ p ∈ P, H (0, p) = p)
    (h1 : ∀ p ∈ P, H (1, p) ∈ A)
    (hfix : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ P, p ∈ A → H (s, p) = p) {a : ℕ} (h : EulerBound A a) :
    EulerBound (A ∪ P) a := by
  rintro Z hZ ⟨W, hW, rfl⟩
  -- the slide keeps the part
  have hstay : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ P, p ∈ W → H (s, p) ∈ W := fun s hs p hp hpW => by
    have hsub : (fun t => H (t, p)) '' Icc 0 1 ⊆ A ∪ P := by
      rintro _ ⟨t, ht, rfl⟩
      exact Or.inr (hmem t ht p hp)
    have himg := isPreconnected_Icc.image (fun t => H (t, p))
      (hH.comp (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨ht, hp⟩)
    by_contra hn
    obtain ⟨z, hz, hzW, hzn⟩ := himg W ((A ∪ P) ∩ W)ᶜ hW hZ.isOpen_compl
      (fun z hz => (em (z ∈ W)).imp id fun hzn hzZ => hzn hzZ.2)
      ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, by simpa only [h0 p hp] using hpW⟩
      ⟨_, ⟨s, hs, rfl⟩, fun hzZ => hn hzZ.2⟩
    exact hzn ⟨hsub hz, hzW⟩
  set X := (A ∪ P) ∩ W
  have hAX : A ∩ W = A ∩ X := by
    ext x
    exact ⟨fun hx => ⟨hx.1, Or.inl hx.1, hx.2⟩, fun hx => ⟨hx.1, hx.2.2⟩⟩
  obtain ⟨χ, hχ, hle⟩ := h (A ∩ W) (hAX ▸ hA.inter hZ) ⟨W, hW, rfl⟩
  set A' : Set X := Subtype.val ⁻¹' A
  set P' : Set X := Subtype.val ⁻¹' P
  have hcont : Continuous fun q : I × P' => H ((q.1 : ℝ), ((q.2 : X) : N)) :=
    hH.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
      fun q => ⟨q.1.2, q.2.2⟩
  obtain ⟨e⟩ := exists_homotopyEquiv_of_part (hA.preimage continuous_subtype_val)
    (hP.preimage continuous_subtype_val) (eq_univ_of_forall fun x : X => x.2.1.imp id id)
    ⟨fun q : I × P' => (⟨⟨H ((q.1 : ℝ), ((q.2 : X) : N)),
      Or.inr (hmem _ q.1.2 _ q.2.2), hstay _ q.1.2 _ q.2.2 (q.2 : X).2.2⟩,
      hmem _ q.1.2 _ q.2.2⟩ : P'), (hcont.subtype_mk _).subtype_mk _⟩
    (fun x => Subtype.ext (Subtype.ext (h0 _ x.2))) (fun x => h1 _ x.2)
    fun s x hx => Subtype.ext (Subtype.ext (hfix _ s.2 _ x.2 hx))
  exact ⟨χ, (hχ.of_homeomorph ((Homeomorph.setCongr hAX).trans
    { toFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
      invFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ })
    ).of_homotopyEquiv e, hle⟩

end FloerLinks.GrigsbyNi

end
