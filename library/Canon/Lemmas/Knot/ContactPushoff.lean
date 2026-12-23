/-
The push-off of a transverse link along the standard section of the contact planes.
-/
import Canon.Knot.Transverse
import Canon.Lemmas.Knot.Transverse.PushoffLink

/-!
# The push-off of a transverse link along the contact planes

The section `∂_x + y ∂_z` of the standard contact planes is nowhere tangent to a transverse link,
so it frames the link.  For small `ε > 0` the link and its push-off by `ε` along this section form
a link, whose linking numbers between the two halves do not depend on `ε`: they are the linking
numbers of the link off the diagonal and the self-linking numbers of the components on it.

## Main definitions and results

* `Knot.Link.IsTransverse.contactFramed`: the link framed by the section of the contact planes.
* `Knot.Link.contactLinking`: the linking number of a component with a pushed-off component.
* `Knot.Link.IsTransverse.exists_contactLinking`: these numbers for small `ε`.
* `Knot.Link.isTransverseSelfLinkingNumber_iff`: the self-linking number is their sum.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The standard contact form in coordinates. -/
theorem standardContactForm_apply (p v : EuclideanSpace ℝ (Fin 3)) :
    standardContactForm p v = v 2 + p 0 * v 1 - p 1 * v 0 := by
  simp [standardContactForm]

/-- The section lies in the contact planes. -/
theorem standardContactForm_contactSection (p : EuclideanSpace ℝ (Fin 3)) :
    standardContactForm p (contactSection p) = 0 := by
  simp [standardContactForm_apply, contactSection]

/-- The section vanishes nowhere. -/
theorem contactSection_ne_zero (p : EuclideanSpace ℝ (Fin 3)) : contactSection p ≠ 0 := fun h => by
  simpa [contactSection] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h

/-- The section is smooth. -/
theorem contDiff_contactSection : ContDiff ℝ ∞ contactSection := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_piLp_apply (p := 2) (E := fun _ : Fin 3 => ℝ) (i := (1 : Fin 3))

namespace Link

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The section of the contact planes is nowhere tangent to a transverse link. -/
theorem IsTransverse.not_tangent (h : L.IsTransverse) (i : Fin n) (t c : ℝ) :
    contactSection (L i t) ≠ c • deriv (L i) t := by
  intro e
  have e' := congrArg (standardContactForm (L i t)) e
  rw [standardContactForm_contactSection, map_smul, smul_eq_mul, eq_comm, mul_eq_zero] at e'
  rcases e' with rfl | e'
  · exact contactSection_ne_zero _ (by rw [e, zero_smul])
  · exact (h i t).ne' e'

/-- A transverse link framed by the section of the contact planes. -/
def IsTransverse.contactFramed (h : L.IsTransverse) : FramedLink (EuclideanSpace ℝ (Fin 3)) n :=
  FramedLink.withFraming L (fun i t => contactSection (L i t))
    (fun i => contDiff_contactSection.comp (L.contDiff i))
    (fun i t => congrArg contactSection (L.periodic i t))
    h.not_tangent

/-- The linking number of the component `i` with the component `j` pushed off by `ε` along the
section of the contact planes. -/
def contactLinking (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (ε : ℝ) (i j : Fin n) : ℤ :=
  curveLinkingNumber (L i) fun t => L j t + ε • contactSection (L j t)

/-- In a link formed by a link and its push-off, the linking numbers between the halves are the
numbers `contactLinking`. -/
theorem linkingNumber_eq_contactLinking {ε : ℝ} {P : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + n)}
    (hP : ∀ i t, P (Fin.castAdd n i) t = L i t ∧
      P (Fin.natAdd n i) t = L i t + ε • contactSection (L i t)) (i j : Fin n) :
    P.linkingNumber (Fin.castAdd n i) (Fin.natAdd n j) = L.contactLinking ε i j := by
  have h1 : Fin.castAdd n i ≠ Fin.natAdd n j := by
    intro e
    have := congrArg Fin.val e
    simp at this
    omega
  rw [linkingNumber, if_neg h1, contactLinking]
  congr 1
  · exact funext fun t => (hP i t).1
  · exact funext fun t => (hP j t).2

/-- A transverse link and its small push-off along the contact planes form a link. -/
theorem IsTransverse.exists_pushoff (h : L.IsTransverse) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ P : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3))
        (n + n),
      ∀ i t, P (Fin.castAdd n i) t = L i t ∧
        P (Fin.natAdd n i) t = L i t + ε • contactSection (L i t) := by
  obtain ⟨ε₀, hε₀, h1⟩ := L.exists_pos_forall_pushoff_link
    (v := h.contactFramed.framing)
    (fun j => ⟨h.contactFramed.contDiff_framing j, h.contactFramed.periodic_framing j⟩)
    h.not_tangent
  exact ⟨ε₀, hε₀, fun ε hε hle => (h1 ε hε hle).imp fun _ hP => hP.1⟩

/-- For a transverse link and small `ε`, the linking numbers with the push-off are those of the
link off the diagonal, and constants on the diagonal. -/
theorem IsTransverse.exists_contactLinking (h : L.IsTransverse) :
    ∃ (k : Fin n → ℤ) (ε₀ : ℝ), 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i j,
      L.contactLinking ε i j = if i = j then k i else L.linkingNumber i j := by
  obtain ⟨k, ε₁, hε₁, h1⟩ := h.contactFramed.exists_int_forall_linkingIntegral_pushoff
  obtain ⟨ε₂, hε₂, h2⟩ := h.exists_pushoff
  refine ⟨k, min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hle i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    exact curveLinkingNumber_eq_of_linkingIntegral_eq
      (h1 ε hε (hle.trans (min_le_left _ _)) i).1
  rw [if_neg hij, linkingNumber, if_neg hij, contactLinking, curveLinkingNumber,
    curveLinkingNumber]
  congr 2
  have hc : ∀ i, ContDiff ℝ ∞ fun t => L i t := fun i => L.contDiff i
  have g1 : ContDiff ℝ 2 fun p : ℝ × ℝ => L i p.2 :=
    ((hc i).comp contDiff_snd).of_le ENat.LEInfty.out
  have g2 : ContDiff ℝ 2 fun p : ℝ × ℝ =>
      L j p.2 + (Real.smoothTransition p.1 * ε) • contactSection (L j p.2) :=
    (((hc j).comp contDiff_snd).add
      (((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).smul
        (contDiff_contactSection.comp ((hc j).comp contDiff_snd)))).of_le ENat.LEInfty.out
  have key := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => L i s)
    (g₂ := fun u t => L j t + (Real.smoothTransition u * ε) • contactSection (L j t)) g1 g2
    (fun _ => L.periodic i) (fun u t => by simp only [L.periodic j t])
    (fun u s t e => by
      rcases (Real.smoothTransition.nonneg u).lt_or_eq with hu | hu
      · have hw : 0 < Real.smoothTransition u * ε := mul_pos hu hε
        obtain ⟨P, hP⟩ := h2 _ hw ((mul_le_of_le_one_left hε.le
          (Real.smoothTransition.le_one u)).trans (hle.trans (min_le_right _ _)))
        rw [← (hP i s).1, ← (hP j t).2] at e
        have := congrArg Fin.val (P.injective e).1
        simp at this
        omega
      · rw [← hu, zero_mul, zero_smul, add_zero] at e
        exact hij (L.injective e).1) 1 0
  simpa using key

/-- The self-linking number of a transverse link is the sum of its linking numbers with the
push-off for small `ε`. -/
theorem isTransverseSelfLinkingNumber_iff (h : L.IsTransverse) {z : ℤ} :
    L.IsTransverseSelfLinkingNumber z ↔ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∑ i, ∑ j, L.contactLinking ε i j = z := by
  constructor
  · rintro ⟨-, ε₀, hε₀, hz⟩
    refine ⟨ε₀, hε₀, fun ε hε hle => ?_⟩
    obtain ⟨P, hP, rfl⟩ := hz ε hε hle
    simp only [linkingNumber_eq_contactLinking hP]
  · rintro ⟨ε₀, hε₀, hz⟩
    obtain ⟨ε₁, hε₁, h1⟩ := h.exists_pushoff
    refine ⟨h, min ε₀ ε₁, lt_min hε₀ hε₁, fun ε hε hle => ?_⟩
    obtain ⟨P, hP⟩ := h1 ε hε (hle.trans (min_le_right _ _))
    refine ⟨P, hP, ?_⟩
    simp only [linkingNumber_eq_contactLinking hP]
    exact hz ε hε (hle.trans (min_le_left _ _))

/-- A transverse link has at most one self-linking number. -/
theorem IsTransverseSelfLinkingNumber.unique {z z' : ℤ}
    (h : L.IsTransverseSelfLinkingNumber z) (h' : L.IsTransverseSelfLinkingNumber z') : z = z' := by
  obtain ⟨ε₀, hε₀, hz⟩ := (isTransverseSelfLinkingNumber_iff h.1).1 h
  obtain ⟨ε₁, hε₁, hz'⟩ := (isTransverseSelfLinkingNumber_iff h.1).1 h'
  rw [← hz _ (lt_min hε₀ hε₁) (min_le_left _ _), hz' _ (lt_min hε₀ hε₁) (min_le_right _ _)]

end Link

end Knot
