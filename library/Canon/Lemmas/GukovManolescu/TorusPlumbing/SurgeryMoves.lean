import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Lemmas.Manifold3.SolidTorusGluing
import Canon.Manifold3.SurgeryMap

/-!
# Elementary changes of the data of a surgery map

* `Manifold3.IsSurgeryMap.neg_coefficient`: a coefficient may be given by the opposite pair.
* `Manifold3.IsSurgeryMap.twist`: the coefficients along a twisted tube.
* `Manifold3.IsSurgeryMap.of_equiv`: the components may be numbered in another way.

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {n : ℕ} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M} {p q : Fin n → ℤ} {g : Y → M}

/-- The pairs `(p, q)` and `(-p, -q)` give the same surgery: the new solid torus is turned over. -/
theorem IsSurgeryMap.neg_coefficient (hg : IsSurgeryMap oY T p q oM g) (j : Fin n) :
    IsSurgeryMap oY T (Function.update p j (-p j)) (Function.update q j (-q j)) oM g := by
  obtain ⟨hT2, hT, h, r, s, he, hgs, hU, hhs, hho, hcov, hdet, hglue, hinj, hcore⟩ := hg
  set A := angleChange (-1) 0 0 (-1)
  have hA : ∀ x : ℝ × ℂ, A x = (-x.1, starRingEnd ℂ x.2) := angleChange_neg_one_neg_one
  set h' : Fin n → ℝ × ℂ → M := Function.update h j (h j ∘ A)
  have hh : ∀ a, (a = j ∧ h' a = h a ∘ A) ∨ (a ≠ j ∧ h' a = h a) := fun a => by
    rcases eq_or_ne a j with rfl | ha
    · exact Or.inl ⟨rfl, Function.update_self _ _ _⟩
    · exact Or.inr ⟨ha, Function.update_of_ne ha _ _⟩
  refine ⟨hT2, hT, h', Function.update r j (-r j), Function.update s j (-s j), he, hgs, hU,
    fun a => ?_, fun a => ?_, ?_, fun a => ?_, fun a => ?_, fun a b t t' w w' e => ?_,
    fun a t => ?_⟩
  · rcases hh a with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    exacts [(hhs a).comp A.contMDiff, hhs a]
  · rcases hh a with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · exact fun x => (hho a _).comp (preservesAt_angleChange (by norm_num) x)
        ((hhs a).mdifferentiableAt (by simp)) A.differentiableAt.mdifferentiableAt
    · exact hho a
  · rw [← hcov]
    refine congrArg _ (Set.iUnion_congr fun a => ?_)
    rcases hh a with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    exact Function.Surjective.range_comp
      (fun x => ⟨A x, angleChange_neg_one_neg_one_involutive x⟩) _
  · rcases eq_or_ne a j with rfl | ha
    · simp only [Function.update_self]
      linear_combination hdet a
    · simp only [Function.update_of_ne ha]
      exact hdet a
  · intro y t u θ hy
    rcases hh a with ⟨rfl, e⟩ | ⟨ha, e⟩ <;> rw [e]
    · simp only [Function.update_self] at hy
      have hc : starRingEnd ℂ (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
          Complex.exp ((u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_conj]
        simp
      rw [Function.comp_apply, hA, hc]
      refine hglue a y (-t) u (-θ) (hy.trans ?_)
      push_cast
      refine congrArg (T a) (Prod.ext (by ring) (congrArg Complex.exp (by ring)))
    · simp only [Function.update_of_ne ha] at hy
      exact hglue a y t u θ hy
  · rcases hh a with ⟨ha, ea⟩ | ⟨ha, ea⟩ <;> rcases hh b with ⟨hb, eb⟩ | ⟨hb, eb⟩ <;>
      simp only [ea, eb, Function.comp_apply, hA] at e
    · obtain ⟨h1, h2, m, hm⟩ := hinj _ _ _ _ _ _ e
      exact ⟨h1, (starRingEnd ℂ).injective h2, -m, by push_cast; linarith⟩
    · exact absurd ((hinj _ _ _ _ _ _ e).1 ▸ ha) hb
    · exact absurd ((hinj _ _ _ _ _ _ e).1 ▸ hb) ha
    · exact hinj _ _ _ _ _ _ e
  · rcases hh a with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · rw [Function.comp_apply, hA, map_zero]
      exact hcore a (-t)
    · exact hcore a t

/-- The coefficient `p / q` along a tube is `(p - κ q) / q` along the tube twisted `κ` times. -/
theorem IsSurgeryMap.twist (hg : IsSurgeryMap oY T p q oM g) (κ : Fin n → ℤ) :
    IsSurgeryMap oY (T.twist κ) (fun i => p i - κ i * q i) q oM g := by
  obtain ⟨hT2, hT, h, r, s, he, hgs, hU, hhs, hho, hcov, hdet, hglue, hinj, hcore⟩ := hg
  refine ⟨hT2, fun i => (Knot.Tube.twist_preserves_iff κ).2 (hT i), h,
    fun i => r i - κ i * s i, s, he, hgs, hU, hhs, hho, hcov, fun i => by linear_combination hdet i,
    ?_, hinj, hcore⟩
  refine (SurgeryData.glue_twist_iff T κ _ q _ s (e := fun y => g y) (h := h)).2 ?_
  simpa [sub_add_cancel] using hglue

/-- Numbering the components in another way. -/
theorem IsSurgeryMap.of_equiv (hg : IsSurgeryMap oY T p q oM g) {m : ℕ}
    {L' : Knot.Link (𝓡 3) Y m} (T' : Knot.Tube L') (π : Fin m ≃ Fin n)
    (hT' : ∀ i x, T' i x = T (π i) x) :
    IsSurgeryMap oY T' (p ∘ π) (q ∘ π) oM g := by
  obtain ⟨hT2, hT, h, r, s, hh⟩ := hg
  have hU : L'.complement = L.complement := by
    ext x
    change x ∈ L'.complement ↔ x ∈ L.complement
    simp only [Knot.Link.mem_complement, ← T'.core, ← T.core, hT']
    exact ⟨fun hx i t => by simpa using hx (π.symm i) t, fun hx i => hx (π i)⟩
  refine ⟨hT2, fun i => ?_, h ∘ π, r ∘ π, s ∘ π, ?_⟩
  · rw [show (T' i : ℝ × ℂ → Y) = T (π i) from funext (hT' i)]
    exact hT (π i)
  obtain ⟨he, hgs, hor, hhs, hho, hcov, hdet, hglue, hinj, hcore⟩ := hh
  have key : ∀ U V : TopologicalSpace.Opens Y, U = V →
      Topology.IsOpenEmbedding (fun y : V => g y) → ContMDiff (𝓡 3) (𝓡 3) ∞ (fun y : V => g y) →
      (∃ oV : Manifold.Orientation (𝓡 3) V,
        oV.Preserves oY Subtype.val ∧ oV.Preserves oM (fun y : V => g y)) →
      Topology.IsOpenEmbedding (fun y : U => g y) ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ (fun y : U => g y) ∧
        (∃ oV : Manifold.Orientation (𝓡 3) U,
          oV.Preserves oY Subtype.val ∧ oV.Preserves oM (fun y : U => g y)) ∧
        Set.range (fun y : U => g y) = Set.range (fun y : V => g y) := by
    rintro U V rfl h1 h2 h3
    exact ⟨h1, h2, h3, rfl⟩
  obtain ⟨he', hgs', hor', hrg⟩ := key _ _ hU he hgs hor
  refine ⟨he', hgs', hor', fun i => hhs _, fun i => hho _, ?_, fun i => hdet _,
    fun i y t u θ hy => hglue (π i) ⟨y, hU ▸ y.2⟩ t u θ (hy.trans (hT' i _)),
    fun i l t t' w w' e => ?_, fun i t => hrg ▸ hcore _ t⟩
  · rw [← hcov, hrg]
    exact congrArg _ (π.surjective.iUnion_comp fun a => Set.range (h a))
  · obtain ⟨h1, h2⟩ := hinj _ _ _ _ _ _ e
    exact ⟨π.injective h1, h2⟩

end Manifold3

end
