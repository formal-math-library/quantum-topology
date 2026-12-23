/-
Numbers of solutions outside a neck over the region of a ground.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Grading
import Canon.Lemmas.FurtherProofs.SingularCube.Tubes.LargeGround
import Canon.Lemmas.FurtherProofs.SkeinTriangle.NeckProduct

/-!
# Necks over the region of a ground

All links on a ground are the same over its region.  So a neck over the region lies in the cylinders
over all of them.

## Main definition

* `FurtherProofs.Orbifold.Ground.LinkSlice.IsOuterCount`: the numbers of solutions outside.

## Main results

* `FurtherProofs.Orbifold.Ground.LinkSlice.exists_isOuterCount`: they exist.
* `FurtherProofs.Orbifold.Ground.LinkSlice.IsOuterCount.exists_degree`: the degrees of their maps.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold.Ground.LinkSlice

open SkeinTriangle

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {G : Ground Y} {J : FloerSlice}

/-- The numbers `b` count the solutions outside a neck over the region, in the cylinder over the
link `K`.  The neck `c` is given in the cylinder over the link `K₀`. -/
def IsOuterCount (K₀ K : G.LinkSlice FloerSlice)
    (c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × K₀.slice.Space))
    (n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (f : ℝ × K₀.slice.Space → ℝ) (β : ℝ)
    (b : Entries (Sum.elim (fun _ : Unit => K.slice) fun _ : Unit => J)
      (Sum.elim (fun _ : Unit => K.slice) noSlice)) : Prop :=
  ∃ (R : Bordism (Sum.elim (fun _ : Unit => K.slice) fun _ : Unit => J)
      (Sum.elim (fun _ : Unit => K.slice) noSlice)) (r : Unit ⊕ Unit → ℕ) (r' : Unit ⊕ Empty → ℕ),
    R.IsOuter (c.trans ((OpenPartialHomeomorph.refl ℝ).prod (K₀.toSlice K))) n
      (copyLevel (K₀.toSlice K) f) β ∧ R.IsCount r r' b

variable {K₀ K : G.LinkSlice FloerSlice}
  {c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × K₀.slice.Space)}
  {n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {f : ℝ × K₀.slice.Space → ℝ} {β δ : ℝ}

/-- **The numbers of solutions** outside a neck exist. -/
theorem exists_isOuterCount (h : IsInnerNeck K₀.slice J c n f β δ) {A : Set K₀.slice.Space}
    (hA : IsCompact A) (hAG : A ⊆ K₀.point ⁻¹' G.region) (hf : ∀ t, ∀ z ∉ A, 1 ≤ f (t, z))
    (K : G.LinkSlice FloerSlice) : ∃ b, K₀.IsOuterCount K c n f β b := by
  obtain ⟨-, -, R, -, -, -, -, -, -, -, -, -, hR⟩ :=
    (h.copy hA (K₀.isCopy K hAG) hf).exists_isComposite
  obtain ⟨r, hr⟩ := Countable.exists_injective_nat (Unit ⊕ Unit)
  obtain ⟨r', hr'⟩ := Countable.exists_injective_nat (Unit ⊕ Empty)
  obtain ⟨b, hb⟩ := R.exists_isCount hr hr'
  exact ⟨b, R, r, r', hR, hb⟩

/-- **The maps of a neck have degrees**, which depend on the degrees of the generators of the
neck. -/
theorem IsOuterCount.exists_degree {b} (hb : K₀.IsOuterCount K c n f β b) (hJ : J.IsEven)
    {d : K.slice.Generator → ZMod 4} (hd : K.slice.datum.IsIndexDegree d)
    {d' : J.Generator → ZMod 4} (hd' : J.datum.IsIndexDegree d') :
    ∃ k, ∀ θ i, ∀ x ∈ K.slice.part d i,
      FloerSlice.homologyMap (outsideMatrix b θ) x ∈ K.slice.part d (i + (d' θ + k)) := by
  obtain ⟨R, r, r', -, hb⟩ := hb
  obtain ⟨k, hk⟩ := hb.exists_indexDegree (δ := Sum.rec (fun _ => d) fun _ => d')
    (δ' := Sum.rec (fun _ => d) isEmptyElim) (Sum.rec (fun _ => hd) fun _ => hd')
    (Sum.rec (fun _ => hd) isEmptyElim)
  refine ⟨k, fun θ i x hx => FloerSlice.homologyMap_mem_part
    (differential_mul_outsideMatrix hJ hb θ) (fun s t hst => ?_) hx⟩
  have h1 := hk _ _ hst
  simpa [add_assoc] using h1

end FurtherProofs.Orbifold.Ground.LinkSlice
