/-
Schubert's normal form determines the oriented link.
-/
import Canon.Lemmas.Knot.PillowLink.Position
import Canon.Lemmas.Knot.LinkAmbientOrient

/-!
# Schubert's normal form determines the oriented link

Two links which homeomorphisms carry onto the same arcs differ by a homeomorphism up to the
directions of their components.  Every component runs through a bridge, and both bridges are run
through forward; so the directions agree.

## Main results

* `Knot.PillowLink.exists_flip_of_image_carrier`: a homeomorphism matches the components of two
  links up to their directions.
* `Knot.PillowLink.InPosition.equivalent_of_arcs`: two links in the position of Schubert's normal
  form for the same numbers are equivalent as oriented links.
* `Knot.PillowLink.InPosition.eq_gcd`: such a link has `gcd(2, p)` components.
-/

open Real Set Metric Function
open scoped Manifold

noncomputable section

namespace Knot.PillowLink

variable {n n' : ℕ} {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {β : ℝ → ℝ → EuclideanSpace ℝ (Fin 4)}
  {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}

/-- A continuous function on an interval that is strictly increasing takes a value that is not a
multiple of `2π`. -/
theorem exists_ne_int_mul_two_pi {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (h : f 0 < f 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∀ k : ℤ, f t ≠ k * (2 * π) := by
  by_contra! hcon
  obtain ⟨k, hk⟩ := hcon 0 (by simp)
  set y := min (f 1) (k * (2 * π) + π) with hy
  have hpi := pi_pos
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one hf
    (show y ∈ Icc (f 0) (f 1) from ⟨le_min h.le (by linarith), min_le_left _ _⟩)
  obtain ⟨l, hl⟩ := hcon t ht
  have h1 : (k : ℝ) * (2 * π) < l * (2 * π) := by
    rw [← hl, e, hy]
    exact lt_min (by linarith) (by linarith)
  have h2 : (l : ℝ) * (2 * π) ≤ k * (2 * π) + π := by
    rw [← hl, e]
    exact min_le_right _ _
  have h3 : (k : ℝ) < l := lt_of_mul_lt_mul_right h1 (by linarith)
  have h4 : (k : ℤ) + 1 ≤ l := by exact_mod_cast h3
  have h5 : (k : ℝ) + 1 ≤ l := by exact_mod_cast h4
  nlinarith

/-- A homeomorphism of the sphere that carries one link onto another matches their components, up to
changes of the parameters and of some of the directions. -/
theorem exists_flip_of_image_carrier
    (f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hf : f '' K.carrier = K'.carrier) :
    ∃ (σ : Fin n ≃ Fin n') (ε : Fin n → Bool) (θ : Fin n → ℝ ≃o ℝ),
      (∀ i t, θ i (t + 2 * π) = θ i t + 2 * π) ∧
        ∀ i t, f (K i t) = K' (σ i) (Link.flip (ε i) (θ i t)) := by
  have hc : ∀ {n : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) i,
      Continuous (L i) := fun L i => (L.contMDiff i).continuous
  have hrange : ∀ {n : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) i,
      IsConnected (range (L i)) ∧ IsClosed (range (L i)) := fun L i =>
    ⟨isConnected_range (hc L i), by
      rw [← (L.periodic i).image_Icc two_pi_pos 0]
      exact (isCompact_Icc.image (hc L i)).isClosed⟩
  have hdisj : ∀ {n : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      Pairwise (onFun Disjoint fun i => range (L i)) := fun L i j hij =>
    disjoint_left.2 fun x ⟨s, hs⟩ ⟨t, ht⟩ => hij (L.injective (hs.trans ht.symm)).1
  obtain ⟨σ, hσ⟩ := exists_equiv_image_eq_of_image_iUnion (fun i => (hrange K i).1)
    (fun i => (hrange K i).2) (hdisj K) (fun i => (hrange K' i).1) (fun i => (hrange K' i).2)
    (hdisj K') f hf
  choose ε θ hθ h using fun i => Circle.exists_orderIso_flip_of_range_eq
    (f.continuous.comp (hc K i)) (hc K' (σ i)) (fun t => congrArg f (K.periodic i t))
    (K'.periodic (σ i)) (fun s t hst => (K.injective (f.injective hst)).2)
    (fun s t hst => (K'.injective hst).2) (by rw [← hσ i]; exact range_comp _ _)
  exact ⟨σ, ε, θ, hθ, h⟩

/-- Two links in the same position are equivalent if every component of the second begins at the
beginning of an arc. -/
theorem InPosition.equivalent (hK : InPosition A β K)
    {g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hg' : PreservesSphereOrientation g') (hA' : g' '' K'.carrier = A)
    (hβ' : ∀ b ∈ ({0, 1} : Set ℝ), ∃ (i : Fin n') (θ : ℝ ≃o ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      (g' (K' i (θ t))).1 = β b t)
    (hmeet : ∀ i, ∃ b ∈ ({0, 1} : Set ℝ), (g' (K' i 0)).1 = β b 0) :
    OrientedLinkEquivalent K K' := by
  obtain ⟨g, hg, hA, hβ⟩ := hK
  have hg's : PreservesSphereOrientation g'.symm :=
    Sphere.IsOrientationPreserving.symm (f := (Homeomorph.Set.univ _).trans
      (g'.trans (Homeomorph.Set.univ _).symm)) isOpen_univ isOpen_univ hg'
  obtain ⟨σ, ε, θ, hθ, h⟩ := exists_flip_of_image_carrier (K := K) (K' := K') (g.trans g'.symm) (by
    rw [show ⇑(g.trans g'.symm) = g'.symm ∘ g from rfl, image_comp, hA, ← hA', ← image_comp,
      g'.symm_comp_self, image_id])
  have key : ∀ i, ε i = false := fun i => by
    by_contra hε
    rw [Bool.not_eq_false] at hε
    -- both links run forward through the arc at which the component begins
    obtain ⟨b, hb, hb0⟩ := hmeet (σ i)
    obtain ⟨j, φ, hφ⟩ := hβ b hb
    obtain ⟨j', φ', hφ'⟩ := hβ' b hb
    obtain rfl : σ i = j' := (K'.injective (g'.injective (Subtype.ext
      (hb0.trans (hφ' 0 (by simp)).symm)))).1
    have hboth : ∀ t ∈ Icc (0 : ℝ) 1, g'.symm (g (K j (φ t))) = K' (σ i) (φ' t) := fun t ht => by
      rw [g'.symm_apply_eq]
      exact Subtype.ext ((hφ t ht).trans (hφ' t ht).symm)
    obtain rfl : j = i :=
      σ.injective (K'.injective ((h j (φ 0)).symm.trans (hboth 0 (by simp)))).1
    obtain ⟨t, ht, hne⟩ := exists_ne_int_mul_two_pi (f := fun t => θ j (φ t) + φ' t)
      (((θ j).continuous.comp φ.continuous).add φ'.continuous).continuousOn
      (add_lt_add ((θ j).strictMono (φ.strictMono one_pos)) (φ'.strictMono one_pos))
    obtain ⟨k, hk⟩ := (K'.injective ((h j (φ t)).symm.trans (hboth t ht))).2
    refine hne (-k) ?_
    simp only [hε, Link.flip_true] at hk
    push_cast
    linarith
  exact ⟨g.trans g'.symm, σ, θ, Sphere.IsOrientationPreserving.comp isOpen_univ hg's hg, hθ,
    fun i t => by rw [h, key, Link.flip_false]⟩

/-- Equivalence of oriented links is symmetric. -/
theorem equivalent_symm (h : OrientedLinkEquivalent K K') : OrientedLinkEquivalent K' K := by
  obtain ⟨g, σ, θ, hg, hθ, hγ⟩ := h
  refine ⟨g.symm, σ.symm, fun i => (θ (σ.symm i)).symm,
    Sphere.IsOrientationPreserving.symm (f := (Homeomorph.Set.univ _).trans
      (g.trans (Homeomorph.Set.univ _).symm)) isOpen_univ isOpen_univ hg,
    fun i t => ?_, fun i t => ?_⟩
  · rw [OrderIso.symm_apply_eq, hθ, OrderIso.apply_symm_apply]
  · rw [g.symm_apply_eq, hγ, σ.apply_symm_apply, OrderIso.apply_symm_apply]

/-- Equivalence of oriented links is transitive. -/
theorem equivalent_trans {n'' : ℕ}
    {K'' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n''}
    (h : OrientedLinkEquivalent K K') (h' : OrientedLinkEquivalent K' K'') :
    OrientedLinkEquivalent K K'' := by
  obtain ⟨g, σ, θ, hg, hθ, hγ⟩ := h
  obtain ⟨g', σ', θ', hg', hθ', hγ'⟩ := h'
  refine ⟨g.trans g', σ.trans σ', fun i => (θ i).trans (θ' (σ i)),
    Sphere.IsOrientationPreserving.comp isOpen_univ hg' hg, fun i t => ?_, fun i t => ?_⟩
  · rw [OrderIso.trans_apply, hθ, hθ', OrderIso.trans_apply]
  · rw [Homeomorph.trans_apply, hγ, hγ', Equiv.trans_apply, OrderIso.trans_apply]

/-- Every link in the position of Schubert's normal form is equivalent to one and the same link with
`gcd(2, p)` components. -/
theorem exists_forall_equivalent {p : ℕ} {q : ℤ} (hc : IsCoprime (p : ℤ) q) (hq : Odd q) :
    ∃ K₀ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Int.gcd 2 p),
      ∀ {n : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n},
        InPosition (arcs p q) (fun b t => pillowPoint 1 t b) K → OrientedLinkEquivalent K K₀ := by
  obtain ⟨m, hm, -, hpm, hcm, hcs⟩ := exists_periods p
  obtain ⟨K, hK⟩ := exists_link hc hq hm (fun i => (i : ℕ)) hpm hcm
  obtain ⟨g, hg, hgA, hgβ, hg0⟩ := exists_homeomorph_arcs hc hq hm hcs hK
  exact ⟨K, fun h => h.equivalent hg hgA hgβ hg0⟩

/-- Two links in the position of Schubert's normal form for the same numbers are equivalent as
oriented links. -/
theorem InPosition.equivalent_of_arcs {p : ℕ} {q : ℤ} (hc : IsCoprime (p : ℤ) q) (hq : Odd q)
    (h : InPosition (arcs p q) (fun b t => pillowPoint 1 t b) K)
    (h' : InPosition (arcs p q) (fun b t => pillowPoint 1 t b) K') : OrientedLinkEquivalent K K' :=
  have ⟨_, h₀⟩ := exists_forall_equivalent hc hq
  equivalent_trans (h₀ h) (equivalent_symm (h₀ h'))

/-- A link in the position of Schubert's normal form has `gcd(2, p)` components. -/
theorem InPosition.eq_gcd {p : ℕ} {q : ℤ} (hc : IsCoprime (p : ℤ) q) (hq : Odd q)
    (h : InPosition (arcs p q) (fun b t => pillowPoint 1 t b) K) : n = Int.gcd 2 p := by
  obtain ⟨K₀, h₀⟩ := exists_forall_equivalent hc hq
  obtain ⟨-, σ, -⟩ := h₀ h
  simpa using Fintype.card_congr σ

end Knot.PillowLink
