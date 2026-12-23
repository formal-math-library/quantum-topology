import Canon.Lemmas.GroupRing.ConeSeries.Expansion
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Products of formal series

Two series which are finite below have an exterior product, a series on the product of their
index sets which is finite below for the sum of the levels.  Pushed forward along a sum of two
homomorphisms it is the product of series.  For rank one levels over a domain a product with a
non-zero series vanishes only if the other factor does.
-/

namespace GroupRing

variable {α β γ δ R : Type*} [CommRing R]

/-- The exterior product of two series. -/
def prodSeries (f : α → R) (g : β → R) : α × β → R := fun p => f p.1 * g p.2

@[simp]
theorem prodSeries_apply (f : α → R) (g : β → R) (p : α × β) :
    prodSeries f g p = f p.1 * g p.2 :=
  rfl

theorem prodSeries_sub_left (f f' : α → R) (g : β → R) :
    prodSeries (f - f') g = prodSeries f g - prodSeries f' g := by
  funext p
  simp [sub_mul]

/-- The exterior product of two series which are finite below is finite below for the sum of
the levels. -/
theorem IsFiniteBelow.prodSeries {φ : α → ℤ} {ψ : β → ℤ} {f : α → R} {g : β → R}
    (hf : IsFiniteBelow φ f) (hg : IsFiniteBelow ψ g) :
    IsFiniteBelow (fun p : α × β => φ p.1 + ψ p.2) (prodSeries f g) := by
  intro k
  obtain ⟨A, hA⟩ := hf.exists_lower_bound
  obtain ⟨B, hB⟩ := hg.exists_lower_bound
  refine ((hf (k - B)).prod (hg (k - A))).subset fun p hp => ?_
  have h1 : f p.1 ≠ 0 := left_ne_zero_of_mul hp.1
  have h2 : g p.2 ≠ 0 := right_ne_zero_of_mul hp.1
  exact ⟨⟨h1, by linarith [hp.2, hB _ h2]⟩, h2, by linarith [hp.2, hA _ h1]⟩

/-- The push-forward along a product map of an exterior product is the exterior product of the
push-forwards. -/
theorem mapSeries_prodMap {p : α → γ} {q : β → δ} {f : α → R} {g : β → R}
    (hf : ∀ c, (Function.support f ∩ p ⁻¹' {c}).Finite)
    (hg : ∀ d, (Function.support g ∩ q ⁻¹' {d}).Finite) :
    mapSeries (Prod.map p q) (prodSeries f g) = prodSeries (mapSeries p f) (mapSeries q g) := by
  funext ⟨c, d⟩
  rw [mapSeries_eq_sum ((hf c).toFinset ×ˢ (hg d).toFinset) ?_ ?_, Finset.sum_product,
    prodSeries_apply,
    mapSeries_eq_sum (hf c).toFinset (fun a ha hc => (hf c).mem_toFinset.2 ⟨ha, hc⟩)
      (fun a ha => ((hf c).mem_toFinset.1 ha).2),
    mapSeries_eq_sum (hg d).toFinset (fun a ha hd => (hg d).mem_toFinset.2 ⟨ha, hd⟩)
      (fun a ha => ((hg d).mem_toFinset.1 ha).2),
    Finset.sum_mul_sum]
  · rfl
  · rintro ⟨a, b⟩ hab h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact Finset.mem_product.2 ⟨(hf _).mem_toFinset.2 ⟨left_ne_zero_of_mul hab, rfl⟩,
      (hg _).mem_toFinset.2 ⟨right_ne_zero_of_mul hab, rfl⟩⟩
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
    exact Prod.ext ((hf c).mem_toFinset.1 ha).2 ((hg d).mem_toFinset.1 hb).2

section Additive

variable {G G₁ G₂ H : Type*} [AddCommGroup G] [AddCommGroup G₁] [AddCommGroup G₂]
  [AddCommGroup H]

/-- An exterior product pushed forward along a sum of homomorphisms into `H` and then along
`π : H → G` is the product of the push-forwards of the factors to `G`. -/
theorem mapSeries_mapSeries_coprod {i₁ : G₁ →+ H} {i₂ : G₂ →+ H} {π : H →+ G} {ψ : G →+ ℤ}
    {f : G₁ → R} {g : G₂ → R} (hf : IsFiniteBelow (ψ.comp (π.comp i₁)) f)
    (hg : IsFiniteBelow (ψ.comp (π.comp i₂)) g) :
    mapSeries π (mapSeries (i₁.coprod i₂) (prodSeries f g)) =
      mapSeries (fun p : G × G => p.1 + p.2)
        (prodSeries (mapSeries (π.comp i₁) f) (mapSeries (π.comp i₂) g)) := by
  have hfg : IsFiniteBelow (fun p : G₁ × G₂ => ψ (π (i₁.coprod i₂ p))) (prodSeries f g) := by
    simpa [map_add] using hf.prodSeries hg
  rw [mapSeries_comp fun c =>
      hfg.finite_fibre_of_factor (π := fun p => π (i₁.coprod i₂ p)) (ψ := ψ) c,
    ← mapSeries_prodMap (fun c => hf.finite_fibre_of_factor (π := π.comp i₁) (ψ := ψ) c)
      (fun c => hg.finite_fibre_of_factor (π := π.comp i₂) (ψ := ψ) c),
    mapSeries_comp fun c => ?_]
  · congr 1
    funext p
    simp [map_add]
  · have := hfg.finite_fibre_of_factor (π := fun p => π (i₁.coprod i₂ p)) (ψ := ψ) c
    refine this.subset fun p hp => ⟨hp.1, ?_⟩
    simpa [map_add] using hp.2

/-- Over a domain, a product with a non-zero series on `ℤ` vanishes only if the other factor
does: the terms of least level do not cancel. -/
theorem eq_zero_of_mapSeries_prodSeries_eq_zero [IsDomain R] {f g : ℤ → R}
    (hf : IsFiniteBelow id f) (hg : IsFiniteBelow id g) (hg0 : g ≠ 0)
    (h : mapSeries (fun p : ℤ × ℤ => p.1 + p.2) (prodSeries f g) = 0) : f = 0 := by
  funext a₀
  by_contra ha₀
  obtain ⟨b₀, hb₀⟩ := Function.ne_iff.1 hg0
  obtain ⟨a, ha, hamin⟩ := hf.exists_min ha₀
  obtain ⟨b, hb, hbmin⟩ := hg.exists_min hb₀
  have h2 := congrFun h (a + b)
  rw [mapSeries_eq_apply (a₀ := (a, b)) fun p hp hpe => ?_, prodSeries_apply, Pi.zero_apply]
    at h2
  · exact mul_ne_zero ha hb h2
  · have h3 : a ≤ p.1 := hamin p.1 (left_ne_zero_of_mul hp)
    have h4 : b ≤ p.2 := hbmin p.2 (right_ne_zero_of_mul hp)
    have h5 : p.1 + p.2 = a + b := hpe
    exact Prod.ext (by linarith) (by linarith)

end Additive

end GroupRing
