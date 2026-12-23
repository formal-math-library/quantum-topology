/-
Slides of circles over circles and of arcs over circles off a given set.
-/
import Canon.Lemmas.FloerTheory.BorderedMoves.Steps
import Canon.Lemmas.FloerAnalysis.HS.Reduction
import Canon.Lemmas.FloerAnalysis.MOV.Transport

/-!
# Slides off a set

On a surface one circle of a family slides over another one, off the arcs, or one arc slides over
a circle along the model annulus, in either direction, off a given set.  Such slides can be
undone, are carried by diffeomorphisms, depend on the curves as point sets, and change nothing in
that set.

## Main definitions

* `FloerTheory.BorderedUniqueness.Glue.IsSlideOff`: the slides.

## Main results

* `FloerTheory.BorderedUniqueness.Glue.IsSlideOff.symm`, `map`, `congr`, `mono`: the permanences.
* `FloerTheory.BorderedUniqueness.Glue.IsSlideOff.inter_eq`: nothing changes in the set.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer Manifold3 FloerAnalysis
open FloerTheory.BorderedMoves (slideAnnulus slideProfile)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Glue

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] {avoid avoid' : Set X} {n m : ℕ} {ι : Type*}
  {a : Fin n → Circle → X} {l : ι → Circle → X} {a' : Fin m → Circle → X} {l' : ι → Circle → X}

/-- The curves `a'`, `l'` come from the circles `a` and the arcs `l` by one slide off `avoid`: of a
circle over a circle, off the arcs, or of an arc over a circle along the model annulus. -/
def IsSlideOff (avoid : Set X) (a : Fin n → Circle → X) (l : ι → Circle → X)
    (a' : Fin m → Circle → X) (l' : ι → Circle → X) : Prop :=
  ((∀ i, range (l' i) = range (l i)) ∧ IsSmoothHandleslide (avoid ∪ ⋃ i, range (l i)) a a') ∨
    ((range (range ∘ a') = range (range ∘ a)) ∧
      ∃ (i : ι) (j : Fin n) (U : Set ℂ) (g : ℂ → X),
        (∀ i', i' ≠ i → range (l' i') = range (l i')) ∧
        IsOpen U ∧ slideAnnulus ⊆ U ∧ InjOn g U ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g U ∧
        (∀ z ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z)) ∧
        g '' Metric.sphere 0 1 = range (a j) ∧
        Disjoint (g '' slideAnnulus) avoid ∧
        (∀ i', i' ≠ i → Disjoint (g '' slideAnnulus) (range (l i'))) ∧
        (∀ j', j' ≠ j → Disjoint (g '' slideAnnulus) (range (a j'))) ∧
        ((range (l i) ∩ g '' slideAnnulus = g '' (slideAnnulus ∩ {z | z.im = 2}) ∧
            range (l' i) ∩ g '' slideAnnulus =
              g '' (slideAnnulus ∩ {z | z.im = slideProfile z.re})) ∨
          (range (l' i) ∩ g '' slideAnnulus = g '' (slideAnnulus ∩ {z | z.im = 2}) ∧
            range (l i) ∩ g '' slideAnnulus =
              g '' (slideAnnulus ∩ {z | z.im = slideProfile z.re}))) ∧
        range (l' i) \ g '' slideAnnulus = range (l i) \ g '' slideAnnulus)

/-- A slide off a set is one off every smaller set. -/
theorem IsSlideOff.mono (h : IsSlideOff avoid a l a' l') (hs : avoid' ⊆ avoid) :
    IsSlideOff avoid' a l a' l' := by
  rcases h with ⟨hl, σ, i, j, hij, hk, U, P, hU, hsub, hinj, hP, hdiff, hav, hrest⟩ |
    ⟨ha, i, j, U, g, hl, hU, hsub, hinj, hg, hdiff, hgj, hav, hrest⟩
  · exact Or.inl ⟨hl, σ, i, j, hij, hk, U, P, hU, hsub, hinj, hP, hdiff,
      hav.mono_right (union_subset_union_left _ hs), hrest⟩
  · exact Or.inr ⟨ha, i, j, U, g, hl, hU, hsub, hinj, hg, hdiff, hgj, hav.mono_right hs, hrest⟩

/-- A slide depends on the curves through their points and in no numbering of the circles. -/
theorem IsSlideOff.congr {n' m' : ℕ} {δ : Fin n' → Circle → X} {δ' : Fin m' → Circle → X}
    {k k' : ι → Circle → X} (h : IsSlideOff avoid a l a' l') (π : Fin n' ≃ Fin n)
    (ρ : Fin m ≃ Fin m') (ha : ∀ i, range (δ i) = range (a (π i)))
    (ha' : ∀ i, range (δ' (ρ i)) = range (a' i)) (hl : ∀ i, range (k i) = range (l i))
    (hl' : ∀ i, range (k' i) = range (l' i)) : IsSlideOff avoid δ k δ' k' := by
  rcases h with ⟨hll, σ, i, j, hij, hk, U, P, hU, hsub, hinj, hP, hdiff, hav, hdis, hbd⟩ |
    ⟨haa, i, j, U, g, hll, hU, hsub, hinj, hg, hdiff, hgj, hav, hli, haj, hend, hout⟩
  · refine Or.inl ⟨fun i => by rw [hl', hl, hll], π.trans (σ.trans ρ), π.symm i, π.symm j,
      π.symm.injective.ne hij, fun x hxj => ?_, U, P, hU, hsub, hinj, hP, hdiff,
      by simpa only [hl] using hav, fun x hxi hxj => ?_, ?_⟩
    · rw [Equiv.trans_apply, Equiv.trans_apply, ha', ha, hk]
      exact fun hc => hxj (by rw [← hc, π.symm_apply_apply])
    · rw [ha]
      exact hdis _ (fun hc => hxi (by rw [← hc, π.symm_apply_apply]))
        (fun hc => hxj (by rw [← hc, π.symm_apply_apply]))
    · simp only [ha, ha', Equiv.trans_apply, Equiv.apply_symm_apply]
      exact hbd
  · refine Or.inr ⟨?_, i, π.symm j, U, g, fun i' h' => by rw [hl', hl, hll i' h'], hU, hsub, hinj,
      hg, hdiff, by rw [ha, π.apply_symm_apply, hgj], hav, fun i' h' => by rw [hl]; exact hli i' h',
      fun x hx => by rw [ha]; exact haj _ fun hc => hx (by rw [← hc, π.symm_apply_apply]),
      by rw [hl, hl']; exact hend, by rw [hl, hl', hout]⟩
    rw [show range (range ∘ δ') = range (range ∘ a') from
      (ρ.surjective.range_comp (range ∘ δ')).symm.trans (congrArg range (funext ha')), haa]
    exact ((congrArg range (funext ha)).trans (π.surjective.range_comp (range ∘ a))).symm

/-- **A slide can be undone**, as a slide off the same set. -/
theorem IsSlideOff.symm (h : IsSlideOff avoid a l a' l')
    (hd : Pairwise fun i i' => Disjoint (range (a' i)) (range (a' i'))) :
    IsSlideOff avoid a' l' a l := by
  rcases h with ⟨hl, hs⟩ | ⟨ha, i, j, U, g, hll, hU, hsub, hinj, hg, hdiff, hgj, hav, hli, haj,
    hend, hout⟩
  · obtain ⟨σ, -⟩ := id hs
    obtain rfl : n = m := Fin.equiv_iff_eq.1 ⟨σ⟩
    refine Or.inl ⟨fun i => (hl i).symm, ?_⟩
    rw [show (⋃ i, range (l' i)) = ⋃ i, range (l i) from iUnion_congr hl]
    exact MOV.isSmoothHandleslide_symm hs
  · obtain ⟨j', hj'⟩ : range (a j) ∈ range (range ∘ a') := ha ▸ mem_range_self j
    refine Or.inr ⟨ha.symm, i, j', U, g, fun i' h' => (hll i' h').symm, hU, hsub, hinj, hg, hdiff,
      hgj.trans hj'.symm, hav, fun i' h' => by rw [hll i' h']; exact hli i' h', fun x hx => ?_,
      hend.symm, hout.symm⟩
    obtain ⟨y, hy⟩ : range (a' x) ∈ range (range ∘ a) := ha ▸ mem_range_self x
    change range (a y) = range (a' x) at hy
    refine hy ▸ haj y fun hyj => ?_
    subst hyj
    obtain ⟨p, hp⟩ := (range_nonempty (a' x) : (range (a' x)).Nonempty)
    exact disjoint_left.1 (hd hx) hp ((hj'.trans hy).ge hp)

/-- A diffeomorphism carries slides to slides. -/
theorem IsSlideOff.map (h : IsSlideOff avoid a l a' l') (φ : X ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Y) :
    IsSlideOff (φ '' avoid) (fun i => φ ∘ a i) (fun i => φ ∘ l i) (fun i => φ ∘ a' i)
      fun i => φ ∘ l' i := by
  have hφ : Injective ⇑φ := φ.injective
  rcases h with ⟨hl, hs⟩ | ⟨ha, i, j, U, g, hll, hU, hsub, hinj, hg, hdiff, hgj, hav, hli, haj,
    hend, hout⟩
  · obtain ⟨σ, -⟩ := id hs
    obtain rfl : n = m := Fin.equiv_iff_eq.1 ⟨σ⟩
    refine Or.inl ⟨fun i => by rw [range_comp, range_comp, hl], ?_⟩
    have := MOV.isSmoothHandleslide_map hs φ
    rwa [image_union, image_iUnion, show (fun i => φ '' range (l i)) =
      fun i => range (φ ∘ l i) from funext fun i => (range_comp φ _).symm] at this
  · refine Or.inr ⟨?_, i, j, U, φ ∘ g, fun i' h' => by rw [range_comp, range_comp, hll i' h'], hU,
      hsub, hφ.comp_injOn hinj, φ.contMDiff.comp_contMDiffOn hg, fun z hz => ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · have key : ∀ {k : ℕ} (c : Fin k → Circle → X),
          range (range ∘ fun i => φ ∘ c i) = image φ '' range (range ∘ c) := fun c => by
        rw [← range_comp]
        exact congrArg range (funext fun i => range_comp φ (c i))
      rw [key, key, ha]
    · rw [mfderiv_comp z (φ.mdifferentiable (by simp) _)
        ((hg.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp))]
      exact (MOV.injective_mfderiv φ (g z)).comp (hdiff z hz)
    · rw [image_comp, hgj, range_comp]
    · rw [image_comp]
      exact disjoint_image_of_injective hφ hav
    · intro i' h'
      rw [image_comp, range_comp]
      exact disjoint_image_of_injective hφ (hli i' h')
    · intro x hx
      rw [image_comp, range_comp]
      exact disjoint_image_of_injective hφ (haj x hx)
    · simp only [image_comp, range_comp, ← image_inter hφ]
      exact hend.imp (And.imp (congrArg _) (congrArg _)) (And.imp (congrArg _) (congrArg _))
    · simp only [image_comp, range_comp, ← image_sdiff hφ]
      exact congrArg _ hout

omit [TopologicalSpace X] [ChartedSpace ℂ X] in
/-- Sets that differ only off a third agree in it. -/
theorem inter_eq_of_diff_eq {s t K W : Set X} (h : s \ K = t \ K) (hKW : Disjoint K W) :
    s ∩ W = t ∩ W := by
  have key : ∀ {s t : Set X}, s \ K = t \ K → s ∩ W ⊆ t ∩ W := fun h x hx =>
    ⟨(h.le ⟨hx.1, fun hK => disjoint_left.1 hKW hK hx.2⟩).1, hx.2⟩
  exact subset_antisymm (key h) (key h.symm)

/-- **A slide changes nothing in the set it avoids.** -/
theorem IsSlideOff.inter_eq (h : IsSlideOff avoid a l a' l') :
    (∀ i, range (l' i) ∩ avoid = range (l i) ∩ avoid) ∧
      circleSet a' ∩ avoid = circleSet a ∩ avoid := by
  rcases h with ⟨hl, σ, i, j, -, hk, U, P, -, -, -, -, -, hav, -, hbd⟩ |
    ⟨ha, i, j, U, g, hll, -, -, -, -, -, -, hav, -, -, -, hout⟩
  · refine ⟨fun i => by rw [hl], ?_⟩
    have hoff : ∀ c ∈ ({range (a i), range (a j), range (a' (σ j))} : Set (Set X)),
        Disjoint c avoid := fun c hc => by
      rw [← hbd] at hc
      obtain ⟨s, hs, rfl⟩ : ∃ s ∈ ({Metric.sphere 0 3, Metric.sphere 0 (1 / 4),
          Metric.sphere 1 (1 / 4)} : Set (Set ℂ)), P '' s = c := by
        rcases hc with rfl | rfl | rfl <;> exact ⟨_, by simp, rfl⟩
      exact (hav.mono_left (image_mono (HS.sphere_subset_discWithHoles hs))).mono_right
        subset_union_left
    ext x
    constructor
    · rintro ⟨hx, hxa⟩
      obtain ⟨y, hy⟩ := mem_iUnion.1 hx
      obtain ⟨z, rfl⟩ := σ.surjective y
      by_cases hz : z = j
      · exact absurd hxa (disjoint_left.1 (hoff _ (by simp [hz])) hy)
      · exact ⟨mem_iUnion.2 ⟨z, hk z hz ▸ hy⟩, hxa⟩
    · rintro ⟨hx, hxa⟩
      obtain ⟨z, hz⟩ := mem_iUnion.1 hx
      by_cases hzj : z = j
      · exact absurd hxa (disjoint_left.1 (hoff _ (by simp [hzj])) hz)
      · exact ⟨mem_iUnion.2 ⟨σ z, (hk z hzj).symm ▸ hz⟩, hxa⟩
  · refine ⟨fun i' => ?_, ?_⟩
    · by_cases h' : i' = i
      · exact h' ▸ inter_eq_of_diff_eq hout hav
      · rw [hll i' h']
    · congr 1
      show (⋃ i, range (a' i)) = ⋃ i, range (a i)
      rw [← sUnion_range, ← sUnion_range]
      exact congrArg sUnion ha

end FloerTheory.BorderedUniqueness.Glue

end
