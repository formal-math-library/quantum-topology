/-
Complexes with two parts: when the map between the parts is not zero in cohomology.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.StateBlocks

/-!
# Maps over the edges of a cube

A complex with two parts whose cohomology is smaller than that of the parts has a map between the
parts that is not zero in cohomology.

## Main results

* `SymplecticKhovanov.IsCocycleBasis.finrank_ker`: the size of the cohomology.
* `SymplecticKhovanov.IsTriangular.exists_edge_ne`: the map between the parts is not zero.
-/

open Module Finsupp

namespace SymplecticKhovanov

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]

/-- The number of cocycles in a basis of the cohomology. -/
theorem IsCocycleBasis.finrank_ker [FiniteDimensional K V] {d : Module.End K V} {z : ι → V}
    (h : IsCocycleBasis d z) (hd : ∀ v, d (d v) = 0) :
    finrank K (LinearMap.ker d) = Fintype.card ι + finrank K (LinearMap.range d) := by
  let f : (ι → K) × LinearMap.range d →ₗ[K] V :=
    (Fintype.linearCombination K z).coprod (LinearMap.range d).subtype
  have hf : ∀ c u, f (c, ⟨d u, u, rfl⟩) = ∑ i, c i • z i + d u := fun c u => by
    simp [f, Fintype.linearCombination_apply]
  have hr : LinearMap.range f = LinearMap.ker d := by
    ext v
    constructor
    · rintro ⟨⟨c, _, u, rfl⟩, rfl⟩
      rw [hf, LinearMap.mem_ker, map_add, hd, add_zero, map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_smul, h.map_eq_zero, smul_zero]
    · intro hv
      obtain ⟨c, u, rfl⟩ := h.exists_eq v hv
      exact ⟨_, hf c u⟩
  have hi : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 ?_
    rintro ⟨c, _, u, rfl⟩ h1
    rw [hf] at h1
    have h2 := h.eq_zero c (-u) (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left h1)
    subst h2
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] at h1
    exact Prod.ext rfl (Subtype.ext h1)
  rw [← hr, LinearMap.finrank_range_of_inj hi, finrank_prod, finrank_fintype_fun_eq_card]

section Parts

variable {V₀ V₁ ι₁ : Type*} [AddCommGroup V₀] [Module K V₀] [AddCommGroup V₁] [Module K V₁]
  [Fintype ι₁] {d : Module.End K V} {d₀ : Module.End K V₀} {d₁ : Module.End K V₁} {i : V₁ →ₗ[K] V}
  {p : V →ₗ[K] V₀} {z₀ : ι → V₀} {z₁ : ι₁ → V₁}

/-- If the map between two parts is zero in cohomology, the cohomology is that of the parts. -/
theorem finrank_ker_eq_of_exact [FiniteDimensional K V] (hi : Function.Injective i)
    (hp : Function.Surjective p) (hip : ∀ v, p v = 0 → ∃ w, i w = v) (hpi : ∀ w, p (i w) = 0)
    (hdi : ∀ w, d (i w) = i (d₁ w)) (hpd : ∀ v, p (d v) = d₀ (p v)) (hd : ∀ v, d (d v) = 0)
    (hz₀ : IsCocycleBasis d₀ z₀) (hz₁ : IsCocycleBasis d₁ z₁) {z : ι → V} (hz : ∀ l, p (z l) = z₀ l)
    (h : ∀ l, ∃ u, d (z l) = i (d₁ u)) : finrank K (LinearMap.ker d) =
      Fintype.card ι + Fintype.card ι₁ + finrank K (LinearMap.range d) := by
  choose u hu using h
  have : FiniteDimensional K V₁ := .of_injective i hi
  have key : ∀ v, d₀ (p v) = 0 → ∃ (c : ι → K) (v' : V) (w : V₁),
      v = ∑ l, c l • (z l - i (u l)) + d v' + i w := fun v hv => by
    obtain ⟨c, v', h1⟩ := hz₀.exists_eq (p v) hv
    obtain ⟨v', rfl⟩ := hp v'
    obtain ⟨w, hw⟩ := hip (v - ∑ l, c l • (z l - i (u l)) - d v') (by simp [hpd, h1, hz, hpi])
    exact ⟨c, v', w, by rw [hw]; abel⟩
  have hz' : ∀ l, d (z l - i (u l)) = 0 := fun l => by rw [map_sub, hu, hdi, sub_self]
  rw [← Fintype.card_sum]
  refine IsCocycleBasis.finrank_ker (z := Sum.elim (fun l => z l - i (u l)) fun l => i (z₁ l))
    ⟨Sum.forall.2 ⟨hz', fun l => by simp [hdi, hz₁.map_eq_zero]⟩, fun v hv => ?_,
      fun c v hcv => ?_⟩ hd
  · obtain ⟨c, v', w, rfl⟩ := key v (by rw [← hpd, hv, map_zero])
    obtain ⟨c', w', rfl⟩ := hz₁.exists_eq w (hi (by simpa [hz', hd, hdi] using hv))
    exact ⟨Sum.elim c c', v' + i w', by simp [hdi]; abel⟩
  · rw [Fintype.sum_sum_type] at hcv
    have h1 : (fun l => c (.inl l)) = 0 := hz₀.eq_zero _ (p v) (by
      simpa [hz, hpi, hpd] using congrArg p hcv)
    obtain ⟨c', v', w, rfl⟩ := key v (by
      rw [← hpd, ← hcv]
      simp [hpi, congrFun h1])
    have h2 := hz₁.eq_zero (fun l => c (.inr l)) w (hi (by
      simpa [congrFun h1, hz', hd, hdi] using hcv))
    exact funext (Sum.forall.2 ⟨congrFun h1, congrFun h2⟩)

end Parts

/-- **The map over an edge is not zero in cohomology** if the cohomology of the part over the edge
is not the sum of those over its ends. -/
theorem IsTriangular.exists_edge_ne {S G G' ι₁ : Type*} [PartialOrder S] {I : S → Type*}
    [Finite (Σ s, I s)] [Finite G'] [Fintype ι₁] {e : (Σ s, I s) ≃ G} {deg : G → ℤ}
    {d : Module.End K (G →₀ K)} {d₀ : ∀ s, Module.End K (I s →₀ K)}
    (h : IsTriangular e e deg deg 1 d d₀) {s s' : S} (hs : s < s') (e' : I s ⊕ I s' ≃ G')
    {d' : Module.End K (G' →₀ K)} (hd' : ∀ x y, d' (single (e' x) 1) (e' y) =
      d (single (e (x.elim (Sigma.mk s) (Sigma.mk s'))) 1) (e (y.elim (Sigma.mk s) (Sigma.mk s'))))
    (hdd : ∀ v, d' (d' v) = 0) {z₀ : ι → I s →₀ K} (hz₀ : IsCocycleBasis (d₀ s) z₀)
    {z₁ : ι₁ → I s' →₀ K} (hz₁ : IsCocycleBasis (d₀ s') z₁) (hr : finrank K (LinearMap.ker d') ≠
      Fintype.card ι + Fintype.card ι₁ + finrank K (LinearMap.range d')) :
    ∃ l, ∀ u, ∃ y, d ((z₀ l).mapDomain fun x => e ⟨s, x⟩) (e ⟨s', y⟩) ≠ d₀ s' u y := by
  by_contra! hne
  have hl : Function.Injective fun x => e' (.inl x) := e'.injective.comp Sum.inl_injective
  have hr' : Function.Injective fun x => e' (.inr x) := e'.injective.comp Sum.inr_injective
  have hlr : ∀ x (w : I s' →₀ K), w.mapDomain (fun x => e' (.inr x)) (e' (.inl x)) = 0 := fun x w =>
    mapDomain_of_notMem_range _ _ (by rintro ⟨y, hy⟩; simp at hy)
  let i : (I s' →₀ K) →ₗ[K] (G' →₀ K) := lmapDomain K K fun x => e' (.inr x)
  let p : (G' →₀ K) →ₗ[K] (I s →₀ K) := lcomapDomain (fun x => e' (.inl x)) hl
  have hp : ∀ v x, p v x = v (e' (.inl x)) := fun v x => rfl
  have hi : ∀ w x, i w (e' (.inr x)) = w x := fun w x => mapDomain_apply hr' w x
  have hext : ∀ v w : G' →₀ K, (∀ x, v (e' (.inl x)) = w (e' (.inl x))) →
      (∀ x, v (e' (.inr x)) = w (e' (.inr x))) → v = w := fun v w h1 h2 => Finsupp.ext fun g => by
    obtain ⟨x | x, rfl⟩ := e'.surjective g
    exacts [h1 x, h2 x]
  have hmap : ∀ v : I s →₀ K, p (v.mapDomain fun x => e' (.inl x)) = v := fun v =>
    Finsupp.ext fun x => mapDomain_apply hl v x
  have hi₁ : ∀ x, i (single x 1) = single (e' (.inr x)) 1 := fun x => mapDomain_single
  have hp₀ : ∀ x, p (single (e' (.inl x)) 1) = single x 1 := fun x => by
    rw [← hmap (single x 1), mapDomain_single]
  have h0 : ∀ x y, d (single (e ⟨s', x⟩) 1) (e ⟨s, y⟩) = 0 := fun x y =>
    by_contra fun h1 => hs.not_ge (h.entries _ _ h1).1
  have hpd : p ∘ₗ d' = d₀ s ∘ₗ p := lhom_ext' fun g => LinearMap.ext_ring (Finsupp.ext fun y => by
    obtain ⟨x | x, rfl⟩ := e'.surjective g
    · exact (hd' (.inl x) (.inl y)).trans ((h.part_eq s x y).trans
        (congrArg (fun v => d₀ s v y) (hp₀ x).symm))
    · have h1 : p (single (e' (.inr x)) 1) = 0 := Finsupp.ext fun y => by
        rw [← hi₁]
        exact hlr y _
      exact (hd' (.inr x) (.inl y)).trans ((h0 x y).trans (by
        change 0 = d₀ s (p (single (e' (.inr x)) 1)) y
        rw [h1, map_zero]
        rfl)))
  have hdi : d' ∘ₗ i = i ∘ₗ d₀ s' := lhom_ext' fun x => LinearMap.ext_ring (by
    change d' (i (single x 1)) = i (d₀ s' (single x 1))
    rw [hi₁]
    exact hext _ _ (fun y => (hd' (.inr x) (.inl y)).trans ((h0 x y).trans (hlr y _).symm))
      fun y => (hd' (.inr x) (.inr y)).trans ((h.part_eq s' x y).trans (hi _ y).symm))
  have hc : ∀ (v : I s →₀ K) y, d' (v.mapDomain fun x => e' (.inl x)) (e' (.inr y)) =
      d (v.mapDomain fun x => e ⟨s, x⟩) (e ⟨s', y⟩) := fun v y => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp [mapDomain_add, hv, hw]
    | single x a =>
      rw [mapDomain_single, mapDomain_single, ← mul_one a, ← smul_eq_mul, ← smul_single,
        ← smul_single, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply]
      exact congrArg _ (hd' (.inl x) (.inr y))
  refine hr (finrank_ker_eq_of_exact (i := i) (p := p) (mapDomain_injective hr')
    (fun v => ⟨_, hmap v⟩)
    (fun v hv => ⟨v.comapDomain _ hr'.injOn, hext _ _ (fun x => ?_) fun x => ?_⟩)
    (fun w => Finsupp.ext fun x => hlr x w) (LinearMap.congr_fun hdi) (LinearMap.congr_fun hpd) hdd
    hz₀ hz₁ (z := fun l => (z₀ l).mapDomain fun x => e' (.inl x)) (fun l => hmap _) fun l => ?_)
  · rw [← hp v, hv]
    exact hlr x _
  · exact hi _ x
  · obtain ⟨u, hu⟩ := hne l
    refine ⟨u, hext _ _ (fun x => ?_) fun y => ?_⟩
    · rw [← hp, ← LinearMap.comp_apply, hpd, LinearMap.comp_apply, hmap, hz₀.map_eq_zero]
      exact (hlr x _).symm
    · rw [hc, hu]
      exact (hi _ y).symm

end SymplecticKhovanov
