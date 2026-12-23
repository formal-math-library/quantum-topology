/-
The map of generators of a placed connected sum does not depend on the placement.
-/
import Canon.FloerAnalysis.Naturality.Stabilisation
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# Generators of a placed connected sum

Let the connected sum of a stabilisation datum be placed as the surface of a diagram `D'`.  Off the
disc of the chart the placement is fixed by the inclusions of the two surfaces in the manifold,
and the two new circles are those circles of `D'` that are not old ones.  So the relation
`x' = x × {c}` is the same for all placements.  It is a bijection of the generators of the two
diagrams, as the point of a generator of `D'` on the new lower circle can only be `c`.

## Main results

* `FloerTheory.NaturalityStabilisation.appendsCrossing_iff`: independence of the placement.
* `FloerTheory.NaturalityStabilisation.exists_generatorEquiv`: the bijection of generators.
-/

open Set Function
open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.NaturalityStabilisation

section Tuples

variable {A B Z : Type*} {d d' : ℕ}

/-- The unordered tuple with a point added does not depend on the numberings. -/
theorem mk_joinTuple_eq {Y : Type*} [TopologicalSpace A] (g : Z → Y) [TopologicalSpace Y]
    (e₁ : A → Z) (e₂ : B → Z) {p p' : Fin d → A} (b : B)
    (hp : SymmetricProductSpace.mk p = SymmetricProductSpace.mk p')
    (σ σ' : Fin d' ≃ Option (Fin d)) :
    SymmetricProductSpace.mk (g ∘ joinTuple e₁ e₂ σ (p, b)) =
      SymmetricProductSpace.mk (g ∘ joinTuple e₁ e₂ σ' (p', b)) := by
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p p').1 hp
  subst hπ
  refine (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ'.trans (π.optionCongr.trans σ.symm), ?_⟩
  funext i
  cases h : σ' i <;> simp [joinTuple, h]

end Tuples

/-- Two numbered families of sets with the same members, neither repeating one, differ by a
bijection of the numbers. -/
theorem exists_equiv_of_range_eq {ι ι' α : Type*} {a : ι → Set α} {b : ι' → Set α}
    (ha : Injective a) (hb : Injective b) (h : range b = range a) :
    ∃ τ : ι' ≃ ι, ∀ i, b i = a (τ i) :=
  ⟨((Equiv.ofInjective b hb).trans (Equiv.setCongr h)).trans (Equiv.ofInjective a ha).symm,
    fun i => by simp [Equiv.apply_ofInjective_symm ha]⟩

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {J' : D'.StructurePath} {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)}
  {h h₁ h₂ : K.ConnectedSum ε ≃ₜ D'.Surface}

/-- A point on a circle is off the disc of the chart. -/
theorem notMem_disc {x : D.Surface}
    (hx : x ∈ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i)) :
    x ∉ K.chart.symm '' Metric.closedBall 0 1 :=
  fun h => disjoint_left.1 K.disjoint_disc h (Or.inl hx)

/-- The basepoint is off the disc of the chart. -/
theorem basepoint_notMem_disc : D.basepoint ∉ K.chart.symm '' Metric.closedBall 0 1 :=
  fun h => disjoint_left.1 K.disjoint_disc h (Or.inr rfl)

/-- The circles lie in the old part. -/
theorem mem_oldPart_source {x : D.Surface}
    (hx : x ∈ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i)) :
    x ∈ (K.oldPart ε).source := by
  rw [(K.isPlumbing ε).1]
  exact fun h => notMem_disc hx
    (image_mono (Metric.closedBall_subset_closedBall (ε.2.2.le.trans (by norm_num))) h)

/-- The new circles lie in the new part. -/
theorem mem_newPart_source {t : K.Torus} (ht : t ∈ range K.lowerCircle ∪ range K.upperCircle) :
    t ∈ (K.newPart ε).source := by
  rw [(K.isPlumbing ε).2.1]
  exact fun h => disjoint_left.1 K.disjoint_torusDisc
    (image_mono (Metric.closedBall_subset_closedBall (ε.2.2.le.trans (by norm_num))) h) ht

/-- The old and the new circles do not meet in the connected sum. -/
theorem oldPart_ne_newPart {x : D.Surface}
    (hx : x ∈ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i)) {t : K.Torus}
    (ht : t ∈ range K.lowerCircle ∪ range K.upperCircle) :
    K.oldPart ε x ≠ K.newPart ε t := fun he => by
  obtain ⟨hxs, -, hlt, -⟩ := ((K.isPlumbing ε).2.2.2.2.2 x (mem_oldPart_source hx) t
    (mem_newPart_source ht)).1 he
  exact notMem_disc hx ⟨K.chart x, mem_closedBall_zero_iff.2 hlt.le, K.chart.left_inv hxs⟩

/-- The crossing lies on both new circles. -/
theorem crossing_mem : K.crossing ∈ range K.lowerCircle ∩ range K.upperCircle :=
  K.inter_eq.symm ▸ mem_singleton _

/-- Off the disc two placements agree on the old part. -/
theorem apply_oldPart_eq (hh₁ : K.IsPlacedBy ε D' J' h₁) (hh₂ : K.IsPlacedBy ε D' J' h₂)
    {x : D.Surface} (hx : x ∉ K.chart.symm '' Metric.closedBall 0 1) :
    h₁ (K.oldPart ε x) = h₂ (K.oldPart ε x) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h₁out, -⟩ := hh₁
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h₂out, -⟩ := hh₂
  exact D'.isDiagram.complexStructure.isEmbedding.injective
    ((h₁out x hx).trans (h₂out x hx).symm)

/-- Two placements carry the new lower circle, and the new upper one, to one set. -/
theorem image_newPart_eq (hh₁ : K.IsPlacedBy ε D' J' h₁) (hh₂ : K.IsPlacedBy ε D' J' h₂) :
    h₁ ∘ K.newPart ε '' range K.lowerCircle = h₂ ∘ K.newPart ε '' range K.lowerCircle ∧
      h₁ ∘ K.newPart ε '' range K.upperCircle = h₂ ∘ K.newPart ε '' range K.upperCircle := by
  have key : ∀ {n n' : ℕ} (c : Circle → K.Torus) (a : Fin n → Circle → D.Surface)
      (b : Fin n' → Set D'.Surface), range c ⊆ range K.lowerCircle ∪ range K.upperCircle →
      (∀ i, range (a i) ⊆ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i)) →
      range b = insert (h₁ ∘ K.newPart ε '' range c)
        (range fun i => h₁ ∘ K.oldPart ε '' range (a i)) →
      range b = insert (h₂ ∘ K.newPart ε '' range c)
        (range fun i => h₂ ∘ K.oldPart ε '' range (a i)) →
      h₁ ∘ K.newPart ε '' range c = h₂ ∘ K.newPart ε '' range c := by
    intro n n' c a b hc ha e₁ e₂
    have hmem : h₁ ∘ K.newPart ε '' range c ∈ range b := e₁ ▸ mem_insert _ _
    rcases e₂ ▸ hmem with h | ⟨i, hi⟩
    · exact h
    · obtain ⟨t, ht⟩ := range_nonempty c
      obtain ⟨x, hx, hxt⟩ : h₁ (K.newPart ε t) ∈ h₂ ∘ K.oldPart ε '' range (a i) :=
        (show h₂ ∘ K.oldPart ε '' range (a i) = _ from hi).symm ▸
          mem_image_of_mem (h₁ ∘ K.newPart ε) ht
      refine absurd (h₁.injective ?_) (oldPart_ne_newPart (ε := ε) (ha i hx) (hc ht))
      exact (apply_oldPart_eq hh₁ hh₂ (notMem_disc (ha i hx))).trans hxt
  exact ⟨key _ D.lower _ subset_union_left (fun i x hx => Or.inl (mem_iUnion.2 ⟨i, hx⟩))
      hh₁.2.2.2.1 hh₂.2.2.2.1,
    key _ D.upper _ subset_union_right (fun i x hx => Or.inr (mem_iUnion.2 ⟨i, hx⟩))
      hh₁.2.2.2.2.1 hh₂.2.2.2.2.1⟩

/-- **Two placements carry the crossing to one point.** -/
theorem apply_crossing_eq (hh₁ : K.IsPlacedBy ε D' J' h₁) (hh₂ : K.IsPlacedBy ε D' J' h₂) :
    h₁ (K.newPart ε K.crossing) = h₂ (K.newPart ε K.crossing) := by
  obtain ⟨el, eu⟩ := image_newPart_eq hh₁ hh₂
  obtain ⟨hl, hu⟩ := crossing_mem (K := K)
  obtain ⟨t, ht, htc⟩ : h₁ (K.newPart ε K.crossing) ∈ h₂ ∘ K.newPart ε '' range K.lowerCircle :=
    el ▸ mem_image_of_mem (h₁ ∘ K.newPart ε) hl
  obtain ⟨t', ht', htc'⟩ : h₁ (K.newPart ε K.crossing) ∈
      h₂ ∘ K.newPart ε '' range K.upperCircle :=
    eu ▸ mem_image_of_mem (h₁ ∘ K.newPart ε) hu
  obtain rfl : t = t' := (K.newPart ε).injOn (mem_newPart_source (Or.inl ht))
    (mem_newPart_source (Or.inr ht')) (h₂.injective (htc.trans htc'.symm))
  obtain rfl : t = K.crossing := mem_singleton_iff.1 (K.inter_eq ▸ ⟨ht, ht'⟩)
  exact htc.symm

/-- **The map `x ↦ x × {c}` does not depend on the placement.** -/
theorem appendsCrossing_iff (hh₁ : K.IsPlacedBy ε D' J' h₁) (hh₂ : K.IsPlacedBy ε D' J' h₂)
    {n : ℕ} (x : D.Generator) (x' : SymmetricProductSpace D'.Surface n) :
    K.AppendsCrossing ε h₁ x.1 x' ↔ K.AppendsCrossing ε h₂ x.1 x' := by
  refine exists_congr fun p => exists_congr fun σ => and_congr_right fun hp => ?_
  obtain ⟨a, ha, hax⟩ := x.2.1
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff a p).1 (hax.trans hp.symm)
  suffices e : h₁ ∘ joinTuple (K.oldPart ε) (K.newPart ε) σ (p, K.crossing) =
      h₂ ∘ joinTuple (K.oldPart ε) (K.newPart ε) σ (p, K.crossing) by rw [e]
  funext i
  cases hi : σ i with
  | none => simpa [joinTuple, hi] using apply_crossing_eq hh₁ hh₂
  | some k =>
    simpa [joinTuple, hi] using apply_oldPart_eq hh₁ hh₂
      (notMem_disc (Or.inl (mem_iUnion.2 ⟨π k, by rw [hπ]; exact ha (π k)⟩)) :
        p k ∉ K.chart.symm '' Metric.closedBall 0 1)

/-- The circles of a placed connected sum, numbered by the old ones and the new one. -/
def placedCircle (h : K.ConnectedSum ε ≃ₜ D'.Surface) (c : Circle → K.Torus)
    (a : Fin (D.genus + 1 - 1) → Circle → D.Surface) (o : Option (Fin (D.genus + 1 - 1))) :
    Set D'.Surface :=
  o.elim (h ∘ K.newPart ε '' range c) fun k => h ∘ K.oldPart ε '' range (a k)

/-- Two numbered families of circles of the connected sum that meet are both old or both new. -/
theorem placedCircle_ne {c : Circle → K.Torus} {a a' : Fin (D.genus + 1 - 1) → Circle → D.Surface}
    {c' : Circle → K.Torus} (hc : range c ⊆ range K.lowerCircle ∪ range K.upperCircle)
    (ha' : ∀ k, range (a' k) ⊆ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i))
    {q : D'.Surface} {k : Fin (D.genus + 1 - 1)}
    (hq : q ∈ placedCircle h c a none) : q ∉ placedCircle h c' a' (some k) := by
  rintro ⟨x, hx, hxq⟩
  obtain ⟨t, ht, htq⟩ := hq
  exact oldPart_ne_newPart (ha' k hx) (hc ht) (h.injective (hxq.trans htq.symm))

/-- The numbered circles are distinct. -/
theorem injective_placedCircle {c : Circle → K.Torus}
    {a : Fin (D.genus + 1 - 1) → Circle → D.Surface}
    (hc : range c ⊆ range K.lowerCircle ∪ range K.upperCircle)
    (ha : ∀ k, range (a k) ⊆ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i))
    (hd : Pairwise fun i j => Disjoint (range (a i)) (range (a j))) :
    Injective (placedCircle h c a) := by
  have hne : ∀ o, (placedCircle h c a o).Nonempty := fun o => by
    cases o <;> exact (range_nonempty _).image _
  rintro (_ | k) (_ | l) e
  · rfl
  · obtain ⟨q, hq⟩ := hne none
    exact absurd (e ▸ hq) (placedCircle_ne hc ha hq)
  · obtain ⟨q, hq⟩ := hne none
    exact absurd (e.symm ▸ hq) (placedCircle_ne hc ha hq)
  · refine congrArg some (Transport.injective_range_of_disjoint hd ?_)
    have hs : ∀ k, range (a k) ⊆ (K.oldPart ε).source := fun k x hx => mem_oldPart_source (ha k hx)
    simp only [placedCircle, Option.elim_some, image_comp] at e
    exact (K.oldPart ε).injOn.image_eq_image_iff (hs k) (hs l) |>.1
      (h.injective.image_injective e)

/-- **The generators of a placed connected sum** are the tuples `x × {c}` of the generators `x`. -/
theorem exists_generatorEquiv (hh : K.IsPlacedBy ε D' J' h) :
    ∃ e : D.Generator ≃ D'.Generator,
      ∀ x y, K.AppendsCrossing ε h x.1 y.1 ↔ y = e x := by
  classical
  obtain ⟨ha, hb, -⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower)
    (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨ha', hb', -⟩ := DiagramClasses.isCurveFamily_and_crosses D'.isDiagram (a := D'.lower)
    (b := D'.upper) fun _ _ => ⟨rfl, rfl⟩
  have hlow : ∀ k, range (D.lower k) ⊆ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i) :=
    fun k x hx => Or.inl (mem_iUnion.2 ⟨k, hx⟩)
  have hupp : ∀ k, range (D.upper k) ⊆ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i) :=
    fun k x hx => Or.inr (mem_iUnion.2 ⟨k, hx⟩)
  have hrange : ∀ (c : Circle → K.Torus) (a : Fin (D.genus + 1 - 1) → Circle → D.Surface),
      range (placedCircle h c a) = insert (h ∘ K.newPart ε '' range c)
        (range fun i => h ∘ K.oldPart ε '' range (a i)) := fun c a => by
    ext S
    simp [placedCircle, Option.exists, eq_comm]
  obtain ⟨σ, hσ⟩ := exists_equiv_of_range_eq
    (injective_placedCircle (h := h) subset_union_left hlow ha.disjoint)
    (Transport.injective_range_of_disjoint ha'.disjoint)
    (hh.2.2.2.1.trans (hrange K.lowerCircle D.lower).symm)
  obtain ⟨ρ, hρ⟩ := exists_equiv_of_range_eq
    (injective_placedCircle (h := h) subset_union_right hupp hb.disjoint)
    (Transport.injective_range_of_disjoint hb'.disjoint)
    (hh.2.2.2.2.1.trans (hrange K.upperCircle D.upper).symm)
  -- the image of a generator
  have hex : ∀ x : D.Generator, ∃ y : D'.Generator, K.AppendsCrossing ε h x.1 y.1 := fun x => by
    obtain ⟨⟨p, hp, hpx⟩, q, hq, hqx⟩ := x.2
    refine ⟨⟨_, ⟨h ∘ joinTuple (K.oldPart ε) (K.newPart ε) σ (p, K.crossing), fun i => ?_, rfl⟩,
      h ∘ joinTuple (K.oldPart ε) (K.newPart ε) ρ (q, K.crossing), fun i => ?_,
      mk_joinTuple_eq h _ _ _ (hqx.trans hpx.symm) ρ σ⟩, p, σ, hpx, rfl⟩
    · show _ ∈ range (D'.lower i)
      rw [show range (D'.lower i) = _ from hσ i]
      cases hi : σ i with
      | none => exact ⟨_, crossing_mem.1, by simp [joinTuple, hi]⟩
      | some k => exact ⟨_, hp k, by simp [joinTuple, hi]⟩
    · show _ ∈ range (D'.upper i)
      rw [show range (D'.upper i) = _ from hρ i]
      cases hi : ρ i with
      | none => exact ⟨_, crossing_mem.2, by simp [joinTuple, hi]⟩
      | some k => exact ⟨_, hq k, by simp [joinTuple, hi]⟩
  choose e he using hex
  have huniq : ∀ (x : D.Generator) (y : D'.Generator), K.AppendsCrossing ε h x.1 y.1 → y = e x := by
    rintro x y ⟨p, τ, hp, hy⟩
    obtain ⟨p', τ', hp', hy'⟩ := he x
    exact Subtype.ext (hy.symm.trans
      ((mk_joinTuple_eq h _ _ _ (hp.trans hp'.symm) τ τ').trans hy'))
  -- a generator is found again from its image
  have hinj : Injective e := fun x x₁ hxx => by
    obtain ⟨p, τ, hp, hy⟩ := he x
    obtain ⟨p₁, τ₁, hp₁, hy₁⟩ := he x₁
    have hcirc : ∀ {x : D.Generator} {p}, SymmetricProductSpace.mk p = x.1 →
        ∀ k, p k ∈ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i) := fun {x p} hp k => by
      obtain ⟨a, ha₀, hax⟩ := x.2.1
      obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff a p).1 (hax.trans hp.symm)
      exact Or.inl (mem_iUnion.2 ⟨π k, by rw [hπ]; exact ha₀ (π k)⟩)
    obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff
      (h ∘ joinTuple (K.oldPart ε) (K.newPart ε) τ (p, K.crossing))
      (h ∘ joinTuple (K.oldPart ε) (K.newPart ε) τ₁ (p₁, K.crossing))).1
        (hy.trans ((congrArg Subtype.val hxx).trans hy₁.symm))
    set g : Option (Fin (D.genus + 1 - 1)) ≃ Option (Fin (D.genus + 1 - 1)) :=
      τ₁.symm.trans (π.trans τ)
    have hg' : ∀ o, (o.elim (K.newPart ε K.crossing) fun k => K.oldPart ε (p₁ k)) =
        (g o).elim (K.newPart ε K.crossing) fun k => K.oldPart ε (p k) := fun o => by
      have := h.injective (congrFun hπ (τ₁.symm o))
      simpa [joinTuple, g] using this
    have hnone : g none = none := by
      cases hn : g none with
      | none => rfl
      | some k =>
        have := hg' none
        rw [hn] at this
        exact absurd this.symm (oldPart_ne_newPart (hcirc hp k) (Or.inl crossing_mem.1))
    have hsome : ∀ k, some (g.removeNone k) = g (some k) := fun k => by
      refine Equiv.removeNone_some _ (Option.ne_none_iff_exists'.1 fun hn => ?_)
      exact Option.some_ne_none k (g.injective (hn.trans hnone.symm))
    refine Subtype.ext (hp.symm.trans (((SymmetricProductSpace.mk_eq_mk_iff p p₁).2
      ⟨g.removeNone, funext fun k => ?_⟩).trans hp₁))
    have := hg' (some k)
    rw [← hsome k] at this
    exact (K.oldPart ε).injOn (mem_oldPart_source (hcirc hp₁ k))
      (mem_oldPart_source (hcirc hp _)) this
  -- every generator is one of the images
  have hsurj : Surjective e := fun y => by
    obtain ⟨⟨r, hr, hry⟩, r', hr', hry'⟩ := y.2
    obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff r' r).1 (hry'.trans hry.symm)
    set g : Option (Fin (D.genus + 1 - 1)) ≃ Option (Fin (D.genus + 1 - 1)) :=
      σ.symm.trans (π.trans ρ)
    have hl : ∀ o, r (σ.symm o) ∈ placedCircle h K.lowerCircle D.lower o := fun o => by
      have := hr (σ.symm o)
      rw [show (range ∘ D'.lower) (σ.symm o) = _ from hσ _, σ.apply_symm_apply] at this
      exact this
    have hu : ∀ o, r (σ.symm o) ∈ placedCircle h K.upperCircle D.upper (g o) := fun o => by
      have := hr' (π (σ.symm o))
      rw [show (range ∘ D'.upper) (π (σ.symm o)) = _ from hρ _] at this
      rw [congrFun hπ]
      exact this
    have hnone : g none = none := by
      cases hn : g none with
      | none => rfl
      | some k =>
        exact absurd (hn ▸ hu none) (placedCircle_ne subset_union_left hupp (hl none))
    have hsome : ∀ k, some (g.removeNone k) = g (some k) := fun k => by
      refine Equiv.removeNone_some _ (Option.ne_none_iff_exists'.1 fun hn => ?_)
      exact Option.some_ne_none k (g.injective (hn.trans hnone.symm))
    choose p hp hpr using fun k => hl (some k)
    have hpu : ∀ k, p k ∈ range (D.upper (g.removeNone k)) := fun k => by
      obtain ⟨x', hx', hxr⟩ := hsome k ▸ hu (some k)
      rwa [(K.oldPart ε).injOn (mem_oldPart_source (hlow k (hp k)))
        (mem_oldPart_source (hupp _ hx')) (h.injective ((hpr k).trans hxr.symm))]
    refine ⟨⟨SymmetricProductSpace.mk p, ⟨p, hp, rfl⟩, p ∘ g.removeNone.symm, fun k => ?_,
      (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨g.removeNone,
        funext fun k => (congrArg p (g.removeNone.symm_apply_apply k)).symm⟩⟩,
      (huniq _ y ⟨p, σ, rfl, ?_⟩).symm⟩
    · have := hpu (g.removeNone.symm k)
      rwa [g.removeNone.apply_symm_apply] at this
    · refine Eq.trans (congrArg SymmetricProductSpace.mk (funext fun i => ?_)) hry
      cases hi : σ i with
      | none =>
        obtain ⟨t, ht, htr⟩ := hl none
        obtain ⟨t', ht', htr'⟩ := hnone ▸ hu none
        obtain rfl : t = t' := (K.newPart ε).injOn (mem_newPart_source (Or.inl ht))
          (mem_newPart_source (Or.inr ht')) (h.injective (htr.trans htr'.symm))
        obtain rfl : t = K.crossing := mem_singleton_iff.1 (K.inter_eq ▸ ⟨ht, ht'⟩)
        rw [show σ.symm none = i from (σ.eq_symm_apply.2 hi).symm] at htr
        simpa [joinTuple, hi] using htr
      | some k =>
        have := hpr k
        rw [show σ.symm (some k) = i from (σ.eq_symm_apply.2 hi).symm] at this
        simpa [joinTuple, hi] using this
  exact ⟨Equiv.ofBijective e ⟨hinj, hsurj⟩, fun x y => ⟨huniq x y, fun hy => hy ▸ he x⟩⟩

end FloerTheory.NaturalityStabilisation

end
