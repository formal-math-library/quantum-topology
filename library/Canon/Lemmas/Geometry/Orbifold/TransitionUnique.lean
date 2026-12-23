/-
Uniqueness of the transitions between charts of an orbifold.
-/
import Canon.Lemmas.ComplementaryLemmas.Orbifold.Isotropy

/-!
# Transitions are unique up to the group of the target chart

Thurston regards the embedding `Ũ_i → Ũ_j` of a transition between charts of an orbifold as defined
only up to composition with elements of `Γ_j`.  If `Ũ_i` is connected and `Γ_j` acts effectively,
there is no other choice: any two transitions differ by an element of `Γ_j`.

## Main results

* `TopologicalOrbifold.Chart.exists_eq_smul`: the embeddings over the space.
* `TopologicalOrbifold.Chart.Transition.exists_lift_eq_smul`: the embeddings of transitions.
* `TopologicalOrbifold.Chart.Transition.equiv_of_effective`: the transitions.
-/

open TopologicalSpace Topology Set Function

universe u

namespace ComplementaryLemmas.Newman

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  {G : Type*} [Group G] [Finite G] [MulAction G M] [ContinuousConstSMul G M]

/-- Near a point the elements of a finite group that do not fix it move every point away. -/
theorem exists_isOpen_smul_notMem (y : M) : ∃ V : Set M, IsOpen V ∧ y ∈ V ∧
    ∀ g : G, g • y ≠ y → ∀ x ∈ V, g • x ∉ V := by
  have h : ∀ᶠ p in 𝓝 y ×ˢ 𝓝 y, ∀ g : G, g • y ≠ y → g • p.1 ≠ p.2 := by
    rw [Filter.eventually_all]
    intro g
    by_cases hg : g • y = y
    · exact .of_forall fun p h => absurd hg h
    · have h1 : Filter.Tendsto (fun p : M × M => (g • p.1, p.2)) (𝓝 y ×ˢ 𝓝 y) (𝓝 (g • y, y)) := by
        rw [nhds_prod_eq]
        exact ((continuous_const_smul g).tendsto y).prodMap Filter.tendsto_id
      filter_upwards [h1.eventually (isClosed_diagonal.isOpen_compl.mem_nhds hg)] with p hp _
      exact hp
  obtain ⟨V, hV, h⟩ := (Filter.eventually_prod_self_iff
    (r := fun a b => ∀ g : G, g • y ≠ y → g • a ≠ b)).1 h
  exact ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.2 hV, fun g hg x hx hgx =>
    h x (interior_subset hx) _ (interior_subset hgx) g hg rfl⟩

/-- A local homeomorphism of a manifold that keeps the orbits of a finite group is the identity near
every point that it fixes and that lies in the closure of an open set on which it is the
identity. -/
theorem eventually_eq_self
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    {W : Set M} (hW : IsOpen W) {u : M → M} (hu : ContinuousOn u W) (hinj : InjOn u W)
    (hG : ∀ x ∈ W, ∃ g : G, g • x = u x) {y : M} (hy : y ∈ W)
    (hcl : y ∈ closure (interior {x | u x = x})) : ∀ᶠ x in 𝓝 y, u x = x := by
  have huy : u y = y := by
    have := mem_closure_iff_nhdsWithin_neBot.1 hcl
    refine tendsto_nhds_unique (f := u) (l := 𝓝[interior {x | u x = x}] y)
      ((hu.continuousAt (hW.mem_nhds hy)).mono_left nhdsWithin_le_nhds) ?_
    refine (Filter.tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (show u x = x from interior_subset (s := {x | u x = x}) hx).symm
  obtain ⟨V₁, hV₁, hyV₁, hmove⟩ := exists_isOpen_smul_notMem (G := G) y
  let H := MulAction.stabilizer G y
  -- a neighbourhood that the stabilizer and the map keep
  let V : Set M := ⋂ g : H, ((g : G) • ·) ⁻¹' (V₁ ∩ (W ∩ u ⁻¹' V₁))
  have hV : IsOpen V := isOpen_iInter_of_finite fun g =>
    (hV₁.inter (hu.isOpen_inter_preimage hW hV₁)).preimage (continuous_const_smul _)
  have hyV : y ∈ V := mem_iInter.2 fun g => by
    rw [mem_preimage, show (g : G) • y = y from g.2]
    exact ⟨hyV₁, hy, by rwa [mem_preimage, huy]⟩
  have hsmul : ∀ g ∈ H, ∀ x ∈ V, g • x ∈ V := fun g hg x hx => mem_iInter.2 fun g' => by
    have := mem_iInter.1 hx (g' * ⟨g, hg⟩)
    rwa [mem_preimage, Subgroup.coe_mul, mul_smul] at this
  have hVW : ∀ x ∈ V, x ∈ V₁ ∧ x ∈ W ∧ u x ∈ V₁ := fun x hx => by
    have := mem_iInter.1 hx 1
    rwa [mem_preimage, Subgroup.coe_one, one_smul] at this
  have hu' : ∀ x ∈ V, ∃ g ∈ H, g • x = u x := fun x hx => by
    obtain ⟨g, hg⟩ := hG x (hVW x hx).2.1
    exact ⟨g, by_contra fun h => hmove g h x (hVW x hx).1 (hg ▸ (hVW x hx).2.2), hg⟩
  have hmaps : MapsTo u V V := fun x hx => by
    obtain ⟨g, hg, h⟩ := hu' x hx
    exact h ▸ hsmul g hg x hx
  let f : V → V := hmaps.restrict u V V
  have hf : Continuous f := (hu.mono fun x hx => (hVW x hx).2.1).mapsToRestrict hmaps
  have hfinj : Injective f := fun a b h => Subtype.ext
    (hinj (hVW a a.2).2.1 (hVW b b.2).2.1 (congrArg Subtype.val h))
  -- the map permutes the finite orbits of the stabilizer
  have hper : ∀ x : V, f^[(Nat.card H).factorial] x = x := by
    intro x
    let a : H → V := fun g => ⟨(g : G) • (x : M), hsmul g g.2 x x.2⟩
    have hO : ∀ z ∈ range a, f z ∈ range a := by
      rintro _ ⟨g, rfl⟩
      obtain ⟨g', hg', h⟩ := hu' (a g) (a g).2
      exact ⟨⟨g', hg'⟩ * g, Subtype.ext ((mul_smul g' (g : G) (x : M)).trans h)⟩
    have : Finite (range a) := inferInstance
    let σ : Equiv.Perm (range a) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1
      (show Injective (MapsTo.restrict f (range a) (range a) hO) from fun p q h =>
        Subtype.ext (hfinj (congrArg Subtype.val h))))
    have hσ : σ ^ (Nat.card H).factorial = 1 := by
      obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial
        (Nat.card_le_card_of_surjective _ (rangeFactorization_surjective (f := a)))
      rw [hk, pow_mul, ← Nat.card_perm, pow_card_eq_one', one_pow]
    have hs : Semiconj (Subtype.val : range a → V) σ f := fun p => rfl
    have h := hs.iterate_right (Nat.card H).factorial ⟨x, 1, Subtype.ext (one_smul G (x : M))⟩
    rw [Equiv.Perm.iterate_eq_pow, hσ] at h
    exact h.symm
  have hcharts : ∀ x : V, ∃ e : OpenPartialHomeomorph V (EuclideanSpace ℝ (Fin n)),
      x ∈ e.source := by
    intro x
    obtain ⟨e, he⟩ := hM x
    refine ⟨((⟨V, hV⟩ : Opens M).openPartialHomeomorphSubtypeCoe ⟨x⟩).trans e, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨trivial, he⟩
  have hclopen := isClopen_interior_fixed hcharts hf (Nat.factorial_pos _) hper
  have hemb := hV.isOpenEmbedding_subtypeVal
  have hmem : (⟨y, hyV⟩ : V) ∈ interior {x | f x = x} := by
    rw [← hclopen.isClosed.closure_eq]
    have h : (⟨y, hyV⟩ : V) ∈ Subtype.val ⁻¹' closure (interior {x | u x = x}) := hcl
    rw [hemb.isOpenMap.preimage_closure_eq_closure_preimage continuous_subtype_val] at h
    have hsub : Subtype.val ⁻¹' interior {x | u x = x} ⊆ {x : V | f x = x} := fun x hx =>
      Subtype.ext (interior_subset (s := {x | u x = x}) hx)
    exact closure_mono (interior_maximal hsub (isOpen_interior.preimage continuous_subtype_val)) h
  rw [← hemb.map_nhds_eq ⟨y, hyV⟩, Filter.eventually_map]
  filter_upwards [mem_interior_iff_mem_nhds.1 hmem] with x hx
  exact congrArg Subtype.val hx

end ComplementaryLemmas.Newman

namespace TopologicalOrbifold.Chart

variable {n : ℕ} {X : Type u} [TopologicalSpace X] {c d : Chart n X}

/-- An embedding of the open set of one chart in that of another is an open map. -/
theorem isOpenMap_of_isEmbedding {a : c.cover → d.cover} (ha : IsEmbedding a) : IsOpenMap a :=
  Brouwer.isOpenMap_of_continuous_of_injective rfl continuous_id injective_id
    (ComplementaryLemmas.OrbifoldIsotropy.exists_openPartialHomeomorph c)
    (ComplementaryLemmas.OrbifoldIsotropy.exists_openPartialHomeomorph d) ha.continuous ha.injective

/-- **Embeddings over the space are unique up to the group.**  If the open set of the first chart is
connected, two embeddings of it in that of the second over the space differ by an element of the
group of the second. -/
theorem exists_eq_smul [PreconnectedSpace c.cover] {a b : c.cover → d.cover} (ha : IsEmbedding a)
    (hb : IsEmbedding b) (hpa : ∀ x, d.proj (a x) = c.proj x) (hpb : ∀ x, d.proj (b x) = c.proj x) :
    ∃ δ : d.Γ, ∀ x, b x = δ • a x := by
  rcases isEmpty_or_nonempty c.cover with _ | _
  · exact ⟨1, isEmptyElim⟩
  let F : d.Γ → Set c.cover := fun δ => {x | b x = δ • a x}
  have hF : ∀ δ, IsClosed (F δ) := fun δ => isClosed_eq hb.continuous (ha.continuous.const_smul δ)
  have hproj : ∀ (δ : d.Γ) (w : d.cover), d.proj (δ • w) = d.proj w := fun δ w =>
    congrArg (fun q => (d.φ.symm q : X)) (Quotient.sound ⟨δ, rfl⟩)
  have horb : ∀ (e : Chart n X) (a b : e.cover), e.proj a = e.proj b → ∃ g : e.Γ, g • b = a :=
    fun e a b h => Quotient.exact (e.φ.symm.injective (Subtype.ext h))
  have hcover : ⋃ δ, F δ = univ := eq_univ_of_forall fun x => by
    obtain ⟨δ, hδ⟩ := horb d (b x) (a x) ((hpb x).trans (hpa x).symm)
    exact mem_iUnion.2 ⟨δ, hδ.symm⟩
  have hs : IsOpenEmbedding a := ⟨ha, (isOpenMap_of_isEmbedding ha).isOpen_range⟩
  have hclosed : ∀ δ, IsClosed (interior (F δ)) := by
    refine fun δ => isClosed_of_closure_subset fun y hy => ?_
    let e := hs.toOpenPartialHomeomorph a
    let T : c.cover → d.cover := fun x => δ⁻¹ • b x
    have hT : Continuous T := hb.continuous.const_smul δ⁻¹
    have hse : ∀ x ∈ T ⁻¹' range a, a (e.symm (T x)) = T x := fun x hx =>
      hs.toOpenPartialHomeomorph_right_inv a hx
    have hFT : ∀ x, x ∈ F δ ↔ T x = a x := fun x => inv_smul_eq_iff.symm
    have hFu : F δ ⊆ {x | e.symm (T x) = x} := fun x hx => by
      rw [mem_ofPred_eq, (hFT x).1 hx]
      exact hs.toOpenPartialHomeomorph_left_inv a
    have hyF : T y = a y := (hFT y).1 ((hF δ).closure_interior_subset hy)
    have hW : IsOpen (T ⁻¹' range a) := hs.isOpen_range.preimage hT
    have key := ComplementaryLemmas.Newman.eventually_eq_self (G := c.Γ)
      (ComplementaryLemmas.OrbifoldIsotropy.exists_openPartialHomeomorph c) hW
      (u := fun x => e.symm (T x)) (e.continuousOn_symm.comp hT.continuousOn fun x hx => by
        simpa [e] using hx) (fun x hx y hy h => ?_) (fun x hx => ?_) ⟨y, hyF.symm⟩
      (closure_mono (interior_mono hFu) hy)
    · refine mem_interior_iff_mem_nhds.2 ?_
      filter_upwards [key, hW.mem_nhds ⟨y, hyF.symm⟩] with x hx hxW
      rw [hFT, ← hse x hxW, hx]
    · have h' := congrArg a h
      rw [hse x hx, hse y hy] at h'
      exact hb.injective (smul_left_cancel _ h')
    · refine horb c _ _ ?_
      rw [← hpa, hse x hx, hproj, hpb]
  by_contra! hne
  have hint : ∀ δ, interior (F δ) = ∅ := fun δ => by
    by_contra h
    have h' := IsClopen.eq_univ ⟨hclosed δ, isOpen_interior⟩ (nonempty_iff_ne_empty.2 h)
    obtain ⟨x, hx⟩ := hne δ
    exact hx (interior_subset (s := F δ) (h' ▸ mem_univ x))
  have h := ComplementaryLemmas.OrbifoldIsotropy.interior_iUnion_frontier F hF
  simp only [(hF _).frontier_eq, hint, sdiff_empty, hcover, interior_univ] at h
  exact univ_nonempty.ne_empty h

namespace Transition

/-- **The embedding of a transition is unique up to the group.**  If the open set of the first chart
is connected, the embeddings of two transitions differ by an element of the group of the second. -/
theorem exists_lift_eq_smul [PreconnectedSpace c.cover] (s t : c.Transition d) :
    ∃ δ : d.Γ, ∀ x, t.lift x = δ • s.lift x :=
  exists_eq_smul s.isEmbedding_lift t.isEmbedding_lift s.proj_lift t.proj_lift

/-- **Transitions are unique up to the group.**  If the open set of the first chart is connected and
not empty and in the group of the second only the identity fixes all points of some open set, then
any two transitions from the first to the second are identified. -/
theorem equiv_of_effective [ConnectedSpace c.cover]
    (hd : ∀ δ : d.Γ, (interior (MulAction.fixedBy d.cover δ)).Nonempty → δ = 1)
    (s t : c.Transition d) : s ≈ t := by
  obtain ⟨δ, hδ⟩ := exists_lift_eq_smul s t
  refine ⟨δ, hδ, fun g => ?_⟩
  have h := hd ((δ * s.f g * δ⁻¹)⁻¹ * t.f g) ?_
  · rw [inv_mul_eq_one] at h
    exact h.symm
  obtain ⟨x⟩ : Nonempty c.cover := inferInstance
  have ho : IsOpen (range t.lift) := (ComplementaryLemmas.OrbifoldIsotropy.isOpenMap_lift t).isOpen_range
  refine ⟨t.lift x, interior_maximal ?_ ho ⟨x, rfl⟩⟩
  rintro _ ⟨z, rfl⟩
  change ((δ * s.f g * δ⁻¹)⁻¹ * t.f g) • t.lift z = t.lift z
  rw [mul_smul, inv_smul_eq_iff, ← t.map_smul, hδ, hδ, s.map_smul, mul_smul, mul_smul,
    inv_smul_smul]

end Transition

end TopologicalOrbifold.Chart
