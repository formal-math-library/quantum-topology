/-
Principal bundles that cover a bundle with a smaller group twice.
-/
import Canon.Topology.FiberBundle.RightPrincipal
import Canon.Lemmas.FurtherNotions.SpinReduction.TransportAction

/-!
# Principal bundles that cover a bundle twice

Let `S` be a topological group with a central subgroup `{1, -1}`, the image of an embedding `κ`,
and let `π : X → M` be a bundle on whose fibres `S` acts from the right, transitively and with
stabilisers `{1, -1}`: a principal bundle for the quotient group.  If `P` is a principal `S`-bundle
over `M`, an equivariant map `φ : P → X` over `M` is a double covering, whose two sheets are
exchanged by `-1`.  Conversely the double covering of a path transport on `X` to which the action
of `S` lifts is a principal `S`-bundle over `M`.

## Main definitions

* `FurtherNotions.SpinReduction.IsCentralQuotient κ π`: the condition on the bundle `π : X → M`.

## Main results

* `FurtherNotions.SpinReduction.IsCentralQuotient.isQuotientCoveringMap`: equivariant maps from
  principal `S`-bundles are double coverings.
* `FurtherNotions.SpinReduction.IsSpinTransport.isRightPrincipalBundle`: the double covering of a path
  transport is a principal `S`-bundle.
-/

open Set Topology MulOpposite

namespace FurtherNotions.SpinReduction

section Principal

variable {P M S : Type*} [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace S] [Group S]
  [MulAction Sᵐᵒᵖ P] {q : P → M}

/-- A map with a right action of `S` is a principal `S`-bundle when near each point of the base it
has a section whose translates form an open embedding onto the part over that neighbourhood. -/
theorem isRightPrincipalBundle_of_isOpenEmbedding
    (h : ∀ b : M, ∃ (U : Set M) (s : U → P), IsOpen U ∧ b ∈ U ∧
      (∀ (y : U) (g : S), q (op g • s y) = y) ∧
      (∀ p, q p ∈ U → ∃ z : U × S, op z.2 • s z.1 = p) ∧
      IsOpenEmbedding fun z : U × S => op z.2 • s z.1) :
    IsRightPrincipalBundle S q := by
  intro b
  obtain ⟨U, s, hU, hb, hq, hsurj, hm⟩ := h b
  have : Nonempty (U × S) := ⟨(⟨b, hb⟩, 1)⟩
  have hj : IsOpenEmbedding fun z : U × S => ((z.1 : M), z.2) :=
    hU.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have hrange : range (fun z : U × S => op z.2 • s z.1) = q ⁻¹' U := by
    ext p
    refine ⟨?_, fun hp => hsurj p hp⟩
    rintro ⟨z, rfl⟩
    change q (op z.2 • s z.1) ∈ U
    rw [hq]
    exact z.1.2
  let f := hm.toOpenPartialHomeomorph _
  let j := hj.toOpenPartialHomeomorph _
  have hf : ∀ z : U × S, f.symm (op z.2 • s z.1) = z := fun z => f.left_inv (mem_univ z)
  let e : Bundle.Trivialization S q :=
    { toOpenPartialHomeomorph := f.symm.trans j
      baseSet := U
      open_baseSet := hU
      source_eq := by
        rw [← hrange]
        ext p
        simp [f, j]
      target_eq := by
        ext z
        simp only [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target, f, j,
          IsOpenEmbedding.toOpenPartialHomeomorph_target,
          IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
        constructor
        · rintro ⟨w, rfl⟩
          exact ⟨w.1.2, mem_univ _⟩
        · intro hz
          exact ⟨(⟨z.1, hz.1⟩, z.2), rfl⟩
      proj_toFun := by
        intro p hp
        obtain ⟨z, rfl⟩ : p ∈ range fun z : U × S => op z.2 • s z.1 := by
          simpa [f, j] using hp
        change ((f.symm (op z.2 • s z.1)).1 : M) = _
        rw [hf, hq] }
  have he : ∀ z : U × S, e (op z.2 • s z.1) = ((z.1 : M), z.2) := fun z => by
    change ((((f.symm (op z.2 • s z.1)).1 : U) : M), (f.symm (op z.2 • s z.1)).2) = _
    rw [hf]
  refine ⟨e, hb, fun p hp g => ?_⟩
  obtain ⟨z, rfl⟩ := hsurj p (e.mem_source.1 hp)
  have h1 : op g • op z.2 • s z.1 = op (z.2 * g) • s z.1 := by rw [op_mul, mul_smul]
  rw [h1]
  refine ⟨e.mem_source.2 ?_, ?_⟩
  · rw [hq]
    exact z.1.2
  · exact (he (z.1, z.2 * g)).trans (by rw [he])

/-- The projection of a principal bundle is continuous. -/
theorem continuous_of_isRightPrincipalBundle (h : IsRightPrincipalBundle S q) : Continuous q :=
  continuous_iff_continuousAt.2 fun p => by
    obtain ⟨e, hb, -⟩ := h (q p)
    exact e.continuousAt_proj (e.mem_source.2 hb)

/-- A principal `S`-bundle has a section `t` near each point of the base, and each point `p` over
the neighbourhood is the translate of the value of `t` by an element `a p` of `S` that depends
continuously on `p`. -/
theorem exists_section_of_isRightPrincipalBundle (h : IsRightPrincipalBundle S q) (b : M) :
    ∃ (U : Set M) (t : U → P) (a : P → S), IsOpen U ∧ b ∈ U ∧
      Continuous (fun z : U × S => op z.2 • t z.1) ∧ (∀ y, q (t y) = y) ∧
      ContinuousOn a (q ⁻¹' U) ∧ (∀ p (hp : q p ∈ U), op (a p) • t ⟨q p, hp⟩ = p) ∧
      ∀ p, q p ∈ U → ∀ g : S, q (op g • p) = q p ∧ a (op g • p) = a p * g := by
  obtain ⟨e, hb, he⟩ := h b
  have ht : ∀ (y : e.baseSet) (g : S), ((y : M), g) ∈ e.target := fun y g => by
    rw [e.target_eq]
    exact ⟨y.2, mem_univ _⟩
  have hsymm : ∀ (y : e.baseSet) (g : S), op g • e.toOpenPartialHomeomorph.symm ((y : M), (1 : S)) =
      e.toOpenPartialHomeomorph.symm ((y : M), g) := fun y g => by
    have h1 := he _ (e.map_target (ht y 1)) g
    have h2 : e (e.toOpenPartialHomeomorph.symm ((y : M), (1 : S))) = ((y : M), 1) :=
      e.right_inv (ht y 1)
    refine e.injOn h1.1 (e.map_target (ht y g)) ((h1.2.trans ?_).trans (e.right_inv (ht y g)).symm)
    rw [h2, one_mul]
  refine ⟨e.baseSet, fun y => e.toOpenPartialHomeomorph.symm (y, 1), fun p => (e p).2,
    e.open_baseSet, hb, ?_, fun y => e.proj_symm_apply (ht y 1), ?_, fun p hp => ?_,
    fun p hp g => ⟨?_, ?_⟩⟩
  · refine Continuous.congr ?_ fun z => (hsymm z.1 z.2).symm
    exact e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous (by fun_prop)
      fun z => ht z.1 z.2
  · have h1 : ContinuousOn e e.source := e.continuousOn_toFun
    rw [← e.source_eq]
    exact continuous_snd.comp_continuousOn h1
  · refine (hsymm ⟨q p, hp⟩ _).trans ?_
    rw [e.mk_proj_snd (e.mem_source.2 hp)]
    exact e.left_inv (e.mem_source.2 hp)
  · have h1 := he p (e.mem_source.2 hp) g
    rw [← e.coe_fst h1.1, h1.2, e.coe_fst (e.mem_source.2 hp)]
  · exact congrArg Prod.snd (he p (e.mem_source.2 hp) g).2

/-- The right action of `S` on a principal `S`-bundle is continuous. -/
theorem continuousSMul_of_isRightPrincipalBundle [ContinuousMul S]
    (h : IsRightPrincipalBundle S q) : ContinuousSMul Sᵐᵒᵖ P := by
  refine ⟨continuous_iff_continuousAt.2 ?_⟩
  rintro ⟨g₀, p₀⟩
  obtain ⟨U, t, a, hU, hb, ht, htq, ha, hat, hag⟩ :=
    exists_section_of_isRightPrincipalBundle h (q p₀)
  have hq := continuous_of_isRightPrincipalBundle h
  have hopen : IsOpen {z : Sᵐᵒᵖ × P | q z.2 ∈ U} := hU.preimage (hq.comp continuous_snd)
  refine ContinuousOn.continuousAt (s := {z : Sᵐᵒᵖ × P | q z.2 ∈ U}) ?_ (hopen.mem_nhds hb)
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous fun z : {z : Sᵐᵒᵖ × P | q z.2 ∈ U} => a z.1.2 :=
    ha.comp_continuous (by fun_prop) fun z => z.2
  have h2 : Continuous fun z : {z : Sᵐᵒᵖ × P | q z.2 ∈ U} =>
      ((⟨q z.1.2, z.2⟩ : U), a z.1.2 * z.1.1.unop) :=
    (Continuous.subtype_mk (hq.comp (continuous_snd.comp continuous_subtype_val)) _).prodMk
      (h1.mul (continuous_unop.comp (continuous_fst.comp continuous_subtype_val)))
  refine (ht.comp h2).congr fun z => ?_
  change op (a z.1.2 * z.1.1.unop) • t ⟨q z.1.2, z.2⟩ = z.1.1 • z.1.2
  rw [op_mul, mul_smul, hat, op_unop]

end Principal

section Cover

variable {X M S : Type*} [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace S] [Group S]
  [MulAction Sᵐᵒᵖ X]

/-- The map `π : X → M`, from a space with a right action of `S`, is a bundle on whose fibres `S`
acts transitively with the stabilisers `{1, -1}`, the image of the embedding `κ` into the centre of
`S`.  The topology of the total space is that of a principal bundle for the quotient group: the
translates of a local section are an open map. -/
structure IsCentralQuotient (κ : ℤˣ →* S) (π : X → M) : Prop where
  /-- The element `-1` of `S` is not the identity. -/
  injective : Function.Injective κ
  /-- The elements `1` and `-1` of `S` are central. -/
  comm : ∀ (ε : ℤˣ) (g : S), κ ε * g = g * κ ε
  /-- The stabilisers are `{1, -1}`. -/
  smul_eq_iff : ∀ (g : S) (x : X), op g • x = x ↔ ∃ ε, κ ε = g
  /-- The fibres are the orbits. -/
  proj_eq_iff : ∀ x y : X, π x = π y ↔ ∃ g : S, op g • x = y
  /-- The translates of a local section are an open map. -/
  isOpenMap : ∀ (U : Set M) (s : U → X), IsOpen U → Continuous s → (∀ y, π (s y) = y) →
    IsOpenMap fun z : U × S => op z.2 • s z.1

namespace IsCentralQuotient

variable {κ : ℤˣ →* S} {π : X → M} (hπ : IsCentralQuotient κ π)
include hπ

/-- The action of `S` does not move the point of the base. -/
theorem proj_smul (g : S) (x : X) : π (op g • x) = π x :=
  ((hπ.proj_eq_iff x _).2 ⟨g, rfl⟩).symm

/-- The elements `1` and `-1` of `S` act trivially. -/
theorem smul_centre (ε : ℤˣ) (x : X) : op (κ ε) • x = x :=
  (hπ.smul_eq_iff _ x).2 ⟨ε, rfl⟩

/-- An equivariant map over the base from a principal `S`-bundle `P` is a double covering: the
quotient by the action of `{1, -1}`. -/
theorem isQuotientCoveringMap [T2Space S] [ContinuousMul S] {P : Type*} [TopologicalSpace P]
    [MulAction Sᵐᵒᵖ P] [MulAction ℤˣ P] (hε : ∀ (ε : ℤˣ) (p : P), ε • p = op (κ ε) • p)
    {φ : P → X} (hφ : Continuous φ) (hφS : ∀ (g : S) (p : P), φ (op g • p) = op g • φ p)
    (hP : IsRightPrincipalBundle S fun p => π (φ p)) : IsQuotientCoveringMap φ ℤˣ := by
  have hsec := exists_section_of_isRightPrincipalBundle hP
  have hsurj : Function.Surjective φ := fun x => by
    obtain ⟨U, t, a, hU, hb, ht, htq, -⟩ := hsec (π x)
    obtain ⟨g, hg⟩ := (hπ.proj_eq_iff _ x).1 (htq ⟨π x, hb⟩)
    exact ⟨op g • t ⟨π x, hb⟩, by rw [hφS, hg]⟩
  have hopen : IsOpenMap φ := by
    intro W hW
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨U, t, a, hU, hb, ht, htq, -, hat, -⟩ := hsec (π (φ p))
    have ht1 : Continuous t := (ht.comp (Continuous.prodMk_left (1 : S))).congr fun y => by simp
    have h2 := hπ.isOpenMap U (fun y => φ (t y)) hU (hφ.comp ht1) htq _ (hW.preimage ht)
    refine Filter.mem_of_superset (h2.mem_nhds ⟨(⟨π (φ p), hb⟩, a p), ?_, ?_⟩) ?_
    · change op (a p) • t ⟨π (φ p), hb⟩ ∈ W
      rwa [hat]
    · change op (a p) • φ (t ⟨π (φ p), hb⟩) = φ p
      rw [← hφS, hat]
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, hz, hφS _ _⟩
  refine
    { toIsQuotientMap := hopen.isQuotientMap hφ hsurj
      continuous_const_smul := fun ε => ?_
      apply_eq_iff_mem_orbit := fun {p p'} => ⟨fun h => ?_, ?_⟩
      disjoint := fun p => ?_ }
  · have := continuousSMul_of_isRightPrincipalBundle hP
    simp only [hε]
    fun_prop
  · obtain ⟨U, t, a, hU, hb, ht, htq, -, hat, hag⟩ := hsec (π (φ p))
    have hp' : π (φ p') ∈ U := h ▸ hb
    have hy : (⟨π (φ p'), hp'⟩ : U) = ⟨π (φ p), hb⟩ := Subtype.ext (congrArg π h.symm)
    have h3 := hat p' hp'
    rw [hy] at h3
    have h1 : op ((a p')⁻¹ * a p) • p' = p :=
      calc op ((a p')⁻¹ * a p) • p' =
          op ((a p')⁻¹ * a p) • op (a p') • t ⟨π (φ p), hb⟩ := by rw [h3]
        _ = p := by rw [← mul_smul, ← op_mul, mul_inv_cancel_left, hat]
    have h2 : op ((a p')⁻¹ * a p) • φ p' = φ p' := by rw [← hφS, h1, h]
    obtain ⟨ε, hε'⟩ := (hπ.smul_eq_iff _ _).1 h2
    exact ⟨ε, by rw [← h1, ← hε', ← hε]⟩
  · rintro ⟨ε, rfl⟩
    change φ (ε • p') = φ p'
    rw [hε, hφS, hπ.smul_centre]
  · obtain ⟨U, t, a, hU, hb, ht, htq, ha, hat, hag⟩ := hsec (π (φ p))
    have hne : a p ≠ a p * κ (-1) := fun h => by
      have h1 : κ (-1) = κ 1 := by rw [map_one]; exact mul_eq_left.1 h.symm
      exact absurd (hπ.injective h1) (by decide)
    obtain ⟨A, B, hA, hB, hpA, hpB, hAB⟩ := t2_separation hne
    have hN : IsOpen (A ∩ (fun g => g * κ (-1)) ⁻¹' B) := hA.inter (hB.preimage (by fun_prop))
    have hq := continuous_of_isRightPrincipalBundle hP
    refine ⟨(fun p => π (φ p)) ⁻¹' U ∩ a ⁻¹' (A ∩ (fun g => g * κ (-1)) ⁻¹' B),
      (ha.isOpen_inter_preimage (hU.preimage hq) hN).mem_nhds ⟨hb, hpA, hpB⟩, ?_⟩
    rintro ε ⟨_, ⟨p', ⟨h1, h2, h3⟩, rfl⟩, ⟨-, h5, -⟩⟩
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rfl
    · change a ((-1 : ℤˣ) • p') ∈ A at h5
      rw [hε, (hag p' h1 _).2] at h5
      exact (disjoint_left.1 hAB h5 h3).elim

end IsCentralQuotient

/-- The double covering of a path transport on `X` to which the action of `S` lifts is a principal
`S`-bundle over the base `M` of `X`, if `X` has sections near each point of `M`. -/
theorem IsSpinTransport.isRightPrincipalBundle [ContinuousSMul Sᵐᵒᵖ X] [ContinuousMul S]
    [LocallyPathConnectedSpace S] [LocallyPathConnectedSpace X] {κ : ℤˣ →* S}
    {τ : PathTransport X ℤˣ} (hτ : IsSpinTransport κ τ) (hX : SemilocallySimplyConnected X)
    {π : X → M} (hπ : IsCentralQuotient κ π)
    (hs : ∀ b : M, ∃ (U : Set M) (s : U → X), IsOpen U ∧ b ∈ U ∧ Continuous s ∧
      ∀ y, π (s y) = y) :
    letI := hτ.mulAction
    IsRightPrincipalBundle S fun e : τ.Cover => π e.base := by
  let _ := hτ.mulAction
  have := hτ.continuousSMul
  have hcov := PathTransport.Cover.isQuotientCoveringMap_base (τ := τ) hX
  refine isRightPrincipalBundle_of_isOpenEmbedding fun b => ?_
  obtain ⟨V, s, hV, hb, hsc, hsπ⟩ := hs b
  -- a lift of the section to the covering
  obtain ⟨e₀, he₀⟩ := PathTransport.Cover.surjective_base (τ := τ) (s ⟨b, hb⟩)
  obtain ⟨f, hf, hfb⟩ := hcov.isCoveringMap.isLocalHomeomorph e₀
  obtain ⟨W, hW, hWV⟩ : ∃ W : Set M, IsOpen W ∧ ∀ y : V, (y : M) ∈ W ↔ s y ∈ f.target := by
    obtain ⟨W, hW, h⟩ := isOpen_induced_iff.1 (f.open_target.preimage hsc)
    exact ⟨W, hW, fun y => by rw [← mem_preimage (f := s), ← h]; rfl⟩
  let j : (V ∩ W : Set M) → V := fun y => ⟨y, y.2.1⟩
  have hj : Continuous j := by fun_prop
  have hjt : ∀ y, s (j y) ∈ f.target := fun y => (hWV _).1 y.2.2
  let t : (V ∩ W : Set M) → τ.Cover := fun y => f.symm (s (j y))
  have ht : Continuous t := f.continuousOn_symm.comp_continuous (hsc.comp hj) hjt
  have htb : ∀ y, (t y).base = s (j y) := fun y => by
    change PathTransport.Cover.base (f.symm (s (j y))) = _
    rw [hfb]
    exact f.right_inv (hjt y)
  have hq : ∀ (y : (V ∩ W : Set M)) (g : S), π (op g • t y).base = y := fun y g => by
    rw [hτ.base_smul, hπ.proj_smul, htb, hsπ]
  refine ⟨V ∩ W, t, hV.inter hW, ⟨hb, (hWV ⟨b, hb⟩).2 ?_⟩, hq, fun e he => ?_, ?_⟩
  · rw [← he₀, hfb]
    exact f.map_source hf
  · obtain ⟨g, hg⟩ := (hπ.proj_eq_iff (s (j ⟨_, he⟩)) e.base).1 (hsπ _)
    have h1 : (op g • t ⟨_, he⟩).base = e.base := by rw [hτ.base_smul, htb, hg]
    obtain ⟨ε, hε⟩ := hcov.apply_eq_iff_mem_orbit.1 h1.symm
    refine ⟨(⟨_, he⟩, g * κ ε), ?_⟩
    change op (g * κ ε) • t ⟨_, he⟩ = e
    rw [op_mul, mul_smul, hτ.smul_centre]
    exact hε
  · have hm : Continuous fun z : (V ∩ W : Set M) × S => op z.2 • t z.1 :=
      (continuous_op.comp continuous_snd).smul (ht.comp continuous_fst)
    refine .of_continuous_injective_isOpenMap hm ?_ ?_
    · rintro ⟨y, g⟩ ⟨y', g'⟩ (h : op g • t y = op g' • t y')
      obtain rfl : y = y' := Subtype.ext (by rw [← hq y g, ← hq y' g', h])
      obtain ⟨ε, hε⟩ := (hπ.smul_eq_iff (g' * g⁻¹) (t y).base).1 (by
        rw [op_mul, mul_smul, ← hτ.base_smul, ← h, hτ.base_smul, ← mul_smul, ← op_mul,
          mul_inv_cancel, op_one, one_smul])
      have hg' : g' = g * κ ε := by rw [← hπ.comm, hε, inv_mul_cancel_right]
      rw [hg', op_mul, mul_smul, hτ.smul_centre] at h
      have h1 : (op g • t y).fiber = ε * (op g • t y).fiber := congrArg _ h
      rw [hg', right_eq_mul.1 h1, map_one, mul_one]
    · intro A hA
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨z₀, hz₀, rfl⟩
      obtain ⟨f', hf', hfb'⟩ := hcov.isCoveringMap.isLocalHomeomorph (op z₀.2 • t z₀.1)
      have hA' : IsOpen (A ∩ (fun z : (V ∩ W : Set M) × S => op z.2 • t z.1) ⁻¹' f'.source) :=
        hA.inter (f'.open_source.preimage hm)
      have h1 := hπ.isOpenMap (V ∩ W) (fun y => s (j y)) (hV.inter hW) (hsc.comp hj)
        (fun y => hsπ _) _ hA'
      have h2 : ∀ z : (V ∩ W : Set M) × S, (op z.2 • t z.1).base = op z.2 • s (j z.1) := fun z => by
        rw [hτ.base_smul, htb]
      refine Filter.mem_of_superset (Filter.inter_mem (f'.open_source.mem_nhds hf')
        ((h1.preimage PathTransport.Cover.continuous_base).mem_nhds
          ⟨z₀, ⟨hz₀, hf'⟩, (h2 z₀).symm⟩)) ?_
      rintro e ⟨he, z, ⟨hz, hzf⟩, hze⟩
      refine ⟨z, hz, f'.injOn hzf he ?_⟩
      rw [← hfb', h2]
      exact hze

end Cover

end FurtherNotions.SpinReduction
