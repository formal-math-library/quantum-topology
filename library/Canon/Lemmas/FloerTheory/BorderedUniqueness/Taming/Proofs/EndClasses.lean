/-
The boundary of a compact manifold as the end of its interior, and half of its classes dying.
-/
import Canon.Lemmas.Duality.Oriented.EndHalfDimension
import Canon.Lemmas.TopManifold.CollarInterior
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Classes of the boundary

A collar makes the boundary of a compact topological manifold the end of its interior.  The
classes of an end which extend over the interior pair to zero, whatever the number of components
of the end, so they have at most half the dimension of the middle cohomology.

## Main results

* `FloerTheory.BorderedUniqueness.two_mul_finrank_restrictionClasses_le_finrank`: at most half
  lives.
* `FloerTheory.BorderedUniqueness.exists_end_interior`: the boundary as an end.
-/

open Set Topology Module AlgebraicTopology AlgebraicTopology.End TopManifold
open scoped unitInterval

noncomputable section

namespace FloerTheory.BorderedUniqueness

section HalfDies

variable {V M : Type} [TopologicalSpace V] [TopologicalSpace M] {β : C(ℝ × V, M)}
  (hβ : IsOpenEmbedding β) [T2Space M] [T2Space V] [CompactSpace V] {n k : ℕ}
  {O : singularChain V n → V → Prop} {O' : singularChain M (n + 1) → M → Prop}

include hβ in
/-- **At most half lives**, for an end with any number of components. -/
theorem two_mul_finrank_restrictionClasses_le_finrank (hO : IsOrientation O)
    (hO' : IsOrientation O') (hn : n ≠ 0) (hk : k + k = n)
    (hclosed : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ))) (hcpt : IsCompact (band β)ᶜ) :
    2 * finrank ℚ (restrictionClasses β k) ≤ finrank ℚ (singularCohomologyB ℚ V ℚ k) := by
  have := Oriented.finiteDimensional_middle hO hn hk
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO' hcpt
  obtain ⟨c, hc, hcz⟩ := exists_cycle hβ hz
  obtain ⟨μ, hμ, hμ0, hkey⟩ := exists_factor hβ hO hO' hn hclosed hcpt hz hc hcz
  obtain ⟨z₀, hz₀⟩ := exists_isOrientedFundamentalChain hO (isCompact_univ (X := V))
  obtain ⟨f, hf⟩ := exists_linearMap_scaleCochain hμ k
  have hμ' : IsLocallyConstant fun v => (μ v)⁻¹ := hμ.comp fun r : ℚ => r⁻¹
  obtain ⟨f', hf'⟩ := exists_linearMap_scaleCochain hμ' k
  have hfi : Function.Injective f := Function.LeftInverse.injective (g := f') fun x => by
    obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq x
    rw [hf, hf']
    refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun ρ => ?_))
    show (μ _)⁻¹ * (μ _ * φ ρ) = φ ρ
    rw [← mul_assoc, inv_mul_cancel₀ (hμ0 _), one_mul]
  have hres : ∀ {φ : singularCochain M ℚ k}, φ ∈ singularCocyclesB ℚ M ℚ k →
      singularCochainMap ℚ ℚ k (slice β (-1)) φ ∈ singularCocyclesB ℚ V ℚ k := fun hφ => by
    rw [singularCocyclesB, LinearMap.mem_ker, ← singularCochainMap_singularCoboundary,
      LinearMap.mem_ker.1 hφ, map_zero]
  -- the scaled restrictions pair to zero with the restrictions
  have hzero : restrictionClasses β k ≤
      (Oriented.selfPairing hO hk).orthogonal ((restrictionClasses β k).map f) := by
    rintro _ ⟨a, rfl⟩ _ ⟨_, ⟨a', rfl⟩, rfl⟩
    obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq a
    obtain ⟨φ', hφ', rfl⟩ := exists_cocycleClass_eq a'
    show Oriented.selfPairing hO hk (f (cocycleClass (hres hφ'))) (cocycleClass (hres hφ)) = 0
    rw [hf _ (hres hφ'), Oriented.selfPairing_mk_eq hO hk _ (hres hφ) isCompact_univ
      (by rw [compl_univ]; exact fun ρ hρ => (hρ (stdSimplex.vertex 0)).elim) hz₀,
      cochainCupAux_scaleCochain hμ]
    have hcup : cochainCupAux (LinearMap.mul ℚ ℚ) k k n φ' φ ∈ singularCocyclesB ℚ M ℚ n := by
      subst hk
      exact cochainCup_mem_singularCocycles (LinearMap.mul ℚ ℚ) hφ' hφ
    have hcupV : cochainCupAux (LinearMap.mul ℚ ℚ) k k n
        (singularCochainMap ℚ ℚ k (slice β (-1)) φ')
        (singularCochainMap ℚ ℚ k (slice β (-1)) φ) ∈ singularCocyclesB ℚ V ℚ n := by
      subst hk
      exact cochainCup_mem_singularCocycles (LinearMap.mul ℚ ℚ) (hres hφ') (hres hφ)
    rw [← hkey _ hcupV z₀ hz₀, ← singularCochainMap_cochainCupAux,
      linearCombination_singularCochainMap_eq, ← singularChainPush_comp,
      linearCombination_push_negIncl ?_ hc, hcz,
      ← linearCombination_singularCoboundary_eq (R := ℚ), LinearMap.mem_ker.1 hcup,
      linearCombination_zero_cochain]
    rw [mem_cocyclesOn, LinearMap.mem_ker.1 hcup]
    exact isVanishingOn_zero _ _
  have hker : LinearMap.ker (Oriented.selfPairing hO hk) = ⊥ := (Submodule.eq_bot_iff _).2
    fun x hx => Oriented.eq_zero_of_selfPairing hO hn hk fun y => by
      rw [LinearMap.mem_ker.1 hx, LinearMap.zero_apply]
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal'
    (B := Oriented.selfPairing hO hk) ((restrictionClasses β k).map f)
  have h1 := Submodule.finrank_mono hzero
  have h2 : finrank ℚ ((restrictionClasses β k).map f) = finrank ℚ (restrictionClasses β k) :=
    (Submodule.equivMapOfInjective f hfi _).finrank_eq.symm
  rw [hker, inf_bot_eq, finrank_bot] at h
  omega

end HalfDies

variable {n : ℕ} [NeZero n] {X : Type} [TopologicalSpace X]

/-- **The boundary of a compact manifold is an end of the interior**, and the manifold retreats
into the interior carrying the boundary onto a slice of the end, homotopic to the identity. -/
theorem exists_end_interior [CompactSpace X] (hX : IsTopologicalManifold n X) {V : Type}
    [TopologicalSpace V] (e : V ≃ₜ boundary n X) :
    ∃ (β : C(ℝ × V, ↥(boundary n X)ᶜ)) (s : C(X, ↥(boundary n X)ᶜ)),
      IsOpenEmbedding β ∧
      (∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ))) ∧ IsCompact (End.band β)ᶜ ∧
      (∀ v, s (e v) = End.slice β (-1) v) ∧
      (ContinuousMap.id X).Homotopic
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥(boundary n X)ᶜ, X)).comp s) := by
  have : T2Space X := hX.t2Space
  obtain ⟨c, hc, hc0, hcY, hop⟩ := exists_boundaryCollar hX
  have hemb : IsEmbedding fun p : ℝ × V => c (e p.2, unitInterval.sigmoid p.1) :=
    hc.isEmbedding.comp (Homeomorph.prodComm _ _ |>.isEmbedding.comp
      (isEmbedding_sigmoid.prodMap e.isEmbedding))
  have himg : ∀ A : Set ℝ, (fun p : ℝ × V => c (e p.2, unitInterval.sigmoid p.1)) ''
      (A ×ˢ univ) = c '' {q | (q.2 : ℝ) ∈ Real.sigmoid '' A} := by
    intro A
    ext x
    constructor
    · rintro ⟨p, ⟨hp, -⟩, rfl⟩
      exact ⟨_, ⟨p.1, hp, rfl⟩, rfl⟩
    · rintro ⟨q, ⟨t, ht, htq⟩, rfl⟩
      refine ⟨(t, e.symm q.1), ⟨ht, mem_univ _⟩, ?_⟩
      show c (e (e.symm q.1), unitInterval.sigmoid t) = c q
      rw [e.apply_symm_apply, show unitInterval.sigmoid t = q.2 from Subtype.ext htq]
  have hopen : ∀ a : ℝ, IsOpen (c '' {q | (q.2 : ℝ) < a ∧ (q.2 : ℝ) < 1}) := fun a => by
    obtain ⟨O, hO, hOq⟩ := hc.isInducing.isOpen_iff.1
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const :
        IsOpen {q : boundary n X × I | (q.2 : ℝ) < a})
    have : c '' {q | (q.2 : ℝ) < a ∧ (q.2 : ℝ) < 1} = O ∩ c '' {q | (q.2 : ℝ) < 1} := by
      rw [show {q : boundary n X × I | (q.2 : ℝ) < a ∧ (q.2 : ℝ) < 1} =
        c ⁻¹' O ∩ {q | (q.2 : ℝ) < 1} by rw [hOq]; rfl, image_preimage_inter]
    rw [this]
    exact hO.inter hop
  have hpos : ∀ q, c q ∈ (boundary n X)ᶜ ↔ 0 < (q.2 : ℝ) := fun q => by
    rw [mem_compl_iff]
    constructor
    · intro h
      refine lt_of_le_of_ne q.2.2.1 fun hq => h ?_
      obtain ⟨y, t⟩ := q
      obtain rfl : t = 0 := Subtype.ext hq.symm
      rw [hc0]
      exact y.2
    · intro h hb
      exact h.ne' (congrArg Subtype.val (hcY q.1 q.2 hb))
  let β : C(ℝ × V, ↥(boundary n X)ᶜ) :=
    ⟨fun p => ⟨c (e p.2, unitInterval.sigmoid p.1), (hpos _).2 (Real.sigmoid_pos _)⟩,
      hemb.continuous.subtype_mk _⟩
  have hβimg : ∀ A : Set ℝ, Subtype.val '' (β '' (A ×ˢ univ)) =
      c '' {q | (q.2 : ℝ) ∈ Real.sigmoid '' A} := fun A => by
    rw [image_image]
    exact himg A
  let r : I := unitInterval.sigmoid (-1)
  obtain ⟨G, hGc, hGout⟩ := exists_collarPush_map hc hop
    ⟨fun p => ⟨max (p.1 : ℝ) ((p.2 : ℝ) * r), le_max_of_le_left p.1.2.1,
      max_le p.1.2.2 (mul_le_one₀ p.2.2.2 r.2.1 r.2.2)⟩, by fun_prop⟩
    (fun s => Subtype.ext (max_eq_left (mul_le_one₀ s.2.2 r.2.1 r.2.2)))
  have hG : ∀ x, G (x, 1) ∈ (boundary n X)ᶜ := fun x => by
    by_cases hx : x ∈ range c
    · obtain ⟨⟨y, t⟩, rfl⟩ := hx
      rw [hGc]
      refine (hpos _).2 ?_
      show 0 < max (t : ℝ) (((1 : I) : ℝ) * r)
      refine lt_max_of_lt_right ?_
      rw [Set.Icc.coe_one, one_mul]
      exact Real.sigmoid_pos (-1)
    · rw [hGout x hx]
      exact fun hb => hx ⟨(⟨x, hb⟩, 0), hc0 _⟩
  let s : C(X, ↥(boundary n X)ᶜ) :=
    ⟨fun x => ⟨G (x, 1), hG x⟩, (by fun_prop : Continuous _).subtype_mk _⟩
  refine ⟨β, s, ?_, fun a => ?_, ?_, fun v => Subtype.ext ?_, ⟨
    { toFun := fun q => G (q.2, q.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => ?_
      map_one_left := fun x => rfl }⟩⟩
  · refine ⟨hemb.codRestrict _ fun p => (hpos _).2 (Real.sigmoid_pos _), ?_⟩
    have hr : range β = Subtype.val ⁻¹' (c '' {q | (q.2 : ℝ) < 1}) := by
      refine (preimage_image_eq _ Subtype.val_injective).symm.trans ?_
      rw [← image_univ (f := β), ← univ_prod_univ, hβimg, image_univ, Real.range_sigmoid]
      ext ⟨x, hx⟩
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, hq.2, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, ⟨(hpos q).1 hx, hq⟩, rfl⟩
    rw [hr]
    exact hop.preimage continuous_subtype_val
  · have : β '' (Iic a ×ˢ univ) =
        Subtype.val ⁻¹' (c '' {q | (q.2 : ℝ) ≤ Real.sigmoid a}) := by
      refine (preimage_image_eq _ Subtype.val_injective).symm.trans ?_
      rw [hβimg]
      ext ⟨x, hx⟩
      constructor
      · rintro ⟨q, ⟨t, ht, htq⟩, rfl⟩
        exact ⟨q, (htq ▸ Real.sigmoid_le ht : (q.2 : ℝ) ≤ Real.sigmoid a), rfl⟩
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨t, ht⟩ : (q.2 : ℝ) ∈ range Real.sigmoid := by
          rw [Real.range_sigmoid]
          exact ⟨(hpos q).1 hx, hq.trans_lt (Real.sigmoid_lt_one a)⟩
        exact ⟨q, ⟨t, Real.sigmoid_le_iff.1 (ht ▸ hq), ht⟩, rfl⟩
    rw [this]
    refine IsClosed.preimage continuous_subtype_val (hc.isClosedMap _ ?_)
    exact isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
  · rw [IsEmbedding.subtypeVal.isCompact_iff]
    have : Subtype.val '' (End.band β)ᶜ =
        (c '' {q | (q.2 : ℝ) < Real.sigmoid 0 ∧ (q.2 : ℝ) < 1})ᶜ := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩ ⟨q, hq, hqy⟩
        have hq0 : 0 < (q.2 : ℝ) := (hpos q).1 (hqy ▸ y.2)
        obtain ⟨t, ht⟩ : (q.2 : ℝ) ∈ range Real.sigmoid := by
          rw [Real.range_sigmoid]
          exact ⟨hq0, hq.2⟩
        have : (y : X) ∈ Subtype.val '' (β '' (Iio 0 ×ˢ univ)) := by
          rw [hβimg]
          exact ⟨q, ⟨t, Real.sigmoid_lt_iff.1 (ht ▸ hq.1), ht⟩, hqy⟩
        obtain ⟨y', hy', heq⟩ := this
        exact hy (Subtype.ext heq ▸ hy')
      · intro hx
        have hxW : x ∈ (boundary n X)ᶜ := fun hb => hx
          ⟨(⟨x, hb⟩, 0), ⟨by simp, by simp⟩, hc0 _⟩
        refine ⟨⟨x, hxW⟩, fun hy => hx ?_, rfl⟩
        have : x ∈ Subtype.val '' (β '' (Iio 0 ×ˢ univ)) := ⟨_, hy, rfl⟩
        rw [hβimg] at this
        obtain ⟨q, ⟨t, ht, htq⟩, rfl⟩ := this
        exact ⟨q, ⟨htq ▸ Real.sigmoid_lt ht, htq ▸ Real.sigmoid_lt_one t⟩, rfl⟩
    rw [this]
    exact (hopen _).isClosed_compl.isCompact
  · show G ((e v : X), 1) = c (e v, unitInterval.sigmoid (-1))
    rw [← hc0 (e v), hGc]
    refine congrArg (fun t => c (e v, t)) (Subtype.ext ?_)
    show max ((0 : I) : ℝ) (((1 : I) : ℝ) * r) = r
    simp [r.2.1]
  · show G (x, 0) = x
    by_cases hx : x ∈ range c
    · obtain ⟨⟨y, t⟩, rfl⟩ := hx
      rw [hGc]
      refine congrArg (fun t => c (y, t)) (Subtype.ext ?_)
      show max ((t : I) : ℝ) (((0 : I) : ℝ) * r) = t
      simp [t.2.1]
    · exact hGout x hx 0

end FloerTheory.BorderedUniqueness

end
