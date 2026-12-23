/-
Representations of a domain over a smaller field.
-/
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Rational forms of representations

Let `K'` be an extension of a field `K` and let a ring `A`, finite over a central ring `Z`, act on a
vector space `M` over `K'`.  If enough central elements act by scalars of `K`, the span of `A` over
`K` is not larger than the ring of endomorphisms of `M`.  If it spans these endomorphisms over `K'`
and contains a projector to a line, `M` has a form over `K`.

## Main results

* `FurtherNotions.TorusCentre.finrank_span_range_le`: the span over `K`.
* `FurtherNotions.TorusCentre.exists_rationalForm`: the form.
-/

open Module

namespace FurtherNotions.TorusCentre

variable {A Z K K' M : Type*} [Ring A] [Field K] [Field K'] [Algebra K K'] [AddCommGroup M]
  [Module K M] [Module K' M] [IsScalarTower K K' M]

/-- **The span over the smaller field.** If `m` elements, linearly independent over `Z` in the
representation, act by scalars of `K` and `A` has rank `m * d` over `Z`, the span of `A` over `K`
has dimension at most `d`. -/
theorem finrank_span_range_le [CommRing Z] [Nontrivial Z] [Algebra Z A] [Module.Finite Z A]
    (ρ : A →+* Module.End K' M) {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ} {h : ι → A}
    (hZ : ∀ f : ι → Z, (∀ m, ρ (∑ i, f i • h i) m = 0) → f = 0) {χ : Z → K} {ψ : ι → K}
    (hχ : ∀ (r : Z) (m), ρ (algebraMap Z A r) m = χ r • m) (hψ : ∀ i m, ρ (h i) m = ψ i • m)
    (hd : finrank Z A ≤ Fintype.card ι * d) :
    finrank K (Submodule.span K (Set.range ρ)) ≤ d := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := Z) (M := A)
  have hspan : Submodule.span K (Set.range ρ) = Submodule.span K (ρ '' s) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.image_subset_range _ _))
    rintro _ ⟨a, rfl⟩
    have ha : a ∈ Submodule.span Z (s : Set A) := hs ▸ trivial
    induction ha using Submodule.span_induction with
    | mem a ha => exact Submodule.subset_span ⟨a, ha, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => exact map_add ρ a b ▸ add_mem ha hb
    | smul r a _ ha =>
      have h₁ : ρ (r • a) = χ r • ρ a := LinearMap.ext fun m => by
        rw [Algebra.smul_def, map_mul, Module.End.mul_apply, hχ]
        rfl
      exact h₁ ▸ Submodule.smul_mem _ _ ha
  obtain ⟨t, hts, hspan', hind⟩ := exists_linearIndependent K (ρ '' s)
  have : Fintype t := ((s.finite_toSet.image ρ).subset hts).fintype
  rw [hspan, ← hspan', finrank_span_set_eq_card hind, Set.toFinset_card]
  choose a ha using fun x : t => hts x.2
  have hli : LinearIndependent Z fun x : ι × t => a x.2 * h x.1 := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have hsmul (r : Z) (b : A) (m : M) : ρ (r • b) m = χ r • ρ b m := by
      rw [Algebra.smul_def, map_mul, Module.End.mul_apply, hχ]
    have h₁ : ∑ x : t, (∑ i, χ (f (i, x)) * ψ i) • (x : Module.End K' M) = 0 := by
      refine LinearMap.ext fun m => ?_
      have h₂ := LinearMap.congr_fun (congrArg ρ hf) m
      rw [map_sum, map_zero, LinearMap.sum_apply, Fintype.sum_prod_type_right] at h₂
      rw [LinearMap.sum_apply, ← h₂]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [LinearMap.smul_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsmul, map_mul, Module.End.mul_apply, hψ, LinearMap.map_smul_of_tower, (ha x).2, mul_smul]
    rintro ⟨i, x⟩
    refine congrFun (hZ (fun i => f (i, x)) fun m => ?_) i
    have h₂ := Fintype.linearIndependent_iff.1 hind _ h₁ x
    rw [map_sum, LinearMap.sum_apply, ← zero_smul K m, ← h₂, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [hsmul, hψ, mul_smul]
  have h₁ := hli.fintype_card_le_finrank
  rw [Fintype.card_prod] at h₁
  exact Nat.le_of_mul_le_mul_left (h₁.trans hd) Fintype.card_pos

/-- Let a subspace `S` over `K` span all endomorphisms over `K'` and be not too large. Then vectors
of `S` that are linearly independent over `K` are so over `K'`. -/
theorem linearIndependent_of_finrank_le {S : Submodule K (Module.End K' M)} [FiniteDimensional K S]
    (hS : Submodule.span K' (S : Set (Module.End K' M)) = ⊤)
    (hS' : finrank K S ≤ finrank K' (Module.End K' M)) {ι : Type*} {w : ι → S}
    (hw : LinearIndependent K w) : LinearIndependent K' fun i => (w i : Module.End K' M) := by
  have hs := hw.linearIndepOn_id
  let b := Basis.extend hs
  have := FiniteDimensional.fintypeBasisIndex b
  have hb : LinearIndependent K' fun i => (b i : Module.End K' M) := by
    refine linearIndependent_of_top_le_span_of_card_le_finrank (hS.ge.trans (Submodule.span_le.2
      fun f hf => ?_)) ((finrank_eq_card_basis b).ge.trans hS')
    have h₁ : ∑ i, b.repr ⟨f, hf⟩ i • (b i : Module.End K' M) = f :=
      (map_sum S.subtype _ _).symm.trans (congrArg S.subtype (b.sum_repr ⟨f, hf⟩))
    rw [SetLike.mem_coe, ← h₁]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← algebraMap_smul K']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h := hb.comp (fun i => ⟨w i, hs.subset_extend _ ⟨i, rfl⟩⟩) fun i j h =>
    hw.injective (congrArg Subtype.val h)
  simpa [Function.comp_def, b] using h

/-- Let moreover `e` in `S` be a projector to the line of `z`. Then the vectors `f z` with `f` in
`S` form a space over `K` with a basis that is a basis of `M` over `K'`. -/
theorem exists_basis_span_range_eq {S : Submodule K (Module.End K' M)} [FiniteDimensional K S]
    (hS : Submodule.span K' (S : Set (Module.End K' M)) = ⊤)
    (hS' : finrank K S ≤ finrank K' (Module.End K' M)) {e : Module.End K' M}
    (hmul : ∀ f ∈ S, f * e ∈ S) {z : M} (hz₀ : z ≠ 0) (hz : e z = z)
    (he : ∀ y, ∃ c : K', e y = c • z) :
    ∃ b : Basis (Fin (finrank K' M)) K' M,
      Submodule.span K (Set.range b) = S.map (LinearMap.applyₗ' K z) := by
  let b := finBasis K (S.map (LinearMap.applyₗ' K z))
  choose f hf hfb using fun i => (b i).2
  have hw : LinearIndependent K fun i => (⟨f i * e, hmul _ (hf i)⟩ : S) := by
    refine .of_comp ((LinearMap.applyₗ' K z).submoduleMap S) ?_
    convert b.linearIndependent
    exact funext fun i => Subtype.ext ((congrArg (f i) hz).trans (hfb i))
  have hli : LinearIndependent K' fun i => (b i : M) := by
    rw [Fintype.linearIndependent_iff]
    refine fun c hc => Fintype.linearIndependent_iff.1 (linearIndependent_of_finrank_le hS hS' hw) c
      (LinearMap.ext fun y => ?_)
    obtain ⟨a, ha⟩ := he y
    have h (i) : (c i • (f i * e)) y = a • c i • (b i : M) := by
      rw [LinearMap.smul_apply, Module.End.mul_apply, ha, map_smul, smul_comm, ← hfb]
      rfl
    rw [LinearMap.sum_apply, Finset.sum_congr rfl fun i _ => h i, ← Finset.smul_sum, hc, smul_zero,
      LinearMap.zero_apply]
  have hspan' :
      Submodule.span K (Set.range fun i => (b i : M)) = S.map (LinearMap.applyₗ' K z) := by
    have h := congrArg (Submodule.map (S.map (LinearMap.applyₗ' K z)).subtype) b.span_eq
    rwa [Submodule.map_subtype_top, Submodule.map_span, ← Set.range_comp] at h
  have hspan : ⊤ ≤ Submodule.span K' (Set.range fun i => (b i : M)) := fun y _ => by
    have : Nontrivial M := ⟨z, 0, hz₀⟩
    obtain ⟨g, rfl⟩ := IsSimpleModule.toSpanSingleton_surjective (Module.End K' M) hz₀ y
    have hg : g ∈ Submodule.span K' (S : Set (Module.End K' M)) := hS ▸ trivial
    refine (Submodule.span_le (p := (Submodule.span K' _).comap (LinearMap.applyₗ z))).2
      (fun f hf => ?_) hg
    exact Submodule.span_subset_span K K' _ (hspan'.ge ⟨f, hf, rfl⟩)
  let b' := Basis.mk hli hspan
  have h : finrank K (S.map (LinearMap.applyₗ' K z)) = finrank K' M := by
    rw [finrank_eq_card_basis b', Fintype.card_fin]
  refine ⟨b'.reindex (finCongr h), ?_⟩
  rw [Basis.range_reindex, Basis.coe_mk, hspan']

/-- **Rational forms.** Under these hypotheses, `M` has a form `V` over `K` whose endomorphisms are
the elements of `S`. -/
theorem exists_rationalForm [FiniteDimensional K' M] {S : Submodule K (Module.End K' M)}
    [FiniteDimensional K S] (hS : Submodule.span K' (S : Set (Module.End K' M)) = ⊤)
    (hS' : finrank K S ≤ finrank K' M * finrank K' M) (hmul : ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S)
    {e : Module.End K' M} (he₀ : e ∈ S) {z : M} (hz₀ : z ≠ 0) (hz : e z = z)
    (he : ∀ y, ∃ c : K', e y = c • z) :
    ∃ V : Submodule K M, finrank K V = finrank K' M ∧ Submodule.span K' (V : Set M) = ⊤ ∧
      (∀ f ∈ S, ∀ v ∈ V, f v ∈ V) ∧ ∀ g : Module.End K V, ∃ f ∈ S, ∀ v : V, f v = g v := by
  obtain ⟨b, hb⟩ := exists_basis_span_range_eq hS (by rwa [finrank_linearMap])
    (fun f hf => hmul f hf e he₀) hz₀ hz he
  have hV (f) (hf : f ∈ S) (v) (hv : v ∈ S.map (LinearMap.applyₗ' K z)) :
      f v ∈ S.map (LinearMap.applyₗ' K z) := by
    obtain ⟨g, hg, rfl⟩ := hv
    exact ⟨f * g, hmul f hf g hg, rfl⟩
  have hspan : Submodule.span K' (S.map (LinearMap.applyₗ' K z) : Set M) = ⊤ := by
    rw [← hb, Submodule.span_span_of_tower, b.span_eq]
  have hfin : finrank K (S.map (LinearMap.applyₗ' K z)) = finrank K' M := by
    rw [← hb, finrank_span_eq_card, Fintype.card_fin]
    exact b.linearIndependent.restrict_scalars' K
  refine ⟨_, hfin, hspan, hV, fun g => ?_⟩
  let φ : S →ₗ[K] Module.End K (S.map (LinearMap.applyₗ' K z)) :=
    { toFun := fun f => (f.1.restrictScalars K).restrict (hV f f.2)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hφ : Function.Injective φ := fun f g h => Subtype.ext <| LinearMap.ext_on hspan fun v hv =>
    congrArg Subtype.val (LinearMap.congr_fun h ⟨v, hv⟩)
  have h : finrank K S = finrank K (Module.End K (S.map (LinearMap.applyₗ' K z))) := by
    refine le_antisymm (hS'.trans_eq ?_) ?_
    · rw [finrank_linearMap, hfin]
    · let c := finBasis K S
      have h₁ := congrArg (fun T : Submodule K _ => Submodule.span K' (T : Set (Module.End K' M)))
        (congrArg (Submodule.map S.subtype) c.span_eq)
      rw [Submodule.map_subtype_top, Submodule.map_span, ← Set.range_comp,
        Submodule.span_span_of_tower, hS] at h₁
      rw [finrank_linearMap, hfin, ← finrank_linearMap K' K' M M, ← finrank_top, ← h₁]
      exact (finrank_range_le_card _).trans_eq (Fintype.card_fin _)
  obtain ⟨f, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).1 hφ g
  exact ⟨f, f.2, fun v => rfl⟩

end FurtherNotions.TorusCentre
