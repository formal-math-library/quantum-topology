/-
Parabolic subalgebras of split groups over fields that need not be algebraically closed.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.FieldExtension
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.SpanDimension
import Canon.Lemmas.FurtherNotions.Ramanathan.CocharacterGrading
import Canon.Lemmas.FurtherNotions.Ramanathan.ParabolicSubalgebra
import Canon.Lemmas.FurtherNotions.Ramanathan.RationalPoint
import Canon.Lemmas.FurtherNotions.Ramanathan.TraceExtension

/-!
# Parabolic subalgebras of split groups

Let `G` be a connected reductive group with a split maximal torus over a field `k` of characteristic
zero, with dense points over `k`, and let the trace form of a representation of its Lie algebra be
non-degenerate.  A subalgebra that contains its orthogonal, by nilpotent elements, is a conjugate
under `G(k)` of the Lie algebra of a standard parabolic subgroup.  This holds over an algebraic
closure; since the points over `k` are dense, the subalgebra is a complement of a conjugate of the
negative part of a cocharacter over `k`, and such subalgebras are conjugate to the non-negative
part.

See more: Borel and Tits, *Groupes réductifs*, 4.13.

## Main results

* `HopfAlgebra.RootDecomposition.exists_isCompl_map_rootSpan`: complements over the small field.
* `HopfAlgebra.RootDecomposition.exists_eq_map_torusRootSpan`: the theorem.
-/

noncomputable section

open CurveTorsor Module RootPairing WithConv
open scoped TensorProduct

universe u v

namespace HopfAlgebra.RootDecomposition

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι : Type v} [Finite ι] {Y : Type u} [AddCommGroup Y]
  {R : RootDatum ι X Y} (D : RootDecomposition φ R)
  {Ω : Type u} [Field Ω] [Algebra k Ω]

variable (Ω) in
omit [CharZero k] [Algebra.FiniteType k H] in
/-- Extension of the field keeps the dimension of a subspace of the Lie algebra. -/
theorem finrank_span_extend [FiniteDimensional k (PointDerivation k H)]
    (W : Submodule k (PointDerivation k H)) :
    finrank Ω (Submodule.span Ω (extend Ω '' (W : Set (PointDerivation k H)))) = finrank k W := by
  let b := finBasis k W
  have hb : LinearIndependent k fun i ↦ (b i : PointDerivation k H) :=
    b.linearIndependent.map' W.subtype W.ker_subtype
  have h : Submodule.span Ω (extend Ω '' (W : Set (PointDerivation k H))) =
      Submodule.span Ω (Set.range fun i ↦ extend Ω (b i : PointDerivation k H)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨w, hw, rfl⟩
      have hw' : (⟨w, hw⟩ : W) ∈ Submodule.span k (Set.range b) := b.span_eq ▸ Submodule.mem_top
      have key (w : W) (h : w ∈ Submodule.span k (Set.range b)) :
          extend Ω (w : PointDerivation k H) ∈
            Submodule.span Ω (Set.range fun i ↦ extend Ω (b i : PointDerivation k H)) := by
        induction h using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨i, rfl⟩ := hx
          exact Submodule.subset_span ⟨i, rfl⟩
        | zero =>
          rw [ZeroMemClass.coe_zero, ← zero_smul k (0 : PointDerivation k H), extend_smul, map_zero,
            zero_smul]
          exact zero_mem _
        | add x y _ _ hx hy => rw [Submodule.coe_add, extend_add]; exact add_mem hx hy
        | smul c x _ hx => rw [Submodule.coe_smul, extend_smul]; exact Submodule.smul_mem _ _ hx
      exact key ⟨w, hw⟩ hw'
    · rintro _ ⟨i, rfl⟩
      exact ⟨_, (b i).2, rfl⟩
  rw [h, finrank_span_eq_card (linearIndependent_extend Ω hb), Fintype.card_fin]

/-- **Complements over the smaller field.** -/
theorem exists_isCompl_map_rootSpan (hH : ∀ a : H, a ≠ 0 → ∃ p : H →ₐ[k] k, p a ≠ 0)
    {q : Submodule k (PointDerivation k H)} {l : X →+ ℤ} {g : WithConv (Ω ⊗[k] H →ₐ[Ω] Ω)}
    (hg : Submodule.span Ω (extend Ω '' (q : Set (PointDerivation k H))) =
      ((D.extension Ω).torusRootSpan {i | 0 ≤ l (R.root i)}).map
        (lieAdjointRepresentation Ω (Ω ⊗[k] H) g)) :
    ∃ p : WithConv (H →ₐ[k] k), IsCompl q
      ((D.rootSpan {i | l (R.root i) < 0}).map (lieAdjointRepresentation k H p)) := by
  classical
  have := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have := Fintype.ofFinite ι
  let I := {i // l (R.root i) < 0}
  let Ad := lieAdjointRepresentation Ω (Ω ⊗[k] H)
  -- the coordinates along the root vectors
  let T := LinearEquiv.ofBijective _ (D.extension Ω).bijective_coprod
  let c : PointDerivation Ω (Ω ⊗[k] H) →ₗ[Ω] ι → Ω := LinearMap.snd _ _ _ ∘ₗ T.symm.toLinearMap
  have hc (m : X →+ Ω) (w : ι → Ω) : c (torusLie (extensionTorus Ω φ) m +
      ∑ i, w i • (D.extension Ω).rootVec i) = w := by
    have h : T (m, w) = torusLie (extensionTorus Ω φ) m + ∑ i, w i • (D.extension Ω).rootVec i := by
      simp [T, Fintype.linearCombination_apply, torusLieHom_apply]
    rw [← h]
    simp [c]
  have hroot (i : ι) : c (extend Ω (D.rootVec i)) = Pi.single i 1 := by
    have h := hc 0 (Pi.single i 1)
    rwa [← torusLieHom_apply, map_zero, zero_add, Finset.sum_eq_single i (fun j _ hj ↦ by
      rw [Pi.single_eq_of_ne hj, zero_smul]) fun hi ↦ absurd (Finset.mem_univ i) hi,
      Pi.single_eq_same, one_smul] at h
  choose b hb using fun j : I ↦ PointDerivation.exists_toForm_eq
    (LinearMap.proj j.1 ∘ₗ c ∘ₗ Ad g⁻¹ : Module.Dual Ω (PointDerivation Ω (Ω ⊗[k] H)))
  let N : Matrix I I (Ω ⊗[k] H) := .of fun j i ↦ adjointCoefficient (extend Ω (D.rootVec i)) (b j)
  have hN (h : WithConv (Ω ⊗[k] H →ₐ[Ω] Ω)) (j i : I) :
      h.ofConv (N j i) = c (Ad g⁻¹ (Ad h (extend Ω (D.rootVec i)))) j :=
    (apply_adjointCoefficient _ _ _).trans (hb j _)
  have hdet : N.det ≠ 0 := fun h0 ↦ by
    have h1 : g.ofConv.mapMatrix N = 1 := by
      ext j i
      rw [AlgHom.mapMatrix_apply, Matrix.map_apply, hN, Representation.inv_self_apply, hroot,
        Matrix.one_apply, Pi.single_apply]
      exact if_congr Subtype.ext_iff.symm rfl rfl
    have h2 := AlgHom.map_det g.ofConv N
    rw [h0, map_zero, h1, Matrix.det_one] at h2
    exact zero_ne_one h2
  obtain ⟨p, hp⟩ := exists_rationalPoint_apply_ne_zero Ω hH hdet
  have hq (z : PointDerivation k H) (hz : z ∈ q) (j : I) : c (Ad g⁻¹ (extend Ω z)) j = 0 := by
    have h : extend Ω z ∈ ((D.extension Ω).torusRootSpan {i | 0 ≤ l (R.root i)}).map (Ad g) :=
      hg ▸ Submodule.subset_span ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwz⟩ := h
    rw [← hwz, Representation.inv_self_apply]
    refine (sup_le ?_ (Submodule.span_le.2 ?_) : (D.extension Ω).torusRootSpan
      {i | 0 ≤ l (R.root i)} ≤ LinearMap.ker (LinearMap.proj j.1 ∘ₗ c)) hw
    · rintro _ ⟨m, rfl⟩
      have h := hc m 0
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at h
      exact congrFun h j.1
    · rintro _ ⟨i, hi, rfl⟩
      refine (congrFun (hroot i) j.1).trans (Pi.single_eq_of_ne (fun h ↦ ?_) _)
      exact (h ▸ j.2).not_ge hi
  have hdis : Disjoint q ((D.rootSpan {i | l (R.root i) < 0}).map
      (lieAdjointRepresentation k H p)) := by
    refine Submodule.disjoint_def.2 fun z hz ⟨w, hw, hwz⟩ ↦ ?_
    obtain ⟨t, rfl⟩ : ∃ t : I → k, ∑ i, t i • D.rootVec i = w := by
      rw [rootSpan, Set.image_eq_range] at hw
      exact (Submodule.mem_span_range_iff_exists_fun k).1 hw
    have hz' : extend Ω z = ∑ i, algebraMap k Ω (t i) •
        Ad (rationalPoint Ω p) (extend Ω (D.rootVec i)) := by
      rw [← hwz, map_sum]
      refine (map_sum (AddMonoidHom.mk' (extend Ω) (extend_add Ω)) _ _).trans
        (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [map_smul]
      exact (extend_smul Ω _ _).trans (congrArg _ (adjoint_rationalPoint Ω p _).symm)
    have ht : (fun i ↦ algebraMap k Ω (t i)) = 0 := by
      refine Matrix.eq_zero_of_mulVec_eq_zero (M := (rationalPoint Ω p).ofConv.mapMatrix N)
        (by rwa [← AlgHom.map_det]) (funext fun j ↦ ?_)
      rw [Pi.zero_apply, ← hq z hz j, hz', map_sum, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, ← hN]
      rfl
    have ht' (i : I) : t i = 0 := (map_eq_zero _).1 (congrFun ht i)
    rw [← hwz, Finset.sum_eq_zero fun i _ ↦ by rw [ht', zero_smul], map_zero]
  refine ⟨p, hdis, codisjoint_iff.2 (Submodule.eq_top_of_disjoint _ _ ?_ hdis)⟩
  have hmap {K A : Type u} [Field K] [CommRing A] [HopfAlgebra K A] (h : WithConv (A →ₐ[K] K))
      (W : Submodule K (PointDerivation K A)) :
      finrank K (W.map (lieAdjointRepresentation K A h)) = finrank K W :=
    (Submodule.equivMapOfInjective _ (Function.LeftInverse.injective
      (Representation.inv_self_apply (lieAdjointRepresentation K A) h)) W).finrank_eq.symm
  rw [← finrank_span_extend Ω q, hg, hmap, hmap, finrank_torusRootSpan, ← D.finrank_torusRootSpan,
    Submodule.finrank_add_eq_of_isCompl (D.isCompl_torusRootSpan_rootSpan l)]

variable [R.IsReduced] [IsAlgClosed Ω] [ConnectedSpace (PrimeSpectrum (Ω ⊗[k] H))] {V : Type*}
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {f : PointDerivation k H →ₗ⁅k⁆ Module.End k V}

include Ω in
/-- **Parabolic subalgebras of a split group.** Let the trace form of a representation be
non-degenerate.  A subalgebra that contains its orthogonal, and whose orthogonal acts by nilpotent
endomorphisms, is conjugate to the span of the torus and the roots on which some cocharacter is
non-negative. -/
theorem exists_eq_map_torusRootSpan (hH : ∀ a : H, a ≠ 0 → ∃ p : H →ₐ[k] k, p a ≠ 0)
    (hf : ∀ x, (∀ y, LinearMap.trace k V (f x * f y) = 0) → x = 0)
    {q : LieSubalgebra k (PointDerivation k H)}
    (hq : ∀ x, (∀ y ∈ q, LinearMap.trace k V (f x * f y) = 0) → x ∈ q ∧ IsNilpotent (f x)) :
    ∃ (g : WithConv (H →ₐ[k] k)) (l : X →+ ℤ), q.toSubmodule =
      (D.torusRootSpan {i | 0 ≤ l (R.root i)}).map (lieAdjointRepresentation k H g) := by
  have := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain ⟨f', hf'⟩ := f.exists_baseChange Ω
  let E := extendEquiv (k := k) (H := H) Ω
  have hE (x) : E (1 ⊗ₜ x) = extend Ω x := extendLinearEquiv_tmul Ω x
  have hE' (x) : E.symm (extend Ω x) = 1 ⊗ₜ x := by rw [← hE, LieEquiv.symm_apply_apply]
  let F := f'.comp E.symm.toLieHom
  have hF (x) : F x = f' (E.symm x) := rfl
  have : FiniteDimensional k (PointDerivation k H) := .of_injective f.toLinearMap
    ((injective_iff_map_eq_zero f).2 fun x hx ↦ hf x fun y ↦ by rw [hx, zero_mul, map_zero])
  -- orthogonals over the larger field
  have horth (W : Set (PointDerivation k H)) (x) (hx : ∀ y ∈ W,
      LinearMap.trace Ω (Ω ⊗[k] V) (F x * F (extend Ω y)) = 0) :
      E.symm x ∈ Submodule.span Ω ((fun z ↦ (1 : Ω) ⊗ₜ[k] z) ''
        {z | ∀ y ∈ W, LinearMap.trace k V (f z * f y) = 0}) :=
    LieHom.mem_span_of_forall_trace_eq_zero hf' fun y hy ↦ by
      rw [← hE']
      exact hx y hy
  let qΩ : LieSubalgebra Ω (PointDerivation Ω (Ω ⊗[k] H)) :=
    { Submodule.span Ω (extend Ω '' (q : Set (PointDerivation k H))) with
      lie_mem' := fun {x y} hx hy ↦ by
        change x ∈ Submodule.span _ _ at hx
        change y ∈ Submodule.span _ _ at hy
        change _ ∈ Submodule.span _ _
        induction hx using Submodule.span_induction with
        | zero => rw [zero_lie]; exact zero_mem _
        | add x z _ _ hx hz => rw [add_lie]; exact add_mem hx hz
        | smul c x _ hx => rw [smul_lie]; exact Submodule.smul_mem _ c hx
        | mem x hx =>
          induction hy using Submodule.span_induction with
          | zero => rw [lie_zero]; exact zero_mem _
          | add y z _ _ hy hz => rw [lie_add]; exact add_mem hy hz
          | smul c y _ hy => rw [lie_smul]; exact Submodule.smul_mem _ c hy
          | mem y hy =>
            obtain ⟨x, hx, rfl⟩ := hx
            obtain ⟨y, hy, rfl⟩ := hy
            rw [← extend_lie]
            exact Submodule.subset_span ⟨_, q.lie_mem hx hy, rfl⟩ }
  let n : LieSubalgebra k (PointDerivation k H) :=
    { carrier := {x | ∀ y ∈ q, LinearMap.trace k V (f x * f y) = 0}
      add_mem' := fun hx hz y hy ↦ by rw [map_add, add_mul, map_add, hx y hy, hz y hy, add_zero]
      zero_mem' := fun y _ ↦ by rw [map_zero, zero_mul, map_zero]
      smul_mem' := fun c x hx y hy ↦ by
        rw [map_smul, smul_mul_assoc, map_smul, hx y hy, smul_zero]
      lie_mem' := fun {x z} hx hz y hy ↦ by
        have h := hx _ (q.lie_mem (hq z hz).1 hy)
        rw [LieHom.map_lie, Ring.lie_def, mul_sub, map_sub, sub_eq_zero] at h
        rw [LieHom.map_lie, Ring.lie_def, sub_mul, map_sub, sub_eq_zero, mul_assoc, h, mul_assoc,
          LinearMap.trace_mul_comm k (f z), mul_assoc] }
  obtain ⟨g, l, hgl⟩ := (D.extension Ω).exists_eq_torusRootSpan (f := F) (q := qΩ)
    (fun x hx ↦ by
      have h0 : Submodule.span Ω ((fun z ↦ (1 : Ω) ⊗ₜ[k] z) ''
          {z | ∀ y ∈ Set.univ, LinearMap.trace k V (f z * f y) = 0}) ≤ ⊥ := Submodule.span_le.2 (by
        rintro _ ⟨z, hz, rfl⟩
        rw [hf z fun y ↦ hz y trivial]
        exact TensorProduct.tmul_zero _ _)
      have h := (Submodule.mem_bot Ω).1 (h0 (horth Set.univ x fun y _ ↦ hx _))
      rw [← LieEquiv.apply_symm_apply E x, h, map_zero])
    fun x hx ↦ by
      have h := horth q x fun y hy ↦ hx _ (Submodule.subset_span ⟨y, hy, rfl⟩)
      refine ⟨?_, LieHom.isNilpotent_of_mem_span hf' (n := n) (fun x hx ↦ (hq x hx).2) h⟩
      have h1 := Submodule.mem_map_of_mem (f := E.toLieHom.toLinearMap) h
      rw [Submodule.map_span] at h1
      rw [← LieEquiv.apply_symm_apply E x]
      refine Submodule.span_mono ?_ h1
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, (hq z hz).1, (hE z).symm⟩
  rw [torusRootSpan_comp] at hgl
  obtain ⟨p, hp⟩ := D.exists_isCompl_map_rootSpan hH hgl
  let Ad := lieAdjointRepresentation k H
  let q' : LieSubalgebra k (PointDerivation k H) :=
    { q.toSubmodule.map (Ad p⁻¹) with
      lie_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨⁅x, y⁆, q.lie_mem hx hy, PointDerivation.adjoint_bracket _ _ _⟩ }
  obtain ⟨g', hg'⟩ := D.exists_map_eq_torusRootSpan l (q := q') ⟨Submodule.disjoint_def.2 (by
    rintro _ ⟨x, hx, rfl⟩ hx'
    have h := Submodule.disjoint_def.1 hp.disjoint x hx ⟨_, hx', Representation.self_inv_apply ..⟩
    rw [h, map_zero]), codisjoint_iff_le_sup.2 fun x _ ↦ by
      obtain ⟨y, hy, _, ⟨w, hw, rfl⟩, h⟩ := Submodule.mem_sup.1
        (hp.sup_eq_top.ge (Submodule.mem_top (x := Ad p x)))
      refine Submodule.mem_sup.2 ⟨_, ⟨y, hy, rfl⟩, w, hw, ?_⟩
      rw [← Representation.inv_self_apply Ad p w, ← map_add, h, Representation.inv_self_apply]⟩
  refine ⟨p * g', l, ?_⟩
  rw [map_mul, Module.End.mul_eq_comp, Submodule.map_comp, ← hg']
  change _ = (q.toSubmodule.map (Ad p⁻¹)).map (Ad p)
  rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]
  exact (Submodule.map_id _).symm

end HopfAlgebra.RootDecomposition
