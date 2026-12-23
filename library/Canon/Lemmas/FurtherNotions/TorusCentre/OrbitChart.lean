/-
The open orbit of a parabolic subgroup in projective coordinates.
-/
import Canon.Lemmas.SatakeTheory.Parabolic.Connected
import Canon.Lemmas.SatakeTheory.Parabolic.Inner
import Canon.Lemmas.SatakeTheory.Parabolic.Triangular

/-!
# The open cell of a flag variety

Let `P` be the parabolic subgroup of a coweight `l` and `U` the opposite unipotent subgroup.  A
representation with a line of highest weight has the coordinates of this line; those with the first
coordinate invertible are the points of `U`.

## Main results

* `FurtherNotions.TorusCentre.adjoin_eq_top_of_derivations`: homogeneous generators of a positively
  graded Hopf algebra.
* `FurtherNotions.TorusCentre.eq_zero_of_forall_mul`: products of two subgroups are dense.
* `FurtherNotions.TorusCentre.exists_unipotent_mul_attractor`: the open cell.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic

namespace FurtherNotions.TorusCentre

section Graded

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [Bialgebra k H] {X : Type*}
  [AddCommGroup X] [DecidableEq X] {deg : X →+ ℤ} {𝒜 : X → Submodule k H} [GradedAlgebra 𝒜]

/-- Homogeneous functions generate a positively graded algebra, if only the zero tangent vector at
the unit kills them. -/
theorem adjoin_eq_top_of_derivations (hA : IsPositiveGrading deg 𝒜) {ι : Type*} {c : ι → H}
    {d : ι → X} (hc : ∀ i, c i ∈ 𝒜 (d i))
    (h : ∀ f : H →ₗ[k] k, (∀ a b, f (a * b) = Coalgebra.counit a * f b + f a * Coalgebra.counit b) →
      (∀ i, f (c i) = 0) → f = 0) : Algebra.adjoin k (Set.range c) = ⊤ := by
  let S := Algebra.adjoin k (Set.range c)
  -- the homogeneous parts, by induction on the degree
  have key : ∀ (m : ℕ) (x : X), (deg x).toNat ≤ m → 𝒜 x ≤ Subalgebra.toSubmodule S := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro x hm a ha
    by_cases hx : x = 0
    · subst hx
      obtain ⟨r, rfl⟩ := Submodule.mem_one.1 (hA.zero_le ha)
      exact S.algebraMap_mem r
    let N := decomposable 𝒜 x ⊔ Submodule.span k (c '' {i | d i = x})
    have haN : a ∈ N := by
      by_contra haN
      obtain ⟨f, hfa, hf⟩ := Submodule.exists_le_ker_of_notMem haN
      obtain ⟨F, hF⟩ : ∃ F : H →ₗ[k] k, ∀ b, F b = f (GradedAlgebra.proj 𝒜 x b) :=
        ⟨f ∘ₗ GradedAlgebra.proj 𝒜 x, fun _ => rfl⟩
      have hFr (r : k) : F (algebraMap k H r) = 0 := by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, hF, proj_of_mem SetLike.GradedOne.one_mem,
          if_neg (Ne.symm hx), map_zero, smul_zero]
      have h0 : F = 0 := by
        refine h _ (fun b b' => ?_) fun i => ?_
        · induction b using DirectSum.Decomposition.inductionOn 𝒜 with
          | zero => simp
          | add b c hb hc => rw [add_mul, map_add, hb, hc, map_add, map_add]; ring
          | @homogeneous y b =>
          induction b' using DirectSum.Decomposition.inductionOn 𝒜 with
          | zero => simp
          | add b' c hb hc => rw [mul_add, map_add, hb, hc, map_add, map_add]; ring
          | @homogeneous z b' =>
          by_cases hy : y = 0
          · subst hy
            obtain ⟨r, hr⟩ := Submodule.mem_one.1 (hA.zero_le b.2)
            rw [← hr, hFr, zero_mul, add_zero, ← Algebra.smul_def, map_smul,
              Bialgebra.counit_algebraMap, smul_eq_mul]
          by_cases hz : z = 0
          · subst hz
            obtain ⟨r, hr⟩ := Submodule.mem_one.1 (hA.zero_le b'.2)
            rw [← hr, hFr, mul_zero, zero_add, mul_comm, ← Algebra.smul_def, map_smul,
              Bialgebra.counit_algebraMap, smul_eq_mul, mul_comm]
          rw [hA.counit_eq_zero hy b.2, hA.counit_eq_zero hz b'.2, zero_mul, mul_zero, add_zero,
            hF, proj_of_mem (SetLike.GradedMul.mul_mem b.2 b'.2)]
          split_ifs with hyz
          · exact hf (Submodule.mem_sup_left
              (Submodule.subset_span ⟨y, z, hyz, hy, hz, b, b.2, b', b'.2, rfl⟩))
          · exact map_zero f
        · rw [hF, proj_of_mem (hc i)]
          split_ifs with hi
          · exact hf (Submodule.mem_sup_right (Submodule.subset_span ⟨i, hi, rfl⟩))
          · exact map_zero f
      have h1 := LinearMap.congr_fun h0 a
      rw [hF, proj_of_mem ha, if_pos rfl] at h1
      exact hfa h1
    refine (sup_le ?_ ?_ : N ≤ Subalgebra.toSubmodule S) haN
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨y, z, hyz, hy, hz, b, hb, b', hb', rfl⟩
      obtain rfl | hb0 := eq_or_ne b 0
      · rw [zero_mul]
        exact zero_mem _
      obtain rfl | hb0' := eq_or_ne b' 0
      · rw [mul_zero]
        exact zero_mem _
      have h1 := hA.deg_pos hy hb hb0
      have h2 := hA.deg_pos hz hb' hb0'
      have h3 : deg x = deg y + deg z := by rw [← hyz, map_add]
      exact S.mul_mem (ih (deg y).toNat (by omega) y le_rfl hb)
        (ih (deg z).toNat (by omega) z le_rfl hb')
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, -, rfl⟩
      exact Algebra.subset_adjoin ⟨i, rfl⟩
  refine top_unique fun a _ => ?_
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => exact zero_mem S
  | homogeneous a => exact key _ _ le_rfl a.2
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)

end Graded

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} (l : X →+ ℤ) {n : ℕ} (V : WeightRep φ n) (i₀ : Fin n)

/-- The coefficients of a vector generate the functions on the opposite unipotent subgroup, if no
tangent vector kills the line of the vector. -/
theorem adjoin_mk_eq_top (hinj : ∀ ξ ∈ idealLie k (unipotentIdeal (innerAction φ) (-l)),
    (∀ i, PointDerivation.toForm k H ξ (V.c i i₀) = 0) → ξ = 0) :
    Algebra.adjoin k (Set.range fun i =>
      Ideal.Quotient.mk (unipotentIdeal (innerAction φ) (-l)) (V.c i i₀)) = ⊤ := by
  classical
  refine adjoin_eq_top_of_derivations (isPositiveGrading_unipotent (innerAction φ) (-l))
    (d := fun i => V.χ i - V.χ i₀) (fun i => mk_mem_grading _ (c_mem_grading V i i₀)) ?_
  intro f hf h0
  let I := unipotentIdeal (innerAction φ) (-l)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : PointDerivation k H,
      ∀ a, PointDerivation.toForm k H ξ a = f (Ideal.Quotient.mk I a) :=
    ⟨.mk (f ∘ₗ (Ideal.Quotient.mkₐ k I).toLinearMap) fun a b =>
      (congrArg f (map_mul (Ideal.Quotient.mk I) a b)).trans (hf _ _), fun a => rfl⟩
  have hξ0 : ξ = 0 := hinj ξ (fun a ha => by
    rw [hξ, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]) fun i => by rw [hξ, h0]
  refine LinearMap.ext fun a => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact (hξ a).symm.trans (by rw [hξ0, map_zero]; rfl)

/-- If the Lie algebras of two closed subgroups of a connected group add up to the whole one, then
only the zero function vanishes on the products of their points. -/
theorem eq_zero_of_forall_mul [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (I J : Ideal H) [I.IsHopfIdeal k] [J.IsHopfIdeal k]
    (h : ∀ ξ, ∃ η ∈ idealLie k I, ∃ ζ ∈ idealLie k J, η + ζ = ξ) {f : H}
    (hf : ∀ (p : Points k (H ⧸ I) k) (u : Points k (H ⧸ J) k),
      pointHom (subgroupPoints I p * subgroupPoints J u) f = 0) : f = 0 := by
  let b := Module.finBasis k (idealLie k I)
  let c := Module.finBasis k (idealLie k J)
  let K (i : Fin (Module.finrank k (idealLie k I)) ⊕ₗ Fin (Module.finrank k (idealLie k J))) :
      Ideal H := Sum.elim (fun _ => I) (fun _ => J) (ofLex i)
  refine eq_zero_of_forall_mem_pointProd (ι := Fin _ ⊕ₗ Fin _)
    (fun i => Sum.elim (fun i => (b i : PointDerivation k H)) (fun j => c j) (ofLex i)) ?_
    (fun i => {g : H →ₐ[k] k | ∀ a ∈ K i, g a = 0}) ?_
    ((List.finRange _).map (fun i => toLex (.inl i)) ++
      (List.finRange _).map (fun i => toLex (.inr i))) ?_ ?_ fun g hg => ?_
  · refine eq_top_iff.2 fun ξ _ => ?_
    obtain ⟨η, hη, ζ, hζ, rfl⟩ := h ξ
    refine add_mem ?_ ?_
    · rw [← Subtype.coe_mk η hη, ← b.sum_repr ⟨η, hη⟩, AddSubmonoidClass.coe_finsetSum]
      exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨toLex (.inl i), rfl⟩)
    · rw [← Subtype.coe_mk ζ hζ, ← c.sum_repr ⟨ζ, hζ⟩, AddSubmonoidClass.coe_finsetSum]
      exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨toLex (.inr i), rfl⟩)
  · rintro (i | j) n
    · exact pow_mem_pointSpan_of_mem_idealLie I (b i).2 n
    · exact pow_mem_pointSpan_of_mem_idealLie J (c j).2 n
  · refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.2 ((List.sortedLT_finRange _).pairwise.imp
        fun h => Sum.Lex.inl_lt_inl_iff.2 h)
    · exact List.pairwise_map.2 ((List.sortedLT_finRange _).pairwise.imp
        fun h => Sum.Lex.inr_lt_inr_iff.2 h)
    · simp only [List.mem_map]
      rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩
      exact Sum.Lex.inl_lt_inr i j
  · rintro (i | j)
    · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))
    · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange j))
  · rw [List.map_append, List.map_map, List.map_map] at hg
    obtain ⟨p, u, h⟩ := exists_mul_of_mem_pointProd I J _ _ (fun N hN => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hN
      exact fun g hg => hg) (fun N hN => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hN
      exact fun g hg => hg) hg
    exact (congrArg (pointHom · f) h).trans (hf p u)

variable {l V i₀} {J : Set (Fin n)} (hJ : ∀ i ∉ J, ∀ j ∈ J, V.c i j = 0) (h₀ : i₀ ∈ J)
  (hi₀ : ∀ i ∈ J, i ≠ i₀ → l (V.χ i) < l (V.χ i₀)) {R : Type u} [CommRing R] [Algebra k R]

include hJ h₀ hi₀ in
/-- The parabolic subgroup keeps the highest line. -/
theorem mat_eq_zero_of_attractor {p : Points k H R}
    (hp : ∀ a ∈ attractorIdeal (innerAction φ) l, pointHom p a = 0) {i : Fin n} (hi : i ≠ i₀) :
    V.mat p i i₀ = 0 := by
  by_cases h : i ∈ J
  · exact (forall_attractorIdeal_iff_mat V l p).1 hp _ _ (hi₀ i h hi)
  · exact (congrArg _ (hJ i h i₀ h₀)).trans (map_zero (pointHom p))

variable (V) in
/-- The opposite unipotent subgroup has the diagonal entries one. -/
theorem mat_self_of_unipotent {u : Points k H R}
    (hu : ∀ a ∈ unipotentIdeal (innerAction φ) l, pointHom u a = 0) (i : Fin n) :
    V.mat u i i = 1 := by
  have h := hu _ (sub_algebraMap_counit_mem (innerAction φ) l (c_mem_grading V i i)
    (by rw [sub_self, map_zero]))
  rw [map_sub, AlgHom.commutes, V.isComatrix.2, if_pos rfl, map_one, sub_eq_zero] at h
  exact h

include hJ h₀ hi₀ in
/-- The highest column of a product. -/
theorem mat_mul_apply_of_attractor (u : Points k H R) {p : Points k H R}
    (hp : ∀ a ∈ attractorIdeal (innerAction φ) l, pointHom p a = 0) (i : Fin n) :
    V.mat (u * p) i i₀ = V.mat u i i₀ * V.mat p i₀ i₀ := by
  rw [V.mat_mul, Matrix.mul_apply]
  exact Finset.sum_eq_single i₀ (fun j _ hj => by
    rw [mat_eq_zero_of_attractor hJ h₀ hi₀ hp hj, mul_zero]) (by simp)

include hJ h₀ hi₀ in
/-- A point of the parabolic subgroup has an invertible highest coefficient. -/
theorem isUnit_mat_of_attractor {p : Points k H R}
    (hp : ∀ a ∈ attractorIdeal (innerAction φ) l, pointHom p a = 0) : IsUnit (V.mat p i₀ i₀) := by
  have h := mat_mul_apply_of_attractor hJ h₀ hi₀ p⁻¹ hp i₀
  rw [inv_mul_cancel, V.mat_one, Matrix.one_apply_eq] at h
  exact IsUnit.of_mul_eq_one_right _ h.symm

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hinj : ∀ ξ ∈ idealLie k (unipotentIdeal (innerAction φ) (-l)),
    (∀ i, PointDerivation.toForm k H ξ (V.c i i₀) = 0) → ξ = 0)

include hJ h₀ hi₀ hinj in
/-- **The open cell.**  A point whose highest coefficient is invertible is the product of a point of
the opposite unipotent subgroup and a point of the parabolic subgroup. -/
theorem exists_unipotent_mul_attractor {g : Points k H R} (hg : IsUnit (V.mat g i₀ i₀)) :
    ∃ u p : Points k H R, (∀ a ∈ unipotentIdeal (innerAction φ) (-l), pointHom u a = 0) ∧
      (∀ a ∈ attractorIdeal (innerAction φ) l, pointHom p a = 0) ∧ u * p = g := by
  let I := unipotentIdeal (innerAction φ) (-l)
  let P := attractorIdeal (innerAction φ) l
  let c := V.c i₀ i₀
  let L := Localization.Away c
  -- functions on the cell are zero if they vanish on the products
  have key (x : L) (hx : ∀ (e : L →ₐ[k] k) (u p : Points k H k), (∀ a ∈ I, pointHom u a = 0) →
      (∀ a ∈ P, pointHom p a = 0) → (∀ f, e (algebraMap H L f) = pointHom (u * p) f) →
        e x = 0) : x = 0 := by
    obtain ⟨f, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers c) x
    suffices h : f = 0 by rw [h, IsLocalization.mk'_zero]
    refine eq_zero_of_forall_mul (k := k) I P (fun ξ => ?_) fun u p => ?_
    · obtain ⟨η, hη, ζ, hζ, h⟩ := exists_add_eq_of_attractor (innerAction φ) l ξ
      exact ⟨ζ, hζ, η, hη, by rw [add_comm, h]⟩
    have hu (a) (ha : a ∈ I) : pointHom (subgroupPoints I u) a = 0 := subgroupPoints_vanish I u ha
    have hp (a) (ha : a ∈ P) : pointHom (subgroupPoints P p) a = 0 := subgroupPoints_vanish P p ha
    generalize subgroupPoints I u = u at hu ⊢
    generalize subgroupPoints P p = p at hp ⊢
    have hz : IsUnit (pointHom (u * p) c) := by
      change IsUnit (V.mat (u * p) i₀ i₀)
      rw [mat_mul_apply_of_attractor hJ h₀ hi₀ u hp, mat_self_of_unipotent V hu, one_mul]
      exact isUnit_mat_of_attractor hJ h₀ hi₀ hp
    let e : L →ₐ[k] k := IsLocalization.liftAlgHom (M := Submonoid.powers c)
      (f := pointHom (u * p)) (by
        rintro ⟨_, m, rfl⟩
        exact (map_pow (pointHom (u * p)) c m) ▸ hz.pow m)
    have he (f : H) : e (algebraMap H L f) = pointHom (u * p) f := IsLocalization.lift_eq _ f
    rw [← he, ← IsLocalization.mk'_spec L f s, map_mul, hx e _ _ hu hp he, zero_mul]
  let F : MvPolynomial (Fin n) k →ₐ[k] H ⧸ I :=
    MvPolynomial.aeval fun i => Ideal.Quotient.mk I (V.c i i₀)
  have hF : Function.Surjective F := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
    exact adjoin_mk_eq_top l V i₀ hinj
  let G : MvPolynomial (Fin n) k →ₐ[k] L :=
    MvPolynomial.aeval fun i => algebraMap H L (V.c i i₀) * IsLocalization.Away.invSelf c
  have hG (e : L →ₐ[k] k) (u p : Points k H k) (hu : ∀ a ∈ I, pointHom u a = 0)
      (hp : ∀ a ∈ P, pointHom p a = 0) (he : ∀ f, e (algebraMap H L f) = pointHom (u * p) f) :
      e.comp G = (Ideal.Quotient.liftₐ I (pointHom u) hu).comp F := by
    have h1 (i : Fin n) : e (algebraMap H L (V.c i i₀)) = V.mat u i i₀ * V.mat p i₀ i₀ :=
      (he _).trans (mat_mul_apply_of_attractor hJ h₀ hi₀ u hp i)
    have h2 : V.mat p i₀ i₀ * e (IsLocalization.Away.invSelf c) = 1 := by
      have h := h1 i₀
      rw [mat_self_of_unipotent V hu, one_mul] at h
      rw [← h, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_mul,
      h1, mul_assoc, h2, mul_one]
    rfl
  have hker (q) (hq : q ∈ RingHom.ker F) : G q = 0 := key _ fun e u p hu hp he =>
    (DFunLike.congr_fun (hG e u p hu hp he) q).trans ((congrArg _ hq).trans (map_zero _))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : H ⧸ I →ₐ[k] L, ψ.comp F = G :=
    ⟨(Ideal.Quotient.liftₐ (RingHom.ker F) G hker).comp
      (Ideal.quotientKerAlgEquivOfSurjective hF).symm.toAlgHom, AlgHom.ext fun q =>
        congrArg (Ideal.Quotient.liftₐ (RingHom.ker F) G hker)
          ((Ideal.quotientKerAlgEquivOfSurjective hF).symm_apply_apply (Ideal.Quotient.mk _ q))⟩
  let u₁ : Points k H L := subgroupPoints I (Points.ofAlgHom k (H ⧸ I) ψ)
  let g₁ : Points k H L := Points.ofAlgHom k H (IsScalarTower.toAlgHom k H L)
  have hp₁ (a) (ha : a ∈ P) : pointHom (u₁⁻¹ * g₁) a = 0 := by
    refine key _ fun e u p hu hp he => ?_
    have h1 : e.comp ψ = Ideal.Quotient.liftₐ I (pointHom u) hu := by
      rw [← AlgHom.cancel_right hF, AlgHom.comp_assoc, hψ, hG e u p hu hp he]
    have h2 : pointsMap k H e u₁ = u := Units.ext (WithConv.ofConv_injective (AlgHom.ext fun f =>
      DFunLike.congr_fun h1 (Ideal.Quotient.mk I f)))
    have h3 : pointsMap k H e g₁ = u * p := Units.ext (WithConv.ofConv_injective (AlgHom.ext he))
    have h4 : pointsMap k H e (u₁⁻¹ * g₁) = p := by
      rw [map_mul, map_inv, h2, h3, inv_mul_cancel_left]
    exact (congrArg (pointHom · a) h4).trans (hp a ha)
  let θ : L →ₐ[k] R := IsLocalization.liftAlgHom (M := Submonoid.powers c) (f := pointHom g) (by
    rintro ⟨_, m, rfl⟩
    exact (map_pow (pointHom g) c m) ▸ hg.pow m)
  have hu₁ (a) (ha : a ∈ I) : pointHom u₁ a = 0 := subgroupPoints_vanish I _ ha
  refine ⟨pointsMap k H θ u₁, pointsMap k H θ (u₁⁻¹ * g₁), fun a ha => ?_, fun a ha => ?_, ?_⟩
  · change θ (pointHom u₁ a) = 0
    rw [hu₁ a ha, map_zero]
  · change θ (pointHom (u₁⁻¹ * g₁) a) = 0
    rw [hp₁ a ha, map_zero]
  · rw [← map_mul, mul_inv_cancel_left]
    exact Units.ext (WithConv.ofConv_injective (AlgHom.ext fun f => IsLocalization.lift_eq _ f))

end FurtherNotions.TorusCentre

end
