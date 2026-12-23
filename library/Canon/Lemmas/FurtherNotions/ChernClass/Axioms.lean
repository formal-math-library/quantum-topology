/-
Chern classes from their axioms.
-/
import Canon.Lemmas.FreeFermion.ComplexBundlePhases
import Canon.Lemmas.GromovWitten.ChernClass.Transport
import Canon.Lemmas.FurtherNotions.ChernClass.CompletionCompact
import Canon.Lemmas.FurtherNotions.ChernClass.Coordinates
import Canon.Lemmas.FurtherNotions.ChernClass.LineField
import Canon.Lemmas.SingularCohomology.Chains

/-!
# Chern classes from their axioms

Hirzebruch's axioms of Chern classes ask for natural classes of complex vector bundles, with the
product formula for sums and a given value on the tautological line bundles.  Classes with these
properties are the Chern classes in the sense of Grothendieck: the pull-back of `V ⊕ ℂ` to the
projective bundle `P(V ⊕ ℂ)` is the sum of the tautological line, whose first class is `-ζ`, and of
a bundle of the rank of `V`, so that the class of degree `r + 1` of the latter is zero.

## Main definitions

* `FurtherNotions.ChernClass.IsChernTheory`: the axioms.

## Main results

* `FurtherNotions.ChernClass.IsChernTheory.isChernClasses`: the axioms determine the Chern classes.
-/

open AlgebraicTopology Bundle FreeFermion GromovWitten Matrix ModuliIntersectionData
  ProjectiveCompletion StableMappingClass Topology

noncomputable section

namespace FurtherNotions.ChernClass

/-- The coefficients of a product with a factor `1 - ζ`. -/
theorem sum_mul_pow_eq {R : Type*} [Ring R] {a m : ℕ → R} {ζ : R} (h0 : a 0 = m 0)
    (h : ∀ k, a (k + 1) = m (k + 1) - m k * ζ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), a j * ζ ^ (k - j) = m k := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    have h1 : ∑ j ∈ Finset.range (k + 1), a j * ζ ^ (k + 1 - j) = m k * ζ := by
      rw [← ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Nat.succ_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), pow_succ, mul_assoc]
    rw [Finset.sum_range_succ, h1, h, Nat.sub_self, pow_zero, mul_one, add_sub_cancel]

section Fields

variable {X : Type} [TopologicalSpace X] {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m]

instance {P : X → Matrix n n ℂ} {hc : Continuous P} {hP : ∀ x, P x * P x = P x} {x : X} :
    Module.Finite ℂ ((rangeBundle P hc hP).E x) :=
  inferInstanceAs (Module.Finite ℂ (LinearMap.range (P x).mulVecLin))

/-- Continuous fields of matrices that are inverse on the ranges of two fields of idempotents are
isomorphisms of the bundles. -/
theorem isomorphic_rangeBundle {P : X → Matrix n n ℂ} {Q : X → Matrix m m ℂ} {hc : Continuous P}
    {hP : ∀ x, P x * P x = P x} {hc' : Continuous Q} {hQ : ∀ x, Q x * Q x = Q x}
    {A : X → Matrix m n ℂ} {C : X → Matrix n m ℂ} (hA : Continuous A) (hC : Continuous C)
    (h1 : ∀ x, Q x * A x = A x) (h2 : ∀ x, P x * C x = C x) (h3 : ∀ x, C x * A x = P x)
    (h4 : ∀ x, A x * C x = Q x) :
    (rangeBundle P hc hP).Isomorphic (rangeBundle Q hc' hQ) := by
  have hd := rangeBundle_isInducing (hc := hc) (hP := hP)
  have hd' := rangeBundle_isInducing (hc := hc') (hP := hQ)
  exact ⟨fun x => rangeEquiv (h1 x) (h2 x) (h3 x) (h4 x),
    hd'.continuous_iff.2 ((continuous_fst.comp hd.continuous).prodMk
      ((hA.comp (continuous_fst.comp hd.continuous)).matrix_mulVec
        (continuous_snd.comp hd.continuous))),
    hd.continuous_iff.2 ((continuous_fst.comp hd'.continuous).prodMk
      ((hC.comp (continuous_fst.comp hd'.continuous)).matrix_mulVec
        (continuous_snd.comp hd'.continuous)))⟩

/-- The bundle of a sum of two orthogonal fields of idempotents is the sum of the bundles. -/
theorem isomorphic_rangeBundle_add {P Q S : X → Matrix n n ℂ} {hc : Continuous P}
    {hP : ∀ x, P x * P x = P x} {hc' : Continuous Q} {hQ : ∀ x, Q x * Q x = Q x}
    {hs : Continuous S} {hS : ∀ x, S x * S x = S x} (hPQ : ∀ x, P x * Q x = 0)
    (hQP : ∀ x, Q x * P x = 0) (h : ∀ x, P x + Q x = S x) : (rangeBundle S hs hS).Isomorphic
      ((rangeBundle P hc hP).whitneySum (rangeBundle Q hc' hQ)) := by
  have hb : Continuous fun x => fromBlocks (P x) 0 0 (Q x) := hc.matrix_fromBlocks continuous_const
    continuous_const hc'
  have hB : ∀ x, fromBlocks (P x) 0 0 (Q x) * fromBlocks (P x) 0 0 (Q x) =
      fromBlocks (P x) 0 0 (Q x) := fun x => by simp [fromBlocks_multiply, hP, hQ]
  refine (ComplexVectorBundle.isoSetoid X).trans (isomorphic_rangeBundle (hc' := hb) (hQ := hB)
    (A := fun x => fromRows (P x) (Q x)) (C := fun x => fromCols (P x) (Q x)) ?_ ?_ ?_ ?_ ?_ ?_)
    ⟨fun x => rangeSumEquiv x, continuous_rangeSumEquiv.1, continuous_rangeSumEquiv.2⟩
  · exact continuous_matrix fun i j => i.rec (fun i => hc.matrix_elem i j)
      fun i => hc'.matrix_elem i j
  · exact continuous_matrix fun i j => j.rec (fun j => hc.matrix_elem i j)
      fun j => hc'.matrix_elem i j
  · exact fun x => by rw [fromBlocks_mul_fromRows]; simp [hP, hQ]
  · exact fun x => by rw [mul_fromCols, ← h]; simp [Matrix.add_mul, hP, hQ, hPQ, hQP]
  · exact fun x => by rw [fromCols_mul_fromRows, hP, hQ, h]
  · exact fun x => by rw [fromRows_mul_fromCols, hP, hQ, hPQ, hQP]

end Fields

/-- A complex vector bundle of constant rank. -/
theorem isComplexOrbibundle_complexVectorBundle {B : Type} [TopologicalSpace B] [T2Space B]
    (ξ : ComplexVectorBundle B) {r : ℕ} (hr : ∀ b, Module.finrank ℂ (ξ.E b) = r)
    [MulAction ℂ (TotalSpace ℂ ξ.E)]
    (hξ : ∀ (t : ℂ) (x : TotalSpace ℂ ξ.E), t • x = ⟨x.proj, t • x.2⟩) :
    IsComplexOrbibundle ⟨TotalSpace.proj, ξ.continuous_proj⟩ r := by
  refine .of_trivialisations (E := ξ.E) (fun b => .mk b) fun b => ?_
  obtain ⟨k, U, f, g, hU, hb, hfg, hgf, -, hg, hf⟩ := exists_frame ξ b
  let L (u : B) (hu : u ∈ U) : (Fin k → ℂ) ≃ₗ[ℂ] ξ.E u :=
    .ofLinearMap (f u) (g u) (LinearMap.ext (hfg u hu)) (LinearMap.ext (hgf u hu))
  obtain rfl : k = r := by rw [← hr b, ← (L b hb).finrank_eq, Module.finrank_fin_fun]
  have hc : Continuous fun q : U × (Fin k → ℂ) => (⟨q.1, f q.1 q.2⟩ : TotalSpace ℂ ξ.E) :=
    hf.comp_continuous (f := fun q : U × (Fin k → ℂ) => ((q.1 : B), q.2)) (by fun_prop)
      fun q => ⟨q.1.2, trivial⟩
  let e : U × (Fin k → ℂ) ≃ₜ (TotalSpace.proj ⁻¹' U : Set (TotalSpace ℂ ξ.E)) :=
    { toFun q := ⟨⟨q.1, f q.1 q.2⟩, q.1.2⟩
      invFun x := (⟨x.1.proj, x.2⟩, g x.1.proj x.1.2)
      left_inv q := Prod.ext rfl (hgf _ q.1.2 _)
      right_inv x := Subtype.ext (congrArg (TotalSpace.mk x.1.proj) (hfg _ x.2 _))
      continuous_toFun := hc.subtype_mk _
      continuous_invFun := ((ξ.continuous_proj.comp continuous_subtype_val).subtype_mk _).prodMk
        (hg.comp_continuous continuous_subtype_val fun x => x.2) }
  refine ⟨U, hU, hb, ⟨_, hc⟩, (hU.preimage ξ.continuous_proj).isOpenMap_subtype_val.comp
    e.isOpenMap, ?_, fun _ _ => rfl, fun a u y => ?_, Subtype.val_injective.comp e.injective,
    fun u => ⟨L u u.2, fun _ => rfl⟩⟩
  · exact (Set.range_comp Subtype.val e).trans (by
      rw [e.range_coe, Set.image_univ, Subtype.range_coe]
      rfl)
  · exact (congrArg (TotalSpace.mk _) ((f u).map_smul a y)).trans (hξ a ⟨u, f u y⟩).symm

/-- The projective space of `ℂⁿ ⊕ ℂ` is a closed subspace of itself. -/
theorem isClosedEmbedding_unit_prod {n : Type} :
    IsClosedEmbedding fun x : n → ℂ => (PUnit.unit.{1}, x) :=
  (Homeomorph.punitProd _).symm.isClosedEmbedding

instance {n : Type} [Fintype n] : CompactSpace (ProjectiveCompletion (n → ℂ)) :=
  compactSpace_completion (.const _ PUnit.unit.{1}) (.id _) (fun _ _ => rfl) (fun _ _ => rfl)
    isClosedEmbedding_unit_prod

instance {n : Type} [Fintype n] : T2Space (ProjectiveCompletion (n → ℂ)) :=
  t2Space_completion (.const _ PUnit.unit.{1}) (.id _) (fun _ _ => rfl) (fun _ _ => rfl)
    isClosedEmbedding_unit_prod

/-- **The axioms of Chern classes**, for classes `c ξ j` of the complex vector bundles `ξ` over
compact Hausdorff spaces. -/
structure IsChernTheory (c : ∀ {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B],
    ComplexVectorBundle B → ℕ → ComplexCohomology B) : Prop where
  /-- The class `c ξ j` has the degree `2j`. -/
  exists_of {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    (ξ : ComplexVectorBundle B) (j : ℕ) : ∃ a, c ξ j = ComplexCohomology.of (2 * j) a
  /-- The class of degree zero is `1`. -/
  zero {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B] (ξ : ComplexVectorBundle B) :
    c ξ 0 = 1
  /-- The classes above the rank are zero. -/
  eq_zero {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B] (ξ : ComplexVectorBundle B)
    (j : ℕ) : (∀ b, Module.finrank ℂ (ξ.E b) < j) → c ξ j = 0
  /-- Isomorphic bundles have the same classes. -/
  congr {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    {ξ η : ComplexVectorBundle B} : ξ.Isomorphic η → c ξ = c η
  /-- The classes are natural. -/
  pullback {A B : Type} [TopologicalSpace A] [CompactSpace A] [T2Space A] [TopologicalSpace B]
    [CompactSpace B] [T2Space B] (f : C(A, B)) (ξ : ComplexVectorBundle B) (j : ℕ) :
    c (ξ.pullback f) j = ComplexCohomology.pullback f (c ξ j)
  /-- The classes of a sum are the products. -/
  whitneySum {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B]
    (ξ η : ComplexVectorBundle B) (k : ℕ) :
    c (ξ.whitneySum η) k = ∑ i ∈ Finset.range (k + 1), c ξ i * c η (k - i)
  /-- The first class of the tautological line bundle over the projective space of `ℂⁿ ⊕ ℂ` is minus
  the class of the hyperplane at infinity. -/
  tautologicalLineBundle (n : ℕ) (ω : ComplexCohomology (ProjectiveCompletion (Fin n → ℂ))) :
    IsInfinityClass ω → c (tautologicalLineBundle (Fin n)) 1 = -ω

namespace IsChernTheory

variable {c : ∀ {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B],
    ComplexVectorBundle B → ℕ → ComplexCohomology B} (hc : IsChernTheory c) {A B : Type}
  [TopologicalSpace A] [CompactSpace A] [T2Space A] [TopologicalSpace B] [CompactSpace B]
  [T2Space B] {n : Type} [Fintype n] [DecidableEq n] {P : B → Matrix n n ℂ} {hP : Continuous P}
  {hP' : ∀ x, P x * P x = P x}

include hc

/-- The classes of the bundle of a field of idempotents are natural. -/
theorem rangeBundle_comp (f : C(A, B)) {hf : Continuous fun a => P (f a)}
    {hf' : ∀ a, P (f a) * P (f a) = P (f a)} (j : ℕ) :
    c (rangeBundle (fun a => P (f a)) hf hf') j =
      ComplexCohomology.pullback f (c (rangeBundle P hP hP') j) := by
  rw [← hc.pullback, hc.congr (ComplexPhases.pullback_rangeBundle f)]

/-- The classes of the trivial line bundle. -/
theorem trivialLine {h : Continuous fun _ : B => (1 : Matrix Unit Unit ℂ)}
    {h' : ∀ _ : B, (1 : Matrix Unit Unit ℂ) * 1 = 1} {j : ℕ} (hj : j ≠ 0) :
    c (rangeBundle (fun _ : B => (1 : Matrix Unit Unit ℂ)) h h') j = 0 := by
  rw [hc.rangeBundle_comp (P := fun _ : PUnit => (1 : Matrix Unit Unit ℂ)) (hP := continuous_const)
    (hP' := fun _ => one_mul 1) (.const B PUnit.unit)]
  obtain ⟨a, ha⟩ := hc.exists_of (rangeBundle (fun _ : PUnit => (1 : Matrix Unit Unit ℂ))
    continuous_const fun _ => one_mul 1) j
  have := subsingleton_singularCohomology_of_subsingleton ℂ PUnit.{1} ℂ (n := 2 * j) (by omega)
  rw [ha, Subsingleton.elim a 0, map_zero, map_zero]

/-- A trivial line does not change the classes. -/
theorem fromBlocks_one {h : Continuous fun b => fromBlocks (P b) 0 0 (1 : Matrix Unit Unit ℂ)}
    {h' : ∀ b, fromBlocks (P b) 0 0 (1 : Matrix Unit Unit ℂ) * fromBlocks (P b) 0 0 1 =
      fromBlocks (P b) 0 0 1} (k : ℕ) :
    c (rangeBundle (fun b => fromBlocks (P b) 0 0 (1 : Matrix Unit Unit ℂ)) h h') k =
      c (rangeBundle P hP hP') k := by
  rw [hc.congr (η := (rangeBundle P hP hP').whitneySum (rangeBundle (fun _ => 1) continuous_const
    fun _ => one_mul 1)) ⟨fun x => rangeSumEquiv x, continuous_rangeSumEquiv.1,
      continuous_rangeSumEquiv.2⟩, hc.whitneySum, Finset.sum_eq_single k, Nat.sub_self, hc.zero,
    mul_one]
  · intro i hi hik
    have := Finset.mem_range.1 hi
    rw [hc.trivialLine (by omega), mul_zero]
  · exact fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_self k)) h

/-- The classes of a sum with a line. -/
theorem add_line {L S : B → Matrix n n ℂ} {hL : Continuous L} {hL' : ∀ x, L x * L x = L x}
    {hS : Continuous S} {hS' : ∀ x, S x * S x = S x} (hPL : ∀ x, P x * L x = 0)
    (hLP : ∀ x, L x * P x = 0) (h : ∀ x, P x + L x = S x) (hr : ∀ x, (L x).rank < 2) (k : ℕ) :
    c (rangeBundle S hS hS') (k + 1) = c (rangeBundle P hP hP') (k + 1) +
      c (rangeBundle P hP hP') k * c (rangeBundle L hL hL') 1 := by
  rw [hc.congr (isomorphic_rangeBundle_add hPL hLP h), hc.whitneySum, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, Nat.sub_self, hc.zero, mul_one, add_comm,
    Nat.add_sub_cancel_left]
  intro i hi
  have := Finset.mem_range.1 hi
  rw [hc.eq_zero (rangeBundle L hL hL') _ fun b => (hr b).trans_le (by omega), mul_zero]

/-- **The axioms determine the Chern classes.** -/
theorem isChernClasses (ξ : ComplexVectorBundle B) {r : ℕ}
    (hr : ∀ b, Module.finrank ℂ (ξ.E b) = r) [MulAction ℂ (TotalSpace ℂ ξ.E)]
    (hξ : ∀ (t : ℂ) (x : TotalSpace ℂ ξ.E), t • x = ⟨x.proj, t • x.2⟩) :
    IsChernClasses ⟨TotalSpace.proj, ξ.continuous_proj⟩ r (c ξ) := by
  obtain ⟨k, ⟨e⟩⟩ := exists_embedding ξ
  have horb := isComplexOrbibundle_complexVectorBundle ξ hr hξ
  let p : C(TotalSpace ℂ ξ.E, B) := ⟨TotalSpace.proj, ξ.continuous_proj⟩
  let f : C(TotalSpace ℂ ξ.E, Fin k → ℂ) := ⟨fun x => e.map x.proj x.2, e.continuous⟩
  have hf (a : ℂ) (x) : f (a • x) = a • f x := by
    rw [hξ]
    exact (e.map x.proj).map_smul a x.2
  have h0 (x) (hx : (0 : ℂ) • f x = f x) : (0 : ℂ) • x = x := by
    rw [← hf] at hx
    rw [hξ] at hx ⊢
    exact congrArg (TotalSpace.mk x.proj) (e.inj x.proj hx)
  have hce := isClosedEmbedding_embedding e
  have := compactSpace_completion p f horb.proj_smul hf hce
  have := t2Space_completion p f horb.proj_smul hf hce
  obtain ⟨q, hq⟩ := exists_completionProj horb.proj_smul
  obtain ⟨ω, hω⟩ : ∃ ω : ComplexCohomology (ProjectiveCompletion (Fin k → ℂ)), IsInfinityClass ω :=
    ⟨_, isInfinityClass_hyperplaneClass <| coneFrame (r := k)
      (f := fun i => ⟨fun x => x i, continuous_apply i⟩) (fun _ _ _ => rfl) fun x hx =>
        (zero_smul ℂ x).trans (funext hx).symm⟩
  let F := completionMap f hf h0
  let L b := lineField (Fin k) (F b)
  let Q b := fromBlocks (e.proj (q b)) 0 0 (1 : Matrix Unit Unit ℂ)
  have hQL b : L b * Q b = L b ∧ Q b * L b = L b := by
    obtain ⟨⟨⟨x, t⟩, h⟩, rfl⟩ := (CompletionCone.isQuotientMap_toCompletion _).surjective b
    have hb : q (.mk x t h) = x.proj := hq x t h
    refine lineField_mul_of_mulVec_eq ?_ ?_
    · exact .fromBlocks (e.isProjTo_proj _).herm conjTranspose_zero isHermitian_one
    · have h1 := ((e.isProjTo_proj x.proj).fixed (f x)).2 ⟨x.2, rfl⟩
      refine (fromBlocks_mulVec _ _ _ _ _).trans ?_
      simp only [zero_mulVec, add_zero, one_mulVec, zero_add]
      exact congrArg (Sum.elim · _) ((congrArg (e.proj · *ᵥ f x) hb).trans h1)
  have hL b : L b * L b = L b := (isProjTo_lineField _).idem
  have hQ b : Q b * Q b = Q b := by
    simp [Q, fromBlocks_multiply, (e.isProjTo_proj _).idem]
  have hcL : Continuous L := (lineField _).continuous.comp F.continuous
  have hcQ : Continuous Q := (e.continuous_proj.comp q.continuous).matrix_fromBlocks
    continuous_const continuous_const continuous_const
  let M b := Q b - L b
  have hML b : M b * L b = 0 := by rw [Matrix.sub_mul, (hQL b).2, hL, sub_self]
  have hLM b : L b * M b = 0 := by rw [Matrix.mul_sub, (hQL b).1, hL, sub_self]
  have hM b : M b * M b = M b := by
    rw [Matrix.mul_sub (M b), hML, sub_zero, Matrix.sub_mul, hQ, (hQL b).1]
  have he (b : B) : e.proj b * e.proj b = e.proj b := (e.isProjTo_proj b).idem
  have hrM b : (M b).rank < r + 1 := by
    obtain ⟨h, -, -⟩ := isomorphic_rangeBundle_add (hc := hcQ.sub hcL) (hP := hM) (hc' := hcL)
      (hQ := hL) (hs := hcQ) (hS := hQ) hML hLM fun _ => sub_add_cancel _ _
    have h1 : (Q b).rank = (M b).rank + (L b).rank := (h b).finrank_eq.trans Module.finrank_prod
    have h2 : (Q b).rank = Module.finrank ℂ (ξ.E (q b)) + (1 : Matrix Unit Unit ℂ).rank :=
      (rangeSumEquiv (hc := e.continuous_proj.comp q.continuous) (hP := fun b => he _)
        (hc' := continuous_const) (hQ := fun _ => one_mul 1) (hc'' := hcQ) (hPQ := hQ)
          b).finrank_eq.trans <| Module.finrank_prod.trans <|
            congrArg (· + _) (e.rangeEquiv (q b)).finrank_eq.symm
    rw [hr, rank_one, Fintype.card_unit, h1, rank_lineField] at h2
    omega
  let ζ := ComplexCohomology.pullback F ω
  have hζ : IsInfinityClass ζ := by
    have h := isInfinityClass_transport f hf h0 hω
    rwa [cohomologyRingTransport_eq_map] at h
  have hcl : c (rangeBundle L hcL hL) 1 = -ζ := by
    rw [hc.rangeBundle_comp (hP := (lineField _).continuous)
      (hP' := fun b => (isProjTo_lineField b).idem) F]
    exact (congrArg _ (hc.tautologicalLineBundle k ω hω)).trans (map_neg _ _)
  have hqc j : ComplexCohomology.pullback q (c ξ j) = c (rangeBundle Q hcQ hQ) j := by
    rw [hc.fromBlocks_one (P := fun b => e.proj (q b)) (hP := e.continuous_proj.comp q.continuous)
      (hP' := fun b => he _), hc.rangeBundle_comp (hP := e.continuous_proj) (hP' := he) q,
      hc.congr ⟨fun x => e.rangeEquiv x, e.continuous_rangeEquiv⟩]
  refine ⟨horb, hc.zero ξ, fun j hj => hc.eq_zero ξ j fun b => (hr b).trans_lt hj, hc.exists_of ξ,
    q, ζ, hq, hζ, ?_⟩
  have h1 := sum_mul_pow_eq (a := fun j => ComplexCohomology.pullback q (c ξ j))
    (m := c (rangeBundle M (hcQ.sub hcL) hM)) (ζ := ζ)
    (by rw [hc.zero, hc.zero, map_one]) (fun j => by
      rw [hqc, hc.add_line (hL := hcL) (hL' := hL) hML hLM (fun _ => sub_add_cancel _ _)
        (fun b => (rank_lineField (F b)).trans_lt one_lt_two) j, hcl, mul_neg, sub_eq_add_neg])
    (r + 1)
  rw [Finset.sum_range_succ, hc.eq_zero ξ (r + 1) fun b => (hr b).trans_lt (Nat.lt_succ_self r),
    map_zero, zero_mul, add_zero] at h1
  exact h1.trans (hc.eq_zero _ _ hrM)

/-- **The axioms determine the Chern classes** of the vector bundles of Mathlib. -/
theorem isChernClasses_ofVectorBundle {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {V : B → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)]
    [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
    [VectorBundle ℂ F V] [MulAction ℂ (TotalSpace F V)]
    (hV : ∀ (t : ℂ) (x : TotalSpace F V), t • x = ⟨x.proj, t • x.2⟩) :
    IsChernClasses ⟨π F V, FiberBundle.continuous_proj F V⟩ (Module.finrank ℂ F)
      (c (.ofVectorBundle F V)) := by
  let ξ : ComplexVectorBundle B := .ofVectorBundle F V
  let _ : MulAction ℂ (TotalSpace ℂ ξ.E) :=
    { smul t x := ⟨x.proj, t • x.2⟩
      one_smul x := congrArg (TotalSpace.mk x.proj) (one_smul ℂ x.2)
      mul_smul s t x := congrArg (TotalSpace.mk x.proj) (mul_smul s t x.2) }
  let e : TotalSpace ℂ ξ.E ≃ TotalSpace F V := ⟨fun x => ⟨x.1, x.2⟩, fun x => ⟨x.1, x.2⟩,
    fun _ => rfl, fun _ => rfl⟩
  let i : TotalSpace ℂ ξ.E ≃ₜ TotalSpace F V := e.toHomeomorphOfIsInducing (IsInducing.induced _)
  have h := hc.isChernClasses ξ (fun b => ((trivializationAt F V b).linearEquivAt ℂ b
    (mem_baseSet_trivializationAt F V b)).finrank_eq) fun _ _ => rfl
  have h1 := isChernClasses_transport_of (.refl B) i.symm (fun a x => ?_)
    (p := ⟨π F V, FiberBundle.continuous_proj F V⟩) (fun _ => rfl) h
  · have h2 (d : ComplexCohomology B) :
        cohomologyRingTransport ℂ ((Homeomorph.refl B : B ≃ₜ B) : C(B, B)) d = d := by
      rw [cohomologyRingTransport_eq_map]
      exact congrArg (fun f : _ →ₐ[ℂ] _ => f d) (singularCohomologyRingMap_id ..)
    simpa only [h2] using h1
  · exact i.symm_apply_eq.2 (hV a x)

end IsChernTheory

end FurtherNotions.ChernClass
