/-
States of a quantum lattice system that are tracial on a region.
-/
import Canon.Lemmas.Links.QuantumLattice.BlockAut
import Canon.Lemmas.Links.QuantumLattice.ProductState
import Canon.Lemmas.Quantum.Lattice.ProductState
import Canon.Lemmas.Quantum.Lattice.TwoDim.TrivialPhase

/-!
# Maximally entangled pairs of sites

Let every site of a region `L` of a quantum lattice system have a partner outside `L`, all of them
different. If every site of `L` is maximally entangled with its partner, then the state is tracial
on the algebra of `L`. An automorphism made of unitaries on the pairs carries the vacuum to such a
state.

## Main results

* `Quantum.Lattice.exists_entangler`: a unitary that entangles two sites.
* `Quantum.Lattice.IsQuasiLocalAlgebra.exists_tracial_comp`: an automorphism that entangles the
  sites of a region with their partners.
-/

open Matrix
open scoped ComplexOrder

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {n : ℕ}

/-- A unitary carries a vector of the standard basis to any unit vector. -/
theorem exists_unitary_single {I : Type*} [Fintype I] [DecidableEq I] (i : I)
    {x : EuclideanSpace ℂ I} (hx : ‖x‖ = 1) :
    ∃ w : unitary (EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I),
      (w : EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I) (EuclideanSpace.single i 1) = x := by
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℂ)
    (finrank_euclideanSpace (ι := I)) (v := fun _ => x) (s := {i}) ⟨fun _ => hx, fun j k h =>
      absurd (Subsingleton.elim j k) h⟩
  refine ⟨Unitary.linearIsometryEquiv.symm ((EuclideanSpace.basisFun I ℂ).equiv b (.refl I)), ?_⟩
  rw [← hb i rfl]
  simpa using (EuclideanSpace.basisFun I ℂ).equiv_apply_basis b (.refl I) i

/-- The difference of a matrix at one site and of its transpose at another site. -/
noncomputable def pairDefect (p q : V) (m : Matrix (Fin n) (Fin n) ℂ) :
    VolumeOp (fun _ => n) {p, q} :=
  includeOp (Finset.singleton_subset_iff.2 (Finset.mem_insert_self p {q})) (singleSiteOp p m) -
    includeOp (Finset.subset_insert p {q}) (singleSiteOp q mᵀ)

/-- In some unit vector of two sites, a matrix at the first site acts as its transpose at the
second one. -/
theorem exists_pairDefect_apply_eq_zero [NeZero n] {p q : V} (hpq : p ≠ q) :
    ∃ x : EuclideanSpace ℂ (({p, q} : Finset V) → Fin n), ‖x‖ = 1 ∧
      ∀ m : Matrix (Fin n) (Fin n) ℂ, pairDefect p q m x = 0 := by
  have key : ∀ s t : ({p, q} : Finset V), (t : V) ≠ s → (∀ i, i = s ∨ i = t) →
      ∀ (h : ({(s : V)} : Finset V) ⊆ {p, q}) (m : Matrix (Fin n) (Fin n) ℂ) u,
      ∑ v, opMatrix (includeOp h (singleSiteOp (s : V) m)) u v * (if v s = v t then 1 else 0) =
        m (u s) (u t) := by
    intro s t hts hst h m u
    rw [Finset.sum_eq_single fun _ => u t]
    · rw [if_pos rfl, mul_one, opMatrix_includeOp, if_pos, opMatrix_singleSiteOp]
      · rfl
      · exact fun i hi => congrArg u ((hst i).resolve_left fun h => hi (by simp [h]))
    · intro v _ hv
      by_contra h0
      have h1 := right_ne_zero_of_mul h0
      have h2 := left_ne_zero_of_mul h0
      rw [opMatrix_includeOp] at h2
      have h3 : v s = v t := by_contra fun h => h1 (if_neg h)
      have h4 := by_contra fun h => h2 (if_neg h)
      have h5 : u t = v t := h4 t (by simpa using hts)
      exact hv (funext fun i => (hst i).elim (fun h => by rw [h, h3, h5]) fun h => by rw [h, h5])
    · simp
  let s : ({p, q} : Finset V) := ⟨p, by simp⟩
  let t : ({p, q} : Finset V) := ⟨q, by simp⟩
  have hst : ∀ i, i = s ∨ i = t := fun i => (Finset.mem_insert.1 i.2).imp (Subtype.ext ·)
    fun h => Subtype.ext (Finset.mem_singleton.1 h)
  let y : EuclideanSpace ℂ (({p, q} : Finset V) → Fin n) :=
    WithLp.toLp 2 fun u => if u s = u t then 1 else 0
  have hy : ∀ (T : VolumeOp (fun _ => n) {p, q}) u,
      T y u = ∑ v, opMatrix T u v * y v := fun T u => by
    conv_lhs => rw [← (toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply T]
    rw [ofLp_toEuclideanCLM]
    rfl
  have hy0 : y ≠ 0 := fun h => one_ne_zero (α := ℂ) (by
    simpa [y] using congrArg (fun z : EuclideanSpace ℂ (({p, q} : Finset V) → Fin n) => z 0) h)
  refine ⟨(‖y‖⁻¹ : ℂ) • y, norm_smul_inv_norm hy0, fun m => ?_⟩
  rw [pairDefect, _root_.sub_apply, sub_eq_zero, map_smul, map_smul]
  congr 1
  ext u
  rw [hy, hy]
  refine (key s t hpq.symm hst _ m u).trans ((key t s hpq (fun i => (hst i).symm)
    (Finset.subset_insert p {q}) mᵀ u).symm.trans (Finset.sum_congr rfl fun v _ => ?_))
  exact congrArg (_ * ·) (if_congr eq_comm rfl rfl)

/-- Some unitary of two different sites carries the zero configuration to such a vector. -/
theorem exists_entangler [NeZero n] {p q : V} (hpq : p ≠ q) :
    ∃ w : unitary (VolumeOp (fun _ => n) {p, q}), ∀ m : Matrix (Fin n) (Fin n) ℂ,
      opMatrix ((w : VolumeOp (fun _ => n) {p, q}) * (star (pairDefect p q m) * pairDefect p q m) *
        star (w : VolumeOp (fun _ => n) {p, q})) (fun _ => 0) (fun _ => 0) = 0 := by
  obtain ⟨x, hx, hxm⟩ := exists_pairDefect_apply_eq_zero (n := n) hpq
  obtain ⟨w, hw⟩ := exists_unitary_single (fun _ => (0 : Fin n)) hx
  refine ⟨star w, fun m => ?_⟩
  have hop : ∀ T : VolumeOp (fun _ => n) {p, q}, opMatrix T (fun _ => 0) (fun _ => 0) =
      T (EuclideanSpace.single (fun _ => 0) 1) fun _ => 0 := fun T => by
    conv_rhs => rw [← (toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply T]
    rw [ofLp_toEuclideanCLM]
    simp [opMatrix]
  rw [hop, Unitary.coe_star, star_star, mul_apply_eq_comp, hw, mul_apply_eq_comp, mul_apply_eq_comp,
    hxm, map_zero, map_zero]
  rfl

variable {A : Type*} [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

/-- A functional that is tracial on the products of matrices at the sites of a region with elements
of its algebra is tracial on the algebra of the region. -/
theorem IsQuasiLocalAlgebra.apply_mul_comm_of_sites (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    {ω : A →ₗ[ℂ] ℂ} (hω : Continuous ω) {L : Set V}
    (h : ∀ p ∈ L, ∀ m, ∀ b ∈ hι.regionAlgebra L,
      ω (ι {p} (singleSiteOp p m) * b) = ω (b * ι {p} (singleSiteOp p m)))
    {a b : A} (ha : a ∈ hι.regionAlgebra L) (hb : b ∈ hι.regionAlgebra L) :
    ω (a * b) = ω (b * a) := by
  have hloc : ∀ X : Finset V, (X : Set V) ⊆ L → ∀ u : ∀ _ : X, Matrix (Fin n) (Fin n) ℂ,
      ∀ b ∈ hι.regionAlgebra L, ω (ι X (productOp u) * b) = ω (b * ι X (productOp u)) := by
    intro X
    induction X using Finset.induction with
    | empty =>
      intro _ u b _
      rw [show u = fun _ => 1 from funext fun x => isEmptyElim x, productOp_one, map_one, one_mul,
        mul_one]
    | insert x X hx ih =>
      intro hX u b hb
      have hxL : x ∈ L := hX (Finset.mem_coe.2 (Finset.mem_insert_self x X))
      have hXL : (X : Set V) ⊆ L := (Finset.coe_subset.2 (Finset.subset_insert x X)).trans hX
      have hx' : ({x} : Finset V) ⊆ insert x X :=
        Finset.singleton_subset_iff.2 (Finset.mem_insert_self x X)
      have hs : (productOp (d := fun _ => n) fun y : ({x} : Finset V) => u ⟨y, hx' y.2⟩) =
          singleSiteOp x (u ⟨x, Finset.mem_insert_self x X⟩) :=
        congrArg productOp (funext fun y => congrArg u (Subtype.ext (Finset.mem_singleton.1 y.2)))
      rw [productOp_eq_mul (d := fun _ => n) hx' (Finset.subset_insert x X)
        (Finset.disjoint_singleton_left.2 hx) (Finset.insert_eq x X).symm u, hs,
        map_mul (ι (insert x X)), hι.apply_includeOp, hι.apply_includeOp, mul_assoc,
        h x hxL _ _ (mul_mem (hι.apply_mem_regionAlgebra hXL _) hb), mul_assoc,
        ih hXL _ _ (mul_mem hb (hι.apply_mem_regionAlgebra (by simpa using hxL) _)), mul_assoc]
  have hC : IsClosed {a | ω (a * b) = ω (b * a)} :=
    isClosed_eq (hω.comp (continuous_id.mul continuous_const))
      (hω.comp (continuous_const.mul continuous_id))
  refine hC.closure_subset_iff.2 (?_ : {a | ∃ (X : Finset V) (x : VolumeOp (fun _ => n) X),
    (X : Set V) ⊆ L ∧ ι X x = a} ⊆ _) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  · rintro _ ⟨X, x, hX, rfl⟩
    rw [Set.mem_ofPred_eq, eq_sum_opMatrix_smul_matrixUnit x]
    simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => congrArg _ (by
      rw [Published.QuantumLattice.matrixUnit_eq_productOp]
      exact hloc X hX _ b hb)
  · obtain ⟨X, x, hX, hx⟩ := hι.exists_norm_sub_apply_lt ha hε
    exact ⟨ι X x, ⟨X, x, hX, rfl⟩, by rwa [dist_eq_norm]⟩

/-- **An automorphism that entangles the sites of a region with other sites.** If every site of the
region `L` has a partner `f p` outside `L`, then some automorphism of the algebra of all these sites
carries the vacuum to a state that is tracial on the algebra of `L`. -/
theorem IsQuasiLocalAlgebra.exists_tracial_comp [NeZero n] [Countable V]
    (hι : IsQuasiLocalAlgebra (fun _ => n) ι) {L : Set V} {f : V → V} (hf : L.InjOn f)
    (hfL : ∀ p ∈ L, f p ∉ L) {ω₀ : A →ₗ[ℂ] ℂ} (hω₀ : IsVacuum ι ω₀) :
    ∃ α ∈ hι.supportedAut (L ∪ f '' L), ∀ a ∈ hι.regionAlgebra L, ∀ b ∈ hι.regionAlgebra L,
      ω₀ (α (a * b)) = ω₀ (α (b * a)) := by
  have hne : ∀ p : L, (p : V) ≠ f p := fun p h => hfL p p.2 (h ▸ p.2)
  have hB : Pairwise fun p q : L => Disjoint ({(p : V), f p} : Finset V) {(q : V), f q} := by
    refine fun p q hpq => Finset.disjoint_left.2 fun v hv hv' => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv hv'
    rcases hv with rfl | rfl <;> rcases hv' with h | h
    · exact hpq (Subtype.ext h)
    · exact hfL q q.2 (h ▸ p.2)
    · exact hfL p p.2 (h ▸ q.2)
    · exact hpq (Subtype.ext (hf p.2 q.2 h))
  choose w hw using fun p : L => exists_entangler (n := n) (hne p)
  obtain ⟨α, hα, hαw⟩ := hι.exists_blockAut hB w
  have hU : ⋃ p : L, (({(p : V), f p} : Finset V) : Set V) ⊆ L ∪ f '' L :=
    Set.iUnion_subset fun p v hv => by
      simp only [Finset.coe_insert, Finset.coe_singleton] at hv
      rcases hv with rfl | rfl
      · exact .inl p.2
      · exact .inr ⟨p, p.2, rfl⟩
  refine ⟨α, hι.supportedAut_mono hU hα, ?_⟩
  set ω : A →ₗ[ℂ] ℂ := ω₀.comp α.toAlgEquiv.toLinearMap
  have hω : CStarAlgebra.IsState ω := ⟨fun a => by
      show 0 ≤ ω₀ (α (star a * a))
      rw [map_mul, map_star]
      exact hω₀.isState.apply_star_mul_self_nonneg _,
    by
      show ω₀ (α 1) = 1
      rw [map_one, hω₀.isState.apply_one]⟩
  set D : L → Matrix (Fin n) (Fin n) ℂ → A := fun p m =>
    ι {(p : V)} (singleSiteOp (p : V) m) - ι {f p} (singleSiteOp (f p) mᵀ)
  have hD : ∀ p m, D p m = ι {(p : V), f p} (pairDefect (p : V) (f p) m) := fun p m => by
    rw [pairDefect, map_sub, hι.apply_includeOp, hι.apply_includeOp]
  have hD0 : ∀ p m, ω (star (D p m) * D p m) = 0 := fun p m => by
    show ω₀ (α (star (D p m) * D p m)) = 0
    rw [hD, ← map_star, ← map_mul, hαw, hω₀.apply_local, hw]
  have hDs : ∀ p m, star (D p m) = D p (star m) := fun p m => by
    rw [star_sub, ← map_star, ← map_star, star_singleSiteOp, star_singleSiteOp]
    rfl
  have hr : ∀ p m b, ω (b * D p m) = 0 := fun p m b => by
    have h := hω.norm_apply_star_mul_sq_le (star b) (D p m)
    rw [star_star, hD0, Complex.zero_re, mul_zero] at h
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))
  have hl : ∀ p m b, ω (D p m * b) = 0 := fun p m b => by
    rw [← star_star (D p m * b), hω.apply_star, star_mul, hDs, hr, map_zero]
  refine fun a ha b hb => hι.apply_mul_comm_of_sites (ω := ω)
    (IsVacuum.continuous_of_isState hω) (fun p hp m c hc => ?_) ha hb
  have h1 := hl ⟨p, hp⟩ m c
  have h2 := hr ⟨p, hp⟩ m c
  rw [sub_mul, map_sub, sub_eq_zero] at h1
  rw [mul_sub, map_sub, sub_eq_zero] at h2
  rw [h1, h2, (hι.commute_of_mem_regionAlgebra (Set.disjoint_singleton_left.2 (hfL p hp))
    (hι.apply_mem_regionAlgebra (by simp) _) hc).eq]

end Quantum.Lattice
