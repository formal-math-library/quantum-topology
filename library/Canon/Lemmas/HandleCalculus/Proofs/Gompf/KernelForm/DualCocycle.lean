/-
Cocycles dual to the classes of degree two of an open set.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.FundamentalChain
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Kernel

/-!
# Dual cocycles

Let `W` be an open subset of a space with a closed chain `μ` of degree four.  A cocycle of degree
two on `W` that vanishes on the simplices off a compact set is dual to the class of its cap product
with any chain of `W` which agrees with `μ` on this set.  If capping with `μ` is a duality, every
class of degree two has a dual cocycle.

## Main definitions

* `HandleCalculus.Gompf.AgreesOn`: chains of `W` which agree with `μ` on a set.
* `HandleCalculus.Gompf.IsDual`: dual cocycles.

## Main results

* `HandleCalculus.Gompf.IsDual.capHomology_mk`: the cap class of a dual cocycle.
* `HandleCalculus.Gompf.exists_isDual`: every class has a dual cocycle.
* `HandleCalculus.Gompf.IsDual.push`, `HandleCalculus.Gompf.IsDual.mapRing`: images of the class
  under open embeddings and under homomorphisms of the ring.
-/

open Canon Canon.EdgeTwist Filter Finsupp Published2.LocalCoefficients
open Published2.Links.LocalCoefficients Set

noncomputable section

namespace HandleCalculus.Gompf

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {W : Set X} {n : ℕ}

/-- A chain of an open set agrees with a chain of the space on a part of it. -/
def AgreesOn (μ : TwistedChains X R n) (K : Set W) (ν : TwistedChains W R n) : Prop :=
  IsRelNull ∅ (Subtype.val '' K) (pushTwisted R (subtypeInclusion W) n ν - μ)

/-- Subdividing a chain does not enlarge the set where it lies. -/
theorem iterate_subdivide_mem_within (θ : EdgeTwist X R) {A : Set X} {c : TwistedChains X R n}
    (hc : c ∈ twistedWithin R A n) (r : ℕ) : (θ.subdivide n ^ r) c ∈ twistedWithin R A n := by
  rw [← twistedSmall_const] at hc ⊢
  induction r with
  | zero => exact hc
  | succ r ih => rw [pow_succ', Module.End.mul_apply]; exact subdivide_mem_small _ ih

/-- Restricting a chain of a subset to the subset. -/
theorem restrictChain_pushTwisted (c : TwistedChains W R n) :
    restrictChain R W n (pushTwisted R (subtypeInclusion W) n c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a => rw [pushTwisted_single]; exact restrictChain_incl σ a

/-- A small chain is its part in the subset up to simplices of the other set. -/
theorem pushTwisted_restrictChain_sub_mem {O : Set X} {c : TwistedChains X R n}
    (hc : c ∈ twistedSmall R (fun b : Bool => cond b W O) n) :
    pushTwisted R (subtypeInclusion W) n (restrictChain R W n c) - c ∈ twistedWithin R O n := by
  rw [← Finsupp.sum_single c, Finsupp.sum]
  simp only [map_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun σ hσ => ?_
  by_cases hW : range σ ⊆ W
  · obtain ⟨τ, rfl⟩ : ∃ τ, inclSimplex W τ = σ :=
      ⟨⟨fun t => ⟨σ t, hW ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩, ContinuousMap.ext fun _ => rfl⟩
    rw [restrictChain_incl, pushTwisted_single]
    exact (sub_self (single (inclSimplex W τ) (c (inclSimplex W τ)))).symm ▸ zero_mem _
  · obtain ⟨_ | _, hb⟩ := hc hσ
    · rw [restrictChain_single_of_not hW, map_zero, zero_sub]
      exact neg_mem (single_mem_supported R _ hb)
    · exact absurd hb hW

variable {μ : TwistedChains X R (n + 1)}

/-- **A closed chain has a part in an open set** which agrees with it on a given compact set. -/
theorem exists_agreesOn (hW : IsOpen W) (hμ : (EdgeTwist.trivial X R).boundary n μ = 0) {K : Set W}
    (hK : IsClosed (Subtype.val '' K)) : ∃ ν, AgreesOn μ K ν := by
  obtain ⟨r, hr⟩ := ((EdgeTwist.trivial X R).eventually_iterate_subdivide_mem
    (U := fun b : Bool => cond b W (Subtype.val '' K)ᶜ)
    (fun b => by cases b; exacts [hK.isOpen_compl, hW])
    (fun x => (em (x ∈ W)).elim (fun h => ⟨true, h⟩)
      fun h => ⟨false, fun ⟨y, _, e⟩ => h (e ▸ y.2)⟩) μ).exists
  refine ⟨restrictChain R W (n + 1) (((EdgeTwist.trivial X R).subdivide (n + 1) ^ r) μ),
    -(EdgeTwist.trivial X R).iterateHomotopy (n + 1) r μ, ?_⟩
  have h := (EdgeTwist.trivial X R).boundary_iterateHomotopy r μ
  rw [hμ, map_zero, add_zero] at h
  rw [awayChains_empty_left, chainBoundary, map_neg, h]
  convert pushTwisted_restrictChain_sub_mem hr using 1
  abel

/-- The boundary of a chain that agrees with a closed one on a set misses the set. -/
theorem AgreesOn.boundary_mem {K : Set W} {ν : TwistedChains W R (n + 1)} (h : AgreesOn μ K ν)
    (hμ : (EdgeTwist.trivial X R).boundary n μ = 0) :
    (EdgeTwist.trivial W R).boundary n ν ∈ twistedWithin R Kᶜ n := by
  obtain ⟨w, hw⟩ := h
  rw [awayChains_empty_left] at hw
  have h := (EdgeTwist.trivial X R).boundary_mem_within hw
  rw [map_sub, map_sub, hμ, boundary_boundary, sub_zero, sub_zero, ← boundary_pushTwisted,
    pushTwisted_mem_within_iff, preimage_compl, preimage_image_eq _ Subtype.val_injective] at h
  exact h

section Dual

variable (θ : EdgeTwist W R) (μ : TwistedChains X R 4) (K : Set W) (φ : SingularSimplex W 2 → R)
  (ν : TwistedChains W R 4)

/-- The cocycle `φ` of degree two is **dual** to the class `x` near the set `K`: it vanishes on the
simplices that miss `K`, and `x` is the class of its cap product with a chain `ν` of the open set
which agrees with `μ` on `K`. -/
structure IsDual (x : θ.Homology univ 2) : Prop where
  coboundary_eq_zero : θ.inv.coboundary 2 φ = 0
  apply_eq_zero : ∀ σ : SingularSimplex W 2, range σ ⊆ Kᶜ → φ σ = 0
  agreesOn : AgreesOn μ K ν
  exists_relClass_eq : ∃ hz, relClass θ.boundary (twistedWithin R univ) (fun _ => ⊥) 2
    ⟨θ.cap (show 2 + 2 = 4 from rfl) φ ν, hz⟩ = x

variable {θ μ K φ ν}

/-- The cap product of a cocycle that vanishes off a set with a chain whose boundary misses the set
is a cycle. -/
theorem cap_mem_relCycles (hφ : θ.inv.coboundary 2 φ = 0)
    (hK : ∀ σ : SingularSimplex W 2, range σ ⊆ Kᶜ → φ σ = 0)
    (hν : (EdgeTwist.trivial W R).boundary 3 ν ∈ twistedWithin R Kᶜ 3) :
    θ.cap (show 2 + 2 = 4 from rfl) φ ν ∈
      relCycles θ.boundary (twistedWithin R univ) (fun _ => ⊥) 2 := by
  refine ⟨twistedWithin_univ (R := R).ge trivial, (Submodule.mem_bot R).2 ?_⟩
  refine (θ.boundary_cap (k := 2) (m := 1) φ ν).trans ?_
  rw [hφ, map_zero, LinearMap.zero_apply, sub_zero]
  exact (congrArg _ (θ.cap_eq_zero rfl hK hν)).trans (smul_zero _)

/-- Capping the boundary of a chain with a cocycle. -/
theorem cap_boundary (hφ : θ.inv.coboundary 2 φ = 0) (c : TwistedChains W R 5) :
    θ.cap (show 2 + 2 = 4 from rfl) φ ((EdgeTwist.trivial W R).boundary 4 c) =
      θ.boundary 2 (θ.cap (show 2 + 3 = 5 from rfl) φ c) := by
  have h := θ.boundary_cap (k := 2) (m := 2) φ c
  rw [hφ, map_zero, LinearMap.zero_apply, sub_zero, neg_one_sq, one_smul] at h
  exact h.symm

/-- A cocycle that vanishes on the simplices that miss a compact set is supported. -/
theorem mem_supportedCocycles (hK : IsClosed (Subtype.val '' K)) (hφ : θ.inv.coboundary 2 φ = 0)
    (hφK : ∀ σ : SingularSimplex W 2, range σ ⊆ Kᶜ → φ σ = 0) : φ ∈ θ.supportedCocycles 2 :=
  ⟨fun _ hx => ⟨(Subtype.val '' K)ᶜ, hK.isOpen_compl.mem_nhds fun ⟨y, _, e⟩ => hx (e ▸ y.2),
    fun σ hσ => hφK σ fun _ hy hyK => coe_range_subset.1 hσ hy ⟨_, hyK, rfl⟩⟩, hφ⟩

/-- **The cap class of a dual cocycle.** -/
theorem IsDual.capHomology_mk {x : θ.Homology univ 2} (h : IsDual θ μ K φ ν x) (hW : IsOpen W)
    (hK : IsClosed (Subtype.val '' K)) (hμ0 : (EdgeTwist.trivial X R).boundary 3 μ = 0)
    (hμ : (EdgeTwist.trivial X R).boundary 3 μ ∈ twistedWithin R ∅ 3) :
    θ.capHomology hW hμ (show 2 + 2 = 3 + 1 from rfl) (Submodule.Quotient.mk
        ⟨φ, mem_supportedCocycles hK h.coboundary_eq_zero h.apply_eq_zero⟩) =
      relInclusion (fun _ => le_rfl) (fun _ => bot_le) 2 x := by
  obtain ⟨hφ, hφK, ⟨w, hw⟩, hz, rfl⟩ := id h
  have hν := h.agreesOn.boundary_mem hμ0
  rw [awayChains_empty_left] at hw
  refine IsCapClass.unique θ (θ.capCocycle_spec hW hμ (show 2 + 2 = 3 + 1 from rfl)
    ⟨φ, mem_supportedCocycles hK hφ hφK⟩) ?_
  have hU : ∀ b : Bool, IsOpen (cond b W (Subtype.val '' K)ᶜ) := fun b => by
    cases b; exacts [hK.isOpen_compl, hW]
  have hc : ∀ x, ∃ b : Bool, x ∈ cond b W (Subtype.val '' K)ᶜ := fun x =>
    (em (x ∈ W)).elim (fun h => ⟨true, h⟩) fun h => ⟨false, fun ⟨y, _, e⟩ => h (e ▸ y.2)⟩
  filter_upwards [θ.capCocycle_spec hW hμ (show 2 + 2 = 3 + 1 from rfl)
    ⟨φ, mem_supportedCocycles hK hφ hφK⟩,
    (EdgeTwist.trivial X R).eventually_iterate_subdivide_mem hU hc w] with r ⟨hr, _⟩ hwr
  refine ⟨hr, relClass_eq ⟨-θ.cap (show 2 + 3 = 5 from rfl) φ
    ((EdgeTwist.trivial W R).iterateHomotopy 4 r ν +
      restrictChain R W 5 (((EdgeTwist.trivial X R).subdivide 5 ^ r) w)),
    twistedWithin_univ (R := R).ge trivial, ?_⟩⟩
  have hKc : (Subtype.val ⁻¹' (Subtype.val '' K)ᶜ : Set W) = Kᶜ := by
    rw [preimage_compl, preimage_image_eq _ Subtype.val_injective]
  have h1 := restrictChain_mem_within (W := W)
    (iterate_subdivide_mem_within (EdgeTwist.trivial X R) hw r)
  have h2 := boundary_restrictChain_sub_mem hwr
  have h3 : (EdgeTwist.trivial W R).iterateHomotopy 3 r ((EdgeTwist.trivial W R).boundary 3 ν) ∈
      twistedWithin R Kᶜ 4 := by
    rw [← twistedSmall_const] at hν ⊢
    exact iterateHomotopy_mem_small _ r hν
  rw [hKc] at h1 h2
  have h4 : restrictChain R W 4 (((EdgeTwist.trivial X R).subdivide 4 ^ r)
      (pushTwisted R (subtypeInclusion W) 4 ν - μ - chainBoundary X R 4 w)) =
        ((EdgeTwist.trivial W R).subdivide 4 ^ r) ν - restrictChain R W 4 (subdivisions μ r) -
          restrictChain R W 4 ((EdgeTwist.trivial X R).boundary 4
            (((EdgeTwist.trivial X R).subdivide 5 ^ r) w)) := by
    rw [map_sub, map_sub, boundary_iterate_subdivide, map_sub, map_sub]
    refine congrArg (· - _ - _) (Eq.trans ?_ (restrictChain_pushTwisted _))
    exact congrArg _ (pushTwisted_subdivisions (subtypeInclusion W) ν r).symm
  have key := θ.cap_eq_zero (show 2 + 2 = 4 from rfl) hφK (sub_mem (sub_mem h2 h1) h3)
  have h5 := congrArg (θ.cap (show 2 + 2 = 4 from rfl) φ)
    ((EdgeTwist.trivial W R).boundary_iterateHomotopy r ν)
  rw [h4, map_sub, map_sub, map_sub, map_sub, map_sub, cap_boundary hφ] at key
  rw [map_add, map_sub, cap_boundary hφ] at h5
  have h6 : ∀ {p q b b' s t u : TwistedChains W R 2}, b - t - (s - p - t) - u = 0 →
      b' + u = q - s → p - q + (b' + b) = 0 := fun {p q b b' s t u} h h' => by
    rw [show p - q + (b' + b) = b - t - (s - p - t) - u + (b' + u - (q - s)) by abel, h, h',
      sub_self, add_zero]
  refine (congrArg (· ∈ twistedWithin R (Subtype.val ⁻¹' ∅) 2) ?_).mpr (zero_mem _)
  rw [map_neg, map_add, map_add, sub_neg_eq_add]
  exact h6 key h5

/-- A class of an open set is determined by its image modulo the empty part of it outside. -/
theorem injective_relInclusion_empty (θ : EdgeTwist W R) : Function.Injective
    (relInclusion (fun _ => le_rfl) (fun _ => bot_le) 2 :
      θ.Homology univ 2 →ₗ[R] θ.PairHomology univ (Subtype.val ⁻¹' (∅ : Set X)) 2) :=
  (homologyEquivPair θ preimage_empty 2).injective

/-- A supported class contains a cocycle that vanishes on the simplices off a compact set. -/
theorem exists_mk_eq [CompactSpace X] (a : θ.SupportedCohomology 2) :
    ∃ (K : Set W) (φ : θ.supportedCocycles 2), IsCompact K ∧ Submodule.Quotient.mk φ = a ∧
      ∀ σ : SingularSimplex W 2, range σ ⊆ Kᶜ → φ.1 σ = 0 := by
  obtain ⟨N, hN, y, rfl⟩ := exists_toSupportedCohomology_eq θ a
  obtain ⟨c, rfl⟩ := surjective_relativeCocycleClass _ _ 2 y
  refine ⟨Subtype.val ⁻¹' (interior N)ᶜ, toSupportedCocycles θ hN 2 c,
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage'
      isOpen_interior.isClosed_compl.isCompact ?_, (toSupportedCohomology_class θ hN c).symm,
    fun σ hσ => c.2.1 σ fun y hy =>
      show (y : X) ∈ N from interior_subset (not_not.1 (hσ hy))⟩
  rw [Subtype.range_coe]
  exact compl_subset_comm.1 hN

/-- **Every class has a dual cocycle** where capping with the chain is a duality. -/
theorem exists_isDual [CompactSpace X] [T2Space X] (hW : IsOpen W)
    (hμ0 : (EdgeTwist.trivial X R).boundary 3 μ = 0)
    {hμ : (EdgeTwist.trivial X R).boundary 3 μ ∈ twistedWithin R ∅ 3}
    (hac : (θ.capTheory μ hW hμ).IsAcyclicOn univ) (x : θ.Homology univ 2) :
    ∃ K φ ν, IsCompact K ∧ IsDual θ μ K φ ν x := by
  obtain ⟨a, ha⟩ := (θ.capHomology_bijective hW hμ hac (show 2 + 2 = 3 + 1 from rfl)).2
    (relInclusion (fun _ => le_rfl) (fun _ => bot_le) 2 x)
  obtain ⟨K, φ, hK, rfl, hφK⟩ := exists_mk_eq a
  have hKc := (hK.image continuous_subtype_val).isClosed
  obtain ⟨ν, hν⟩ := exists_agreesOn hW hμ0 hKc
  have h : IsDual θ μ K φ.1 ν _ := ⟨φ.2.2, hφK, hν, cap_mem_relCycles φ.2.2 hφK
    (hν.boundary_mem hμ0), rfl⟩
  exact ⟨K, φ, ν, hK, injective_relInclusion_empty θ ((h.capHomology_mk hW hKc hμ0 hμ).symm.trans
    ha) ▸ h⟩

/-- The chain in the cap product may be exchanged. -/
theorem IsDual.change {x : θ.Homology univ 2} (h : IsDual θ μ K φ ν x) (hW : IsOpen W)
    (hK : IsClosed (Subtype.val '' K)) (hμ : (EdgeTwist.trivial X R).boundary 3 μ = 0)
    {ν' : TwistedChains W R 4} (hν' : AgreesOn μ K ν') : IsDual θ μ K φ ν' x := by
  have h' : IsDual θ μ K φ ν' _ := ⟨h.coboundary_eq_zero, h.apply_eq_zero, hν',
    cap_mem_relCycles h.coboundary_eq_zero h.apply_eq_zero (hν'.boundary_mem hμ), rfl⟩
  have hμ' := hμ.symm ▸ zero_mem (twistedWithin R (∅ : Set X) 3)
  exact injective_relInclusion_empty θ
    ((h'.capHomology_mk hW hK hμ hμ').symm.trans (h.capHomology_mk hW hK hμ hμ')) ▸ h'

section MapRing

variable {R' : Type} [CommRing R'] (ψ : R →+* R')

/-- A chain that agrees with another one still does so when the coefficients are mapped. -/
theorem AgreesOn.mapCoeffs (h : AgreesOn μ K ν) :
    AgreesOn (mapCoeffs ψ 4 μ) K (mapCoeffs ψ 4 ν) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨Canon.mapCoeffs ψ 5 w, ?_⟩
  rw [awayChains_empty_left] at hw ⊢
  have h := mapCoeffs_mem_within ψ hw
  rw [map_sub, map_sub, boundary_mapCoeffs, show (EdgeTwist.trivial X R).mapRing ψ =
    EdgeTwist.trivial X R' from edgeTwist_ext fun _ => map_one _] at h
  convert h using 3
  exact Finsupp.mapDomain_mapRange _ _ _ (map_zero _) (map_add _)

/-- The cap product when the coefficients are mapped. -/
theorem mapCoeffs_cap {k m n : ℕ} (h : k + m = n) (α : SingularSimplex W k → R)
    (c : TwistedChains W R n) : Canon.mapCoeffs ψ m (θ.cap h α c) =
      (θ.mapRing ψ).cap h (ψ ∘ α) (Canon.mapCoeffs ψ n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ r =>
    rw [mapCoeffs_single, ← smul_single_one σ r, ← smul_single_one σ (ψ r)]
    simp only [map_smul, map_smulₛₗ, EdgeTwist.cap_single, realize_single, one_smul,
      mapCoeffs_single, map_one]
    rfl

/-- The coboundary when the coefficients are mapped. -/
theorem coboundary_mapRing {k : ℕ} (η : EdgeTwist W R) (α : SingularSimplex W k → R) :
    (η.mapRing ψ).coboundary k (ψ ∘ α) = ψ ∘ η.coboundary k α := funext fun σ => by
  simp only [EdgeTwist.coboundary_apply, Function.comp_apply, map_sum, map_mul, map_pow, map_neg,
    map_one]
  rfl

/-- A dual cocycle is still one when the coefficients are mapped. -/
theorem IsDual.mapRing {x : θ.Homology univ 2} (h : IsDual θ μ K φ ν x) :
    IsDual (θ.mapRing ψ) (Canon.mapCoeffs ψ 4 μ) K (ψ ∘ φ) (Canon.mapCoeffs ψ 4 ν)
      (mapRingHomology θ ψ 2 x) := by
  obtain ⟨hφ, hφK, hν, hz, rfl⟩ := h
  refine ⟨(coboundary_mapRing ψ θ.inv φ).trans ?_, fun σ hσ => ?_, hν.mapCoeffs ψ, ?_⟩
  · rw [hφ]
    exact funext fun _ => map_zero ψ
  · exact (congrArg ψ (hφK σ hσ)).trans (map_zero ψ)
  · have e := mapCoeffs_cap (θ := θ) ψ (show 2 + 2 = 4 from rfl) φ ν
    rw [← e]
    exact ⟨mapsTo_relCycles (Canon.mapCoeffs ψ) (fun _ _ h => mapCoeffs_mem_within ψ h)
      (fun _ c hc => by rw [(Submodule.mem_bot R).1 hc, map_zero]; exact zero_mem _)
      (boundary_mapCoeffs θ ψ) hz, rfl⟩

end MapRing

section Push

variable {X' : Type} [TopologicalSpace X'] {W' : Set X'} {f : C(W, W')} {η : EdgeTwist W' R}
  {μ' : TwistedChains X' R 4}

/-- A cocycle that vanishes off a set extends along an open embedding. -/
theorem exists_cocycle_extension (hf : Topology.IsOpenEmbedding f) (hK : IsClosed (f '' K))
    (hφ : (η.comap f).coboundary 2 φ = 0)
    (hφK : ∀ σ : SingularSimplex W 2, range σ ⊆ Kᶜ → φ σ = 0) :
    ∃ ψ : SingularSimplex W' 2 → R, η.coboundary 2 ψ = 0 ∧ (∀ σ, ψ (f.comp σ) = φ σ) ∧
      ∀ σ : SingularSimplex W' 2, range σ ⊆ (f '' K)ᶜ → ψ σ = 0 := by
  have hi : Function.Injective fun σ : SingularSimplex W 2 => f.comp σ := fun _ _ h =>
    ContinuousMap.ext fun t => hf.injective (DFunLike.congr_fun h t)
  let χ : SingularSimplex W' 2 → R := Function.extend (fun σ => f.comp σ) φ 0
  have hχ : ∀ σ, χ (f.comp σ) = φ σ := fun σ => hi.extend_apply _ _ σ
  have hχ0 : ∀ σ : SingularSimplex W' 2, range σ ⊆ (f '' K)ᶜ → χ σ = 0 := fun σ hσ => by
    by_cases h : ∃ τ : SingularSimplex W 2, f.comp τ = σ
    · obtain ⟨τ, rfl⟩ := h
      exact (hχ τ).trans (hφK τ (by
        rintro _ ⟨t, rfl⟩ ht
        exact hσ ⟨t, rfl⟩ ⟨_, ht, rfl⟩))
    · exact Function.extend_apply' _ _ _ h
  have hd : ∀ σ : SingularSimplex W' 3, (∃ b : Bool, range σ ⊆ cond b (range f) (f '' K)ᶜ) →
      η.coboundary 2 χ σ = 0 := by
    rintro σ ⟨_ | _, hσ⟩
    · rw [EdgeTwist.coboundary_apply]
      exact Finset.sum_eq_zero fun i _ => by
        rw [hχ0 _ ((range_comp_subset_range _ σ).trans hσ), mul_zero]
    · choose g hg using fun t => hσ ⟨t, rfl⟩
      obtain ⟨τ, rfl⟩ : ∃ τ : SingularSimplex W 3, f.comp τ = σ :=
        ⟨⟨g, hf.isEmbedding.continuous_iff.2 (by simpa [Function.comp_def, hg] using
          σ.continuous)⟩, ContinuousMap.ext hg⟩
      refine (congrFun (η.coboundary_comap f χ) τ).symm.trans ?_
      rw [show (fun σ => χ (f.comp σ)) = φ from funext hχ, hφ]
      rfl
  obtain ⟨ψ, hψ, h⟩ := η.exists_cocycle_eq_on_small
    (U := fun b : Bool => cond b (range f) (f '' K)ᶜ)
    (fun b => by cases b; exacts [hK.isOpen_compl, hf.isOpen_range])
    (fun y => (em (y ∈ range f)).elim (fun h => ⟨true, h⟩)
      fun h => ⟨false, fun hy => h (image_subset_range _ _ hy)⟩) hd
  refine ⟨ψ, hψ, fun σ => (h _ ⟨true, ?_⟩).trans (hχ σ), fun σ hσ => (h σ ⟨false, hσ⟩).trans
    (hχ0 σ hσ)⟩
  rintro _ ⟨t, rfl⟩
  exact ⟨σ t, rfl⟩

/-- **The dual cocycles in a larger open set.**  If a chain agrees on the compact set with the
chains of both spaces, a dual cocycle extends to one of the image of the class. -/
theorem IsDual.push {η : EdgeTwist W' R} {x : (η.comap f).Homology univ 2}
    (h : IsDual (η.comap f) μ K φ ν x) (hf : Topology.IsOpenEmbedding f) (hK : IsClosed (f '' K))
    (hν : AgreesOn μ' (f '' K) (pushTwisted R f 4 ν)) :
    ∃ ψ : SingularSimplex W' 2 → R, (∀ σ, ψ (f.comp σ) = φ σ) ∧
      IsDual η μ' (f '' K) ψ (pushTwisted R f 4 ν) (pushHomology η f 2 x) := by
  obtain ⟨hφ, hφK, -, hz, rfl⟩ := h
  obtain ⟨ψ, hψ, hψφ, hψK⟩ := exists_cocycle_extension (η := η.inv) hf hK hφ hφK
  have e := cap_pushTwisted (show 2 + 2 = 4 from rfl) η f ψ ν
  rw [funext hψφ] at e
  refine ⟨ψ, hψφ, hψ, hψK, hν, ?_⟩
  rw [e]
  exact ⟨mapsTo_relCycles (pushTwisted R f)
    (fun _ _ hc => pushTwisted_mem_within f (mapsTo_univ _ _) hc)
    (fun _ c hc => by rw [(Submodule.mem_bot R).1 hc, map_zero]; exact zero_mem _)
    (fun _ => η.boundary_pushTwisted f) hz, rfl⟩

end Push

end Dual

end HandleCalculus.Gompf
