import Canon.AlgebraicTopology.CompactSupportCohomology
import Canon.Lemmas.StatementNotions.CompactSupport.Supported

/-!
# Limits of relative cohomology and cohomology with compact supports

For a directed family of decreasing subsets `S p` of a space `X` the proofs use the limit of the
relative cohomology `H^n(X, S p)`.  If the `S p` are the complements of a cofinal family of compact
sets, this limit is the official cohomology with compact supports of `X`.  For an open subset `U` of
a Hausdorff space and the complements of the compact subsets of `U`, it is the official cohomology
with compact supports of `U`.
-/

open TopologicalSpace AlgebraicTopology StatementNotions

noncomputable section

namespace Published3.Links.CompactSupports

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] (A : Type) [AddCommGroup A]
  [Module R A] {P : Type} [Preorder P] [DecidableEq P] [IsDirectedOrder P] [Nonempty P]

/-- **Complements of compact sets.** If the sets `S p` are the complements of a cofinal increasing
family of compact sets `κ p`, the limit of the `H^n(X, S p)` is the official cohomology with compact
supports, compatibly with the canonical maps of the terms. -/
theorem exists_limitAbs_equiv {S : P → Set X} (hS : Antitone S) (κ : P → Compacts X)
    (hκ : Monotone κ) (hcof : ∀ L, ∃ p, L ≤ κ p) (h : ∀ p, S p = (κ p : Set X)ᶜ) (n : ℕ) :
    ∃ e : limitAbs R A hS n ≃ₗ[R] compactSupportCohomology R X A n,
      ∀ (p : P) (c : relativeCohomology R X A (S p) n),
        e (Module.DirectLimit.of R P _ _ p c) =
          compactSupportCohomology.ι R A n (κ p) (restrictAbs R A n (h p).ge c) := by
  classical
  exact exists_directLimit_equiv_of_cofinal
    (fA := fun (K L : Compacts X) hle =>
      relativeCohomology.complRestrict R A n (SetLike.coe_subset_coe.2 hle)) κ hκ hcof
    (fG := fun _ _ hle => restrictAbs R A n (hS hle))
    (fun p => restrictAbs R A n (h p).ge)
    (fun p => Function.bijective_iff_has_inverse.2
      ⟨restrictAbs R A n (h p).le, fun c => by rw [restrictAbs_restrictAbs, restrictAbs_self],
        fun c => by rw [restrictAbs_restrictAbs, restrictAbs_self]⟩)
    fun p q hpq c => by
      rw [restrictAbs_restrictAbs]
      exact (restrictAbs_restrictAbs R A n (h p).ge
        (Set.compl_subset_compl.2 (SetLike.coe_subset_coe.2 (hκ hpq))) c).symm

/-- The compact subsets of `X`, with the complements as sets `S p`: the limit is the official
cohomology with compact supports of `X`. -/
theorem limitAbs_compacts_eq (n : ℕ) :
    letI := Classical.decEq (Compacts X)
    limitAbs R A (P := Compacts X) (S := fun K => (K : Set X)ᶜ)
        (fun _ _ h => Set.compl_subset_compl.2 (SetLike.coe_subset_coe.2 h)) n =
      compactSupportCohomology R X A n :=
  rfl

/-- A compact subset of `X` that lies in `U`, as a compact subset of `U`. -/
def compactIn {U : Set X} (K : CompactsIn U) : Compacts ↥U :=
  ⟨Subtype.val ⁻¹' (K.1 : Set X),
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by simpa using K.2)).2 K.1.isCompact⟩

/-- The restriction `H^n(X, X - K) → H^n(U, U - K)` to an open set `U` that contains the compact
set `K`. -/
def restrictTo (n : ℕ) {U : Set X} (K : CompactsIn U) :
    relativeCohomology R X A (K.1 : Set X)ᶜ n →ₗ[R]
      relativeCohomology R ↥U A (compactIn K : Set ↥U)ᶜ n :=
  relativeCohomology.map R A n ((ContinuousMap.id X).restrict U) fun _ hx => hx

/-- Excision: the restriction to `U` is bijective. -/
theorem restrictTo_bijective [T2Space X] (n : ℕ) {U : Set X} (hU : IsOpen U) (K : CompactsIn U) :
    Function.Bijective (restrictTo R A n K) := by
  have hr : Set.range ((ContinuousMap.id X).restrict U) = U := Subtype.range_coe
  refine relativeCohomology.bijective_map_excision R A ((ContinuousMap.id X).restrict U)
    Topology.IsEmbedding.subtypeVal (K.1 : Set X)ᶜ ?_ n fun _ hx => hx
  rw [hr, hU.interior_eq, K.1.isCompact.isClosed.isOpen_compl.interior_eq]
  exact Set.eq_univ_of_forall fun x => (em (x ∈ (K.1 : Set X))).imp (fun h => K.2 h) id

/-- The compact subsets of `X` in `U` become larger with the compact subsets of `U`. -/
theorem compactIn_mono {U : Set X} {K L : CompactsIn U} (h : K ≤ L) :
    (compactIn K : Set ↥U) ⊆ compactIn L :=
  fun _ hx => (show (K.1 : Set X) ⊆ L.1 from h) hx

/-- The restrictions to `U` commute with the transition maps. -/
theorem restrictTo_restrictAbs (n : ℕ) {U : Set X} {K L : CompactsIn U} (h : K ≤ L)
    (c : relativeCohomology R X A (K.1 : Set X)ᶜ n) :
    restrictTo R A n L (restrictAbs R A n (antitone_compl_compactsIn U h) c) =
      relativeCohomology.complRestrict R A n (compactIn_mono h) (restrictTo R A n K c) := by
  have hm : Set.MapsTo ((ContinuousMap.id X).restrict U) (compactIn L : Set ↥U)ᶜ (K.1 : Set X)ᶜ :=
    fun x hx hK => hx (compactIn_mono h hK)
  exact (relativeCohomology.map_map R A n (ContinuousMap.id X) ((ContinuousMap.id X).restrict U)
    _ _ c hm).trans (relativeCohomology.map_map R A n ((ContinuousMap.id X).restrict U)
      (ContinuousMap.id ↥U) _ _ c hm).symm

open Classical in
/-- **Open subsets.** For an open subset `U` of a Hausdorff space `X`, the limit of the
`H^n(X, X - K)` over the compact subsets `K` of `U` is the official cohomology with compact supports
of the space `U`; on the terms the isomorphism is the restriction to `U`. -/
theorem exists_supportedCohomology_equiv [T2Space X] {U : Set X} (hU : IsOpen U) (n : ℕ) :
    ∃ e : supportedCohomology R A U n ≃ₗ[R] compactSupportCohomology R ↥U A n,
      ∀ (K : CompactsIn U) (c : relativeCohomology R X A (K.1 : Set X)ᶜ n),
        e (Module.DirectLimit.of R (CompactsIn U) _ _ K c) =
          compactSupportCohomology.ι R A n (compactIn K) (restrictTo R A n K c) :=
  exists_directLimit_equiv_of_cofinal
    (fA := fun (K L : Compacts ↥U) hle =>
      relativeCohomology.complRestrict R A n (SetLike.coe_subset_coe.2 hle)) compactIn
    (fun _ _ h => compactIn_mono h)
    (fun L => ⟨⟨L.map Subtype.val continuous_subtype_val, by simp⟩, fun x hx => ⟨x, hx, rfl⟩⟩)
    (fG := fun _ _ hle => restrictAbs R A n (antitone_compl_compactsIn U hle))
    (restrictTo R A n) (restrictTo_bijective R A n hU)
    fun _ _ h c => restrictTo_restrictAbs R A n h c

end Published3.Links.CompactSupports
