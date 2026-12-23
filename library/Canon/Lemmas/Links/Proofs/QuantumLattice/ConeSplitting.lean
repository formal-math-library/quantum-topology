/-
Two descriptions of the decomposition of an automorphism along cones.
-/
import Canon.Lemmas.Links.QuantumLattice.AutOn
import Canon.Lemmas.Links.QuantumLattice.RegionSplitting
import Canon.Lemmas.Quantum.Lattice.TwoDim.BlockDiagonal
import Canon.Lemmas.Quantum.Lattice.TwoDim.ConeGeometry
import Canon.Lemmas.Quantum.Lattice.TwoDim.PlanarCone
import Canon.Published.QuantumLattice.PlanarAut

/-!
# Decompositions along cones and splittings of blocks

The index of a symmetry protected phase of a planar quantum spin system is built from automorphisms
that factor along cones.  The library has two versions of this condition.  The decompositions
`Published.QuantumLattice.IsConeDecomposition` write an automorphism, up to an inner one, as a
product of two layers of automorphisms of the pieces between the cones of nine angles.  The
splittings `Quantum.Lattice.ConeBlocks.IsSplitting` ask of two automorphisms `τ` and `σ` that they
preserve the algebras of the sets that make up some blocks, such as the halves of two cones, and
that `τ` is on the halves of the inner cone an automorphism of these.

Both versions describe the same automorphisms: those with a decomposition along nine cones are, up
to inner automorphisms, the products `τ * σ` for which `τ` and `σ` split all blocks that the cones
cut out.  Here `τ` belongs to the cones at which the pieces of the outer layer meet, and `σ` to the
edges of the strips of the inner layer.

## Main results

* `Published.Links.ConeSplitting.exists_isConeDecomposition_iff`: the two versions agree.
* `Published.Links.ConeSplitting.exists_isSplitting_iff`: splittings in terms of preserved algebras.
* `Published.Links.ConeSplitting.isCutOut_coneBlocks`: the blocks of two cones are cut out by cones.
-/

namespace Published.Links.ConeSplitting

open Quantum.Lattice Published.QuantumLattice

variable {n : ℕ} {A : Type*} [CStarAlgebra A]

section Blocks

variable {V : Type*} [DecidableEq V] {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => n) ι} {B : ConeBlocks V} {σ τ : A ≃⋆ₐ[ℂ] A}

/-- The automorphisms `σ` and `τ` split some blocks, for suitable automorphisms of the halves of the
inner cone, exactly if they preserve the algebras of the sets of the blocks. -/
theorem exists_isSplitting_iff : (∃ τL τR, ConeBlocks.IsSplitting hι B σ τ τL τR) ↔
    (∀ X ∈ [B.CL, B.CR, B.outer, B.KL, B.KR], τ ∈ hι.blockPreserving X) ∧
      ∀ X ∈ [B.L, B.R, B.top], σ ∈ hι.blockPreserving X := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  constructor
  · rintro ⟨τL, τR, h⟩
    exact ⟨⟨h.τ_CL, h.τ_CR, h.τ_outer, h.τ_KL.1, h.τ_KR.1⟩, h.σ_L, h.σ_R, h.σ_top⟩
  · rintro ⟨⟨hCL, hCR, ho, hKL, hKR⟩, hL, hR, ht⟩
    obtain ⟨τL, hτL, heL⟩ := exists_mem_supportedAut hι hCL
    obtain ⟨τR, hτR, heR⟩ := exists_mem_supportedAut hι hCR
    refine ⟨τL, τR, hL, hR, ht, hCL, hCR, ho, ?_, ⟨hKL, mem_blockPreserving_compl hι hKL⟩,
      ⟨hKR, mem_blockPreserving_compl hι hKR⟩, hτL, hτR, heL, heR⟩
    have h := mem_blockPreserving_compl hι
      (hι.mem_blockPreserving_union (hι.mem_blockPreserving_union hCL hCR) ho)
    rwa [ConeBlocks.outer, Set.union_sdiff_self, Set.compl_union, Set.inter_comm,
      ← Set.sdiff_eq] at h

/-- The automorphisms of the halves of the inner cone are determined by `τ`. -/
theorem eq_and_eq_of_isSplitting {σ' τL τR τL' τR' : A ≃⋆ₐ[ℂ] A}
    (h : ConeBlocks.IsSplitting hι B σ τ τL τR) (h' : ConeBlocks.IsSplitting hι B σ' τ τL' τR') :
    τL = τL' ∧ τR = τR' := by
  have key : ∀ {P : Set V} {f g : A ≃⋆ₐ[ℂ] A}, f ∈ hι.supportedAut P → g ∈ hι.supportedAut P →
      (∀ a ∈ hι.regionAlgebra P, τ a = f a) → (∀ a ∈ hι.regionAlgebra P, τ a = g a) → f = g :=
    fun {_ f g} hf hg hτ hτ' => StarAlgEquiv.ext fun a =>
      DFunLike.congr_fun (hι.eq_of_eqOn_regionAlgebra (f := (f : A →⋆ₐ[ℂ] A))
        (g := (g : A →⋆ₐ[ℂ] A)) (fun b hb => (hτ b hb).symm.trans (hτ' b hb))
        fun b hb => (hf.1 b hb).trans (hg.1 b hb).symm) a
  exact ⟨key h.τL_mem h'.τL_mem h.τL_eq h'.τL_eq, key h.τR_mem h'.τR_mem h.τR_eq h'.τR_eq⟩

end Blocks

variable {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => n) ι} {C Γ : Set (Fin 2 → ℤ)} {e : A ≃⋆ₐ[ℂ] A}

/-- The half planes for the two values of the sign are complementary. -/
theorem halfPlane_false (i : Fin 2) : halfPlane i false = (halfPlane i true)ᶜ := by
  ext p
  simp [halfPlane]

/-- An automorphism that is supported in a region and preserves one half of it is the product of
automorphisms of the two halves, which preserve everything that the automorphism preserves. -/
theorem exists_halves {i : Fin 2} (he : e ∈ hι.supportedAut Γ)
    (hi : e ∈ hι.blockPreserving (Γ ∩ halfPlane i true)) :
    ∃ f : Bool → A ≃⋆ₐ[ℂ] A, (∀ s, f s ∈ hι.supportedAut (Γ ∩ halfPlane i s)) ∧
      e = f false * f true ∧ ∀ s S, e ∈ hι.blockPreserving S → f s ∈ hι.blockPreserving S := by
  obtain ⟨g, hg, h, hh, rfl, hS⟩ := exists_eq_mul hι he hi
  have h1 : Γ ∩ (Γ ∩ halfPlane i true) = Γ ∩ halfPlane i true :=
    Set.inter_eq_right.2 Set.inter_subset_left
  have h2 : Γ \ (Γ ∩ halfPlane i true) = Γ ∩ halfPlane i false := by
    rw [Set.sdiff_self_inter, halfPlane_false, Set.sdiff_eq]
  refine ⟨fun s => if s then g else h, Bool.forall_bool.2 ⟨h2 ▸ hh, h1 ▸ hg⟩,
    (hι.commute_of_supportedAut hg hh ?_).eq,
    Bool.forall_bool.2 ⟨fun S h => (hS S h).2, fun S h => (hS S h).1⟩⟩
  exact Set.disjoint_left.2 fun _ h h' => h'.2 h.2

/-- The tensor products of automorphisms of the two halves of a region are the automorphisms that
are supported in the region and preserve one half. -/
theorem isHalvesAut_iff {i : Fin 2} : IsHalvesAut hι i Γ e ↔
    e ∈ hι.supportedAut Γ ∧ e ∈ hι.blockPreserving (Γ ∩ halfPlane i true) := by
  refine ⟨?_, fun ⟨he, hi⟩ => ?_⟩
  · rintro ⟨f, hf, rfl⟩
    have h := fun s => isAutOn_iff_mem_supportedAut.1 (hf s)
    have hd : Disjoint (Γ ∩ halfPlane i false) (Γ ∩ halfPlane i true) :=
      halfPlane_false i ▸ Set.disjoint_left.2 fun _ h h' => h.2 h'.2
    exact ⟨mul_mem (hι.supportedAut_mono Set.inter_subset_left (h false))
      (hι.supportedAut_mono Set.inter_subset_left (h true)),
      mul_mem (hι.mem_blockPreserving_of_disjoint (h false) hd)
        (hι.mem_blockPreserving_of_subset (h true) subset_rfl)⟩
  · obtain ⟨f, hf, h, -⟩ := exists_halves he hi
    exact ⟨f, fun s => isAutOn_iff_mem_supportedAut.2 (hf s), h⟩

/-- The tensor products of automorphisms of the four quarters of a region are the automorphisms that
are supported in the region and preserve the right and the upper half. -/
theorem isQuartersAut_iff : IsQuartersAut hι Γ e ↔ e ∈ hι.supportedAut Γ ∧
    e ∈ hι.blockPreserving (Γ ∩ halfPlane 0 true) ∧
    e ∈ hι.blockPreserving (Γ ∩ halfPlane 1 true) := by
  refine ⟨?_, fun ⟨he, h0, h1⟩ => ?_⟩
  · rintro ⟨f, hf, rfl⟩
    have h := fun s t => isAutOn_iff_mem_supportedAut.1 (hf s t)
    have hd : ∀ i, Disjoint (halfPlane i false) (halfPlane i true) := fun i =>
      halfPlane_false i ▸ disjoint_compl_left
    have hs : ∀ s t, f s t ∈ hι.supportedAut Γ := fun s t =>
      hι.supportedAut_mono (Set.inter_subset_left.trans Set.inter_subset_left) (h s t)
    have hb : ∀ s t, f s t ∈ hι.blockPreserving (Γ ∩ halfPlane 0 true) ∧
        f s t ∈ hι.blockPreserving (Γ ∩ halfPlane 1 true) := fun s t => by
      constructor
      · cases s
        · exact hι.mem_blockPreserving_of_disjoint (h _ _) ((hd 0).mono
            (fun _ h => h.1.2) Set.inter_subset_right)
        · exact hι.mem_blockPreserving_of_subset (h _ _) Set.inter_subset_left
      · cases t
        · exact hι.mem_blockPreserving_of_disjoint (h _ _) ((hd 1).mono
            (fun _ h => h.2) Set.inter_subset_right)
        · exact hι.mem_blockPreserving_of_subset (h _ _) fun _ h => ⟨h.1.1, h.2⟩
    exact ⟨mul_mem (mul_mem (hs _ _) (hs _ _)) (mul_mem (hs _ _) (hs _ _)),
      mul_mem (mul_mem (hb _ _).1 (hb _ _).1) (mul_mem (hb _ _).1 (hb _ _).1),
      mul_mem (mul_mem (hb _ _).2 (hb _ _).2) (mul_mem (hb _ _).2 (hb _ _).2)⟩
  · obtain ⟨f, hf, rfl, hS⟩ := exists_halves he h0
    have h : ∀ s, ∃ g : Bool → A ≃⋆ₐ[ℂ] A,
        (∀ t, g t ∈ hι.supportedAut (Γ ∩ halfPlane 0 s ∩ halfPlane 1 t)) ∧
        f s = g false * g true := fun s => by
      obtain ⟨g, hg, hg', -⟩ := exists_halves (i := 1) (hf s) (by
        have := mem_blockPreserving_inter hι
          (hι.mem_blockPreserving_of_subset (hf s) subset_rfl) (hS s _ h1)
        rwa [show Γ ∩ halfPlane 0 s ∩ (Γ ∩ halfPlane 1 true) =
          Γ ∩ halfPlane 0 s ∩ halfPlane 1 true by ext p; simp; tauto] at this)
      exact ⟨g, hg, hg'⟩
    choose g hg hg' using h
    exact ⟨g, fun s t => isAutOn_iff_mem_supportedAut.2 (hg s t), by rw [hg' false, hg' true]⟩

variable (hι C) in
/-- The automorphisms that preserve the algebras of `C`, of its right half and of the upper half of
its complement. -/
def cutAut : Subgroup (A ≃⋆ₐ[ℂ] A) :=
  hι.blockPreserving C ⊓ hι.blockPreserving (C ∩ halfPlane 0 true) ⊓
    hι.blockPreserving (halfPlane 1 true \ C)

/-- The set `X` of sites is a union of the pieces into which the sets `C i`, such as nested cones,
cut the square lattice. Two sites lie in one piece if they lie in the same of the sets, on the same
side, left or right, if inside one of them, and on the same side, upper or lower, if outside one of
them. -/
def IsCutOut {κ : Type*} (C : κ → Set (Fin 2 → ℤ)) (X : Set (Fin 2 → ℤ)) : Prop :=
  ∀ p q, (∀ i, (p ∈ C i ↔ q ∈ C i) ∧
    (p ∈ C i → (p ∈ halfPlane 0 true ↔ q ∈ halfPlane 0 true)) ∧
    (p ∉ C i → (p ∈ halfPlane 1 true ↔ q ∈ halfPlane 1 true))) → p ∈ X → q ∈ X

section Pieces

variable {κ : Type*} {C : κ → Set (Fin 2 → ℤ)}

/-- The left and the right half of each of the sets are unions of pieces. -/
theorem isCutOut_inter (i : κ) (s : Bool) : IsCutOut C (C i ∩ halfPlane 0 s) := fun _ _ h hp => by
  refine ⟨(h i).1.1 hp.1, ?_⟩
  cases s
  · rw [halfPlane_false]
    exact fun hq => (halfPlane_false 0).subset hp.2 (((h i).2.1 hp.1).2 hq)
  · exact ((h i).2.1 hp.1).1 hp.2

/-- The upper half of the complement of each of the sets is a union of pieces. -/
theorem isCutOut_sdiff (i : κ) : IsCutOut C (halfPlane 1 true \ C i) := fun _ _ h hp =>
  ⟨((h i).2.2 hp.2).1 hp.1, fun hq => hp.2 ((h i).1.2 hq)⟩

/-- The automorphisms that preserve all unions of pieces. -/
theorem forall_isCutOut_iff [Finite κ] :
    (∀ X, IsCutOut C X → e ∈ hι.blockPreserving X) ↔ ∀ i, e ∈ cutAut hι (C i) := by
  refine ⟨fun h i => ⟨⟨h _ fun _ _ hpq hp => (hpq i).1.1 hp, h _ (isCutOut_inter i true)⟩,
    h _ (isCutOut_sdiff i)⟩, fun h X hX => ?_⟩
  refine mem_blockPreserving_of_finite hι (κ := κ × Fin 3)
    (G := fun x => ![C x.1, C x.1 ∩ halfPlane 0 true, halfPlane 1 true \ C x.1] x.2) ?_ ?_
  · rintro ⟨i, j⟩
    fin_cases j
    · exact (h i).1.1
    · exact (h i).1.2
    · exact (h i).2
  · refine fun p q hpq => hX p q fun i => ?_
    have h0 : p ∈ C i ↔ q ∈ C i := hpq (i, 0)
    have h1 : p ∈ C i ∩ halfPlane 0 true ↔ q ∈ C i ∩ halfPlane 0 true := hpq (i, 1)
    have h2 : p ∈ halfPlane 1 true \ C i ↔ q ∈ halfPlane 1 true \ C i := hpq (i, 2)
    rw [Set.mem_inter_iff, Set.mem_inter_iff] at h1
    rw [Set.mem_sdiff, Set.mem_sdiff] at h2
    tauto

end Pieces

/-- An automorphism that is supported inside `C` and preserves its right half is cut along `C`. -/
theorem mem_cutAut_of_subset (he : e ∈ hι.supportedAut Γ) (h : Γ ⊆ C)
    (h0 : e ∈ hι.blockPreserving (Γ ∩ halfPlane 0 true)) : e ∈ cutAut hι C := by
  refine ⟨⟨hι.mem_blockPreserving_of_subset he h, mem_blockPreserving_of_inter hι he ?_⟩,
    hι.mem_blockPreserving_of_disjoint he (Set.disjoint_left.2 fun _ hp hp' => hp'.2 (h hp))⟩
  rwa [← Set.inter_assoc, Set.inter_eq_left.2 h]

/-- An automorphism that is supported outside `C` and preserves the upper half is cut along `C`. -/
theorem mem_cutAut_of_disjoint (he : e ∈ hι.supportedAut Γ) (h : Disjoint Γ C)
    (h1 : e ∈ hι.blockPreserving (Γ ∩ halfPlane 1 true)) : e ∈ cutAut hι C := by
  refine ⟨⟨hι.mem_blockPreserving_of_disjoint he h,
    hι.mem_blockPreserving_of_disjoint he (h.mono_right Set.inter_subset_left)⟩,
    mem_blockPreserving_of_inter hι he ?_⟩
  rwa [← Set.inter_sdiff_assoc, (h.mono_left Set.inter_subset_left).sdiff_eq_left]

/-- The automorphisms of the region between two sets that are cut along both are the tensor products
of automorphisms of the four quarters of the region. -/
theorem isQuartersAut_of_mem_cutAut {D : Set (Fin 2 → ℤ)} (he : e ∈ hι.supportedAut (D \ C))
    (hC : e ∈ cutAut hι C) (hD : e ∈ cutAut hι D) : IsQuartersAut hι (D \ C) e := by
  have h0 := mem_blockPreserving_inter hι hD.1.2 (mem_blockPreserving_compl hι hC.1.1)
  have h1 := mem_blockPreserving_inter hι hD.1.1 hC.2
  refine isQuartersAut_iff.2 ⟨he, ?_, ?_⟩
  · rwa [Set.sdiff_eq, Set.inter_right_comm]
  · rwa [Set.sdiff_inter_right_comm, Set.inter_sdiff_assoc]

/-- Every automorphism is supported in the whole lattice. -/
theorem mem_supportedAut_univ (e : A ≃⋆ₐ[ℂ] A) : e ∈ hι.supportedAut Set.univ :=
  mem_supportedAut_of_eqOn_compl hι fun a ha =>
    hι.apply_eq_biUnion (κ := Unit) (P := fun _ => Set.univ) (e : A →⋆ₐ[ℂ] A)
      (StarAlgHom.id ℂ A) ∅ (by simp) (by simpa using ha)

section Layers

variable {C : Fin 9 → Set (Fin 2 → ℤ)}

/-- An automorphism that is cut along three of the sets is the product of automorphisms of the
regions between them. -/
theorem exists_outer_layer (h1 : e ∈ cutAut hι (C 1)) (h4 : e ∈ cutAut hι (C 4))
    (h7 : e ∈ cutAut hι (C 7)) : ∃ τ : Fin 4 → A ≃⋆ₐ[ℂ] A, IsHalvesAut hι 0 (C 1) (τ 0) ∧
      IsQuartersAut hι (C 4 \ C 1) (τ 1) ∧ IsQuartersAut hι (C 7 \ C 4) (τ 2) ∧
      IsHalvesAut hι 1 (C 7)ᶜ (τ 3) ∧ e = τ 0 * τ 1 * τ 2 * τ 3 := by
  have hcut : ∀ {f g : A ≃⋆ₐ[ℂ] A} {D}, (∀ S, f ∈ hι.blockPreserving S →
      g ∈ hι.blockPreserving S) → f ∈ cutAut hι D → g ∈ cutAut hι D := fun h hf =>
    ⟨⟨h _ hf.1.1, h _ hf.1.2⟩, h _ hf.2⟩
  obtain ⟨τ₀, h₀, r, hr, rfl, hS⟩ := exists_eq_mul hι (mem_supportedAut_univ e) h1.1.1
  have hS₀ := fun S h => (hS S h).1
  have hSr := fun S h => (hS S h).2
  obtain ⟨τ₁, h₁, s, hs, rfl, hS'⟩ := exists_eq_mul hι hr (hSr _ h4.1.1)
  have hS₁ := fun S h => (hS' S (hSr S h)).1
  have hSs := fun S h => (hS' S (hSr S h)).2
  obtain ⟨τ₂, h₂, τ₃, h₃, rfl, hS''⟩ := exists_eq_mul hι hs (hSs _ h7.1.1)
  have hS₂ := fun S h => (hS'' S (hSs S h)).1
  have hS₃ := fun S h => (hS'' S (hSs S h)).2
  refine ⟨![τ₀, τ₁, τ₂, τ₃], isHalvesAut_iff.2 ⟨hι.supportedAut_mono (fun p hp => hp.2) h₀,
      hS₀ _ h1.1.2⟩,
    isQuartersAut_of_mem_cutAut (hι.supportedAut_mono ?_ h₁) (hcut hS₁ h1) (hcut hS₁ h4),
    isQuartersAut_of_mem_cutAut (hι.supportedAut_mono ?_ h₂) (hcut hS₂ h4) (hcut hS₂ h7),
    isHalvesAut_iff.2 ⟨hι.supportedAut_mono (fun p hp => hp.2) h₃, ?_⟩, ?_⟩
  · exact fun p hp => ⟨hp.2, hp.1.2⟩
  · exact fun p hp => ⟨hp.2, hp.1.2⟩
  · have := hS₃ _ h7.2
    rwa [Set.sdiff_eq, Set.inter_comm] at this
  · simp [mul_assoc]

variable (hC : Monotone C)
include hC

/-- A tensor product of automorphisms of the four quarters of the region between two nested sets is
cut along every set that does not divide the region. -/
theorem mem_cutAut_of_isQuartersAut {a b j : Fin 9} (h : IsQuartersAut hι (C b \ C a) e)
    (hj : j ≤ a ∨ b ≤ j) : e ∈ cutAut hι (C j) := by
  obtain ⟨he, h0, h1⟩ := isQuartersAut_iff.1 h
  rcases hj with hj | hj
  · exact mem_cutAut_of_disjoint he (Set.disjoint_left.2 fun p hp hp' => hp.2 (hC hj hp')) h1
  · exact mem_cutAut_of_subset he (Set.sdiff_subset.trans (hC hj)) h0

/-- An automorphism that is supported in three strips around nested sets and cut along their edges
is the product of automorphisms of the strips. -/
theorem exists_inner_layer
    (he : e ∈ hι.supportedAut (C 2 \ C 0 ∪ C 5 \ C 3 ∪ C 8 \ C 6))
    (h : ∀ j ∈ [0, 2, 3, 5, 6, 8], e ∈ cutAut hι (C j)) : ∃ σ : Fin 3 → A ≃⋆ₐ[ℂ] A,
      IsQuartersAut hι (C 2 \ C 0) (σ 0) ∧ IsQuartersAut hι (C 5 \ C 3) (σ 1) ∧
      IsQuartersAut hι (C 8 \ C 6) (σ 2) ∧ e = σ 0 * σ 1 * σ 2 := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
  obtain ⟨h0, h2, h3, h5, h6, h8⟩ := h
  have hcut : ∀ {f g : A ≃⋆ₐ[ℂ] A} {D}, (∀ S, f ∈ hι.blockPreserving S →
      g ∈ hι.blockPreserving S) → f ∈ cutAut hι D → g ∈ cutAut hι D := fun h hf =>
    ⟨⟨h _ hf.1.1, h _ hf.1.2⟩, h _ hf.2⟩
  obtain ⟨σ₀, h₀, r, hr, rfl, hS⟩ := exists_eq_mul hι he h2.1.1
  have hS₀ := fun S h => (hS S h).1
  have hSr := fun S h => (hS S h).2
  obtain ⟨σ₁, h₁, σ₂, h₂, rfl, hS'⟩ := exists_eq_mul hι hr (hSr _ h5.1.1)
  have hS₁ := fun S h => (hS' S (hSr S h)).1
  have hS₂ := fun S h => (hS' S (hSr S h)).2
  refine ⟨![σ₀, σ₁, σ₂],
    isQuartersAut_of_mem_cutAut (hι.supportedAut_mono ?_ h₀) (hcut hS₀ h0) (hcut hS₀ h2),
    isQuartersAut_of_mem_cutAut (hι.supportedAut_mono ?_ h₁) (hcut hS₁ h3) (hcut hS₁ h5),
    isQuartersAut_of_mem_cutAut (hι.supportedAut_mono ?_ h₂) (hcut hS₂ h6) (hcut hS₂ h8),
    by simp [mul_assoc]⟩
  · rintro p ⟨(h | h) | h, h'⟩
    · exact h
    · exact absurd (hC (by decide) h') h.2
    · exact absurd (hC (by decide) h') h.2
  · rintro p ⟨⟨(h | h) | h, h''⟩, h'⟩
    · exact absurd h.1 h''
    · exact h
    · exact absurd (hC (by decide) h') h.2
  · rintro p ⟨⟨(h | h) | h, h''⟩, h'⟩
    · exact absurd h.1 h''
    · exact absurd h.1 h'
    · exact h

end Layers

/-- An automorphism of a region is cut along a set if it is cut along one that has the same part in
the region. -/
theorem mem_cutAut_of_inter_eq {D : Set (Fin 2 → ℤ)} (he : e ∈ hι.supportedAut Γ)
    (hD : e ∈ cutAut hι D) (h : ∀ p ∈ Γ, p ∈ C ↔ p ∈ D) : e ∈ cutAut hι C := by
  have key : ∀ X Y, (∀ p ∈ Γ, p ∈ X ↔ p ∈ Y) → e ∈ hι.blockPreserving Y →
      e ∈ hι.blockPreserving X := fun X Y hXY hY => by
    refine mem_blockPreserving_of_inter hι he ?_
    rw [show Γ ∩ X = Γ ∩ Y from Set.ext fun p => and_congr_right (hXY p)]
    exact mem_blockPreserving_inter hι (hι.mem_blockPreserving_of_subset he subset_rfl) hY
  exact ⟨⟨key _ _ h hD.1.1, key _ _ (fun p hp => and_congr_left fun _ => h p hp) hD.1.2⟩,
    key _ _ (fun p hp => and_congr_right fun _ => not_congr (h p hp)) hD.2⟩

/-- Blocks with no inner cone and no upper set, in which `X` is the left half of the outer cone and
`Y` the left surroundings. -/
def testBlocks {V : Type*} (X Y : Set V) : ConeBlocks V where
  U := ∅
  CL := ∅
  CR := ∅
  L := Y
  R := ∅
  T := ∅
  KL := X
  KR := ∅
  CL_subset := Set.empty_subset _
  CR_subset := subset_rfl
  disjoint := Set.disjoint_empty _
  disjoint_K := Set.disjoint_empty _
  outer_subset := Set.sdiff_subset
  T_subset := subset_rfl
  CL_subset_K := Set.empty_subset _
  CR_subset_K := subset_rfl
  stripL_subset := fun _ h => absurd h.1 (Set.notMem_empty _)
  stripR_subset := fun _ h => absurd h.1 (Set.notMem_empty _)

/-- **`Published.QuantumLattice.IsConeDecomposition` and `Quantum.Lattice.ConeBlocks.IsSplitting`
agree.** An automorphism `α` has a decomposition along the cones of nine angles exactly if it is, up
to an inner automorphism, a product `τ * σ` such that `σ` and `τ` split all blocks that the cones
cut out: the sets of the blocks that concern `τ` are unions of pieces for the cones of `θ 1`, `θ 4`
and `θ 7`, and those that concern `σ` are unions of pieces for the other six cones. -/
theorem exists_isConeDecomposition_iff {θ : Fin 9 → ℝ} (hθ : StrictMono θ) (h0 : 0 < θ 0)
    (h8 : θ 8 < Real.pi / 2) {α : A ≃⋆ₐ[ℂ] A} :
    (∃ τ σ, IsConeDecomposition hι θ α τ σ) ↔
      ∃ (v : unitary A) (τ σ : A ≃⋆ₐ[ℂ] A), α = Unitary.conjStarAlgAut ℂ A v * τ * σ ∧
        ∀ B : ConeBlocks (Fin 2 → ℤ),
          (∀ X ∈ [B.CL, B.CR, B.outer, B.KL, B.KR],
            IsCutOut (fun i : Fin 3 => planarCone (θ (![1, 4, 7] i))) X) →
          (∀ X ∈ [B.L, B.R, B.top],
            IsCutOut (fun i : Fin 6 => planarCone (θ (![0, 2, 3, 5, 6, 8] i))) X) →
          ∃ τL τR, ConeBlocks.IsSplitting hι B σ τ τL τR := by
  have hC : Monotone fun i => planarCone (θ i) := fun i j hij =>
    planarCone_mono (by linarith [hθ.monotone (Fin.zero_le i), Real.pi_pos]) (hθ.monotone hij)
      ((hθ.monotone (Fin.le_last j)).trans_lt h8)
  constructor
  · rintro ⟨τ, σ, h⟩
    obtain ⟨v, hv⟩ := h.exists_eq
    have hτ : ∀ j : Fin 9, j = 1 ∨ j = 4 ∨ j = 7 →
        τ 0 * τ 1 * τ 2 * τ 3 ∈ cutAut hι (planarCone (θ j)) := fun j hj => by
      obtain ⟨h1, h2⟩ := isHalvesAut_iff.1 h.tau_zero
      obtain ⟨h3, h4⟩ := isHalvesAut_iff.1 h.tau_three
      refine mul_mem (mul_mem (mul_mem (mem_cutAut_of_subset h1 (hC ?_) h2)
        (mem_cutAut_of_isQuartersAut hC (a := 1) (b := 4) h.tau_one ?_))
        (mem_cutAut_of_isQuartersAut hC (a := 4) (b := 7) h.tau_two ?_))
        (mem_cutAut_of_disjoint h3 (Set.disjoint_left.2 fun p hp hp' => hp (hC ?_ hp')) h4) <;>
        rcases hj with rfl | rfl | rfl <;> decide
    have hσ : ∀ j : Fin 9, j ∈ [0, 2, 3, 5, 6, 8] →
        σ 0 * σ 1 * σ 2 ∈ cutAut hι (planarCone (θ j)) := fun j hj => by
      refine mul_mem (mul_mem
        (mem_cutAut_of_isQuartersAut hC (a := 0) (b := 2) h.sigma_zero ?_)
        (mem_cutAut_of_isQuartersAut hC (a := 3) (b := 5) h.sigma_one ?_))
        (mem_cutAut_of_isQuartersAut hC (a := 6) (b := 8) h.sigma_two ?_) <;>
        revert j <;> decide
    exact ⟨v, _, _, hv, fun B hB hB' => exists_isSplitting_iff.2
      ⟨fun X hX => forall_isCutOut_iff.2 (fun i => hτ _ (by revert i; decide)) X (hB X hX),
      fun X hX => forall_isCutOut_iff.2 (fun i => hσ _ (by revert i; decide)) X (hB' X hX)⟩⟩
  · rintro ⟨v, τ, σ, rfl, h⟩
    have hempty : ∀ {κ : Type} (C : κ → Set (Fin 2 → ℤ)), IsCutOut C ∅ := fun C p q _ hp => hp
    have hτ := forall_isCutOut_iff.1 fun X hX => (exists_isSplitting_iff.1
      (h (testBlocks X ∅) (by simpa [testBlocks, ConeBlocks.outer, hempty] using hX)
        (by simp [testBlocks, ConeBlocks.top, hempty]))).1 X (by simp [testBlocks])
    have hσ := forall_isCutOut_iff.1 fun Y hY => (exists_isSplitting_iff.1
      (h (testBlocks ∅ Y) (by simp [testBlocks, ConeBlocks.outer, hempty])
        (by simpa [testBlocks, ConeBlocks.top, hempty] using hY))).2 Y (by simp [testBlocks])
    -- the part of `σ` outside the strips belongs to the outer layer
    have hW := hι.mem_blockPreserving_union (hι.mem_blockPreserving_union
      (mem_blockPreserving_inter hι (hσ 1).1.1 (mem_blockPreserving_compl hι (hσ 0).1.1))
      (mem_blockPreserving_inter hι (hσ 3).1.1 (mem_blockPreserving_compl hι (hσ 2).1.1)))
      (mem_blockPreserving_inter hι (hσ 5).1.1 (mem_blockPreserving_compl hι (hσ 4).1.1))
    obtain ⟨g, hg, k, hk, rfl, hS⟩ := exists_eq_mul hι (mem_supportedAut_univ σ) hW
    have hgσ : ∀ i, g ∈ cutAut hι (planarCone (θ (![0, 2, 3, 5, 6, 8] i))) := fun i =>
      ⟨⟨(hS _ (hσ i).1.1).1, (hS _ (hσ i).1.2).1⟩, (hS _ (hσ i).2).1⟩
    have hkσ : ∀ i, k ∈ cutAut hι (planarCone (θ (![0, 2, 3, 5, 6, 8] i))) := fun i =>
      ⟨⟨(hS _ (hσ i).1.1).2, (hS _ (hσ i).1.2).2⟩, (hS _ (hσ i).2).2⟩
    have h1 : k ∈ cutAut hι (planarCone (θ 1)) := mem_cutAut_of_inter_eq hk (hkσ 0) fun p hp =>
      ⟨fun h => by_contra fun h' => hp.2 (Or.inl (Or.inl ⟨hC (by decide) h, h'⟩)),
        fun h => hC (by decide) h⟩
    have h4 : k ∈ cutAut hι (planarCone (θ 4)) := mem_cutAut_of_inter_eq hk (hkσ 2) fun p hp =>
      ⟨fun h => by_contra fun h' => hp.2 (Or.inl (Or.inr ⟨hC (by decide) h, h'⟩)),
        fun h => hC (by decide) h⟩
    have h7 : k ∈ cutAut hι (planarCone (θ 7)) := mem_cutAut_of_inter_eq hk (hkσ 4) fun p hp =>
      ⟨fun h => by_contra fun h' => hp.2 (Or.inr ⟨hC (by decide) h, h'⟩),
        fun h => hC (by decide) h⟩
    obtain ⟨τ', a₀, a₁, a₂, a₃, ha⟩ := exists_outer_layer (C := fun i => planarCone (θ i))
      (mul_mem (hτ 0) h1) (mul_mem (hτ 1) h4) (mul_mem (hτ 2) h7)
    obtain ⟨σ', b₀, b₁, b₂, hb⟩ := exists_inner_layer hC
      (hι.supportedAut_mono (fun p hp => hp.2) hg) (fun j hj => by
        obtain ⟨i, rfl⟩ : ∃ i : Fin 6, ![0, 2, 3, 5, 6, 8] i = j := by revert j; decide
        exact hgσ i)
    refine ⟨τ', σ', a₀, a₁, a₂, a₃, b₀, b₁, b₂, v, ?_⟩
    rw [← ha, ← hb, (hι.commute_of_supportedAut hg hk
      (Set.disjoint_left.2 fun p hp hp' => hp'.2 hp.2)).eq]
    simp only [mul_assoc]

/-- The blocks `Quantum.Lattice.coneBlocks` are cut out by cones. -/
theorem isCutOut_coneBlocks {s : ℝ} (hs : 0 < s) :
    (∀ X ∈ [(coneBlocks hs).CL, (coneBlocks hs).CR, (coneBlocks hs).outer, (coneBlocks hs).KL,
      (coneBlocks hs).KR], IsCutOut ![slopeCone (s / 2), slopeCone s] X) ∧
    ∀ X ∈ [(coneBlocks hs).L, (coneBlocks hs).R, (coneBlocks hs).top],
      IsCutOut ![slopeCone (3 * s / 4)] X := by
  have h0 : leftHalf = halfPlane 0 false := Set.ext fun p => by simp [halfPlane, leftHalf]
  have h1 : rightHalf = halfPlane 0 true := Set.ext fun p => by simp [halfPlane, rightHalf]
  have h2 : upperHalf = halfPlane 1 true := Set.ext fun p => by simp [halfPlane, upperHalf]
  have hu : ∀ C : Set (Fin 2 → ℤ), C ∩ halfPlane 0 false ∪ C ∩ halfPlane 0 true = C := fun C => by
    rw [halfPlane_false, Set.union_comm, ← Set.sdiff_eq, Set.inter_union_sdiff]
  have ho : (coneBlocks hs).outer = halfPlane 1 true \ slopeCone (s / 2) := by
    simp only [ConeBlocks.outer, coneBlocks, h0, h1, h2, hu]
  have ht : (coneBlocks hs).top = halfPlane 1 true \ slopeCone (3 * s / 4) := by
    simp only [ConeBlocks.top, coneBlocks, h0, h1, h2, hu]
    rw [Set.sdiff_sdiff, Set.union_eq_right.2 (slopeCone_mono (by linarith))]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, ho, ht]
  simp only [coneBlocks, h0, h1]
  exact ⟨⟨isCutOut_inter 0 false, isCutOut_inter 0 true, isCutOut_sdiff 0, isCutOut_inter 1 false,
    isCutOut_inter 1 true⟩, isCutOut_inter 0 false, isCutOut_inter 0 true, isCutOut_sdiff 0⟩

end Published.Links.ConeSplitting
