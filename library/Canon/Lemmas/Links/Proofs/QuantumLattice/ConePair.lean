import Canon.Lemmas.Links.QuantumLattice.CuttableAut
import Canon.Lemmas.Quantum.Lattice.TwoDim.ConeSums

/-!
# Automorphisms cut along two cones

An automorphism of a planar quantum spin system that is decomposed along cones consists of two
layers: automorphisms of the pieces into which the cones cut the plane, and automorphisms of strips
around the boundaries of the cones. `Published.QuantumLattice.IsConeDecomposition` uses three cones,
and `Quantum.Lattice.IsConePair` uses two, of the slopes `s / 2` and `s`. A cone pair is the case in
which the first two of the three cones are the same, with nothing between them and no strip around
the second one. From a decomposition along three different cones one gets a cone pair by adding what
belongs to the third cone to the outer layer.

## Main results

* `Published.Links.ConePair.isConePair_iff`: cone pairs are the decompositions with two equal cones.
* `Published.Links.ConePair.isConePair_of_isConeDecomposition`: the cone pair of a decomposition
  along increasing angles.
-/

namespace Published.Links.ConePair

open Quantum.Lattice Published.QuantumLattice Real

section Blocks

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra d ι} {κ : Type*}
  {P : κ → Set V} {f : A ≃⋆ₐ[ℂ] A}

open scoped Classical in
/-- A product of automorphisms of disjoint regions on the algebra of one of them. -/
theorem prod_apply (hP : Pairwise fun i j => Disjoint (P i) (P j)) {g : κ → A ≃⋆ₐ[ℂ] A}
    (hg : ∀ i, hι.IsAutOn (P i) (g i)) {l : List κ} (hl : l.Nodup) (i : κ) {a : A}
    (ha : a ∈ hι.regionAlgebra (P i)) : (l.map g).prod a = if i ∈ l then g i a else a := by
  simp only [isAutOn_iff_mem_supportedAut] at hg
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, StarAlgEquiv.mul_apply, ih hl.2]
    by_cases hij : i = j
    · subst hij
      simp [hl.1]
    · have hj {b : A} (hb : b ∈ hι.regionAlgebra (P i)) : g j b = b :=
        hι.apply_eq_self_of_disjoint (hg j) (hP (Ne.symm hij)) hb
      split_ifs with h h' h'
      · exact hj ((hg i).2 a ha).1
      · exact absurd (List.mem_cons_of_mem j h) h'
      · exact absurd ((List.mem_cons.1 h').resolve_left hij) h
      · exact hj ha

/-- An automorphism is block diagonal for a finite partition of the sites exactly if it is a product
of automorphisms of the parts. -/
theorem isBlockDiagonal_iff (hP : Pairwise fun i j => Disjoint (P i) (P j))
    (hcov : ⋃ i, P i = Set.univ) {l : List κ} (hl : l.Nodup) (hl' : ∀ i, i ∈ l) :
    hι.IsBlockDiagonal P f ↔
      ∃ g : κ → A ≃⋆ₐ[ℂ] A, (∀ i, hι.IsAutOn (P i) (g i)) ∧ f = (l.map g).prod := by
  have : Finite κ := Finite.of_finite_univ (l.finite_toSet.subset fun i _ => hl' i)
  constructor
  · intro h
    choose g hg hg' using h.exists_part
    refine ⟨g, fun i => isAutOn_iff_mem_supportedAut.2 (hg i),
      IsQuasiLocalAlgebra.eq_of_eqOn_parts hι hcov fun i a ha => ?_⟩
    rw [hg' i a ha, prod_apply hP (fun i => isAutOn_iff_mem_supportedAut.2 (hg i)) hl i ha,
      if_pos (hl' i)]
  · rintro ⟨g, hg, rfl⟩
    refine ⟨hcov, fun i => ⟨g i, isAutOn_iff_mem_supportedAut.1 (hg i), fun a ha => ?_⟩⟩
    rw [prod_apply hP hg hl i ha, if_pos (hl' i)]

/-- The block diagonal automorphisms are closed under products. -/
theorem isBlockDiagonal_mul {g : A ≃⋆ₐ[ℂ] A} (hf : hι.IsBlockDiagonal P f)
    (hg : hι.IsBlockDiagonal P g) : hι.IsBlockDiagonal P (f * g) := by
  refine ⟨hf.cover, fun i => ?_⟩
  obtain ⟨h, hh, he⟩ := hf.exists_part i
  obtain ⟨k, hk, he'⟩ := hg.exists_part i
  refine ⟨h * k, mul_mem hh hk, fun a ha => ?_⟩
  rw [StarAlgEquiv.mul_apply, he' a ha, he _ (hk.2 a ha).1]
  rfl

/-- An automorphism of a region inside one of the blocks is block diagonal. -/
theorem isBlockDiagonal_of_isAutOn (hP : Pairwise fun i j => Disjoint (P i) (P j))
    (hcov : ⋃ i, P i = Set.univ) {Γ : Set V} (hf : hι.IsAutOn Γ f) (i : κ) (hΓ : Γ ⊆ P i) :
    hι.IsBlockDiagonal P f := by
  have hf' := hι.supportedAut_mono hΓ (isAutOn_iff_mem_supportedAut.1 hf)
  refine ⟨hcov, fun j => ?_⟩
  by_cases hij : i = j
  · exact ⟨f, hij ▸ hf', fun a _ => rfl⟩
  · exact ⟨1, one_mem _, fun a ha => hι.apply_eq_self_of_disjoint hf' (hP hij) ha⟩

/-- An automorphism of a region that fixes the algebra of the region is the identity. -/
theorem eq_one_of_isAutOn {Γ : Set V} (h : hι.IsAutOn Γ f)
    (h' : ∀ a ∈ hι.regionAlgebra Γ, f a = a) : f = 1 :=
  StarAlgEquiv.ext fun a => DFunLike.congr_fun (hι.eq_of_eqOn_regionAlgebra (f := (f : A →⋆ₐ[ℂ] A))
    (g := ((1 : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A)) h' h.2) a

/-- The identity is the only automorphism of the empty region. -/
theorem isAutOn_empty_iff : hι.IsAutOn ∅ f ↔ f = 1 :=
  ⟨fun h => eq_one_of_isAutOn h fun a ha => h.2 a (hι.regionAlgebra_mono (Set.empty_subset _) ha),
    fun h => h ▸ isAutOn_one hι ∅⟩

end Blocks

/-! ### The pieces of the plane -/

variable {n : ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => n) ι} {Γ : Set (Fin 2 → ℤ)} {e : A ≃⋆ₐ[ℂ] A}

/-- The half planes in both notations. -/
theorem halfPlane_eq : halfPlane 0 false = leftHalf ∧ halfPlane 0 true = rightHalf ∧
    halfPlane 1 false = lowerHalf ∧ halfPlane 1 true = upperHalf :=
  ⟨Set.ext fun _ => by simp [halfPlane, leftHalf], Set.ext fun _ => by simp [halfPlane, rightHalf],
    Set.ext fun _ => by simp [halfPlane, lowerHalf], Set.ext fun _ => by
      simp [halfPlane, upperHalf]⟩

/-- The cone with a given slope. -/
theorem planarCone_arctan (t : ℝ) : planarCone (arctan t) = slopeCone t :=
  Set.ext fun p => by
    rw [mem_planarCone_iff (neg_pi_div_two_lt_arctan t) (arctan_lt_pi_div_two t), tan_arctan]
    rfl

/-- Automorphisms of the left and the right half of a region. -/
theorem isHalvesAut_zero_iff : IsHalvesAut hι 0 Γ e ↔ ∃ g : Fin 2 → A ≃⋆ₐ[ℂ] A,
    (∀ i, hι.IsAutOn (Γ ∩ ![leftHalf, rightHalf] i) (g i)) ∧ e = g 0 * g 1 := by
  obtain ⟨h1, h2, -, -⟩ := halfPlane_eq
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨![f false, f true], Fin.forall_fin_two.2 ⟨h1 ▸ hf false, h2 ▸ hf true⟩, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨fun b => if b then g 1 else g 0, Bool.forall_bool.2 ⟨h1 ▸ hg 0, h2 ▸ hg 1⟩, rfl⟩

/-- Automorphisms of the lower and the upper half of a region. -/
theorem isHalvesAut_one_iff : IsHalvesAut hι 1 Γ e ↔ ∃ g : Fin 2 → A ≃⋆ₐ[ℂ] A,
    (∀ i, hι.IsAutOn (Γ ∩ ![upperHalf, lowerHalf] i) (g i)) ∧ e = g 1 * g 0 := by
  obtain ⟨-, -, h1, h2⟩ := halfPlane_eq
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨![f true, f false], Fin.forall_fin_two.2 ⟨h2 ▸ hf true, h1 ▸ hf false⟩, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨fun b => if b then g 0 else g 1, Bool.forall_bool.2 ⟨h1 ▸ hg 1, h2 ▸ hg 0⟩, rfl⟩

/-- Automorphisms of the quarters of a region. -/
theorem isQuartersAut_iff : IsQuartersAut hι Γ e ↔ ∃ g : Fin 4 → A ≃⋆ₐ[ℂ] A,
    (∀ i, hι.IsAutOn (Γ ∩ quadrant i) (g i)) ∧ e = g 2 * g 0 * (g 3 * g 1) := by
  have h (s t : Bool) : Γ ∩ halfPlane 0 s ∩ halfPlane 1 t =
      Γ ∩ quadrant (if t then (if s then 1 else 0) else if s then 3 else 2) := by
    obtain ⟨h1, h2, h3, h4⟩ := halfPlane_eq
    rw [Set.inter_assoc, Set.inter_comm (halfPlane 0 s)]
    cases s <;> cases t <;> simp only [h1, h2, h3, h4] <;> rfl
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨![f false true, f true true, f false false, f true false], fun i => ?_, rfl⟩
    fin_cases i
    · exact h false true ▸ hf false true
    · exact h true true ▸ hf true true
    · exact h false false ▸ hf false false
    · exact h true false ▸ hf true false
  · rintro ⟨g, hg, rfl⟩
    exact ⟨fun s t => g (if t then (if s then 1 else 0) else if s then 3 else 2),
      fun s t => h s t ▸ hg _, rfl⟩

/-- An automorphism of the quarters of a region is supported in the region. -/
theorem mem_supportedAut_of_isQuartersAut (h : IsQuartersAut hι Γ e) : e ∈ hι.supportedAut Γ := by
  obtain ⟨g, hg, rfl⟩ := isQuartersAut_iff.1 h
  have h' (i : Fin 4) : g i ∈ hι.supportedAut Γ :=
    hι.supportedAut_mono Set.inter_subset_left (isAutOn_iff_mem_supportedAut.1 (hg i))
  exact mul_mem (mul_mem (h' 2) (h' 0)) (mul_mem (h' 3) (h' 1))

/-- The empty region has no quarters other than the identity. -/
theorem isQuartersAut_empty_iff : IsQuartersAut hι ∅ e ↔ e = 1 := by
  simp only [isQuartersAut_iff, Set.empty_inter, isAutOn_empty_iff]
  exact ⟨fun ⟨g, hg, he⟩ => by simpa [hg] using he, fun he => ⟨1, fun _ => rfl, by simpa using he⟩⟩

/-! ### Pairs -/

variable {s : ℝ} {σ τ : A ≃⋆ₐ[ℂ] A}

/-- The automorphism of the pieces is the product of its parts. -/
theorem pieces_iff (hs : 0 < s) : hι.IsBlockDiagonal (conePiece s) τ ↔
    ∃ g : Fin 2 ⊕ Fin 4 ⊕ Fin 2 → A ≃⋆ₐ[ℂ] A, (∀ i, hι.IsAutOn (conePiece s i) (g i)) ∧
      τ = ([.inl 0, .inl 1, .inr (.inl 2), .inr (.inl 0), .inr (.inl 3), .inr (.inl 1),
        .inr (.inr 1), .inr (.inr 0)].map g).prod :=
  isBlockDiagonal_iff (pairwise_disjoint_conePiece hs) iUnion_conePiece (by decide) fun i => by
    rcases i with i | i | i <;> fin_cases i <;> simp

/-- The automorphism of the strips is the product of its parts. -/
theorem strips_iff (hs : 0 < s) : (hι.IsBlockDiagonal (coneStrip s) σ ∧
      ∀ a ∈ hι.regionAlgebra (coneStrip s (.inr (.inr ()))), σ a = a) ↔
    ∃ g : Fin 4 ⊕ Fin 4 → A ≃⋆ₐ[ℂ] A, (∀ i, hι.IsAutOn (coneStrips s i) (g i)) ∧
      σ = ([.inl 2, .inl 0, .inl 3, .inl 1, .inr 2, .inr 0, .inr 3, .inr 1].map g).prod := by
  have hP := disjoint_coneStrip hs
  let l : List (Fin 4 ⊕ Fin 4 ⊕ Unit) := [.inl 2, .inl 0, .inl 3, .inl 1, .inr (.inl 2),
    .inr (.inl 0), .inr (.inl 3), .inr (.inl 1), .inr (.inr ())]
  have hl : l.Nodup := by decide
  have hl' : ∀ i, i ∈ l := fun i => by rcases i with i | i | i <;> fin_cases i <;> simp [l]
  rw [isBlockDiagonal_iff hP iUnion_coneStrip hl hl']
  constructor
  · rintro ⟨⟨g, hg, rfl⟩, h⟩
    have h1 : g (.inr (.inr ())) = 1 := eq_one_of_isAutOn (hg _) fun a ha => by
      have h' := h a ha
      rwa [prod_apply hP hg hl _ ha, if_pos (hl' _)] at h'
    refine ⟨fun i => g (i.map id Sum.inl), fun i => hg _, ?_⟩
    simp [l, h1]
  · rintro ⟨g, hg, rfl⟩
    let g' : Fin 4 ⊕ Fin 4 ⊕ Unit → A ≃⋆ₐ[ℂ] A :=
      Sum.elim (fun i => g (.inl i)) (Sum.elim (fun i => g (.inr i)) 1)
    have hg' : ∀ i, hι.IsAutOn (coneStrip s i) (g' i) := by
      rintro (i | i | i)
      · exact hg (.inl i)
      · exact hg (.inr i)
      · exact isAutOn_one hι _
    have he : (([.inl 2, .inl 0, .inl 3, .inl 1, .inr 2, .inr 0, .inr 3, .inr 1] :
        List (Fin 4 ⊕ Fin 4)).map g).prod = (l.map g').prod := by simp [l, g']
    refine ⟨⟨g', hg', he⟩, fun a ha => ?_⟩
    rw [he, prod_apply hP hg' hl _ ha, if_pos (hl' _)]
    rfl

/-- The nine angles of a decomposition with two equal cones: the first two cones have the slope
`s / 2` and the third one has the slope `s`. -/
noncomputable def angles (s : ℝ) (i : Fin 9) : ℝ :=
  arctan (![s / 4, s / 2, 3 * s / 4, s / 2, s / 2, s / 2, 7 * s / 8, s, 2 * s] i)

/-- The decompositions along these angles have no factor between the first and the second cone. -/
theorem isConeDecomposition_iff {α : A ≃⋆ₐ[ℂ] A} {t : Fin 4 → A ≃⋆ₐ[ℂ] A}
    {u : Fin 3 → A ≃⋆ₐ[ℂ] A} : IsConeDecomposition hι (angles s) α t u ↔
      (IsHalvesAut hι 0 (slopeCone (s / 2)) (t 0) ∧ t 1 = 1 ∧
        IsQuartersAut hι (slopeCone s \ slopeCone (s / 2)) (t 2) ∧
        IsHalvesAut hι 1 (slopeCone s)ᶜ (t 3)) ∧
      (IsQuartersAut hι (slopeCone (3 * s / 4) \ slopeCone (s / 4)) (u 0) ∧ u 1 = 1 ∧
        IsQuartersAut hι (slopeCone (2 * s) \ slopeCone (7 * s / 8)) (u 2)) ∧
      ∃ v : unitary A, α = Unitary.conjStarAlgAut ℂ A v * (t 0 * t 1 * t 2 * t 3) *
        (u 0 * u 1 * u 2) := by
  have h (i : Fin 9) : planarCone (angles s i) =
      slopeCone (![s / 4, s / 2, 3 * s / 4, s / 2, s / 2, s / 2, 7 * s / 8, s, 2 * s] i) :=
    planarCone_arctan _
  rw [← isQuartersAut_empty_iff (hι := hι), ← isQuartersAut_empty_iff (hι := hι),
    ← Set.sdiff_self (s := slopeCone (s / 2))]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    simp only [h] at h1 h2 h3 h4 h5 h6 h7
    exact ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, h8⟩
  · rintro ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, h8⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h8⟩ <;> simp only [h]
    exacts [h1, h2, h3, h4, h5, h6, h7]

/-- **Pairs for two cones.**  The automorphisms `σ` and `τ` are a pair `Quantum.Lattice.IsConePair`
at the slope `s` exactly if `s > 0` and they are the two layers of a decomposition
`Published.QuantumLattice.IsConeDecomposition` in which the second of the three cones is the first
one and has no strip around it. The angles of the other two cones and their strips have the tangents
`s / 4`, `s / 2`, `3 s / 4` and `7 s / 8`, `s`, `2 s`. -/
theorem isConePair_iff : IsConePair hι s σ τ ↔
    0 < s ∧ ∃ (t : Fin 4 → A ≃⋆ₐ[ℂ] A) (u : Fin 3 → A ≃⋆ₐ[ℂ] A),
      IsConeDecomposition hι (angles s) (τ * σ) t u ∧ τ = t 0 * t 1 * t 2 * t 3 ∧
        σ = u 0 * u 1 * u 2 := by
  have h : IsConePair hι s σ τ ↔ 0 < s ∧ hι.IsBlockDiagonal (conePiece s) τ ∧
      hι.IsBlockDiagonal (coneStrip s) σ ∧
        ∀ a ∈ hι.regionAlgebra (coneStrip s (.inr (.inr ()))), σ a = a :=
    ⟨fun h => ⟨h.pos, h.pieces, h.strips, h.outside⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  refine h.trans (and_congr_right fun hs => ?_)
  rw [pieces_iff hs, strips_iff hs]
  simp only [isConeDecomposition_iff, isHalvesAut_zero_iff, isHalvesAut_one_iff, isQuartersAut_iff]
  constructor
  · rintro ⟨⟨g, hg, rfl⟩, ⟨g', hg', rfl⟩⟩
    refine ⟨![g (.inl 0) * g (.inl 1), 1, g (.inr (.inl 2)) * g (.inr (.inl 0)) *
      (g (.inr (.inl 3)) * g (.inr (.inl 1))), g (.inr (.inr 1)) * g (.inr (.inr 0))],
      ![g' (.inl 2) * g' (.inl 0) * (g' (.inl 3) * g' (.inl 1)), 1,
        g' (.inr 2) * g' (.inr 0) * (g' (.inr 3) * g' (.inr 1))], ⟨⟨⟨fun i => g (.inl i),
          fun i => hg (.inl i), rfl⟩, rfl, ⟨fun i => g (.inr (.inl i)), fun i => hg (.inr (.inl i)),
            rfl⟩, ⟨fun i => g (.inr (.inr i)), fun i => hg (.inr (.inr i)), rfl⟩⟩,
              ⟨⟨fun i => g' (.inl i), fun i => hg' (.inl i), rfl⟩, rfl, ⟨fun i => g' (.inr i),
                fun i => hg' (.inr i), rfl⟩⟩, 1, ?_⟩, ?_, ?_⟩ <;>
      simp [mul_assoc]
  · rintro ⟨t, u, ⟨⟨⟨g₀, h₀, e₀⟩, e₁, ⟨g₂, h₂, e₂⟩, ⟨g₃, h₃, e₃⟩⟩,
      ⟨⟨k₀, l₀, i₀⟩, i₁, ⟨k₂, l₂, i₂⟩⟩, -⟩, rfl, rfl⟩
    refine ⟨⟨Sum.elim g₀ (Sum.elim g₂ g₃), ?_, ?_⟩, ⟨Sum.elim k₀ k₂, ?_, ?_⟩⟩
    · rintro (i | i | i)
      exacts [h₀ i, h₂ i, h₃ i]
    · simp [e₀, e₁, e₂, e₃, mul_assoc]
    · rintro (i | i)
      exacts [l₀ i, l₂ i]
    · simp [i₀, i₁, i₂, mul_assoc]

/-- **Three different cones.**  A decomposition along nine increasing angles, the first six of which
have the tangents `s / 4`, `s / 2`, `3 s / 4`, `7 s / 8`, `s` and `2 s`, gives a pair
`Quantum.Lattice.IsConePair` at the slope `s` with the same product: the factors that belong to the
third cone become part of the outer layer. -/
theorem isConePair_of_isConeDecomposition (hs : 0 < s) {θ : Fin 9 → ℝ} (hθ : Monotone θ)
    (h8 : θ 8 < π / 2) (hθ' : ∀ i : Fin 6, θ (i.castLE (by decide)) =
      arctan (![s / 4, s / 2, 3 * s / 4, 7 * s / 8, s, 2 * s] i)) {α : A ≃⋆ₐ[ℂ] A}
    {t : Fin 4 → A ≃⋆ₐ[ℂ] A} {u : Fin 3 → A ≃⋆ₐ[ℂ] A} (h : IsConeDecomposition hι θ α t u) :
    IsConePair hι s (u 0 * u 1) (t 0 * t 1 * t 2 * t 3 * u 2) ∧ ∃ v : unitary A,
      α = Unitary.conjStarAlgAut ℂ A v * (t 0 * t 1 * t 2 * t 3 * u 2) * (u 0 * u 1) := by
  have h0 : planarCone (θ 0) = slopeCone (s / 4) := hθ' 0 ▸ planarCone_arctan _
  have h1 : planarCone (θ 1) = slopeCone (s / 2) := hθ' 1 ▸ planarCone_arctan _
  have h2 : planarCone (θ 2) = slopeCone (3 * s / 4) := hθ' 2 ▸ planarCone_arctan _
  have h3 : planarCone (θ 3) = slopeCone (7 * s / 8) := hθ' 3 ▸ planarCone_arctan _
  have h4 : planarCone (θ 4) = slopeCone s := hθ' 4 ▸ planarCone_arctan _
  have h5 : planarCone (θ 5) = slopeCone (2 * s) := hθ' 5 ▸ planarCone_arctan _
  have hm {i j : Fin 9} (hij : i ≤ j) : planarCone (θ i) ⊆ planarCone (θ j) := by
    refine planarCone_mono ?_ (hθ hij) ((hθ (Fin.le_last j)).trans_lt h8)
    exact (neg_pi_div_two_lt_arctan _).trans_le ((hθ' 0).symm.le.trans (hθ (Fin.zero_le i)))
  obtain ⟨k₀, l₀, e₀⟩ := isQuartersAut_iff.1 h.sigma_zero
  obtain ⟨k₁, l₁, e₁⟩ := isQuartersAut_iff.1 h.sigma_one
  rw [h0, h2] at l₀
  rw [h3, h5] at l₁
  obtain ⟨hσ, hσ'⟩ := (strips_iff (hι := hι) (σ := u 0 * u 1) hs).2
    ⟨Sum.elim k₀ k₁, Sum.rec l₀ l₁, by simp [e₀, e₁, mul_assoc]⟩
  have hB {Γ : Set (Fin 2 → ℤ)} {f : A ≃⋆ₐ[ℂ] A} (hf : hι.IsAutOn Γ f) :=
    isBlockDiagonal_of_isAutOn (pairwise_disjoint_conePiece hs) iUnion_conePiece hf
  have hτ₀ : hι.IsBlockDiagonal (conePiece s) (t 0) := by
    obtain ⟨g, hg, e⟩ := isHalvesAut_zero_iff.1 h.tau_zero
    rw [h1] at hg
    exact e ▸ isBlockDiagonal_mul (hB (hg 0) (.inl 0) subset_rfl) (hB (hg 1) (.inl 1) subset_rfl)
  have hτ₁ : hι.IsBlockDiagonal (conePiece s) (t 1) := by
    obtain ⟨g, hg, e⟩ := isQuartersAut_iff.1 h.tau_one
    rw [h1, h4] at hg
    have hg' (i : Fin 4) := hB (hg i) (.inr (.inl i)) subset_rfl
    exact e ▸ isBlockDiagonal_mul (isBlockDiagonal_mul (hg' 2) (hg' 0))
      (isBlockDiagonal_mul (hg' 3) (hg' 1))
  have hq {Γ : Set (Fin 2 → ℤ)} {f : A ≃⋆ₐ[ℂ] A} (hf : IsQuartersAut hι Γ f)
      (hΓ : Γ ⊆ (slopeCone s)ᶜ) : hι.IsBlockDiagonal (conePiece s) f := by
    obtain ⟨g, hg, e⟩ := isQuartersAut_iff.1 hf
    have h' (i : Fin 4) (j : Fin 2) (hij : quadrant i ⊆ ![upperHalf, lowerHalf] j) :=
      hB (hg i) (.inr (.inr j)) (Set.inter_subset_inter hΓ hij)
    exact e ▸ isBlockDiagonal_mul (isBlockDiagonal_mul (h' 2 1 Set.inter_subset_left)
      (h' 0 0 Set.inter_subset_left)) (isBlockDiagonal_mul (h' 3 1 Set.inter_subset_left)
        (h' 1 0 Set.inter_subset_left))
  have hτ₂ := hq h.tau_two (h4 ▸ fun p hp => hp.2)
  have hσ₂ := hq h.sigma_two (h4 ▸ fun p hp hp' => hp.2 (hm (by decide) hp'))
  have hτ₃ : hι.IsBlockDiagonal (conePiece s) (t 3) := by
    obtain ⟨g, hg, e⟩ := isHalvesAut_one_iff.1 h.tau_three
    have h' (i : Fin 2) := hB (hg i) (.inr (.inr i)) (Set.inter_subset_inter_left _
      (h4 ▸ Set.compl_subset_compl.2 (hm (by decide))))
    exact e ▸ isBlockDiagonal_mul (h' 1) (h' 0)
  refine ⟨⟨hs, isBlockDiagonal_mul (isBlockDiagonal_mul (isBlockDiagonal_mul (isBlockDiagonal_mul
    hτ₀ hτ₁) hτ₂) hτ₃) hσ₂, hσ, hσ'⟩, ?_⟩
  obtain ⟨v, hv⟩ := h.exists_eq
  refine ⟨v, hv.trans ?_⟩
  have hc : Commute (u 0 * u 1) (u 2) := hι.commute_of_supportedAut
    (mul_mem (hι.supportedAut_mono (fun p hp => hm (by decide) hp.1)
      (mem_supportedAut_of_isQuartersAut h.sigma_zero)) (hι.supportedAut_mono
        (fun p hp => hm (by decide) hp.1) (mem_supportedAut_of_isQuartersAut h.sigma_one)))
    (mem_supportedAut_of_isQuartersAut h.sigma_two) (Set.disjoint_left.2 fun p hp hp' => hp'.2 hp)
  rw [hc.eq]
  simp only [mul_assoc]

end Published.Links.ConePair
