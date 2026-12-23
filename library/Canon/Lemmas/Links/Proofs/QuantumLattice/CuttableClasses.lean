/-
Automorphisms cut at every slope and the classes of Ogata's index.
-/
import Canon.Lemmas.Links.Proofs.QuantumLattice.ConePair
import Canon.Lemmas.Links.QuantumLattice.PairCoupling

/-!
# Automorphisms cut at every slope

Ogata's classes `SQAut` and `GSQAut` consist of the automorphisms of a planar quantum spin system
that decompose into two layers along the cones of any nine increasing angles. The automorphisms
`Quantum.Lattice.IsCuttable` and `Quantum.Lattice.IsCuttableWith` decompose into the same layers, in
the other order, along nine angles that depend on one slope only. So the inverses of the
automorphisms of `SQAut` are cuttable. The strips that belong to the angles of one slope are wide,
and a cuttable automorphism may couple pairs of sites that lie on two different half lines; it then
need not be in `SQAut`. All cuttable automorphisms are in the larger class `QAut`
(`Quantum.Lattice.IsCuttable.isQAut`), but not conversely.

## Main results

* `Published.Links.CuttableClasses.isCuttable_inv_iff`, `isCuttableWith_inv_iff`: the cuttable
  automorphisms through the decompositions of the source.
* `Published.Links.CuttableClasses.isCuttable_inv_of_isSQAut`,
  `isCuttableWith_inv_of_isGSQAut`: the inverses of the classes of the source are cuttable.
* `Published.Links.CuttableClasses.exists_isCuttable_not_isSQAut`,
  `exists_isCuttableWith_not_isGSQAut`: a cuttable automorphism outside these classes.
* `Published.Links.CuttableClasses.exists_isQAut_not_isCuttable`: an automorphism of the class
  `QAut` that is not cuttable.
-/

namespace Published.Links.CuttableClasses

open Quantum.Lattice Quantum.Lattice.PlanarModel Published.QuantumLattice

section general

variable {n : ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => n) ι} {s : ℝ} {α σ τ : A ≃⋆ₐ[ℂ] A}

/-- The inverse of a block diagonal automorphism is block diagonal. -/
theorem isBlockDiagonal_inv {κ : Type*} {P : κ → Set (Fin 2 → ℤ)} (h : hι.IsBlockDiagonal P α) :
    hι.IsBlockDiagonal P α⁻¹ := by
  refine ⟨h.cover, fun i => ?_⟩
  obtain ⟨e, he, h'⟩ := h.exists_part i
  refine ⟨e⁻¹, inv_mem he, fun a ha => ?_⟩
  have h1 := h' _ (he.2 a ha).2
  rw [e.apply_symm_apply] at h1
  change α.symm a = e.symm a
  rw [← h1, α.symm_apply_apply, h1]

/-- The inverses of a pair for two cones are a pair. -/
theorem isConePair_inv (h : IsConePair hι s σ τ) : IsConePair hι s σ⁻¹ τ⁻¹ :=
  ⟨h.pos, isBlockDiagonal_inv h.pieces, isBlockDiagonal_inv h.strips, fun a ha => by
    conv_lhs => rw [← h.outside a ha]
    exact σ.symm_apply_apply a⟩

/-- The inverse of an automorphism is, up to an inner one, the inverse of its other part. -/
theorem exists_inv_eq (u : unitary A) (e : A ≃⋆ₐ[ℂ] A) :
    ∃ w : unitary A, (Unitary.conjStarAlgAut ℂ A u * e)⁻¹ = Unitary.conjStarAlgAut ℂ A w * e⁻¹ := by
  refine ⟨⟨e.symm (star (u : A)), Unitary.mem_iff.2 ?_⟩, ?_⟩
  · rw [← map_star, ← map_mul, ← map_mul, star_star, Unitary.star_mul_self_of_mem u.2,
      Unitary.mul_star_self_of_mem u.2, map_one]
    exact ⟨rfl, rfl⟩
  · rw [mul_inv_rev, ← map_inv]
    refine StarAlgEquiv.ext fun a => ?_
    change e.symm (star (u : A) * a * star (star (u : A))) =
      e.symm (star (u : A)) * e.symm a * star (e.symm (star (u : A)))
    rw [map_mul, map_mul, ← map_star]

/-- **Cuttable automorphisms with a symmetry.** The inverse of `α` satisfies
`Quantum.Lattice.IsCuttableWith` exactly if for every slope `s > 0` there is a decomposition
`Published.QuantumLattice.IsConeDecomposition` of `α` along the angles of this slope, both layers of
which commute with the symmetry. The class `Published.QuantumLattice.IsGSQAut` asks for such
decompositions along all increasing angles. -/
theorem isCuttableWith_inv_iff {B : Set (A ≃⋆ₐ[ℂ] A)} : IsCuttableWith hι B α⁻¹ ↔
    ∀ s : ℝ, 0 < s → ∃ (t : Fin 4 → A ≃⋆ₐ[ℂ] A) (u : Fin 3 → A ≃⋆ₐ[ℂ] A),
      IsConeDecomposition hι (ConePair.angles s) α t u ∧
        ∀ b ∈ B, Commute (t 0 * t 1 * t 2 * t 3) b ∧ Commute (u 0 * u 1 * u 2) b := by
  refine forall₂_congr fun s hs => ⟨?_, ?_⟩
  · rintro ⟨v, σ, τ, h, hB, he⟩
    obtain ⟨-, t, u, hd, hτ, hσ⟩ := ConePair.isConePair_iff.1 (isConePair_inv h)
    obtain ⟨w, hw⟩ := exists_inv_eq v (σ * τ)
    refine ⟨t, u, ⟨hd.tau_zero, hd.tau_one, hd.tau_two, hd.tau_three, hd.sigma_zero, hd.sigma_one,
      hd.sigma_two, w, ?_⟩, fun b hb => ?_⟩
    · rw [← hτ, ← hσ, mul_assoc, ← mul_inv_rev, ← hw, ← he, inv_inv]
    · rw [← hτ, ← hσ]
      exact ⟨(hB b hb).2.inv_left, (hB b hb).1.inv_left⟩
  · rintro ⟨t, u, hd, hB⟩
    obtain ⟨v, hv⟩ := hd.exists_eq
    have h := ConePair.isConePair_iff.2 ⟨hs, t, u, ⟨hd.tau_zero, hd.tau_one, hd.tau_two,
      hd.tau_three, hd.sigma_zero, hd.sigma_one, hd.sigma_two, 1, by rw [map_one, one_mul]⟩, rfl,
      rfl⟩
    obtain ⟨w, hw⟩ := exists_inv_eq v (t 0 * t 1 * t 2 * t 3 * (u 0 * u 1 * u 2))
    refine ⟨w, _, _, isConePair_inv h, fun b hb => ⟨(hB b hb).2.inv_left, (hB b hb).1.inv_left⟩, ?_⟩
    rw [← mul_inv_rev, ← hw, hv, mul_assoc (Unitary.conjStarAlgAut ℂ A v)]

/-- Without a symmetry the two notions of cuttable automorphisms agree. -/
theorem isCuttableWith_empty_iff : IsCuttableWith hι ∅ α ↔ IsCuttable hι α := by
  simp [IsCuttableWith, IsCuttable]

/-- **Cuttable automorphisms.** The inverse of `α` satisfies `Quantum.Lattice.IsCuttable` exactly if
for every slope `s > 0` there is a decomposition `Published.QuantumLattice.IsConeDecomposition` of
`α` along the angles of this slope. The class `Published.QuantumLattice.IsSQAut` asks for such
decompositions along all increasing angles. -/
theorem isCuttable_inv_iff : IsCuttable hι α⁻¹ ↔
    ∀ s : ℝ, 0 < s → ∃ t u, IsConeDecomposition hι (ConePair.angles s) α t u := by
  simp [← isCuttableWith_empty_iff, isCuttableWith_inv_iff]

/-- An automorphism with decompositions along any nine angles, all factors of which commute with the
automorphisms of the set `B`, has an inverse that is cuttable with `B`. -/
theorem isCuttableWith_inv_of_forall {B : Set (A ≃⋆ₐ[ℂ] A)}
    (h : ∀ θ : Fin 9 → ℝ, StrictMono θ → 0 < θ 0 → θ 8 < Real.pi / 2 →
      ∃ t u, IsConeDecomposition hι θ α t u ∧
        ∀ b ∈ B, (∀ i, Commute (t i) b) ∧ ∀ i, Commute (u i) b) : IsCuttableWith hι B α⁻¹ := by
  intro s hs
  let r : Fin 9 → ℝ := ![s / 4, s / 2, 3 * s / 4, 7 * s / 8, s, 2 * s, 3 * s, 4 * s, 5 * s]
  have hr : StrictMono r := Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i <;> simp [r] <;> linarith
  obtain ⟨t, u, hd, hB⟩ := h (fun i => Real.arctan (r i)) (Real.arctan_strictMono.comp hr)
    (Real.arctan_pos.2 (by simp [r, hs])) (Real.arctan_lt_pi_div_two _)
  obtain ⟨hp, v, hv⟩ := ConePair.isConePair_of_isConeDecomposition hs
    (Real.arctan_strictMono.comp hr).monotone (Real.arctan_lt_pi_div_two _)
    (fun i => by fin_cases i <;> rfl) hd
  set τ := t 0 * t 1 * t 2 * t 3 * u 2
  set σ := u 0 * u 1
  obtain ⟨w, hw⟩ := exists_inv_eq v (τ * σ)
  refine ⟨w, σ⁻¹, τ⁻¹, isConePair_inv hp, fun b hb => ?_, by rw [← mul_inv_rev, ← hw, hv, mul_assoc]⟩
  obtain ⟨ht, hu⟩ := hB b hb
  exact ⟨((hu 0).mul_left (hu 1)).inv_left,
    (((((ht 0).mul_left (ht 1)).mul_left (ht 2)).mul_left (ht 3)).mul_left (hu 2)).inv_left⟩

/-- **The class `GSQAut`.** The inverses of its automorphisms are cuttable with the action of the
symmetry on the upper half plane. -/
theorem isCuttableWith_inv_of_isGSQAut {G : Type*} [Group G]
    {U : G →* Matrix.unitaryGroup (Fin n) ℂ} {β : G → A ≃⋆ₐ[ℂ] A}
    (hβ : hι.IsOnSiteAction U (halfPlane 1 true) β) (h : IsGSQAut hι U α) :
    IsCuttableWith hι (Set.range β) α⁻¹ := by
  obtain ⟨β', hβ', h⟩ := h
  obtain rfl := (hι.existsUnique_isOnSiteAction U _).unique hβ hβ'
  refine isCuttableWith_inv_of_forall fun θ hθ h0 h8 => ?_
  obtain ⟨t, u, hd, hB⟩ := h θ hθ h0 h8
  exact ⟨t, u, hd, Set.forall_mem_range.2 hB⟩

/-- **The class `SQAut`.** The inverses of its automorphisms are cuttable. -/
theorem isCuttable_inv_of_isSQAut (h : IsSQAut hι α) : IsCuttable hι α⁻¹ := by
  rw [← isCuttableWith_empty_iff]
  refine isCuttableWith_inv_of_forall fun θ hθ h0 h8 => ?_
  obtain ⟨t, u, hd⟩ := h θ hθ h0 h8
  exact ⟨t, u, hd, fun b hb => hb.elim⟩

/-- An automorphism that belongs, up to an inner one, to a piece or to a strip at every slope is
cuttable, and so is its inverse. -/
theorem isCuttable_of_forall {α : A ≃⋆ₐ[ℂ] A}
    (h : ∀ s : ℝ, 0 < s → ∃ (u : unitary A) (e : A ≃⋆ₐ[ℂ] A),
      ((∃ i, hι.IsAutOn (conePiece s i) e) ∨ ∃ i : Fin 4 ⊕ Fin 4,
        hι.IsAutOn (coneStrip s (i.map id Sum.inl)) e) ∧ α = Unitary.conjStarAlgAut ℂ A u * e) :
    IsCuttable hι α ∧ IsCuttable hι α⁻¹ := by
  have key : ∀ {s : ℝ}, 0 < s → ∀ (u : unitary A) (e : A ≃⋆ₐ[ℂ] A),
      ((∃ i, hι.IsAutOn (conePiece s i) e) ∨ ∃ i : Fin 4 ⊕ Fin 4,
        hι.IsAutOn (coneStrip s (i.map id Sum.inl)) e) → ∃ (u' : unitary A) (σ τ : A ≃⋆ₐ[ℂ] A),
      IsConePair hι s σ τ ∧
        Unitary.conjStarAlgAut ℂ A u * e = Unitary.conjStarAlgAut ℂ A u' * (σ * τ) := by
    intro s hs u e he
    have h1 : ∀ {κ : Type} {P : κ → Set (Fin 2 → ℤ)}, ⋃ i, P i = Set.univ →
        hι.IsBlockDiagonal P (1 : A ≃⋆ₐ[ℂ] A) := fun hP =>
      ⟨hP, fun _ => ⟨1, one_mem _, fun _ _ => rfl⟩⟩
    rcases he with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ⟨u, 1, e, ⟨hs, ConePair.isBlockDiagonal_of_isAutOn
        (pairwise_disjoint_conePiece hs) iUnion_conePiece hi i subset_rfl,
        h1 iUnion_coneStrip, fun _ _ => rfl⟩, by rw [one_mul]⟩
    · refine ⟨u, e, 1, ⟨hs, h1 iUnion_conePiece,
        ConePair.isBlockDiagonal_of_isAutOn
        (disjoint_coneStrip hs) iUnion_coneStrip hi _ subset_rfl, fun a ha => ?_⟩,
        by rw [mul_one]⟩
      refine hι.apply_eq_self_of_disjoint (isAutOn_iff.1 hi)
        (disjoint_coneStrip hs ?_) ha
      rcases i with i | i <;> simp
  have hinv : ∀ {Γ} {e : A ≃⋆ₐ[ℂ] A}, hι.IsAutOn Γ e → hι.IsAutOn Γ e⁻¹ := fun he =>
    isAutOn_iff.2 (inv_mem (isAutOn_iff.1 he))
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨u, e, he, rfl⟩ := h s hs
    exact key hs u e he
  · obtain ⟨u, e, he, rfl⟩ := h s hs
    obtain ⟨w, hw⟩ := exists_inv_eq u e
    rw [hw]
    exact key hs w e⁻¹ (he.imp (fun ⟨i, hi⟩ => ⟨i, hinv hi⟩) fun ⟨i, hi⟩ => ⟨i, hinv hi⟩)

/-- A product of automorphisms of the two halves of a region is supported in the region. -/
theorem supportedAut_of_isHalvesAut {Γ : Set (Fin 2 → ℤ)} {i : Fin 2} {e : A ≃⋆ₐ[ℂ] A}
    (h : IsHalvesAut hι i Γ e) : e ∈ hι.supportedAut Γ := by
  obtain ⟨f, hf, rfl⟩ := h
  exact mul_mem (hι.supportedAut_mono Set.inter_subset_left
      (isAutOn_iff.1 (hf _)))
    (hι.supportedAut_mono Set.inter_subset_left (isAutOn_iff.1 (hf _)))

end general

section qubit

variable {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}

/-- The site `(20 (n + 1), m (n + 1))`. -/
def site (m n : ℕ) : Fin 2 → ℤ := ![20 * (n + 1), m * (n + 1)]

/-- The sites `site m n` lie in the cones of slope at least `m / 20`. -/
theorem site_mem_slopeCone (m n : ℕ) (t : ℝ) : site m n ∈ slopeCone t ↔ (m / 20 : ℝ) ≤ t := by
  have h : (0 : ℝ) < n + 1 := by positivity
  rw [mem_slopeCone, site]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), ← mul_assoc,
    mul_le_mul_iff_left₀ h, div_le_iff₀ (by norm_num)]

/-- The sites `site m n` lie in the quadrant of the upper right. -/
theorem site_mem_quadrant (m n : ℕ) : site m n ∈ quadrant 1 := by
  constructor
  · change (0 : ℤ) ≤ m * (n + 1)
    positivity
  · change (0 : ℤ) ≤ 20 * (n + 1)
    positivity

/-- At every slope one piece or one strip contains all the sites on two half lines of slopes `1` and
`21 / 20`. -/
theorem exists_forall_site_mem {s : ℝ} (hs : 0 < s) :
    (∃ i, ∀ n, site 20 n ∈ conePiece s i ∧ site 21 n ∈ conePiece s i) ∨
      ∃ i : Fin 4 ⊕ Fin 4, ∀ n, site 20 n ∈ coneStrip s (i.map id Sum.inl) ∧
        site 21 n ∈ coneStrip s (i.map id Sum.inl) := by
  have hq := site_mem_quadrant
  have h20 (n : ℕ) {t : ℝ} (ht : 1 ≤ t) : site 20 n ∈ slopeCone t :=
    (site_mem_slopeCone _ _ _).2 (by norm_num; linarith)
  have h21 (n : ℕ) {t : ℝ} (ht : 21 / 20 ≤ t) : site 21 n ∈ slopeCone t :=
    (site_mem_slopeCone _ _ _).2 (by norm_num; linarith)
  have h20' (n : ℕ) {t : ℝ} (ht : t < 1) : site 20 n ∉ slopeCone t := fun h => by
    have := (site_mem_slopeCone _ _ _).1 h
    norm_num at this
    linarith
  have h21' (n : ℕ) {t : ℝ} (ht : t < 21 / 20) : site 21 n ∉ slopeCone t := fun h => by
    have := (site_mem_slopeCone _ _ _).1 h
    norm_num at this
    linarith
  by_cases h1 : s < 1
  · exact .inl ⟨.inr (.inr 0), fun n => ⟨⟨h20' n h1, (hq _ _).1⟩, h21' n (by linarith), (hq _ _).1⟩⟩
  by_cases h2 : s < 21 / 20
  · exact .inr ⟨.inr 1, fun n => ⟨⟨⟨h20 n (by linarith), h20' n (by linarith)⟩, hq _ _⟩,
      ⟨h21 n (by linarith), h21' n (by linarith)⟩, hq _ _⟩⟩
  by_cases h3 : s / 2 < 1
  · exact .inl ⟨.inr (.inl 1), fun n => ⟨⟨⟨h20 n (by linarith), h20' n (by linarith)⟩, hq _ _⟩,
      ⟨h21 n (by linarith), h21' n (by linarith)⟩, hq _ _⟩⟩
  by_cases h4 : s / 2 < 21 / 20
  · exact .inr ⟨.inl 1, fun n => ⟨⟨⟨h20 n (by linarith), h20' n (by linarith)⟩, hq _ _⟩,
      ⟨h21 n (by linarith), h21' n (by linarith)⟩, hq _ _⟩⟩
  · exact .inl ⟨.inl 1, fun n => ⟨⟨h20 n (by linarith), (hq _ _).2⟩, h21 n (by linarith),
      (hq _ _).2⟩⟩

/-- **A cuttable automorphism outside the class `SQAut`.** The couplings of the sites `site 20 n`
with the sites `site 21 n` are cut at every slope, by wide strips, but not by the narrow strips
between nine cones of slopes between `1` and `21 / 20`. -/
theorem exists_isCuttable_not_isSQAut (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ α : A ≃⋆ₐ[ℂ] A, IsCuttable hι α ∧ IsCuttable hι α⁻¹ ∧ ¬ IsSQAut hι α := by
  have hidx : ∀ m n : ℕ, (site m n 0).natAbs / 20 - 1 = n := fun m n => by
    change (20 * ((n : ℤ) + 1)).natAbs / 20 - 1 = n
    omega
  obtain ⟨α, hα, h⟩ := exists_coupling hι (p := site 20) (q := site 21)
    (idx := fun s => (s 0).natAbs / 20 - 1) (hidx 20) (hidx 21) fun n hn => by
      have : ((20 : ℕ) : ℤ) * (n + 1) = (21 : ℕ) * (n + 1) := congrFun hn 1
      push_cast at this
      omega
  obtain ⟨h1, h2⟩ : IsCuttable hι α ∧ IsCuttable hι α⁻¹ := isCuttable_of_forall fun s hs => by
    rcases exists_forall_site_mem hs with ⟨i, hi⟩ | ⟨i, hi⟩
    · obtain ⟨v, e, he, hv⟩ := h 0 _ fun n _ => hi n
      exact ⟨v, e, .inl ⟨i, he⟩, hv⟩
    · obtain ⟨v, e, he, hv⟩ := h 0 _ fun n _ => hi n
      exact ⟨v, e, .inr ⟨i, he⟩, hv⟩
  refine ⟨α, h1, h2, fun hS => ?_⟩
  have hc : ∀ i : Fin 9, planarCone (Real.arctan (1 + (i + 1) / 200)) =
      slopeCone (1 + (i + 1) / 200) := fun i => ConePair.planarCone_arctan _
  obtain ⟨τ, σ, hd⟩ := hS (fun i => Real.arctan (1 + (i + 1) / 200)) (fun i j hij =>
      Real.arctan_strictMono (by
        have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
        linarith))
    (Real.arctan_pos.2 (by positivity)) (Real.arctan_lt_pi_div_two _)
  obtain ⟨v, hv⟩ := hd.exists_eq
  have hsub : ∀ {i j : Fin 9}, i ≤ j → planarCone (Real.arctan (1 + (i + 1) / 200)) ⊆
      planarCone (Real.arctan (1 + (j + 1) / 200)) := fun {i j} hij => by
    rw [hc, hc]
    have : ((i : ℕ) : ℝ) ≤ (j : ℕ) := by exact_mod_cast hij
    exact slopeCone_mono (by linarith)
  refine coupling_not_split (idx := fun s => (s 0).natAbs / 20 - 1) hι (hidx 20) (hidx 21) hα
    (hv.trans (mul_assoc _ _ _)) 0 fun n _ =>
      ⟨planarCone (Real.arctan (1 + ((1 : Fin 9) + 1) / 200)), fun h => ?_, ?_⟩
  · rw [hc, site_mem_slopeCone] at h
    norm_num at h
  · have hp : site 20 n ∈ planarCone (Real.arctan (1 + ((0 : Fin 9) + 1) / 200)) := by
      rw [hc, site_mem_slopeCone]
      norm_num
    have hfix : ∀ {Γ} {e : A ≃⋆ₐ[ℂ] A}, e ∈ hι.supportedAut Γ → site 20 n ∉ Γ →
        e (atSite ι (site 20 n) sx) = atSite ι (site 20 n) sx := fun he hn =>
      he.1 _ (atSite_mem hι hn _)
    have hfix' : ∀ {Γ} {i : Fin 9} {e : A ≃⋆ₐ[ℂ] A},
        IsQuartersAut hι (Γ \ planarCone (Real.arctan (1 + (i + 1) / 200))) e →
          e (atSite ι (site 20 n) sx) = atSite ι (site 20 n) sx := fun {Γ i e} he =>
      hfix (ConePair.mem_supportedAut_of_isQuartersAut he) fun h => h.2 (hsub (Fin.zero_le i) hp)
    change τ 0 (τ 1 (τ 2 (τ 3 (σ 0 (σ 1 (σ 2 (atSite ι (site 20 n) sx))))))) ∈ _
    rw [hfix' hd.sigma_two, hfix' hd.sigma_one, hfix' hd.sigma_zero,
      hfix (supportedAut_of_isHalvesAut hd.tau_three) fun h => h (hsub (by decide) hp),
      hfix' hd.tau_two, hfix' hd.tau_one]
    exact ((supportedAut_of_isHalvesAut hd.tau_zero).2 _ (atSite_mem hι (hsub (by decide) hp) _)).1

/-- The same automorphism for a trivial symmetry: it is cuttable with the symmetry and is not in the
class `GSQAut`. -/
theorem exists_isCuttableWith_not_isGSQAut (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (G : Type*)
    [Group G] : ∃ α : A ≃⋆ₐ[ℂ] A, IsCuttableWith hι (Set.range fun _ : G => 1) α ∧
      IsCuttableWith hι (Set.range fun _ : G => 1) α⁻¹ ∧
        ¬ IsGSQAut hι (1 : G →* Matrix.unitaryGroup (Fin 2) ℂ) α := by
  have hB : ∀ {α : A ≃⋆ₐ[ℂ] A}, IsCuttable hι α → IsCuttableWith hι (Set.range fun _ : G => 1) α :=
    fun h s hs => by
      obtain ⟨u, σ, τ, hp, he⟩ := h s hs
      refine ⟨u, σ, τ, hp, ?_, he⟩
      rintro _ ⟨g, rfl⟩
      exact ⟨Commute.one_right _, Commute.one_right _⟩
  obtain ⟨α, h1, h2, h3⟩ := exists_isCuttable_not_isSQAut hι
  refine ⟨α, hB h1, hB h2, fun ⟨_, _, h⟩ => h3 fun θ hθ h0 h8 => ?_⟩
  obtain ⟨t, u, hd, -⟩ := h θ hθ h0 h8
  exact ⟨t, u, hd⟩

/-- **An automorphism of the class `QAut` that is not cuttable.** The couplings of the sites
`(0, n + 1)` with the sites `(0, -n - 1)` act off every cone, but they cannot be split into parts
above and below the first axis. -/
theorem exists_isQAut_not_isCuttable (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ α : A ≃⋆ₐ[ℂ] A, IsQAut hι α ∧ ¬ IsCuttable hι α := by
  have hp : ∀ n : ℕ, ((![0, n + 1] : Fin 2 → ℤ) 1).natAbs - 1 = n := fun n => by
    change ((n : ℤ) + 1).natAbs - 1 = n
    omega
  have hq : ∀ n : ℕ, ((![0, -n - 1] : Fin 2 → ℤ) 1).natAbs - 1 = n := fun n => by
    change (-(n : ℤ) - 1).natAbs - 1 = n
    omega
  obtain ⟨α, hα, h⟩ := exists_coupling hι (p := fun n : ℕ => ![0, n + 1])
    (q := fun n : ℕ => ![0, -n - 1]) (idx := fun s => (s 1).natAbs - 1) hp hq fun n hn => by
      have : (n : ℤ) + 1 = -n - 1 := congrFun hn 1
      omega
  refine ⟨α, fun θ hθ => ?_, fun hC => ?_⟩
  · have hm : ∀ b : ℤ, b ≠ 0 → ![0, b] ∈ (planarCone θ)ᶜ := fun b hb hb' => by
      rw [mem_planarCone_iff (by linarith [hθ.1, Real.pi_pos]) hθ.2] at hb'
      simp [hb] at hb'
    obtain ⟨v, e, he, hv⟩ := h 0 (planarCone θ)ᶜ fun n _ => ⟨hm _ (by omega), hm _ (by omega)⟩
    exact ⟨1, 1, e, isAutOn_iff.2 (one_mem _),
      isAutOn_iff.2 (one_mem _), he, v, by rw [mul_one, mul_one, hv]⟩
  · obtain ⟨u, σ, τ, hp', hu⟩ := hC 1 one_pos
    refine coupling_not_split (idx := fun s => (s 1).natAbs - 1) hι hp hq hα hu 0 fun n _ =>
      ⟨upperHalf, fun h => ?_, ?_⟩
    · change (0 : ℤ) ≤ -n - 1 at h
      omega
    · have hpiece : (![0, n + 1] : Fin 2 → ℤ) ∈ conePiece 1 (.inr (.inr 0)) := by
        refine ⟨fun h => ?_, ?_⟩
        · have h' : |((n : ℤ) + 1 : ℝ)| ≤ 1 * |(0 : ℝ)| := by simpa using mem_slopeCone.1 h
          rw [abs_zero, mul_zero, abs_nonpos_iff] at h'
          exact absurd h' (by positivity)
        · change (0 : ℤ) ≤ n + 1
          omega
      have h1 := (hp'.pieces.mem_blockPreserving_part _ _ (atSite_mem hι hpiece sx)).1
      exact (hp'.strips_mem_blockPreserving (S := upperHalf) (fun i => subset_or_disjoint_of_forall
        fun p hp q hq => (coneStrip_agree one_pos hp hq).2.2.2.2.1) _
          (hι.regionAlgebra_mono (fun p hp => hp.2) h1)).1

end qubit

end Published.Links.CuttableClasses
