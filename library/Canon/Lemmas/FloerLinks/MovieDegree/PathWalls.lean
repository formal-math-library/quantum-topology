/-
The Euler characteristic of walls over paths attached to a compact set.
-/
import Canon.Lemmas.FloerLinks.MovieDegree.StripEuler

/-!
# Walls over paths

A compact set of `Z × [0, 1]` is enlarged by the walls over finitely many paths in `Z`, each path
marked at one point of its inside, the walls meeting the set only in whole upright lines over
marked points and ends, and each other only over ends.  The Euler characteristic then grows by the
number of these points with their lines off the set and falls by two for each path.

## Main definitions

* `FoamCat.wallKnots`: the ends and marks of the paths that lie off a set.

## Main results

* `FoamCat.hasFiniteEuler_of_walls`: the formula.
-/

open Set Function Topology AlgebraicTopology HandleCalculus
open scoped unitInterval

noncomputable section

namespace FoamCat

variable {Z : Type} [TopologicalSpace Z]

open Classical in
/-- The ends and marks of the paths that lie off the set `Q`, as points. -/
def wallKnots {ι : Type*} [Fintype ι] (γ : ι → ℝ → Z) (c : ι → ℝ) (Q : Set Z) : Finset Z :=
  ((Finset.univ.image fun i => γ i 0) ∪ (Finset.univ.image fun i => γ i (c i)) ∪
    Finset.univ.image fun i => γ i 1).filter (· ∉ Q)

/-- The parameter of a point of the first or second half of a marked path. -/
theorem exists_half_param {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ b : Fin 2, ∃ u ∈ Icc (0 : ℝ) 1, (if b = 0 then c * u else c + (1 - c) * u) = s := by
  have h0 := hc.1
  rcases le_total s c with h | h
  · refine ⟨0, s / c, ⟨div_nonneg hs.1 h0.le, (div_le_one h0).2 h⟩, ?_⟩
    simp only [if_true]
    field_simp
  · have h1 : 0 < 1 - c := by linarith [hc.2]
    refine ⟨1, (s - c) / (1 - c), ⟨div_nonneg (by linarith) h1.le,
      (div_le_one h1).2 (by linarith [hs.2])⟩, ?_⟩
    simp only [one_ne_zero, if_false]
    field_simp
    ring

/-- **The Euler characteristic with walls over paths attached.** -/
theorem hasFiniteEuler_of_walls [T2Space Z] {n : ℕ} {γ : Fin n → ℝ → Z} {c : Fin n → ℝ}
    {B X : Set (Z × ℝ)} {Q : Set Z} (hB : IsCompact B) (hc : ∀ i, c i ∈ Ioo (0 : ℝ) 1)
    (hγ : ∀ i, ContinuousOn (γ i) (Icc 0 1))
    (hover : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (γ i s, t) ∈ B ↔ γ i s ∈ Q)
    (honly : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, γ i s ∈ Q → s = 0 ∨ s = c i ∨ s = 1)
    (hinj : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, γ i s = γ j s' →
      (i = j ∧ s = s') ∨ (s = 0 ∨ s = 1) ∧ (s' = 0 ∨ s' = 1))
    (hX : X = B ∪ ⋃ i, (γ i '' Icc 0 1) ×ˢ Icc (0 : ℝ) 1) {b : ℤ} (fB : HasFiniteEuler B b) :
    HasFiniteEuler X (b + (wallKnots γ c Q).card - 2 * n) := by
  classical
  let K := wallKnots γ c Q
  let Y₀ : Set (Z × ℝ) := B ∪ (K : Set Z) ×ˢ Icc (0 : ℝ) 1
  have hknot : ∀ z ∈ K, ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, (s = 0 ∨ s = c i ∨ s = 1) ∧ γ i s = z := by
    intro z hz
    simp only [K, wallKnots, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at hz
    rcases hz.1 with (⟨i, h⟩ | ⟨i, h⟩) | ⟨i, h⟩
    · exact ⟨i, 0, left_mem_Icc.2 zero_le_one, Or.inl rfl, h⟩
    · exact ⟨i, c i, Ioo_subset_Icc_self (hc i), Or.inr (Or.inl rfl), h⟩
    · exact ⟨i, 1, right_mem_Icc.2 zero_le_one, Or.inr (Or.inr rfl), h⟩
  have hKQ : ∀ z ∈ K, z ∉ Q := fun z hz => (Finset.mem_filter.1 hz).2
  have hdisj : ∀ z ∈ (K : Set Z), ∀ t ∈ Icc (0 : ℝ) 1, (z, t) ∉ B := fun z hz t ht h => by
    obtain ⟨i, s, hs, -, rfl⟩ := hknot z hz
    exact hKQ _ hz ((hover i s hs t ht).1 h)
  have hlines : IsCompact ((K : Set Z) ×ˢ Icc (0 : ℝ) 1) :=
    K.finite_toSet.isCompact.prod isCompact_Icc
  have hY₀ : IsCompact Y₀ := hB.union hlines
  -- the two parts of the compact set
  have fY₀ : HasFiniteEuler Y₀ (b + K.card) := by
    let U : Set Y₀ := {z | (z : Z × ℝ) ∉ (K : Set Z) ×ˢ Icc (0 : ℝ) 1}
    let V : Set Y₀ := {z | (z : Z × ℝ) ∉ B}
    let eU : U ≃ₜ B := SingularHomology.subspaceHomeomorph U subset_union_left fun z =>
      ⟨fun h => z.2.resolve_right h, fun h hl => hdisj _ hl.1 _ hl.2 h⟩
    let eV : V ≃ₜ ↥((K : Set Z) ×ˢ Icc (0 : ℝ) 1) :=
      SingularHomology.subspaceHomeomorph V subset_union_right fun z =>
        ⟨fun h => z.2.resolve_left h, fun hl => hdisj _ hl.1 _ hl.2⟩
    have : IsEmpty ↥(U ∩ V) := ⟨fun z => z.1.2.elim z.2.2 z.2.1⟩
    have hI : ContractibleSpace (Icc (0 : ℝ) 1) :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
    obtain ⟨h1, h2⟩ := (isHomologyFinite_of_contractibleSpace
      (X := Icc (0 : ℝ) 1)).fin_prod K.card
    let eK : Fin K.card ≃ₜ (K : Set Z) := K.equivFin.symm.toHomeomorphOfDiscrete
    have fK : HasFiniteEuler ↥((K : Set Z) ×ˢ Icc (0 : ℝ) 1) K.card :=
      HasFiniteEuler.of_homeomorph
        ⟨_, h1, by rw [h2, BordismB.eulerCharacteristic_eq_one_of_contractibleSpace]; simp⟩
        ((Homeomorph.Set.prod _ _).trans ((eK.symm.prodCongr (Homeomorph.refl _))))
    have h := HasFiniteEuler.of_cover (U := U) (V := V)
      (hlines.isClosed.preimage continuous_subtype_val).isOpen_compl
      (hB.isClosed.preimage continuous_subtype_val).isOpen_compl
      (eq_univ_of_forall fun z => (z.2 : (z : Z × ℝ) ∈ B ∪ _).elim
        (fun hz => Or.inl fun hl => hdisj _ hl.1 _ hl.2 hz)
        fun hz => Or.inr fun hb => hdisj _ hz.1 _ hz.2 hb)
      (fB.of_homeomorph eU) (fK.of_homeomorph eV)
      ⟨0, isHomologyFinite_of_isEmpty, eulerCharacteristic_of_isEmpty⟩
    simpa using h
  -- the strips
  let e : Fin (n * 2) ≃ Fin n × Fin 2 := finProdFinEquiv.symm
  let half : Fin n × Fin 2 → ℝ → ℝ := fun w u =>
    if w.2 = 0 then c w.1 * u else c w.1 + (1 - c w.1) * u
  have hhalf : ∀ w, ∀ u ∈ Icc (0 : ℝ) 1, half w u ∈ Icc (0 : ℝ) 1 ∧
      ((half w u = 0 ∨ half w u = c w.1 ∨ half w u = 1) ↔ (u = 0 ∨ u = 1)) := by
    rintro ⟨i, b⟩ u ⟨hu0, hu1⟩
    obtain ⟨h0, h1⟩ := hc i
    obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
    · simp only [half, if_true]
      refine ⟨⟨by positivity, by nlinarith⟩, ⟨?_, ?_⟩⟩
      · rintro (h | h | h)
        · exact Or.inl ((mul_eq_zero.1 h).resolve_left h0.ne')
        · exact Or.inr (by nlinarith)
        · exact absurd h (by nlinarith)
      · rintro (rfl | rfl) <;> simp
    · simp only [half, one_ne_zero, if_false]
      have hlo := mul_nonneg (sub_nonneg.2 h1.le) hu0
      have hhi := mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 hu1)
      refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩⟩
      · rintro (h | h | h)
        · linarith
        · exact Or.inl ((mul_eq_zero.1 (by linarith : (1 - c i) * u = 0)).resolve_left
            (sub_ne_zero.2 h1.ne'))
        · refine Or.inr (sub_eq_zero.1 ((mul_eq_zero.1
            (by linarith : (1 - c i) * (u - 1) = 0)).resolve_left (sub_ne_zero.2 h1.ne')))
      · rintro (rfl | rfl) <;> simp
  have hhalfinj : ∀ i, ∀ b b' : Fin 2, ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
      ¬(u = 0 ∨ u = 1) → half (i, b) u = half (i, b') u' → b = b' ∧ u = u' := by
    intro i b b' u ⟨hu0, hu1⟩ u' ⟨hv0, hv1⟩ hu h
    obtain ⟨h0, h1⟩ := hc i
    obtain ⟨hne0, hne1⟩ := not_or.1 hu
    have hu0' := hu0.lt_of_ne (Ne.symm hne0)
    have hu1' := hu1.lt_of_ne hne1
    obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
    all_goals obtain rfl | rfl : b' = 0 ∨ b' = 1 := by omega
    all_goals simp only [half, if_true, one_ne_zero, if_false] at h
    · exact ⟨rfl, mul_left_cancel₀ h0.ne' h⟩
    · nlinarith
    · nlinarith
    · exact ⟨rfl, mul_left_cancel₀ (sub_ne_zero.2 h1.ne') (by linarith)⟩
  have hmem : ∀ (i : Fin n), ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (γ i s, t) ∈ X :=
    fun i s hs t ht => hX ▸ Or.inr (mem_iUnion.2 ⟨i, ⟨s, hs, rfl⟩, ht⟩)
  have hY₀mem : ∀ (i : Fin n), ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ((γ i s, t) ∈ Y₀ ↔ s = 0 ∨ s = c i ∨ s = 1) := by
    intro i s hs t ht
    constructor
    · rintro (h | h)
      · exact honly i s hs ((hover i s hs t ht).1 h)
      · obtain ⟨j, s', hs', hk, he⟩ := hknot _ h.1
        rcases hinj j i s' hs' s hs he with ⟨rfl, rfl⟩ | ⟨-, h' | h'⟩
        exacts [hk, Or.inl h', Or.inr (Or.inr h')]
    · intro h
      by_cases hq : γ i s ∈ Q
      · exact Or.inl ((hover i s hs t ht).2 hq)
      · refine Or.inr ⟨Finset.mem_coe.2 (Finset.mem_filter.2 ⟨?_, hq⟩), ht⟩
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        rcases h with rfl | rfl | rfl
        exacts [Or.inl (Or.inl ⟨i, rfl⟩), Or.inl (Or.inr ⟨i, rfl⟩), Or.inr ⟨i, rfl⟩]
  have hI2 : ∀ {p : ℝ × ℝ}, p ∈ I ×ˢ I → p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 := id
  let φ : Fin (n * 2) → ℝ × ℝ → Z × ℝ := fun k p => (γ (e k).1 (half (e k) p.1), p.2)
  have hφX : ∀ k, ∀ p ∈ I ×ˢ I, φ k p ∈ X := fun k p hp =>
    hmem _ _ (hhalf _ _ (hI2 hp).1).1 _ (hI2 hp).2
  have hφc : ∀ k, ContinuousOn (φ k) (I ×ˢ I) := fun k => by
    refine ((hγ (e k).1).comp ?_ fun p hp => (hhalf _ _ (hI2 hp).1).1).prodMk
      continuous_snd.continuousOn
    by_cases h : (e k).2 = 0 <;> simp only [half, h, if_true, if_false] <;> fun_prop
  have hB' : B ⊆ X := hX ▸ subset_union_left
  have hY₀X : Y₀ ⊆ X := union_subset hB' fun z hz => by
    obtain ⟨i, s, hs, -, he⟩ := hknot _ hz.1
    rw [← Prod.mk.eta (p := z), ← he]
    exact hmem i s hs _ hz.2
  rcases isEmpty_or_nonempty (Fin (n * 2)) with hn | hn
  · -- no paths
    have hn' : n = 0 := by
      by_contra h
      exact hn.false ⟨0, by omega⟩
    subst hn'
    have hXY : Y₀ = X := hY₀X.antisymm (hX ▸ union_subset subset_union_left
      (iUnion_subset fun i => i.elim0))
    have := fY₀.of_homeomorph (Homeomorph.setCongr hXY.symm)
    simpa using this
  have h0I : ((0 : ℝ), (0 : ℝ)) ∈ I ×ˢ I := ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
  -- as a subspace
  let ψ : Fin (n * 2) → ℝ × ℝ → X := fun k p =>
    if h : p ∈ I ×ˢ I then ⟨φ k p, hφX k p h⟩ else ⟨φ k (0, 0), hφX k _ h0I⟩
  have hψ : ∀ k, ∀ p ∈ I ×ˢ I, (ψ k p : Z × ℝ) = φ k p := fun k p hp => by
    simp only [ψ, dif_pos hp]
  let eY : ↥(Subtype.val ⁻¹' Y₀ : Set X) ≃ₜ Y₀ :=
    SingularHomology.subspaceHomeomorph _ hY₀X fun _ => Iff.rfl
  have key := hasFiniteEuler_of_strips (X := X) (Y := Subtype.val ⁻¹' Y₀) (φ := ψ)
    (IsEmbedding.subtypeVal.isCompact_iff.2 (by
      rwa [Subtype.image_preimage_coe, inter_eq_right.2 hY₀X]))
    (fun k => IsEmbedding.subtypeVal.continuousOn_iff.2
      ((hφc k).congr fun p hp => hψ k p hp))
    (fun k p hp => by
      show (ψ k p : Z × ℝ) ∈ Y₀ ↔ _
      rw [hψ k p hp, hY₀mem _ _ (hhalf _ _ (hI2 hp).1).1 _ (hI2 hp).2]
      exact (hhalf _ _ (hI2 hp).1).2)
    (fun k k' p hp q hq hY h => by
      have h' := congrArg Subtype.val h
      rw [hψ k p hp, hψ k' q hq] at h'
      have hp1 : ¬(p.1 = 0 ∨ p.1 = 1) := fun h0 => hY (show (ψ k p : Z × ℝ) ∈ Y₀ by
        rw [hψ k p hp, hY₀mem _ _ (hhalf _ _ (hI2 hp).1).1 _ (hI2 hp).2]
        exact (hhalf _ _ (hI2 hp).1).2.2 h0)
      obtain ⟨h1, h2⟩ := Prod.mk.inj h'
      rcases hinj _ _ _ (hhalf _ _ (hI2 hp).1).1 _ (hhalf _ _ (hI2 hq).1).1 h1 with
        ⟨e1, e2⟩ | ⟨h3, -⟩
      · rcases hek : e k with ⟨i, b⟩
        rcases hek' : e k' with ⟨j, b'⟩
        rw [hek, hek'] at e2
        obtain rfl : i = j := by rw [hek, hek'] at e1; exact e1
        obtain ⟨rfl, e3⟩ := hhalfinj i b b' _ (hI2 hp).1 _ (hI2 hq).1 hp1 e2
        exact ⟨e.injective (hek.trans hek'.symm), Prod.ext e3 h2⟩
      · exact absurd ((hhalf _ _ (hI2 hp).1).2.1 (h3.imp id Or.inr)) hp1)
    (fun z => by
      have hz : (z : Z × ℝ) ∈ B ∪ ⋃ i, (γ i '' Icc 0 1) ×ˢ Icc (0 : ℝ) 1 := hX ▸ z.2
      rcases hz with hz | hz
      · exact Or.inl (Or.inl hz)
      · obtain ⟨i, ⟨s, hs, hγs⟩, ht⟩ := mem_iUnion.1 hz
        obtain ⟨b', u, hu, hus⟩ := exists_half_param (hc i) hs
        refine Or.inr ⟨e.symm (i, b'), (u, z.1.2), ⟨hu, ht⟩, Subtype.ext ?_⟩
        rw [hψ _ _ ⟨hu, ht⟩]
        refine Prod.ext ?_ rfl
        simp only [φ, Equiv.apply_symm_apply, half]
        rw [hus, hγs])
    (fY₀.of_homeomorph eY)
  convert key using 1
  push_cast
  ring

end FoamCat
