/-
The complexity of a map to the circle with more or fewer sheets along a collar.
-/
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Collar
import Canon.Lemmas.SingularHomology.EulerHandles

/-!
# Sheets along a collar

Along a collar of a surface `S` let a map to the circle be a map of `S` times a turn of the circle.
Its fibre crosses the collar in a part of the infinite cyclic covering of `S`.  If the map turns `j`
times less, the fibre loses `j` copies of `S`, cut open along a level.

## Main results

* `FurtherProofs.PropertyP.IsCollar.complexity_eq_sub`
-/

noncomputable section

open Set Filter Function Topology Complex AlgebraicTopology
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

section Parts

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The homology is of finite type. -/
private def IsFiniteType (X : Type) [TopologicalSpace X] : Prop :=
  ∃ n, IsHomologyFinite X n

private theorem IsFiniteType.of_homeomorph (h : IsFiniteType X) (e : X ≃ₜ Y) : IsFiniteType Y :=
  h.imp fun _ h => h.of_homeomorph e

/-- A continuous injective map of a compact set is a homeomorphism of each part to its image. -/
private theorem nonempty_homeomorph_image [T2Space Y] {f : X → Y} {K B : Set X} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hi : InjOn f K) (hB : B ⊆ K) : Nonempty (B ≃ₜ f '' B) := by
  have := isCompact_iff_compactSpace.1 hK
  have h1 := ((continuousOn_iff_continuous_domRestrict.1 hf).isClosedEmbedding
    (injOn_iff_injective.1 hi)).isEmbedding.comp (IsEmbedding.inclusion hB)
  refine ⟨h1.toHomeomorph.trans (Homeomorph.setCongr ?_)⟩
  rw [range_comp, range_inclusion]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hB hx⟩, hx, rfl⟩

/-- Inclusion–exclusion for the parts of a set in two open sets. -/
private theorem euler_parts {Z U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hZ : Z ⊆ U ∪ V)
    (hI : IsFiniteType ↥(Z ∩ (U ∩ V))) (h : IsFiniteType Z) :
    IsFiniteType ↥(Z ∩ U) ∧ IsFiniteType ↥(Z ∩ V) ∧
      eulerCharacteristic Z + eulerCharacteristic ↥(Z ∩ (U ∩ V)) =
        eulerCharacteristic ↥(Z ∩ U) + eulerCharacteristic ↥(Z ∩ V) := by
  let eU : ↥(Subtype.val ⁻¹' U : Set Z) ≃ₜ ↥(Z ∩ U) :=
    SingularHomology.subspaceHomeomorph _ inter_subset_left fun x => ⟨fun h => ⟨x.2, h⟩, And.right⟩
  let eV : ↥(Subtype.val ⁻¹' V : Set Z) ≃ₜ ↥(Z ∩ V) :=
    SingularHomology.subspaceHomeomorph _ inter_subset_left fun x => ⟨fun h => ⟨x.2, h⟩, And.right⟩
  let eI : ↥((Subtype.val ⁻¹' U : Set Z) ∩ Subtype.val ⁻¹' V) ≃ₜ ↥(Z ∩ (U ∩ V)) :=
    SingularHomology.subspaceHomeomorph _ inter_subset_left fun x => ⟨fun h => ⟨x.2, h⟩, And.right⟩
  have hUV : interior (Subtype.val ⁻¹' U : Set Z) ∪ interior (Subtype.val ⁻¹' V) = univ := by
    rw [(hU.preimage continuous_subtype_val).interior_eq,
      (hV.preimage continuous_subtype_val).interior_eq]
    exact eq_univ_of_forall fun x => hZ x.2
  obtain ⟨m, hm⟩ := hI
  obtain ⟨n, hn⟩ := h
  have hm' := (hm.mono (le_max_left m n)).of_homeomorph eI.symm
  have hn' := hn.mono (le_max_right m n)
  have h1 := IsHomologyFinite.left_of_cover hUV hn' hm'
  have h2 := IsHomologyFinite.left_of_cover ((union_comm _ _).trans hUV) hn' (inter_comm _ _ ▸ hm')
  refine ⟨⟨_, h1.of_homeomorph eU⟩, ⟨_, h2.of_homeomorph eV⟩, ?_⟩
  have h3 := (IsHomologyFinite.of_cover _ _ hUV h1 h2 hm').2
  rw [eulerCharacteristic_eq_of_homeomorph eU, eulerCharacteristic_eq_of_homeomorph eV,
    eulerCharacteristic_eq_of_homeomorph eI] at h3
  linarith

/-- Two sets in disjoint open sets. -/
private theorem euler_disjoint {A B U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (hA : A ⊆ U) (hB : B ⊆ V) (fA : IsFiniteType A) (fB : IsFiniteType B) :
    IsFiniteType ↥(A ∪ B) ∧
      eulerCharacteristic ↥(A ∪ B) = eulerCharacteristic A + eulerCharacteristic B := by
  let eU : ↥(Subtype.val ⁻¹' U : Set ↥(A ∪ B)) ≃ₜ ↥A :=
    SingularHomology.subspaceHomeomorph _ subset_union_left fun x =>
      ⟨fun h => x.2.resolve_right fun h' => disjoint_left.1 hUV h (hB h'), fun h => hA h⟩
  let eV : ↥(Subtype.val ⁻¹' V : Set ↥(A ∪ B)) ≃ₜ ↥B :=
    SingularHomology.subspaceHomeomorph _ subset_union_right fun x =>
      ⟨fun h => x.2.resolve_left fun h' => disjoint_left.1 hUV (hA h') h, fun h => hB h⟩
  have : IsEmpty ↥((Subtype.val ⁻¹' U : Set ↥(A ∪ B)) ∩ Subtype.val ⁻¹' V) :=
    ⟨fun x => disjoint_left.1 hUV x.2.1 x.2.2⟩
  obtain ⟨m, hm⟩ := fA
  obtain ⟨n, hn⟩ := fB
  obtain ⟨h1, h2⟩ := IsHomologyFinite.of_cover (Subtype.val ⁻¹' U : Set ↥(A ∪ B))
    (Subtype.val ⁻¹' V) (by
      rw [(hU.preimage continuous_subtype_val).interior_eq,
        (hV.preimage continuous_subtype_val).interior_eq]
      exact eq_univ_of_forall fun x => x.2.imp (fun h => hA h) fun h => hB h)
    ((hm.mono (le_max_left m n)).of_homeomorph eU.symm)
    ((hn.mono (le_max_right m n)).of_homeomorph eV.symm)
    (isHomologyFinite_of_isEmpty.mono (Nat.zero_le _))
  refine ⟨⟨_, h1⟩, ?_⟩
  rw [h2, eulerCharacteristic_eq_of_homeomorph eU, eulerCharacteristic_eq_of_homeomorph eV,
    eulerCharacteristic_of_isEmpty (X := ↥((Subtype.val ⁻¹' U : Set ↥(A ∪ B)) ∩
      Subtype.val ⁻¹' V)), sub_zero]

end Parts

section Cyclic

variable {S : Type} [TopologicalSpace S] {g : S → ℂ} {a b c d : ℝ}

/-- The part between two heights of the cyclic covering which belongs to a map to the circle. -/
private def cyclicPart (g : S → ℂ) (a b : ℝ) : Set (S × ℝ) :=
  {p | p.2 ∈ Ioo a b ∧ g p.1 * exp (p.2 * I) = 1}

/-- Two parts which overlap. -/
private theorem euler_cyclicPart (hac : a ≤ c) (hcb : c < b) (hbd : b ≤ d)
    (hI : IsFiniteType (cyclicPart g c b)) (h : IsFiniteType (cyclicPart g a d)) :
    IsFiniteType (cyclicPart g a b) ∧ IsFiniteType (cyclicPart g c d) ∧
      eulerCharacteristic (cyclicPart g a d) + eulerCharacteristic (cyclicPart g c b) =
        eulerCharacteristic (cyclicPart g a b) + eulerCharacteristic (cyclicPart g c d) := by
  have hU : cyclicPart g a d ∩ {p | p.2 < b} = cyclicPart g a b := Set.ext fun p =>
    ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨⟨h.1.1, h.1.2.trans_le hbd⟩, h.2⟩, h.1.2⟩⟩
  have hV : cyclicPart g a d ∩ {p | c < p.2} = cyclicPart g c d := Set.ext fun p =>
    ⟨fun h => ⟨⟨h.2, h.1.1.2⟩, h.1.2⟩, fun h => ⟨⟨⟨hac.trans_lt h.1.1, h.1.2⟩, h.2⟩, h.1.1⟩⟩
  have hUV : cyclicPart g a d ∩ ({p | p.2 < b} ∩ {p | c < p.2}) = cyclicPart g c b :=
    Set.ext fun p => ⟨fun h => ⟨⟨h.2.2, h.2.1⟩, h.1.2⟩, fun h =>
      ⟨⟨⟨hac.trans_lt h.1.1, h.1.2.trans_le hbd⟩, h.2⟩, h.1.2, h.1.1⟩⟩
  have := euler_parts (Z := cyclicPart g a d) (U := {p | p.2 < b}) (V := {p | c < p.2})
    (isOpen_lt continuous_snd continuous_const) (isOpen_lt continuous_const continuous_snd)
    (fun p _ => (lt_or_ge p.2 b).imp id hcb.trans_le) (hUV ▸ hI) h
  rwa [hU, hV, hUV] at this

/-- The covering has period `2 π`. -/
private theorem nonempty_homeomorph_cyclicPart (g : S → ℂ) (a b : ℝ) :
    Nonempty (cyclicPart g a b ≃ₜ cyclicPart g (a - 2 * Real.pi) (b - 2 * Real.pi)) := by
  let e : S × ℝ ≃ₜ S × ℝ := (Homeomorph.refl S).prodCongr (Homeomorph.subRight (2 * Real.pi))
  refine ⟨e.sets ?_⟩
  ext p
  have h1 : exp ((p.2 - 2 * Real.pi : ℝ) * I) = exp (p.2 * I) := by
    push_cast
    rw [sub_mul, exp_sub, exp_two_pi_mul_I, div_one]
  show _ ↔ p.2 - 2 * Real.pi ∈ _ ∧ g p.1 * exp ((p.2 - 2 * Real.pi : ℝ) * I) = 1
  rw [h1, sub_mem_Ioo_iff_left, sub_add_cancel, sub_add_cancel]
  rfl

/-- The points of the surface over an arc. -/
private def arcPart (g : S → ℂ) (a b : ℝ) : Set S :=
  Prod.fst '' cyclicPart g a b

omit [TopologicalSpace S] in
/-- The heights over a point differ by multiples of `2 π`. -/
private theorem eq_or_eq_add {s : S} {t u : ℝ} (ht : g s * exp (t * I) = 1)
    (hu : g s * exp (u * I) = 1) (h1 : -(2 * Real.pi) < t - u) (h2 : t - u < 2 * (2 * Real.pi)) :
    t = u ∨ t = u + 2 * Real.pi := by
  have h0 : g s ≠ 0 := fun h => by simp [h] at ht
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ h0 (ht.trans hu.symm))
  have hn' : t = u + n * (2 * Real.pi) := by simpa using congrArg im hn
  have h3 : (-1 : ℝ) < n := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right h Real.two_pi_pos.le]
  have h4 : (n : ℝ) < 2 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right h Real.two_pi_pos.le]
  have h5 : n = 0 ∨ n = 1 := by
    have h3' : (-1 : ℤ) < n := by exact_mod_cast h3
    have h4' : n < (2 : ℤ) := by exact_mod_cast h4
    omega
  rcases h5 with rfl | rfl
  · exact Or.inl (by simpa using hn')
  · exact Or.inr (by simpa using hn')

/-- Short arcs lift. -/
private theorem nonempty_homeomorph_arcPart [T2Space S] [CompactSpace S] (hg : Continuous g)
    (hab : b - a < 2 * Real.pi) : Nonempty (cyclicPart g a b ≃ₜ arcPart g a b) := by
  refine nonempty_homeomorph_image (K := {p : S × ℝ | p.2 ∈ Icc a b ∧ g p.1 * exp (p.2 * I) = 1})
    ((isCompact_univ.prod isCompact_Icc).of_isClosed_subset ((isClosed_Icc.preimage
      continuous_snd).inter (isClosed_eq (by fun_prop) continuous_const)) fun p hp =>
        ⟨mem_univ _, hp.1⟩) continuous_fst.continuousOn ?_ fun p hp =>
          ⟨Ioo_subset_Icc_self hp.1, hp.2⟩
  rintro ⟨s, t⟩ ht ⟨s', u⟩ hu (rfl : s = s')
  have h1 : a ≤ t ∧ t ≤ b := ht.1
  have h2 : a ≤ u ∧ u ≤ b := hu.1
  rcases eq_or_eq_add ht.2 hu.2 (by linarith) (by linarith [Real.pi_pos]) with h | h
  · exact Prod.ext rfl h
  · linarith

/-- The part over an arc is open. -/
private theorem isOpen_arcPart (hg : Continuous g) (h1 : ∀ s, ‖g s‖ = 1) (a b : ℝ) :
    IsOpen (arcPart g a b) := by
  have h : arcPart g a b = g ⁻¹' (exp '' {w | -w.im ∈ Ioo a b}) := by
    ext s
    constructor
    · rintro ⟨⟨s, t⟩, ⟨ht, hs⟩, rfl⟩
      refine ⟨-(t * I), by simpa using ht, ?_⟩
      rw [exp_neg]
      exact (eq_inv_of_mul_eq_one_left hs).symm
    · rintro ⟨w, hw, hs⟩
      have hw0 : w.re = 0 := by
        have := h1 s
        rwa [← hs, norm_exp, Real.exp_eq_one_iff] at this
      refine ⟨(s, -w.im), ⟨hw, ?_⟩, rfl⟩
      rw [← hs, ← exp_add, exp_eq_one_iff]
      exact ⟨0, Complex.ext (by simp [hw0]) (by simp)⟩
  rw [h]
  exact (isOpenMap_exp _ ((isOpen_Ioo.preimage (continuous_im.neg)))).preimage hg

/-- **One more sheet.** -/
private theorem euler_sheet [T2Space S] [CompactSpace S] (hg : Continuous g) (h1 : ∀ s, ‖g s‖ = 1)
    (hS : IsFiniteType S) {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ∀ c d, b - ρ ≤ c → c < d → d ≤ b + ρ → IsFiniteType (cyclicPart g c d))
    (hab : a < b - 2 * Real.pi) (h : IsFiniteType (cyclicPart g a b)) :
    IsFiniteType (cyclicPart g a (b - 2 * Real.pi)) ∧ eulerCharacteristic (cyclicPart g a b) =
      eulerCharacteristic (cyclicPart g a (b - 2 * Real.pi)) + eulerCharacteristic S := by
  obtain ⟨ε, hε, hερ, hεa, hε1⟩ : ∃ ε > 0, 2 * ε ≤ ρ ∧ ε < b - 2 * Real.pi - a ∧ ε ≤ 1 :=
    ⟨min (ρ / 2) (min ((b - 2 * Real.pi - a) / 2) 1), by
      have : 0 < (b - 2 * Real.pi - a) / 2 := by linarith
      positivity, by linarith [min_le_left (ρ / 2) (min ((b - 2 * Real.pi - a) / 2) 1)], by
      have := (min_le_right (ρ / 2) (min ((b - 2 * Real.pi - a) / 2) 1)).trans (min_le_left _ _)
      linarith, (min_le_right _ _).trans (min_le_right _ _)⟩
  have hπ := Real.two_le_pi
  have hper : ∀ c d, eulerCharacteristic (cyclicPart g (c - 2 * Real.pi) (d - 2 * Real.pi)) =
      eulerCharacteristic (cyclicPart g c d) := fun c d =>
    (eulerCharacteristic_eq_of_homeomorph (nonempty_homeomorph_cyclicPart g c d).some).symm
  have hper' : ∀ {c d}, IsFiniteType (cyclicPart g c d) →
      IsFiniteType (cyclicPart g (c - 2 * Real.pi) (d - 2 * Real.pi)) := fun h =>
    h.of_homeomorph (nonempty_homeomorph_cyclicPart g _ _).some
  have harc : ∀ {c d}, d - c < 2 * Real.pi →
      eulerCharacteristic (arcPart g c d) = eulerCharacteristic (cyclicPart g c d) := fun h =>
    (eulerCharacteristic_eq_of_homeomorph (nonempty_homeomorph_arcPart hg h).some).symm
  have harc' : ∀ {c d}, d - c < 2 * Real.pi → IsFiniteType (cyclicPart g c d) →
      IsFiniteType (arcPart g c d) := fun h h' =>
    h'.of_homeomorph (nonempty_homeomorph_arcPart hg h).some
  -- the small parts
  have f1 := hf (b - ε) b (by linarith) (by linarith) (by linarith)
  have f2 := hf (b + ε) (b + 2 * ε) (by linarith) (by linarith) (by linarith)
  -- the cut of the long part
  obtain ⟨g1, g2, e1⟩ := euler_cyclicPart (g := g) (a := a) (c := b - ε - 2 * Real.pi)
    (b := b - 2 * Real.pi) (d := b) (by linarith) (by linarith) (by linarith) (hper' f1) h
  obtain ⟨-, -, e2⟩ := euler_cyclicPart (g := g) (a := b - ε - 2 * Real.pi)
    (c := b + ε - 2 * Real.pi) (b := b + 2 * ε - 2 * Real.pi) (d := b) (by linarith) (by linarith)
    (by linarith) (hper' f2) g2
  -- the cut of the surface
  have hcov : (univ : Set S) ⊆
      arcPart g (b + ε - 2 * Real.pi) b ∪ arcPart g (b - ε) (b + 2 * ε) := fun s _ => by
    obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos (-arg (g s))
      (b + ε - 2 * Real.pi)
    have hs : g s * exp ((-arg (g s) + n • (2 * Real.pi) : ℝ) * I) = 1 := by
      have h2 := norm_mul_exp_arg_mul_I (g s)
      rw [h1, ofReal_one, one_mul] at h2
      nth_rw 1 [← h2]
      rw [← exp_add, exp_eq_one_iff]
      exact ⟨n, by push_cast [zsmul_eq_mul]; ring⟩
    rcases lt_or_ge (-arg (g s) + n • (2 * Real.pi)) b with h | h
    · exact Or.inl ⟨(s, _), ⟨⟨hn.1, h⟩, hs⟩, rfl⟩
    · exact Or.inr ⟨(s, _), ⟨⟨by linarith, by linarith [hn.2]⟩, hs⟩, rfl⟩
  have hcut : arcPart g (b + ε - 2 * Real.pi) b ∩ arcPart g (b - ε) (b + 2 * ε) =
      arcPart g (b - ε) b ∪ arcPart g (b + ε) (b + 2 * ε) := by
    ext s
    constructor
    · rintro ⟨⟨⟨s, t⟩, ⟨ht, hs⟩, rfl⟩, ⟨⟨s', u⟩, ⟨hu, hs'⟩, rfl : s' = s⟩⟩
      have ht1 : b + ε - 2 * Real.pi < t ∧ t < b := ht
      have hu1 : b - ε < u ∧ u < b + 2 * ε := hu
      rcases eq_or_eq_add hs' hs (by linarith) (by linarith) with h | h
      · exact Or.inl ⟨(s', u), ⟨⟨hu1.1, by linarith⟩, hs'⟩, rfl⟩
      · exact Or.inr ⟨(s', u), ⟨⟨by linarith, hu1.2⟩, hs'⟩, rfl⟩
    · rintro (⟨⟨s, t⟩, ⟨ht, hs⟩, rfl⟩ | ⟨⟨s, t⟩, ⟨ht, hs⟩, rfl⟩)
      · exact ⟨⟨(s, t), ⟨⟨by linarith [ht.1], ht.2⟩, hs⟩, rfl⟩,
          ⟨(s, t), ⟨⟨ht.1, by linarith [ht.2]⟩, hs⟩, rfl⟩⟩
      · refine ⟨⟨(s, t - 2 * Real.pi), ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩, rfl⟩,
          ⟨(s, t), ⟨⟨by linarith [ht.1], ht.2⟩, hs⟩, rfl⟩⟩
        push_cast
        rw [sub_mul, exp_sub, exp_two_pi_mul_I, div_one]
        exact hs
  have hd : Disjoint (arcPart g (b - ε) b) (arcPart g (b + ε) (b + 2 * ε)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨s, t⟩, ⟨ht, hs⟩, rfl⟩ ⟨⟨s', u⟩, ⟨hu, hs'⟩, rfl : s' = s⟩
    have ht1 : b - ε < t ∧ t < b := ht
    have hu1 : b + ε < u ∧ u < b + 2 * ε := hu
    rcases eq_or_eq_add hs' hs (by linarith) (by linarith) with h | h <;> linarith
  obtain ⟨f3, e3⟩ := euler_disjoint (isOpen_arcPart hg h1 _ _) (isOpen_arcPart hg h1 _ _) hd
    subset_rfl subset_rfl (harc' (by linarith) f1) (harc' (by linarith) f2)
  obtain ⟨-, -, e4⟩ := euler_parts (isOpen_arcPart hg h1 _ _) (isOpen_arcPart hg h1 _ _) hcov
    (by rw [univ_inter, hcut]; exact f3) (hS.of_homeomorph (Homeomorph.Set.univ S).symm)
  rw [univ_inter, univ_inter, univ_inter, hcut, e3, harc (by linarith), harc (by linarith),
    harc (by linarith), harc (by linarith), eulerCharacteristic_eq_of_homeomorph
      (Homeomorph.Set.univ S)] at e4
  rw [hper] at e1 e2
  rw [hper] at e2
  exact ⟨g1, by linarith⟩

/-- **More sheets.** -/
private theorem euler_sheets [T2Space S] [CompactSpace S] (hg : Continuous g) (h1 : ∀ s, ‖g s‖ = 1)
    (hS : IsFiniteType S) {ρ : ℝ} (hρ : 0 < ρ) (j : ℕ)
    (hf : ∀ c d, b - ρ ≤ c → c < d → d ≤ b + ρ → IsFiniteType (cyclicPart g c d)) (hac : a < c)
    (hc : b = c + 2 * Real.pi * j) (h : IsFiniteType (cyclicPart g a b)) :
    eulerCharacteristic (cyclicPart g a b) =
      eulerCharacteristic (cyclicPart g a c) + j * eulerCharacteristic S := by
  induction j generalizing b with
  | zero =>
    obtain rfl : b = c := by simpa using hc
    simp
  | succ j ih =>
    push_cast at hc
    have hj : 0 ≤ 2 * Real.pi * j := by positivity
    obtain ⟨h2, h3⟩ := euler_sheet hg h1 hS hρ hf (by linarith) h
    rw [h3, ih (fun c d hc hcd hd => ?_) (by linarith) h2]
    · push_cast
      ring
    · have := (hf (c + 2 * Real.pi) (d + 2 * Real.pi) (by linarith) (by linarith)
        (by linarith)).of_homeomorph (nonempty_homeomorph_cyclicPart g _ _).some
      rwa [add_sub_cancel_right, add_sub_cancel_right] at this

/-- Short parts at regular heights have finite type. -/
private theorem exists_isFiniteType_cyclicPart [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ s, ‖g s‖ = 1)
    (hr : ∀ s, g s * exp (b * I) = 1 → mfderiv (𝓡 2) 𝓘(ℝ, ℂ) g s ≠ 0) :
    ∃ ρ > 0, ∀ c d, b - ρ ≤ c → c < d → d ≤ b + ρ → IsFiniteType (cyclicPart g c d) := by
  have hE : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun s => g s * exp (b * I) :=
    (contDiff_id.mul contDiff_const : ContDiff ℝ ∞ fun z : ℂ => z * exp (b * I)).contMDiff.comp hg
  obtain ⟨L, _, _, _, _, _, J, ρ, hρ, hρ1, hJ, hi, -, hEJ, hx⟩ := exists_fibreTube (n := 1) hE
    (fun s => by rw [norm_mul, h1, norm_exp_ofReal_mul_I, one_mul]) fun s hs h0 => hr s hs (by
      have h2 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) (fun s => g s * exp (b * I)) s 0 :=
        (hE.mdifferentiableAt (by simp)).hasMFDerivAt.congr_mfderiv h0
      have h3 := ((((hasFDerivAt_id (𝕜 := ℝ) (g s * exp (b * I))).mul_const
        (exp (-(b * I))))).hasMFDerivAt.comp s h2).congr_of_eventuallyEq
          (f₁ := g) (.of_forall fun s => by
            simp [mul_assoc, ← exp_add])
      rw [h3.mfderiv]
      exact ContinuousLinearMap.comp_zero _)
  refine ⟨ρ / 2, by linarith, fun c d hc hcd hd => ?_⟩
  let Ψ : L × ℝ → S × ℝ := fun p => (J (p.1, b - p.2), p.2)
  have hΨ : Continuous Ψ :=
    (hJ.continuous.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))).prodMk
      continuous_snd
  have hmem : ∀ {t}, t ∈ Icc c d → b - t ∈ Ioo (-ρ) ρ := fun ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨e⟩ := nonempty_homeomorph_image (f := Ψ) (K := univ ×ˢ Icc c d) (B := univ ×ˢ Ioo c d)
    (isCompact_univ.prod isCompact_Icc) hΨ.continuousOn (fun p hp q hq h => by
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h
      exact Prod.ext (Prod.ext_iff.1 (hi ⟨mem_univ _, hmem hp.2⟩ ⟨mem_univ _, hmem hq.2⟩ h2)).1 h3)
    (prod_mono_right Ioo_subset_Icc_self)
  have him : Ψ '' (univ ×ˢ Ioo c d) = cyclicPart g c d := by
    ext ⟨s, u⟩
    constructor
    · rintro ⟨⟨l, t⟩, ⟨-, ht⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      refine ⟨ht, ?_⟩
      have h2 := hEJ l _ (hmem (Ioo_subset_Icc_self ht))
      rw [ofReal_sub, sub_mul, exp_sub, eq_div_iff (exp_ne_zero _), mul_right_comm] at h2
      exact mul_right_cancel₀ (exp_ne_zero _) (h2.trans (one_mul _).symm)
    · rintro ⟨hu, hs⟩
      have hu' : b - u ∈ Ioo (-ρ) ρ := hmem (Ioo_subset_Icc_self hu)
      have h2 : g s * exp (b * I) = exp ((b - u : ℝ) * I) := by
        rw [ofReal_sub, sub_mul, exp_sub, eq_div_iff (exp_ne_zero _), mul_right_comm]
        exact (congrArg (· * _) hs).trans (one_mul _)
      have h3 : arg (g s * exp (b * I)) = b - u := by
        rw [h2, arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos]
        exact ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
      obtain ⟨l, hl⟩ := hx s (by rw [h3]; exact abs_lt.2 hu')
      exact ⟨(l, u), ⟨mem_univ _, hu⟩, Prod.ext (by rw [← hl, h3]) rfl⟩
  obtain ⟨n, hn⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 1) L
  have : ContractibleSpace (Ioo c d) :=
    (convex_Ioo c d).contractibleSpace (nonempty_Ioo.2 hcd)
  exact ⟨n, (((hn.prod_of_contractibleSpace (Y := Ioo c d)).1.of_homeomorph
    (((Homeomorph.Set.univ L).symm.prodCongr (Homeomorph.refl _)).trans
      (Homeomorph.Set.prod _ _).symm)).of_homeomorph e).of_homeomorph (Homeomorph.setCongr him)⟩

end Cyclic

namespace IsCollar

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {S : Type} [TopologicalSpace S] [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {F G G' : N → ℂ} {c : S × ℝ → N} {ρ : ℝ} {g b : S → ℂ} {μ μ' : ℝ → ℝ}

/-- A fibre which crosses a part of the collar. -/
private theorem nonempty_homeomorph_part [T2Space S] (hc : IsCollar F c ρ) (hμ : Continuous μ)
    (hμ1 : StrictMono μ) (hGc : ∀ s, ∀ t ∈ Ioo (-ρ) ρ, G (c (s, t)) = g s * exp (μ t * I))
    {p q : ℝ} (hp : -ρ < p) (hq : q < ρ) (hpq : p < q) :
    Nonempty (cyclicPart g (μ p) (μ q) ≃ₜ ↥({x | G x = 1} ∩ c '' univ ×ˢ Ioo p q)) := by
  have hI : ∀ {t}, t ∈ Icc p q → t ∈ Ioo (-ρ) ρ := fun h => ⟨hp.trans_le h.1, h.2.trans_lt hq⟩
  have hK : IsCompact ((univ : Set S) ×ˢ Icc p q) := isCompact_univ.prod isCompact_Icc
  let B : Set (S × ℝ) := {z | z.2 ∈ Ioo p q ∧ G (c z) = 1}
  have hB : B ⊆ univ ×ˢ Icc p q := fun z hz => ⟨mem_univ _, Ioo_subset_Icc_self hz.1⟩
  obtain ⟨e⟩ := nonempty_homeomorph_image hK hc.contMDiff.continuous.continuousOn
    (hc.injOn.mono (prod_mono_right fun _ => hI)) hB
  obtain ⟨e'⟩ := nonempty_homeomorph_image (f := Prod.map id μ) hK
    (continuous_id.prodMap hμ).continuousOn (injective_id.prodMap hμ1.injective).injOn hB
  refine ⟨((Homeomorph.setCongr ?_).trans e'.symm).trans (e.trans (Homeomorph.setCongr ?_))⟩
  · ext ⟨s, u⟩
    constructor
    · rintro ⟨hu, hs⟩
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Ioo hpq.le hμ.continuousOn hu
      exact ⟨(s, t), ⟨ht, (hGc s t (hI (Ioo_subset_Icc_self ht))).trans hs⟩, rfl⟩
    · rintro ⟨⟨s', t⟩, ⟨ht, hs⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      exact ⟨⟨hμ1 ht.1, hμ1 ht.2⟩, (hGc s' t (hI (Ioo_subset_Icc_self ht))).symm.trans hs⟩
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz.2, z, ⟨mem_univ _, hz.1⟩, rfl⟩
    · rintro ⟨hx, z, hz, rfl⟩
      exact ⟨z, ⟨hz.2, hx⟩, rfl⟩

/-- A strictly increasing angle leaves the multiples of `2 π`. -/
private theorem exists_exp_ne_one (hμ : ContDiff ℝ ∞ μ) (hpos : ∀ t, 0 < deriv μ t) {p q : ℝ}
    (hpq : p < q) : ∃ t ∈ Ioo p q, exp (μ t * I) ≠ 1 := by
  by_contra! h
  obtain ⟨t, ht⟩ := nonempty_Ioo.2 hpq
  have h1 := (((hμ.differentiable (by simp)) t).hasDerivAt.ofReal_comp.mul_const I).cexp
  have h2 := h1.unique ((hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Ioo.mem_nhds ht) h))
  rw [h t ht, one_mul] at h2
  simp [(hpos t).ne'] at h2

variable [T2Space S] [IsManifold (𝓡 2) ∞ S] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- **The complexity with more sheets.**  Along a collar, a map whose angle turns `j` times less
has `j` sheets less in its fibre. -/
theorem complexity_eq_sub (hc : IsCollar F c ρ) (hg : IsCrossing g b) (hG : IsCircleMap G)
    (hG' : IsCircleMap G')
    (h : ∀ x, G x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) G x ≠ 0)
    (h' : ∀ x, G' x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) G' x ≠ 0)
    (hμ : ContDiff ℝ ∞ μ) (hμ' : ContDiff ℝ ∞ μ') (hpos : ∀ t, 0 < deriv μ t)
    (hpos' : ∀ t, 0 < deriv μ' t) {j : ℕ} (hlow : ∀ t ≤ -(ρ / 2), μ' t = μ t)
    (hhigh : ∀ t ≥ ρ / 2, μ' t = μ t - 2 * Real.pi * j)
    (hGc : ∀ s, ∀ t ∈ Ioo (-ρ) ρ, G (c (s, t)) = g s * exp (μ t * I))
    (hGc' : ∀ s, ∀ t ∈ Ioo (-ρ) ρ, G' (c (s, t)) = g s * exp (μ' t * I))
    (hGG' : ∀ x, ρ / 2 ≤ |arg (F x)| → G' x = G x) :
    complexity G = complexity G' - j * eulerCharacteristic S := by
  have hρ0 := hc.pos
  have hm : StrictMono μ := strictMono_of_deriv_pos hpos
  have hm' : StrictMono μ' := strictMono_of_deriv_pos hpos'
  have hfin : ∀ {t}, exp (μ t * I) ≠ 1 → ∃ r > 0, ∀ p q, μ t - r ≤ p → p < q → q ≤ μ t + r →
      IsFiniteType (cyclicPart g p q) := fun ht =>
    exists_isFiniteType_cyclicPart hg.contMDiff hg.norm_eq_one fun s hs =>
      hg.mfderiv_ne_zero s fun h1 => ht (by rwa [h1, one_mul] at hs)
  have hfib : ∀ {E : N → ℂ}, IsCircleMap E → (∀ x, E x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x ≠ 0) →
      IsFiniteType {x | E x = 1} := fun hE hr => by
    obtain ⟨L, _, _, _, _, _, J, r, hr, -, h1, h2, h3, h4, h5⟩ :=
      exists_fibreTube hE.contMDiff hE.norm_eq_one hr
    exact IsFiniteType.of_homeomorph (exists_isHomologyFinite_of_compactSpace (𝓡 2) L)
      (IsCollar.nonempty_homeomorph ⟨hr, h1, h2, h3, h4, h5⟩).some
  -- two regular heights and short parts next to them
  obtain ⟨t₁, ht₁, hr₁⟩ := exists_exp_ne_one hμ hpos (show -ρ < -(ρ / 2) by linarith)
  obtain ⟨t₂, ht₂, hr₂⟩ := exists_exp_ne_one hμ hpos (show ρ / 2 < ρ by linarith)
  obtain ⟨r₁, hr₁0, f₁⟩ := hfin hr₁
  obtain ⟨r₂, hr₂0, f₂⟩ := hfin hr₂
  obtain ⟨s₁, ⟨hs₁, hs₁'⟩, hμ₁⟩ := ((eventually_mem_set.2 (Ioo_mem_nhdsGT ht₁.2)).and
    ((hμ.continuous.continuousAt.eventually_lt_const (lt_add_of_pos_right _ hr₁0)).filter_mono
      nhdsWithin_le_nhds)).exists
  obtain ⟨s₂, ⟨hs₂', hs₂⟩, hμ₂⟩ := ((eventually_mem_set.2 (Ioo_mem_nhdsLT ht₂.1)).and
    ((hμ.continuous.continuousAt.eventually_const_lt (sub_lt_self _ hr₂0)).filter_mono
      nhdsWithin_le_nhds)).exists
  have ht₁₂ : t₁ < t₂ := by linarith
  -- the two open sets
  have ho : ∀ {p q}, -ρ < p → q < ρ → IsOpen (c '' univ ×ˢ Ioo p q) := fun hp hq =>
    isOpen_iff_mem_nhds.2 (by
      rintro _ ⟨z, hz, rfl⟩
      rw [← (hc.isLocalDiffeomorphAt z.1 z.2 ⟨hp.trans hz.2.1, hz.2.2.trans hq⟩).map_nhds_eq']
      exact image_mem_map ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz))
  set U := c '' univ ×ˢ Ioo t₁ t₂ with hU
  set V := (c '' univ ×ˢ Icc s₁ s₂)ᶜ with hV
  have hVo : IsOpen V :=
    ((isCompact_univ.prod isCompact_Icc).image hc.contMDiff.continuous).isClosed.isOpen_compl
  have hUV : ∀ x, x ∈ U ∪ V := fun x => by
    by_cases hx : x ∈ V
    · exact Or.inr hx
    · exact Or.inl (image_mono (prod_mono_right (Icc_subset_Ioo hs₁ hs₂)) (not_not.1 hx))
  have hi : ∀ {z w : S × ℝ}, z.2 ∈ Ioo t₁ t₂ → w.2 ∈ Ioo t₁ t₂ → c z = c w → z.2 = w.2 :=
    fun hz hw hzw => congrArg Prod.snd (hc.injOn ⟨mem_univ _, ht₁.1.trans hz.1, hz.2.trans ht₂.2⟩
      ⟨mem_univ _, ht₁.1.trans hw.1, hw.2.trans ht₂.2⟩ hzw)
  have hcut : U ∩ V = c '' univ ×ˢ Ioo t₁ s₁ ∪ c '' univ ×ˢ Ioo s₂ t₂ := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hx⟩
      rcases lt_or_ge z.2 s₁ with h1 | h1
      · exact Or.inl ⟨z, ⟨mem_univ _, hz.2.1, h1⟩, rfl⟩
      · exact Or.inr ⟨z, ⟨mem_univ _, not_le.1 fun h2 => hx ⟨z, ⟨mem_univ _, h1, h2⟩, rfl⟩,
          hz.2.2⟩, rfl⟩
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · have h1 : z.2 ∈ Ioo t₁ t₂ := ⟨hz.2.1, hz.2.2.trans (by linarith)⟩
        exact ⟨⟨z, ⟨mem_univ _, h1⟩, rfl⟩, fun ⟨w, hw, hwz⟩ => (hw.2.1.trans_eq
          (hi (Icc_subset_Ioo hs₁ hs₂ hw.2) h1 hwz)).not_gt hz.2.2⟩
      · have h1 : z.2 ∈ Ioo t₁ t₂ := ⟨hz.2.1.trans' (by linarith), hz.2.2⟩
        exact ⟨⟨z, ⟨mem_univ _, h1⟩, rfl⟩, fun ⟨w, hw, hwz⟩ => ((hi h1 (Icc_subset_Ioo hs₁ hs₂ hw.2)
          hwz.symm).trans_le hw.2.2).not_gt hz.2.1⟩
  have hd : Disjoint (c '' univ ×ˢ Ioo t₁ s₁) (c '' univ ×ˢ Ioo s₂ t₂) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    have h1 := hi ⟨hw.2.1.trans' (by linarith), hw.2.2⟩ ⟨hz.2.1, hz.2.2.trans (by linarith)⟩ hwz
    linarith [hz.2.2, hw.2.1]
  have hGV : {x | G' x = 1} ∩ V = {x | G x = 1} ∩ V := by
    ext x
    refine and_congr_left fun hx => ?_
    have h1 : ρ / 2 ≤ |arg (F x)| := by
      by_contra! h2
      obtain ⟨s, hs⟩ := hc.exists_eq x (by linarith)
      rw [abs_lt] at h2
      exact hx ⟨(s, arg (F x)), ⟨mem_univ _, by linarith, by linarith⟩, hs⟩
    simp [hGG' x h1]
  -- the parts of the fibres
  obtain ⟨e₁⟩ := nonempty_homeomorph_part hc hμ.continuous hm hGc ht₁.1 (hs₁'.trans (by linarith))
    hs₁
  obtain ⟨e₂⟩ := nonempty_homeomorph_part hc hμ.continuous hm hGc (by linarith) ht₂.2 hs₂
  obtain ⟨e₃⟩ := nonempty_homeomorph_part hc hμ.continuous hm hGc ht₁.1 ht₂.2 ht₁₂
  obtain ⟨e₄⟩ := nonempty_homeomorph_part hc hμ'.continuous hm' hGc' ht₁.1 ht₂.2 ht₁₂
  have hfI : IsFiniteType ↥({x | G x = 1} ∩ (U ∩ V)) := by
    rw [hcut, inter_union_distrib_left]
    exact (euler_disjoint (ho ht₁.1 (hs₁'.trans (by linarith))) (ho (by linarith) ht₂.2) hd
      inter_subset_right inter_subset_right
      ((f₁ _ _ (by linarith) (hm hs₁) hμ₁.le).of_homeomorph e₁)
      ((f₂ _ _ hμ₂.le (hm hs₂) (by linarith)).of_homeomorph e₂)).1
  have hI : {x | G' x = 1} ∩ (U ∩ V) = {x | G x = 1} ∩ (U ∩ V) := by
    rw [inter_comm U, ← inter_assoc, hGV, inter_assoc]
  obtain ⟨g₁, -, k₁⟩ := euler_parts (ho ht₁.1 ht₂.2) hVo (fun x _ => hUV x) hfI (hfib hG h)
  obtain ⟨-, -, k₂⟩ := euler_parts (ho ht₁.1 ht₂.2) hVo (fun x _ => hUV x) (hI ▸ hfI) (hfib hG' h')
  have k₃ := euler_sheets (b := μ t₂) (c := μ' t₂) (a := μ t₁) hg.contMDiff.continuous
    hg.norm_eq_one (exists_isHomologyFinite_of_compactSpace (𝓡 2) S) hr₂0 j f₂
    (by rw [← hlow _ ht₁.2.le]; exact hm' ht₁₂) (by rw [hhigh _ ht₂.1.le]; ring)
    (g₁.of_homeomorph e₃.symm)
  rw [hlow _ ht₁.2.le] at e₄
  rw [hI, hGV] at k₂
  rw [← eulerCharacteristic_eq_of_homeomorph e₃] at k₁
  rw [← eulerCharacteristic_eq_of_homeomorph e₄] at k₂
  rw [complexity, complexity]
  linarith

end IsCollar

end FurtherProofs.PropertyP
