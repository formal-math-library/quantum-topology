/-
Attracting fixed points of discrete groups near collapsing points.
-/
import Canon.Lemmas.Kleinian.Uniformisation.Dynamics
import Canon.Lemmas.Kleinian.Uniformisation.Unique.SphereMaps

/-!
# Attracting fixed points near collapsing points

When the transformations of a discrete group that return a compact set to itself are infinitely
many, a sequence of them collapses to a point of the set.  A term of a sequence that collapses to
`a` with repelling point elsewhere carries a small closed neighbourhood of `a` into its interior,
so it has an attracting fixed point near `a`.

## Main results

* `Kleinian.Uniformisation.CollapsesTo.inv`: the inverses collapse the other way.
* `Kleinian.Uniformisation.exists_collapsesTo_mem_of_infinite`: returns give collapsing points.
* `Kleinian.Uniformisation.exists_attracting_mem`: attracting fixed points are dense among the
  collapsing points.
-/

open Filter Topology Set Hyperbolic
open scoped MatrixGroups

namespace Kleinian.Uniformisation

variable {g : ℕ → SL(2, ℂ)} {a b : OnePoint ℂ} {Γ : Subgroup SL(2, ℂ)}

/-- A transformation undoes its inverse at infinity. -/
theorem moebiusAtInfinity_apply_inv (A : SL(2, ℂ)) (x : OnePoint ℂ) :
    moebiusAtInfinity A (moebiusAtInfinity A⁻¹ x) = x := by
  rw [← moebiusAtInfinity_mul, mul_inv_cancel, moebiusAtInfinity_one]

/-- The inverses of a collapsing sequence collapse the other way. -/
theorem CollapsesTo.inv (h : CollapsesTo g a b) : CollapsesTo (fun n => (g n)⁻¹) b a := by
  intro x hx V hV
  obtain ⟨W', W, hW', hW, hxW', haW, hd⟩ := t2_separation hx
  obtain ⟨V', hV'V, hV'o, hbV'⟩ := mem_nhds_iff.1 hV
  have h1 := h.eventually_forall_mem hV'o.isClosed_compl.isCompact (fun h' => h' hbV')
    (hW.mem_nhds haW)
  show ∀ᶠ q : ℕ × OnePoint ℂ in atTop ×ˢ 𝓝 x, moebiusAtInfinity (g q.1)⁻¹ q.2 ∈ V
  filter_upwards [h1.prod_mk (hW'.mem_nhds hxW')] with q ⟨hq1, hq2⟩
  refine hV'V (by_contra fun hq => ?_)
  have := hq1 _ hq
  rw [moebiusAtInfinity_apply_inv] at this
  exact disjoint_left.1 hd hq2 this

/-- Composed with a fixed transformation a collapsing sequence collapses, with moved repelling
point. -/
theorem CollapsesTo.mul_right (h : CollapsesTo g a b) (A : SL(2, ℂ)) :
    CollapsesTo (fun n => g n * A) a (moebiusAtInfinity A⁻¹ b) := fun x hx => by
  have hne : moebiusAtInfinity A x ≠ b := fun e => hx (by rw [← e, moebiusAtInfinity_inv_apply])
  simp only [moebiusAtInfinity_mul]
  exact (h _ hne).comp (tendsto_id.prodMap ((continuous_moebiusAtInfinity A).tendsto x))

/-- If infinitely many elements of a discrete group return a compact set to itself, a sequence of
them or of their inverses collapses to one of its points. -/
theorem exists_collapsesTo_mem_of_infinite [DiscreteTopology Γ] {K : Set (OnePoint ℂ)}
    (hK : IsCompact K)
    (hinf : {γ : SL(2, ℂ) | γ ∈ Γ ∧ (moebiusAtInfinity γ '' K ∩ K).Nonempty}.Infinite) :
    ∃ (g : ℕ → SL(2, ℂ)) (a b : OnePoint ℂ), (∀ n, g n ∈ Γ) ∧ CollapsesTo g a b ∧ a ∈ K := by
  let e := hinf.natEmbedding
  let g : ℕ → SL(2, ℂ) := fun n => e n
  have hg : ∀ n, g n ∈ Γ := fun n => (e n).2.1
  rcases exists_mem_forall_eq_or_tendsto hg with ⟨γ, -, φ, hφ, hγ⟩ | hco
  · have h01 : g (φ 0) = g (φ 1) := by rw [hγ, hγ]
    exact absurd (e.injective (Subtype.ext h01)) (hφ one_pos).ne
  · obtain ⟨φ, -, a, b, hab, -⟩ := exists_collapsesTo hco
    by_cases hb : b ∈ K
    · exact ⟨_, b, a, fun n => inv_mem (hg (φ n)), hab.inv, hb⟩
    refine ⟨g ∘ φ, a, b, fun n => hg (φ n), hab, by_contra fun ha => ?_⟩
    obtain ⟨n, hn⟩ := (hab.eventually_forall_mem hK hb
      (hK.isClosed.isOpen_compl.mem_nhds ha)).exists
    obtain ⟨_, ⟨x, hx, rfl⟩, hxK⟩ := (e (φ n)).2.2
    exact hn x hx hxK

/-- A nonempty open set of the sphere has a point other than a given one. -/
theorem exists_mem_ne {W : Set (OnePoint ℂ)} (hW : IsOpen W) (hne : W.Nonempty)
    (b : OnePoint ℂ) : ∃ x ∈ W, x ≠ b := by
  obtain ⟨z, hz⟩ := OnePoint.denseRange_coe.exists_mem_open hW hne
  have hinf : Set.Infinite (((↑) : ℂ → OnePoint ℂ) ⁻¹' W) :=
    infinite_of_mem_nhds z ((hW.preimage OnePoint.continuous_coe).mem_nhds hz)
  obtain ⟨x, ⟨y, hy, rfl⟩, hxb⟩ :=
    ((hinf.image OnePoint.coe_injective.injOn).sdiff (Set.finite_singleton b)).nonempty
  exact ⟨_, hy, hxb⟩

/-- A transformation of a discrete group that carries a proper closed set with interior into that
interior has powers that tend to a point of the set off one point. -/
theorem exists_tendsto_pow_of_mapsTo [DiscreteTopology Γ] {γ : SL(2, ℂ)} (hγ : γ ∈ Γ)
    {K : Set (OnePoint ℂ)} (hK : IsClosed K) (hKne : K ≠ univ) (hne : (interior K).Nonempty)
    (hmap : MapsTo (moebiusAtInfinity γ) K (interior K)) :
    ∃ a ∈ K, ∃ b, ∀ x ≠ b,
      Tendsto (fun n : ℕ => moebiusAtInfinity (γ ^ n) x) atTop (𝓝 a) := by
  have hpow : ∀ n, MapsTo (moebiusAtInfinity (γ ^ (n + 1))) K (moebiusAtInfinity γ '' K) := by
    intro n x hx
    induction n generalizing x with
    | zero => exact ⟨x, hx, by rw [zero_add, pow_one]⟩
    | succ n ih =>
      obtain ⟨y, hy, hy'⟩ := ih hx
      exact ⟨_, interior_subset (hmap hy), by rw [pow_succ', moebiusAtInfinity_mul, hy']⟩
  have hne1 : ∀ k, γ ^ (k + 1) ≠ 1 := by
    intro k hk
    have hsub : K ⊆ interior K := fun x hx => by
      obtain ⟨y, hy, hy'⟩ := hpow k hx
      rw [hk, show moebiusAtInfinity (1 : SL(2, ℂ)) x = x by simp [moebiusAtInfinity]] at hy'
      exact hy' ▸ hmap hy
    have hclo : IsClopen K := ⟨hK, subset_interior_iff_isOpen.1 hsub⟩
    rcases isClopen_iff.1 hclo with h | h
    · simp [h] at hne
    · exact hKne h
  have hco : Tendsto (fun n : ℕ => γ ^ n) atTop (cocompact SL(2, ℂ)) := by
    refine (exists_mem_forall_eq_or_tendsto fun n => pow_mem hγ n).resolve_left ?_
    rintro ⟨δ, -, φ, hφ, hδ⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (hφ one_pos)
    refine hne1 k (mul_left_cancel (a := γ ^ φ 0) ?_)
    rw [← pow_add, mul_one, ← add_assoc, ← hk, hδ, hδ]
  -- every collapse of powers has its attracting point inside and its repelling point outside
  have hcol : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ φ : ℕ → ℕ, ∃ a b,
      CollapsesTo (fun n => γ ^ ns (φ n)) a b ∧ a ∈ moebiusAtInfinity γ '' K ∧
      b ∉ interior K ∧ moebiusAtInfinity γ a = a ∧ moebiusAtInfinity γ b = b := by
    intro ns hns
    obtain ⟨φ, hφ, a, b, hab, -⟩ := exists_collapsesTo (hco.comp hns)
    have hev : ∀ᶠ n in atTop, ∀ x ∈ K,
        moebiusAtInfinity (γ ^ ns (φ n)) x ∈ moebiusAtInfinity γ '' K := by
      filter_upwards [(hns.comp hφ.tendsto_atTop).eventually (eventually_ge_atTop 1)] with n hn x hx
      obtain ⟨m, hm⟩ : ∃ m, ns (φ n) = m + 1 := ⟨ns (φ n) - 1, by
        simp only [Function.comp_apply] at hn; omega⟩
      exact hm ▸ hpow m hx
    obtain ⟨x, hxK, hxb⟩ := exists_mem_ne isOpen_interior hne b
    have hγK : IsClosed (moebiusAtInfinity γ '' K) :=
      (hK.isCompact.image (continuous_moebiusAtInfinity γ)).isClosed
    have ha : a ∈ moebiusAtInfinity γ '' K := hγK.mem_of_tendsto (hab.tendsto_apply hxb)
      (hev.mono fun n hn => hn x (interior_subset hxK))
    have hb : b ∉ interior K := by
      intro hb
      obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem K).1 hKne
      have h1 := hab.eventually_forall_mem (isOpen_interior.isClosed_compl.isCompact)
        (fun h => h hb) (isOpen_interior.mem_nhds (hmap.image_subset ha))
      obtain ⟨n, hn1, hn2⟩ := (h1.and hev).exists
      refine hy ?_
      rw [← moebiusAtInfinity_apply_inv (γ ^ ns (φ n)) y]
      by_cases hz : moebiusAtInfinity (γ ^ ns (φ n))⁻¹ y ∈ interior K
      · exact interior_subset (hmap.image_subset (hn2 _ (interior_subset hz)))
      · exact interior_subset (hn1 _ hz)
    have fixed : ∀ (A : SL(2, ℂ)) (u : ℕ → SL(2, ℂ)) (p q : OnePoint ℂ), CollapsesTo u p q →
        (∀ n, A * u n = u n * A) → moebiusAtInfinity A p = p := by
      intro A u p q hpq hcomm
      obtain ⟨z₀, -, hz₀⟩ := exists_mem_ne isOpen_univ univ_nonempty q
      obtain ⟨z, hz, hz'⟩ := exists_mem_ne (isOpen_compl_singleton (x := q)) ⟨z₀, hz₀⟩
        (moebiusAtInfinity A⁻¹ q)
      have hAz : moebiusAtInfinity A z ≠ q := fun e => hz' (by
        rw [← e, moebiusAtInfinity_inv_apply])
      refine tendsto_nhds_unique (((continuous_moebiusAtInfinity A).tendsto p).comp
        (hpq.tendsto_apply hz)) ((hpq.tendsto_apply hAz).congr fun n => ?_)
      rw [Function.comp_apply, ← moebiusAtInfinity_mul, ← moebiusAtInfinity_mul, hcomm]
    refine ⟨φ, a, b, hab, ha, hb, fixed γ _ a b hab fun n => ?_,
      fixed γ _ b a hab.inv fun n => ?_⟩
    · exact (Commute.self_pow γ _).eq
    · exact (Commute.self_pow γ _).inv_right.eq
  obtain ⟨φ₀, a, b, hab, ha, hb, hγa, hγb⟩ := hcol id tendsto_id
  refine ⟨a, interior_subset (hmap.image_subset ha), b, fun x hx => ?_⟩
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, a', b', hab', ha', hb', hγa', hγb'⟩ := hcol ns hns
  have hfix : ∀ p, moebiusAtInfinity γ p = p → ∀ n : ℕ, moebiusAtInfinity (γ ^ n) p = p := by
    intro p hp n
    induction n with
    | zero => simp [moebiusAtInfinity]
    | succ n ih => rw [pow_succ, moebiusAtInfinity_mul, hp, ih]
  -- fixed points are attracting or repelling
  have haa : a = a' := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (hfix a hγa _).symm)
      (hab'.tendsto_apply fun e => hb' ?_)
    exact e ▸ hmap.image_subset ha
  have hbb : b' = b := by
    by_contra hne'
    have := tendsto_nhds_unique (tendsto_const_nhds.congr fun n => (hfix b' hγb' _).symm)
      (hab.tendsto_apply hne')
    exact hb' (this ▸ hmap.image_subset ha)
  exact ⟨φ, haa ▸ hab'.tendsto_apply (hbb.symm ▸ hx)⟩

/-- An element with an attracting fixed point near the attracting point of a sequence of the
group whose repelling point is elsewhere. -/
theorem CollapsesTo.exists_attracting [DiscreteTopology Γ] (h : CollapsesTo g a b)
    (hg : ∀ n, g n ∈ Γ) (hne : a ≠ b) {O : Set (OnePoint ℂ)} (hO : O ∈ 𝓝 a) :
    ∃ γ ∈ Γ, ∃ a' ∈ O, ∃ b', ∀ x ≠ b',
      Tendsto (fun n : ℕ => moebiusAtInfinity (γ ^ n) x) atTop (𝓝 a') := by
  obtain ⟨K, hKa, hKc, hKO⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem hO (isOpen_compl_singleton.mem_nhds hne))
  have hbK : b ∉ K := fun hb => (hKO hb).2 rfl
  obtain ⟨n, hn⟩ := (h.eventually_forall_mem hKc.isCompact hbK
    (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hKa))).exists
  obtain ⟨a', ha', b', hab'⟩ := exists_tendsto_pow_of_mapsTo (hg n) hKc
    (fun e => hbK (e ▸ mem_univ b)) ⟨a, mem_interior_iff_mem_nhds.2 hKa⟩ hn
  exact ⟨g n, hg n, a', (hKO ha').1, b', hab'⟩

/-- **Attracting fixed points are dense among collapsing points**: if each open set meeting `S`
contains the attracting point of a collapsing sequence of a discrete group, it contains an
attracting fixed point of the group, provided `S` has two points. -/
theorem exists_attracting_mem [DiscreteTopology Γ] {S : Set (OnePoint ℂ)} (hS : S.Nontrivial)
    (hcol : ∀ O, IsOpen O → (O ∩ S).Nonempty →
      ∃ (g : ℕ → SL(2, ℂ)) (a b : OnePoint ℂ), (∀ n, g n ∈ Γ) ∧ CollapsesTo g a b ∧ a ∈ O)
    {O : Set (OnePoint ℂ)} (hO : IsOpen O) (hOS : (O ∩ S).Nonempty) :
    ∃ γ ∈ Γ, ∃ a ∈ O, ∃ b, ∀ x ≠ b,
      Tendsto (fun n : ℕ => moebiusAtInfinity (γ ^ n) x) atTop (𝓝 a) := by
  obtain ⟨g, a, b, hg, hab, ha⟩ := hcol O hO hOS
  by_cases hfix : ∀ δ ∈ Γ, moebiusAtInfinity δ a = a
  · obtain ⟨p, hp, hpa⟩ := hS.exists_ne a
    obtain ⟨V, W, hV, hW, hpV, haW, hVW⟩ := t2_separation hpa
    obtain ⟨g₂, a₂, b₂, hg₂, hab₂, ha₂⟩ := hcol V hV ⟨p, hpV, hp⟩
    have hne : a₂ ≠ a := fun e => disjoint_left.1 hVW (e ▸ ha₂) haW
    have hb₂ : a = b₂ := by
      by_contra h
      exact hne (tendsto_nhds_unique (hab₂.tendsto_apply h)
        (tendsto_const_nhds.congr fun n => (hfix _ (hg₂ n)).symm))
    subst hb₂
    exact hab₂.inv.exists_attracting (fun n => inv_mem (hg₂ n)) hne.symm (hO.mem_nhds ha)
  · push Not at hfix
    obtain ⟨δ, hδ, hδa⟩ := hfix
    by_cases hne : a = b
    · subst hne
      refine (hab.mul_right δ).exists_attracting (fun n => mul_mem (hg n) hδ) (fun e => hδa ?_)
        (hO.mem_nhds ha)
      conv_lhs => rw [e, moebiusAtInfinity_apply_inv]
    · exact hab.exists_attracting hg hne (hO.mem_nhds ha)

end Kleinian.Uniformisation
