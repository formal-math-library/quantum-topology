/-
The hypotheses of gluing from the absence of free abelian subgroups of rank two.
-/
import Canon.Lemmas.GroupTheory.TreeCycle
import Canon.Lemmas.Kleinian.Gluing.DenseAttracting
import Canon.Lemmas.Kleinian.Uniformisation.JordanSphere

/-!
# Gluing data without closed chains and interval bundles

The groups of gluing data act on a common tree through a group `W`, each as the group of a vertex,
the discs at a vertex being its edges and the pairing maps being realised by the crossings of the
edges.  A loxodromic element of a disc stabiliser has a core, a generator of the cyclic group of
the elements that share powers with it.  Linked elements have conjugate cores, so a closed chain
gives a free abelian subgroup of rank two of `W` with a loxodromic element in it.  The boundary of
each disc is in the closure of the attracting points of its stabiliser, so if every stabiliser
has infinite index in its group, no stabiliser is commensurable into another.

## Main results

* `Kleinian.Gluing.GluingData.IsTreeModel`: the data realised in a group acting on a tree.
* `Kleinian.Gluing.GluingData.IsTreeModel.isAtoroidal`: the hypotheses of gluing.
-/

open Set Hyperbolic Filter Topology

noncomputable section

namespace Kleinian.Gluing

/-- A root of a loxodromic element is loxodromic. -/
theorem IsLoxodromic.of_zpow {y : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hy : y ∈ orientationPreserving) {n : ℤ} (h : IsLoxodromic (y ^ n)) : IsLoxodromic y := by
  obtain ⟨P, u, hu, hP⟩ := h.exists_eq_dilationHom
  have hc : Commute y (dilationHom (moebius P) (Multiplicative.ofAdd u)) :=
    hP ▸ Commute.self_zpow y n
  obtain ⟨v, rfl⟩ := exists_eq_dilationHom_of_commute P hu hy hc
  rw [dilationHom_zpow] at hP
  have hre : ((n : ℂ) * v).re = u.re := re_eq_of_dilationHom_eq hP
  rcases lt_trichotomy v.re 0 with hv | hv | hv
  · have := (isLoxodromic_dilationHom P (u := -v) (by simpa using hv)).inv
    rwa [← map_inv, ← ofAdd_neg, neg_neg] at this
  · simp [hv] at hre; linarith
  · exact isLoxodromic_dilationHom P hv

/-- Two disjoint connected open sets with one Jordan curve as boundary cover its complement. -/
theorem union_eq_compl_of_frontier_eq {J U V : Set (OnePoint ℂ)}
    (hJ : Surface.IsSimpleClosedCurve J) (hUo : IsOpen U) (hUc : IsConnected U) (hVo : IsOpen V)
    (hVc : IsConnected V) (hUV : Disjoint U V) (hfU : frontier U = J) (hfV : frontier V = J) :
    U ∪ V = Jᶜ := by
  obtain ⟨A, B, hA, hB, hAs, hBs, hAB, hcov, hfA, hfB⟩ := Uniformisation.exists_jordan_pair hJ
  have key : ∀ W : Set (OnePoint ℂ), IsOpen W → IsConnected W → frontier W = J →
      W = A ∨ W = B := by
    intro W hWo hWc hfW
    have hd : Disjoint W J := hfW ▸ (disjoint_frontier_iff_isOpen.2 hWo).symm
    have hsub : W ⊆ A ∪ B := hcov ▸ hd.subset_compl_right
    rcases isPreconnected_iff_subset_of_disjoint.1 hWc.isPreconnected A B hA hB hsub
      (by rw [hAB.inter_eq, inter_empty]) with h | h
    · refine .inl (h.antisymm (Uniformisation.subset_of_isPreconnected hWo
        hAs.isPathConnected.isConnected.isPreconnected
        (hWc.nonempty.mono fun x hx => ⟨h hx, hx⟩) ?_))
      exact hfW ▸ subset_compl_iff_disjoint_right.1 (hcov ▸ subset_union_left)
    · refine .inr (h.antisymm (Uniformisation.subset_of_isPreconnected hWo
        hBs.isPathConnected.isConnected.isPreconnected
        (hWc.nonempty.mono fun x hx => ⟨h hx, hx⟩) ?_))
      exact hfW ▸ subset_compl_iff_disjoint_right.1 (hcov ▸ subset_union_right)
  have hne : U ≠ V := fun h => hUc.nonempty.ne_empty (disjoint_self.1 (h ▸ hUV))
  rcases key U hUo hUc hfU with rfl | rfl <;> rcases key V hVo hVc hfV with rfl | rfl
  · exact absurd rfl hne
  · exact hcov
  · rwa [union_comm]
  · exact absurd rfl hne

namespace GluingData

variable {I J W V : Type*} [Group W] [MulAction W V] {𝒢 : GluingData I J}

/-- Powers are carried to powers. -/
theorem Carries.zpow {j : J} {h h' : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hc : 𝒢.Carries j h h') (hh : h ∈ setStabiliser (𝒢.U j)) (n : ℤ) :
    𝒢.Carries j (h ^ n) (h' ^ n) := by
  induction n with
  | zero => intro x _; simp [sphereMap_one]
  | succ n ih =>
    intro x hx
    rw [zpow_add_one, zpow_add_one, sphereMap_mul, sphereMap_mul,
      ih _ ((mem_setStabiliser.1 hh).subset (mem_image_of_mem _ hx)), hc x hx]
  | pred n ih =>
    intro x hx
    have hx' := (mem_setStabiliser.1 (inv_mem hh)).subset (mem_image_of_mem _ hx)
    have h1 := hc _ hx'
    rw [sphereMap_apply_inv] at h1
    rw [zpow_sub_one, zpow_sub_one, sphereMap_mul, sphereMap_mul, ih _ hx', h1,
      sphereMap_inv_apply]

/-- Gluing data realised in a group `W` that acts on a tree: the groups fix vertices, the discs of
a group are edges at its vertex, distinct translates of discs being distinct edges, the crossing
`t j` of the edge of a disc conjugates the stabilisers as the map of the disc does, and `N` is a
subgroup of finite index that meets each group without torsion and without reversing elements. -/
structure IsTreeModel (𝒢 : GluingData I J) (T : SimpleGraph V) (ι : ∀ i, 𝒢.G i →* W) (t : J → W)
    (v : I → V) (N : Subgroup W) : Prop where
  /-- It is a tree. -/
  isTree : T.IsTree
  /-- The group preserves it. -/
  adj_smul : ∀ (g : W) {a b : V}, T.Adj a b → T.Adj (g • a) (g • b)
  /-- The groups are embedded. -/
  injective : ∀ i, Function.Injective (ι i)
  /-- Each group fixes its vertex. -/
  smul_vertex : ∀ i (g : 𝒢.G i), ι i g • v i = v i
  /-- Crossings of paired discs are inverse. -/
  t_τ : ∀ j, t (𝒢.τ j) = (t j)⁻¹
  /-- Crossing conjugates the stabilisers as the map does. -/
  t_conj : ∀ j (h : 𝒢.G (𝒢.piece j)) (h' : 𝒢.G (𝒢.piece (𝒢.τ j))),
    (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ 𝒢.stab j →
    (h' : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ 𝒢.stab (𝒢.τ j) → 𝒢.Carries j h h' →
      t j * ι (𝒢.piece j) h * (t j)⁻¹ = ι (𝒢.piece (𝒢.τ j)) h'
  /-- A disc is an edge at the vertex of its group. -/
  adj : ∀ j, T.Adj (v (𝒢.piece j)) ((t j)⁻¹ • v (𝒢.piece (𝒢.τ j)))
  /-- Translates of discs that give one edge are equal. -/
  image_eq : ∀ j k (g : 𝒢.G (𝒢.piece j)), 𝒢.piece k = 𝒢.piece j →
    ι (𝒢.piece j) g • (t k)⁻¹ • v (𝒢.piece (𝒢.τ k)) = (t j)⁻¹ • v (𝒢.piece (𝒢.τ j)) →
      sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' 𝒢.U k = 𝒢.U j
  /-- The subgroup is normal. -/
  normal : N.Normal
  /-- The subgroup has finite index. -/
  finiteIndex : N.FiniteIndex
  /-- It meets the groups in torsion-free groups of orientation-preserving isometries. -/
  good : ∀ i (g : 𝒢.G i), ι i g ∈ N →
    (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ orientationPreserving ∧ (IsOfFinOrder g → g = 1)

/-- The core of an element of a disc stabiliser: a loxodromic element of the stabiliser in the
subgroup `N` with a common power, of which every such element with a common power is a power. -/
structure IsCore (ι : ∀ i, 𝒢.G i →* W) (N : Subgroup W) (j : J)
    (e : UpperHalfSpace ≃ᵢ UpperHalfSpace) (s : 𝒢.G (𝒢.piece j)) : Prop where
  /-- It lies in the subgroup. -/
  mem : ι (𝒢.piece j) s ∈ N
  /-- It lies in the stabiliser. -/
  mem_stab : (s : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ 𝒢.stab j
  /-- It is loxodromic. -/
  loxodromic : IsLoxodromic (s : UpperHalfSpace ≃ᵢ UpperHalfSpace)
  /-- It has a common power with the element. -/
  exists_zpow : ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ e ^ a = (s : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ b
  /-- It generates. -/
  maximal : ∀ h : 𝒢.G (𝒢.piece j), ι (𝒢.piece j) h ∈ N →
    (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈ 𝒢.stab j → ∀ p q : ℤ, p ≠ 0 → h ^ p = s ^ q →
      ∃ n : ℤ, h = s ^ n

/-- The embedding of an element does not depend on the name of its group. -/
private theorem map_congr {i i' : I} (h : i = i') (ι : ∀ i, 𝒢.G i →* W) (g : 𝒢.G i)
    (g' : 𝒢.G i') (hg : (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) = g') : ι i g = ι i' g' := by
  subst h
  rw [Subtype.ext hg]

namespace IsTreeModel

variable {T : SimpleGraph V} {ι : ∀ i, 𝒢.G i →* W} {t : J → W} {v : I → V} {N : Subgroup W}

/-- Loxodromic elements of disc stabilisers have cores. -/
theorem exists_isCore (hM : 𝒢.IsTreeModel T ι t v N) (hv : 𝒢.IsValid) {j : J}
    {e : UpperHalfSpace ≃ᵢ UpperHalfSpace} (he : IsLoxodromic e) (hej : e ∈ 𝒢.stab j) :
    ∃ s, IsCore ι N j e s := by
  have := hM.normal
  let Γ := (N.comap (ι (𝒢.piece j))).map (𝒢.G (𝒢.piece j)).subtype ⊓ setStabiliser (𝒢.U j)
  have hΓle : Γ ≤ 𝒢.G (𝒢.piece j) := inf_le_left.trans (Subgroup.map_subtype_le _)
  have hdisc : DiscreteTopology (Γ.comap moebius) :=
    DiscreteTopology.of_subset (hv.discrete (𝒢.piece j)) (Subgroup.comap_mono hΓle)
  have hgood : ∀ g ∈ Γ, g ∈ orientationPreserving ∧ (IsOfFinOrder g → g = 1) := by
    rintro _ ⟨⟨g, hg, rfl⟩, -⟩
    obtain ⟨h1, h2⟩ := hM.good _ g hg
    refine ⟨h1, fun h => ?_⟩
    rw [Subgroup.coe_subtype, Submonoid.isOfFinOrder_coe] at h
    simp [h2 h]
  have hm : (N.index : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hM.finiteIndex.index_ne_zero
  have hr : e ^ (N.index : ℤ) ∈ Γ := by
    refine ⟨⟨⟨e, hej.1⟩ ^ (N.index : ℤ), ?_, by simp⟩,
      (setStabiliser (𝒢.U j)).zpow_mem hej.2 _⟩
    show ι _ _ ∈ N
    rw [map_zpow, zpow_natCast]
    exact N.pow_index_mem _
  obtain ⟨s, hsΓ, hs, hsr, hgen⟩ := (he.zpow hm).exists_generator_commute hdisc hgood hr
  obtain ⟨b, hb⟩ := hgen _ hr (Commute.refl _)
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact he.zpow_ne_one hm (by simpa using hb)
  refine ⟨⟨s, hΓle hsΓ⟩, ?_, ⟨hΓle hsΓ, hsΓ.2⟩, hs, ⟨_, b, hm, hb0, hb⟩,
    fun h hhN hhj p q hp hpq => ?_⟩
  · obtain ⟨g, hg, hgs⟩ := hsΓ.1
    rwa [show (⟨s, hΓle hsΓ⟩ : 𝒢.G (𝒢.piece j)) = g from Subtype.ext hgs.symm]
  · rcases eq_or_ne q 0 with rfl | hq
    · exact ⟨0, by
        rw [zpow_zero] at hpq ⊢
        exact (hM.good _ h hhN).2 (isOfFinOrder_iff_zpow_eq_one.2 ⟨p, hp, hpq⟩)⟩
    · have hpq' : (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ p = s ^ q := by
        have := congrArg Subtype.val hpq
        simpa using this
      have hc : Commute (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) s :=
        hs.commute_of_commute_zpow (hM.good _ h hhN).1 hq (hpq' ▸ Commute.self_zpow _ _)
      obtain ⟨n, hn⟩ := hgen _ ⟨⟨h, hhN, rfl⟩, hhj.2⟩ (hb ▸ hc.zpow_right b)
      exact ⟨n, Subtype.ext (by simpa using hn)⟩

/-- A power of which the element is itself a power is the element or its inverse. -/
private theorem eq_or_eq_inv {j : J} {e : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {s u : 𝒢.G (𝒢.piece j)} (hs : IsCore ι N j e s) {n m : ℤ} (hu : u = s ^ m) (h : u ^ n = s) :
    n = 1 ∨ n = -1 := by
  refine Int.isUnit_iff.1 (IsUnit.of_mul_eq_one m ?_)
  by_contra hne
  refine hs.loxodromic.zpow_ne_one (sub_ne_zero.2 hne) ?_
  have h1 : s ^ (m * n) = s := by rw [zpow_mul, ← hu, h]
  have h2 := congrArg Subtype.val h1
  rw [SubgroupClass.coe_zpow, mul_comm m n] at h2
  rw [zpow_sub, zpow_one, h2, mul_inv_cancel]

/-- Linked elements have conjugate cores, along a step in the tree away from the last one. -/
theorem exists_step (hM : 𝒢.IsTreeModel T ι t v N) (hv : 𝒢.IsValid)
    {x y : J × (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (hxy : 𝒢.Linked x y)
    {sx : 𝒢.G (𝒢.piece x.1)} {sy : 𝒢.G (𝒢.piece y.1)} (hx : IsCore ι N x.1 x.2 sx)
    (hy : IsCore ι N y.1 y.2 sy) :
    ∃ δ : W, T.Adj (v (𝒢.piece x.1)) (δ • v (𝒢.piece y.1)) ∧
      δ • (t y.1)⁻¹ • v (𝒢.piece (𝒢.τ y.1)) = v (𝒢.piece x.1) ∧
      δ • v (𝒢.piece y.1) ≠ (t x.1)⁻¹ • v (𝒢.piece (𝒢.τ x.1)) ∧
      (ι _ sx = δ * ι _ sy * δ⁻¹ ∨ ι _ sx = (δ * ι _ sy * δ⁻¹)⁻¹) := by
  obtain ⟨j, e⟩ := x
  obtain ⟨l, e'⟩ := y
  obtain ⟨k, g, c, h, h', a, b, a', b', -, -, hk, hg, hne, ha, hb, hh, hxa, hcar, hl, hys, -,
    hc, ha', hb', hya⟩ := hxy
  dsimp only at *
  subst hl
  have hNn := hM.normal
  obtain ⟨A, B, hA, hB, hAB⟩ := hx.exists_zpow
  obtain ⟨A', B', hA', hB', hAB'⟩ := hy.exists_zpow
  set σ : UpperHalfSpace ≃ᵢ UpperHalfSpace := ↑sx with hσ
  have hpow : g⁻¹ * σ ^ (B * a) * g = h ^ (b * A) := by
    rw [zpow_mul, ← hAB, ← zpow_mul, mul_comm A a, zpow_mul, hxa, conj_zpow, ← zpow_mul]
    group
  -- the core is carried into the second disc
  have hs1 : g⁻¹ * σ * g ∈ 𝒢.stab k :=
    (hv.conj_mem_stab_iff hk hg hx.loxodromic sx.2 one_ne_zero (by simpa using hx.mem_stab)
      (mul_ne_zero hB ha) (by rw [hpow]; exact zpow_mem hh _)).1 hx.mem_stab
  obtain ⟨s1', hs1', hcar1⟩ := hv.exists_carries k _ hs1
  have hgk : g ∈ 𝒢.G (𝒢.piece k) := hk ▸ hg
  let G₀ : 𝒢.G (𝒢.piece k) := ⟨g, hgk⟩
  let S1 : 𝒢.G (𝒢.piece k) := ⟨_, hs1.1⟩
  let S1' : 𝒢.G (𝒢.piece (𝒢.τ k)) := ⟨s1', hs1'.1⟩
  let C : 𝒢.G (𝒢.piece (𝒢.τ k)) := ⟨c, hc.1⟩
  have hS1' : t k * ι _ S1 * (t k)⁻¹ = ι _ S1' := hM.t_conj k S1 S1' hs1 hs1' hcar1
  have hxS1 : ι _ sx = ι _ G₀ * ι _ S1 * (ι _ G₀)⁻¹ := by
    rw [← map_inv, ← map_mul, ← map_mul]
    exact map_congr hk.symm ι _ _ (by simp [G₀, S1, mul_assoc, hσ])
  set δ := ι _ G₀ * (t k)⁻¹ * (ι _ C)⁻¹ with hδ
  have hxS2 : ι _ sx = δ * ι _ (C * S1' * C⁻¹) * δ⁻¹ := by
    rw [hxS1, hδ, map_mul, map_mul, map_inv, ← hS1']
    group
  have hS2N : ι _ (C * S1' * C⁻¹) ∈ N := by
    have := hNn.conj_mem _ hx.mem δ⁻¹
    rw [hxS2] at this
    simpa [mul_assoc] using this
  have hS2stab : ((C * S1' * C⁻¹ : 𝒢.G (𝒢.piece (𝒢.τ k))) : UpperHalfSpace ≃ᵢ UpperHalfSpace) ∈
      𝒢.stab (𝒢.τ k) := mul_mem (mul_mem hc hs1') (inv_mem hc)
  -- it has a common power with the second element
  have hz2 : h' ^ (b' * (b * A)) = c⁻¹ * e' ^ (a' * (b * A)) * c := by
    rw [zpow_mul, zpow_mul e', hya, conj_zpow]
    group
  have hcarz : 𝒢.Carries k (h ^ (b' * (b * A))) (h' ^ (b' * (b * A))) := hcar.zpow hh.2 _
  have hcarz1 : 𝒢.Carries k (h ^ (b' * (b * A))) (s1' ^ (B * a * b')) := by
    have := hcar1.zpow hs1.2 (B * a * b')
    rwa [zpow_mul (g⁻¹ * σ * g), show (g⁻¹ * σ * g) ^ (B * a) = g⁻¹ * σ ^ (B * a) * g by
      simpa using conj_zpow (a := g⁻¹) (b := σ) (i := B * a), hpow, ← zpow_mul,
      mul_comm (b * A) b'] at this
  have hz2mem : h' ^ (b' * (b * A)) ∈ 𝒢.stab (𝒢.τ k) :=
    hz2 ▸ mul_mem (mul_mem (inv_mem hc) (zpow_mem hys _)) hc
  have heq : s1' ^ (B * a * b') = h' ^ (b' * (b * A)) := by
    have h1 := hM.t_conj k ⟨_, (zpow_mem hh _).1⟩ ⟨_, (zpow_mem hs1' _).1⟩ (zpow_mem hh _)
      (zpow_mem hs1' _) hcarz1
    have h2 := hM.t_conj k ⟨_, (zpow_mem hh _).1⟩ ⟨_, hz2mem.1⟩ (zpow_mem hh _) hz2mem hcarz
    exact congrArg Subtype.val (hM.injective _ (h1.symm.trans h2))
  obtain ⟨n, hn⟩ := hy.maximal _ hS2N hS2stab (B * a * b' * A') (B' * (a' * (b * A)))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hB ha) hb') hA') (Subtype.ext (by
      push_cast
      rw [zpow_mul, conj_zpow, heq, hz2]
      show (c * (c⁻¹ * e' ^ (a' * (b * A)) * c) * c⁻¹) ^ A' = _
      rw [show c * (c⁻¹ * e' ^ (a' * (b * A)) * c) * c⁻¹ = e' ^ (a' * (b * A)) by group,
        ← zpow_mul, mul_comm (a' * (b * A)) A', zpow_mul, hAB', ← zpow_mul]))
  -- so it is the core of the second element or its inverse
  have hn1 : n = 1 ∨ n = -1 := by
    have hu : c⁻¹ * (sy : UpperHalfSpace ≃ᵢ UpperHalfSpace) * c ∈ 𝒢.stab (𝒢.τ k) :=
      mul_mem (mul_mem (inv_mem hc) hy.mem_stab) hc
    obtain ⟨z, hz, hcarz⟩ := hv.exists_carries _ _ hu
    rw [hv.τ_τ] at hz
    let Z : 𝒢.G (𝒢.piece k) := ⟨z, hz.1⟩
    have hZ : ι _ Z = (t k)⁻¹ * (ι _ C)⁻¹ * ι _ sy * ι _ C * t k := by
      have hz' : z ∈ 𝒢.stab (𝒢.τ (𝒢.τ k)) := by rwa [hv.τ_τ]
      rw [map_congr (congrArg 𝒢.piece (hv.τ_τ k)).symm ι Z ⟨z, hz'.1⟩ rfl,
        ← hM.t_conj (𝒢.τ k) ⟨_, hu.1⟩ ⟨z, hz'.1⟩ hu hz' hcarz, hM.t_τ, inv_inv,
        show (⟨_, hu.1⟩ : 𝒢.G (𝒢.piece (𝒢.τ k))) = C⁻¹ * sy * C from rfl, map_mul, map_mul,
        map_inv]
      group
    let S3 : 𝒢.G (𝒢.piece j) := ⟨g * z * g⁻¹, mul_mem (mul_mem hg (hk ▸ hz.1)) (inv_mem hg)⟩
    have hS3 : ι _ S3 = δ * ι _ sy * δ⁻¹ := by
      rw [map_congr hk.symm ι S3 (G₀ * Z * G₀⁻¹) rfl, map_mul, map_mul, map_inv, hZ, hδ]
      group
    have hS3n : S3 ^ n = sx := hM.injective _ (by
      rw [map_zpow, hS3, conj_zpow, ← map_zpow, ← hn, ← hxS2])
    have hS3N : ι _ S3 ∈ N := hS3 ▸ hNn.conj_mem _ hy.mem δ
    have hS3n' : (S3 : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ n = σ := by
      rw [hσ, ← hS3n, SubgroupClass.coe_zpow]
    have hS3l : IsLoxodromic (S3 : UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
      IsLoxodromic.of_zpow (hM.good _ _ hS3N).1 (n := n) (by rw [hS3n']; exact hx.loxodromic)
    have hn0 : n ≠ 0 := by
      rintro rfl
      refine hx.loxodromic.zpow_ne_one one_ne_zero ?_
      rw [zpow_one]
      exact hS3n'.symm.trans (zpow_zero _)
    have hS3stab := (hv.conj_mem_stab_iff hk hg hS3l S3.2 hn0 (by rw [hS3n']; exact hx.mem_stab) one_ne_zero
      (by simpa [S3, mul_assoc] using hz)).2 (by simpa [S3, mul_assoc] using hz)
    obtain ⟨m, hm⟩ := hx.maximal S3 hS3N hS3stab n 1 hn0 (by rw [hS3n, zpow_one])
    exact eq_or_eq_inv hx hm hS3n
  -- the step in the tree
  have hfix : (ι _ C)⁻¹ • t k • v (𝒢.piece k) = t k • v (𝒢.piece k) := by
    obtain ⟨c', hc', hcarc⟩ := hv.exists_carries _ _ (inv_mem hc)
    have h1 := hM.t_conj (𝒢.τ k) C⁻¹ ⟨c', hc'.1⟩ (inv_mem hc) hc' hcarc
    rw [hM.t_τ, inv_inv, map_inv] at h1
    have h2 := hM.smul_vertex _ (⟨c', hc'.1⟩ : 𝒢.G (𝒢.piece (𝒢.τ (𝒢.τ k))))
    rw [← h1, mul_smul, mul_smul, hv.τ_τ, inv_smul_eq_iff] at h2
    exact h2
  have hvg : ι _ G₀ • v (𝒢.piece k) = v (𝒢.piece j) := by rw [hM.smul_vertex, hk]
  have hpos : δ • v (𝒢.piece (𝒢.τ k)) = ι _ G₀ • (t k)⁻¹ • v (𝒢.piece (𝒢.τ k)) := by
    rw [hδ, mul_smul, mul_smul, show (ι _ C)⁻¹ • v (𝒢.piece (𝒢.τ k)) = v (𝒢.piece (𝒢.τ k)) by
      rw [← map_inv, hM.smul_vertex]]
  refine ⟨δ, ?_, ?_, fun h => hne ?_, ?_⟩
  · rw [hpos, ← hvg]
    exact hM.adj_smul _ (hM.adj k)
  · rw [hM.t_τ, inv_inv, hv.τ_τ, hδ, mul_smul, hfix, mul_smul, inv_smul_smul, hvg]
  · rw [hpos, map_congr hk ι G₀ ⟨g, hg⟩ rfl] at h
    exact hM.image_eq j k ⟨g, hg⟩ hk h
  · rcases hn1 with rfl | rfl
    · exact .inl (by rw [hxS2, hn, zpow_one])
    · exact .inr (by rw [hxS2, hn, zpow_neg_one, map_inv]; group)

/-- **No chain of cylinders closes up** when no free abelian subgroup of rank two contains a
loxodromic element of the groups. -/
theorem acyclic (hM : 𝒢.IsTreeModel T ι t v N) (hv : 𝒢.IsValid)
    (hZ : ∀ f : Multiplicative (ℤ × ℤ) →* W, Function.Injective f → ∀ i (g : 𝒢.G i),
      IsLoxodromic (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) → ι i g ∉ f.range)
    (x : J × (UpperHalfSpace ≃ᵢ UpperHalfSpace)) : ¬ Relation.TransGen 𝒢.Linked x x := by
  intro hcyc
  have hsel : ∀ z : J × (UpperHalfSpace ≃ᵢ UpperHalfSpace), ∃ s, IsLoxodromic z.2 →
      z.2 ∈ 𝒢.stab z.1 → IsCore ι N z.1 z.2 s := fun z => by
    by_cases h : IsLoxodromic z.2 ∧ z.2 ∈ 𝒢.stab z.1
    · obtain ⟨s, hs⟩ := hM.exists_isCore hv h.1 h.2
      exact ⟨s, fun _ _ => hs⟩
    · exact ⟨1, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose core hcore using hsel
  have hl : IsLoxodromic x.2 ∧ x.2 ∈ 𝒢.stab x.1 := by
    rcases Relation.TransGen.head'_iff.1 hcyc with ⟨y, ⟨k, g, c, h, h', a, b, a', b', h1, h2, -⟩, -⟩
    exact ⟨h1, h2⟩
  have hx := hcore x hl.1 hl.2
  obtain ⟨f, hf, hxf⟩ := hM.isTree.exists_int_prod_of_cycle hM.adj_smul (R := 𝒢.Linked)
    (fun z => v (𝒢.piece z.1)) (fun z => (t z.1)⁻¹ • v (𝒢.piece (𝒢.τ z.1)))
    (fun z => ι _ (core z)) (fun a b hab => by
      obtain ⟨k, g, c, h, h', p, q, p', q', h1, h2, -, -, -, -, -, -, -, -, -, h3, h4, -⟩ :=
        id hab
      exact hM.exists_step hv hab (hcore a h1 h2) (hcore b h4 h3))
    hcyc (hM.smul_vertex _ _) fun m hm h => hx.loxodromic.zpow_ne_one hm (by
      rw [← map_zpow, map_eq_one_iff _ (hM.injective _)] at h
      simpa using congrArg Subtype.val h)
  exact hZ f hf _ _ hx.loxodromic hxf

/-- **The hypotheses of gluing.**  No chain of cylinders closes up, and if in addition every
stabiliser has infinite index in its group, none is, up to finite index, inside that of another
disc. -/
theorem isAtoroidal (hM : 𝒢.IsTreeModel T ι t v N) (hv : 𝒢.IsValid)
    (hZ : ∀ f : Multiplicative (ℤ × ℤ) →* W, Function.Injective f → ∀ i (g : 𝒢.G i),
      IsLoxodromic (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) → ι i g ∉ f.range)
    (hmiss : ∀ j, (𝒢.stab j).relIndex (𝒢.G (𝒢.piece j)) = 0) : 𝒢.IsAtoroidal := by
  refine ⟨hM.acyclic hv hZ, fun j k hk g hg hne => by_contra fun hidx => ?_⟩
  set U := 𝒢.U j
  set U' := sphereMap g '' 𝒢.U k
  have hone : sphereMap 1 '' U = U := by
    rw [show sphereMap 1 = id from funext sphereMap_one, image_id]
  have hd : Disjoint U U' := by
    have := hv.image_eq_or_disjoint rfl hk (one_mem _) hg
    rw [hone] at this
    exact this.resolve_left hne.symm
  have hJ' : IsJordanDisc U' := (hv.isJordanDisc k).sphereMap_image g
  have hJ := hv.isJordanDisc j
  -- the attracting points of the stabiliser are on the boundary of both discs
  have hsub : frontier U ⊆ closure U' := by
    refine (hv.frontier_subset_closure_attracting j).trans (closure_minimal ?_ isClosed_closure)
    rintro a ⟨r, hr, F, hF, hlim⟩
    obtain ⟨m, hm, -, hrm⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hidx hr
    obtain ⟨x, hxU, hxF⟩ : ∃ x ∈ U', x ∉ F := by
      obtain ⟨z, hz⟩ := OnePoint.denseRange_coe.exists_mem_open hJ'.isOpen hJ'.isConnected.nonempty
      have hinf : Set.Infinite (((↑) : ℂ → OnePoint ℂ) ⁻¹' U') :=
        infinite_of_mem_nhds z ((hJ'.isOpen.preimage OnePoint.continuous_coe).mem_nhds hz)
      obtain ⟨w, hw, hwF⟩ := ((hinf.image OnePoint.coe_injective.injOn).sdiff hF).nonempty
      obtain ⟨w, hwU, rfl⟩ := hw
      exact ⟨_, hwU, hwF⟩
    refine mem_closure_of_tendsto ((hlim x hxF).comp (tendsto_id.const_mul_atTop' hm))
      (Eventually.of_forall fun n => ?_)
    have hrn : r ^ (m * n) ∈ setStabiliser U' := by
      rw [pow_mul]
      exact pow_mem hrm.1 n
    exact (mem_setStabiliser.1 hrn).subset (mem_image_of_mem _ hxU)
  -- so they are the two sides of one curve
  have hdc : Disjoint (closure U) U' := hd.closure_left hJ'.isOpen
  have hfr : frontier U ⊆ frontier U' := fun x hx => by
    rw [hJ'.isOpen.frontier_eq]
    exact ⟨hsub hx, fun h => disjoint_left.1 hdc (frontier_subset_closure hx) h⟩
  have hJc := hJ'.isSimpleClosedCurve_frontier
  have hfU : frontier U = frontier U' :=
    (Uniformisation.frontier_eq_of_frontier_subset hJc hJ.isOpen hJ.isConnected
      ((hd.closure_right hJ.isOpen).mono_right frontier_subset_closure) hfr).1
  have hcov := union_eq_compl_of_frontier_eq hJc hJ.isOpen hJ.isConnected hJ'.isOpen
    hJ'.isConnected hd hfU rfl
  -- so every translate is one of them
  have hall : ∀ p ∈ 𝒢.G (𝒢.piece j), sphereMap p '' U = U ∨ sphereMap p '' U = U' := by
    intro p hp
    refine or_iff_not_imp_left.2 fun hp1 => ?_
    by_contra hp2
    have h1 : Disjoint (sphereMap p '' U) U := by
      have := hv.image_eq_or_disjoint rfl rfl hp (one_mem _)
      rw [hone] at this
      exact this.resolve_left hp1
    have h2 : Disjoint (sphereMap p '' U) U' :=
      (hv.image_eq_or_disjoint rfl hk hp hg).resolve_left hp2
    have hT := hJ.sphereMap_image p
    obtain ⟨x, hx⟩ := hT.isConnected.nonempty
    have hxJ : x ∈ frontier U' := by
      by_contra hxJ
      rcases (hcov.symm.subset hxJ : x ∈ U ∪ U') with h | h
      · exact disjoint_left.1 h1 hx h
      · exact disjoint_left.1 h2 hx h
    exact disjoint_left.1 (h2.closure_right hT.isOpen) hx (frontier_subset_closure hxJ)
  -- and the stabiliser has index at most two
  set K := (𝒢.stab j).subgroupOf (𝒢.G (𝒢.piece j))
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : 𝒢.G (𝒢.piece j), ∀ p, p ∈ K ∨ p₀⁻¹ * p ∈ K := by
    by_cases hex : ∃ p₀ ∈ 𝒢.G (𝒢.piece j), sphereMap p₀ '' U = U'
    · obtain ⟨p₀, hp₀, hp₀U⟩ := hex
      refine ⟨⟨p₀, hp₀⟩, fun p => ?_⟩
      rcases hall _ p.2 with h | h
      · exact .inl ⟨p.2, h⟩
      · refine .inr ⟨(𝒢.G _).mul_mem ((𝒢.G _).inv_mem hp₀) p.2, ?_⟩
        show sphereMap (p₀⁻¹ * p) '' U = U
        rw [show sphereMap (p₀⁻¹ * p) = sphereMap p₀⁻¹ ∘ sphereMap p from
          funext (sphereMap_mul _ _), image_comp, h, ← hp₀U, ← image_comp,
          show sphereMap p₀⁻¹ ∘ sphereMap p₀ = id from funext (sphereMap_inv_apply p₀), image_id]
    · exact ⟨1, fun p => .inl ⟨p.2, (hall _ p.2).resolve_right fun h => hex ⟨_, p.2, h⟩⟩⟩
  have : Finite (𝒢.G (𝒢.piece j) ⧸ K) := by
    refine Finite.of_surjective (fun b : Bool => ((if b then p₀ else 1 : 𝒢.G (𝒢.piece j)) :
      𝒢.G (𝒢.piece j) ⧸ K)) (Quotient.ind' fun p => ?_)
    rcases hp₀ p with h | h
    · exact ⟨false, QuotientGroup.eq.2 (by simpa using h)⟩
    · exact ⟨true, QuotientGroup.eq.2 (by simpa using h)⟩
  exact K.finiteIndex_of_finite_quotient.index_ne_zero (hmiss j)

end IsTreeModel

end GluingData

end Kleinian.Gluing
