/-
The manifold of conjugation classes of an open set of representations with free proper action.
-/
import Canon.Lemmas.Goldman.Symplectic.Slice
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Analysis.RCLike.Basic

/-!
# The quotient manifold

On an invariant open set of representations on which the group modulo its centre acts freely and
properly and whose infinitesimal centralisers are one subspace `Z` of the centre of the Lie
algebra, the slices are charts of the quotient, of dimension `2g·dim 𝔤 + 2·dim Z - 2·dim 𝔤`.

## Main results

* `Goldman.exists_quotientChart`: the chart of a slice.
* `Goldman.exists_isSmoothQuotient_of_dim`: the quotient manifold.
* `Goldman.exists_isSmoothQuotient`: the case of minimal infinitesimal centraliser.
-/

open Set Filter Function LieGroup.ChartCalculus TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Goldman

variable {𝕜 : Type} [RCLike 𝕜] {E : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E]
  {G : Type u} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(𝕜, E) ∞ G]
  {π : Type} [Group π]

/-- The dimension of the space of conjugation classes at the points with minimal infinitesimal
centraliser. -/
def orbitSpaceDim (𝕜 : Type) [RCLike 𝕜] (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (G : Type u)
    [TopologicalSpace G] [ChartedSpace E G] [Group G] (g : ℕ) : ℕ :=
  2 * g * Module.finrank 𝕜 E + 2 * Module.finrank 𝕜 (centerSubmodule 𝓘(𝕜, E) G) -
    2 * Module.finrank 𝕜 E

/-- The orbits of conjugation on an invariant set of representations. -/
def conjSetoid (U : Set (π →* G)) : Setoid U where
  r φ φ' := ∃ k : G, conjHom k φ.1 = φ'.1
  iseqv :=
    { refl := fun φ => ⟨1, conjHom_one _⟩
      symm := fun {φ φ'} ⟨k, hk⟩ => ⟨k⁻¹, by
        rw [← hk, ← conjHom_mul, inv_mul_cancel, conjHom_one]⟩
      trans := fun ⟨k, hk⟩ ⟨l, hl⟩ => ⟨l * k, by rw [conjHom_mul, hk, hl]⟩ }

omit [FiniteDimensional 𝕜 E] [ChartedSpace E G] [LieGroup 𝓘(𝕜, E) ∞ G] in
/-- Conjugation by a fixed element is continuous. -/
theorem continuous_conjHom [IsTopologicalGroup G] (k : G) :
    Continuous[homTopology π G, homTopology π G] (conjHom k) := by
  let _ := homTopology π G
  have h : ∀ γ : π, Continuous fun φ : π →* G => k * φ γ * k⁻¹ := fun γ =>
    (continuous_const.mul ((continuous_apply (A := fun _ : π => G) γ).comp
      (continuous_induced_dom (f := fun φ : π →* G => (φ : π → G))))).mul continuous_const
  exact continuous_induced_rng.2 (continuous_pi h)

variable (U : Set (π →* G)) (hUo : IsOpen[homTopology π G] U)
  (hinv : ∀ (k : G), ∀ φ ∈ U, conjHom k φ ∈ U)

omit [FiniteDimensional 𝕜 E] [ChartedSpace E G] [LieGroup 𝓘(𝕜, E) ∞ G] in
include hinv in
/-- The projection to the orbit space is open, continuous and onto. -/
theorem isOpenQuotientMap_conjSetoid [IsTopologicalGroup G] :
    letI := homTopology π G
    IsOpenQuotientMap (Quotient.mk (conjSetoid U)) := by
  let _ := homTopology π G
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', fun O hO => ?_⟩
  refine isQuotientMap_quotient_mk'.isOpen_preimage.1 ?_
  have h : Quotient.mk (conjSetoid U) ⁻¹' (Quotient.mk (conjSetoid U) '' O) =
      ⋃ k : G, (fun φ : U => (⟨conjHom k φ.1, hinv k φ.1 φ.2⟩ : U)) ⁻¹' O := by
    ext φ
    simp only [mem_preimage, mem_image, mem_iUnion, Quotient.eq]
    constructor
    · rintro ⟨φ', hφ', k, hk⟩
      refine ⟨k⁻¹, ?_⟩
      convert hφ'
      show conjHom k⁻¹ φ.1 = φ'.1
      rw [← hk, ← conjHom_mul, inv_mul_cancel, conjHom_one]
    · rintro ⟨k, hk⟩
      exact ⟨_, hk, k⁻¹, by
        show conjHom k⁻¹ (conjHom k φ.1) = φ.1
        rw [← conjHom_mul, inv_mul_cancel, conjHom_one]⟩
  show IsOpen (Quotient.mk (conjSetoid U) ⁻¹' _)
  rw [h]
  exact isOpen_iUnion fun k =>
    hO.preimage (((continuous_conjHom k).comp continuous_subtype_val).subtype_mk _)

variable (hact : ActsFreelyProperlyModCenter U)

omit [FiniteDimensional 𝕜 E] [ChartedSpace E G] [LieGroup 𝓘(𝕜, E) ∞ G] in
include hinv hact in
/-- The orbit space of a proper action is Hausdorff. -/
theorem t2Space_conjSetoid [IsTopologicalGroup G] :
    letI := homTopology π G
    T2Space (Quotient (conjSetoid U)) := by
  let _ := homTopology π G
  obtain ⟨h, -, hprop⟩ := hact
  rw [t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_conjSetoid U hinv)]
  convert hprop.isClosedMap.isClosed_range using 1
  ext ⟨a, b⟩
  simp only [mem_ofPred_eq, Quotient.eq, mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨(QuotientGroup.mk k⁻¹, b), Subtype.ext ?_, rfl⟩
    show conjHom k⁻¹ b.1 = a.1
    rw [← hk, ← conjHom_mul, inv_mul_cancel, conjHom_one]
  · rintro ⟨⟨q, φ⟩, h1, rfl⟩
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨k⁻¹, ?_⟩
    rw [← h1]
    show conjHom k⁻¹ (conjHom k φ.1) = φ.1
    rw [← conjHom_mul, inv_mul_cancel, conjHom_one]

omit [FiniteDimensional 𝕜 E] [ChartedSpace E G] [LieGroup 𝓘(𝕜, E) ∞ G] in
include hact in
/-- Two nearby points of one orbit differ by a small element, modulo the centre. -/
theorem eventually_exists_small_conj (φ : U) {N : Set G} (hN : N ∈ 𝓝 (1 : G))
    [IsTopologicalGroup G] :
    letI := homTopology π G
    ∀ᶠ ab : U × U in 𝓝 (φ, φ), ∀ k, conjHom k ab.2.1 = ab.1.1 →
      ∃ k' ∈ N, conjHom k' ab.2.1 = ab.1.1 := by
  let _ := homTopology π G
  obtain ⟨h, hfree, hprop⟩ := hact
  set F := fun x : (G ⧸ Subgroup.center G) × U =>
    ((⟨conjModCenter x.1 x.2.1, h x.1 x.2.1 x.2.2⟩, x.2) : U × U)
  set O : Set ((G ⧸ Subgroup.center G) × U) := (QuotientGroup.mk '' interior N) ×ˢ univ
  have hO : IsOpen O := (QuotientGroup.isOpenMap_coe _ isOpen_interior).prod isOpen_univ
  have hnot : (φ, φ) ∉ F '' Oᶜ := by
    rintro ⟨⟨q, ψ⟩, hq, heq⟩
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
    obtain rfl : ψ = φ := congrArg Prod.snd heq
    have hc : k ∈ Subgroup.center G :=
      hfree k ψ.1 ψ.2 (congrArg (fun ab : U × U => ab.1.1) heq)
    refine hq ⟨⟨1, mem_interior_iff_mem_nhds.2 hN, ?_⟩, mem_univ _⟩
    exact ((QuotientGroup.eq_one_iff k).2 hc).symm
  filter_upwards [((hprop.isClosedMap _ hO.isClosed_compl).isOpen_compl).mem_nhds hnot]
    with ab hab k hk
  have hin : ((QuotientGroup.mk k : G ⧸ Subgroup.center G), ab.2) ∈ O := by
    by_contra hc
    exact hab ⟨_, hc, Prod.ext (Subtype.ext hk) rfl⟩
  obtain ⟨⟨k', hk', hkk'⟩, -⟩ := hin
  refine ⟨k', interior_subset hk', ?_⟩
  have : conjModCenter (QuotientGroup.mk k') ab.2.1 =
      conjModCenter (QuotientGroup.mk k : G ⧸ Subgroup.center G) ab.2.1 := by rw [hkk']
  exact this.trans hk

variable {g : ℕ} (e : π ≃* SurfaceGroup g) (B : E →L[𝕜] E →L[𝕜] 𝕜)
  (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(𝕜, E) k a) (chartAd 𝓘(𝕜, E) k b) = B a b)
  (hsym : ∀ a b : E, B a b = B b a) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0)
  {Z : Submodule 𝕜 E} (hZ : Z ≤ centerSubmodule 𝓘(𝕜, E) G) (hUZ : U ⊆ centralizerLocus G π Z)
  {d : ℕ}
  (hd : d = 2 * g * Module.finrank 𝕜 E + 2 * Module.finrank 𝕜 Z - 2 * Module.finrank 𝕜 E)

include e B hB hsym hnd hZ hUZ hd hUo hinv hact in
/-- **The chart of a slice**: a chart of the orbit space with a smooth section, in which the class
of every smooth family is smooth. -/
theorem exists_quotientChart (φ : U) :
    letI := homTopology π G
    ∃ c : OpenPartialHomeomorph (Quotient (conjSetoid U))
        (EuclideanSpace 𝕜 (Fin d)),
      Quotient.mk (conjSetoid U) φ ∈ c.source ∧
      (∀ z ∈ c.target, ∃ s : EuclideanSpace 𝕜 (Fin d) → U,
          Quotient.mk (conjSetoid U) (s z) = c.symm z ∧
        (∀ᶠ w in 𝓝 z, Quotient.mk (conjSetoid U) (s w) = c.symm w) ∧
        ∀ γ, ContMDiffAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) 𝓘(𝕜, E) ∞
            (fun w => (s w).1 γ) z) ∧
      ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace 𝕜 P] (ρ : P → U) (y : P),
        (∀ γ, ContMDiffAt 𝓘(𝕜, P) 𝓘(𝕜, E) ∞ (fun w => (ρ w).1 γ) y) →
        Quotient.mk (conjSetoid U) (ρ y) ∈ c.source →
        ContDiffAt 𝕜 ∞ (fun w => c (Quotient.mk (conjSetoid U) (ρ w))) y := by
  classical
  let _ := homTopology π G
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(𝕜, E) ∞
  set p : U → Quotient (conjSetoid U) := Quotient.mk (conjSetoid U)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl Z
  obtain ⟨n, V, ρ₀, x, hψ, hx, -, -, -⟩ :=
    exists_localParametrization_of_fixed e B hB hsym hnd hZ φ.1 (hUZ φ.2)
  set ψ : V → (π →* G) := fun y => ρ₀ y with hψdef
  have hn := finrank_param_add_of_fixed e (hUZ φ.2) B hB hsym hnd hψ x hx hZ
  obtain ⟨Q, F, hdim, hF0, hFx, -, hFsymm, hF⟩ := exists_slice_of_fixed e (hUZ φ.2) hψ x hx hC
  have hCd : Module.finrank 𝕜 Z + Module.finrank 𝕜 C =
      Module.finrank 𝕜 E :=
    Submodule.finrank_add_eq_of_isCompl hC
  let L : Q ≃L[𝕜] EuclideanSpace 𝕜 (Fin d) := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_euclideanSpace_fin, hd]; omega)
  let pt : Q → EuclideanSpace 𝕜 (Fin n) := fun q => (x : EuclideanSpace 𝕜 (Fin n)) + q
  have hpt : Continuous pt := continuous_const.add continuous_subtype_val
  have hpt0 : pt 0 = x := by simp [pt]
  -- elements near the identity are transversal elements times central ones
  have hfreeφ : ∀ z, conjHom z φ.1 = φ.1 → z ∈ Subgroup.center G := fun z hz =>
    hact.2.1 z φ.1 φ.2 hz
  obtain ⟨NC, hNC, NQ, hNQ, hNsub⟩ := mem_nhds_prod_iff.1 (F.open_source.mem_nhds hF0)
  have hN : {k : G | ∃ c ∈ NC, ∃ z ∈ Subgroup.center G, k = transversal E C c * z} ∈ 𝓝 (1 : G) :=
    (exists_eventually_eq_transversal_mul_of_fixed e (hUZ φ.2) hC hNC).mono
      fun k ⟨c, hc, z, hz, hk⟩ => ⟨c, hc, z, hfreeφ z hz, hk⟩
  -- the points of the slice
  let O₀ : Set V := {y | ψ y ∈ U}
  have hO₀ : IsOpen O₀ := hUo.preimage hψ.isEmbedding.continuous
  obtain ⟨O₁, hO₁, hO₁eq⟩ := isOpen_induced_iff.1 hO₀
  have hin : ∀ q, pt q ∈ (V : Set (EuclideanSpace 𝕜 (Fin n))) ∩ O₁ →
      extendParam ψ (pt q) ∈ U := fun q hq => by
    have : (⟨pt q, hq.1⟩ : V) ∈ O₀ := hO₁eq ▸ hq.2
    exact (extendParam_coe ψ ⟨pt q, hq.1⟩).symm ▸ this
  let sl : Q → U := fun q =>
    if hq : pt q ∈ (V : Set (EuclideanSpace 𝕜 (Fin n))) ∩ O₁ then
      ⟨extendParam ψ (pt q), hin q hq⟩ else φ
  have hsl : ∀ q, pt q ∈ (V : Set (EuclideanSpace 𝕜 (Fin n))) ∩ O₁ →
      (sl q).1 = extendParam ψ (pt q) := fun q hq => by simp only [sl, dif_pos hq]
  have hx₁ : (x : EuclideanSpace 𝕜 (Fin n)) ∈ O₁ := by
    have : x ∈ O₀ := show ρ₀ x ∈ U by rw [hx]; exact φ.2
    rw [← hO₁eq] at this
    exact this
  have hB₁ : IsOpen (pt ⁻¹' ((V : Set (EuclideanSpace 𝕜 (Fin n))) ∩ O₁)) :=
    (V.isOpen.inter hO₁).preimage hpt
  have hsl0 : sl 0 = φ := Subtype.ext (by
    rw [hsl 0 (by rw [hpt0]; exact ⟨x.2, hx₁⟩), hpt0, extendParam_coe]
    exact hx)
  have hslc : ContinuousOn sl (pt ⁻¹' ((V : Set (EuclideanSpace 𝕜 (Fin n))) ∩ O₁)) := by
    refine continuousOn_iff_continuous_domRestrict.2 (continuous_induced_rng.2 ?_)
    have : Continuous fun q : pt ⁻¹' ((V : Set (EuclideanSpace 𝕜 (Fin n))) ∩ O₁) =>
        ψ ⟨pt q, q.2.1⟩ :=
      hψ.isEmbedding.continuous.comp ((hpt.comp continuous_subtype_val).subtype_mk _)
    refine this.congr fun q => ?_
    show _ = (sl q.1).1
    rw [hsl q.1 q.2]
    exact (extendParam_coe ψ ⟨pt q.1, q.2.1⟩).symm
  have hsmall : ∀ᶠ qq in 𝓝 ((0 : Q), (0 : Q)), ∀ k, conjHom k (sl qq.2).1 = (sl qq.1).1 →
      ∃ k' ∈ {k : G | ∃ c ∈ NC, ∃ z ∈ Subgroup.center G, k = transversal E C c * z},
        conjHom k' (sl qq.2).1 = (sl qq.1).1 := by
    have hc : ContinuousAt sl 0 :=
        hslc.continuousAt (hB₁.mem_nhds (by rw [mem_preimage, hpt0]; exact ⟨x.2, hx₁⟩))
    have := ((hc.comp (x := ((0 : Q), (0 : Q))) continuousAt_fst).prodMk
      (hc.comp (x := ((0 : Q), (0 : Q))) continuousAt_snd)).tendsto
    simp only [comp_apply, hsl0] at this
    exact this.eventually (eventually_exists_small_conj U hact φ hN)
  obtain ⟨N₁, hN₁, N₂, hN₂, hN₁₂⟩ := mem_nhds_prod_iff.1 hsmall
  -- the domain of the chart
  let A : Set (EuclideanSpace 𝕜 (Fin n)) := (V : Set (EuclideanSpace 𝕜 (Fin n))) ∩ O₁
  let D : Set Q := interior (N₁ ∩ N₂ ∩ NQ) ∩ (fun q => ((0 : C), q)) ⁻¹' F.source ∩ pt ⁻¹' A
  have hDo : IsOpen D := ((isOpen_interior.inter
    (F.open_source.preimage (continuous_const.prodMk continuous_id))).inter hB₁)
  have hD0 : (0 : Q) ∈ D :=
    ⟨⟨mem_interior_iff_mem_nhds.2 (inter_mem (inter_mem hN₁ hN₂) hNQ), hF0⟩,
      show pt 0 ∈ A by rw [hpt0]; exact ⟨x.2, hx₁⟩⟩
  have hF0q : ∀ q ∈ D, F (0, q) = pt q := fun q hq => (hF (0, q) hq.1.2).2.2.2 rfl
  have hinjD : InjOn (fun q => p (sl q)) D := by
    intro q hq q' hq' h
    obtain ⟨k, hk⟩ := Quotient.exact h
    have hk' : conjHom k⁻¹ (sl q').1 = (sl q).1 := by
      rw [← hk, ← conjHom_mul, inv_mul_cancel, conjHom_one]
    obtain ⟨_, ⟨c, hc, z, hz, rfl⟩, hkk⟩ := @hN₁₂ (q, q')
      ⟨(interior_subset hq.1.1).1.1, (interior_subset hq'.1.1).1.2⟩ k⁻¹ hk'
    rw [conjHom_mul] at hkk
    have hzfix : conjHom z (sl q').1 = (sl q').1 := MonoidHom.ext fun γ => by
      show z * (sl q').1 γ * z⁻¹ = _
      rw [← Subgroup.mem_center_iff.1 hz, mul_inv_cancel_right]
    rw [hzfix, hsl q hq.2, hsl q' hq'.2] at hkk
    have hcq : (c, q') ∈ F.source := hNsub ⟨hc, (interior_subset hq'.1.1).2⟩
    obtain ⟨-, hFV, heq, -⟩ := hF (c, q') hcq
    have hFeq : F (c, q') = pt q :=
      congrArg Subtype.val ((@Topology.IsEmbedding.injective _ _ _ (homTopology π G) _
        hψ.isEmbedding) ((extendParam_coe ψ ⟨_, hFV⟩).symm.trans
          ((heq.trans hkk).trans (extendParam_coe ψ ⟨_, hq.2.1⟩))))
    exact (congrArg Prod.snd (F.injOn hcq hq.1.2 (hFeq.trans (hF0q q hq).symm))).symm
  -- its image
  have himage : ∀ D' ⊆ D, IsOpen D' → IsOpen ((fun q => p (sl q)) '' D') := by
    intro D' hsub hD'
    let T : Set V := Subtype.val ⁻¹'
      (F '' (F.source ∩ (Prod.snd ⁻¹' D') ∩ F ⁻¹' A))
    have hT : IsOpen T := by
      refine (F.isOpen_image_of_subset_source ?_ fun y hy => hy.1.1).preimage continuous_subtype_val
      rw [inter_right_comm]
      exact (F.isOpen_inter_preimage (V.isOpen.inter hO₁)).inter (hD'.preimage continuous_snd)
    have hemb : Topology.IsOpenEmbedding ψ := ⟨hψ.isEmbedding, hψ.isOpen_range⟩
    have heq : (fun q => p (sl q)) '' D' = p '' (Subtype.val ⁻¹' (ψ '' T)) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨q, hq, rfl⟩
        refine ⟨sl q, ⟨⟨pt q, (hsub hq).2.1⟩, ⟨(0, q), ⟨⟨(hsub hq).1.2, hq⟩, ?_⟩, hF0q q (hsub hq)⟩,
          ?_⟩, rfl⟩
        · show F (0, q) ∈ A
          rw [hF0q q (hsub hq)]
          exact (hsub hq).2
        · rw [hsl q (hsub hq).2]
          exact (extendParam_coe ψ ⟨pt q, (hsub hq).2.1⟩).symm
      · rintro _ ⟨a, ⟨y, ⟨w, ⟨⟨hw, hwD⟩, -⟩, hwy⟩, hya⟩, rfl⟩
        refine ⟨w.2, hwD, Quotient.sound ⟨transversal E C w.1, ?_⟩⟩
        rw [hsl _ (hsub hwD).2, ← hya, ← extendParam_coe ψ y, ← hwy]
        exact (hF w hw).2.2.1.symm
    rw [heq]
    exact (isOpenQuotientMap_conjSetoid U hinv).isOpenMap _
      ((hemb.isOpenMap _ hT).preimage continuous_subtype_val)
  -- the chart
  let D₁ : Set (EuclideanSpace 𝕜 (Fin d)) := L.symm ⁻¹' D
  have hD₁ : IsOpen D₁ := hDo.preimage L.symm.continuous
  let f : EuclideanSpace 𝕜 (Fin d) → Quotient (conjSetoid U) := fun z => p (sl (L.symm z))
  have hfinj : InjOn f D₁ := fun a ha b hb h => L.symm.injective (hinjD ha hb h)
  let c₀ := hfinj.toPartialEquiv f D₁
  have hc₀cont : ContinuousOn c₀ c₀.source := continuous_quotient_mk'.comp_continuousOn
    (hslc.comp L.symm.continuous.continuousOn fun z hz => hz.2)
  have hc₀open : IsOpenMap (c₀.source.domRestrict c₀) := fun W hW => by
    obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.1 hW
    have : c₀.source.domRestrict c₀ '' (Subtype.val ⁻¹' W') =
        (fun q => p (sl q)) '' (D ∩ L ⁻¹' W') := by
      ext m
      constructor
      · rintro ⟨⟨z, hz⟩, hz', rfl⟩
        exact ⟨L.symm z, ⟨hz, by simpa using hz'⟩, rfl⟩
      · rintro ⟨q, ⟨hq, hq'⟩, rfl⟩
        refine ⟨⟨L q, show L.symm (L q) ∈ D by simpa using hq⟩, hq', ?_⟩
        show p (sl (L.symm (L q))) = _
        rw [L.symm_apply_apply]
    rw [this]
    exact himage _ inter_subset_left (hDo.inter (hW'.preimage L.continuous))
  let c := (OpenPartialHomeomorph.ofContinuousOpenRestrict c₀ hc₀cont hc₀open hD₁).symm
  refine ⟨c, ⟨L 0, show L.symm (L 0) ∈ D by simpa using hD0, ?_⟩, fun z hz => ?_, ?_⟩
  · show p (sl (L.symm (L 0))) = _
    rw [L.symm_apply_apply, hsl0]
  · refine ⟨fun w => sl (L.symm w), rfl, Eventually.of_forall fun w => rfl, fun γ => ?_⟩
    have hz' : L.symm z ∈ D := hz
    refine ((hψ.contMDiffAt_extendParam γ ⟨pt (L.symm z), hz'.2.1⟩).comp z
      (f := fun w => pt (L.symm w))
      (contDiff_const.add (Q.subtypeL.contDiff.comp L.symm.contDiff)).contDiffAt.contMDiffAt
      ).congr_of_eventuallyEq ?_
    filter_upwards [hD₁.mem_nhds hz] with w hw
    show (sl (L.symm w)).1 γ = _
    rw [hsl _ hw.2]
    rfl
  · intro P _ _ ρ y hρ hy
    obtain ⟨z, hz, hzy⟩ := hy
    have hz' : L.symm z ∈ D := hz
    obtain ⟨k, hk⟩ := Quotient.exact hzy.symm
    -- the family moved to the slice
    have hρ' : ∀ γ, ContMDiffAt 𝓘(𝕜, P) 𝓘(𝕜, E) ∞ (fun w => conjHom k (ρ w).1 γ) y := fun γ =>
      (contMDiffAt_const.mul (hρ γ)).mul contMDiffAt_const
    have hk' : conjHom k (ρ y).1 = ψ ⟨pt (L.symm z), hz'.2.1⟩ := by
      rw [hk, hsl _ hz'.2]
      exact extendParam_coe ψ ⟨_, hz'.2.1⟩
    obtain ⟨τ, hτ, hτy, hτev⟩ :=
      hψ.exists_contDiffAt_factor e (ρ := fun w => conjHom k (ρ w).1) hρ' ⟨_, hz'.2.1⟩ hk'
    replace hτy : τ y = pt (L.symm z) := hτy
    have htgt : τ y ∈ F.target := by
      rw [hτy, ← hF0q _ hz']
      exact F.map_source hz'.1.2
    have hsymm : F.symm (τ y) = (0, L.symm z) := by
      rw [hτy, ← hF0q _ hz', F.left_inv hz'.1.2]
    have hw : ∀ᶠ w in 𝓝 y, τ w ∈ F.target ∧ (F.symm (τ w)).2 ∈ D := by
      refine Filter.Eventually.and
        (hτ.continuousAt.preimage_mem_nhds (F.open_target.mem_nhds htgt)) ?_
      have hcont : ContinuousAt (fun w => (F.symm (τ w)).2) y :=
        continuousAt_snd.comp ((F.continuousAt_symm htgt).comp hτ.continuousAt)
      exact hcont.preimage_mem_nhds (hDo.mem_nhds (by rw [hsymm]; exact hz'))
    refine ContDiffAt.congr_of_eventuallyEq (f := fun w => L (F.symm (τ w)).2) ?_ ?_
    · exact L.contDiff.contDiffAt.comp y
        (contDiff_snd.contDiffAt.comp y ((hFsymm _ htgt).comp y hτ))
    · filter_upwards [hw, hτev] with w hw hw'
      obtain ⟨-, -, heq, -⟩ := hF _ (F.map_target hw.1)
      have hp : c.symm (L (F.symm (τ w)).2) = p (ρ w) := by
        show p (sl (L.symm (L (F.symm (τ w)).2))) = p (ρ w)
        rw [L.symm_apply_apply]
        refine Quotient.sound ⟨k⁻¹ * transversal E C (F.symm (τ w)).1, ?_⟩
        rw [conjHom_mul, hsl _ hw.2.2, ← heq, F.right_inv hw.1, hw'.2, ← conjHom_mul,
          inv_mul_cancel, conjHom_one]
      show c (p (ρ w)) = _
      rw [← hp]
      exact c.right_inv (show L.symm (L (F.symm (τ w)).2) ∈ D by simpa using hw.2)

include e B hB hsym hnd hZ hUZ hd hUo hinv hact in
/-- **The quotient manifold** of an invariant open set with free and proper action. -/
theorem exists_isSmoothQuotient_of_dim :
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : ChartedSpace (EuclideanSpace 𝕜 (Fin d)) M)
      (_ : IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) ∞ M) (p : U → M),
      IsSmoothQuotient 𝓘(𝕜, E) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) U p := by
  classical
  let _ := homTopology π G
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(𝕜, E) ∞
  have hT2 := t2Space_conjSetoid U hinv hact
  choose c hmem hsec hsm using exists_quotientChart U hUo hinv hact e B hB hsym hnd hZ hUZ hd
  let inst : ChartedSpace (EuclideanSpace 𝕜 (Fin d))
      (Quotient (conjSetoid U)) :=
    { atlas := range c
      chartAt := fun m => c m.out
      mem_chart_source := fun m => by
        have := hmem m.out
        rwa [Quotient.out_eq] at this
      chart_mem_atlas := fun m => mem_range_self _ }
  have hman : IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) ∞
      (Quotient (conjSetoid U)) := by
    refine isManifold_of_contDiffOn _ _ _ ?_
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_comp, comp_id,
      range_id, inter_univ, preimage_id]
    intro z hz
    rw [OpenPartialHomeomorph.trans_source] at hz
    obtain ⟨hz1, hz2⟩ := hz
    obtain ⟨s, hs, hev, hssm⟩ := hsec a z hz1
    refine ContDiffAt.contDiffWithinAt ((hsm b s z hssm (by rw [hs]; exact hz2)
      ).congr_of_eventuallyEq ?_)
    filter_upwards [hev] with w hw
    show c b ((c a).symm w) = _
    rw [hw]
  refine ⟨Quotient (conjSetoid U), inferInstance, hT2, inst, hman,
      Quotient.mk (conjSetoid U),
    ⟨hUo, hinv, fun φ hφ => isSmoothPoint_of_mem_centralizerLocus e B hB hsym hnd hZ (hUZ hφ),
      Quotient.mk_surjective, fun φ φ' => Quotient.eq, fun m V ψ hψ => ?_⟩⟩
  -- the projection is a smooth submersion
  set p := Quotient.mk (conjSetoid U)
  have key : ∀ y : V, ∃ ρ : EuclideanSpace 𝕜 (Fin m) → U, ρ y = ψ y ∧
      (∀ z : V, ρ z = ψ z) ∧ ∀ γ, ContMDiffAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)) 𝓘(𝕜, E) ∞
        (fun w => (ρ w).1 γ) y := fun y => by
    refine ⟨fun w => if hw : w ∈ V then ψ ⟨w, hw⟩ else ψ y, by simp, fun z => by simp,
      fun γ => (hψ.contMDiffAt_extendParam γ y).congr_of_eventuallyEq ?_⟩
    filter_upwards [V.isOpen.mem_nhds y.2] with w hw
    show (if hw : w ∈ V then ψ ⟨w, hw⟩ else ψ y).1 γ = _
    rw [dif_pos (show w ∈ V from hw)]
    exact (congrArg (fun φ : π →* G => φ γ)
      (extendParam_coe (fun z => (ψ z).1) ⟨w, hw⟩)).symm
  have hψc : Continuous ψ :=
    continuous_induced_rng.2 hψ.isEmbedding.continuous
  have hpc : Continuous p := continuous_quotient_mk'
  have hloc : ∀ y : V, ∀ ρ : EuclideanSpace 𝕜 (Fin m) → U, (∀ z : V, ρ z = ψ z) →
      ContinuousAt (fun w => p (ρ w)) y := fun y ρ hρ => by
    have h1 : ContinuousOn (fun w => p (ρ w)) (V : Set (EuclideanSpace 𝕜 (Fin m))) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (hpc.comp hψc).congr fun z => by simp [hρ z]
    exact h1.continuousAt (V.isOpen.mem_nhds y.2)
  refine ⟨fun y => ?_, fun y => ?_⟩
  · obtain ⟨ρ, hρy, hρ, hρsm⟩ := key y
    refine contMDiffAt_iff_target.2 ⟨(hpc.comp hψc).continuousAt, ?_⟩
    have h := hsm (p (ψ y)).out ρ y hρsm (by
      have := hmem (p (ψ y)).out
      rw [show p (p (ψ y)).out = p (ψ y) from Quotient.out_eq _] at this
      rw [hρy]
      exact this)
    refine ((contMDiffAt_subtype_iff (U := V) (x := y)
      (f := fun w => c (p (ψ y)).out (p (ρ w)))).2 h.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [] with z
    show c (p (ψ y)).out (p (ψ z)) = _
    rw [hρ z]
  · obtain ⟨ρ, hρy, hρ, hρsm⟩ := key y
    set m₀ := p (ψ y)
    set ch := c m₀.out
    have hm₀ : m₀ ∈ ch.source := by
      have := hmem m₀.out
      rwa [show p m₀.out = m₀ from Quotient.out_eq _] at this
    have hsmooth := hsm m₀.out ρ y hρsm (by rw [hρy]; exact hm₀)
    obtain ⟨s, hs, hev, hssm⟩ := hsec m₀.out (ch m₀) (ch.map_source hm₀)
    obtain ⟨k, hk⟩ := Quotient.exact (hs.trans (ch.left_inv hm₀))
    obtain ⟨τ, hτ, hτ0, hτev⟩ := hψ.exists_contDiffAt_factor e
      (ρ := fun z => conjHom k (s z).1)
      (fun γ => (contMDiffAt_const.mul (hssm γ)).mul contMDiffAt_const) y hk
    have hid : (fun z => ch (p (ρ (τ z)))) =ᶠ[𝓝 (ch m₀)] fun z => z := by
      filter_upwards [hτev, hev, ch.open_target.mem_nhds (ch.map_source hm₀)] with z hz hz' hzt
      have h1 : (ρ (τ z)).1 = conjHom k (s z).1 := by
        rw [hρ ⟨τ z, hz.1⟩]
        exact (extendParam_coe (fun w => (ψ w).1) ⟨τ z, hz.1⟩).symm.trans hz.2
      have h2 : p (ρ (τ z)) = p (s z) := Quotient.sound ⟨k⁻¹, by
        rw [h1, ← conjHom_mul, inv_mul_cancel, conjHom_one]⟩
      rw [h2, hz', ch.right_inv hzt]
    have hsurj : Surjective (fderiv 𝕜 (fun w => ch (p (ρ w))) y) := fun v => by
      refine ⟨fderiv 𝕜 τ (ch m₀) v, ?_⟩
      have hd := (hsmooth.differentiableAt (by simp)).hasFDerivAt
      rw [← hτ0] at hd
      have h3 := ((hd.comp (ch m₀) (hτ.differentiableAt (by simp)).hasFDerivAt
        ).congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id _)
      rw [hτ0] at h3
      exact DFunLike.congr_fun h3 v
    have hdiff : MDifferentiableAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m))
        𝓘(𝕜, EuclideanSpace 𝕜 (Fin d))
        (fun w => p (ρ w)) y :=
      (contMDiffAt_iff_target.2 ⟨hloc y ρ hρ, by
        show ContMDiffAt _ _ ∞ (fun w => c (p (ρ y)).out (p (ρ w))) _
        rw [hρy]
        exact hsmooth.contMDiffAt⟩).mdifferentiableAt (by simp)
    have hval : (fun z : V => p (ψ z)) = (fun w => p (ρ w)) ∘ Subtype.val :=
      funext fun z => by simp [hρ z]
    intro v
    obtain ⟨w, hw⟩ := hsurj v
    refine ⟨w, ?_⟩
    show mfderiv _ _ (fun z : V => p (ψ z)) y w = v
    have h4 := mfderiv_comp_apply y hdiff
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) w
    rw [mfderiv_opens_val] at h4
    rw [hval]
    refine h4.trans ?_
    refine Eq.trans (DFunLike.congr_fun
      (LieGroup.ChartCalculus.mfderiv_eq_fderiv_chart (I :=
          𝓘(𝕜, EuclideanSpace 𝕜 (Fin d))) (y := m₀)
        hdiff ?_) w) hw
    show p (ρ y) = p (ψ y)
    rw [hρy]

variable (hUW : U ⊆ minimalInfinitesimalCentralizer 𝓘(𝕜, E) G π)

include e B hB hsym hnd hUW hUo hinv hact in
/-- **The quotient manifold** at points with minimal infinitesimal centraliser, for a connected
group. -/
theorem exists_isSmoothQuotient_orbitSpaceDim [PreconnectedSpace G] :
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : ChartedSpace (EuclideanSpace 𝕜 (Fin (orbitSpaceDim 𝕜 E G g))) M)
      (_ : IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (orbitSpaceDim 𝕜 E G g))) ∞ M) (p : U → M),
      IsSmoothQuotient 𝓘(𝕜, E) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (orbitSpaceDim 𝕜 E G g))) U p := by
  rw [minimalInfinitesimalCentralizer_eq_center] at hUW
  exact exists_isSmoothQuotient_of_dim U hUo hinv hact e B hB hsym hnd le_rfl hUW rfl

include e B hB hsym hnd hUW hUo hinv hact in
/-- The quotient manifold of an open invariant set with free and proper action. -/
theorem exists_isSmoothQuotient :
    ∃ (d : ℕ) (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : ChartedSpace (EuclideanSpace 𝕜 (Fin d)) M) (_ : IsManifold 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d))
          ∞ M) (p : U → M),
      IsSmoothQuotient 𝓘(𝕜, E) 𝓘(𝕜, EuclideanSpace 𝕜 (Fin d)) U p := by
  rw [minimalInfinitesimalCentralizer_eq] at hUW
  exact ⟨_, exists_isSmoothQuotient_of_dim U hUo hinv hact e B hB hsym hnd
    (invariants_chartAdRep_le_center _) hUW rfl⟩

end Goldman
