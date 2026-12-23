import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.OrbitClauses
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.OppositeCells
import Canon.Lemmas.LanglandsStatement.Satake.LongestArc
import Canon.Lemmas.Topology.TopDimensionalComponents

/-!
# Components of intersections of orbits and Kostant partitions

A point of `S_l ∩ Gr^{≤m}` lies in an opposite cell at some `b'` in the saturation of `m` with
numbers of coroots adding up to `l - b'`.  A translation far in the antidominant chamber carries a
cell into an intersection of orbits of dimension `⟨ρ, l - b'⟩`, so a component, which has
dimension `⟨ρ, l + m⟩`, is dense in a cell only at the lowest `b'`, and is determined by it.  So
there are at most as many components as ways of writing `l - w₀ m` as a sum of positive coroots.

## Main results

* `HopfAlgebra.BorelTorus.card_irreducibleComponents_semiInfiniteOrbit_inter_le`: the bound.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup loopQuotient loopQuotientPoint zariskiTopologyPoints
  pointsDimension loopQuotientPoint_ground_surjective exists_homeomorph_loopQuotient_translation)
open Topology

universe u v

section Components

variable {T : Type v} [TopologicalSpace T]

/-- An irreducible set inside another is irreducible for its topology. -/
theorem IsIrreducible.preimage_subtypeVal {S B : Set T} (hS : IsIrreducible S) (hSB : S ⊆ B) :
    IsIrreducible (Subtype.val ⁻¹' S : Set B) := by
  obtain ⟨x, hx⟩ := hS.nonempty
  refine ⟨⟨⟨x, hSB hx⟩, hx⟩, ?_⟩
  rintro _ _ ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩ ⟨a, ha, haU⟩ ⟨b, hb, hbV⟩
  obtain ⟨c, hc, hcU, hcV⟩ := hS.2 U V hU hV ⟨a, ha, haU⟩ ⟨b, hb, hbV⟩
  exact ⟨⟨c, hSB hc⟩, hc, hcU, hcV⟩

/-- A set of a subspace has the dimension of its image. -/
theorem topologicalKrullDim_image_subtypeVal {B : Set T} (W : Set B) :
    topologicalKrullDim (Subtype.val '' W) = topologicalKrullDim W :=
  (IsHomeomorph.topologicalKrullDim_eq _
    (IsEmbedding.subtypeVal.homeomorphImage W).isHomeomorph).symm

/-- An irreducible subset is no larger than the largest component. -/
theorem IsIrreducible.topologicalKrullDim_le {S B : Set T} (hS : IsIrreducible S) (hSB : S ⊆ B)
    {d : WithBot ℕ∞} (hB : ∀ D ∈ irreducibleComponents B,
      topologicalKrullDim (Subtype.val '' D) ≤ d) : topologicalKrullDim S ≤ d := by
  obtain ⟨D, hD, hsub⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible _ (hS.preimage_subtypeVal hSB)
  have hSD : S ⊆ Subtype.val '' D := fun x hx => ⟨⟨x, hSB hx⟩, hsub hx, rfl⟩
  exact (IsEmbedding.inclusion hSD).isInducing.topologicalKrullDim_le.trans (hB D hD)

/-- Components of full dimension in the closure of one irreducible set are equal. -/
theorem eq_of_subset_closure_of_homeomorph {e : T ≃ₜ T} {A B Z : Set T} {C C' : Set A}
    (hC : C ∈ irreducibleComponents A) (hC' : C' ∈ irreducibleComponents A) {d : ℕ}
    (hd : (d : WithBot ℕ∞) ≤ topologicalKrullDim (Subtype.val '' C))
    (hB : ∀ D ∈ irreducibleComponents B, topologicalKrullDim (Subtype.val '' D) ≤ d)
    (hZ : IsIrreducible Z) (hZB : e '' Z ⊆ B) (hCB : e '' (Subtype.val '' C) ⊆ B)
    (hCZ : Subtype.val '' C ⊆ closure Z) (hC'B : e '' (Subtype.val '' C') ⊆ B)
    (hC'Z : Subtype.val '' C' ⊆ closure Z) : C = C' := by
  set K : Set B := closure (Subtype.val ⁻¹' (e '' Z))
  set Cb : Set B := Subtype.val ⁻¹' (e '' (Subtype.val '' C)) with hCb
  have hmemK : ∀ W : Set T, W ⊆ closure Z → ∀ x : B, (x : T) ∈ e '' W → x ∈ K := by
    intro W hW x hx
    rw [closure_subtype, Subtype.image_preimage_coe, Set.inter_eq_right.2 hZB, ← e.image_closure]
    exact Set.image_mono hW hx
  have hZ' := (hZ.image e e.continuous.continuousOn).preimage_subtypeVal hZB
  obtain ⟨D, hD, hKD⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible K hZ'.closure
  have himC : IsIrreducible (e '' (Subtype.val '' C)) :=
    (hC.1.image _ continuous_subtype_val.continuousOn).image e e.continuous.continuousOn
  have hdim : (d : WithBot ℕ∞) ≤ topologicalKrullDim (closure Cb) := by
    refine hd.trans (le_of_eq_of_le ?_
      ((IsEmbedding.inclusion subset_closure).isInducing.topologicalKrullDim_le))
    rw [← topologicalKrullDim_image_subtypeVal, hCb, Subtype.image_preimage_coe,
      Set.inter_eq_right.2 hCB]
    exact IsHomeomorph.topologicalKrullDim_eq _ (e.image _).isHomeomorph
  have hKd : topologicalKrullDim K ≤ d := by
    refine le_trans (IsEmbedding.inclusion hKD).isInducing.topologicalKrullDim_le ?_
    rw [← topologicalKrullDim_image_subtypeVal]
    exact hB D hD
  have hCK : closure Cb = K :=
    (himC.preimage_subtypeVal hCB).closure.eq_of_le_topologicalKrullDim isClosed_closure
      hZ'.closure isClosed_closure
      (closure_minimal (fun x hx => hmemK _ hCZ x hx) isClosed_closure) hdim hKd
  refine (hC'.eq_of_subset hC.1 fun x hx => ?_).symm
  have hxK : (⟨e x, hC'B ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩ : B) ∈ closure Cb :=
    hCK ▸ hmemK _ hC'Z _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [hCb, closure_subtype, Subtype.image_preimage_coe, Set.inter_eq_right.2 hCB,
    ← e.image_closure] at hxK
  obtain ⟨y, hy, hyx⟩ := hxK
  rw [← (isClosed_of_mem_irreducibleComponents C hC).closure_eq, closure_subtype,
    ← e.injective hyx]
  exact hy

end Components

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base)
  [Finite ι] [P.IsReduced]

/-- A longest element sends antidominant to dominant coweights, regular dominant ones to regular
antidominant ones and negates the pairing with the sum of the positive roots. -/
theorem exists_longest_dominant :
    ∃ w ∈ b.coweightWeyl, (∀ y, b.posRootPairing (w y) = -b.posRootPairing y) ∧
      (∀ y, (∀ i, b.IsPos i → 0 < P.root' i y) → ∀ j, b.IsPos j → P.root' j (w y) < 0) ∧
      ∀ y, (∀ i, b.IsPos i → P.root' i y ≤ 0) → b.IsDominantCoweight (w y) := by
  classical
  have := Fintype.ofFinite ι
  let := P.indexNeg
  obtain ⟨w, hw, hcone, hsum⟩ := b.exists_longest
  have hrev : ∀ y, (∀ i, b.IsPos i → 0 < P.root' i y) → ∀ j, b.IsPos j → P.root' j (w y) < 0 :=
    fun y hy j hj => b.root'_apply_neg_of_reversing hw hcone hy hj
  refine ⟨w, hw, fun y => ?_, hrev, fun y hy j hj => ?_⟩
  · have h : ∀ y, b.posRootPairing y = ∑ᶠ i ∈ {i | b.IsPos i}, P.root' i y := fun y => by
      rw [b.posRootPairing_eq_sum, ← finsum_mem_coe_finset]
      simp
    rw [h, h, hsum]
  · obtain ⟨σ, hσ⟩ := b.exists_perm_of_mem_coweightWeyl hw
    obtain ⟨i, rfl⟩ := σ.surjective j
    obtain ⟨r, hr⟩ := b.exists_forall_root'_pos
    have hi : ¬ b.IsPos i := fun hi => by
      have h1 := hrev r hr _ (b.isPos_of_mem_support hj)
      rw [(hσ i).2] at h1
      exact absurd (hr i hi) (not_lt.2 h1.le)
    have h1 := hy (-i) ((IsPos.neg_iff_not b i).2 hi)
    rw [(hσ i).2]
    rw [show P.root' (-i) y = -P.root' i y by
      simp [RootPairing.root', RootPairing.root_reflectionPerm,
        RootPairing.reflection_apply_self]] at h1
    omega

/-- The positive coroots write a coweight as a sum in finitely many ways. -/
theorem finite_setOf_sum_eq [Fintype {i // b.IsPos i}] (v : N) :
    {f : {i // b.IsPos i} → ℕ | ∑ i, f i • P.coroot i = v}.Finite := by
  classical
  refine (Set.Finite.pi (t := fun _ : {i // b.IsPos i} => Set.Iic (b.posRootPairing v).toNat)
    fun _ => Set.finite_Iic _).subset fun f hf i _ => ?_
  have hpos : ∀ j : {i // b.IsPos i}, 1 ≤ b.posRootPairing (P.coroot j) := fun j => by
    obtain ⟨m, hm, hm0⟩ := b.exists_posRootPairing_eq (b.coroot_mem_corootCone_of_isPos j.2)
    rcases Nat.eq_zero_or_pos m with h | h
    · exact absurd (hm0 h) (P.flip.ne_zero j.1)
    · omega
  have hle : (f i : ℤ) * b.posRootPairing (P.coroot i) ≤ b.posRootPairing v := by
    rw [← hf, map_sum]
    simp only [map_nsmul, nsmul_eq_mul]
    exact Finset.single_le_sum (f := fun j : {i // b.IsPos i} =>
      (f j : ℤ) * b.posRootPairing (P.coroot j))
      (fun j _ => mul_nonneg (by positivity) (by linarith [hpos j])) (Finset.mem_univ i)
  have h1 : (f i : ℤ) * 1 ≤ (f i : ℤ) * b.posRootPairing (P.coroot i) :=
    mul_le_mul_of_nonneg_left (hpos i) (by positivity)
  change f i ≤ _
  omega

/-- A member of the saturation of `μ` pairing to the least value is the conjugate of `μ` by a
longest element. -/
theorem eq_of_posRootPairing_eq_neg {μ x x' : N} (hx : x ∈ b.saturation μ)
    (hx' : x' ∈ b.saturation μ) (h : b.posRootPairing x = -b.posRootPairing μ)
    (h' : b.posRootPairing x' = -b.posRootPairing μ) : x = x' := by
  obtain ⟨w, hw, hpr, -, -⟩ := b.exists_longest_dominant
  have key : ∀ y ∈ b.saturation μ, b.posRootPairing y = -b.posRootPairing μ → w y = μ := by
    intro y hy he
    obtain ⟨m, hm, hm0⟩ := b.exists_posRootPairing_eq (hy w hw)
    rw [map_sub, hpr, he] at hm
    exact (sub_eq_zero.1 (hm0 (by omega))).symm
  exact w.injective ((key x hx h).trans (key x' hx' h').symm)

end RootPairing.Base

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base) [Infinite k]
  [D.P.IsReduced]

/-- An element of the Weyl group has an arc conjugating translations and root points by it. -/
theorem exists_weylArc {w : Y ≃ₗ[ℤ] Y} (hw : w ∈ b.coweightWeyl) :
    ∃ s ∈ (ArcGroup.toLoopGroup k H k).range,
      (∀ y, D.tpow (ofAdd (w y)) = s * D.tpow (ofAdd y) * s⁻¹) ∧
      ∀ i (r : LaurentSeries k), ∃ j r', (∀ y, D.P.root' j (w y) = D.P.root' i y) ∧
        s * D.x i r * s⁻¹ = D.x j r' := by
  have step : ∀ j, ∃ s ∈ (ArcGroup.toLoopGroup k H k).range,
      (∀ y, D.tpow (ofAdd (D.P.coreflection j y)) = s * D.tpow (ofAdd y) * s⁻¹) ∧
      ∀ i (r : LaurentSeries k), ∃ l r', (∀ y, D.P.root' l (D.P.coreflection j y) =
        D.P.root' i y) ∧ s * D.x i r * s⁻¹ = D.x l r' := fun j => by
    refine ⟨D.w j, D.w_mem_range j, fun y => by rw [D.w_tpow, mul_inv_cancel_right],
      fun i r => ?_⟩
    obtain ⟨c, -, hc⟩ := D.exists_w_x D.exists_addMonoidHom_ne_zero j i
    refine ⟨_, _, fun y => ?_, hc _ r⟩
    calc D.P.root' (D.P.reflectionPerm j i) (D.P.coreflection j y)
        = D.P.root' i (D.P.coreflection j (D.P.coreflection j y)) :=
          LinearMap.congr_fun (D.P.flip.coroot'_reflectionPerm (i := j) (j := i))
            (D.P.coreflection j y)
      _ = D.P.root' i y := by rw [RootPairing.coreflection_same]
  induction hw using Subgroup.closure_induction'' with
  | mem w h => obtain ⟨j, -, rfl⟩ := h; exact step j
  | inv_mem w h =>
    obtain ⟨j, -, rfl⟩ := h
    rw [show (D.P.coreflection j)⁻¹ = D.P.coreflection j from inv_eq_of_mul_eq_one_right
      (LinearEquiv.ext fun x => D.P.coreflection_same j x)]
    exact step j
  | one => exact ⟨1, one_mem _, fun y => by simp, fun i r => ⟨i, r, fun y => rfl, by simp⟩⟩
  | mul u v _ _ hu hv =>
    obtain ⟨s, hs, hst, hsx⟩ := hu
    obtain ⟨t, ht, htt, htx⟩ := hv
    refine ⟨s * t, mul_mem hs ht, fun y => ?_, fun i r => ?_⟩
    · rw [show (u * v) y = u (v y) from rfl, hst, htt]
      group
    · obtain ⟨j, r', hj, he⟩ := htx i r
      obtain ⟨l, r'', hl, he'⟩ := hsx j r'
      refine ⟨l, r'', fun y => (hl (v y)).trans (hj y), ?_⟩
      rw [← he', ← he]
      group

end HopfAlgebra.CellDatum

namespace HopfAlgebra.WeightRep

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n)
  (b : D.P.Base) [IsAlgClosed k] [NeZero (2 : k)] [NeZero n] [Finite ι] [D.P.IsReduced]
  [Module.Finite ℤ X]

include V in
/-- A loop of a Schubert variety is a negative unipotent, a translation in the saturation and an
arc multiplied in this order. -/
theorem exists_mem_rootSubgroup_mul (hsurj : Function.Surjective D.torus) {μ : Y}
    (hμ : b.IsDominantCoweight μ) {g : LoopGroup k H k} (hg : g ∈ D.schubertUnion b μ) :
    ∃ η ∈ b.saturation μ, ∃ q ∈ D.rootSubgroup {i | ¬ b.IsPos i},
      ∃ c ∈ (ArcGroup.toLoopGroup k H k).range, g = q * D.tpow (ofAdd η) * c := by
  obtain ⟨w, hw, -, hrev, -⟩ := b.exists_longest_dominant
  obtain ⟨r₀, hr₀⟩ := b.exists_forall_root'_pos
  obtain ⟨s, hs, hst, hsx⟩ := D.exists_weylArc b hw
  have hg' := D.mul_mem_schubertUnion b (inv_mem hs) hg
  obtain ⟨u, hu, η, a, hua⟩ := D.exists_loopUnipotent_mul b (s⁻¹ * g)
  have hsat := V.mem_saturation_of_tpow_mem b hsurj hμ
    (V.tpow_mem_schubertUnion b hsurj hμ ⟨u, hu, _, ⟨a, rfl⟩, hua⟩ hg')
  refine ⟨w η, b.apply_mem_saturation hsat hw, s * u * s⁻¹, ?_, _,
    mul_mem hs ⟨a, rfl⟩, ?_⟩
  · refine (Subgroup.closure_le ((D.rootSubgroup {i | ¬ b.IsPos i}).comap
      (MulAut.conj s).toMonoidHom)).2 ?_ hu
    rintro _ ⟨i, hi, r, rfl⟩
    obtain ⟨j, r', hj, he⟩ := hsx i r
    change s * D.x i r * s⁻¹ ∈ D.rootSubgroup {i | ¬ b.IsPos i}
    rw [he]
    refine D.x_mem_rootSubgroup (show j ∈ {i | ¬ b.IsPos i} from fun hp => ?_) _
    have h1 := hrev r₀ hr₀ j hp
    rw [hj] at h1
    exact absurd (hr₀ i hi) (not_lt.2 h1.le)
  · rw [inv_mul_eq_iff_eq_mul] at hua
    rw [hua, hst]
    group

end HopfAlgebra.WeightRep

namespace HopfAlgebra.BorelTorus

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X) (hG : IsReductive k H)
include hG

/-- **The components of `S_l ∩ Gr^{≤m}` are finitely many, and at most as many as the ways of
writing `l - w₀ m` as a sum of positive coroots.** -/
theorem card_irreducibleComponents_semiInfiniteOrbit_inter_le {m l b₀ : X →+ ℤ}
    (hm : P.IsDominant m) (hb : P.grassmannianPoint b₀ ∈ closure (P.arcOrbit m))
    (hb₀ : b₀ P.twoRho = -(m P.twoRho)) :
    Finite (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) ∧
      Finite {f : P.positiveCoroots →₀ ℕ // (f.sum fun c n => n • c.1) = l - b₀} ∧
      Nat.card (irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m))) ≤
        Nat.card {f : P.positiveCoroots →₀ ℕ // (f.sum fun c n => n • c.1) = l - b₀} := by
  classical
  have := hG.1
  have := hG.2
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  obtain ⟨ι, _, D, b, F, n, _, V, μ, htor, -, hsurj, _, hev, hlpos, -, hrad, hbrd, hpos, hgen,
    hμ⟩ := P.exists_latticeModel hG
  have := Fintype.ofFinite ι
  have hdom := (isDominant_iff hev hpos).1 hm
  have hpr : ∀ y : X →+ ℤ, y P.twoRho = b.posRootPairing y := fun y => by
    rw [twoRho_eq hpos, RootPairing.Base.posRootPairing, hev]
  have himg : closure (P.arcOrbit m) =
      loopQuotientPoint k H (CommAlgCat.of k k) '' D.schubertUnion b m := by
    rw [arcOrbit_eq_image_arcCell hev htor, V.closure_image_arcCell b hsurj hdom hgen hμ]
  have hsemi := semiInfiniteOrbit_eq_image_semiOrbit (P := P) hev htor hlpos hrad
  obtain ⟨L, hL⟩ := b.exists_convexOrder
  set A := P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m) with hA
  let ext : ({i // b.IsPos i} → ℕ) → ι → ℕ := fun f i => if hi : b.IsPos i then f ⟨i, hi⟩ else 0
  have hshift : ∀ f : ι → ℕ,
      D.shift f L = ∑ i : {i // b.IsPos i}, f i • D.P.coroot i := fun f => by
    rw [CellDatum.shift, ← List.sum_toFinset _ hL.1,
      Finset.sum_subtype L.toFinset (p := b.IsPos) fun i => by rw [List.mem_toFinset, hL.2.1]]
  have hext : ∀ (f : {i // b.IsPos i} → ℕ) (i : {i // b.IsPos i}), ext f i = f i :=
    fun f i => dif_pos i.2
  -- the cells
  let J : Set ((X →+ ℤ) × ({i // b.IsPos i} → ℕ)) :=
    {j | j.1 ∈ b.saturation m ∧ ∑ i, j.2 i • D.P.coroot i = l - j.1}
  have hJ : J.Finite := by
    refine ((b.finite_saturation m).biUnion fun x _ =>
      (Set.finite_singleton x).prod (b.finite_setOf_sum_eq (l - x))).subset fun j hj => ?_
    exact Set.mem_biUnion hj.1 ⟨rfl, hj.2⟩
  let Z : (X →+ ℤ) × ({i // b.IsPos i} → ℕ) → Set _ := fun j =>
    loopQuotientPoint k H (CommAlgCat.of k k) '' D.oppositeCell b L j.1 (ext j.2)
  have hcover : A ⊆ ⋃ j ∈ J, closure (Z j) := by
    rw [hA, semiInfiniteOrbit_inter_closure_eq hev htor hlpos hrad himg l]
    rintro _ ⟨g, ⟨hgl, hgm⟩, rfl⟩
    obtain ⟨η, hη, q, hq, c, hc, rfl⟩ := V.exists_mem_rootSubgroup_mul b hsurj hdom hgm
    obtain ⟨f, hf⟩ := D.exists_mem_oppositeCell b hL η hq
    have hl := D.semiOrbit_unique b hsurj
      (D.mul_mem_semiOrbit b (D.oppositeCell_subset_semiOrbit b hf) hc) hgl
    refine Set.mem_iUnion₂.2 ⟨(η, fun i => f i), ⟨hη, ?_⟩, subset_closure ⟨_,
      D.oppositeCell_congr b (fun i hi => ?_) hf, ?_⟩⟩
    · simp only
      rw [← hshift, eq_sub_iff_add_eq', hl]
    · simp [ext, (hL.2.1 i).1 hi]
    · exact AlgebraicGeometry.loopQuotientPoint_ground_eq_iff.2 (by rwa [inv_mul_cancel_left])
  have hsub : ∀ C ∈ irreducibleComponents A, ∃ j ∈ J, Subtype.val '' C ⊆ closure (Z j) := by
    intro C hC
    obtain ⟨_, hz, hsub⟩ := isIrreducible_iff_sUnion_isClosed.1
      (hC.1.image _ continuous_subtype_val.continuousOn) (hJ.toFinset.image fun j => closure (Z j))
      (fun z hz => by obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz; exact isClosed_closure)
      (fun x hx => by
        obtain ⟨y, -, rfl⟩ := hx
        obtain ⟨j, hj, hy⟩ := Set.mem_iUnion₂.1 (hcover y.2)
        exact ⟨closure (Z j), Finset.mem_image.2 ⟨j, hJ.mem_toFinset.2 hj, rfl⟩, hy⟩)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨j, hJ.mem_toFinset.1 hj, hsub⟩
  -- the translation of a cell
  have htrans : ∀ j ∈ J, ∃ (e : (loopQuotient k H).obj (CommAlgCat.of k k) ≃ₜ
      (loopQuotient k H).obj (CommAlgCat.of k k))
      (B : Set ((loopQuotient k H).obj (CommAlgCat.of k k))) (d' : ℕ),
      e '' Z j ⊆ B ∧ (∀ C : Set A, Subtype.val '' C ⊆ closure (Z j) →
        e '' (Subtype.val '' C) ⊆ B) ∧
      (2 * d' : ℤ) = b.posRootPairing (l - j.1) ∧
      ∀ D' ∈ irreducibleComponents B, topologicalKrullDim (Subtype.val '' D') ≤ d' := by
    intro j hj
    obtain ⟨N₀, hN₀⟩ := V.exists_translate_oppositeCell b hL j.1 (ext j.2)
    obtain ⟨r, hr⟩ := b.exists_forall_root'_pos
    set N := N₀ + ∑ i, (D.P.root' i j.1).natAbs with hN
    set z : X →+ ℤ := -(N : ℤ) • r with hz
    have hzroot : ∀ i, b.IsPos i → D.P.root' i z ≤ -(N : ℤ) := fun i hi => by
      rw [hz, map_zsmul, smul_eq_mul, neg_mul, neg_le_neg_iff]
      exact le_mul_of_one_le_right (by positivity) (hr i hi)
    obtain ⟨w, hw, hwpr, -, hwdom⟩ := b.exists_longest_dominant
    set M := w (z + j.1) with hM
    have hMdom : b.IsDominantCoweight M := hwdom _ fun i hi => by
      have h1 := hzroot i hi
      have h2 := Finset.single_le_sum (f := fun i => (D.P.root' i j.1).natAbs)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [map_add]
      omega
    have hMdom' := (isDominant_iff hev hpos (P := P)).2 hMdom
    obtain ⟨f, hf, hfx⟩ := exists_homeomorph_loopQuotient_translation k H (D.tpow (ofAdd z))
    set e := IsHomeomorph.homeomorph f hf with he
    set B := P.semiInfiniteOrbit (z + l) ∩ closure (P.arcOrbit M) with hB
    have hS : ∀ g ∈ D.semiOrbit b l, e (loopQuotientPoint k H (CommAlgCat.of k k) g) ∈
        P.semiInfiniteOrbit (z + l) := by
      rintro g ⟨u, hu, c, hc, rfl⟩
      rw [hsemi]
      refine ⟨_, ⟨_, D.tpow_loopUnipotent b (ofAdd z) hu, c, hc, ?_⟩, (hfx _).symm⟩
      rw [ofAdd_add, map_mul]
      group
    have hZB : e '' Z j ⊆ B := by
      rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      refine ⟨hS g ?_, subset_closure ?_⟩
      · have := D.oppositeCell_subset_semiOrbit b hg
        rwa [hshift, Finset.sum_congr rfl (fun i _ => by rw [hext]), hj.2, add_sub_cancel] at this
      · obtain ⟨h, hh, c, hc, hg'⟩ := hN₀ z (fun i hi => le_trans (hzroot i hi) (by omega)) g hg
        obtain ⟨s, hs, hst, -⟩ := D.exists_weylArc b hw
        rw [arcOrbit_eq_image_arcCell hev htor]
        refine ⟨_, ⟨h * s⁻¹, mul_mem hh (inv_mem hs), s * c, mul_mem hs hc, ?_⟩, (hfx g).symm⟩
        rw [hg', hM, hst]
        group
    have hCB : ∀ C : Set A, Subtype.val '' C ⊆ closure (Z j) →
        e '' (Subtype.val '' C) ⊆ B := by
      rintro C hC _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · have hxS := x.2.1
        rw [hsemi] at hxS
        obtain ⟨g, hg, hgx⟩ := hxS
        exact hgx ▸ hS g hg
      · refine closure_minimal (hZB.trans Set.inter_subset_right) isClosed_closure ?_
        rw [← e.image_closure]
        exact ⟨_, hC ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨hne, hdim⟩ := P.semiInfiniteOrbit_inter_closure_arcOrbit hG (z + l) hMdom'
    have hZne : B.Nonempty :=
      ((V.isIrreducible_image_oppositeCell b hL j.1 (ext j.2)).nonempty.image e).mono hZB
    obtain ⟨d', hd', hcomp⟩ := hdim (hne.1 hZne)
    refine ⟨e, B, d', hZB, hCB, ?_, fun D' hD' => (hcomp D' hD').le⟩
    rw [hd', AddMonoidHom.add_apply, hpr, hpr, hM, hwpr, map_sub, map_add, map_add]
    ring
  -- the dimension of a component forces the base of its cell
  obtain ⟨hne₀, hdim₀⟩ := P.semiInfiniteOrbit_inter_closure_arcOrbit hG l hm
  have hb' : b₀ ∈ b.saturation m := V.mem_saturation_of_tpow_mem b hsurj hdom (by
    rw [himg, grassmannianPoint, loopPoint_eq_tpow hev htor] at hb
    exact (WeightRep.mem_image_loopQuotientPoint_iff (D.schubertUnion_mul_mem b m)).1 hb)
  have hkey : ∀ C ∈ irreducibleComponents A, ∀ j ∈ J, Subtype.val '' C ⊆ closure (Z j) →
      j.1 = b₀ ∧ ∃ d : ℕ, (2 * d : ℤ) = b.posRootPairing (l - b₀) ∧
        (d : WithBot ℕ∞) ≤ topologicalKrullDim (Subtype.val '' C) := by
    intro C hC j hj hCZ
    obtain ⟨x, hx⟩ := hC.1.nonempty
    obtain ⟨d, hd, hcomp⟩ := hdim₀ (hne₀.1 ⟨x.1, x.2⟩)
    have hdimC : topologicalKrullDim (Subtype.val '' C) = d := hcomp C hC
    rw [AddMonoidHom.add_apply, hpr, hpr] at hd
    obtain ⟨e, B, d', -, hCB, hd', hB⟩ := htrans j hj
    have hle := ((hC.1.image _ continuous_subtype_val.continuousOn).image e
      e.continuous.continuousOn).topologicalKrullDim_le (hCB C hCZ) hB
    rw [← IsHomeomorph.topologicalKrullDim_eq _ (e.image _).isHomeomorph, hdimC,
      Nat.cast_le] at hle
    have hlow := b.neg_le_posRootPairing hj.1
    rw [map_sub] at hd'
    rw [hpr, hpr] at hb₀
    refine ⟨b.eq_of_posRootPairing_eq_neg hj.1 hb' (by omega) hb₀, d, ?_, hdimC.ge⟩
    rw [map_sub, hd, hb₀]
    ring
  choose j hjJ hjZ using fun C : irreducibleComponents A => hsub C.1 C.2
  have hjb : ∀ C, (j C).1 = b₀ := fun C => (hkey C.1 C.2 _ (hjJ C) (hjZ C)).1
  have hinj : Function.Injective fun C => (j C).2 := by
    intro C C' he
    replace he : (j C).2 = (j C').2 := he
    have heq : j C = j C' := Prod.ext ((hjb C).trans (hjb C').symm) he
    obtain ⟨e, B, d', hZB, hCB, hd', hB⟩ := htrans (j C) (hjJ C)
    obtain ⟨-, d, hd, hdC⟩ := hkey C.1 C.2 _ (hjJ C) (hjZ C)
    obtain rfl : d = d' := by rw [hjb C] at hd'; omega
    exact Subtype.ext (eq_of_subset_closure_of_homeomorph C.2 C'.2 hdC hB
      (V.isIrreducible_image_oppositeCell b hL _ _) hZB (hCB _ (hjZ C)) (hjZ C)
      (hCB _ (heq ▸ hjZ C')) (heq ▸ hjZ C'))
  -- the partitions
  have hcor : P.positiveCoroots = D.P.coroot '' {i | b.IsPos i} :=
    positiveCoroots_eq hev hbrd hpos
  let ec : {i // b.IsPos i} ≃ P.positiveCoroots :=
    (Equiv.Set.image D.P.coroot {i | b.IsPos i} D.P.coroot.injective).trans
      (Equiv.setCongr hcor.symm)
  let : Fintype P.positiveCoroots := Fintype.ofEquiv _ ec
  let q : {f : {i // b.IsPos i} → ℕ // ∑ i, f i • D.P.coroot i = l - b₀} ≃
      {f : P.positiveCoroots →₀ ℕ // (f.sum fun c n => n • c.1) = l - b₀} :=
    ((ec.arrowCongr (Equiv.refl ℕ)).trans Finsupp.equivFunOnFinite.symm).subtypeEquiv fun f => by
      rw [Finsupp.sum_fintype _ _ (fun c => zero_smul ℕ c.1),
        ← Equiv.sum_comp ec (fun c => _ • c.1)]
      refine iff_of_eq (congrArg (· = l - b₀) (Finset.sum_congr rfl fun i _ => ?_))
      change f i • D.P.coroot i = f (ec.symm (ec i)) • D.P.coroot i
      rw [ec.symm_apply_apply]
  have : Finite {f : {i // b.IsPos i} → ℕ // ∑ i, f i • D.P.coroot i = l - b₀} :=
    (b.finite_setOf_sum_eq (l - b₀)).to_subtype
  let Φ : irreducibleComponents A →
      {f : {i // b.IsPos i} → ℕ // ∑ i, f i • D.P.coroot i = l - b₀} :=
    fun C => ⟨(j C).2, hjb C ▸ (hjJ C).2⟩
  have hΦ : Function.Injective Φ := fun C C' h => hinj (congrArg Subtype.val h)
  exact ⟨Finite.of_injective Φ hΦ, Finite.of_equiv _ q,
    (Nat.card_le_card_of_injective Φ hΦ).trans_eq (Nat.card_congr q)⟩

end HopfAlgebra.BorelTorus

end
