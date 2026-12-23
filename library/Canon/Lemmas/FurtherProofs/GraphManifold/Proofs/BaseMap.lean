/-
The base of a fibred piece of a graph manifold is a sphere, with legs over finitely many discs.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.DiscPair
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.BaseSurface
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.ConedLegs
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.MoebiusLeg

/-!
# The map of a graph manifold to the base of a piece

Collapse the fibres of a Seifert fibred piece and what lies behind each of its ends.  The quotient
is a sphere or a projective plane.  In the second case it has a Möbius band without exceptional
fibres, which is collapsed to a disc, so that in both cases the manifold is mapped to the sphere and
is a circle bundle off finitely many discs.  Over them stand the ends and legs: solid tori, and the
part over the Möbius band.

## Main results

* `GraphManifold.exists_discs`: the discs about the ends and finitely many fibres.
* `GraphManifold.exists_baseMap`: the map to the sphere.
-/

open Topology Manifold3 Metric Set Function Canon.Models.RiemannSphereOnePoint
open scoped Manifold unitInterval OnePoint

noncomputable section

namespace FurtherProofs.GraphManifold

/-- What lies off an embedded plane is collapsed to the point at infinity. -/
theorem exists_collapse {X : Type*} [TopologicalSpace X] [T2Space X] {e : ℂ → X}
    (he : IsOpenEmbedding e) :
    ∃ κ : X → OnePoint ℂ, Continuous κ ∧ (∀ z, κ (e z) = z) ∧ ∀ a ∉ range e, κ a = ∞ := by
  have h1 : ∀ z, extend e ((↑) : ℂ → OnePoint ℂ) (fun _ => ∞) (e z) = z :=
    he.injective.extend_apply _ _
  have h2 : ∀ a ∉ range e, extend e ((↑) : ℂ → OnePoint ℂ) (fun _ => ∞) a = ∞ := fun a ha =>
    extend_apply' _ _ _ fun ⟨z, hz⟩ => ha ⟨z, hz⟩
  refine ⟨_, continuous_def.2 fun s hs => ?_, h1, h2⟩
  by_cases hi : ∞ ∈ s
  · have hK := ((OnePoint.isOpen_iff_of_mem hi).1 hs).2
    convert (hK.image he.continuous).isClosed.isOpen_compl using 1
    ext a
    by_cases ha : a ∈ range e
    · obtain ⟨z, rfl⟩ := ha
      simp [h1, he.injective.eq_iff]
    · rw [mem_preimage, h2 a ha]
      exact iff_of_true hi fun ⟨z, _, hz⟩ => ha ⟨z, hz⟩
  · convert he.isOpenMap _ ((OnePoint.isOpen_iff_of_notMem hi).1 hs) using 1
    ext a
    by_cases ha : a ∈ range e
    · obtain ⟨z, rfl⟩ := ha
      simp [h1, he.injective.eq_iff]
    · rw [mem_preimage, h2 a ha]
      exact iff_of_false hi fun ⟨z, _, hz⟩ => ha ⟨z, hz⟩

/-- Disjoint small discs about finitely many points of the base. -/
theorem exists_discs {Y X J : Type*} [TopologicalSpace Y] [TopologicalSpace X] [T2Space X]
    [Finite J] {q : Y → X} {x : J → X} (hx : Injective x) {G : Set X} (hG : G.Finite)
    (hxG : ∀ j, x j ∉ G) {V : Set X} (hV : IsOpen V) (hxV : ∀ j, x j ∈ V) (hGV : G ⊆ V)
    {W T : J → Set Y} {m : ℤ}
    (hG' : ∀ b ∈ G, ∀ O ∈ 𝓝 b, ∃ D : ℂ → X, IsOpenEmbedding D ∧ D 0 = b ∧ range D ⊆ O ∧
      IsLeg q D m .solid)
    (hx' : ∀ j, ∀ O ∈ 𝓝 (x j), ∃ (D : ℂ → X) (C : (Circle × Circle) × I → Y), IsOpenEmbedding D ∧
      D 0 = x j ∧ range D ⊆ O ∧ IsCollaredOver q D (W j) (T j) C) :
    ∃ D : J ⊕ G → ℂ → X, (∀ i, IsOpenEmbedding (D i)) ∧
      (Pairwise (Disjoint on fun i => range (D i))) ∧ (∀ i, range (D i) ⊆ V) ∧
      (∀ i, D i 0 = Sum.elim x (↑) i) ∧ (∀ b, IsLeg q (D (.inr b)) m .solid) ∧
      ∀ j, ∃ C, IsCollaredOver q (D (.inl j)) (W j) (T j) C := by
  have := hG.to_subtype
  have hp : Injective (Sum.elim x ((↑) : G → X)) := hx.sumElim Subtype.val_injective
    fun j b hjb => hxG j (hjb ▸ b.2)
  obtain ⟨U, hU, hUd⟩ := (finite_range (Sum.elim x ((↑) : G → X))).t2_separation
  have hO : ∀ i, U (Sum.elim x (↑) i) ∩ V ∈ 𝓝 (Sum.elim x ((↑) : G → X) i) := fun i =>
    Filter.inter_mem ((hU _).2.mem_nhds (hU _).1) (hV.mem_nhds (by
      rcases i with j | b
      exacts [hxV j, hGV b.2]))
  choose D hD hD0 hDO hDl using fun b : G => hG' b b.2 _ (hO (.inr b))
  choose E C hE hE0 hEO hEC using fun j => hx' j _ (hO (.inl j))
  have hr : ∀ i, range (Sum.elim E D i : ℂ → X) ⊆ U (Sum.elim x (↑) i) ∩ V := by
    rintro (j | b)
    exacts [hEO j, hDO b]
  refine ⟨Sum.elim E D, ?_, fun i i' hi => ?_, fun i => (hr i).trans inter_subset_right, ?_, hDl,
    fun j => ⟨C j, hEC j⟩⟩
  · rintro (j | b)
    exacts [hE j, hD b]
  · exact (hUd (mem_range_self i) (mem_range_self i') (hp.ne hi)).mono
      ((hr i).trans inter_subset_left) ((hr i').trans inter_subset_left)
  · rintro (j | b)
    exacts [hE0 j, hD0 b]

/-- Finitely many points are completed by others, if they are too few. -/
theorem exists_marks {X : Type*} {F A : Set X} (hF : F.Finite) (hA : A.ncard = 2)
    (hFA : Disjoint F A) (a : ℕ) :
    ∃ G, F ⊆ G ∧ G ⊆ F ∪ A ∧ 2 ≤ a + G.ncard ∧ (a + G.ncard ≠ 2 → G = F) := by
  by_cases h : 2 ≤ a + F.ncard
  · exact ⟨F, Subset.rfl, subset_union_left, h, fun _ => rfl⟩
  obtain ⟨B, hBA, hB⟩ := exists_subset_card_eq (s := A) (n := 2 - (a + F.ncard)) (by omega)
  have hBf : B.Finite := (finite_of_ncard_ne_zero (by omega)).subset hBA
  have := ncard_union_eq (hFA.mono_right hBA) hF hBf
  exact ⟨F ∪ B, subset_union_left, union_subset_union_right _ hBA, by omega, by omega⟩

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) 1 Y]

/-- **The base map of a piece.**  Let a closed oriented 3-manifold whose maps to the circle have
logarithms be the union of a Seifert fibred piece and of disjoint sets `W j` behind its ends.  Then
it is mapped to the sphere so that it is a circle bundle off finitely many discs.  Over some of them
stand the sets `W j` with collars, over the others legs: solid tori, and at most one node with two
solid tori, the part over a Möbius band.  There are at least two discs, and if there are more, then
no meridian runs only once round its disc. -/
theorem exists_baseMap (o : Manifold.Orientation (𝓡 3) Y)
    (hlog : ∀ Θ : C(Y, Circle), ∃ f : C(Y, ℝ), ∀ x, Circle.exp (f x) = Θ x)
    {J : Type} [Finite J] {P : Set Y} {c : J → (Circle × Circle) × ℝ → Y} {W : J → Set Y}
    (h : HasEnds P c W) (S : SeifertFibration ↥(⋃ j, interior (W j))ᶜ) :
    ∃ (q : Y → OnePoint ℂ) (ι : Type) (_ : Finite ι) (D : J ⊕ ι → ℂ → OnePoint ℂ) (s : ι → Code)
      (m : ℤ), Continuous q ∧ (∀ i, IsOpenEmbedding (D i)) ∧
      (Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)) ∧
      (∀ x, (∀ i, x ∉ D i '' ball 0 1) → IsCircleBundleAt q x) ∧
      2 ≤ Nat.card (J ⊕ ι) ∧ (Nat.card (J ⊕ ι) ≠ 2 → 2 ≤ m) ∧
      (∀ i, IsLeg q (D (.inr i)) m (s i)) ∧
      (∀ i, s i ≠ .solid → (∀ i', s i' ≠ .solid → i' = i) ∧ ∃ A B : Gluing, A.1 0 0 = 2 ∧
        B.1 0 0 = 2 ∧ s i = .node A .solid B .solid) ∧
      ∀ j, ∃ C, IsCollaredOver q (D (.inl j)) (W j) (range fun x => c j (x, 0)) C := by
  obtain ⟨X, _, π, q, x, hX2, hXc, ⟨cX⟩, hq, hW⟩ := h.exists_isConedBase S
  have : CompactSpace ↥(⋃ j, interior (W j))ᶜ := isCompact_iff_compactSpace.1
    (isOpen_iUnion fun j => isOpen_interior).isClosed_compl.isCompact
  have : CompactSpace (Quotient S.fibres) :=
    S.fibreMk_surjective.compactSpace S.continuous_fibreMk
  have hqs : Surjective q := fun a => by
    obtain ⟨b, rfl⟩ := hq.surjective_base a
    obtain ⟨y, rfl⟩ := S.fibreMk_surjective b
    exact ⟨y, hq.apply_coe y⟩
  have : ConnectedSpace X := hqs.connectedSpace hq.continuous
  have hqx : ∀ j, ∃ y, q y = x j := fun j => hqs (x j)
  have hxi : Injective x := fun i j hij => by
    obtain ⟨y, hy⟩ := hqx i
    by_contra hne
    exact disjoint_left.1 (h.pairwise_disjoint hne) (hq.eq_iff.1 hy) (hq.eq_iff.1 (hy.trans hij))
  have hconn : ∀ b, IsPreconnected (q ⁻¹' {b}) := fun b => by
    by_cases hb : ∀ j, x j ≠ b
    · obtain ⟨a, rfl⟩ := hq.surjective_base b
      obtain ⟨y, rfl⟩ := S.fibreMk_surjective a
      convert (S.isConnected_fibre y).isPreconnected.image _ continuous_subtype_val.continuousOn
        using 1
      ext z
      refine ⟨fun hz => ?_, ?_⟩
      · have hzK : z ∈ (⋃ j, interior (W j))ᶜ := fun hzW => by
          obtain ⟨j, hj⟩ := mem_iUnion.1 hzW
          exact hb j ((hq.eq_iff.2 (interior_subset hj)).symm.trans hz)
        exact ⟨⟨z, hzK⟩, S.fibreMk_eq_iff.1 (hq.eq_of_base_eq
          ((hq.apply_coe ⟨z, hzK⟩).symm.trans hz).symm hb).symm, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        rw [mem_preimage, hq.apply_coe, S.fibreMk_eq_iff.2 hz]
        rfl
    · push Not at hb
      obtain ⟨j, rfl⟩ := hb
      convert h.isPreconnected j using 1
      ext z
      exact hq.eq_iff
  -- the irregular points
  let F : Set X := {b | (∀ j, x j ≠ b) ∧ ¬ IsCircleBundleAt q b}
  have hF : F.Finite := by
    obtain ⟨F₀, hF₀, hreg, -⟩ := S.exists_finite_irregular
    refine (hF₀.image π).subset fun b ⟨hb, hb'⟩ => ?_
    obtain ⟨a, rfl⟩ := hq.surjective_base b
    by_contra ha
    exact hb' (hq.isCircleBundleAt hb (hreg a fun haF => ha ⟨a, haF, rfl⟩))
  obtain ⟨A, hAF, hA⟩ : ∃ A ⊆ (F ∪ range x)ᶜ, A.ncard = 2 := by
    obtain ⟨b⟩ : Nonempty X := inferInstance
    obtain ⟨D, hD, -⟩ := exists_disc_subset (Filter.univ_mem (f := 𝓝 b))
    obtain ⟨A, hA, -, hA'⟩ := (((infinite_range_of_injective hD.injective).sdiff
      (hF.union (finite_range x))).mono (sdiff_subset_compl _ _)).exists_subset_ncard_eq 2
    exact ⟨A, hA, hA'⟩
  have hA' : A.Finite := finite_of_ncard_ne_zero (by omega)
  have marks : ∀ {V : Set X}, IsOpen V → F ∪ range x ∪ A ⊆ V → ∀ a : ℕ, ∃ (G : Set X) (m : ℤ),
      F ⊆ G ∧ G.Finite ∧ 2 ≤ a + G.ncard ∧ (a + G.ncard ≠ 2 → 2 ≤ m) ∧ m ≤ 2 ∧
      ∃ D : J ⊕ G → ℂ → X, (∀ i, IsOpenEmbedding (D i)) ∧
        (Pairwise (Disjoint on fun i => range (D i))) ∧ (∀ i, range (D i) ⊆ V) ∧
        (∀ i, D i 0 = Sum.elim x (↑) i) ∧ (∀ b, IsLeg q (D (.inr b)) m .solid) ∧
        ∀ j, ∃ C, IsCollaredOver q (D (.inl j)) (W j) (range fun x => c j (x, 0)) C := by
    intro V hV hFV a
    obtain ⟨G, hFG, hGA, h2, hG2⟩ := exists_marks hF hA
      (disjoint_compl_right.mono subset_union_left hAF) a
    have hG : G.Finite := (hF.union hA').subset hGA
    have hGx : ∀ j, x j ∉ G := fun j hj => (hGA hj).elim (fun hj => hj.1 j rfl)
      fun hj => hAF hj (.inr ⟨j, rfl⟩)
    have hGV : G ⊆ V := fun b hb => hFV ((hGA hb).elim (fun hb => .inl (.inl hb)) .inr)
    obtain ⟨m, hm, hm2, hmG⟩ : ∃ m : ℤ, (a + G.ncard ≠ 2 → 2 ≤ m) ∧ m ≤ 2 ∧
        ∀ b ∈ G, ∀ k : ℕ, k ≠ 0 → (k = 1 → IsCircleBundleAt q b) → m ≤ k := by
      by_cases hGF : G = F
      · refine ⟨2, fun _ => le_rfl, le_rfl, fun b hb k hk h1 => ?_⟩
        have : k ≠ 1 := fun hk1 => (hGF ▸ hb : b ∈ F).2 (h1 hk1)
        omega
      · exact ⟨1, fun h => absurd (hG2 h) hGF, by norm_num, fun b _ k hk _ => by omega⟩
    exact ⟨G, m, hFG, hG, h2, hm, hm2, exists_discs hxi hG hGx hV
      (fun j => hFV (.inl (.inr ⟨j, rfl⟩))) hGV (fun b hb O hO => by
        obtain ⟨D, k, hD, hD0, hDO, hk, hl, h1⟩ := hq.exists_isLeg_solid h
          (fun j hj => hGx j (hj ▸ hb)) hO
        exact ⟨D, hD, hD0, hDO, hl.mono (hmG b hb k hk h1)⟩) fun j O hO => by
        obtain ⟨φ, w, hφ, hw, hwi, hwφ, hw0, hwt⟩ := hW j
        exact hq.exists_annulus h hφ hw hwi hwφ hw0 hwt hO⟩
  have hreg : ∀ b, b ∉ F → (∀ j, x j ≠ b) → IsCircleBundleAt q b := fun b hb hbx => by
    by_contra h1
    exact hb ⟨hbx, h1⟩
  rcases exists_band_of_forall_log hq.continuous hqs hconn hlog
    ((hF.union (finite_range x)).union hA') with ⟨⟨e⟩⟩ | ⟨e, w, he, hFe, hw, hwf, hwi, hwe, hw1⟩
  · obtain ⟨G, m, hFG, hG, h2, hm, -, D, hD, hDd, -, hD0, hl, hC⟩ :=
      marks isOpen_univ (subset_univ _) (Nat.card J)
    have := hG.to_subtype
    have hi : ∀ a ∈ (univ : Set X), ∀ b, e b = e a → b = a := fun a _ b hb => e.injective hb
    refine ⟨e ∘ q, G, inferInstance, fun i => e ∘ D i, fun _ => .solid, m,
      e.continuous.comp hq.continuous, fun i => e.isOpenEmbedding.comp (hD i), fun i i' hii => ?_,
      fun z hz => ?_, ?_, ?_, fun b => (hl b).map e.continuous hi (subset_univ _),
      fun i hi => (hi rfl).elim, fun j => ?_⟩
    · show Disjoint (e ∘ D i '' _) (e ∘ D i' '' _)
      rw [image_comp, image_comp, disjoint_image_iff e.injective]
      exact (hDd hii).mono (image_subset_range _ _) (image_subset_range _ _)
    · obtain ⟨b, rfl⟩ := e.surjective z
      have hb : ∀ i, Sum.elim x ((↑) : G → X) i ≠ b := fun i hi =>
        hz i ⟨0, mem_ball_self one_pos, congrArg e ((hD0 i).trans hi)⟩
      exact (hreg b (fun hbF => hb (.inr ⟨b, hFG hbF⟩) rfl) fun j => hb (.inl j)).map e.continuous
        isOpen_univ (fun a _ => e.surjective a) (fun a b _ hab => e.injective hab) trivial
    · rwa [Nat.card_sum, Nat.card_coe_set_eq]
    · rwa [Nat.card_sum, Nat.card_coe_set_eq]
    · obtain ⟨C, hC⟩ := hC j
      exact ⟨C, hC.map hi (subset_univ _)⟩
  · obtain ⟨G, m, hFG, hG, h2, hm, hm2, D, hD, hDd, hDV, hD0, hl, hC⟩ :=
      marks (he.isOpenMap _ isOpen_ball) hFe (Nat.card J + 1)
    have := hG.to_subtype
    obtain ⟨κ, hκ, hκe, hκi⟩ := exists_collapse he
    have hκm : ∀ a (z : ℂ), κ a = z → a = e z := fun a z haz => by
      by_cases ha : a ∈ range e
      · obtain ⟨v, rfl⟩ := ha
        rw [hκe, OnePoint.coe_eq_coe] at haz
        rw [haz]
      · exact absurd ((hκi a ha).symm.trans haz) (OnePoint.infty_ne_coe z)
    have hi : ∀ a ∈ e '' ball 0 1, ∀ b, κ b = κ a → b = a := by
      rintro _ ⟨z, -, rfl⟩ b hb
      exact hκm b z (hb.trans (hκe z))
    have hE : IsOpenEmbedding fun z : ℂ => sphereInv z :=
      sphereInvHomeomorph.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
    obtain ⟨A', B', f, hA2, hB2, hf, hfr⟩ := exists_realisesOn_mobius o hw hwf hwi fun a ha => by
      have h1 : w a ∉ e '' ball 0 1 := hwe.subset ⟨a, ha, rfl⟩
      exact hreg _ (fun hF => h1 (hFe (.inl (.inl hF)))) fun j hj => h1 (hFe (.inl (.inr ⟨j, hj⟩)))
    -- the disc at infinity
    let E : ℂ → OnePoint ℂ := fun z => sphereInv z
    have hEi (O : Set ℂ) : E '' O = sphereInv '' ((↑) '' O : Set (OnePoint ℂ)) :=
      (image_image _ _ _).symm
    have hEb : E '' ball 0 1 = ((↑) '' closedBall (0 : ℂ) 1 : Set (OnePoint ℂ))ᶜ :=
      (hEi _).trans image_sphereInv_ball
    have hEc : E '' closedBall 0 1 = ((↑) '' ball (0 : ℂ) 1 : Set (OnePoint ℂ))ᶜ := by
      rw [hEi, ← compl_compl ((↑) '' closedBall (0 : ℂ) 1 : Set (OnePoint ℂ)),
        ← image_sphereInv_ball, image_compl_eq (f := sphereInv) sphereInvHomeomorph.bijective,
        image_image]
      simp [sphereInv_sphereInv]
    have hEs : E '' sphere 0 1 = ((↑) '' sphere (0 : ℂ) 1 : Set (OnePoint ℂ)) := by
      rw [← closedBall_sdiff_ball, image_sdiff hE.injective, image_sdiff OnePoint.coe_injective,
        hEb, hEc, compl_sdiff_compl]
    have hpre : κ ∘ q ⁻¹' (E '' closedBall 0 1) = q ⁻¹' (w '' {x | |x.2| ≤ 1}) := by
      rw [hEc, hwe]
      ext y
      refine not_congr ⟨?_, ?_⟩
      · rintro ⟨z, hz, hzy⟩
        exact ⟨z, hz, (hκm _ _ hzy.symm).symm⟩
      · rintro ⟨z, hz, hzy⟩
        exact ⟨z, hz, by rw [comp_apply, ← hzy, hκe]⟩
    have hpres : κ ∘ q ⁻¹' (E '' sphere 0 1) = q ⁻¹' range fun u => w (u, 1) := by
      rw [hEs]
      ext y
      constructor
      · rintro ⟨z, hz, hzy⟩
        let u : Circle := ⟨z, by simpa [Submonoid.unitSphere] using hz⟩
        exact ⟨u, (hw1 u).trans (hκm _ _ hzy.symm).symm⟩
      · rintro ⟨u, hu⟩
        exact ⟨u, by simp [u.norm_coe], (hκe u).symm.trans (congrArg κ ((hw1 u).symm.trans hu))⟩
    have hDo : ∀ i, IsOpenEmbedding (κ ∘ D i) := fun i =>
      .of_continuous_injective_isOpenMap (hκ.comp (hD i).continuous) (fun u v huv =>
        (hD i).injective (hi _ (hDV i (mem_range_self v)) _ huv)) fun O hO => by
        convert OnePoint.isOpenMap_coe _ (((hD i).isOpenMap O hO).preimage he.continuous) using 1
        rw [image_comp]
        ext a
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          obtain ⟨v, -, hv⟩ := hDV i (mem_range_self z)
          exact ⟨v, ⟨z, hz, hv.symm⟩, by rw [← hv, hκe]⟩
        · rintro ⟨v, ⟨z, hz, hv⟩, rfl⟩
          exact ⟨_, ⟨z, hz, hv⟩, hκe v⟩
    have hDE : ∀ i, Disjoint (E '' closedBall 0 1) (κ ∘ D i '' closedBall 0 1) := fun i => by
      rw [hEc]
      refine disjoint_compl_left.mono_right ?_
      rintro _ ⟨z, -, rfl⟩
      obtain ⟨v, hv, hvz⟩ := hDV i (mem_range_self z)
      exact ⟨v, hv, by rw [comp_apply, ← hvz, hκe]⟩
    have hDD : ∀ i i', i ≠ i' →
        Disjoint (κ ∘ D i '' closedBall 0 1) (κ ∘ D i' '' closedBall 0 1) := fun i i' hii => by
      rw [disjoint_left]
      rintro _ ⟨z, -, rfl⟩ ⟨z', -, hz'⟩
      exact disjoint_left.1 (hDd hii) (mem_range_self z)
        (hi _ (hDV i (mem_range_self z)) _ hz' ▸ mem_range_self z')
    refine ⟨κ ∘ q, Option G, inferInstance, Sum.elim (fun j => κ ∘ D (.inl j)) fun i =>
      i.elim E fun b => κ ∘ D (.inr b), fun i => i.elim (.node A' .solid B' .solid) fun _ => .solid,
      m, hκ.comp hq.continuous, ?_, ?_, fun z hz => ?_, ?_, ?_, ?_, ?_, fun j => ?_⟩
    · rintro (j | _ | b)
      exacts [hDo _, hE, hDo _]
    · rintro (j | _ | b) (j' | _ | b') hii
      exacts [hDD _ _ fun h => hii (congrArg _ (Sum.inl_injective h)), (hDE _).symm,
        hDD _ _ (by simp), hDE _, (hii rfl).elim, hDE _, hDD _ _ (by simp), (hDE _).symm,
        hDD _ _ fun h => hii (by rw [Sum.inr_injective h])]
    · have h1 : z ∉ E '' ball 0 1 := hz (.inr none)
      rw [hEb, notMem_compl_iff] at h1
      obtain ⟨v, -, rfl⟩ := h1
      have hv : ∀ i, Sum.elim x ((↑) : G → X) i ≠ e v := fun i hv => by
        have h2 : (v : OnePoint ℂ) ∈ κ ∘ D i '' ball 0 1 :=
          ⟨0, mem_ball_self one_pos, by rw [comp_apply, hD0, hv, hκe]⟩
        rcases i with j | b
        exacts [hz (.inl j) h2, hz (.inr (some b)) h2]
      have h2 := (hreg (e v) (fun hvF => hv (.inr ⟨_, hFG hvF⟩) rfl) fun j => hv (.inl j)).map hκ
        OnePoint.isOpen_range_coe (by rintro _ ⟨z, rfl⟩; exact ⟨e z, hκe z⟩) (by
          rintro a b ⟨z, hz⟩ hab
          rw [hκm a z hz.symm, hκm b z (hab.symm.trans hz.symm)]) ⟨v, (hκe v).symm⟩
      rwa [hκe] at h2
    · rw [Nat.card_sum, Finite.card_option, Nat.card_coe_set_eq]
      omega
    · rw [Nat.card_sum, Finite.card_option, Nat.card_coe_set_eq]
      exact fun h => hm (by omega)
    · rintro (_ | b)
      · refine ⟨⟨fun _ => ?_, trivial, fun _ => ?_, trivial⟩, f, ?_, ?_, fun h => nomatch h⟩
        · rw [hA2]
          norm_num
        · rw [hB2]
          norm_num
        · show Code.RealisesOn _ (κ ∘ q ⁻¹' (E '' closedBall 0 1)) f
          rwa [hpre]
        · exact hfr.trans hpres.symm
      · exact (hl b).map hκ hi (hDV _)
    · rintro (_ | b) hs
      · refine ⟨?_, A', B', hA2, hB2, rfl⟩
        rintro (_ | b') hs'
        exacts [rfl, (hs' rfl).elim]
      · exact (hs rfl).elim
    · obtain ⟨C, hC⟩ := hC j
      exact ⟨C, hC.map hi (hDV _)⟩

end FurtherProofs.GraphManifold
