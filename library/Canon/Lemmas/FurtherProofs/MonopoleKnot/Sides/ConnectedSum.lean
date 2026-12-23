/-
Connected sums of closed surfaces.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.EuclideanGluing
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Surface.StandardCup
import Canon.Lemmas.Surface.TypeUnion
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Connected sums of closed surfaces

Two closed surfaces without the centres of two discs are glued along the punctured discs by the
inversion in the unit circle.

## Main definitions and results

* `MonopoleKnot.Sides.IsConnectedSum a b jA jB`: the two surfaces in their connected sum.
* `MonopoleKnot.Sides.exists_isConnectedSum`: it exists.
* `MonopoleKnot.Sides.IsConnectedSum.isOfType`: its genus is the sum of their genera.
-/

open Set Metric Topology Function TopologicalSpace Surface
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

/-- The inversion of the plane in the unit circle. -/
abbrev invert : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  EuclideanGeometry.inversion 0 1

/-- The inversion is an involution. -/
theorem invert_invert (v : EuclideanSpace ℝ (Fin 2)) : invert (invert v) = v :=
  EuclideanGeometry.inversion_inversion 0 one_ne_zero v

/-- The inversion keeps the plane without the centre. -/
theorem invert_ne_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) : invert v ≠ 0 := fun h =>
  hv ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 h)

/-- The inversion inverts the norm. -/
theorem norm_invert (v : EuclideanSpace ℝ (Fin 2)) : ‖invert v‖ = ‖v‖⁻¹ := by
  simpa using EuclideanGeometry.dist_inversion_center (0 : EuclideanSpace ℝ (Fin 2)) v 1

/-- The inversion in the unit circle is a local diffeomorphism off the centre. -/
theorem isLocalDiffeomorphAt_invert {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ invert v := by
  have hs : ContMDiffOn (𝓡 2) (𝓡 2) ∞ invert ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun _ hx => (contDiffAt_const.inversion contDiffAt_const contDiffAt_id
      hx).contMDiffAt.contMDiffWithinAt
  exact ⟨{ toFun := invert
           invFun := invert
           source := {0}ᶜ
           target := {0}ᶜ
           map_source' := fun _ => invert_ne_zero
           map_target' := fun _ => invert_ne_zero
           left_inv' := fun x _ => invert_invert x
           right_inv' := fun x _ => invert_invert x
           open_source := isOpen_compl_singleton
           open_target := isOpen_compl_singleton
           contMDiffOn_toFun := hs
           contMDiffOn_invFun := hs }, hv, fun _ _ => rfl⟩

variable {A B F : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
  [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]
  [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- Every point of a surface is the centre of a disc in a given neighbourhood. -/
theorem exists_disc_subset [IsManifold (𝓡 2) ∞ A] {p : A} {U : Set A} (hU : U ∈ 𝓝 p) :
    ∃ a : EuclideanSpace ℝ (Fin 2) → A, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ a ∧ Injective a ∧
      a 0 = p ∧ range a ⊆ U := by
  obtain ⟨a, had, hai, rfl⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 2)) p
  obtain ⟨r, hr, hball⟩ :=
    Metric.mem_nhds_iff.1 (had.contMDiff.continuous.continuousAt.preimage_mem_nhds hU)
  let φ := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) r
  have hs : ∀ v, v ∈ φ.source := fun v => by simp [φ]
  refine ⟨a ∘ φ, fun v => IsLocalDiffeomorphAt.comp _ _ ((Manifold.partialDiffeomorphUnivBall
    (0 : EuclideanSpace ℝ (Fin 2)) hr).isLocalDiffeomorphAt _ _ ∞
      (by simp [Manifold.partialDiffeomorphUnivBall])) (had _),
    hai.comp fun v w h => φ.injOn (hs v) (hs w) h,
    congrArg a (OpenPartialHomeomorph.univBall_apply_zero 0 r),
    range_subset_iff.2 fun v => hball ?_⟩
  have := φ.map_source (hs v)
  rwa [OpenPartialHomeomorph.univBall_target _ hr] at this

/-- The plane `a` is a disc of the surface `A`, and `j` embeds `A` without its centre. -/
structure IsPunctured (a : EuclideanSpace ℝ (Fin 2) → A) (j : A → F) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ a
  injective : Injective a
  injOn : InjOn j {a 0}ᶜ
  isLocalDiffeomorphAt : ∀ x ≠ a 0, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ j x

/-- The surface `F` is the connected sum of `A` and `B`: they are parts of `F` without the centres
of the discs `a` and `b`, which the inversion in the unit circle glues to each other. -/
structure IsConnectedSum (a : EuclideanSpace ℝ (Fin 2) → A) (b : EuclideanSpace ℝ (Fin 2) → B)
    (jA : A → F) (jB : B → F) : Prop where
  left : IsPunctured a jA
  right : IsPunctured b jB
  cover : ∀ y, (∃ x ≠ a 0, jA x = y) ∨ ∃ x ≠ b 0, jB x = y
  eq_iff : ∀ x ≠ a 0, ∀ x' ≠ b 0, jA x = jB x' ↔ ∃ v ≠ 0, a (invert v) = x ∧ b v = x'

namespace IsPunctured

variable {a : EuclideanSpace ℝ (Fin 2) → A} {j : A → F}

/-- The disc is an open embedding. -/
theorem isOpenEmbedding (h : IsPunctured a j) : IsOpenEmbedding a :=
  .of_continuous_injective_isOpenMap h.isLocalDiffeomorph.contMDiff.continuous h.injective
    h.isLocalDiffeomorph.isOpenMap

/-- The second surface contains the first without an open disc. -/
theorem continuousOn (h : IsPunctured a j) : ContinuousOn j {a 0}ᶜ := fun x hx =>
  (h.isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt.continuousWithinAt

/-- A closed surface without an open disc, as a part of another space. -/
private theorem isOfType_piece [T2Space F] {k : ℕ} (h : IsPunctured a j) (hA : IsOfType A k 0 0) :
    IsOfType ↥(j '' (a '' ball 0 1)ᶜ) k 1 0 ∧
      ∀ y : ↥(j '' (a '' ball 0 1)ᶜ), (y : F) ∈ j '' (a '' sphere 0 1) → ¬ IsPlanarAt y := by
  obtain ⟨-, ⟨e⟩⟩ := hA.homeomorph_standard_of_isPlanarAt fun x => ⟨_, mem_chart_source _ x⟩
  have hao := h.isOpenEmbedding
  have := hA.compactSpace
  have := hA.t2Space
  have : CompactSpace ↥(a '' ball 0 1)ᶜ :=
    isCompact_iff_compactSpace.1 (hao.isOpenMap _ isOpen_ball).isClosed_compl.isCompact
  have hsub : (a '' ball 0 1)ᶜ ⊆ ({a 0}ᶜ : Set A) := fun x hx h0 =>
    hx ⟨0, mem_ball_self one_pos, h0.symm⟩
  have hf : IsClosedEmbedding fun x : ↥(a '' ball 0 1)ᶜ => j x :=
    ((h.continuousOn.mono hsub).domRestrict).isClosedEmbedding fun x y hxy =>
      Subtype.ext (h.injOn (hsub x.2) (hsub y.2) hxy)
  have hr : range (fun x : ↥(a '' ball 0 1)ᶜ => j x) = j '' (a '' ball 0 1)ᶜ :=
    (image_eq_range j _).symm
  let e' := hf.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  refine ⟨(isOfType_compl_image_ball e hao).of_homeomorph e', fun y ⟨x, hx, hxy⟩ hp => ?_⟩
  have hxS : x ∈ (a '' ball 0 1)ᶜ := by
    obtain ⟨v, hv, rfl⟩ := hx
    rw [mem_compl_iff, h.injective.mem_set_image, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hv]
    exact lt_irrefl _
  have hy : e' ⟨x, hxS⟩ = y := Subtype.ext hxy
  rw [← hy, isPlanarAt_homeomorph_iff] at hp
  have hset : (a '' ball 0 1)ᶜ = (⋃ _ : Fin 1, a '' ball 0 1)ᶜ := by rw [iUnion_const]
  refine (not_isPlanarAt_compl_iUnion_iff (fun x => ⟨_, mem_chart_source _ x⟩)
    (fun _ => hao.continuous) (Homeomorph.setCongr hset ⟨x, hxS⟩)).2 ?_
    ((isPlanarAt_homeomorph_iff _).2 hp)
  rw [iUnion_const]
  exact hx

end IsPunctured

namespace IsConnectedSum

variable {a : EuclideanSpace ℝ (Fin 2) → A} {b : EuclideanSpace ℝ (Fin 2) → B} {jA : A → F}
  {jB : B → F}

/-- The two surfaces may be exchanged. -/
theorem symm (h : IsConnectedSum a b jA jB) : IsConnectedSum b a jB jA where
  left := h.right
  right := h.left
  cover y := (h.cover y).symm
  eq_iff x hx x' hx' := by
    rw [eq_comm, h.eq_iff x' hx' x hx]
    constructor
    · rintro ⟨v, hv, rfl, rfl⟩
      exact ⟨invert v, invert_ne_zero hv, congrArg b (invert_invert v), rfl⟩
    · rintro ⟨v, hv, rfl, rfl⟩
      exact ⟨invert v, invert_ne_zero hv, congrArg a (invert_invert v), rfl⟩

/-- The punctured discs are glued by the inversion. -/
theorem apply_invert (h : IsConnectedSum a b jA jB) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    jA (a (invert v)) = jB (b v) :=
  (h.eq_iff _ (fun e => invert_ne_zero hv (h.left.injective e)) _
    fun e => hv (h.right.injective e)).2 ⟨v, hv, rfl, rfl⟩

/-- The two surfaces without open discs cover the sum. -/
theorem image_union_image (h : IsConnectedSum a b jA jB) :
    jA '' (a '' ball 0 1)ᶜ ∪ jB '' (b '' ball 0 1)ᶜ = univ := by
  have key : ∀ v ≠ 0, jB (b v) ∈ jA '' (a '' ball 0 1)ᶜ ∪ jB '' (b '' ball 0 1)ᶜ := by
    intro v hv
    rcases lt_or_ge ‖v‖ 1 with h1 | h1
    · refine Or.inl ⟨_, ?_, h.apply_invert hv⟩
      rw [mem_compl_iff, h.left.injective.mem_set_image, mem_ball_zero_iff, norm_invert, not_lt]
      exact (one_le_inv₀ (norm_pos_iff.2 hv)).2 h1.le
    · refine Or.inr ⟨_, ?_, rfl⟩
      rwa [mem_compl_iff, h.right.injective.mem_set_image, mem_ball_zero_iff, not_lt]
  refine eq_univ_of_forall fun y => ?_
  rcases h.cover y with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · by_cases hxa : x ∈ a '' ball 0 1
    · obtain ⟨v, -, rfl⟩ := hxa
      have hv : v ≠ 0 := fun e => hx (congrArg a e)
      have := key _ (invert_ne_zero hv)
      rwa [← h.apply_invert (invert_ne_zero hv), invert_invert] at this
    · exact Or.inl ⟨x, hxa, rfl⟩
  · by_cases hxb : x ∈ b '' ball 0 1
    · obtain ⟨v, -, rfl⟩ := hxb
      exact key v fun e => hx (congrArg b e)
    · exact Or.inr ⟨x, hxb, rfl⟩

/-- **The genus of a connected sum** is the sum of the genera. -/
theorem isOfType [T2Space F] (h : IsConnectedSum a b jA jB) {g k : ℕ} (hA : IsOfType A g 0 0)
    (hB : IsOfType B k 0 0) : IsOfType F (g + k) 0 0 := by
  obtain ⟨hA1, hA2⟩ := h.left.isOfType_piece hA
  obtain ⟨hB1, hB2⟩ := h.right.isOfType_piece hB
  have hz : ∀ z : Circle, circlePlane z ≠ 0 := fun z h => by
    simpa [h] using norm_circlePlane z
  have hb : ∀ z : Circle, b (circlePlane z) ≠ b 0 := fun z e => hz z (h.right.injective e)
  have hU := IsOfType.union_of_inter_eq_range (n₁ := 0) (n₂ := 0) hA1 hB1
    (γ := fun z => jB (b (circlePlane z)))
    (h.right.continuousOn.comp_continuous
      (h.right.isOpenEmbedding.continuous.comp continuous_circlePlane) hb)
    (fun z w e => injective_circlePlane (h.right.injective (h.right.injOn (hb z) (hb w) e)))
    ?_ (fun y hy => hA2 y ?_) (fun y hy => hB2 y ?_)
  · exact hU.of_homeomorph ((Homeomorph.setCongr h.image_union_image).trans (Homeomorph.Set.univ F))
  · ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, x', hx', e⟩
      obtain ⟨v, hv, rfl, rfl⟩ := (h.eq_iff x (fun e => hx ⟨0, mem_ball_self one_pos, e.symm⟩) x'
        fun e => hx' ⟨0, mem_ball_self one_pos, e.symm⟩).1 e.symm
      rw [mem_compl_iff, h.left.injective.mem_set_image, mem_ball_zero_iff, norm_invert,
        not_lt] at hx
      rw [mem_compl_iff, h.right.injective.mem_set_image, mem_ball_zero_iff, not_lt] at hx'
      obtain ⟨z, rfl⟩ : v ∈ range circlePlane := by
        rw [range_circlePlane, mem_sphere_zero_iff_norm]
        exact le_antisymm ((one_le_inv₀ (one_pos.trans_le hx')).1 hx) hx'
      exact ⟨z, e⟩
    · rintro ⟨z, rfl⟩
      refine ⟨⟨_, ?_, h.apply_invert (hz z)⟩, _, ?_, rfl⟩
      · rw [mem_compl_iff, h.left.injective.mem_set_image, mem_ball_zero_iff, norm_invert,
          norm_circlePlane, inv_one]
        exact lt_irrefl _
      · rw [mem_compl_iff, h.right.injective.mem_set_image, mem_ball_zero_iff, norm_circlePlane]
        exact lt_irrefl _
  · obtain ⟨z, hz'⟩ := hy
    refine ⟨_, ⟨invert (circlePlane z), ?_, rfl⟩, (h.apply_invert (hz z)).trans hz'⟩
    rw [mem_sphere_zero_iff_norm, norm_invert, norm_circlePlane, inv_one]
  · obtain ⟨z, hz'⟩ := hy
    exact ⟨_, ⟨circlePlane z, mem_sphere_zero_iff_norm.2 (norm_circlePlane z), rfl⟩, hz'⟩

end IsConnectedSum

/-- **Connected sums exist.** -/
theorem exists_isConnectedSum [IsManifold (𝓡 2) ∞ A] [T2Space A] [IsManifold (𝓡 2) ∞ B] [T2Space B]
    {a : EuclideanSpace ℝ (Fin 2) → A} (had : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ a)
    (hai : Injective a) {b : EuclideanSpace ℝ (Fin 2) → B}
    (hbd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ b) (hbi : Injective b) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F)
      (_ : IsManifold (𝓡 2) ∞ F) (_ : T2Space F) (jA : A → F) (jB : B → F),
      IsConnectedSum a b jA jB := by
  let R : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let M : Opens A := ⟨{a 0}ᶜ, isOpen_compl_singleton⟩
  let N : Opens B := ⟨{b 0}ᶜ, isOpen_compl_singleton⟩
  let U : Opens N := ⟨Subtype.val ⁻¹' range b, hbd.isOpen_range.preimage continuous_subtype_val⟩
  -- the punctured discs
  let α : R → M := fun v => ⟨a (invert v), fun h => invert_ne_zero v.2 (hai h)⟩
  let β : R → U := fun v => ⟨⟨b v, fun h => v.2 (hbi h)⟩, mem_range_self _⟩
  have hαd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ α := fun v =>
    Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val M (α v))
      (IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
        (Manifold.isLocalDiffeomorph_subtype_val R v) (isLocalDiffeomorphAt_invert v.2)) (had _))
  have hβd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ β := fun v =>
    Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val U (β v))
      (Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
        (Manifold.isLocalDiffeomorph_subtype_val N (β v))
        (IsLocalDiffeomorphAt.comp _ _ (Manifold.isLocalDiffeomorph_subtype_val R v) (hbd _)))
  have hαi : Injective α := fun v w h => Subtype.ext (by
    rw [← invert_invert v, hai (congrArg Subtype.val h), invert_invert])
  have hβb : Bijective β := by
    refine ⟨fun v w h => Subtype.ext (hbi (congrArg (fun x : U => ((x : N) : B)) h)), ?_⟩
    rintro ⟨x, v, hv⟩
    exact ⟨⟨v, fun h => x.2 (hv.symm.trans (congrArg b h))⟩, Subtype.ext (Subtype.ext hv)⟩
  let σ : U → M := α ∘ (Equiv.ofBijective β hβb).symm
  have hσ : ∀ v, σ (β v) = α v := fun v => congrArg α (Equiv.ofBijective_symm_apply_apply β hβb v)
  have hclA : ∀ {r : ℝ}, IsClosed (a '' closedBall 0 r) := fun {r} =>
    ((isCompact_closedBall _ r).image had.contMDiff.continuous).isClosed
  have hclB : ∀ {r : ℝ}, IsClosed (b '' closedBall 0 r) := fun {r} =>
    ((isCompact_closedBall _ r).image hbd.contMDiff.continuous).isClosed
  have hsep : ∀ (x : M) (y : N), x ∉ range σ → y ∉ U → ∃ (P : Set M) (Q : Set N),
      IsOpen P ∧ IsOpen Q ∧ x ∈ P ∧ y ∈ Q ∧ ∀ z : U, (z : N) ∈ Q → σ z ∉ P := by
    refine fun x y hx hy => ⟨Subtype.val ⁻¹' (a '' closedBall 0 1)ᶜ,
      Subtype.val ⁻¹' (b '' closedBall 0 1)ᶜ, hclA.isOpen_compl.preimage continuous_subtype_val,
      hclB.isOpen_compl.preimage continuous_subtype_val, ?_, ?_, fun z hz hP => ?_⟩
    · rintro ⟨v, -, hv⟩
      have hv0 : v ≠ 0 := fun h => x.2 (by rw [← hv, h]; rfl)
      exact hx ⟨β ⟨invert v, invert_ne_zero hv0⟩, (hσ _).trans
        (Subtype.ext ((congrArg a (invert_invert v)).trans hv))⟩
    · rintro ⟨v, -, hv⟩
      exact hy ⟨v, hv⟩
    · obtain ⟨v, rfl⟩ := hβb.2 z
      rw [hσ] at hP
      refine hP ⟨invert v, ?_, rfl⟩
      have h1 : 1 < ‖(v : EuclideanSpace ℝ (Fin 2))‖ :=
        not_le.1 fun h => hz ⟨v, mem_closedBall_zero_iff.2 h, rfl⟩
      rw [mem_closedBall_zero_iff, norm_invert]
      exact inv_le_one_of_one_le₀ h1.le
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
  have : Nonempty N := ⟨β ⟨v₀, hv₀⟩⟩
  obtain ⟨F, _, _, _, _, ja, jb, hja, hjb, hjad, hjbd, hcov, hglue, -⟩ :=
    GaugeAnalysis.Closure.exists_euclideanGluing (I := 𝓡 2) (J := 𝓡 2) (n := 2) (by simp) (by simp) U σ
      (hαi.comp (Equiv.injective _)) (fun x => by
        obtain ⟨v, rfl⟩ := hβb.2 x
        exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hβd v) (hαd v)
          (Filter.Eventually.of_forall hσ)) hsep
  -- the maps are used off the centres only
  let jA : A → F := extend Subtype.val ja fun _ => jb (Classical.arbitrary N)
  let jB : B → F := extend Subtype.val jb fun _ => jb (Classical.arbitrary N)
  have hA : ∀ x : M, jA x = ja x := fun x => Subtype.val_injective.extend_apply _ _ x
  have hB : ∀ x : N, jB x = jb x := fun x => Subtype.val_injective.extend_apply _ _ x
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, jA, jB,
    ⟨had, hai, fun x hx y hy h => ?_, fun x hx => ?_⟩,
    ⟨hbd, hbi, fun x hx y hy h => ?_, fun x hx => ?_⟩, fun y => ?_, fun x hx x' hx' => ?_⟩
  · exact congrArg Subtype.val (hja.injective ((hA ⟨x, hx⟩).symm.trans (h.trans (hA ⟨y, hy⟩))))
  · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (Manifold.isLocalDiffeomorph_subtype_val M ⟨x, hx⟩) (hjad ⟨x, hx⟩)
      (Filter.Eventually.of_forall hA)
  · exact congrArg Subtype.val (hjb.injective ((hB ⟨x, hx⟩).symm.trans (h.trans (hB ⟨y, hy⟩))))
  · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (Manifold.isLocalDiffeomorph_subtype_val N ⟨x, hx⟩) (hjbd ⟨x, hx⟩)
      (Filter.Eventually.of_forall hB)
  · rcases hcov.symm.subset (mem_univ y) with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact Or.inl ⟨x, x.2, hA x⟩
    · exact Or.inr ⟨x, x.2, hB x⟩
  · rw [hA ⟨x, hx⟩, hB ⟨x', hx'⟩, hglue]
    constructor
    · rintro ⟨hU, h⟩
      obtain ⟨v, hv⟩ := hβb.2 ⟨⟨x', hx'⟩, hU⟩
      rw [← hv, hσ] at h
      exact ⟨v, v.2, congrArg Subtype.val h, congrArg (fun x : U => ((x : N) : B)) hv⟩
    · rintro ⟨v, hv, rfl, rfl⟩
      exact ⟨mem_range_self v, hσ ⟨v, hv⟩⟩

end FurtherProofs.MonopoleKnot.Sides
