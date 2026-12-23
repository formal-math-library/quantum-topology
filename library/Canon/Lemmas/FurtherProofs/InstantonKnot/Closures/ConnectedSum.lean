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

A smooth closed surface `A` of genus `g` without a point is an open part of a smooth closed surface
of genus `g + h`: a disc about the point is glued, by the inversion in the unit circle, to a disc in
a surface `B` of genus `h`.

## Main results

* `InstantonKnot.exists_connectedSum`: the surface of genus `g + h`.
-/

open Set Metric Topology Function TopologicalSpace Surface
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The inversion in the unit circle is a local diffeomorphism off the centre. -/
private theorem isLocalDiffeomorphAt_inversion {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (EuclideanGeometry.inversion 0 1) v := by
  have hne : MapsTo (EuclideanGeometry.inversion 0 1) {0}ᶜ
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := fun _ hx h =>
    hx ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 h)
  have hs : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (EuclideanGeometry.inversion 0 1)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) := fun _ hx =>
    (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hx).contMDiffAt.contMDiffWithinAt
  have hi := EuclideanGeometry.inversion_inversion (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero
  exact ⟨{ toFun := EuclideanGeometry.inversion 0 1
           invFun := EuclideanGeometry.inversion 0 1
           source := {0}ᶜ
           target := {0}ᶜ
           map_source' := hne
           map_target' := hne
           left_inv' := fun x _ => hi x
           right_inv' := fun x _ => hi x
           open_source := isOpen_compl_singleton
           open_target := isOpen_compl_singleton
           contMDiffOn_toFun := hs
           contMDiffOn_invFun := hs }, hv, fun _ _ => rfl⟩

/-- A closed surface without an open disc, as a part of another space. -/
private theorem isOfType_piece {X F : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace F]
    {k : ℕ} (e : X ≃ₜ standard k) {D : EuclideanSpace ℝ (Fin 2) → X} (hD : IsOpenEmbedding D)
    {M : Opens X} (hM : (D '' ball 0 1)ᶜ ⊆ (M : Set X)) {j : M → F} (hj : IsEmbedding j) :
    IsOfType ↥(j '' {x | (x : X) ∉ D '' ball 0 1}) k 1 0 ∧
      ∀ y : ↥(j '' {x | (x : X) ∉ D '' ball 0 1}),
        (y : F) ∈ j '' {x | (x : X) ∈ D '' sphere 0 1} → ¬ IsPlanarAt y := by
  have hf : IsEmbedding (j ∘ inclusion hM) := hj.comp (IsEmbedding.inclusion hM)
  have hr : range (j ∘ inclusion hM) = j '' {x | (x : X) ∉ D '' ball 0 1} := by
    rw [range_comp, range_inclusion]
    rfl
  let e' := hf.toHomeomorph.trans (Homeomorph.setCongr hr)
  refine ⟨(isOfType_compl_image_ball e hD).of_homeomorph e', fun y ⟨x, hx, hxy⟩ hp => ?_⟩
  have hxS : (x : X) ∈ (D '' ball 0 1)ᶜ := by
    obtain ⟨v, hv, hvx⟩ := hx
    rw [← hvx, mem_compl_iff, hD.injective.mem_set_image, mem_ball_zero_iff,
      mem_sphere_zero_iff_norm.1 hv]
    exact lt_irrefl _
  have hy : e' ⟨x, hxS⟩ = y := Subtype.ext hxy
  rw [← hy, isPlanarAt_homeomorph_iff] at hp
  have hset : (D '' ball 0 1)ᶜ = (⋃ _ : Fin 1, D '' ball 0 1)ᶜ := by rw [iUnion_const]
  refine (not_isPlanarAt_compl_iUnion_iff (fun x => (isPlanarAt_homeomorph_iff e).1
    (StandardModel.exists_chart k (e x))) (fun _ => hD.continuous)
    (Homeomorph.setCongr hset ⟨x, hxS⟩)).2 ?_ ((isPlanarAt_homeomorph_iff _).2 hp)
  rw [iUnion_const]
  exact hx

variable {A B : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
  [IsManifold (𝓡 2) ∞ A] [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]
  [IsManifold (𝓡 2) ∞ B] {g h : ℕ}

/-- **Connected sums.**  A closed surface of genus `g` without a point is an open part of a closed
surface of genus `g + h`. -/
theorem exists_connectedSum (hA : IsOfType A g 0 0) (hB : IsOfType B h 0 0) (p : A) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F)
      (_ : IsManifold (𝓡 2) ∞ F) (J : A → F), IsOfType F (g + h) 0 0 ∧ InjOn J {p}ᶜ ∧
      ∀ x ≠ p, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ J x := by
  obtain ⟨-, ⟨eA⟩⟩ := hA.homeomorph_standard_of_isPlanarAt fun x => ⟨_, mem_chart_source _ x⟩
  obtain ⟨-, ⟨eB⟩⟩ := hB.homeomorph_standard_of_isPlanarAt fun x => ⟨_, mem_chart_source _ x⟩
  have : T2Space A := eA.symm.t2Space
  have : T2Space B := eB.symm.t2Space
  obtain ⟨a, had, hai, rfl⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 2)) p
  obtain ⟨b, hbd, hbi, -⟩ :=
    Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 2)) hB.nonempty.some
  let E := EuclideanSpace ℝ (Fin 2)
  let ι : E → E := EuclideanGeometry.inversion 0 1
  have hι0 : ∀ {v}, v ≠ 0 → ι v ≠ 0 := fun hv h =>
    hv ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 h)
  have hιι : ∀ v, ι (ι v) = v := EuclideanGeometry.inversion_inversion 0 one_ne_zero
  have hιn : ∀ v, ‖ι v‖ = ‖v‖⁻¹ := fun v => by
    simpa using EuclideanGeometry.dist_inversion_center (0 : E) v 1
  let R : Opens E := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let M : Opens A := ⟨{a 0}ᶜ, isOpen_compl_singleton⟩
  let N : Opens B := ⟨{b 0}ᶜ, isOpen_compl_singleton⟩
  let U : Opens N := ⟨Subtype.val ⁻¹' range b, hbd.isOpen_range.preimage continuous_subtype_val⟩
  -- the punctured discs
  let α : R → M := fun v => ⟨a (ι v), fun h => hι0 v.2 (hai h)⟩
  let β : R → U := fun v => ⟨⟨b v, fun h => v.2 (hbi h)⟩, mem_range_self _⟩
  have hαd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ α := fun v =>
    Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val M (α v))
      (IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
        (Manifold.isLocalDiffeomorph_subtype_val R v) (isLocalDiffeomorphAt_inversion v.2)) (had _))
  have hβd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ β := fun v =>
    Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val U (β v))
      (Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
        (Manifold.isLocalDiffeomorph_subtype_val N (β v))
        (IsLocalDiffeomorphAt.comp _ _ (Manifold.isLocalDiffeomorph_subtype_val R v) (hbd _)))
  have hαi : Injective α := fun v w h => Subtype.ext (by
    rw [← hιι v, hai (congrArg Subtype.val h), hιι])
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
      exact hx ⟨β ⟨ι v, hι0 hv0⟩, (hσ _).trans (Subtype.ext ((congrArg a (hιι v)).trans hv))⟩
    · rintro ⟨v, -, hv⟩
      exact hy ⟨v, hv⟩
    · obtain ⟨v, rfl⟩ := hβb.2 z
      rw [hσ] at hP
      refine hP ⟨ι v, ?_, rfl⟩
      have h1 : 1 < ‖(v : E)‖ := not_le.1 fun h => hz ⟨v, mem_closedBall_zero_iff.2 h, rfl⟩
      rw [mem_closedBall_zero_iff, hιn]
      exact inv_le_one_of_one_le₀ h1.le
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have : Nonempty N := ⟨β ⟨v₀, hv₀⟩⟩
  obtain ⟨F, _, _, _, _, ja, jb, hja, hjb, hjad, -, hcov, hglue, -⟩ :=
    GaugeAnalysis.Closure.exists_euclideanGluing (I := 𝓡 2) (J := 𝓡 2) (n := 2) (by simp) (by simp) U σ
      (hαi.comp (Equiv.injective _)) (fun x => by
        obtain ⟨v, rfl⟩ := hβb.2 x
        exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hβd v) (hαd v)
          (Filter.Eventually.of_forall hσ)) hsep
  have hab : ∀ v : R, ja (α v) = jb (β v) := fun v => (hglue _ _).2 ⟨(β v).2, hσ v⟩
  -- the pieces meet in a circle
  have hao := IsOpenEmbedding.of_continuous_injective_isOpenMap had.contMDiff.continuous hai
    had.isOpenMap
  have hbo := IsOpenEmbedding.of_continuous_injective_isOpenMap hbd.contMDiff.continuous hbi
    hbd.isOpenMap
  obtain ⟨hA1, hA2⟩ := isOfType_piece eA hao (M := M)
    (fun x hx h => hx ⟨0, mem_ball_self one_pos, h.symm⟩) hja.isEmbedding
  obtain ⟨hB1, hB2⟩ := isOfType_piece eB hbo (M := N)
    (fun x hx h => hx ⟨0, mem_ball_self one_pos, h.symm⟩) hjb.isEmbedding
  have hz : ∀ z : Circle, circlePlane z ≠ 0 := fun z h => by
    simpa [h] using norm_circlePlane z
  have hιz : ∀ z : Circle, ‖ι (circlePlane z)‖ = 1 := fun z => by
    rw [hιn, norm_circlePlane, inv_one]
  have hsphere {X : Type} [TopologicalSpace X] {d : E → X} (hd : Injective d) {v : E} :
      d v ∉ d '' ball 0 1 ↔ 1 ≤ ‖v‖ := by
    rw [hd.mem_set_image, mem_ball_zero_iff, not_lt]
  have hU := IsOfType.union_of_inter_eq_range (n₁ := 0) (n₂ := 0) hA1 hB1
    (γ := fun z => jb (β ⟨circlePlane z, hz z⟩))
    (hjb.continuous.comp (continuous_subtype_val.comp
      (hβd.contMDiff.continuous.comp (continuous_circlePlane.subtype_mk _))))
    (fun z w h => injective_circlePlane (congrArg Subtype.val
      (hβb.1 (Subtype.ext (hjb.injective h)))))
    (by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, x', hx', h⟩
        obtain ⟨h1, rfl⟩ := (hglue _ _).1 h.symm
        obtain ⟨v, hv⟩ := hβb.2 ⟨x', h1⟩
        obtain rfl : (β v : N) = x' := congrArg Subtype.val hv
        rw [hσ] at hx
        have h2 := (hsphere hai).1 hx
        have h3 : 1 ≤ ‖(v : E)‖ := (hsphere hbi).1 hx'
        rw [hιn] at h2
        obtain ⟨z, hz'⟩ : (v : E) ∈ range circlePlane := by
          rw [range_circlePlane, mem_sphere_zero_iff_norm]
          exact le_antisymm ((one_le_inv₀ (one_pos.trans_le h3)).1 h2) h3
        exact ⟨z, (congrArg (fun w : R => jb (β w)) (Subtype.ext hz')).trans h⟩
      · rintro ⟨z, rfl⟩
        refine ⟨⟨α ⟨circlePlane z, hz z⟩, ?_, hab _⟩, β ⟨circlePlane z, hz z⟩, ?_, rfl⟩
        · exact (hsphere hai).2 (hιz z).ge
        · exact (hsphere hbi).2 (norm_circlePlane z).ge)
    (by
      rintro ⟨_, hy⟩ ⟨z, rfl⟩
      refine hA2 _ ⟨_, ⟨_, ?_, rfl⟩, hab _⟩
      exact mem_sphere_zero_iff_norm.2 (hιz z))
    (by
      rintro ⟨_, hy⟩ ⟨z, rfl⟩
      refine hB2 _ ⟨_, ⟨_, ?_, rfl⟩, rfl⟩
      exact mem_sphere_zero_iff_norm.2 (norm_circlePlane z))
  have hcover : ∀ v : R, ja (α v) ∈ ja '' {x | (x : A) ∉ a '' ball 0 1} ∪
      jb '' {x | (x : B) ∉ b '' ball 0 1} := fun v => by
    rcases le_total 1 ‖(v : E)‖ with h | h
    · exact Or.inr ⟨β v, (hsphere hbi).2 h, (hab v).symm⟩
    · refine Or.inl ⟨α v, (hsphere hai).2 ?_, rfl⟩
      rw [hιn]
      exact (one_le_inv₀ (norm_pos_iff.2 v.2)).2 h
  have hall : ja '' {x | (x : A) ∉ a '' ball 0 1} ∪ jb '' {x | (x : B) ∉ b '' ball 0 1} = univ := by
    refine eq_univ_of_forall fun y => ?_
    rcases hcov.symm.subset (mem_univ y) with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · by_cases hx : (x : A) ∈ a '' ball 0 1
      · obtain ⟨v, -, hv⟩ := hx
        have hv0 : v ≠ 0 := fun h => x.2 (hv.symm.trans (congrArg a h))
        have := hcover ⟨ι v, hι0 hv0⟩
        rwa [show α ⟨ι v, hι0 hv0⟩ = x from Subtype.ext ((congrArg a (hιι v)).trans hv)] at this
      · exact Or.inl ⟨x, hx, rfl⟩
    · by_cases hx : (x : B) ∈ b '' ball 0 1
      · obtain ⟨v, -, hv⟩ := hx
        have hv0 : v ≠ 0 := fun h => x.2 (hv.symm.trans (congrArg b h))
        have := hcover ⟨v, hv0⟩
        rwa [hab, show (β ⟨v, hv0⟩ : N) = x from Subtype.ext hv] at this
      · exact Or.inr ⟨x, hx, rfl⟩
  have hJ : ∀ x : M, extend Subtype.val ja (fun _ => jb (Classical.arbitrary N)) x = ja x :=
    fun x => Subtype.val_injective.extend_apply _ _ x
  refine ⟨F, inferInstance, inferInstance, inferInstance,
    extend Subtype.val ja fun _ => jb (Classical.arbitrary N),
    hU.of_homeomorph ((Homeomorph.setCongr hall).trans (Homeomorph.Set.univ F)),
    fun x hx y hy h => ?_, fun x hx => ?_⟩
  · exact congrArg Subtype.val (hja.injective ((hJ ⟨x, hx⟩).symm.trans (h.trans (hJ ⟨y, hy⟩))))
  · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (Manifold.isLocalDiffeomorph_subtype_val M ⟨x, hx⟩) (hjad ⟨x, hx⟩)
      (Filter.Eventually.of_forall hJ)

end FurtherProofs.InstantonKnot
