import Canon.Lemmas.Links.Proofs.Heegaard.Admissible
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Examples.TorusSystem

/-!
# Two parallel circles on the torus

An alpha and a beta circle on the torus that are parallel and disjoint, with one base point, form
a pointed Heegaard diagram without a generator. The annulus between them that has no base point is
a periodic domain.
-/

noncomputable section

open Set Function
open Canon Canon.Floer.Heegaard CurveSystem Canon.Floer.Heegaard.Examples
open scoped Manifold ContDiff Topology

namespace Published.Links.Heegaard

/-- The circle on the torus on which the second coordinate has a given value. -/
def circleAt (c : ℝ) : Set T2 := {x | x 1 = (c : UnitAddCircle)}

theorem quot_mem_circleAt {c : ℝ} {y : E2} : FlatTorus.quot y ∈ circleAt c ↔
    ∃ n : ℤ, y 1 = c + n := by
  show (y 1 : UnitAddCircle) = c ↔ _
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine exists_congr fun n => ?_
  rw [zsmul_one]
  constructor <;> intro h <;> linarith

theorem compl_circleAt (c : ℝ) :
    (circleAt c)ᶜ = FlatTorus.quot '' {y : E2 | y 1 ∈ Ioo c (c + 1)} := by
  refine Set.ext fun x => ⟨fun hx => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := FlatTorus.isOpenQuotientMap_quot.surjective x
    rw [mem_compl_iff, quot_mem_circleAt] at hx
    refine ⟨y - EuclideanSpace.single 1 (⌊y 1 - c⌋ : ℝ), ⟨?_, ?_⟩,
      FlatTorus.quot_eq_iff.2 fun l => ?_⟩
    · have h1 := Int.floor_le (y 1 - c)
      have h2 : (⌊y 1 - c⌋ : ℝ) ≠ y 1 - c := fun h => hx ⟨⌊y 1 - c⌋, by linarith⟩
      have := lt_of_le_of_ne h1 h2
      simp; linarith
    · have := Int.lt_floor_add_one (y 1 - c)
      simp; linarith
    · by_cases hl : l = 1
      · exact ⟨-⌊y 1 - c⌋, by simp [hl, ← sub_eq_add_neg]⟩
      · exact ⟨0, by simp [hl]⟩
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩ h
    obtain ⟨n, hn⟩ := quot_mem_circleAt.1 h
    have h3 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
    have h4 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    omega

theorem isPreconnected_compl_circleAt (c : ℝ) : IsPreconnected (circleAt c)ᶜ := by
  rw [compl_circleAt]
  exact isPreconnected_image_of_convex
    ((convex_Ioo c (c + 1)).linear_preimage
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).toLinearMap)

theorem exists_circle_circleAt (c : ℝ) : ∃ f : Circle → T2,
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = circleAt c :=
  ⟨_, isSmoothEmbedding_axisCircle !₂[0, c] 0, by
    rw [range_axisCircle]
    exact Set.ext fun x => by simp [circleAt, FlatTorus.quot, Fin.forall_fin_two]⟩

theorem disjoint_circleAt : Disjoint (circleAt 0) (circleAt (1 / 2)) := by
  refine Set.disjoint_left.2 fun x h h' => ?_
  obtain ⟨y, rfl⟩ := FlatTorus.isOpenQuotientMap_quot.surjective x
  obtain ⟨n, hn⟩ := quot_mem_circleAt.1 h
  obtain ⟨n', hn'⟩ := quot_mem_circleAt.1 h'
  have h1 : (2 * n : ℤ) = 2 * n' + 1 := by exact_mod_cast (by linarith : (2 * n : ℝ) = 2 * n' + 1)
  omega

/-- Two parallel circles on the torus and a base point off them. -/
def parallelSystem : CurveSystem T2 1 1 :=
  ⟨fun _ => circleAt 0, fun _ => circleAt (1 / 2), fun _ => FlatTorus.quot !₂[0, 1 / 4]⟩

theorem alphaUnion_parallelSystem : parallelSystem.alphaUnion = circleAt 0 := iUnion_const _

theorem betaUnion_parallelSystem : parallelSystem.betaUnion = circleAt (1 / 2) := iUnion_const _

theorem crossings_parallelSystem : parallelSystem.crossings = ∅ := by
  rw [crossings, alphaUnion_parallelSystem, betaUnion_parallelSystem]
  exact disjoint_circleAt.inter_eq

/-- The part of the torus on which the second coordinate is between two values. -/
def annulus (a b : ℝ) : Set T2 := FlatTorus.quot '' {y : E2 | y 1 ∈ Ioo a b}

theorem isOpen_annulus (a b : ℝ) : IsOpen (annulus a b) :=
  FlatTorus.isOpenQuotientMap_quot.isOpenMap _
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))

theorem complement_parallelSystem :
    parallelSystem.complement = annulus 0 (1 / 2) ∪ annulus (1 / 2) 1 := by
  rw [complement, alphaUnion_parallelSystem, betaUnion_parallelSystem, compl_union]
  refine Set.ext fun x => ⟨fun ⟨h, h'⟩ => ?_, fun h => ?_⟩
  · rw [compl_circleAt] at h
    obtain ⟨y, ⟨h1, h2⟩, rfl⟩ := h
    rw [zero_add] at h2
    rcases lt_trichotomy (y 1) (1 / 2) with h3 | h3 | h3
    · exact .inl ⟨y, ⟨h1, h3⟩, rfl⟩
    · exact absurd (quot_mem_circleAt.2 ⟨0, by simp [h3]⟩) h'
    · exact .inr ⟨y, ⟨h3, h2⟩, rfl⟩
  · have key : ∀ y : E2, 0 < y 1 → y 1 < 1 → y 1 ≠ 1 / 2 →
        FlatTorus.quot y ∈ (circleAt 0)ᶜ ∩ (circleAt (1 / 2))ᶜ := by
      intro y h1 h2 h3
      refine ⟨compl_circleAt 0 ▸ ⟨y, ⟨h1, by linarith⟩, rfl⟩, fun h => ?_⟩
      obtain ⟨n, hn⟩ := quot_mem_circleAt.1 h
      have h4 : (-1 : ℤ) < n := by exact_mod_cast (by linarith : (-1 : ℝ) < n)
      have h5 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
      obtain rfl : n = 0 := by omega
      exact h3 (by simpa using hn)
    rcases h with ⟨y, ⟨h1, h2⟩, rfl⟩ | ⟨y, ⟨h1, h2⟩, rfl⟩
    · exact key y h1 (by linarith) h2.ne
    · exact key y (by linarith) h2 h1.ne'

theorem disjoint_annulus : Disjoint (annulus 0 (1 / 2)) (annulus (1 / 2) 1) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨y, ⟨h1, h2⟩, rfl⟩ ⟨y', ⟨h1', h2'⟩, h⟩
  obtain ⟨n, hn⟩ := FlatTorus.quot_eq_iff.1 h 1
  have h4 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
  have h5 : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
  omega

theorem base_mem_annulus (i : Fin 1) : parallelSystem.base i ∈ annulus 0 (1 / 2) :=
  ⟨_, by constructor <;> norm_num, rfl⟩

theorem base_mem_complement_parallelSystem (i : Fin 1) :
    parallelSystem.base i ∈ parallelSystem.complement :=
  complement_parallelSystem ▸ .inl (base_mem_annulus i)

theorem existsUnique_base_parallelSystem {c : ℝ} (hc : parallelSystem.complement ⊆ (circleAt c)ᶜ)
    {z : T2} (hz : z ∈ (circleAt c)ᶜ) :
    ∃! i, parallelSystem.base i ∈ connectedComponentIn (circleAt c)ᶜ z := by
  rw [(isPreconnected_compl_circleAt c).connectedComponentIn hz]
  exact ⟨0, hc (base_mem_complement_parallelSystem 0), fun _ _ => Subsingleton.elim _ _⟩

/-- The torus with two parallel circles and a base point, as a pointed Heegaard diagram. -/
def parallelDiagram : Canon.Floer.Heegaard.PointedHeegaardDiagram where
  surface := T2
  orientation := FlatTorus.orientation 2
  genus := 1
  numBasepoints := 1
  isSurfaceOfGenus := isSurfaceOfType_flatTorus
  numBasepoints_pos := one_pos
  curves := parallelSystem
  alpha_circle _ := exists_circle_circleAt 0
  beta_circle _ := exists_circle_circleAt (1 / 2)
  alpha_disjoint i j h := absurd (Subsingleton.elim (α := Fin 1) i j) h
  beta_disjoint i j h := absurd (Subsingleton.elim (α := Fin 1) i j) h
  isTransverse p hp := absurd hp (crossings_parallelSystem ▸ notMem_empty p)
  base_mem_complement := base_mem_complement_parallelSystem
  existsUnique_base_alpha z hz := by
    rw [alphaUnion_parallelSystem] at hz ⊢
    exact existsUnique_base_parallelSystem (fun x hx => alphaUnion_parallelSystem ▸
      ((mem_complement_iff true).1 hx).1) hz
  existsUnique_base_beta z hz := by
    rw [betaUnion_parallelSystem] at hz ⊢
    exact existsUnique_base_parallelSystem (fun x hx => betaUnion_parallelSystem ▸
      ((mem_complement_iff true).1 hx).2) hz

attribute [local instance] Canon.Floer.Heegaard.PointedHeegaardDiagram.topologicalSpace
  Canon.Floer.Heegaard.PointedHeegaardDiagram.compactSpace
  Canon.Floer.Heegaard.PointedHeegaardDiagram.t2Space
  Canon.Floer.Heegaard.PointedHeegaardDiagram.chartedSpace
  Canon.Floer.Heegaard.PointedHeegaardDiagram.isManifold

theorem isEmpty_generator_parallelDiagram : IsEmpty parallelDiagram.curves.Generator := ⟨fun x => by
  obtain ⟨σ, hσ⟩ := x.exists_perm
  have h : x.point (0 : Fin 1) ∈ parallelSystem.crossings :=
    ⟨mem_iUnion.2 ⟨_, (hσ _).1⟩, mem_iUnion.2 ⟨_, (hσ _).2⟩⟩
  rw [crossings_parallelSystem] at h
  exact h⟩

theorem not_isAdmissible_parallelDiagram : ¬parallelDiagram.IsAdmissible := by
  intro h
  have hq : FlatTorus.quot !₂[0, 3 / 4] ∈ annulus (1 / 2) 1 :=
    ⟨_, by constructor <;> norm_num, rfl⟩
  have hqc : FlatTorus.quot !₂[0, 3 / 4] ∈ parallelSystem.complement :=
    complement_parallelSystem ▸ .inr hq
  set R : parallelSystem.Region := ConnectedComponents.mk ⟨_, hqc⟩
  have hR : ∀ i, ConnectedComponents.mk ⟨parallelSystem.base i,
      base_mem_complement_parallelSystem i⟩ ≠ R := by
    intro i hi
    rw [ConnectedComponents.coe_eq_coe'] at hi
    obtain ⟨_, -, hx⟩ := isPreconnected_connectedComponent.image Subtype.val
      continuous_subtype_val.continuousOn _ _ (isOpen_annulus 0 (1 / 2)) (isOpen_annulus (1 / 2) 1)
      (by rintro _ ⟨x, -, rfl⟩; exact complement_parallelSystem ▸ x.2)
      ⟨_, ⟨_, hi, rfl⟩, base_mem_annulus i⟩ ⟨_, ⟨_, mem_connectedComponent, rfl⟩, hq⟩
    exact Set.disjoint_left.1 disjoint_annulus hx.1 hx.2
  have h0 : parallelSystem.regionChain R = 0 := h _
    ⟨fun p hp => absurd hp (crossings_parallelSystem ▸ notMem_empty p), fun i => by
      show parallelSystem.mult (parallelSystem.regionChain R) (parallelSystem.base i) = 0
      rw [mult, dif_pos (base_mem_complement_parallelSystem i)]
      exact if_neg (hR i)⟩ fun R' => by
        show 0 ≤ parallelSystem.regionChain R R'
        unfold regionChain
        split_ifs <;> simp
  have := congrFun h0 R
  simp [regionChain] at this

/-- The combinatorial diagram of two parallel circles on the torus is admissible, as it has no
generator, but the diagram has a periodic domain with no negative coefficient. -/
theorem exists_isAdmissible_code_not_isAdmissible :
    ∃ (D : Canon.Floer.Heegaard.PointedHeegaardDiagram) (F : D.curves.CurveFrame D.orientation),
      (∀ [DecidableEq (code D F).Point], (code D F).IsAdmissible) ∧ ¬D.IsAdmissible := by
  obtain ⟨F⟩ := nonempty_curveFrame parallelDiagram
  exact ⟨_, F, (isAdmissible_code_iff _ F).2 (.inl isEmpty_generator_parallelDiagram),
    not_isAdmissible_parallelDiagram⟩

end Published.Links.Heegaard

end
