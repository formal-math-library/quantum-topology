/-
Disjoint unions of a closed three-manifold and copies of the three-sphere with a Hopf link exist.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Union.LocalGroups
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Sigma
import Canon.Lemmas.FurtherProofs.TightWeb.HopfSphere

/-!
# Existence of sums with Hopf links

## Main result

* `FurtherProofs.TightWeb.IsHopfSphere.exists_isHopfSum`: the disjoint union.
-/

open Set Function Topology
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.TightWeb

open Orbifold OrbifoldSpace
open InstantonKnot (IsLineOf)
open SeibergWitten.TorsionSide.Unknot (S3)

variable [OrbifoldSpace (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
  {T₀ : MetricFrame (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
  {F₀ : QuaternionBundle T₀}
  {U₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

attribute [local instance 100] plainSpace in
/-- **The disjoint union exists.** -/
theorem IsHopfSphere.exists_isHopfSum (h₀ : IsHopfSphere F₀ U₀)
    (hd₀ : IsLocallyDouble (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hs₀ : IsSharp (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) {Z ι : Type}
    [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
    [IsManifold (𝓡 3) ∞ Z] [Finite ι] [Nonempty ι] {o : Manifold.Orientation (𝓡 3) Z} {w : Set Z}
    {P : Z → Matrix (Fin 2) (Fin 2) ℂ} (hP : IsLineOf (𝓡 3) w P)
    {U : ι → (Circle × Circle) × ℝ → Z} (hU : ∀ i, IsOpenEmbedding (U i))
    (hU' : ∀ i, IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (U i))
    (ho : ∀ i, (Surface.torusOrientation.prod Manifold3.realLine).Preserves o (U i))
    (hd : Pairwise fun i l => Disjoint (range (U i)) (range (U l)))
    (hPU : ∀ i p, P (U i p) = torusLine p.1) :
    ∃ (_ : OrbifoldSpace ((𝓡 1).prod (𝓡 1)) (Σ _ : ι, Circle × Circle))
      (TS : MetricFrame ((𝓡 1).prod (𝓡 1)) (Σ _ : ι, Circle × Circle) 2) (G : QuaternionBundle TS)
      (Y : Type) (_ : TopologicalSpace Y) (_ : OrbifoldSpace (𝓡 3) Y) (T : MetricFrame (𝓡 3) Y 3)
      (F : QuaternionBundle T) (a : Z → Y)
      (b : ι → OpenPartialHomeomorph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) Y)
      (u : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Circle × Circle) Y),
      T2Space Y ∧ CompactSpace Y ∧ IsLocallyDouble (𝓡 3) Y ∧ IsSharp (𝓡 3) Y ∧
      IsHopfSum F₀ o P U F a b u ∧ Join.IsPair u ∧
      ∀ s, G.cylinder.AgreesAlong F.toMetricBundle (u s) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have : Nonempty Z := ⟨U i₀ ((1, 1), 0)⟩
  have : Nonempty S3 := ⟨hopfCollar ((1, 1), 0)⟩
  have : Nonempty (Σ _ : ι, S3) := ⟨i₀, hopfCollar ((1, 1), 0)⟩
  have : Nonempty (Σ _ : ι, Circle × Circle) := ⟨i₀, 1⟩
  obtain ⟨T₁, G₁, hT₁, hG₁⟩ := exists_consistsOf (n := 2) Surface.torusOrientation (by simp) two_pos
    isLineOf_torusLine.toIsLineField
  obtain ⟨TZ, FZ, hTZ, hFZ⟩ := exists_consistsOf o finrank_euclideanSpace_fin three_pos
    hP.toIsLineField
  -- the tori and the copies of the three-sphere
  obtain ⟨_, TS, G, hG⟩ := QuaternionBundle.exists_sigma fun _ : ι => plainQuaternions G₁
  obtain ⟨_, T₂, F₂, hF₂⟩ := QuaternionBundle.exists_sigma fun _ : ι => F₀
  let a : OpenPartialHomeomorph Z (Z ⊕ Σ _ : ι, S3) := IsOpenEmbedding.inl.toOpenPartialHomeomorph
  let a' : OpenPartialHomeomorph (Σ _ : ι, S3) (Z ⊕ Σ _ : ι, S3) :=
    IsOpenEmbedding.inr.toOpenPartialHomeomorph
  have hat : a.target = range Sum.inl := by simp [a]
  have hat' : a'.target = range Sum.inr := by simp [a']
  obtain ⟨_, T, F, h1, h2⟩ := QuaternionBundle.exists_union (F := plainQuaternions FZ) (F' := F₂)
    (a := a) (a' := a') (fun _ => mem_univ _) (fun _ => mem_univ _)
    (by rw [hat, hat', range_inl_union_range_inr]) fun x hx => by
      obtain ⟨y, hy⟩ := hat.le hx.2
      exact (Sum.inl_ne_inr hy).elim
  have hb (i : ι) (x : S3) : F₀.AgreesAt F.toMetricBundle (fun x => Sum.inr ⟨i, x⟩) x :=
    (h2.agreesAlong.agreesAt (mem_univ _)).comp (hF₂ i x)
  choose b hbs hb1 hb2 using fun i => MetricBundle.exists_agreesAlong_of_agreesAt isOpen_univ
    (fun x _ y _ h => by simpa using h) fun x _ => hb i x
  -- the collars
  let f (s : Bool) (p : ℝ × Σ _ : ι, Circle × Circle) : Z ⊕ Σ _ : ι, S3 :=
    bif s then .inl (U p.2.1 (p.2.2, p.1)) else .inr ⟨p.2.1, hopfCollar (p.2.2, p.1)⟩
  have hf (s : Bool) (p : ℝ × Σ _ : ι, Circle × Circle) :
      G.cylinder.AgreesAt F.toMetricBundle (f s) p := by
    obtain ⟨x, i, z⟩ := p
    have h3 : (plainQuaternions G₁).cylinder.AgreesAt F.toMetricBundle
        (fun q => f s (q.1, ⟨i, q.2⟩)) (x, z) := by
      cases s
      · exact (hb i _).comp (h₀.agreesAt hT₁ hG₁ (x, z))
      · exact (h1.agreesAlong.agreesAt (mem_univ _)).comp (agreesAt_of_consistsOf hTZ hFZ (hU i)
          (hU' i) (ho i) (hPU i) hT₁ hG₁ (x, z))
    have h4 := ((hG i z).prodMap x).of_comp_eq (f := f s) h3 (.of_forall fun _ => rfl)
    exact h4
  have hfi (s : Bool) : InjOn (f s) univ := by
    rintro ⟨x, i, z⟩ - ⟨x', i', z'⟩ - h
    cases s
    · obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 (Sum.inr.inj h)
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (injective_hopfCollar (eq_of_heq h3))
      rfl
    · have h3 : U i (z, x) = U i' (z', x') := Sum.inl.inj h
      obtain rfl : i = i' := by
        by_contra hi
        exact disjoint_left.1 (hd hi) ⟨_, rfl⟩ ⟨_, h3.symm⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ((hU i).injective h3)
      rfl
  choose u hus hu1 hu2 using fun s => MetricBundle.exists_agreesAlong_of_agreesAt isOpen_univ
    (hfi s) fun p _ => hf s p
  have hbt {i : ι} {y : Z ⊕ Σ _ : ι, S3} : y ∈ (b i).target ↔ ∃ x, .inr ⟨i, x⟩ = y := by
    rw [← (b i).image_source_eq_target, hbs, image_univ, mem_range]
    simp only [hb1]
  have hY (y : Z ⊕ Σ _ : ι, S3) : y ∈ a.target ∨ ∃ i, y ∈ (b i).target := by
    obtain y | ⟨i, x⟩ := y
    · exact .inl (hat ▸ mem_range_self y)
    · exact .inr ⟨i, hbt.2 ⟨x, rfl⟩⟩
  refine ⟨_, TS, G, _, _, _, T, F, Sum.inl, b, u, inferInstance, inferInstance,
    hasOrder_two_iff.1 fun y => ?_, ?_, ?_, ⟨hus, ?_⟩, hu2⟩
  · obtain hy | ⟨i, hy⟩ := hY (proj y)
    · exact h1.agreesAlong.isPositive.hasOrderAt
        (hasOrder_two_iff.2 (isInvolutive_plainSpace (𝓡 3) Z).isLocallyDouble) hy
    · exact (hb2 i).isPositive.hasOrderAt (hasOrder_two_iff.2 hd₀) hy
  · rintro y ⟨V, hV, hi⟩
    obtain hy | ⟨i, hy⟩ := hY (proj y)
    · exact h1.agreesAlong.isPositive.mem_regular (fun z _ => mem_univ (z : Z)) hy hV hi
    · exact (hb2 i).isPositive.mem_regular hs₀ hy hV hi
  · refine ⟨⟨TZ, FZ, hTZ, hFZ, (isPlain_plainBundle FZ.toMetricBundle).isWindow h1 rfl⟩, hbs, hb2,
      fun i l hil => disjoint_left.2 fun y hy hy' => ?_, ?_, fun x i z => hu1 true _,
        fun x i z => (hu1 false _).trans (hb1 i _).symm⟩
    · obtain ⟨x, rfl⟩ := hbt.1 hy
      obtain ⟨x', h3⟩ := hbt.1 hy'
      exact hil (congrArg Sigma.fst (Sum.inr.inj h3)).symm
    · ext y
      simp only [mem_iUnion, hbt]
      obtain y | ⟨i, x⟩ := y <;> simp
  · refine disjoint_left.2 fun y hy hy' => ?_
    rw [← (u _).image_source_eq_target] at hy hy'
    obtain ⟨p, -, rfl⟩ := hy
    obtain ⟨q, -, h3⟩ := hy'
    rw [hu1, hu1] at h3
    exact Sum.inl_ne_inr h3

end FurtherProofs.TightWeb

end
