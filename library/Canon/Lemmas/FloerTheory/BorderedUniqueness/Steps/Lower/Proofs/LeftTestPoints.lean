/-
Lemmas only: test points outside the regions of a left triple.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Proofs.ThinMarks
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.TriangleIndex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.LeftReach
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.LeftSlide
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.WaveRigid
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SmallTriangleLimit
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Jumps

/-!
# Test points outside the regions of a left triple

Let finitely many fixed points of an open set tell apart the left classes of index at most zero
from the first two vertices of given regions in it.  These points then miss the regions, and
finitely many points outside the regions in the set meet all the regions of the three families of
the triple that these fixed points are in.  They tell the classes apart as well, and the discs of
the three pairs that vanish there and outside the two places are constant, as no region of the
first two families stays in a small triangle.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_testPoints`: the test points.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FarFloer.Based hiding MultiDiagram
open FarFloer.Based.Isotopy (IsDiagramFamily isDiagramFamily_upper)
open FloerTheory.BorderedUniqueness.Cap

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- The circles of the pieces left to a capped one are among the glued circles. -/
theorem circleSet_leftSelect_subset
    (c : Fin (L.genus + H.genus) → Circle → GluedSurface L H) (i : Fin 2) :
    circleSet (leftSelect c i) ⊆ circleSet c :=
  iUnion_subset fun _ => subset_iUnion (fun q => range (c q)) _

/-- The left upper circles are among the glued ones. -/
theorem circleSet_leftUpper_subset :
    circleSet (leftUpper L H) ⊆ circleSet (gluedBased L H).upper :=
  iUnion_subset fun a _ hp =>
    mem_iUnion.2 ⟨_, (congrArg range (upper_pieceUpper L H (Sum.inl a)).symm).subset hp⟩

/-- A class of triangles with the third family renumbered as one of that family. -/
theorem exists_class_of_perm_third {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c : Fin d → Circle → S} (σ : Equiv.Perm (Fin d))
    {x y v : SymmetricProductSpace S d}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
      (torus (range ∘ fun k => c (σ k))) x y v} {μ : ℤ} {f : S → ℤ}
    (hμ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ fun k => c (σ k)) ψ μ)
    (hf : HS.IsTriangleMultiplicities a b (fun k => c (σ k)) ψ f) :
    ∃ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v,
      IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ' μ ∧
      HS.IsTriangleMultiplicities a b c ψ' f := by
  have key : ∀ (T : Set (SymmetricProductSpace S d)), torus (range ∘ fun k => c (σ k)) = T →
      ∃ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) T x y v,
        ∀ u hu, Quot.mk _ ⟨u, hu⟩ = ψ → ∃ hu', Quot.mk _ ⟨u, hu'⟩ = ψ' := by
    rintro T rfl
    exact ⟨ψ, fun u hu h => ⟨hu, h⟩⟩
  obtain ⟨ψ', hψ'⟩ := key _ (torus_comp_perm (range ∘ c) σ)
  obtain ⟨u, hu, hmk, hi⟩ := hμ
  refine ⟨ψ', ?_, fun w h₁ h₂ h₃ => ?_⟩
  · obtain ⟨hu', hmk'⟩ := hψ' u hu hmk
    refine ⟨u, hu', hmk', ?_⟩
    have := hasTriangleIndex_comp_perm₃ (1 : Equiv.Perm (Fin d)) 1 σ.symm hi
    rwa [show ((range ∘ fun k => c (σ k)) ∘ σ.symm) = range ∘ c from
      funext fun k => congrArg (fun j => range (c j)) (σ.apply_symm_apply k)] at this
  · obtain ⟨u', hu'', hmk'', hm⟩ := hf w h₁ h₂ fun k => h₃ (σ k)
    obtain ⟨hu', hmk'⟩ := hψ' u' hu'' hmk''
    exact ⟨u', hu', hmk', hm⟩

/-- A class of triangles as one of two families with the same circles. -/
theorem exists_class_of_range_eq {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a a' b b' c : Fin d → Circle → S}
    (hra : range ∘ a' = range ∘ a) (hrb : range ∘ b' = range ∘ b)
    {x y v : SymmetricProductSpace S d}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v} {μ : ℤ}
    {f : S → ℤ} (hμ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ)
    (hf : HS.IsTriangleMultiplicities a b c ψ f) :
    ∃ ψ' : TriangleClass (torus (range ∘ a')) (torus (range ∘ b')) (torus (range ∘ c)) x y v,
      IsTriangleIndex (range ∘ a') (range ∘ b') (range ∘ c) ψ' μ ∧
      HS.IsTriangleMultiplicities a' b' c ψ' f := by
  have key : ∀ A B : Fin d → Set S, A = range ∘ a → B = range ∘ b →
      ∃ ψ' : TriangleClass (torus A) (torus B) (torus (range ∘ c)) x y v,
        IsTriangleIndex A B (range ∘ c) ψ' μ ∧ ∀ w, (∀ k, w ∉ A k) → (∀ k, w ∉ B k) →
          (∀ k, w ∉ range (c k)) → IsTriangleMultiplicity w ψ' (f w) := by
    rintro A B rfl rfl
    exact ⟨ψ, hμ, hf⟩
  exact key _ _ hra hrb

/-- The multiplicities of a class of triangles are constant on the regions. -/
theorem eq_of_mem_component_triangle {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c : Fin d → Circle → S}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    {x y v : SymmetricProductSpace S d}
    {χ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    {f : S → ℤ} (hf : HS.IsTriangleMultiplicities a b c χ f) :
    ∀ u ∈ (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ,
      ∀ w ∈ connectedComponentIn (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ u, f w = f u := by
  have hoff : (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ =
      (univ \ (circleSet a ∪ circleSet b)) \ circleSet c := by
    ext q
    simp only [mem_compl_iff, mem_union, Set.mem_sdiff, mem_univ, true_and]
    tauto
  obtain ⟨f', hdom, hmult⟩ := Surgery.Plus.exists_triangleDomain ha hb hc χ
  have he : ∀ w ∈ (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ, f w = f' w := fun w hw => by
    obtain ⟨h₁, h₂⟩ := not_or.1 hw
    obtain ⟨h₁, h₁'⟩ := not_or.1 h₁
    exact (hmult w h₁ h₁' h₂ _).1 (hf w (fun k hk => h₁ (mem_iUnion.2 ⟨k, hk⟩))
      (fun k hk => h₁' (mem_iUnion.2 ⟨k, hk⟩)) fun k hk => h₂ (mem_iUnion.2 ⟨k, hk⟩))
  intro u hu w hw
  rw [he u hu, he w (connectedComponentIn_subset _ _ hw)]
  exact hdom.const u (hoff.subset hu) w (hoff ▸ hw)

/-- **The class of regions of a left triple.** -/
theorem exists_leftRegionsClass {b b' : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
    (h : IsLowerTriple b b') (i : Fin 2) {σ : Equiv.Perm (Fin L.genus)}
    {S E : Fin L.genus → Set (GluedSurface L H)}
    {Φ : Fin L.genus → GluedSurface L H → ℂ} {Ψ : Fin L.genus → ℂ → GluedSurface L H}
    {φ : Fin L.genus → OpenPartialHomeomorph (GluedSurface L H) ℂ}
    (hreg : ∀ l, HS.IsTranslateRegion (circleSet (leftUpper L H)) (leftUpper L H (σ l))
      (leftSelect b i l) (leftSelect b' i l) (S l) (E l) (Φ l) (Ψ l) (φ l))
    (hdisj : Pairwise (onFun Disjoint S))
    (hother : ∀ l, ∀ p ∈ S l, p ∈ circleSet (leftSelect b i) ∪ circleSet (leftSelect b' i) →
      p ∈ range (leftSelect b i l) ∪ range (leftSelect b' i l)) :
    (SymmetricProductSpace.mk (fun l => Ψ l (-1)) ∈
        torus (range ∘ leftSelect b i) ∩ torus (range ∘ leftSelect b' i) ∧
      SymmetricProductSpace.mk (fun l => Ψ l Complex.I) ∈
        torus (range ∘ leftSelect b' i) ∩ torus (range ∘ leftUpper L H) ∧
      SymmetricProductSpace.mk (fun l => Ψ l (-Complex.I)) ∈
        torus (range ∘ leftSelect b i) ∩ torus (range ∘ leftUpper L H)) ∧
    ∃ (ψ : TriangleClass (torus (range ∘ leftSelect b i)) (torus (range ∘ leftSelect b' i))
        (torus (range ∘ leftUpper L H)) (SymmetricProductSpace.mk fun l => Ψ l (-1))
        (SymmetricProductSpace.mk fun l => Ψ l Complex.I)
        (SymmetricProductSpace.mk fun l => Ψ l (-Complex.I))) (f : GluedSurface L H → ℤ),
      IsTriangleIndex (range ∘ leftSelect b i) (range ∘ leftSelect b' i)
        (range ∘ leftUpper L H) ψ 0 ∧
      HS.IsTriangleMultiplicities (leftSelect b i) (leftSelect b' i) (leftUpper L H) ψ f ∧
      ∀ q, q ∉ circleSet (leftSelect b i) → q ∉ circleSet (leftSelect b' i) →
        q ∉ circleSet (leftUpper L H) → 0 ≤ f q ∧ (f q = 0 ↔ ∀ l, q ∉ S l) := by
  have := (isOfType_gluedSurface L H).compactSpace
  obtain ⟨hab, hac, hbc, h3⟩ := h.left_crosses i
  have hfa : IsCurveFamily (leftSelect b i) :=
    Diag.isCurveFamily_of_isSmoothEmbedding (h.left_fst i).isSmoothEmbedding (h.left_fst i).disjoint
  have hfb : IsCurveFamily (leftSelect b' i) :=
    Diag.isCurveFamily_of_isSmoothEmbedding (h.left_snd i).isSmoothEmbedding (h.left_snd i).disjoint
  have hfc : IsCurveFamily (leftUpper L H) := (leftBased L H i).isCurveFamily_upper
  have hσc : circleSet (fun l => leftUpper L H (σ l)) = circleSet (leftUpper L H) :=
    σ.surjective.iUnion_comp fun m => range (leftUpper L H m)
  have hfσ : IsCurveFamily fun l => leftUpper L H (σ l) :=
    ⟨fun k => hfc.injective (σ k), fun k l hkl => hfc.disjoint (σ.injective.ne hkl),
      fun k => hfc.contMDiff (σ k), fun k => hfc.velocity_ne_zero (σ k)⟩
  have hsmooth : ∀ l, ∀ e ∈ ({leftSelect b i l, leftSelect b' i l, leftUpper L H (σ l)} :
      Set (Circle → GluedSurface L H)),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => e (Circle.exp θ) := by
    rintro l _ (rfl | rfl | rfl)
    exacts [(((h.left_fst i).isSmoothEmbedding l).comp_circleExp (by simp)).1,
      (((h.left_snd i).isSmoothEmbedding l).comp_circleExp (by simp)).1,
      (((leftBased L H i).upper_isSmoothEmbedding (σ l)).comp_circleExp (by simp)).1]
  obtain ⟨⟨hm₁, hm₂, hm₃⟩, ψS, fS, hμS, hfS, hSzero⟩ := exists_regionsClass
    (c := fun l => leftUpper L H (σ l))
    (fun l => isTranslateRegion_subset (hreg l) hσc.subset
      (isClosed_iUnion_of_finite fun l => hfc.isClosed_range (σ l)))
    hdisj hother hfa hfb hfσ hsmooth hab (fun k l => hbc k (σ l)) (fun k l => hac k (σ l))
    (by rw [hσc]; exact h3)
  obtain ⟨ψS', hμS', hfS'⟩ := exists_class_of_perm_third σ hμS hfS
  have hT : torus (range ∘ fun l => leftUpper L H (σ l)) = torus (range ∘ leftUpper L H) :=
    torus_comp_perm (range ∘ leftUpper L H) σ
  rw [hT] at hm₂ hm₃
  exact ⟨⟨hm₁, hm₂, hm₃⟩, ψS', fS, hμS', hfS', fun q h₁ h₂ h₃ =>
    hSzero q h₁ h₂ (by rwa [hσc])⟩

/-- **Test points outside the regions.**  From finitely many points that tell the left classes
apart, test points off the regions and off a thin set that do so as well and at which the discs of
the three pairs are rigid. -/
theorem exists_testPoints {b b' : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
    (h : IsLowerTriple b b') (i : Fin 2) {U V : Set (GluedSurface L H)} (hU : IsOpen U)
    {σ : Equiv.Perm (Fin L.genus)} {S E : Fin L.genus → Set (GluedSurface L H)}
    {Φ : Fin L.genus → GluedSurface L H → ℂ} {Ψ : Fin L.genus → ℂ → GluedSurface L H}
    {φ : Fin L.genus → OpenPartialHomeomorph (GluedSurface L H) ℂ}
    (hreg : ∀ l, HS.IsTranslateRegion (circleSet (leftUpper L H)) (leftUpper L H (σ l))
      (leftSelect b i l) (leftSelect b' i l) (S l) (E l) (Φ l) (Ψ l) (φ l))
    (hdisj : Pairwise (onFun Disjoint S)) (hSU : ∀ l, S l ⊆ U)
    (hother : ∀ l, ∀ p ∈ S l, p ∈ circleSet (leftSelect b i) ∪ circleSet (leftSelect b' i) →
      p ∈ range (leftSelect b i l) ∪ range (leftSelect b' i l))
    {T : Set (GluedSurface L H)} (hTU : T ⊆ U)
    (hTC : ∀ q ∈ T, q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper)
    {zr : SymmetricProductSpace (GluedSurface L H) L.genus} {fr : GluedSurface L H → ℤ}
    (hfr : ∀ q ∈ T, fr q = 0)
    (hkey : ∀ (vL : SymmetricProductSpace (GluedSurface L H) L.genus)
      (χ : TriangleClass (torus (range ∘ leftSelect b i)) (torus (range ∘ leftSelect b' i))
        (torus (range ∘ leftUpper L H)) (SymmetricProductSpace.mk fun l => Ψ l (-1))
        (SymmetricProductSpace.mk fun l => Ψ l Complex.I) vL) (ν : ℤ) (f : GluedSurface L H → ℤ),
      IsTriangleIndex (range ∘ leftSelect b i) (range ∘ leftSelect b' i)
        (range ∘ leftUpper L H) χ ν → ν ≤ 0 →
      HS.IsTriangleMultiplicities (leftSelect b i) (leftSelect b' i) (leftUpper L H) χ f →
      (∀ u ∈ (circleSet (leftSelect b i) ∪ circleSet (leftSelect b' i) ∪
          circleSet (leftUpper L H))ᶜ,
        ∀ v ∈ connectedComponentIn (circleSet (leftSelect b i) ∪ circleSet (leftSelect b' i) ∪
          circleSet (leftUpper L H))ᶜ u, f v = f u) →
      (∀ q ∈ T, 0 ≤ f q) →
      (∀ q ∉ U ∪ V, q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper →
        f q = 0) →
      vL = zr ∧ ∀ p, p ∉ circleSet (leftSelect b i) → p ∉ circleSet (leftSelect b' i) →
        p ∉ circleSet (leftUpper L H) → f p = fr p)
    (hreach : ∀ p ∈ offCurves (range ∘ leftSelect b i) (range ∘ leftSelect b' i),
      (connectedComponentIn (offCurves (range ∘ leftSelect b i) (range ∘ leftSelect b' i)) p ∩
        U).Nonempty)
    (hrigid : ∀ c ∈ ({b, b'} : Set (Fin (L.genus + H.genus) → Circle → GluedSurface L H)),
      ∀ (g g' : SymmetricProductSpace (GluedSurface L H) L.genus)
        (φ' : WhitneyClass (torus (range ∘ leftSelect c i)) (torus (range ∘ leftUpper L H)) g g')
        (f : GluedSurface L H → ℤ) (μ : ℤ),
      g ∈ torus (range ∘ leftSelect c i) ∩ torus (range ∘ leftUpper L H) →
      g' ∈ torus (range ∘ leftSelect c i) ∩ torus (range ∘ leftUpper L H) →
      IsDomain (range ∘ leftSelect c i) (range ∘ leftUpper L H) φ' f →
      IsMaslovIndex (range ∘ leftSelect c i) (range ∘ leftUpper L H) φ' μ →
      (∀ q ∈ T, f q = 0) →
      ∀ q ∈ offCurves (range ∘ leftSelect c i) (range ∘ leftUpper L H), f q = 0)
    {X : Set (GluedSurface L H)} (hX : interior X = ∅) :
    ∃ O : Set (GluedSurface L H), O.Finite ∧ O ⊆ U ∧ (∀ l, Disjoint (S l) O) ∧
      Disjoint O (X ∪ (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper)) ∧
      (∀ (vL : SymmetricProductSpace (GluedSurface L H) L.genus)
        (χ : TriangleClass (torus (range ∘ leftSelect b i)) (torus (range ∘ leftSelect b' i))
          (torus (range ∘ leftUpper L H)) (SymmetricProductSpace.mk fun l => Ψ l (-1))
          (SymmetricProductSpace.mk fun l => Ψ l Complex.I) vL) (ν : ℤ),
        IsTriangleIndex (range ∘ leftSelect b i) (range ∘ leftSelect b' i)
          (range ∘ leftUpper L H) χ ν → ν ≤ 0 →
        (∀ q ∈ O, ∀ n, IsTriangleMultiplicity q χ n → 0 ≤ n) →
        (∀ q : GluedSurface L H, q ∉ U ∪ V →
          q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper →
          IsTriangleMultiplicity q χ 0) →
        vL = SymmetricProductSpace.mk (fun l => Ψ l (-Complex.I)) ∧
          ∀ q ∈ U, (∀ l, q ∉ S l) →
            q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper →
            IsTriangleMultiplicity q χ 0) ∧
      ∀ (k : Fin 3) (P P' : Fin L.genus → Circle → GluedSurface L H),
        (P, P') = (![(leftSelect b i, leftSelect b' i), (leftSelect b' i, leftUpper L H),
          (leftSelect b i, leftUpper L H)] k :
          (Fin L.genus → Circle → GluedSurface L H) × _) →
        ∀ g g', g ∈ torus (range ∘ P) ∩ torus (range ∘ P') →
          g' ∈ torus (range ∘ P) ∩ torus (range ∘ P') →
        ∀ φ' : WhitneyClass (torus (range ∘ P)) (torus (range ∘ P')) g g',
          (∀ q : GluedSurface L H, q ∈ O ∨ q ∉ U ∪ V →
            q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper →
            HasClassMultiplicity SymmetricProductSpace.mk (range ∘ P) (range ∘ P') q φ' 0) →
          ∀ u ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
            (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
            (torus (range ∘ P)) (torus (range ∘ P')) g g' φ', ∀ z z', u z = u z' := by
  have hT' := isOfType_gluedSurface L H
  have := hT'.compactSpace
  have := hT'.connectedSpace
  have : LocallyConnectedSpace (GluedSurface L H) := ChartedSpace.locallyConnectedSpace ℂ _
  set A := leftSelect b i with hA
  set B := leftSelect b' i with hB
  set C := circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper with hC
  set C₃ := circleSet A ∪ circleSet B ∪ circleSet (leftUpper L H) with hC₃
  have hsub : C₃ ⊆ C := union_subset_union (union_subset_union (circleSet_leftSelect_subset b i)
    (circleSet_leftSelect_subset b' i)) circleSet_leftUpper_subset
  obtain ⟨hab, hac, hbc, h3⟩ := h.left_crosses i
  have hfa : IsCurveFamily A :=
    Diag.isCurveFamily_of_isSmoothEmbedding (h.left_fst i).isSmoothEmbedding (h.left_fst i).disjoint
  have hfb : IsCurveFamily B :=
    Diag.isCurveFamily_of_isSmoothEmbedding (h.left_snd i).isSmoothEmbedding (h.left_snd i).disjoint
  have hfc : IsCurveFamily (leftUpper L H) := (leftBased L H i).isCurveFamily_upper
  have hclosed : ∀ {m : ℕ} {c : Fin m → Circle → GluedSurface L H}, IsCurveFamily c →
      IsClosed (circleSet c) := fun hc => isClosed_iUnion_of_finite hc.isClosed_range
  have hC₃c : IsClosed C₃ := ((hclosed hfa).union (hclosed hfb)).union (hclosed hfc)
  -- the regions are off the fixed points
  obtain ⟨-, ψS', fS, hμS', hfS', hSzero⟩ := exists_leftRegionsClass h i hreg hdisj hother
  have hconstS : ∀ {v : SymmetricProductSpace (GluedSurface L H) L.genus}
      (χ : TriangleClass (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ leftUpper L H))
        (SymmetricProductSpace.mk fun l => Ψ l (-1))
        (SymmetricProductSpace.mk fun l => Ψ l Complex.I) v) {f : GluedSurface L H → ℤ},
      HS.IsTriangleMultiplicities A B (leftUpper L H) χ f →
      ∀ u ∈ C₃ᶜ, ∀ w ∈ connectedComponentIn C₃ᶜ u, f w = f u :=
    fun _ _ hf => eq_of_mem_component_triangle hfa hfb hfc hf
  have hnot : ∀ {q}, q ∉ C → q ∉ circleSet A ∧ q ∉ circleSet B ∧ q ∉ circleSet (leftUpper L H) :=
    fun {q} hq => ⟨fun h => hq (hsub (Or.inl (Or.inl h))), fun h => hq (hsub (Or.inl (Or.inr h))),
      fun h => hq (hsub (Or.inr h))⟩
  have hS₀ : ∀ q, q ∉ C → 0 ≤ fS q ∧ (fS q = 0 ↔ ∀ l, q ∉ S l) := fun q hq => by
    obtain ⟨h₁, h₂, h₃⟩ := hnot hq
    exact hSzero q h₁ h₂ h₃
  obtain ⟨hzr, hfSr⟩ := hkey _ ψS' 0 fS hμS' le_rfl hfS' (hconstS ψS' hfS')
    (fun q hq => (hS₀ q (hTC q hq)).1)
    fun q hq hqC => (hS₀ q hqC).2.2 fun l hl => hq (Or.inl (hSU l hl))
  have hTS : ∀ q ∈ T, ∀ l, q ∉ S l := fun q hq => by
    obtain ⟨h₁, h₂, h₃⟩ := hnot (hTC q hq)
    exact (hS₀ q (hTC q hq)).2.1 ((hfSr q h₁ h₂ h₃).trans (hfr q hq))
  -- the test points
  have hKc : ∀ l, IsCompact (S l) := fun l => (hreg l).region.image_eq ▸
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hreg l).region.inv_continuousOn
  have hScl : IsClosed (⋃ l, S l) := isClosed_iUnion_of_finite fun l => (hKc l).isClosed
  have hdense : ∀ {m : ℕ} {c : Fin m → Circle → GluedSurface L H}, IsCurveFamily c →
      interior (circleSet c) = ∅ := fun hc =>
    interior_eq_empty_iff_dense_compl.2 (dense_compl_iUnion_range hc)
  have hbf : IsCurveFamily b :=
    Diag.isCurveFamily_of_isSmoothEmbedding h.fst.isSmoothEmbedding h.fst.disjoint
  have hb'f : IsCurveFamily b' :=
    Diag.isCurveFamily_of_isSmoothEmbedding h.snd.isSmoothEmbedding h.snd.disjoint
  have huf := (gluedBased L H).isCurveFamily_upper
  have hCc : IsClosed C := ((hclosed hbf).union (hclosed hb'f)).union (hclosed huf)
  have hCi : interior C = ∅ := by
    rw [hC, interior_union_isClosed_of_interior_empty ((hclosed hbf).union (hclosed hb'f))
      (hdense huf), interior_union_isClosed_of_interior_empty (hclosed hbf) (hdense hb'f)]
    exact hdense hbf
  have hZ : interior (C ∪ X) = ∅ := by
    rw [interior_union_isClosed_of_interior_empty hCc hX, hCi]
  obtain ⟨O, hO, hOU, hmeet⟩ := exists_finite_reps
    (exists_preconnected_cover_of_three hfa hfb hfc hab hbc hac h3) hC₃c
    (hU.sdiff hScl) hZ
  have hOC : ∀ o ∈ O, o ∉ C := fun o ho h => (hOU ho).1.2 (Or.inl h)
  have hnear : ∀ q ∉ C₃, q ∈ U → (∀ l, q ∉ S l) →
      ∃ o ∈ O, o ∈ connectedComponentIn C₃ᶜ q := fun q hq hqU hqS =>
    hmeet q hq ⟨q, mem_connectedComponentIn hq, hqU,
      fun h => (mem_iUnion.1 h).elim fun l hl => hqS l hl⟩
  refine ⟨O, hO, fun o ho => (hOU ho).1.1.1, fun l => disjoint_right.2 fun o ho h =>
    (hOU ho).1.1.2 (mem_iUnion.2 ⟨l, h⟩), disjoint_left.2 fun o ho h =>
    h.elim (fun h => (hOU ho).1.2 (Or.inr h)) (hOC o ho), fun vL χ ν hν hν0 hnn hout => ?_,
    fun k P P' hPP g g' hg hg' φ' hmult u hu => ?_⟩
  · obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities χ
    have hfC : ∀ q ∉ C, IsTriangleMultiplicity q χ (f q) := fun q hq => by
      obtain ⟨h₁, h₂, h₃⟩ := hnot hq
      exact hf q (fun l hl => h₁ (mem_iUnion.2 ⟨l, hl⟩)) (fun l hl => h₂ (mem_iUnion.2 ⟨l, hl⟩))
        fun l hl => h₃ (mem_iUnion.2 ⟨l, hl⟩)
    have hval : ∀ q ∉ C, ∀ n, IsTriangleMultiplicity q χ n → f q = n := fun q hq n hn => by
      obtain ⟨h₁, h₂, h₃⟩ := hnot hq
      exact (existsUnique_isTriangleMultiplicity (a := range ∘ A) (b := range ∘ B)
        (c := range ∘ leftUpper L H) (fun l hl => h₁ (mem_iUnion.2 ⟨l, hl⟩))
        (fun l hl => h₂ (mem_iUnion.2 ⟨l, hl⟩))
        (fun l hl => h₃ (mem_iUnion.2 ⟨l, hl⟩)) χ).unique (hfC q hq) hn
    have hconst := hconstS χ hf
    obtain ⟨rfl, hfr'⟩ := hkey vL χ ν f hν hν0 hf hconst (fun q hq => by
      obtain ⟨o, ho, hoc⟩ := hnear q (fun h => hTC q hq (hsub h)) (hTU hq) (hTS q hq)
      rw [← hconst q (fun h => hTC q hq (hsub h)) o hoc]
      exact hnn o ho _ (hfC o (hOC o ho)))
      fun q hq hqC => hval q hqC 0 (hout q hq hqC)
    refine ⟨hzr.symm, fun q hqU hqS hqC => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := hnot hqC
    have he : f q = 0 :=
      (hfr' q h₁ h₂ h₃).trans ((hfSr q h₁ h₂ h₃).symm.trans ((hS₀ q hqC).2.2 hqS))
    exact he ▸ hfC q hqC
  -- discs of the pairs
  have hsub₃ : ∀ (c c' : Fin L.genus → Circle → GluedSurface L H), circleSet c ⊆ C₃ →
      circleSet c' ⊆ C₃ → C₃ᶜ ⊆ offCurves (range ∘ c) (range ∘ c') := fun c c' h₁ h₂ r hr h =>
    h.elim (fun h => hr (h₁ h)) fun h => hr (h₂ h)
  have hzero : ∀ {c c' : Fin L.genus → Circle → GluedSurface L H}, IsCurveFamily c →
      IsCurveFamily c' → circleSet c ⊆ C₃ → circleSet c' ⊆ C₃ →
      ∀ {x y : SymmetricProductSpace (GluedSurface L H) L.genus}
        {φ'' : WhitneyClass (torus (range ∘ c)) (torus (range ∘ c')) x y}
        {f : GluedSurface L H → ℤ}, IsDomain (range ∘ c) (range ∘ c') φ'' f →
      (∀ q : GluedSurface L H, q ∈ O ∨ q ∉ U ∪ V → q ∉ C →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ c) (range ∘ c') q φ'' 0) →
      ∀ q ∉ C₃, q ∈ U → (∀ l, q ∉ S l) → f q = 0 := by
    intro c c' hc hc' h₁ h₂ x y φ'' f hf hm q hq hqU hqS
    obtain ⟨o, ho, hoc⟩ := hnear q hq hqU hqS
    have ho' := connectedComponentIn_mono q (hsub₃ c c' h₁ h₂) hoc
    rw [← hf.eq_of_mem_connectedComponentIn hc.isClosed_range hc'.isClosed_range
      (hsub₃ c c' h₁ h₂ hq) ho']
    exact (((hf o (connectedComponentIn_subset _ _ ho')) 0).1 (hm o (Or.inl ho) (hOC o ho))).symm
  have hAC : circleSet A ⊆ C₃ := fun r h => Or.inl (Or.inl h)
  have hBC : circleSet B ⊆ C₃ := fun r h => Or.inl (Or.inr h)
  have hUC : circleSet (leftUpper L H) ⊆ C₃ := fun r h => Or.inr h
  fin_cases k <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hPP
  · obtain ⟨f, μ, hf, -, hconst⟩ := forall_eq_of_domain_eq_zero (D := leftBased L H i)
      (h.left_fst i) (h.left_snd i) hab hg hg' hu
    refine hconst (fun p hp => ?_)
    have hop : IsOpen (offCurves (range ∘ A) (range ∘ B)) :=
      isOpen_offCurves hfa.isClosed_range hfb.isClosed_range
    set Cp := connectedComponentIn (offCurves (range ∘ A) (range ∘ B)) p with hCp
    have hCo : IsOpen Cp := hop.connectedComponentIn
    have heq : ∀ r ∈ Cp, f r = f p := fun r hr =>
      hf.eq_of_mem_connectedComponentIn hfa.isClosed_range hfb.isClosed_range hp hr
    by_cases hout : (Cp ∩ (U \ ⋃ l, S l)).Nonempty
    · obtain ⟨r, hr, hr'⟩ := (dense_compl_iUnion_range hfc).inter_open_nonempty _
        (hCo.inter (hU.sdiff hScl)) hout
      rw [← heq r hr.1]
      refine hzero hfa hfb hAC hBC hf hmult r ?_ hr.2.1
        fun l hl => hr.2.2 (mem_iUnion.2 ⟨l, hl⟩)
      rintro (h | h)
      exacts [connectedComponentIn_subset _ _ hr.1 h, hr' h]
    exfalso
    have hsame : Cp ∩ U = Cp ∩ ⋃ l, S l := Subset.antisymm
      (fun r hr => ⟨hr.1, by_contra fun h => hout ⟨r, hr.1, hr.2, h⟩⟩)
      fun r hr => ⟨hr.1, (iUnion_subset hSU) hr.2⟩
    obtain ⟨r₀, hr₀, hr₀U⟩ := hreach p hp
    have hcover : Cp ⊆ ⋃ l, S l := by
      by_contra hne
      obtain ⟨r, hr, hrS⟩ := not_subset.1 hne
      obtain ⟨r', hr'C, hr'U, hr'S⟩ := isPreconnected_connectedComponentIn U (⋃ l, S l)ᶜ hU
        hScl.isOpen_compl (fun r' hr' => (em (r' ∈ ⋃ l, S l)).imp
          (fun h => iUnion_subset hSU h) id) ⟨r₀, hr₀, hr₀U⟩ ⟨r, hr, hrS⟩
      exact hout ⟨r', hr'C, hr'U, hr'S⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hcover hr₀)
    have hCS : Cp ⊆ S l := by
      intro r hr
      by_contra hrS
      obtain ⟨l', hl'⟩ := mem_iUnion.1 (hcover hr)
      have hcl : IsClosed (⋃ m : {m // m ≠ l}, S m.1) :=
        isClosed_iUnion_of_finite fun m => (hKc m.1).isClosed
      obtain ⟨r', hr', h₁, h₂⟩ := isPreconnected_connectedComponentIn (⋃ m : {m // m ≠ l}, S m.1)ᶜ
        (S l)ᶜ hcl.isOpen_compl (hKc l).isClosed.isOpen_compl
        (fun r' _ => (em (r' ∈ S l)).imp (fun h hm => by
          obtain ⟨⟨m, hm'⟩, hm⟩ := mem_iUnion.1 hm
          exact disjoint_left.1 (hdisj hm') hm h) id)
        ⟨r₀, hr₀, fun hm => by
          obtain ⟨⟨m, hm'⟩, hm⟩ := mem_iUnion.1 hm
          exact disjoint_left.1 (hdisj hm') hm hl⟩ ⟨r, hr, hrS⟩
      obtain ⟨m, hm⟩ := mem_iUnion.1 (hcover hr')
      exact h₁ (mem_iUnion.2 ⟨⟨m, fun he => h₂ (he ▸ hm)⟩, hm⟩)
    have hR := (hreg l).region
    have hball : Ψ l '' (ball 0 1 ∪ {1}) ⊆ offCurves (range ∘ A) (range ∘ B) := by
      rintro _ ⟨z, hz, rfl⟩ hAB
      have hzc : z ∈ closedBall (0 : ℂ) 1 := hz.elim (fun h => ball_subset_closedBall h)
        fun h => by simp [mem_singleton_iff.1 h]
      obtain ⟨hn, hre⟩ := hR.side_left _ (hR.inv_mapsTo hzc)
        (hother l _ (hR.inv_mapsTo hzc) hAB)
      rw [hR.right_inv z hzc] at hn hre
      rcases hz with hz | rfl
      · exact (mem_ball_zero_iff.1 hz).ne hn
      · norm_num at hre
    have hpre : IsPreconnected (Ψ l '' (ball 0 1 ∪ {1})) :=
      ((convex_ball (0 : ℂ) 1).isPreconnected.subset_closure subset_union_left
        (union_subset subset_closure (singleton_subset_iff.2 (by
          rw [closure_ball _ one_ne_zero]; simp)))).image _
        (hR.inv_continuousOn.mono (union_subset ball_subset_closedBall (by simp)))
    have hp₀ : r₀ ∈ interior (S l) := interior_maximal hCS hCo hr₀
    have hlt : Φ l r₀ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 (hR.mapsTo hl)).lt_of_ne fun hn => hR.notMem_interior hn hp₀)
    have h1 : Ψ l 1 ∈ Cp := by
      have := hpre.subset_connectedComponentIn
        ⟨Φ l r₀, Or.inl hlt, hR.left_inv r₀ hl⟩ hball ⟨1, Or.inr rfl, rfl⟩
      rwa [← connectedComponentIn_eq hr₀] at this
    exact hR.notMem_interior (by rw [hR.right_inv 1 (by simp), norm_one])
      (interior_maximal hCS hCo h1)
  · obtain ⟨f, μ, hf, hμ, hconst⟩ := forall_eq_of_domain_eq_zero (D := leftBased L H i)
      (h.left_snd i) (isDiagramFamily_upper (leftBased L H i)) hbc hg hg' hu
    refine hconst (hrigid b' (Or.inr rfl) g g' φ' f μ hg hg' hf hμ fun q hq => ?_)
    exact hzero hfb hfc hBC hUC hf hmult q (fun h => hTC q hq (hsub h)) (hTU hq) (hTS q hq)
  · obtain ⟨f, μ, hf, hμ, hconst⟩ := forall_eq_of_domain_eq_zero (D := leftBased L H i)
      (h.left_fst i) (isDiagramFamily_upper (leftBased L H i)) hac hg hg' hu
    refine hconst (hrigid b (Or.inl rfl) g g' φ' f μ hg hg' hf hμ fun q hq => ?_)
    exact hzero hfa hfc hAC hUC hf hmult q (fun h => hTC q hq (hsub h)) (hTU hq) (hTS q hq)

end FloerTheory.BorderedUniqueness.Lower

end
