/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Frozen
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.OnModel
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Outer
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.OnModel
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Sides

/-!
# The state sum of a region when the path at a vertex changes

When a loop is added to the path from a vertex of the triangles to the base point, the state sum is
that of another weight: the sum over a cone on the triangles at the vertex.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.Star.coneWeight`: the weight of the cone on the triangles at a
  vertex.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Star.sum_loop`: the state sum with another path at the vertex.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface
  AlgebraicTopology FurtherProofs.HQFTComparison
open FieldTheoryResults.Orbifold (faceMapping freeFaces)
open scoped Manifold

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region.Star

/-- Values where a map goes, read there. -/
theorem extend_comp_self {A B C : Type*} {f : A → B} (hf : Injective f) (e : B → C) :
    extend f (fun a => e (f a)) e = e := funext fun b => by
  by_cases hb : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hb
    exact hf.extend_apply _ _ a
  · exact extend_apply' _ _ _ hb

/-- An extension at a point sees the values extended there only. -/
theorem extend_apply_congr {A B C : Type*} {f : A → B} {g : A → C} {e e' : B → C} {b : B}
    (h : e b = e' b) : extend f g e b = extend f g e' b := by
  by_cases hb : ∃ a, f a = b
  · simp only [extend, dif_pos hb]
  · rw [extend_apply' _ _ _ hb, extend_apply' _ _ _ hb, h]

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {w : P.around.W} {l : Fin 3}
  {ι α β : Type} (K : P.Star w l ι α β) {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} (R : Reps k γ) [Fintype ι]

section Value

variable (Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k) (χ : P.around.W → R.Label)
  (s : P.around.W → ℕ)

/-- The value of a weight with other labels and states on the disc at the vertex. -/
def discValue (μ : K.disc → R.Label) (r : K.disc → ℕ) : k :=
  Ψ (extend K.mid (fun a => μ (K.discTri (K.edgeAt a).1
    (sideMiddlePoint (l.succAbove (K.edgeAt a).2)))) χ)
      (extend K.centre (fun i => r (K.discTri i stdSimplex.barycenter)) s)

variable [Fintype α] [Fintype β]

/-- **The weight of the cone on the triangles at the vertex**: the sum over the cone of the values
of a weight at the new labels and states. -/
def coneWeight (after : Bool) (positive : ι → Bool) (g : G) : k :=
  coneSum R l after (fun i => positive i == (after == (l == 1))) K.fst K.snd g
    (fun i => χ (P.face (K.tri i) (sideMiddlePoint l))) (fun a => χ (K.mid (.inl a)))
    (fun b => χ (K.mid (.inr b))) (fun i => s (K.centre i)) fun μ ν r =>
      Ψ (extend K.mid (Sum.elim μ ν) χ) (extend K.centre r s)

end Value

variable {R} in
/-- The weight of the cone sees the labels and states on the triangles only. -/
theorem isWeight_coneWeight [Fintype α] [Fintype β] (after : Bool) (positive : ι → Bool) (g : G)
    {Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k} (hΨ : P.IsWeight R Ψ) :
    P.IsWeight R fun χ s => K.coneWeight R Ψ χ s after positive g := fun χ χ' s s' hχ hs => by
  have hmid : ∀ c, χ (K.mid c) = χ' (K.mid c) := fun c => by
    obtain ⟨i, j, rfl⟩ := K.exists_edge c
    rw [← K.face_edge]
    exact hχ _ _
  have hF : ∀ μ r, Ψ (extend K.mid μ χ) (extend K.centre r s) =
      Ψ (extend K.mid μ χ') (extend K.centre r s') := fun μ r =>
    hΨ (fun i m => extend_apply_congr (hχ i m)) fun i => extend_apply_congr (hs i)
  simp only [coneWeight, hmid, hF, hχ, centre, hs]

section OnModel

variable {R} {n : ℕ} {e : Fin n ≃ P.Index} {pos : Fin n → Bool}
  {mate : Fin n × Fin 3 → Fin n × Fin 3}
  (h : IsClosedPattern (fun i => P.rimFace (e i)) pos mate) (D : P.Model)
  {Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k}

/-- The value at the labels and states of the disc themselves. -/
theorem discValue_onModel (hP : P.IsRegular) (χ : D.cob.W → R.Label) (s : D.cob.W → ℕ)
    (χ₀ : P.around.W → R.Label) (s₀ : P.around.W → ℕ) :
    K.discValue R Ψ (extend D.place χ χ₀) (extend D.place s s₀) (fun z => χ (K.onModel h D z))
      (fun z => s (K.onModel h D z)) = Ψ (extend D.place χ χ₀) (extend D.place s s₀) := by
  simp only [discValue, ← K.extend_onModel h D _ χ₀, ← K.extend_onModel h D _ s₀, K.face_edge,
    K.edge_edgeAt]
  exact congrArg₂ Ψ (extend_comp_self K.injective_mid _)
    (extend_comp_self (K.injective_centre hP) _)

variable {sgn : ι → Bool} (hs : ∀ i j, sgn (K.across h i j) = !sgn i) (after : Bool) [Nonempty ι]

/-- The value at the labels and states of the new copies of the triangles. -/
theorem discValue_outer [∀ z, Decidable (z ∈ (K.collar h hs after).edgeCentres)]
    [∀ z, Decidable (z ∈ (K.collar h hs after).faceCentres)] (χ : P.around.W → R.Label)
    (s : P.around.W → ℕ) (μ μ₀ : (K.pattern h hs).Space → R.Label)
    (r r₀ : (K.pattern h hs).Space → ℕ) : K.discValue R Ψ χ s
        (fun z => (K.collar h hs after).edgeCentres.piecewise μ μ₀ ((K.pattern h hs).outer z))
        (fun z => (K.collar h hs after).faceCentres.piecewise r r₀ ((K.pattern h hs).outer z)) =
      Ψ (extend K.mid (fun a => μ (K.newEdge h hs after (some a))) χ)
        (extend K.centre (fun i => r (K.newFace h hs after (.inr i))) s) := by
  refine congrArg₂ Ψ (congrArg (extend K.mid · _) (funext fun a => ?_))
    (congrArg (extend K.centre · _) (funext fun i => ?_))
  · dsimp only
    rw [K.outer_side h hs after, K.edge_edgeAt]
    exact Finset.piecewise_eq_of_mem _ _ _ ((K.mem_edgeCentres_and_iff h hs after _).2 ⟨_, rfl⟩).1
  · dsimp only
    rw [K.outer_barycenter h hs after]
    exact Finset.piecewise_eq_of_mem _ _ _ ((K.mem_faceCentres_and_iff h hs after _).2 ⟨_, rfl⟩).1

variable [Fintype α] [Fintype β]

/-- **The collar of the disc on a weight**, for labels and states on a model. -/
theorem collarKernel_onModel (hP : P.IsRegular) (hp : K.HasSigns φ sgn) (S : P.System φ)
    {ρ : PathDegree (K.pattern h hs).Space G} {σ : PathDegree D.cob.W G}
    (hρ : ∀ {a b}, a ∈ range (K.pattern h hs).inner → b ∈ range (K.pattern h hs).inner →
      ∀ p : Path a b, ρ.deg p = σ.deg (p.map ((K.onModel h D).continuous.comp
        (continuous_fst.comp continuous_subtype_val))))
    {g : G} (hg : colourDeg ρ (K.collar h hs after) (K.newEdge h hs after none) = g)
    {χ : D.cob.W → R.Label}
    (hχ : ∀ p ∈ (S.onModel D).edgeCentres, χ p ∈ R.labelsOfDegree (colourDeg σ (S.onModel D) p))
    (s : D.cob.W → ℕ) (χ₀ : P.around.W → R.Label) (s₀ : P.around.W → ℕ) :
    collarKernel (K.collar h hs after) {z | z.1.2 = 0} ρ R.gp R.gn R.labelsOfDegree
        (fun a b e => Finset.range (R.rank a b e)) R.weight (PivotalCategoryB.categoryDim k (R.S 1))
        (fun μ r => Ψ
          (extend K.mid (fun a => μ (K.newEdge h hs after (some a))) (extend D.place χ χ₀))
          (extend K.centre (fun i => r (K.newFace h hs after (.inr i))) (extend D.place s s₀)))
        (fun z => χ (K.onModel h D z.1.1)) (fun z => s (K.onModel h D z.1.1)) =
      K.coneWeight R Ψ (extend D.place χ χ₀) (extend D.place s s₀) after sgn g := by
  have hx : ∀ i j, χ (K.onModel h D (K.discTri i (sideMiddlePoint (l.succAbove j)))) =
      extend D.place χ χ₀ (K.mid (K.edge i j)) := fun i j => by
    rw [← K.face_edge, K.extend_onModel h D]
  refine (K.collarKernel_collar h hs after R ρ (fun z => χ (K.onModel h D z))
    (ξ := fun a => extend D.place χ χ₀ (K.mid a)) hx (fun z => s (K.onModel h D z)) hg
    (fun i j => ?_) fun μ r => Ψ (extend K.mid μ (extend D.place χ χ₀))
      (extend K.centre r (extend D.place s s₀))).trans ?_
  · obtain ⟨a, -, ha, -⟩ := K.exists_faceMapping_onModel h D S hP hp i
    rw [edgeCentre_old_side, K.colourDeg_inner h hs after ρ (S.isGlued_onModel D) hρ ha, ← hx]
    refine R.mem_labelsOfDegree.1 (hχ _ ?_)
    rw [← ha]
    exact faceMapping_side_mem _ _ _
  · simp only [coneWeight, centre, K.extend_onModel h D]

end OnModel

variable {R} [Nonempty ι] [Fintype α] [Fintype β] [Nonempty R.Label]

/-- **The state sum with another path at a vertex**: if the loop `ℓ` is added to the path there,
then the sum is the old one with the weight of the cone. -/
theorem sum_loop (hP : P.IsRegular) (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {positive : ι → Bool}
    (hp : K.HasSigns φ positive) (after : Bool) {ℓ : P.around.W → Path x x}
    (hℓ : ∀ q, q ≠ w → ℓ q = Path.refl x) {Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k}
    (hΨ : P.IsWeight R Ψ) :
    (P.withMap P.graph P.map fun q => (P.path q).trans (ℓ q)).sum φ R Ψ =
      P.sum φ R fun χ s => K.coneWeight R Ψ χ s after positive
        (bif after then (φ (.mk (ℓ w)))⁻¹ else φ (.mk (ℓ w))) := by
  classical
  obtain ⟨D⟩ := hP.nonempty_model
  obtain ⟨S, -⟩ := hP.exists_system φ
  obtain ⟨n, e, pos, mate, h⟩ := hP.isClosedPattern
  have : T2Space D.bordism.carrier := D.bare.t2Space
  have hs := hp.across hP h
  have hcov := K.isLensCover h hs D
  obtain ⟨δ, hδ⟩ := hcov.exists_depth
  obtain ⟨g, ζ, hζ⟩ := exists_pathsDegree_extend (V := D.bordism) (D.preimage_graph_subset hP) φ
    (P.map.comp (P.freeMap D.place)) fun q => P.path (P.freeMap D.place q)
  let θ : ∀ z, Path (g z) x := fun z => (ζ z).trans (ℓ (D.place z))
  have hθ : ∀ y, δ y = 0 →
      (θ (D.bordism.inEnd y)).Homotopic (ζ (D.bordism.inEnd y)) := fun y hy => by
    rw [show θ (D.bordism.inEnd y) = (ζ (D.bordism.inEnd y)).trans (Path.refl x) from
      congrArg (ζ (D.bordism.inEnd y)).trans (hℓ _ (K.place_ne_of_depth h D hs hδ hy))]
    exact Path.Homotopic.trans_refl _
  obtain ⟨U, η₁, hU, hUo, hUf, hin, -, hdeg, hsum⟩ := exists_lens_sum (V := D.bordism) (φ := φ)
    (T := S.onModel D) hcov hδ (fun _ => after) (S.isGlued_onModel D) (S.isOriented_onModel D)
    (fun a ha => (K.faceMapping_onModel_cases h D S hs hδ ha).imp id fun ⟨i, hi⟩ =>
      ⟨(), Fintype.equivFin ι i, fun q => (hi q).trans (congrArg (fun i => K.onModel h D
        (K.discTri i q)) ((Fintype.equivFin ι).symm_apply_apply i).symm)⟩)
    (fun _ i => by
      obtain ⟨a, ha, hq, ho⟩ :=
        K.exists_faceMapping_onModel h D S hP hp ((Fintype.equivFin ι).symm i)
      exact ⟨a, ha, hq, ho⟩) g ζ θ hθ
  -- the degrees of the collar
  set ρ := (holonomyDegree φ g η₁).comap (lensMap D.bordism (fun _ : Unit => K.pattern h hs)
    (fun _ => K.lensPlace h D) ())
  let F : C((K.pattern h hs).Space, D.cob.W) :=
    (K.onModel h D).comp ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩
  let m : (K.pattern h hs).Space → Path x x := fun z =>
    if z.1.2 = 0 then Path.refl x else ℓ (D.place (F z))
  have hm₀ : ∀ {z}, z.1.2 = 0 → φ (.mk (m z)) = 1 := fun {z} hz =>
    (congrArg (fun p => φ (.mk p)) (if_pos hz)).trans (map_one φ)
  have hβ : ∀ {a b}, a ∈ (K.pattern h hs).ends → b ∈ (K.pattern h hs).ends → ∀ p : Path a b,
      ρ.deg p = (φ (.mk (m a)))⁻¹ * (holonomyDegree φ g ζ).deg (p.map F.continuous) *
        φ (.mk (m b)) := fun {a b} ha hb p =>
    (hdeg () F (fun _ => rfl) (fun z => (ζ (F z)).trans (m z)) (fun z hz => by
      rw [show m z = Path.refl x from if_pos hz]
      exact Path.Homotopic.trans_refl _) (fun z hz => by
        by_cases h0 : z.1.2 = 0
        · rw [show m z = Path.refl x from if_pos h0]
          exact (Path.Homotopic.trans_refl _).trans
            (hθ _ ((hδ.eq () z.1.1).trans (by rw [← hz, h0, zero_div]))).symm
        · rw [show m z = ℓ (D.place (F z)) from if_neg h0]
          exact .refl _) ha hb p).trans (holonomy_trans_loops φ (g.comp F) _ _ _ _ p)
  have hρ : ∀ {a b}, a ∈ range (K.pattern h hs).inner → b ∈ range (K.pattern h hs).inner →
      ∀ p : Path a b, ρ.deg p = (holonomyDegree φ g ζ).deg (p.map ((K.onModel h D).continuous.comp
        (continuous_fst.comp continuous_subtype_val))) := fun {a b} ha hb p => by
    have h₀ : ∀ {z}, z ∈ range (K.pattern h hs).inner → φ (.mk (m z)) = 1 := by
      rintro _ ⟨y, rfl⟩
      exact hm₀ rfl
    rw [hβ (.inl ha) (.inl hb), h₀ ha, h₀ hb, inv_one, one_mul, mul_one]
  have hg : colourDeg ρ (K.collar h hs after) (K.newEdge h hs after none) =
      bif after then (φ (.mk (ℓ w)))⁻¹ else φ (.mk (ℓ w)) := by
    obtain ⟨i, a, b, p, h₀, hp, ha, hb⟩ := K.exists_colourDeg_newEdge h hs after ρ
    have ha' : a.1.1 = _ := (congrArg (fun z => z.1.1) p.source).symm.trans (hp 0)
    have hb' : b.1.1 = _ := (congrArg (fun z => z.1.1) p.target).symm.trans (hp 1)
    have hend : ∀ z : (K.pattern h hs).Space, z.1.1 = K.discTri i (stdSimplex.vertex l) →
        (z.1.2 = 0 ∨ z.1.2 = 1) → z ∈ (K.pattern h hs).ends := fun z hz hz' =>
      (K.pattern h hs).mem_ends_iff.2 (hz'.imp id fun hz' => by
        rw [hz', hz, moved_discTri, stdSimplex.vertex_coe, Pi.single_eq_same])
    have hm₁ : ∀ z : (K.pattern h hs).Space, z.1.1 = K.discTri i (stdSimplex.vertex l) →
        z.1.2 = 1 → m z = ℓ w := fun z hz hz' =>
      (if_neg (by rw [hz']; exact one_ne_zero)).trans (congrArg ℓ (
        (congrArg (fun y => D.place (K.onModel h D y)) hz).trans
          ((K.place_onModel h D i _).trans (K.face_vertex i))))
    have h₁ : (holonomyDegree φ g ζ).deg (p.map F.continuous) = 1 :=
      (holonomyDegree φ g ζ).deg_eq_one_of_const (p.map F.continuous) fun t =>
        congrArg (K.onModel h D) ((hp t).trans ha'.symm)
    rw [h₀]
    cases after
    · rw [hβ (hend a ha' (.inl ha)) (hend b hb' (.inr hb)), h₁, hm₀ ha, hm₁ b hb' hb, inv_one,
        one_mul, one_mul]
      rfl
    · rw [hβ (hend a ha' (.inr ha)) (hend b hb' (.inl hb)), h₁, hm₀ hb, hm₁ a ha' ha, mul_one,
        mul_one]
      rfl
  -- the sides and triangles off the disc
  have hfaces : ∀ f, f ∈ freeFaces U ↔ ∃ i, ∀ q, D.place (f q) = P.face i q := fun f =>
    (Set.ext_iff.1 hUf f).trans (S.mem_freeFaces_onModel D f)
  let E : Finset D.cob.W :=
    (U.edgeCentres ∩ (S.onModel D).edgeCentres).filter (· ∈ lensRest D.bordism δ)
  let E' : Finset D.cob.W :=
    (U.faceCentres ∩ (S.onModel D).faceCentres).filter (· ∈ lensRest D.bordism δ)
  let χ₀ : P.around.W → R.Label := fun _ => Classical.arbitrary R.Label
  let s₀ : P.around.W → ℕ := fun _ => 0
  have hface : ∀ t, ∃ a b, (∀ q, D.place (faceMapping (S.onModel D) a q) = P.face t q) ∧
      faceMapping U b = faceMapping (S.onModel D) a := fun t => by
    obtain ⟨a, ha, hq⟩ := S.exists_faceMapping_eq hP.isProper t
    obtain ⟨b, -, hb⟩ := hUf.ge ⟨a, ha, rfl⟩
    exact ⟨a, b, fun q => (S.place_toModel D _).trans (hq q), hb⟩
  have hy : ∀ ⦃χ χ' : D.cob.W → R.Label⦄ ⦃s s' : D.cob.W → ℕ⦄, EqOn χ χ' ↑E → EqOn s s' ↑E' →
      K.discValue R Ψ (extend D.place χ χ₀) (extend D.place s s₀) =
        K.discValue R Ψ (extend D.place χ' χ₀) (extend D.place s' s₀) := fun χ χ' s s' hχ hs' => by
    have hside : ∀ t m, (∀ z, D.place z = P.face t (sideMiddlePoint m) →
        z ∈ lensRest D.bordism δ) → extend D.place χ χ₀ (P.face t (sideMiddlePoint m)) =
          extend D.place χ' χ₀ (P.face t (sideMiddlePoint m)) := fun t m hz => by
      obtain ⟨a, b, hq, hb⟩ := hface t
      rw [← hq, D.injective_place.extend_apply, D.injective_place.extend_apply]
      exact hχ (Finset.mem_filter.2 ⟨Finset.mem_inter.2 ⟨hb ▸ faceMapping_side_mem U b m,
        faceMapping_side_mem _ a m⟩, hz _ (hq _)⟩)
    refine funext₂ fun μ r => hΨ (fun t m => ?_) fun t => ?_
    · by_cases ht : t ∈ range K.tri
      · obtain ⟨i, rfl⟩ := ht
        rcases Fin.eq_self_or_eq_succAbove l m with rfl | ⟨j, rfl⟩
        · rw [K.extend_mid_self hP, K.extend_mid_self hP]
          exact hside _ _ fun z => K.mem_lensRest_of_apply_eq_zero h D hs hδ (by simp)
        · rw [K.extend_mid_face, K.extend_mid_face]
      · rw [K.extend_mid_of_notMem hP _ _ ht, K.extend_mid_of_notMem hP _ _ ht]
        exact hside _ _ fun z => K.mem_lensRest h D hs hδ ht
    · by_cases ht : t ∈ range K.tri
      · obtain ⟨i, rfl⟩ := ht
        rw [K.extend_centre_face hP, K.extend_centre_face hP]
      · rw [K.extend_centre_of_notMem hP _ _ ht, K.extend_centre_of_notMem hP _ _ ht]
        obtain ⟨a, b, hq, hb⟩ := hface t
        rw [← hq, D.injective_place.extend_apply, D.injective_place.extend_apply]
        exact hs' (Finset.mem_filter.2 ⟨Finset.mem_inter.2
          ⟨hb ▸ U.mem_faceCentres.2 ⟨b.1, b.2, rfl⟩, (S.onModel D).mem_faceCentres.2
            ⟨a.1, a.2, rfl⟩⟩, K.mem_lensRest h D hs hδ ht (hq _)⟩)
  have key := systemSumWith_eq_of_isRimFunctional R.gp R.gn R.labelsOfDegree
    (fun a b e => Finset.range (R.rank a b e)) R.weight (PivotalCategoryB.categoryDim k (R.S 1)) hy
    (Finset.filter_subset _ _) (Finset.filter_subset _ _) (fun z hz => (Finset.mem_filter.1 hz).2)
    (fun z hz => (Finset.mem_filter.1 hz).2) fun y Φ hΦ =>
      hsum R.gp R.gn R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e)) R.weight
        (PivotalCategoryB.categoryDim k (R.S 1)) hc
        (fun _ l _ => FieldTheoryResults.SurgeryHQFT.weight_ne_zero R hγ l) Φ hΦ fun _ => y
  have hnew := D.sum_trans_loops (φ := φ) (R := R) hP hγ hc hU hUo hfaces hζ ℓ (θ := η₁)
    (fun z i m hz => by
      let y := D.endHomeomorph.symm ⟨_, mem_iUnion.2 ⟨i, mem_range_self (stdSimplex.vertex m)⟩⟩
      obtain rfl : D.bordism.inEnd y = z := D.injective_place
        ((congrArg Subtype.val (D.endHomeomorph.apply_symm_apply _)).trans hz.symm)
      exact (hin y).symm) hΨ
  have hold := D.sum_eq (φ := φ) (R := R) hP hγ hc (S.isGlued_onModel D) (S.isOriented_onModel D)
    (S.mem_freeFaces_onModel D) hζ (θ := ζ) (fun _ _ _ _ => .refl _)
    (K.isWeight_coneWeight after positive (bif after then (φ (.mk (ℓ w)))⁻¹ else φ (.mk (ℓ w))) hΨ)
  refine hnew.trans (Eq.trans ?_ hold.symm)
  simp only [Fintype.prod_unique] at key
  refine (congrArg (systemSumWith _ _ _ _ _ _ _ _) (funext₂ fun χ s => ?_)).trans
    (key.trans (systemSumWith_congr _ _ _ _ _ _ _ _ fun χ s hχ _ => ?_))
  · exact (K.discValue_onModel h D hP χ s χ₀ s₀).symm
  · refine Eq.trans (congrArg (fun F => collarKernel (K.collar h hs after) {z | z.1.2 = 0} ρ R.gp
      R.gn R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e)) R.weight
      (PivotalCategoryB.categoryDim k (R.S 1)) F (fun z => χ (K.onModel h D z.1.1))
      fun z => s (K.onModel h D z.1.1)) (funext₂ fun μ r => ?_))
        (K.collarKernel_onModel h D hs after hP hp S hρ hg hχ s χ₀ s₀)
    -- the two readings differ by the instances of membership alone
    refine Eq.trans ?_ (K.discValue_outer h hs after _ _ μ (fun _ => Classical.arbitrary R.Label) r
      fun _ => Classical.arbitrary ℕ)
    simp only [Finset.piecewise]

end FurtherTheorems.GraphHQFT.Region.Star

end
