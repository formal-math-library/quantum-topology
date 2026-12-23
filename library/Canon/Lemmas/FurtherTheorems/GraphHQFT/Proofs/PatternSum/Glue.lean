/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.Union
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Colouring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.NestedSum
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Seam
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Sides

/-!
# The state sum of a region glued from two parts

It is the sum over the colourings of the common triangles of the products of the state sums of the
parts with these colourings frozen.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.frozen`: the weight that freezes a colouring.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Gluing.sum_nested`: the state sum of a region glued from two parts,
  for a weight of both parts.
* `FurtherTheorems.GraphHQFT.Region.Gluing.sum_mul`: the same for a product of weights.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT DefectTQFT.TetraSystem FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface StateSum
open FieldTheoryResults.Orbifold (faceMapping)
open scoped Classical

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- Products over the images of two maps that identify the same points. -/
theorem prod_image_congr {ι α β M : Type*} [Fintype ι] [DecidableEq α] [DecidableEq β]
    [CommMonoid M] {f : ι → α} {f' : ι → β} (h : ∀ p q, f p = f q ↔ f' p = f' q) {w : α → M}
    {w' : β → M} (hw : ∀ p, w (f p) = w' (f' p)) :
    ∏ y ∈ Finset.univ.image f, w y = ∏ y ∈ Finset.univ.image f', w' y := by
  have hc : ∀ {y} (hy : y ∈ Finset.univ.image f), f (Finset.mem_image.1 hy).choose = y := fun hy =>
    (Finset.mem_image.1 hy).choose_spec.2
  refine Finset.prod_bij (fun y hy => f' (Finset.mem_image.1 hy).choose)
    (fun y hy => Finset.mem_image_of_mem _ (Finset.mem_univ _)) (fun y hy z hz e => ?_)
    (fun y hy => ?_) fun y hy => ?_
  · rw [← hc hy, ← hc hz]
    exact (h _ _).2 e
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hy
    have hp := Finset.mem_image_of_mem f (Finset.mem_univ p)
    exact ⟨f p, hp, (h _ _).1 (hc hp)⟩
  · rw [← hw, hc hy]

namespace Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G] {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ} {Y I : Type} [TopologicalSpace Y]
  {tri : I → C(stdSimplex ℝ (Fin 3), Y)} {d : I → Fin 3 → G}

/-- **The weight that freezes a colouring** of some triangles of a region. -/
def frozen (P : Region X x) (ι : I → P.Index) (c : Colouring tri d R) (χ : P.around.W → R.Label)
    (s : P.around.W → ℕ) : k :=
  if (∀ i m, χ (P.face (ι i) (sideMiddlePoint m)) = c.label i m) ∧
    ∀ i, s (P.face (ι i) stdSimplex.barycenter) = c.state i then 1 else 0

/-- Freezing a colouring on the space of a system. -/
theorem System.frozenAt_eq {P : Region X x} {φ : FundamentalGroup.Concat X x ≃* G}
    (hP : P.IsProper) (S : P.System φ) (ι : I → P.Index) (c : Colouring tri d R)
    {A B : Finset S.Space}
    (hA : ∀ z, z ∈ A ↔ ∃ p : I × Fin 3, S.place z = P.face (ι p.1) (sideMiddlePoint p.2))
    (hB : ∀ z, z ∈ B ↔ ∃ i, S.place z = P.face (ι i) stdSimplex.barycenter)
    {κ : S.Space → R.Label} {τ : S.Space → ℕ}
    (hκ : ∀ z i m, S.place z = P.face (ι i) (sideMiddlePoint m) → κ z = c.label i m)
    (hτ : ∀ z i, S.place z = P.face (ι i) stdSimplex.barycenter → τ z = c.state i)
    (χ : S.Space → R.Label) (s : S.Space → ℕ) (b : P.around.W → R.Label) (b' : P.around.W → ℕ) :
    (frozenAt A B κ τ χ s : k) = P.frozen ι c (extend S.place χ b) (extend S.place s b') := by
  have hex : ∀ i q, ∃ z, S.place z = P.face i q := fun i q => S.range_place.ge (hP.face_mem i q)
  have hi := S.isEmbedding.injective
  have key : ((∀ z ∈ A, χ z = κ z) ∧ ∀ z ∈ B, s z = τ z) ↔
      (∀ i m, extend S.place χ b (P.face (ι i) (sideMiddlePoint m)) = c.label i m) ∧
        ∀ i, extend S.place s b' (P.face (ι i) stdSimplex.barycenter) = c.state i := by
    refine and_congr ⟨fun h i m => ?_, fun h z hz => ?_⟩ ⟨fun h i => ?_, fun h z hz => ?_⟩
    · obtain ⟨z, hz⟩ := hex (ι i) (sideMiddlePoint m)
      rw [← hz, hi.extend_apply, h z ((hA z).2 ⟨(i, m), hz⟩), hκ z i m hz]
    · obtain ⟨⟨i, m⟩, hp⟩ := (hA z).1 hz
      rw [hκ z i m hp, ← h i m, ← hp, hi.extend_apply]
    · obtain ⟨z, hz⟩ := hex (ι i) stdSimplex.barycenter
      rw [← hz, hi.extend_apply, h z ((hB z).2 ⟨i, hz⟩), hτ z i hz]
    · obtain ⟨i, hp⟩ := (hB z).1 hz
      rw [hτ z i hp, ← h i, ← hp, hi.extend_apply]
  unfold frozenAt frozen
  split_ifs with h₁ h₂ h₂
  exacts [rfl, absurd (key.1 h₁) h₂, absurd (key.2 h₂) h₁, rfl]

/-- A weight on the space of a system sees the middles of edges and barycentres of faces only. -/
theorem System.weight_congr {P : Region X x} {φ : FundamentalGroup.Concat X x ≃* G}
    (hP : P.IsProper) (S : P.System φ) {Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k}
    (hΨ : P.IsWeight R Ψ) {χ χ' : S.Space → R.Label} {s s' : S.Space → ℕ}
    (hχ : EqOn χ χ' ↑S.system.edgeCentres) (hs : EqOn s s' ↑S.system.faceCentres)
    (b : P.around.W → R.Label) (b' : P.around.W → ℕ) :
    Ψ (extend S.place χ b) (extend S.place s b') =
      Ψ (extend S.place χ' b) (extend S.place s' b') := by
  have hi := S.isEmbedding.injective
  refine hΨ (fun i m => ?_) fun i => ?_
  · obtain ⟨a, -, ha⟩ := S.exists_faceMapping_eq hP i
    rw [← ha, hi.extend_apply, hi.extend_apply, hχ (faceMapping_side_mem S.system a m)]
  · obtain ⟨a, -, ha⟩ := S.exists_faceMapping_eq hP i
    rw [← ha, hi.extend_apply, hi.extend_apply]
    exact hs (S.system.mem_faceCentres.2 ⟨a.1, a.2, rfl⟩)

theorem IsWeight.frozen_mul {P : Region X x} (ι : I → P.Index) (c : Colouring tri d R)
    {Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k} (hΨ : P.IsWeight R Ψ) :
    P.IsWeight R fun χ s => P.frozen ι c χ s * Ψ χ s := fun χ χ' s s' hχ hs => by
  dsimp only
  rw [hΨ hχ hs]
  exact congrArg (· * _) (if_congr (and_congr (forall₂_congr fun i m => by rw [hχ])
    (forall_congr' fun i => by rw [hs])) rfl rfl)

/-- The values of two systems in turn, with a product of weights. -/
theorem System.value_value_mul {P Q : Region X x} {φ : FundamentalGroup.Concat X x ≃* G}
    (S : P.System φ) (T : Q.System φ) [Nonempty R.Label]
    (F Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k)
    (F' Ψ' : (Q.around.W → R.Label) → (Q.around.W → ℕ) → k) :
    S.value R (fun χ s => F χ s * T.value R fun μ r => F' μ r * (Ψ χ s * Ψ' μ r)) =
      S.value R (fun χ s => F χ s * Ψ χ s) * T.value R fun μ r => F' μ r * Ψ' μ r := by
  have h : ∀ a, (T.value R fun μ r => F' μ r * (a * Ψ' μ r)) =
      (T.value R fun μ r => F' μ r * Ψ' μ r) * a := fun a => by
    refine Eq.trans ?_ (systemSumWith_mul_const ..)
    exact congrArg (systemSumWith _ _ _ _ _ _ _ _) (funext₂ fun _ _ => by ring)
  simp only [h]
  refine Eq.trans ?_ (systemSumWith_mul_const ..)
  exact congrArg (systemSumWith _ _ _ _ _ _ _ _) (funext₂ fun _ _ => by ring)

namespace Gluing

variable {P₀ P₁ P : Region X x} {φ : FundamentalGroup.Concat X x ≃* G} (g : Gluing P₀ P₁ P φ)
  [Nonempty R.Label] [Fintype g.Common] {tri : g.Common → C(stdSimplex ℝ (Fin 3), Y)}
  {d : g.Common → Fin 3 → G}

/-- **The state sum of a region glued from two parts, in turn**: for a weight of both parts, by
systems in the parts. -/
theorem sum_nested (h₀ : P₀.IsProper) (h₁ : P₁.IsProper) (hP : P.IsRegular)
    (hγ : γ.IsGFusion k) (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (S₀ : P₀.System φ)
    (S₁ : P₁.System φ) (T : P.System φ) (hT : ∀ z, T.gauge z = 1)
    (htri : ∀ c c' q q', tri c q = tri c' q' ↔
      P₀.face (g.first c) q = P₀.face (g.first c') q')
    (hd : ∀ c m z, S₀.place z = P₀.face (g.first c) (sideMiddlePoint m) →
      colourDeg (g.left.pull S₀ T hT).degree S₀.system z = d c m)
    {Ψ : (P₀.around.W → R.Label) → (P₀.around.W → ℕ) → (P₁.around.W → R.Label) →
      (P₁.around.W → ℕ) → k} (hΨ₀ : ∀ μ r, P₀.IsWeight R fun χ s => Ψ χ s μ r)
    (hΨ₁ : ∀ χ s, P₁.IsWeight R (Ψ χ s))
    (hΨ : P.IsWeight R fun χ s => Ψ (χ ∘ g.left.map) (s ∘ g.left.map) (χ ∘ g.right.map)
      (s ∘ g.right.map)) :
    P.sum φ R (fun χ s => Ψ (χ ∘ g.left.map) (s ∘ g.left.map) (χ ∘ g.right.map)
        (s ∘ g.right.map)) = ∑ c : Colouring tri d R, c.norm *
      (g.left.pull S₀ T hT).value R fun χ s => P₀.frozen g.first c χ s *
        (g.right.pull S₁ T hT).value R fun μ r => P₁.frozen g.second c μ r * Ψ χ s μ r := by
  obtain ⟨U, e, hU₀, hU₁, hU, hloc, hfree⟩ := g.exists_union S₀ S₁ T h₀ h₁ hP
  let S : P.System φ :=
    { T with
      system := U
      isGlued := hU
      isLocalCycleAt := hloc
      mem_freeFaces := hfree }
  have hρ₀ : ∀ {u v : S₀.Space} (p : Path u v), (g.left.pull S₀ T hT).degree.deg p =
      T.degree.deg (p.map (g.left.lift S₀ T).continuous) := fun p => rfl
  have hρ₁ : ∀ {u v : S₁.Space} (p : Path u v), (g.right.pull S₁ T hT).degree.deg p =
      T.degree.deg (p.map (g.right.lift S₁ T).continuous) := fun p => rfl
  set i₀ := g.left.lift S₀ T
  set i₁ := g.right.lift S₁ T
  set side : g.Common × Fin 3 → T.Space := fun p => g.seam T h₀ p.1 (sideMiddlePoint p.2)
  set mid : g.Common → T.Space := fun c => g.seam T h₀ c stdSimplex.barycenter
  have hweight := systemSumWith_union_nested (ρ := T.degree) (ρ₁ := (g.left.pull S₀ T hT).degree)
    (ρ₂ := (g.right.pull S₁ T hT).degree) R.gp R.gn R.labelsOfDegree
    (fun a b e => Finset.range (R.rank a b e)) R.weight (PivotalCategoryB.categoryDim k (R.S 1))
    e (fun _ => rfl) (fun _ => rfl) hU₀ hU₁ hU hρ₀ hρ₁ hc
    (fun _ j _ => FieldTheoryResults.SurgeryHQFT.weight_ne_zero R hγ j)
    (Φ := fun χ s μ r => Ψ (extend S₀.place χ fun _ => Classical.arbitrary R.Label)
      (extend S₀.place s fun _ => 0) (extend S₁.place μ fun _ => Classical.arbitrary R.Label)
      (extend S₁.place r fun _ => 0))
    (fun _ _ _ _ hχ hs => funext₂ fun _ _ => S₀.weight_congr h₀ (hΨ₀ _ _) hχ hs _ _)
    fun _ _ _ _ _ _ hχ hs => S₁.weight_congr h₁ (hΨ₁ _ _) hχ hs _ _
  rw [sum_eq_value hP hγ hc S hΨ]
  refine Eq.trans (congrArg (systemSumWith _ _ _ _ _ _ _ _) (funext₂ fun χ s =>
    (g.left.weight_extend S₀ T h₀ (hΨ₀ _ _) χ s _ _ _ _).trans
      (g.right.weight_extend S₁ T h₁ (hΨ₁ _ _) χ s _ _ _ _))) (hweight.trans ?_)
  have hside : ∀ p q, side p = side q ↔ Colouring.side tri p = Colouring.side tri q := fun p q =>
    (g.seam_eq_seam_iff T h₀).trans (htri _ _ _ _).symm
  have hmid : Injective mid := fun c c' h => g.injective_first
    (S₀.eq_of_face_eq h₀ barycenter_ne_zero ((g.seam_eq_seam_iff T h₀).1 h)).1
  refine Eq.trans (sum_colouring (tri := tri) (d := d) (side := side) (mid := mid)
    (g.mem_edgeCentres_inter S₀ S₁ T h₀ h₁ hP) (g.mem_faceCentres_inter S₀ S₁ T h₀ h₁ hP)
    hside hmid ?_ ?_ _ _ _) (Finset.sum_congr rfl fun c _ => ?_)
  · rintro ⟨c, m⟩
    obtain ⟨a, -, ha, -⟩ := g.exists_faces S₀ S₁ T h₀ h₁ c
    have e : side (c, m) = i₀ (faceMapping S₀.system a (sideMiddlePoint m)) := (ha _).symm
    rw [e, hU₀.colourDeg_eq hρ₀ hU (faceMapping_side_mem S₀.system a m)]
    exact congrArg R.labelsOfDegree
      (hd c m _ ((g.left_lift_eq_seam_iff S₀ T h₀).1 (ha _)))
  · intro χ c
    obtain ⟨a, -, ha, -⟩ := g.exists_faces S₀ S₁ T h₀ h₁ c
    have hm : ∀ m, U.edgeCentre (e (.inl a.1)) (a.2.succAbove (m.succAbove 0))
        (a.2.succAbove (m.succAbove 1)) = side (c, m) := fun m =>
      (hU₀.edgeCentre_eq a.1 _ _).trans ((congrArg i₀ (edgeCentre_succAbove S₀.system a m)).trans
        (ha (sideMiddlePoint m)))
    have hc : mid c = U.faceCentre (e (.inl a.1)) a.2 :=
      (ha _).symm.trans (hU₀.faceCentre_eq a.1 a.2).symm
    rw [hc, stateSet_faceCentre, ← hm, ← hm, ← hm]
    rfl
  · have hfac : (uncurry c.label).FactorsThrough side := fun p q h =>
      c.label_eq _ _ _ _ ((hside p q).1 h)
    have hmem : ∀ {V V' : Type} (A : Finset V) (B : Finset V') {f : V → T.Space} (f' : V' → T.Space)
        (_ : Injective f) z, z ∈ A.filter (fun z => f z ∈ B.image f') ↔
          f z ∈ A.image f ∩ B.image f' := fun A B f f' hf z => by
      rw [Finset.mem_filter, Finset.mem_inter, hf.mem_finset_image]
    have hmem' : ∀ {V V' : Type} (A : Finset V) (B : Finset V') {f : V → T.Space}
        (f' : V' → T.Space) (_ : Injective f) z, z ∈ A.filter (fun z => f z ∈ B.image f') ↔
          f z ∈ B.image f' ∩ A.image f := fun A B f f' hf z => by
      rw [hmem A B f' hf, Finset.inter_comm]
    refine congrArg₂ (· * ·) ?_ (congrArg (systemSumWith _ _ _ _ _ _ _ _) (funext₂ fun χ s =>
      congrArg₂ (· * ·) (S₀.frozenAt_eq h₀ g.first c (fun z => ?_) (fun z => ?_)
        (fun z i m hz => ?_) (fun z i hz => ?_) χ s _ _) (congrArg (systemSumWith _ _ _ _ _ _ _ _)
          (funext₂ fun μ r => congrArg (· * _) (S₁.frozenAt_eq h₁ g.second c (fun z => ?_)
            (fun z => ?_) (fun z i m hz => ?_) (fun z i hz => ?_) μ r _ _)))))
    · rw [Colouring.norm, ← Finset.prod_const, ← Finset.prod_const]
      have hV : S₀.system.vertexPoints.image i₀ ∩ S₁.system.vertexPoints.image i₁ =
          Finset.univ.image fun p : g.Common × Fin 3 =>
            g.seam T h₀ p.1 (stdSimplex.vertex p.2) := by
        ext z
        simpa using g.mem_vertexPoints_inter S₀ S₁ T h₀ h₁ hP z
      have hE : S₀.system.edgeCentres.image i₀ ∩ S₁.system.edgeCentres.image i₁ =
          Finset.univ.image side := by
        ext z
        simpa using g.mem_edgeCentres_inter S₀ S₁ T h₀ h₁ hP z
      refine (congrArg₂ (· * ·) (Finset.prod_congr hV fun _ _ => rfl)
        (congrArg (·⁻¹) (Finset.prod_congr hE fun _ _ => rfl))).trans ?_
      refine congrArg₂ (· * ·) (prod_image_congr (fun p q => ?_) fun _ => rfl)
        (congrArg (·⁻¹) (prod_image_congr hside fun p => ?_))
      · exact (g.seam_eq_seam_iff T h₀).trans (htri _ _ _ _).symm
      · rw [hfac.extend_apply, (show (uncurry c.label).FactorsThrough (Colouring.side tri) from
          fun p q h => c.label_eq _ _ _ _ h).extend_apply]
    · exact (hmem _ _ _ (g.left.injective_lift S₀ T) z).trans
        ((g.mem_edgeCentres_inter S₀ S₁ T h₀ h₁ hP _).trans
          (exists_congr fun p => eq_comm.trans (g.left_lift_eq_seam_iff S₀ T h₀)))
    · exact (hmem _ _ _ (g.left.injective_lift S₀ T) z).trans
        ((g.mem_faceCentres_inter S₀ S₁ T h₀ h₁ hP _).trans
          (exists_congr fun p => eq_comm.trans (g.left_lift_eq_seam_iff S₀ T h₀)))
    · exact (congrArg (extend side (uncurry c.label) _)
        ((g.left_lift_eq_seam_iff S₀ T h₀).2 hz)).trans (hfac.extend_apply _ (i, m))
    · exact (congrArg (extend mid c.state _)
        ((g.left_lift_eq_seam_iff S₀ T h₀).2 hz)).trans (hmid.extend_apply _ _ i)
    · exact (hmem' _ _ _ (g.right.injective_lift S₁ T) z).trans
        ((g.mem_edgeCentres_inter S₀ S₁ T h₀ h₁ hP _).trans
          (exists_congr fun p => eq_comm.trans (g.right_lift_eq_seam_iff S₁ T h₀ h₁)))
    · exact (hmem' _ _ _ (g.right.injective_lift S₁ T) z).trans
        ((g.mem_faceCentres_inter S₀ S₁ T h₀ h₁ hP _).trans
          (exists_congr fun p => eq_comm.trans (g.right_lift_eq_seam_iff S₁ T h₀ h₁)))
    · exact (congrArg (extend side (uncurry c.label) _)
        ((g.right_lift_eq_seam_iff S₁ T h₀ h₁).2 hz)).trans (hfac.extend_apply _ (i, m))
    · exact (congrArg (extend mid c.state _)
        ((g.right_lift_eq_seam_iff S₁ T h₀ h₁).2 hz)).trans (hmid.extend_apply _ _ i)

/-- **The state sum of a region glued from two parts**, by systems in the parts. -/
theorem sum_mul_of_system (h₀ : P₀.IsProper) (h₁ : P₁.IsProper) (hP : P.IsRegular)
    (hγ : γ.IsGFusion k) (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (S₀ : P₀.System φ)
    (S₁ : P₁.System φ) (T : P.System φ) (hT : ∀ z, T.gauge z = 1)
    (htri : ∀ c c' q q', tri c q = tri c' q' ↔
      P₀.face (g.first c) q = P₀.face (g.first c') q')
    (hd : ∀ c m z, S₀.place z = P₀.face (g.first c) (sideMiddlePoint m) →
      colourDeg (g.left.pull S₀ T hT).degree S₀.system z = d c m)
    {Ψ₀ : (P₀.around.W → R.Label) → (P₀.around.W → ℕ) → k} (hΨ₀ : P₀.IsWeight R Ψ₀)
    {Ψ₁ : (P₁.around.W → R.Label) → (P₁.around.W → ℕ) → k} (hΨ₁ : P₁.IsWeight R Ψ₁)
    (hΨ : P.IsWeight R fun χ s => Ψ₀ (χ ∘ g.left.map) (s ∘ g.left.map) *
      Ψ₁ (χ ∘ g.right.map) (s ∘ g.right.map)) :
    P.sum φ R (fun χ s => Ψ₀ (χ ∘ g.left.map) (s ∘ g.left.map) *
        Ψ₁ (χ ∘ g.right.map) (s ∘ g.right.map)) =
      ∑ c : Colouring tri d R, c.norm *
        (g.left.pull S₀ T hT).value R (fun χ s => P₀.frozen g.first c χ s * Ψ₀ χ s) *
          (g.right.pull S₁ T hT).value R (fun χ s => P₁.frozen g.second c χ s * Ψ₁ χ s) := by
  refine (g.sum_nested h₀ h₁ hP hγ hc S₀ S₁ T hT htri hd (Ψ := fun χ s μ r => Ψ₀ χ s * Ψ₁ μ r)
    (fun μ r χ χ' s s' hχ hs => congrArg (· * _) (hΨ₀ hχ hs))
    (fun χ s μ μ' r r' hμ hr => congrArg (_ * ·) (hΨ₁ hμ hr)) hΨ).trans
      (Finset.sum_congr rfl fun c _ => ?_)
  exact (congrArg (c.norm * ·) (System.value_value_mul ..)).trans (mul_assoc ..).symm

/-- **The state sum of a region glued from two regular parts.** -/
theorem sum_mul (h₀ : P₀.IsRegular) (h₁ : P₁.IsRegular) (hP : P.IsRegular) (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (htri : ∀ c c' q q', tri c q = tri c' q' ↔
      P₀.face (g.first c) q = P₀.face (g.first c') q')
    (hd : ∀ c m, P₀.IsSideDegree φ (g.first c) m (d c m))
    {Ψ₀ : (P₀.around.W → R.Label) → (P₀.around.W → ℕ) → k} (hΨ₀ : P₀.IsWeight R Ψ₀)
    {Ψ₁ : (P₁.around.W → R.Label) → (P₁.around.W → ℕ) → k} (hΨ₁ : P₁.IsWeight R Ψ₁)
    (hΨ : P.IsWeight R fun χ s => Ψ₀ (χ ∘ g.left.map) (s ∘ g.left.map) *
      Ψ₁ (χ ∘ g.right.map) (s ∘ g.right.map)) :
    P.sum φ R (fun χ s => Ψ₀ (χ ∘ g.left.map) (s ∘ g.left.map) *
        Ψ₁ (χ ∘ g.right.map) (s ∘ g.right.map)) =
      ∑ c : Colouring tri d R, c.norm *
        P₀.sum φ R (fun χ s => P₀.frozen g.first c χ s * Ψ₀ χ s) *
          P₁.sum φ R (fun χ s => P₁.frozen g.second c χ s * Ψ₁ χ s) := by
  obtain ⟨T, hT⟩ := hP.exists_system φ
  obtain ⟨S₀, -⟩ := h₀.exists_system φ
  obtain ⟨S₁, -⟩ := h₁.exists_system φ
  refine (g.sum_mul_of_system h₀.isProper h₁.isProper hP hγ hc S₀ S₁ T hT htri
    (fun c m => hd c m (g.left.pull S₀ T hT)) hΨ₀ hΨ₁ hΨ).trans (Finset.sum_congr rfl fun c _ => ?_)
  rw [sum_eq_value h₀ hγ hc (g.left.pull S₀ T hT) (hΨ₀.frozen_mul g.first c),
    sum_eq_value h₁ hγ hc (g.right.pull S₁ T hT) (hΨ₁.frozen_mul g.second c)]

/-- **The state sum of a disjoint union** is the product. -/
theorem sum_mul_of_isEmpty [IsEmpty g.Common] (h₀ : P₀.IsRegular) (h₁ : P₁.IsRegular)
    (hP : P.IsRegular) (hγ : γ.IsGFusion k) (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    {Ψ₀ : (P₀.around.W → R.Label) → (P₀.around.W → ℕ) → k} (hΨ₀ : P₀.IsWeight R Ψ₀)
    {Ψ₁ : (P₁.around.W → R.Label) → (P₁.around.W → ℕ) → k} (hΨ₁ : P₁.IsWeight R Ψ₁)
    (hΨ : P.IsWeight R fun χ s => Ψ₀ (χ ∘ g.left.map) (s ∘ g.left.map) *
      Ψ₁ (χ ∘ g.right.map) (s ∘ g.right.map)) :
    P.sum φ R (fun χ s => Ψ₀ (χ ∘ g.left.map) (s ∘ g.left.map) *
        Ψ₁ (χ ∘ g.right.map) (s ∘ g.right.map)) = P₀.sum φ R Ψ₀ * P₁.sum φ R Ψ₁ := by
  let c : Colouring (fun i : g.Common => P₀.face (g.first i)) (fun _ _ => 1) R :=
    ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  have : Subsingleton (Colouring (fun i : g.Common => P₀.face (g.first i)) (fun _ _ => 1) R) :=
    ⟨fun _ _ => Colouring.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  rw [g.sum_mul h₀ h₁ hP hγ hc (fun _ _ _ _ => Iff.rfl) isEmptyElim hΨ₀ hΨ₁ hΨ,
    Fintype.sum_subsingleton _ c]
  simp [Colouring.norm, frozen]

end Gluing

end Region

end FurtherTheorems.GraphHQFT

end
