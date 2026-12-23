/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lasagna.SkeinModule
import Canon.Lemmas.Lasagna.KoszulSign
import Canon.Lasagna.Transport
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Skein lasagna modules under diffeomorphisms

An orientation-preserving diffeomorphism carries labelled fillings to labelled fillings of the
same bidegree and relators to relators, so it induces an isomorphism of skein lasagna modules.

## Main results

* `Lasagna.SkeinModule.exists_linearEquiv_push`: the isomorphism.
* `Lasagna.SkeinModule.mk_eq_of_eqOn_balls`: a class depends on the balls only through their
  values on the closed unit ball.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Metric Module

noncomputable section

namespace Lasagna

universe u v w

variable {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type u} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {W' : Type u} [TopologicalSpace W'] [ChartedSpace H' W']
  [IsManifold I' ∞ W'] [T2Space W']
  {o : Manifold.Orientation I W} {o' : Manifold.Orientation I' W'}
  {bd : OrientedFramedLink I W} {bd' : OrientedFramedLink I' W'}

omit [T2Space W] [T2Space W'] in
/-- A link carried by a diffeomorphism is carried back by the inverse. -/
theorem OrientedFramedLink.IsMappedTo.symm {f : W ≃ₘ^∞⟮I, I'⟯ W'} (h : bd.IsMappedTo f bd') :
    bd'.IsMappedTo f.symm bd :=
  ⟨by rw [← h.1, image_image]; simp only [tangentMap_symm_tangentMap, image_id'],
    by rw [← h.2, image_image]; simp only [tangentMap_symm_tangentMap, image_id']⟩

variable (f : W ≃ₘ^∞⟮I, I'⟯ W') (hf : o.Preserves o' f)

/-- The image of the image of a filling under the inverse is the filling. -/
theorem Filling.push_push_symm (hbd : bd.IsMappedTo f bd') {ι : Type} [Finite ι]
    {L : ι → SphereLink} (F : Filling o bd L) :
    (F.push f hf hbd).push f.symm hf.diffeomorph_symm hbd.symm = F := by
  obtain ⟨b, S, _, _, _, _, _, _, _⟩ := F
  have hb : (fun i => ((b i).push f hf).push f.symm hf.diffeomorph_symm) = b := by
    funext i
    rcases b i with ⟨t, ht⟩
    simp only [Ball.push]
    congr 1
    exact funext fun p => f.symm_apply_apply (t p)
  have hS : (S.push f).push f.symm = S := by
    ext x
    · simp [Surface.push, image_image]
    · simp [Surface.push, image_image]
    · simp [Surface.push, image_image, Prod.map, tangentMap_symm_tangentMap]
    · simp [Surface.push, image_image, tangentMap_symm_tangentMap]
  unfold Filling.push
  congr 1

namespace LabelledFilling

/-- The image of a labelled filling, with the same labels. -/
def push (hbd : bd.IsMappedTo f bd') (F : LabelledFilling A o bd) : LabelledFilling A o' bd' :=
  ⟨F.numBalls, F.link, F.filling.push f hf hbd, F.labelDegree, F.label⟩

/-- The image of a labelled filling has the same bidegree. -/
theorem degree_push (hbd : bd.IsMappedTo f bd') (F : LabelledFilling A o bd) :
    (F.push f hf hbd).degree = F.degree := by
  have h := AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
    (f.toHomeomorph.image F.filling.surface.carrier)
  simp only [degree, Surface.degree]
  change _ + (0, _ * AlgebraicTopology.eulerCharacteristic
    ↥(f.toHomeomorph '' F.filling.surface.carrier)) = _
  rw [← h]
  rfl

/-- The image of the image under the inverse is the labelled filling. -/
theorem push_push_symm (hbd : bd.IsMappedTo f bd') (F : LabelledFilling A o bd) :
    (F.push f hf hbd).push f.symm hf.diffeomorph_symm hbd.symm = F := by
  obtain ⟨n, L, G, d, v⟩ := F
  exact congrArg (fun Q => (⟨n, L, Q, d, v⟩ : LabelledFilling A o bd))
    (Filling.push_push_symm f hf hbd G)

/-- A diffeomorphism gives a bijection of the labelled fillings. -/
def pushEquiv (hbd : bd.IsMappedTo f bd') : LabelledFilling A o bd ≃ LabelledFilling A o' bd' where
  toFun := push f hf hbd
  invFun := push f.symm hf.diffeomorph_symm hbd.symm
  left_inv := push_push_symm f hf hbd
  right_inv := push_push_symm f.symm hf.diffeomorph_symm hbd.symm

end LabelledFilling

/-- The image of a relator of isotopy is a relator of isotopy. -/
theorem mapDomain_mem_isotopyRelators (hbd : bd.IsMappedTo f bd')
    {r : LabelledFilling A o bd →₀ R} (hr : r ∈ isotopyRelators A o bd) :
    r.mapDomain (LabelledFilling.push f hf hbd) ∈ isotopyRelators A o' bd' := by
  obtain ⟨F, F', ψ, e, g, hψ, h0, hfix, hG, hlab, rfl⟩ := hr
  refine ⟨F.push f hf hbd, F'.push f hf hbd, fun u => (f.symm.trans (ψ u)).trans f, e, g, ?_,
    fun x => ?_, fun u x hx => ?_, hG.push f hf, hlab, ?_⟩
  · change ContMDiff _ _ _ fun q : ℝ × W' => f (ψ q.1 (f.symm q.2))
    exact f.contMDiff.comp
      (hψ.comp (contMDiff_fst.prodMk (f.symm.contMDiff.comp contMDiff_snd)))
  · exact (congrArg f (h0 _)).trans (f.apply_symm_apply x)
  · have hx' : f.symm x ∈ I.boundary W :=
      (f.symm.image_boundary (by simp : (∞ : WithTop ℕ∞) ≠ 0)).subset (mem_image_of_mem _ hx)
    exact (congrArg f (hfix u _ hx')).trans (f.apply_symm_apply x)
  · simp only [Finsupp.smul_single, Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
    rfl

/-- The image of a relator is a relator. -/
theorem mapDomain_mem_relators (hbd : bd.IsMappedTo f bd') {r : LabelledFilling A o bd →₀ R}
    (hr : r ∈ linearityRelators A o bd ∪ isotopyRelators A o bd ∪ evaluationRelators A o bd) :
    r.mapDomain (LabelledFilling.push f hf hbd) ∈
      linearityRelators A o' bd' ∪ isotopyRelators A o' bd' ∪ evaluationRelators A o' bd' := by
  rcases hr with (⟨n, L, F, d, v, i, a, b, x, y, rfl⟩ | hr) | hr
  · refine Or.inl (Or.inl ⟨n, L, F.push f hf hbd, d, v, i, a, b, x, y, ?_⟩)
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    rfl
  · exact Or.inl (Or.inr (mapDomain_mem_isotopyRelators f hf hbd hr))
  · obtain ⟨n₁, n₂, L₁, L₂, K, D, F₂, F, d₁, d₂, v₁, v₂, hins, rfl⟩ := hr
    refine Or.inr ⟨n₁, n₂, L₁, L₂, K, D, F₂.push f hf hbd, F.push f hf hbd, d₁, d₂, v₁, v₂,
      hins.push f hf, ?_⟩
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
    rfl

namespace SkeinModule

/-- An orientation-preserving diffeomorphism carrying the boundary link to the boundary link
induces an isomorphism of skein lasagna modules which takes the class of a labelled filling to
that of its image and keeps the bidegrees. -/
theorem exists_linearEquiv_push (hbd : bd.IsMappedTo f bd') :
    ∃ Φ : SkeinModule A o bd ≃ₗ[R] SkeinModule A o' bd',
      (∀ F, Φ (mk F) = mk (LabelledFilling.push f hf hbd F)) ∧
      ∀ p, Submodule.map (Φ : SkeinModule A o bd →ₗ[R] SkeinModule A o' bd')
        (gradedPiece A o bd p) = gradedPiece A o' bd' p := by
  let P := LabelledFilling.pushEquiv (A := A) f hf hbd
  let M : (LabelledFilling A o bd →₀ R) ≃ₗ[R] (LabelledFilling A o' bd' →₀ R) :=
    Finsupp.domLCongr P
  let S := linearityRelators A o bd ∪ isotopyRelators A o bd ∪ evaluationRelators A o bd
  let S' := linearityRelators A o' bd' ∪ isotopyRelators A o' bd' ∪ evaluationRelators A o' bd'
  have hM : ∀ r, M r = r.mapDomain P := fun r => by
    simp [M, Finsupp.equivMapDomain_eq_mapDomain]
  have hS : M '' S = S' := by
    refine subset_antisymm ?_ fun r hr => ?_
    · rintro _ ⟨r, hr, rfl⟩
      rw [hM]
      exact mapDomain_mem_relators f hf hbd hr
    · refine ⟨M.symm r, ?_, M.apply_symm_apply r⟩
      have h : M.symm r = r.mapDomain P.symm := by
        simp [M, Finsupp.equivMapDomain_eq_mapDomain]
      rw [h]
      exact mapDomain_mem_relators f.symm hf.diffeomorph_symm hbd.symm hr
  have hspan : (Submodule.span R S).map (M : _ →ₗ[R] _) = Submodule.span R S' := by
    rw [Submodule.map_span]
    exact congrArg _ hS
  let Φ := Submodule.Quotient.equiv (Submodule.span R S) (Submodule.span R S') M hspan
  have hΦ : ∀ F, Φ (mk F) = mk (LabelledFilling.push f hf hbd F) := fun F => by
    refine congrArg Submodule.Quotient.mk ?_
    exact (hM _).trans Finsupp.mapDomain_single
  refine ⟨Φ, hΦ, fun p => ?_⟩
  rw [gradedPiece, gradedPiece, Submodule.map_span, image_image]
  refine congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨F, hF, rfl⟩
    exact ⟨_, (LabelledFilling.degree_push f hf hbd F).trans hF, (hΦ F).symm⟩
  · rintro ⟨G, hG, rfl⟩
    refine ⟨P.symm G, ?_, (hΦ _).trans (congrArg mk (P.apply_symm_apply G))⟩
    exact (LabelledFilling.degree_push f.symm hf.diffeomorph_symm hbd.symm G).trans hG

/-- Two fillings with the same links, the same labels and the same surface whose balls agree on
the closed unit ball have the same class. -/
theorem mk_eq_of_eqOn_balls {n : ℕ} {L : Fin n → SphereLink} {F G : Filling o bd L}
    (hball : ∀ i, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (G.ball i).toFun p = (F.ball i).toFun p)
    (hc : F.surface.carrier = G.surface.carrier) (hfr : F.surface.frames = G.surface.frames)
    (hn : F.surface.normal = G.surface.normal) (d : Fin n → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)) :
    (mk ⟨n, L, F, d, v⟩ : SkeinModule A o bd) = mk ⟨n, L, G, d, v⟩ := by
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl (Or.inr ?_)))
  have hid : ∀ i, (L i).IsMappedTo
      (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) (L i) := fun i => by
    simp [OrientedFramedLink.IsMappedTo, Diffeomorph.coe_refl, tangentMap_id]
  refine ⟨⟨n, L, F, d, v⟩, ⟨n, L, G, d, v⟩, fun _ => Diffeomorph.refl I W ∞, Equiv.refl _,
    fun _ => Diffeomorph.refl _ _ ∞, contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
    ⟨?_, ?_, ?_, fun i => ?_, fun i p => ?_,
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, hid⟩, fun i => ?_,
    by rw [koszulSign_refl, Units.val_one, one_smul]⟩
  · simpa using hc
  · simpa [tangentMap_id, Prod.map, Diffeomorph.coe_refl] using hfr
  · simpa [tangentMap_id, Diffeomorph.coe_refl] using hn
  · simp only [Diffeomorph.coe_refl, image_id]
    exact image_congr fun p hp => (hball i p hp).symm
  · exact (hball i p (sphere_subset_closedBall p.2)).symm
  · exact congrArg _ (A.transport_refl' _ _ _ _ _).symm

end SkeinModule

end Lasagna

end
