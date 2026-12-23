import Canon.Lemmas.ChernSimons.SeifertStar.KeyChain
import Canon.Lemmas.GukovManolescu.Proofs.PlumbedKnotInversion
import Canon.Lemmas.Manifold3.SurgeryMapDisc
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Lemmas.FurtherTheorems.PlumbedSurgery.ChainedLink

/-!
# The plumbed knot of a leaf

A plumbed manifold is the surgery along the plumbing link of its tree.  The circle fibre over the
sphere of a vertex `v` is then the image of a meridian of the component of `v`.  If a leaf is added
to the tree at `v`, the knot of the leaf is this fibre.

## Main results

* `Plumbing.isPlumbedKnot_iff_exists_meridian`: the plumbed knot of a leaf is the circle fibre.
* `Plumbing.Graph.IsPlumbingPresentation.exists_isKnotPresentation`: the same in every manifold.
-/

open Metric Knot
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- A surgery map along a tube is one along the tube squeezed into the discs of radius `1/4`. -/
theorem IsSurgeryMap.squash_sixteen {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {L : Link (𝓡 3) Y n} {T : Tube L} {p q : Fin n → ℤ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M} {g : Y → M}
    (hg : IsSurgeryMap oY T p q oM g) :
    IsSurgeryMap oY (T.squash (fun _ => 16) fun _ => by norm_num) p q oM g := by
  have h := (hg.of_univBall (T' := (T.squash (fun _ => 16) fun _ => by norm_num).scale (1 / 4)
    (by norm_num)) (R := fun _ => 1 / 4) (fun _ => by norm_num) fun i x => ?_).scale
      (c := 4) (by norm_num)
  · refine h.of_equiv _ (Equiv.refl _) fun i x => ?_
    obtain ⟨t, w⟩ := x
    rw [Equiv.refl_apply, Tube.scale_apply, Tube.scale_apply]
    congr 2
    push_cast
    ring
  · obtain ⟨t, w⟩ := x
    rw [Tube.scale_apply, Tube.squash_apply, Kirby.univBall_zero_apply (by norm_num)]
    congr 2
    rw [radialShrink, Complex.normSq_eq_norm_sq, Complex.real_smul, norm_mul, mul_pow]
    norm_num
    rw [show 16 * (1 / 16 * ‖w‖ ^ 2) = ‖w‖ ^ 2 by ring]
    ring

end Manifold3

namespace Plumbing

variable {s : ℕ} {Γ : Graph (s + 1)} {v₀ : Fin (s + 1)} {v : Fin s}
  {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s} {T : Tube L}

/-- The vertices can be numbered so that a given one is the last. -/
theorem exists_equiv_last (v₀ : Fin (s + 1)) :
    ∃ e : Equiv.Perm (Fin (s + 1)), e v₀ = Fin.last s ∧ ∀ i, e (v₀.succAbove i) = i.castSucc :=
  ⟨(finSuccEquiv' v₀).trans (finSuccEquiv' (Fin.last s)).symm, by simp, fun i => by simp⟩

/-- A tree without a leaf is a tree. -/
theorem Graph.isTree_deleteVertex (hΓ : Γ.graph.IsTree)
    (hv : ∀ w, Γ.graph.Adj v₀ w ↔ w = v₀.succAbove v) : (Γ.deleteVertex v₀).graph.IsTree := by
  classical
  have h : (Γ.graph.induce {v₀}ᶜ).IsTree :=
    ⟨hΓ.connected.induce_compl_singleton_of_degree_eq_one
      (SimpleGraph.degree_eq_one_iff_existsUnique_adj.2 ⟨_, (hv _).2 rfl, fun w => (hv w).1⟩),
      hΓ.isAcyclic.induce _⟩
  exact (SimpleGraph.Iso.comap (finSuccAboveEquiv v₀) (Γ.graph.induce {v₀}ᶜ)).isTree_iff.2 h

/-- The meridian of the component of a leaf's neighbour completes a chained link. -/
theorem isChainedLink_withMeridianLink_perm (hL : IsChainedLink (Γ.deleteVertex v₀).graph L)
    (T : Tube L) (hΓ : Γ.graph.IsTree) (hv : ∀ w, Γ.graph.Adj v₀ w ↔ w = v₀.succAbove v)
    {e : Equiv.Perm (Fin (s + 1))} (he₀ : e v₀ = Fin.last s)
    (he : ∀ i, e (v₀.succAbove i) = i.castSucc) :
    IsChainedLink Γ.graph ((T.withMeridianLink v).sublink e.toEmbedding) := by
  have he' : ∀ i, e.symm (Fin.castSucc i) = v₀.succAbove i := fun i => e.symm_apply_eq.2 (he i).symm
  have h := ChernSimons.SeifertStar.isChainedLink_perm
    (FurtherTheorems.PlumbedSurgery.isChainedLink_withMeridianLink (G' := Γ.graph.comap e.symm) hL T v
      ((SimpleGraph.Iso.comap e.symm Γ.graph).isTree_iff.2 hΓ) (fun a b hab => by
        rw [SimpleGraph.comap_adj, he', he']
        exact hab) (by
        rw [SimpleGraph.comap_adj, he', e.symm_apply_eq.2 he₀.symm]
        exact ((hv _).2 rfl).symm)) e
  rwa [SimpleGraph.comap_comap, e.symm_comp_self, SimpleGraph.comap_id] at h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- **The fibre over a vertex.**  Let the surgery map `φ` present the plumbed manifold of a tree
without its leaf `v₀`.  Then `φ` presents the knot of `v₀`, and this knot is the image of the
meridian of the component joined to `v₀`. -/
theorem Graph.IsPlumbingPresentation.exists_isKnotPresentation
    (h : (Γ.deleteVertex v₀).IsPlumbingPresentation T o φ) (hΓ : Γ.graph.IsTree)
    (hv : ∀ w, Γ.graph.Adj v₀ w ↔ w = v₀.succAbove v) :
    ∃ (L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s + 1)) (T' : Tube L'),
      Γ.IsKnotPresentation v₀ T' o φ ∧ ∀ t, L' v₀ t = T.meridian v 0 t := by
  obtain ⟨⟨hL, hf⟩, -, hφ⟩ := h
  have hT := hφ.2.1
  obtain ⟨e, he₀, he⟩ := exists_equiv_last v₀
  -- the tube of the longer link, squeezed alike at the old components
  let S : Fin (s + 1) → ℝ := Fin.snoc (fun a => if a = v then 0 else 16) 0
  have hS : ∀ i, 0 ≤ S i := Fin.lastCases (by simp [S]) fun a => by
    simp only [S, Fin.snoc_castSucc]
    split_ifs <;> norm_num
  set T₁ := (T.splitTube v 0 hT).squash S hS with hT₁
  have h₁ : ∀ a x, T₁ (Fin.castSucc a) x = T.squash (fun _ => 16) (fun _ => by norm_num) a x := by
    rintro a ⟨t, w⟩
    rw [hT₁, Tube.squash_apply, Tube.squash_apply, Tube.splitTube_castSucc]
    by_cases ha : a = v
    · subst ha
      simp [S, Tube.splitBase_self]
    · rw [Tube.splitBase_of_ne _ _ _ ha]
      simp [S, ha]
  obtain ⟨T₂, hT₂, hk, hne⟩ := (T₁.sublink e.toEmbedding).exists_reframe (fun i =>
    Tube.squash_preservesOrientation (T.preservesOrientation_splitTube v 0 hT) S hS (e i)) v₀
      (Γ.weight v₀)
  have h₂ : ∀ a x, T₂ (v₀.succAbove a) x = T.squash (fun _ => 16) (fun _ => by norm_num) a x :=
    fun a x => (hne _ (Fin.succAbove_ne v₀ a) x).trans <| by
      rw [← h₁, ← he]
      rfl
  have hfr : ∀ i, (T₂.corePair i).sphereLinkingNumber 0 1 = Γ.weight i := fun i => by
    rcases eq_or_ne i v₀ with rfl | hi
    · exact hk
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hi
      rw [Tube.corePair_congr (h₂ a), Tube.sphereLinkingNumber_corePair_squash, hf]
      rfl
  have hs := hφ.squash_sixteen.of_equiv (T₂.sublink (Fin.succAboveEmb v₀)) (Equiv.refl _)
    fun a x => h₂ a x
  obtain ⟨L', T', h', hv'⟩ := FurtherTheory.exists_isKnotPresentation_of_isSurgeryMap (v₀ := v₀)
    ⟨isChainedLink_withMeridianLink_perm hL T hΓ hv he₀ he, hfr⟩ hT₂ hs
  refine ⟨L', T', h', fun t => ?_⟩
  rw [← T'.core, hv', T₂.core]
  change T.withMeridianLink v (e v₀) t = _
  rw [he₀, T.withMeridianLink_last]
  rfl

/-- The components of the other vertices present the plumbed manifold without a leaf. -/
theorem Graph.IsKnotPresentation.isPlumbingPresentation
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s + 1)} {T : Tube L}
    (h : Γ.IsKnotPresentation v₀ T o φ) (hv : ∀ w, Γ.graph.Adj v₀ w ↔ w = v₀.succAbove v) :
    (Γ.deleteVertex v₀).IsPlumbingPresentation (T.sublink (Fin.succAboveEmb v₀)) o φ := by
  classical
  have hΓ := h.1.1.1
  refine ⟨⟨?_, fun i => h.1.2 _⟩, h.2.2⟩
  obtain ⟨K, hK, -⟩ := FurtherTheory.exists_isChainedLink (Graph.isTree_deleteVertex hΓ hv)
  obtain ⟨U, -, -⟩ := Tube.exists_preservesOrientation_sphereLinkingNumber_eq K 0
  obtain ⟨e, he₀, he⟩ := exists_equiv_last v₀
  obtain ⟨ε, hε⟩ := Checks.Plumbing.exists_isotopicB_reorient h.1.1
    (isChainedLink_withMeridianLink_perm hK U hΓ hv he₀ he)
  have heq : (((U.withMeridianLink v).sublink e.toEmbedding).reorient ε).sublink
      (Fin.succAboveEmb v₀) = K.reorient fun i => ε (v₀.succAbove i) := Link.ext fun i t => by
    change U.withMeridianLink v (e (v₀.succAbove i)) (Link.flip (ε (v₀.succAbove i)) t) = _
    rw [he, U.withMeridianLink_castSucc]
    rfl
  exact ChernSimons.SeifertStar.isChainedLink_of_isotopicB (heq ▸ hε.sublink (Fin.succAboveEmb v₀))
    (FurtherTheory.isChainedLink_reorient hK _)

/-- **The plumbed knot of a leaf is a circle fibre.**  Let the leaf `v₀` of a tree be joined to the
vertex `v`.  A knot `K` of the 3-sphere is the plumbed knot of `v₀` exactly when it is the circle
fibre over `v` in the plumbing of the other vertices: the image of the meridian of the component of
`v` under a surgery map that presents the 3-sphere as this plumbed manifold. -/
theorem isPlumbedKnot_iff_exists_meridian (hΓ : Γ.graph.IsTree)
    (hv : ∀ w, Γ.graph.Adj v₀ w ↔ w = v₀.succAbove v)
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    IsPlumbedKnot Γ v₀ K ↔
      ∃ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s) (T : Tube L)
        (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        (Γ.deleteVertex v₀).IsPlumbingPresentation T (Manifold.sphereOrientation 3) φ ∧
          K.carrier = φ '' (T.meridian v).carrier := by
  have key : ∀ {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s} {T : Tube L}
      {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
      {F : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      (Γ.deleteVertex v₀).IsPlumbingPresentation T (Manifold.sphereOrientation 3) φ →
      F.carrier = φ '' (T.meridian v).carrier → IsPlumbedKnot Γ v₀ F := by
    intro L T φ F h hF
    obtain ⟨L', T', h', hv'⟩ := h.exists_isKnotPresentation hΓ hv
    refine ⟨L', T', φ, h', hF.trans (congrArg (φ '' ·) ?_)⟩
    rw [FurtherTheory.carrier_knot, FurtherTheory.carrier_knot]
    exact congrArg Set.range (funext fun t => (hv' t).symm)
  refine ⟨fun hK => ?_, fun ⟨L, T, φ, h, hF⟩ => key h hF⟩
  obtain ⟨L, T, φ, h, hLK⟩ := id hK
  have hp := h.isPlumbingPresentation hv
  obtain ⟨L', T', h', hv'⟩ := hp.exists_isKnotPresentation hΓ hv
  obtain ⟨F, U, -, hU⟩ := h'.2.2.2.exists_pushedTube h'.2.1 (Fin.succAbove_ne v₀)
  have hF : F.carrier = φ '' ((T.sublink (Fin.succAboveEmb v₀)).meridian v).carrier := by
    rw [FurtherTheory.carrier_knot, FurtherTheory.carrier_knot, ← Set.range_comp]
    exact congrArg Set.range (funext fun t => by
      rw [← U.core, hU, T'.core, hv']
      rfl)
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ :=
    ((key hp hF).iff_isotopicB_oriented.1 hK).symm.exists_diffeomorph_family_sphere
  have hψo := Manifold.Orientation.preserves_of_diffeomorph_family
    (Manifold.sphereOrientation 3) ψ hψ hψ0 1
  refine ⟨_, _, fun y => ψ 1 (φ y), ⟨hp.1, hp.2.1, hp.2.2.comp_diffeomorph (ψ 1) hψo⟩, ?_⟩
  rw [← Function.comp_def (ψ 1) φ, Set.image_comp, ← hF, FurtherTheory.carrier_knot,
    FurtherTheory.carrier_knot, ← Set.range_comp]
  exact congrArg Set.range (funext fun t => (hψ1 0 t).symm)

end Plumbing

end
