/-
Squares of loose data set upright in coordinates.
-/
import Canon.Bridge.Proofs.CGP.State.Value.Moves
import Canon.Lemmas.LatticeConjectures.Skein.Model.ThickGraph
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Moves
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentationStack

/-!
# Upright squares

Disjoint squares in an open set of space are set upright by a family of diffeomorphisms supported
there, and likewise in the coordinates of a positive map of space.

## Main results

* `LatticeConjectures.Skein.exists_uprightFamily`: squares of an open set set upright inside it.
* `LatticeConjectures.Skein.exists_uprightFamily_image`: the same in coordinates.
-/

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB RibbonGraphB.Exists
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

/-- **Squares of an open set are set upright inside it** by a supported family. -/
theorem exists_uprightFamily {n : ℕ} {f : Fin n → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hf : ∀ c, ContDiff ℝ ∞ (f c))
    (himm : ∀ c, ∀ q ∈ unitSquare, Injective (fderiv ℝ (f c) q))
    (hinj : ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare, f c q = f c' q' → c = c' ∧ q = q')
    {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) (hfO : ∀ c, ∀ q ∈ unitSquare, f c q ∈ O) :
    ∃ R : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Manifold.IsSupportedFamily O R ∧
      ∀ c, IsUpright fun q => R 1 (f c q) := by
  obtain ⟨G, hG, hfix, hup⟩ := exists_uprightMove_fixing hf himm hinj hO.isClosed_compl
    fun c q hq h => h (hfO c q hq)
  have hmaps : ∀ s, MapsTo (G s 0) O O := fun s x hx => by
    by_contra h
    exact h (by rwa [hG.injective s 0 (hfix s _ h)])
  set K : Set (ℝ × ℝ × ℝ) := ⋃ c, f c '' unitSquare
  have hK : IsCompact K := isCompact_iUnion fun c =>
    (isCompact_Icc.prod isCompact_Icc).image (hf c).continuous
  have hKO : ∀ y ∈ K, y ∈ O := fun y hy => by
    obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hy
    exact hfO c q hq
  obtain ⟨R, τ, hR, -, -, -, hτ, -, hev⟩ := Manifold.exists_supportedFamily_extending hK
    isOpen_univ (subset_univ K) (f := fun s y => G s 0 y) (hG.contDiff_stage 0).contDiffOn
    (fun y _ => hG.eq_id 0 le_rfl 0 y) hO isOpen_empty
    (fun _ _ h => absurd h.1 (notMem_empty _)) (fun s _ => (hG.injective s 0).injOn)
    (fun s _ y _ => bijective_fderiv_of_det3_pos (hG.det3_pos s 0 y))
    (fun s _ y hy => Or.inl (hmaps s (hKO y hy)))
  refine ⟨R, hR, fun c => (hup c).congr (((hR.contDiff 1).comp (hf c)).differentiable (by simp))
    (((hG.contDiff_apply 1 0).comp (hf c)).differentiable (by simp)) fun q hq => ?_⟩
  have := hev.self_of_nhdsSet _ (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩) 1
  rwa [hτ] at this

/-- **Squares in the image of an open set are set upright in the coordinates there** by a family
supported in the image. -/
theorem exists_uprightFamily_image {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {S : Shape C} (hS : S.IsLoose) {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hφ : IsPositiveMap φ univ) {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) :
    ∃ R : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Manifold.IsSupportedFamily (φ '' O) R ∧
      ∀ c, (∀ q ∈ unitSquare, S.plaque c q ∈ φ '' O) →
        ∃ w : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ w ∧ IsUpright w ∧ ∀ q ∈ unitSquare,
          w q ∈ O ∧ R 1 (S.plaque c q) = φ (w q) := by
  classical
  have hφs : ContDiff ℝ ∞ φ := contDiffOn_univ.1 hφ.contDiffOn
  have hder : ∀ x, Bijective (fderiv ℝ φ x) := fun x =>
    bijective_fderiv_of_det3_pos (hφ.det_pos x (mem_univ x))
  set W : Set (Fin S.graph.coupons) :=
    {c | ∀ q ∈ unitSquare, S.plaque c q ∈ φ '' O}
  obtain ⟨n, ⟨ix⟩⟩ : ∃ n, Nonempty (Fin n ≃ W) := ⟨_, ⟨(Fintype.equivFin W).symm⟩⟩
  obtain ⟨hopen, hinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv hO
    hφs.contDiffOn (hφ.injOn.mono (subset_univ _)) fun x _ => hder x
  set K : Set (ℝ × ℝ × ℝ) := ⋃ i : Fin n, S.plaque (ix i).1 '' unitSquare
  have hK : IsCompact K := isCompact_iUnion fun i =>
    (isCompact_Icc.prod isCompact_Icc).image (hS.plaque_contDiff _).continuous
  have hKB : K ⊆ φ '' O := iUnion_subset fun i => image_subset_iff.2 (ix i).2
  obtain ⟨g, hg, hev⟩ := exists_contDiff_eventuallyEq hopen hK hKB hinv
  have hgK : ∀ i : Fin n, ∀ q ∈ unitSquare,
      g (S.plaque (ix i).1 q) ∈ O ∧ φ (g (S.plaque (ix i).1 q)) = S.plaque (ix i).1 q :=
    fun i q hq => by
      have hm : S.plaque (ix i).1 q ∈ φ '' O := (ix i).2 q hq
      rw [hev.self_of_nhdsSet _ (mem_iUnion.2 ⟨i, mem_image_of_mem _ hq⟩)]
      exact ⟨invFunOn_mem hm, invFunOn_eq hm⟩
  obtain ⟨Θ, hΘ, hup⟩ := exists_uprightFamily (f := fun i q => g (S.plaque (ix i).1 q))
    (fun i => hg.comp (hS.plaque_contDiff _))
    (fun i q hq => by
      have hd := fderiv_eq_of_eqOn_square
        ((hφs.comp (hg.comp (hS.plaque_contDiff (ix i).1))).differentiable (by simp))
        ((hS.plaque_contDiff (ix i).1).differentiable (by simp))
        (fun q' hq' => (hgK i q' hq').2) hq
      have hi := hS.plaque_immersion (ix i).1 q hq
      rw [← hd, fderiv_comp q (hφs.differentiable (by simp) _)
        ((hg.comp (hS.plaque_contDiff (ix i).1)).differentiable (by simp) q)] at hi
      exact Injective.of_comp (f := fderiv ℝ φ _) hi)
    (fun i i' q hq q' hq' h => by
      obtain ⟨hc, hq''⟩ := hS.plaque_injective _ _ q hq q' hq'
        (((hgK i q hq).2.symm.trans (congrArg φ h)).trans (hgK i' q' hq').2)
      exact ⟨ix.injective (Subtype.ext hc), hq''⟩)
    hO fun i q hq => (hgK i q hq).1
  obtain ⟨R, hR, hRΘ⟩ := hΘ.exists_conj hO hφs.contDiffOn
    (hφ.injOn.mono (subset_univ _)) fun x _ => hder x
  refine ⟨R, hR, fun c hc => ?_⟩
  obtain ⟨i, hi⟩ := ix.surjective ⟨c, hc⟩
  obtain rfl : (ix i).1 = c := congrArg Subtype.val hi
  refine ⟨fun q => Θ 1 (g (S.plaque (ix i).1 q)),
    (hΘ.contDiff 1).comp (hg.comp (hS.plaque_contDiff _)), hup i,
    fun q hq => ⟨hΘ.mapsTo 1 (hgK i q hq).1, ?_⟩⟩
  rw [← hRΘ 1 _ (hgK i q hq).1, (hgK i q hq).2]

end LatticeConjectures.Skein
