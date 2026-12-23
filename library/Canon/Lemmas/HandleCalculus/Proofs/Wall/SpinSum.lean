/-
Spin structures on sums of four-manifolds.
-/
import Canon.Bridge.Proofs.SimplyConnectedFour.SpinCores
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Assembly
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Even
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Good
import Canon.Lemmas.Topology.PathAvoidBall

/-!
# Spin structures on sums

A sum of closed four-manifolds is spin exactly when both summands are, and a spin manifold with
spherical classes has an even form: on an odd manifold the sum with `S² × S²` is also the surgery on
a tube that is not good.

## Main results

* `HandleCalculus.Wall.isSpinOn_univ_of_compl_singleton`: a manifold which is spin off a point is
  spin.
* `HandleCalculus.Wall.isSpinOn_interiorSum`, `HandleCalculus.Wall.isSpinOn_summand`: sums and their
  summands.
* `HandleCalculus.Wall.hasEvenForm_of_isSpinOn`: the form of a spin manifold is even.
-/

open Set Function Filter Topology Metric Canon
open BordismB (IsInteriorSum IsSphereProductSum)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {Z W S : ClosedFour}

/-- Four-space less the origin is simply connected. -/
private theorem isSimplyConnected_compl_zero :
    IsSimplyConnected ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) := by
  rw [compl_eq_univ_sdiff]
  exact convex_univ.isSimplyConnected_diff_singleton
    (by rw [finrank_euclideanSpace_fin]; norm_num) isOpen_univ (mem_univ _)

/-- An embedding of an open set which preserves the orientation carries spin sets to spin sets. -/
theorem isSpinOn_image [Nonempty Z.carrier] {j : Z.carrier → W.carrier} {O : Set Z.carrier}
    (hO : IsOpen O) (hd : IsLocalDiffeomorphOn (𝓡∂ 4) (𝓡∂ 4) ∞ j O)
    (hp : ∀ x ∈ O, Z.orientation.PreservesAt W.orientation j x) (hi : InjOn j O)
    (h : IsSpinOn Z.orientation O) : IsSpinOn W.orientation (j '' O) := by
  have hg : ∀ x ∈ O, invFunOn j O ∘ j =ᶠ[𝓝 x] id := fun x hx =>
    (hO.eventually_mem hx).mono fun y hy => hi.leftInvOn_invFunOn hy
  have hgd : ∀ x (hx : x ∈ O), IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (invFunOn j O) (j x) :=
    fun x hx => Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hd ⟨x, hx⟩)
      ((Diffeomorph.refl (𝓡∂ 4) Z.carrier ∞).isLocalDiffeomorph x) (hg x hx)
  refine h.pull (g := invFunOn j O) (range_domRestrict j O ▸
    (HandleCalculus.isOpenEmbedding_domRestrict hO hd hi).isOpen_range) ?_ ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ((hgd x hx).contMDiffAt.of_le (by simp)).contMDiffWithinAt
  · rintro _ ⟨x, hx, rfl⟩
    exact Manifold.Orientation.PreservesAt.of_comp_right (hp x hx)
      ((Z.orientation.preservesAt_id x).congr_of_eventuallyEq (hg x hx).symm)
      ((hgd x hx).mdifferentiableAt (by simp)) ((hd ⟨x, hx⟩).mdifferentiableAt (by simp))
  · exact fun y hy => invFunOn_mem hy

/-- Open spin sets with a simply connected overlap have a spin union. -/
theorem isSpinOn_union {A B : Set Z.carrier} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : IsSimplyConnected (A ∩ B)) (h : IsSpinOn Z.orientation A)
    (h' : IsSpinOn Z.orientation B) : IsSpinOn Z.orientation (A ∪ B) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := h'
  have : SimplyConnectedSpace ↥(A ∩ B) := hAB
  obtain ⟨x, hx⟩ := (inferInstance : Nonempty ↥(A ∩ B))
  obtain ⟨p₀⟩ := SimplyConnectedFour.nonempty_framesOn hx
  exact SimplyConnectedFour.isSpinOn_union_of_factor hA hB p₀ hu hv fun δ => ⟨0, fun c => by
    rw [closedCurveClass_eq_zero c, map_zero, AddMonoidHom.zero_apply]⟩

/-- A manifold which is spin off a point is spin. -/
theorem isSpinOn_univ_of_compl_singleton {x : Z.carrier} (h : IsSpinOn Z.orientation {x}ᶜ) :
    IsSpinOn Z.orientation univ := by
  obtain ⟨i, hi, hii, hip, rfl, -⟩ := exists_positiveBall_subset isOpen_univ (mem_univ x)
  have he : IsOpenEmbedding i :=
    .of_continuous_injective_isOpenMap hi.contMDiff.continuous hii hi.isOpenMap
  rw [← Set.compl_image_union_range i {0}, image_singleton]
  refine isSpinOn_union isOpen_compl_singleton hi.isOpen_range ?_ h (isSpinOn_range hi hii hip)
  rw [← image_singleton, hii.compl_image_inter_range, he.isEmbedding.isSimplyConnected_image]
  exact isSimplyConnected_compl_zero

/-- Sums of spin manifolds are spin. -/
theorem isSpinOn_interiorSum (hs : IsInteriorSum S Z W) (hZ : IsSpinOn Z.orientation univ)
    (hS : IsSpinOn S.orientation univ) : IsSpinOn W.orientation univ := by
  obtain ⟨o, i₁, i₂, j₁, j₂, hd⟩ := hs.exists_sumData
  have : Nonempty Z.carrier := ⟨i₁ 0⟩
  have : Nonempty S.carrier := ⟨i₂ 0⟩
  have hn := isNeck_of_sumData hd
  obtain ⟨u, hu⟩ := hZ
  obtain ⟨v, hv⟩ := hS
  have hA := isSpinOn_image isOpen_compl_singleton hd.smooth₁ hd.preserves₁ hd.injOn₁
    ⟨_, hu.restrictHom (subset_univ _)⟩
  have hB := isSpinOn_image isOpen_compl_singleton hd.smooth₂ hd.preserves₂ hd.injOn₂
    ⟨_, hv.restrictHom (subset_univ _)⟩
  rw [← hd.cover]
  refine isSpinOn_union (range_domRestrict j₁ _ ▸ hn.emb₁.isOpen_range)
    (range_domRestrict j₂ _ ▸ hn.emb₂.isOpen_range) ?_ hA hB
  have hi : i₁ '' {0}ᶜ ⊆ {i₁ 0}ᶜ := by
    rintro _ ⟨v, hv, rfl⟩ e
    exact hv (hd.left_inj e)
  rw [hd.inter, show j₁ '' (i₁ '' {0}ᶜ) = ({i₁ 0}ᶜ : Set Z.carrier).domRestrict j₁ ''
      (Subtype.val ⁻¹' (i₁ '' {0}ᶜ)) by rw [domRestrict_eq, image_comp, Subtype.image_preimage_coe,
        inter_eq_right.2 hi], hn.emb₁.isEmbedding.isSimplyConnected_image,
    ← IsEmbedding.subtypeVal.isSimplyConnected_image, Subtype.image_preimage_coe,
    inter_eq_right.2 hi, hn.left.isEmbedding.isSimplyConnected_image]
  exact isSimplyConnected_compl_zero

/-- A summand is spin if its complement in the sum lies in a spin set. -/
theorem isSpinOn_summand (h : IsInteriorSum S Z W) (hW : IsSpinOn W.orientation univ) :
    IsSpinOn S.orientation univ := by
  obtain ⟨o, i₁, i₂, j₁, j₂, hd⟩ := h.exists_sumData
  exact isSpinOn_univ_of_compl_singleton (x := i₂ 0) (hW.pull isOpen_compl_singleton
    (fun y hy => ((hd.smooth₂ ⟨y, hy⟩).contMDiffAt.of_le (by simp)).contMDiffWithinAt)
    hd.preserves₂ (mapsTo_univ _ _))

/-- Spin is kept by equivalences. -/
theorem isSpinOn_of_equiv [Nonempty Z.carrier] (h : Z.Equiv W)
    (hZ : IsSpinOn Z.orientation univ) : IsSpinOn W.orientation univ := by
  obtain ⟨φ, hφ, -⟩ := h
  exact image_univ_of_surjective φ.surjective ▸ isSpinOn_image isOpen_univ
    (fun x => φ.isLocalDiffeomorph x) (fun x _ => hφ x) φ.injective.injOn hZ

/-- The form of a copy of `S² × S²` is even. -/
theorem hasEvenForm_of_sphereProduct {T : ClosedFour}
    (ψ : T.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hψ : T.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod (Manifold.sphereOrientation 2)) ψ) :
    SimplyConnectedSpace T.carrier ∧ HasEvenForm T := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := SimplyConnectedSpace.prod
  have hT : SimplyConnectedSpace T.carrier := ψ.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  have := simplyConnectedSpace_sphereFour
  obtain ⟨V, hV⟩ := BordismB.exists_isSphereProductSum_sphere
  obtain ⟨_, φ, hφ, hs⟩ := id hV
  obtain ⟨_, _, _, _, _, hd⟩ := hs.exists_sumData
  have hd' := hd.map_summand (φ.trans ψ.symm) fun x =>
    (hφ.diffeomorph_trans hψ.diffeomorph_symm) x
  have hev : HasEvenForm (BordismB.sphere 3) := fun Q _ x => by
    have := subsingleton_homology_sphereFour
    rw [Subsingleton.elim x 0]
    simp
  exact ⟨hT, not_not.1 fun h => not_hasEvenForm_of_sum hd'.isInteriorSum (Or.inr h)
    (hev.sphereProductSum hV)⟩

/-- **The form of a simply connected spin manifold with spherical classes is even.** -/
theorem hasEvenForm_of_isSpinOn [SimplyConnectedSpace Z.carrier] (hsph : HasSphericalClasses Z)
    (hsp : IsSpinOn Z.orientation univ) : HasEvenForm Z := by
  by_contra hodd
  obtain ⟨γ, hγ⟩ := exists_sphereGenerator
  obtain ⟨B, Q, Q₂, _, -, hQ⟩ := exists_planesModel
  obtain ⟨z, hz⟩ := exists_isInteriorPoint Z
  obtain ⟨W, hW⟩ := BordismB.exists_isSphereProductSum Z hz
  have := simplyConnectedSpace_sphereProductSum hW
  obtain ⟨W₁, hW₁, e₁⟩ := exists_planesSum_of_odd hodd hγ (hsph γ hγ) hW hQ
  obtain ⟨T, F, h, W', F', h', e, hW', e'⟩ := exists_smallTube hW hQ
  have hspW : IsSpinOn W.orientation univ := by
    obtain ⟨S, ψ, hψ, hs⟩ := id hW
    obtain ⟨_, hS⟩ := hasEvenForm_of_sphereProduct ψ hψ
    exact isSpinOn_interiorSum hs hsp (isSpinOn_univ_of_hasEvenForm hS)
  have hspW' := isSpinOn_of_equiv (e₁.trans (interiorSum_unique hW₁ hW')) hspW
  exact (e.circleTube.isGood_twist_iff hsp).1 (e'.isGood hsp hspW') (e.isGood hsp hspW)

end HandleCalculus.Wall
