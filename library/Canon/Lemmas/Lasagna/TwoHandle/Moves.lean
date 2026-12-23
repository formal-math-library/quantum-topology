/-
Ambient isotopies of fillings and their algebra.
-/
import Canon.Lemmas.Lasagna.Transport.SkeinModule
import Canon.Lemmas.Lasagna.TwoHandle.Value
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Lemmas.Knot.TubeCone
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Moves of fillings

Isotopies of fillings compose and can be reversed, also through fillings transverse to the
cocores; every ambient isotopy that fixes the boundary moves a filling to a filling with the same
class in the skein lasagna module; and a family of diffeomorphisms of a vector space with compact
support in the domain of an injective local diffeomorphism gives such an isotopy.

## Main results

* `Lasagna.exists_isotopy_implant`: isotopies from supported families.
* `Lasagna.Filling.exists_isIsotopyTo`: the moved filling.
* `Lasagna.Filling.IsIsotopyTo.mk_eq`: equal classes.
* `Lasagna.Filling.isIsotopyTo_refl`, `IsIsotopyTo.symm`, `IsIsotopyTo.trans`,
  `Lasagna.HandleChart.TransverseIsotopic.symm`, `TransverseIsotopic.trans`.
-/

open scoped Manifold ContDiff
open Set Function Metric

noncomputable section

namespace Lasagna

universe v w

section Implant

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- A family of diffeomorphisms supported in the domain `U` of an injective local diffeomorphism
`q` gives an isotopy of `W` that fixes the boundary and everything outside `q` of a compact part
of the set of support, and reads as the family through `q`, vectors included. -/
theorem exists_isotopy_implant {q : V → W} {U O : Set V} (hU : IsOpen U)
    (hq : ∀ z ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, V) (𝓡∂ 4) ∞ q z) (hinj : InjOn q U) (hOU : O ⊆ U)
    {Θ : ℝ → V → V} (hΘ : Manifold.IsSupportedFamily O Θ) :
    ∃ ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun p : ℝ × W => ψ p.1 p.2) ∧
      (∀ x, ψ 0 x = x) ∧ (∀ u, ∀ x ∈ (𝓡∂ 4).boundary W, ψ u x = x) ∧
      (∃ C, IsCompact C ∧ C ⊆ O ∧ (∀ u z, z ∉ C → Θ u z = z) ∧
        ∀ u, ∀ x ∉ q '' C, ψ u x = x) ∧
      (∀ u, ∀ z ∈ U, ψ u (q z) = q (Θ u z)) ∧
      ∀ u, ∀ z ∈ U, ∀ v, tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u)
          (tangentMap 𝓘(ℝ, V) (𝓡∂ 4) q ⟨z, v⟩) =
        tangentMap 𝓘(ℝ, V) (𝓡∂ 4) q ⟨Θ u z, fderiv ℝ (Θ u) z v⟩ := by
  classical
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨C, hC, hCO, hid⟩ := hΘ.2.2.2
  have hid' : ∀ u, ∀ z ∉ C, Θ' u z = z := fun u z hz => by
    simpa [hid u z hz] using (hinv u z).1
  have hmaps : ∀ {φ : ℝ → V → V}, Manifold.IsSupportedFamily O φ → ∀ u, MapsTo (φ u) U U :=
    fun {φ} hφ => (hφ.mono hOU).mapsTo
  have hsm : ∀ {φ : ℝ → V → V}, Manifold.IsSupportedFamily O φ → (∀ u, ∀ z ∉ C, φ u z = z) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞
        fun p : ℝ × W => Manifold.implantOn q U (φ p.1) p.2 := fun {φ} hφ hφC =>
    Manifold.contMDiff_implantOn hU hq hinj hC (hCO.trans hOU) (h := uncurry φ) hφ.1 hφC
      (hmaps hφ)
  have hcomp : ∀ {φ φ' : ℝ → V → V}, Manifold.IsSupportedFamily O φ →
      (∀ u z, φ' u (φ u z) = z) → ∀ u x,
        Manifold.implantOn q U (φ' u) (Manifold.implantOn q U (φ u) x) = x :=
    fun {φ φ'} hφ he u x => by
    by_cases hx : x ∈ q '' U
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [Manifold.implantOn_apply hinj _ hz, Manifold.implantOn_apply hinj _ (hmaps hφ u hz), he]
    · rw [Manifold.implantOn_of_notMem _ hx, Manifold.implantOn_of_notMem _ hx]
  let ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W := fun u =>
    { toFun := Manifold.implantOn q U (Θ u)
      invFun := Manifold.implantOn q U (Θ' u)
      left_inv := hcomp hΘ (fun u z => (hinv u z).1) u
      right_inv := hcomp hΘ' (fun u z => (hinv u z).2) u
      contMDiff_toFun := (hsm hΘ hid).comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := (hsm hΘ' hid').comp (contMDiff_const.prodMk contMDiff_id) }
  have hout : ∀ u, ∀ x ∉ q '' C, ψ u x = x := fun u x hx =>
    Manifold.implantOn_of_notMem_image hinj (hid u) hx
  have happ : ∀ u, ∀ z ∈ U, ψ u (q z) = q (Θ u z) := fun u z hz =>
    Manifold.implantOn_apply hinj _ hz
  have hint : ∀ z ∈ U, (𝓡∂ 4).IsInteriorPoint (q z) := fun z hz => by
    refine ((hq z hz).contMDiffAt.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
      ?_ BoundarylessManifold.isInteriorPoint
    rw [← (hq z hz).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact ((hq z hz).mfderivToContinuousLinearEquiv (by simp)).surjective
  refine ⟨ψ, hsm hΘ hid, fun x => ?_, fun u x hx => hout u x ?_, ⟨C, hC, hCO, fun u => hid u,
    hout⟩, happ, fun u z hz v => ?_⟩
  · exact Manifold.implantOn_of_notMem_image hinj (C := ∅) (h := Θ 0) (fun z _ => hΘ.2.1 z)
      (by simp)
  · rintro ⟨z, hz, rfl⟩
    exact ((𝓡∂ 4).isBoundaryPoint_iff_not_isInteriorPoint _).1 hx (hint z (hOU (hCO hz)))
  · have hd : MDifferentiableAt 𝓘(ℝ, V) (𝓡∂ 4) q z := (hq z hz).contMDiffAt.mdifferentiableAt (by simp)
    have hd' : MDifferentiableAt 𝓘(ℝ, V) (𝓡∂ 4) q (Θ u z) :=
      (hq _ (hmaps hΘ u hz)).contMDiffAt.mdifferentiableAt (by simp)
    have hΘd : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (Θ u) z :=
      ((hΘ.contDiff u).differentiable (by simp) z).mdifferentiableAt
    rw [← tangentMap_comp_at (⟨z, v⟩ : TangentBundle 𝓘(ℝ, V) V)
      ((ψ u).mdifferentiable (by simp) _) hd]
    have he : (ψ u ∘ q) =ᶠ[nhds z] (q ∘ Θ u) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) (happ u)
    have h1 : tangentMap 𝓘(ℝ, V) (𝓡∂ 4) (ψ u ∘ q) ⟨z, v⟩ =
        tangentMap 𝓘(ℝ, V) (𝓡∂ 4) (q ∘ Θ u) ⟨z, v⟩ := by
      simp only [tangentMap, Function.comp_apply]
      exact Bundle.TotalSpace.ext (happ u z hz) (heq_of_eq (by rw [he.mfderiv_eq]; rfl))
    rw [h1, tangentMap_comp_at (⟨z, v⟩ : TangentBundle 𝓘(ℝ, V) V) hd' hΘd]
    congr 1
    simp [tangentMap, mfderiv_eq_fderiv]
    rfl

end Implant

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W} {ι : Type} [Finite ι]
  {Ls : ι → SphereLink}

namespace Filling

/-- An ambient isotopy that fixes the boundary moves a filling to a filling. -/
theorem exists_isIsotopyTo (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls)
    {ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun q : ℝ × W => ψ q.1 q.2)
    (h0 : ∀ x, ψ 0 x = x) (hb : ∀ u, ∀ x ∈ (𝓡∂ 4).boundary W, ψ u x = x) :
    ∃ F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls, F.IsIsotopyTo ψ F' ∧
      (∀ j p, (F'.ball j).toFun p = ψ 1 ((F.ball j).toFun p)) ∧
      F'.surface.boundary = ψ 1 '' F.surface.boundary := by
  have hbd : (OrientedFramedLink.empty (𝓡∂ 4) W).IsMappedTo (ψ 1)
      (OrientedFramedLink.empty (𝓡∂ 4) W) := by
    simp [OrientedFramedLink.IsMappedTo, OrientedFramedLink.empty]
  have ho : o.Preserves o (ψ 1) :=
    o.preserves_of_diffeomorph_family ψ hψ (Diffeomorph.ext fun x => h0 x) 1
  exact ⟨F.push (ψ 1) ho hbd, ⟨hψ, h0, hb, fun j p _ => rfl, rfl, rfl, rfl⟩, fun j p => rfl, rfl⟩

/-- The constant isotopy carries a filling to itself. -/
theorem isIsotopyTo_refl (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) :
    F.IsIsotopyTo (fun _ => Diffeomorph.refl (𝓡∂ 4) W ∞) F := by
  refine ⟨contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, image_id _, ?_, ?_⟩
  · simp [Diffeomorph.coe_refl, tangentMap_id, Prod.map]
  · simp [Diffeomorph.coe_refl, tangentMap_id]

variable {F F' F'' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}
  {ψ ψ' : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}

/-- The isotopy run backwards, as diffeomorphisms. -/
def backwards (ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W) (u : ℝ) : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W :=
  (ψ 1).symm.trans (ψ (1 - u))

/-- An isotopy of fillings can be run backwards. -/
theorem IsIsotopyTo.symm (h : F.IsIsotopyTo ψ F') : F'.IsIsotopyTo (backwards ψ) F := by
  obtain ⟨h1, h0, hb, hball, hc, hf, hn⟩ := h
  have he : ∀ x, backwards ψ 1 x = (ψ 1).symm x := fun x => by simp [backwards, h0]
  have hd : tangentMap (𝓡∂ 4) (𝓡∂ 4) (backwards ψ 1) =
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1).symm := by
    rw [show ⇑(backwards ψ 1) = ⇑(ψ 1).symm from funext he]
  refine ⟨?_, fun x => by simp [backwards], fun u x hx => ?_, fun j p hp => ?_, ?_, ?_, ?_⟩
  · exact h1.comp ((contMDiff_const.sub contMDiff_fst).prodMk
      ((ψ 1).symm.contMDiff.comp contMDiff_snd))
  · have h' : (ψ 1).symm x = x := by
      conv_lhs => rw [← hb 1 x hx]
      exact (ψ 1).symm_apply_apply x
    simp [backwards, h', hb _ x hx]
  · rw [he, ← hball j p hp, Diffeomorph.symm_apply_apply]
  · rw [← hc, image_image]
    simp [he]
  · rw [hd, ← hf, image_image]
    simp [Prod.map, tangentMap_symm_tangentMap]
  · rw [hd, ← hn, image_image]
    simp [tangentMap_symm_tangentMap]

/-- Two isotopies one after the other, each with its time flattened at the ends. -/
def thenIsotopy (ψ ψ' : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W) (u : ℝ) : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W :=
  (ψ (Real.smoothTransition (2 * u))).trans (ψ' (Real.smoothTransition (2 * u - 1)))

/-- Isotopies of fillings compose. -/
theorem IsIsotopyTo.trans (h : F.IsIsotopyTo ψ F') (h' : F'.IsIsotopyTo ψ' F'') :
    F.IsIsotopyTo (thenIsotopy ψ ψ') F'' := by
  obtain ⟨h1, h0, hb, hball, hc, hf, hn⟩ := h
  obtain ⟨h1', h0', hb', hball', hc', hf', hn'⟩ := h'
  have he : ⇑(thenIsotopy ψ ψ' 1) = ψ' 1 ∘ ψ 1 := funext fun x => by
    show ψ' (Real.smoothTransition (2 * 1 - 1)) (ψ (Real.smoothTransition (2 * 1)) x) = _
    rw [Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2 * 1 - 1),
      Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2 * 1)]
    rfl
  have hd : tangentMap (𝓡∂ 4) (𝓡∂ 4) (thenIsotopy ψ ψ' 1) =
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ' 1) ∘ tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1) := by
    rw [he]
    exact tangentMap_comp ((ψ' 1).mdifferentiable (by simp)) ((ψ 1).mdifferentiable (by simp))
  refine ⟨?_, fun x => ?_, fun u x hx => ?_, fun j p hp => ?_, ?_, ?_, ?_⟩
  · have ht : ∀ a b : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, ℝ) ∞
        fun q : ℝ × W => Real.smoothTransition (a * q.1 - b) := fun a b =>
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff.comp contMDiff_fst
    have ht₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, ℝ) ∞
        fun q : ℝ × W => Real.smoothTransition (2 * q.1) := by simpa using ht 2 0
    exact h1'.comp ((ht 2 1).prodMk (h1.comp (ht₀.prodMk contMDiff_snd)))
  · simp [thenIsotopy, Real.smoothTransition.zero_of_nonpos, h0, h0']
  · simp [thenIsotopy, hb _ x hx, hb' _ x hx]
  · rw [he, comp_apply, hball j p hp, hball' j p hp]
  · rw [he, image_comp, hc, hc']
  · rw [hd, show Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ' 1) ∘ tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1))
        (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ' 1) ∘ tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) =
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ' 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ' 1)) ∘
        Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) from rfl,
      image_comp, hf, hf']
  · rw [hd, image_comp, hn, hn']

/-- Isotopic fillings with the same labels have the same class in the skein lasagna module. -/
theorem IsIsotopyTo.mk_eq {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N} {n : ℕ}
    {L : Fin n → SphereLink} {F F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) L}
    (h : F.IsIsotopyTo ψ F') (d : Fin n → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)) :
    (SkeinModule.mk ⟨n, L, F, d, v⟩ : SkeinModule A o _) = SkeinModule.mk ⟨n, L, F', d, v⟩ := by
  obtain ⟨h1, h0, hb, hball, hc, hf, hn⟩ := h
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl (Or.inr ?_)))
  have hid : ∀ i, (L i).IsMappedTo
      (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) (L i) := fun i => by
    simp [OrientedFramedLink.IsMappedTo, Diffeomorph.coe_refl, tangentMap_id]
  refine ⟨⟨n, L, F, d, v⟩, ⟨n, L, F', d, v⟩, ψ, Equiv.refl _,
    fun _ => Diffeomorph.refl _ _ ∞, h1, h0, hb,
    ⟨hc, hf, hn, fun i => ?_, fun i p => ?_,
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, hid⟩, fun i => ?_,
    by simp [koszulSign_refl]⟩
  · show ψ 1 '' ((F.ball i).toFun '' closedBall 0 1) = (F'.ball i).toFun '' closedBall 0 1
    rw [image_image]
    exact image_congr fun p hp => hball i p hp
  · exact hball i p (sphere_subset_closedBall p.2)
  · exact congrArg _ (A.transport_refl' _ _ _ _ _).symm

end Filling

namespace HandleChart

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}
  {H : HandleChart o g η T} {F F' F'' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}

/-- A transverse filling is transversely isotopic to itself. -/
theorem transverseIsotopic_refl
    (hF : H.IsTransverse (fun j => (F.ball j).image) F.surface.frames) :
    H.TransverseIsotopic F F := by
  refine ⟨_, F.isIsotopyTo_refl, fun u _ => ?_⟩
  simpa [Diffeomorph.coe_refl, tangentMap_id, Prod.map] using hF

/-- The images of the balls of a filling under an isotopy which carries it to another. -/
theorem image_image_ball {ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W} (h : F.IsIsotopyTo ψ F') (j : ι) :
    ψ 1 '' (F.ball j).image = (F'.ball j).image := by
  show ψ 1 '' ((F.ball j).toFun '' closedBall 0 1) = (F'.ball j).toFun '' closedBall 0 1
  rw [image_image]
  exact image_congr fun p hp => h.2.2.2.1 j p hp

/-- Transverse isotopy is symmetric. -/
theorem TransverseIsotopic.symm (h : H.TransverseIsotopic F F') : H.TransverseIsotopic F' F := by
  obtain ⟨ψ, hψ, htr⟩ := h
  refine ⟨_, hψ.symm, fun u hu => ?_⟩
  have key := htr (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hd : tangentMap (𝓡∂ 4) (𝓡∂ 4) (Filling.backwards ψ u) =
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ (1 - u)) ∘ tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1).symm :=
    tangentMap_comp ((ψ (1 - u)).mdifferentiable (by simp))
      ((ψ 1).symm.mdifferentiable (by simp))
  have e1 : ∀ j, Filling.backwards ψ u '' (F'.ball j).image = ψ (1 - u) '' (F.ball j).image :=
    fun j => by
    rw [← image_image_ball hψ, image_image]
    simp [Filling.backwards]
  rw [hd, ← hψ.2.2.2.2.2.1, image_image, funext e1]
  simpa [Prod.map, tangentMap_symm_tangentMap] using key

/-- All stages of two composed isotopies through transverse fillings are transverse. -/
theorem isTransverse_thenIsotopy {ψ ψ' : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W} (hψ : F.IsIsotopyTo ψ F')
    (htr : ∀ u ∈ Icc (0 : ℝ) 1, H.IsTransverse (fun j => ψ u '' (F.ball j).image)
      (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u)) ''
        F.surface.frames))
    (hψ' : F'.IsIsotopyTo ψ' F'')
    (htr' : ∀ u ∈ Icc (0 : ℝ) 1, H.IsTransverse (fun j => ψ' u '' (F'.ball j).image)
      (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ' u)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ' u)) ''
        F'.surface.frames)) (u : ℝ) :
    H.IsTransverse (fun j => Filling.thenIsotopy ψ ψ' u '' (F.ball j).image)
      (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (Filling.thenIsotopy ψ ψ' u))
        (tangentMap (𝓡∂ 4) (𝓡∂ 4) (Filling.thenIsotopy ψ ψ' u)) '' F.surface.frames) := by
  set a := Real.smoothTransition (2 * u) with ha
  set b := Real.smoothTransition (2 * u - 1) with hb
  have hd : tangentMap (𝓡∂ 4) (𝓡∂ 4) (Filling.thenIsotopy ψ ψ' u) =
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ' b) ∘ tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ a) :=
    tangentMap_comp ((ψ' b).mdifferentiable (by simp)) ((ψ a).mdifferentiable (by simp))
  have hc : ⇑(Filling.thenIsotopy ψ ψ' u) = ψ' b ∘ ψ a := rfl
  rw [hd, show (fun j => Filling.thenIsotopy ψ ψ' u '' (F.ball j).image) =
    fun j => ψ' b '' (ψ a '' (F.ball j).image) from funext fun j => by rw [hc, image_comp]]
  rcases le_total u (1 / 2) with hu | hu
  · have hb0 : b = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hb0, show ⇑(ψ' 0) = (id : W → W) from funext hψ'.2.1]
    simpa [tangentMap_id] using
      htr a ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · have ha1 : a = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [ha1, funext fun j => congrArg (ψ' b '' ·) (image_image_ball hψ j)]
    have key := htr' b ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    rw [← hψ.2.2.2.2.2.1, image_image] at key
    exact key

/-- Transverse isotopy is transitive. -/
theorem TransverseIsotopic.trans (h : H.TransverseIsotopic F F')
    (h' : H.TransverseIsotopic F' F'') : H.TransverseIsotopic F F'' := by
  obtain ⟨ψ, hψ, htr⟩ := h
  obtain ⟨ψ', hψ', htr'⟩ := h'
  exact ⟨_, hψ.trans hψ', fun u _ => isTransverse_thenIsotopy hψ htr hψ' htr' u⟩

end HandleChart

end Lasagna

end
