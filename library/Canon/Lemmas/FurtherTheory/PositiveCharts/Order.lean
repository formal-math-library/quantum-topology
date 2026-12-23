import Canon.Lemmas.Teichmuller.Penner.PointModel
import Canon.Lemmas.Teichmuller.Penner.WPFaceOrder
import Canon.Lemmas.Teichmuller.Penner.WPLiftFaces

/-!
# The order of the faces in a uniformisation and its mirror image

Every uniformisation of finite area of a punctured surface, or its mirror image, sends the corners
of the lifted faces of an ideal triangulation to points at infinity in counterclockwise order.

## Main results

* `FurtherTheory.preservesFaceOrder_or_mirror`
-/

open UpperHalfPlane Topology Filter Set Teichmuller FareySet FareySet.IdealTriangulation
open scoped MatrixGroups

namespace FurtherTheory

section Model

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}
  {Sbar : Type*} [TopologicalSpace Sbar] {j : S → Sbar} {T : IdealTriangulation G p cusp ι}
  {n : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
  {F K : Type*} {T₁ : Surface.IdealTriangulation S F K} {u : C → ℝ × ℝ} {Φ : E ≃ₜ ℍ}
  {x : DecoratedSpace j}

/-- The corners of a lifted face run into the small horoballs of three cusps in counterclockwise
order. -/
theorem exists_tendsto_horoHeight (hx : IsVectorModel T j u Φ x)
    (hπ : IsCornerMap G T.label T₀.side π) (hL : HasFaceLifts p cusp T.label T₀ π)
    (ε : F → Fin n) (hε : ∀ f z, T₁.faceMap f z = T₀.faceMap (ε f) z) {f : F}
    {J : Surface.idealTriangle → ℍ} (hJ : IsFaceLift T₁ (p ∘ Φ.symm) f J) :
    ∃ c : Fin 3 → C, sbtw (c 0) (c 1) (c 2) ∧
      ∀ k, Tendsto (fun y => horoHeight (J y) (u (c k))) (cornerFilter k) (𝓝 0) := by
  obtain ⟨hJc, hJ⟩ := hJ
  have := T.isFareyAction
  obtain ⟨v, a, b, hc, hπe⟩ := hπ.surj (ε f, 0)
  obtain ⟨L, hLc, hLp, l0, l1, l2⟩ := hL v a b hc
  rw [hπe] at hLp l0 l1 l2
  have : PreconnectedSpace Surface.idealTriangle :=
    isPreconnected_iff_preconnectedSpace.1 Surface.isConnected_idealTriangle.isPreconnected
  obtain ⟨y₀, hy₀⟩ := Surface.isConnected_idealTriangle.nonempty
  have hp := T.isQuotientCoveringMap
  obtain ⟨γ, hγ⟩ := hp.apply_eq_iff_mem_orbit.1
    (show p (Φ.symm (J ⟨y₀, hy₀⟩)) = p (L ⟨y₀, hy₀⟩) by
      rw [show p (Φ.symm (J ⟨y₀, hy₀⟩)) = _ from hJ _, hε, hLp])
  have := hp.toContinuousConstSMul
  have hpg : ∀ (a : G) e, p (a • e) = p e := fun a e => hp.apply_eq_iff_mem_orbit.2 ⟨a, rfl⟩
  have hall : ∀ y, Φ.symm (J y) = γ • L y := congrFun <| hp.isCoveringMap.eq_of_comp_eq
    (Φ.symm.continuous.comp hJc) ((continuous_const_smul γ).comp hLc)
    (funext fun y => by
      simp only [Function.comp_apply, hpg, hLp]
      exact (hJ y).trans (hε f y)) ⟨y₀, hy₀⟩ hγ.symm
  have hlim : ∀ {k : Fin 3} {c : C}, Tendsto L (cornerFilter k) (cusp c) →
      Tendsto (fun y => horoHeight (J y) (u (γ • c))) (cornerFilter k) (𝓝 0) := fun {k c} h => by
    have h1 : Tendsto (fun y => Φ (γ • L y)) (cornerFilter k) (map Φ (cusp (γ • c))) := by
      rw [← T.map_smul_cusp γ c, map_map]
      exact tendsto_map.comp h
    rw [hx.map_cusp] at h1
    refine ((tendsto_comap_iff.1 h1).congr fun y => ?_)
    rw [Function.comp_apply, ← hall, Φ.apply_symm_apply]
  refine ⟨![γ • v, γ • a, γ • b], (sbtw_smul_iff γ).2 hc.1, fun k => ?_⟩
  fin_cases k
  exacts [hlim (tendsto_cornerFilter l0), hlim (tendsto_cornerFilter l1),
    hlim (tendsto_cornerFilter l2)]

end Model

/-- The height of a vector over the mirrored point is that of the mirrored vector. -/
theorem horoHeight_mirror_symm (z : ℍ) (v : ℝ × ℝ) :
    horoHeight (mirror z) v = horoHeight z (-v.1, v.2) := by
  rw [← horoHeight_mirror (mirror z), mirror_mirror]

/-- **The order of the faces.**  A uniformisation of finite area or its mirror image preserves the
order of the faces of an ideal triangulation. -/
theorem preservesFaceOrder_or_mirror {S Sbar F K : Type*} [TopologicalSpace S]
    [TopologicalSpace Sbar] {j : S → Sbar} {g n : ℕ} (hS : Surface.IsPuncturedSurface j g n)
    (T₁ : Surface.IdealTriangulation S F K) {P : ℍ → S} (hP : IsFiniteAreaUniformization P) :
    PreservesFaceOrder T₁ P ∨ PreservesFaceOrder T₁ (P ∘ mirror) := by
  have : ConnectedSpace S := hS.isOfType.connectedSpace
  obtain ⟨G, C, X, _, _, _, _, _, _, p, cusp, T, m, T₀, π, ε, -, hπ, hL, -, hε⟩ :=
    Penner.exists_lift_with_faces T₁
  obtain ⟨Φ, u, hm, hne, hPΦ⟩ := exists_cusp_vectors_of hS T
    ⟨FiniteAreaSpace.mk P hP, fun _ => ⟨1, one_pos⟩⟩ hP rfl
  have hpP : p ∘ Φ.symm = P := funext fun z => by
    rw [Function.comp_apply, ← hPΦ, Φ.apply_symm_apply]
  have hu0 : ∀ c, u c ≠ 0 := fun c e => by
    obtain ⟨a, b, -, hab, -, -⟩ := T.exists_three
    rcases eq_or_ne a c with rfl | hac
    · exact hne a b hab (by simp [e, vecDet])
    · exact hne a c hac (by simp [e, vecDet])
  refine (vecDet3_sbtw_pos_or_neg (Ψ := Φ) T hu0 hne fun c => tendsto_comap.comp
    (tendsto_map.mono_right (hm.map_cusp c).le)).imp (fun hpos f J hJ => ?_) fun hneg f J hJ => ?_
  · obtain ⟨c, hc, hlim⟩ := exists_tendsto_horoHeight hm hπ hL ε hε (hpP.symm ▸ hJ)
    exact exists_standard_of_horoHeight (hpos _ _ _ hc) (hlim 0) (hlim 1) (hlim 2)
  · obtain ⟨c, hc, hlim⟩ := exists_tendsto_horoHeight hm hπ hL ε hε (f := f)
      (J := fun y => mirror (J y)) ⟨mirrorHomeomorph.continuous.comp hJ.1, fun y => by
        rw [hpP]
        exact hJ.2 y⟩
    simp only [horoHeight_mirror_symm] at hlim
    refine exists_standard_of_horoHeight ?_ (hlim 0) (hlim 1) (hlim 2)
    have := hneg _ _ _ hc
    have e : ∀ U V W : ℝ × ℝ, vecDet3 (-U.1, U.2) (-V.1, V.2) (-W.1, W.2) = -vecDet3 U V W :=
      fun U V W => by
        simp only [vecDet3, vecDet]
        ring
    rw [e]
    linarith

end FurtherTheory
