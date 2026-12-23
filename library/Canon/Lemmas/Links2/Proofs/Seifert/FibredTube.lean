/-
The open fibred solid tori of the proofs and the official fibred solid tori.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.TubeOfFibred

/-!
# Open tubes and fibred solid tori

The proofs about Seifert fibrations use open tubes, open embeddings of `ℂ × S¹` that carry the
orbits of a circle action of type `(p, q)` to the fibres.  The official notion is the fibred solid
torus `Manifold3.SeifertFibration.FibredTube`, a closed embedding of `D² × S¹` onto a union of
fibres.  A map is an open tube of type `(p, q)` exactly when all its restrictions to round solid
tori are fibred solid tori of type `(p, q)`, and the inside of every fibred solid torus is an open
tube.  Both hold in every Seifert fibred space, with or without boundary.

## Main results

* `Published2.Links.Seifert.isTube_iff`: open tubes are the maps whose round closed parts are
  fibred solid tori.
* `Published2.Links.Seifert.isTube_openTube`: the inside of a fibred solid torus is an open tube.
-/

open Set Topology Metric
open Manifold3 Manifold3.SeifertFibration

namespace Published2.Links.Seifert

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- A continuous injective map of `ℂ × S¹` into a Seifert fibred space is an open embedding, by
invariance of domain; its image misses the boundary. -/
theorem isOpenEmbedding_of_injective (S : SeifertFibration M) {ψ : ℂ × Circle → M}
    (hc : Continuous ψ) (hi : Function.Injective ψ) : IsOpenEmbedding ψ := by
  obtain ⟨-, -, hM, -, -⟩ := S.isOrientableManifold
  refine .of_continuous_injective_isOpenMap hc hi <|
    Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin (2 + 1)))
      (F := EuclideanSpace ℝ (Fin 3)) (H := EuclideanHalfSpace 3) (ι := Subtype.val) rfl
      continuous_subtype_val Subtype.val_injective
      (fun a => TopManifold.exists_chart_prod
        ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, trivial⟩
        (TopManifold.exists_chart_circle a.2))
      (fun x => ⟨chartAt _ x, mem_chart_source _ x⟩) hc hi

/-- The inside of an official fibred solid torus of type `(p, α)` is an open tube of the proofs, of
the same type; its image is the open part and it starts at the centre of the core. -/
theorem isTube_openTube (V : S.FibredTube) :
    S.IsTube V.p V.α V.openTube ∧ range V.openTube = V.openPart ∧ V.openTube (0, 1) = V.centre := by
  have hd := isOpenEmbedding_discMap (0 : ℂ) one_pos
  have hc : Continuous (FibredTube.discCoord : ℂ × Circle → _) :=
    ((hd.continuous.comp continuous_fst).subtype_mk _).prodMk continuous_snd
  refine ⟨⟨isOpenEmbedding_of_injective S (V.isClosedEmbedding.continuous.comp hc)
    fun a b h => ?_, V.isCoprime, V.α_pos.ne', fun a x => ⟨fun hx => ?_, ?_⟩⟩, V.range_openTube,
    V.openTube_zero_one⟩
  · have h' := V.isClosedEmbedding.injective h
    exact Prod.ext (hd.injective (congrArg (fun b : closedBall (0 : ℂ) 1 × Circle => (b.1 : ℂ)) h'))
      (congrArg (fun b : closedBall (0 : ℂ) 1 × Circle => b.2) h')
  · obtain ⟨y, rfl⟩ := V.mem_range_of_rel _ x hx (mem_range_self _)
    obtain ⟨θ, rfl⟩ := (V.rel_toFun_iff _ y).1 hx
    exact ⟨θ, congrArg V.toFun (FibredTube.solidTorusAct_discCoord V.p V.α θ a)⟩
  · rintro ⟨θ, rfl⟩
    exact (V.rel_toFun_iff _ _).2 ⟨θ, (FibredTube.solidTorusAct_discCoord V.p V.α θ a).symm⟩

/-- The open tubes of the proofs and the official fibred solid tori agree, in every Seifert fibred
space: a map `φ` on `ℂ × S¹` is an open tube of type `(p, q)` exactly when for each radius `r` the
map `(z, w) ↦ φ (r z, w)` on `D² × S¹` is a fibred solid torus of type `(p, q)`. -/
theorem isTube_iff {p : ℤ} {q : ℕ} {φ : ℂ × Circle → M} :
    S.IsTube p q φ ↔ ∀ r : ℝ, 0 < r →
      ∃ V : S.FibredTube, V.p = p ∧ V.α = q ∧ ∀ x, V.toFun x = φ ((r : ℂ) * x.1, x.2) := by
  have := S.isOrientableManifold.1
  refine ⟨fun h r hr => ⟨h.toFibredTube hr, rfl, rfl, fun x => rfl⟩, fun h => ?_⟩
  -- the part of `φ` over the open disc of radius `r` in terms of a fibred solid torus
  have hmem : ∀ {r : ℝ}, 0 < r → ∀ {z : ℂ}, ‖z‖ ≤ r → (r : ℂ)⁻¹ * z ∈ closedBall (0 : ℂ) 1 := by
    intro r hr z hz
    rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, inv_mul_le_iff₀ hr, mul_one]
    exact hz
  have hφ : ∀ {r : ℝ} (hr : 0 < r) {V : S.FibredTube},
      (∀ x, V.toFun x = φ ((r : ℂ) * x.1, x.2)) → ∀ (a : ℂ × Circle) (ha : ‖a.1‖ ≤ r),
        φ a = V.toFun (⟨_, hmem hr ha⟩, a.2) := by
    intro r hr V hV a ha
    rw [hV, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hr.ne')]
  have hpos : ∀ a : ℂ × Circle, 0 < ‖a.1‖ + 1 := fun a => by positivity
  refine ⟨isOpenEmbedding_of_injective S (continuous_iff_continuousAt.2 fun a => ?_)
    fun a b hab => ?_, ?_, ?_, fun a x => ?_⟩
  · obtain ⟨V, -, -, hV⟩ := h _ (hpos a)
    have hU : IsOpen {b : ℂ × Circle | ‖b.1‖ < ‖a.1‖ + 1} :=
      isOpen_lt (by fun_prop) continuous_const
    refine ContinuousOn.continuousAt ?_ (hU.mem_nhds (lt_add_one ‖a.1‖))
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun b : {b : ℂ × Circle | ‖b.1‖ < ‖a.1‖ + 1} =>
        V.toFun (⟨_, hmem (hpos a) (le_of_lt b.2)⟩, b.1.2) :=
      V.isClosedEmbedding.continuous.comp (by fun_prop)
    exact hc.congr fun b => (hφ (hpos a) hV b.1 (le_of_lt b.2)).symm
  · have hr : 0 < max ‖a.1‖ ‖b.1‖ + 1 := by positivity
    obtain ⟨V, -, -, hV⟩ := h _ hr
    rw [hφ hr hV a ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)),
      hφ hr hV b ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))] at hab
    have h' := V.isClosedEmbedding.injective hab
    exact Prod.ext (mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.2 hr.ne'))
      (congrArg (fun b : closedBall (0 : ℂ) 1 × Circle => (b.1 : ℂ)) h'))
      (congrArg (fun b : closedBall (0 : ℂ) 1 × Circle => b.2) h')
  · obtain ⟨V, rfl, rfl, -⟩ := h 1 one_pos
    exact V.isCoprime
  · obtain ⟨V, rfl, rfl, -⟩ := h 1 one_pos
    exact V.α_pos.ne'
  · obtain ⟨V, rfl, rfl, hV⟩ := h _ (hpos a)
    have ha : ‖a.1‖ ≤ ‖a.1‖ + 1 := le_add_of_nonneg_right zero_le_one
    have hθ : ∀ θ : Circle, φ (tubeAct V.p V.α θ a) =
        V.toFun (solidTorusAct V.p V.α θ (⟨_, hmem (hpos a) ha⟩, a.2)) := by
      intro θ
      rw [hV]
      refine congrArg φ (Prod.ext ?_ ?_)
      · simp only [tubeAct, solidTorusAct_fst]
        rw [mul_left_comm, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 (hpos a).ne')]
      · simp [tubeAct, solidTorusAct_snd]
    rw [hφ (hpos a) hV a ha]
    constructor
    · intro hx
      obtain ⟨y, rfl⟩ := V.mem_range_of_rel _ x hx (mem_range_self _)
      obtain ⟨θ, rfl⟩ := (V.rel_toFun_iff _ y).1 hx
      exact ⟨θ, (hθ θ).symm⟩
    · rintro ⟨θ, rfl⟩
      rw [hθ]
      exact (V.rel_toFun_iff _ _).2 ⟨θ, rfl⟩

end Published2.Links.Seifert
