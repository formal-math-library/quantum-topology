/-
The torus of the faces of a triangulation under a renumbering of the faces and their sides.
-/
import Canon.Lemmas.FurtherTheory.CornerGeneration.Triangle
import Canon.Lemmas.QuantumTrace.SLn.EndWordExponent

/-!
# Relabelling the faces of a triangulation

When the face `f` of a triangulation becomes the face `φ f` and its side `k` the side `k + r f`, the
small vertices of the faces correspond, and so do the quantum tori of the faces.  A triangle map
intertwines a diffeomorphism that rotates the triangle with this relabelling.

## Main definitions

* `FurtherTheorems.SLnNaturality.turn`, `FurtherTheorems.SLnNaturality.vertexEquiv`: the small vertices.
* `FurtherTheorems.SLnNaturality.relabel`: the relabelling of the torus of the faces.

## Main results

* `FurtherTheorems.SLnNaturality.ofTriangle_triangleMap`: a triangle map under a rotation.
-/

open scoped Manifold ContDiff
open Finset Surface Skein SLnTriangle FurtherTheory.CornerGeneration

noncomputable section

namespace FurtherTheorems.SLnNaturality

variable {n : ℕ}

/-- The small vertices turned by `r`: the coordinate `k + r` of a vertex is the coordinate `k` of
the turned one. -/
def turn (r : Fin 3) : SmallVertex n ≃ SmallVertex n where
  toFun b := ⟨fun k => b.1 (k + r), by
    have := coord_sum r b
    simpa only [zero_add, add_comm 1 r, add_comm 2 r] using this⟩
  invFun b := ⟨fun k => b.1 (k - r), by
    have := coord_sum (0 - r) b
    simpa only [sub_add_eq_add_sub, zero_add] using this⟩
  left_inv b := Subtype.ext (funext fun k => congrArg b.1 (sub_add_cancel k r))
  right_inv b := Subtype.ext (funext fun k => congrArg b.1 (add_sub_cancel_right k r))

/-- The coordinates of a turned vertex. -/
theorem turn_apply (r : Fin 3) (b : SmallVertex n) (k : Fin 3) : (turn r b).1 k = b.1 (k + r) := rfl

/-- The quiver of the triangle is invariant under turning the triangle. -/
theorem triangleQuiver_turn (r : Fin 3) (v w : SmallVertex n) :
    triangleQuiver (turn r v) (turn r w) = triangleQuiver v w := by
  have ha : ∀ (m : Fin 3) (v w : SmallVertex n),
      (turn r v).IsArrow m (turn r w) ↔ v.IsArrow (m + r) w := fun m v w => by
    simp only [SmallVertex.IsArrow, turn_apply, add_right_comm m _ r]
  have hw : ∀ (m : Fin 3) (v : SmallVertex n), (turn r v).weight m = v.weight (m + r) :=
    fun m v => by simp only [SmallVertex.weight, turn_apply, add_right_comm m _ r]
  simp only [triangleQuiver, ha, hw]
  exact Equiv.sum_comp (Equiv.addRight r) fun m : Fin 3 =>
    ((if v.IsArrow m w then v.weight m else 0) - if w.IsArrow m v then w.weight m else 0)

variable {F F' : Type*}

/-- The correspondence of the small vertices of the faces when the face `f` becomes the face `φ f`
and its side `k` the side `k + r f`. -/
def vertexEquiv (φ : F ≃ F') (r : F → Fin 3) : F × SmallVertex n ≃ F' × SmallVertex n where
  toFun p := (φ p.1, (turn (r p.1)).symm p.2)
  invFun p := (φ.symm p.1, turn (r (φ.symm p.1)) p.2)
  left_inv p := by simp
  right_inv p := by simp

variable [Fintype F] [Fintype F']

/-- The form of the faces is invariant under relabelling them. -/
theorem faceForm_vertexEquiv (φ : F ≃ F') (r : F → Fin 3) (a b : F × SmallVertex n → ℤ) :
    faceForm n F' (fun p => a ((vertexEquiv φ r).symm p)) (fun p => b ((vertexEquiv φ r).symm p)) =
      faceForm n F a b := by
  rw [faceForm_apply, faceForm_apply, ← φ.sum_comp]
  refine sum_congr rfl fun f _ => ?_
  rw [← (turn (r f)).symm.sum_comp]
  refine sum_congr rfl fun v _ => ?_
  rw [← (turn (r f)).symm.sum_comp]
  refine sum_congr rfl fun w _ => ?_
  rw [← triangleQuiver_turn (r f)]
  simp [vertexEquiv]

variable {R : Type*} [CommRing R]

/-- **The relabelling of the torus of the faces** when the face `f` becomes the face `φ f` and its
side `k` the side `k + r f`. -/
def relabel (w : Rˣ) (φ : F ≃ F') (r : F → Fin 3) :
    QuantumTorus R w (faceForm n F) →ₐ[R] QuantumTorus R w (faceForm n F') :=
  QuantumTorus.map (AddMonoidHom.mk' (fun a p => a ((vertexEquiv φ r).symm p)) fun _ _ => rfl)
    (faceForm_vertexEquiv φ r)

/-- The relabelling permutes the monomials. -/
theorem relabel_e (w : Rˣ) (φ : F ≃ F') (r : F → Fin 3) (a : F × SmallVertex n → ℤ) :
    relabel (R := R) w φ r (QuantumTorus.e w (faceForm n F) a) =
      QuantumTorus.e w (faceForm n F') fun p => a ((vertexEquiv φ r).symm p) :=
  QuantumTorus.map_e _ _ a


variable {D : Type*} [TopologicalSpace D] {τ : IdealTriangulation D Unit (Fin 3)}

/-- Relabelling the monomials of a triangle on one face. -/
theorem relabel_ofTriangle_e (w : Rˣ) (φ : F ≃ F') (r : F → Fin 3) (f : F)
    {k k' : SmallVertex n → ℤ} (hk : ∀ b, k (turn (r f) b) = k' b) :
    relabel (R := R) w φ r (ofTriangle τ () (fun _ => rfl) w f
        (QuantumTorus.e w (τ.nForm n) (triangleExponent τ () k))) =
      ofTriangle τ () (fun _ => rfl) w (φ f)
        (QuantumTorus.e w (τ.nForm n) (triangleExponent τ () k')) := by
  have hinj := τ.smallVertex_injective (n := n) (IdealTriangulation.side_unit_injective τ)
  rw [ofTriangle_e, ofTriangle_e, relabel_e]
  refine congrArg _ (funext fun ⟨g, b⟩ => ?_)
  obtain ⟨g, rfl⟩ := φ.surjective g
  show singleFace f _ (φ.symm (φ g), turn (r (φ.symm (φ g))) b) = _
  rw [φ.symm_apply_apply]
  by_cases hg : g = f
  · subst hg
    rw [singleFace_self, singleFace_self, triangleExponent_smallVertex hinj,
      triangleExponent_smallVertex hinj, hk]
  · rw [singleFace_of_ne hg, singleFace_of_ne (φ.injective.ne hg)]

/-- Relabelling permutes the values of the arcs at the corners. -/
theorem relabel_cornerValue (w : Rˣ) (φ : F ≃ F') (r : F → Fin 3) (f : F) (a : Fin 3)
    (s t : Fin n) :
    relabel (R := R) w φ r (ofTriangle τ () (fun _ => rfl) w f (slnCornerValue w τ () a s t)) =
        ofTriangle τ () (fun _ => rfl) w (φ f) (slnCornerValue w τ () (a + r f) s t) ∧
      relabel (R := R) w φ r
          (ofTriangle τ () (fun _ => rfl) w f (slnReverseCornerValue w τ () a s t)) =
        ofTriangle τ () (fun _ => rfl) w (φ f) (slnReverseCornerValue w τ () (a + r f) s t) := by
  classical
  have hW : ∀ (L M : ℕ) (p : Fin n → Fin n) (b : SmallVertex n),
      IsWestOfPath L M p a (turn (r f) b) ↔ IsWestOfPath L M p (a + r f) b := fun L M p b => by
    simp only [IsWestOfPath, turn_apply, add_right_comm a 2]
  constructor
  · unfold slnCornerValue
    split_ifs
    · simp only [map_sum]
      exact sum_congr rfl fun p _ => relabel_ofTriangle_e w φ r f fun b => by
        simp only [hW, turn_apply]
    · simp only [map_zero]
  · unfold slnReverseCornerValue
    split_ifs
    · simp only [map_sum]
      exact sum_congr rfl fun p _ => relabel_ofTriangle_e w φ r f fun b => by
        simp only [hW, turn_apply]
    · simp only [map_zero]

variable [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) D} {w : Rˣ} {b c : D → D}

/-- **A triangle map intertwines a rotation of the triangle with the rotation of its torus.** -/
theorem ofTriangle_triangleMap (hn : 2 ≤ n)
    {φ₀ : StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n}
    (hφ : IsSLnTriangleMap w τ () φ₀) (φ : F ≃ F') (r : F → Fin 3) (f : F)
    (h : IsSummand o o b c) (hb : Function.Surjective b)
    (hside : ∀ k, b '' τ.edgeSet (τ.side () k) = τ.edgeSet (τ.side () (k + r f)))
    (U : FramedWeb (𝓡∂ 2) D n) :
    ofTriangle τ () (fun _ => rfl) w (φ f) (φ₀ (StatedSLnSkein.mk o R (w ^ n) U)) =
      relabel w φ r (ofTriangle τ () (fun _ => rfl) w f
        (φ₀ (StatedSLnSkein.mk o R (w ^ n) (h.webPart U)))) := by
  obtain ⟨hτ, hinj, hval⟩ := FurtherNotions.SLnTriangleMap.iff_hasArcValues.1 hφ
  obtain ⟨B, hB⟩ := exists_algHom_pushWeb (n := n) (R := R) (v := w ^ n)
    (isPushMap_of_isSummand h) h.contMDiff h.preserves
  have key : (ofTriangle τ () (fun _ => rfl) w (φ f)).comp (φ₀.comp B) =
      (relabel w φ r).comp ((ofTriangle τ () (fun _ => rfl) w f).comp φ₀) := by
    refine AlgHom.ext_of_adjoin_eq_top (adjoin_cornerArcs_eq_top hn w hτ hinj) ?_
    rintro _ ⟨⟨⟩, k, l, s, t, V, hkl, hV, rfl⟩
    have hV' := isSimpleArc_pushWeb h hV
    rw [hside, hside] at hV'
    simp only [AlgHom.comp_apply, hB]
    obtain rfl | rfl := (by decide : ∀ k l : Fin 3, k ≠ l → l = k + 2 ∨ k = l + 2) k l hkl
    · rw [(hval k s t V).1 hV, (relabel_cornerValue w φ r f k s t).1,
        (hval (k + r f) s t _).1 (by rwa [add_right_comm] at hV')]
    · rw [(hval l t s V).2 hV, (relabel_cornerValue w φ r f l t s).2,
        (hval (l + r f) t s _).2 (by rwa [add_right_comm] at hV')]
  have h1 := AlgHom.congr_fun key (StatedSLnSkein.mk o R (w ^ n) (h.webPart U))
  simp only [AlgHom.comp_apply, hB] at h1
  rwa [pushWeb_webPart h U fun z _ => hb z.1] at h1

end FurtherTheorems.SLnNaturality
