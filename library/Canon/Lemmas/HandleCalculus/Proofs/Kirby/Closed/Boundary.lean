/-
Closed diagrams are those whose surgery is a sum of copies of the product of a circle and a sphere.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Boundary
import Canon.Lemmas.HandleCalculus.KirbyDiagram.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Closed.Model
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Closed.SplitUnknot
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Closed.UnknotSum
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EmptyLink

/-!
# The boundary of the handlebody of a closed diagram

The boundary of the handlebody of a diagram is surgery on all of its link, with framing zero on
the dotted circles, and the boundary of the standard model with `k` handles is surgery on a
zero-framed unlink of `k` circles, a sum of `k` copies of `S¹ × S²`.  So a diagram with a
handlebody is closed exactly when surgery on its link is such a sum.

## Main definitions

* `HandleCalculus.IsHandleSurgery k L`: surgery on `L` is a sum of `k` copies of `S¹ × S²`.

## Main results

* `HandleCalculus.isHandleSurgery_unlink`
* `HandleCalculus.exists_isHandleSurgery_of_isClosed`
* `HandleCalculus.isClosed_of_isHandleSurgery`
-/

noncomputable section

open Set Metric Function Topology Real
open scoped Manifold ContDiff
open Canon (SpatialFramedLink)

namespace HandleCalculus

/-- The three-sphere. -/
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Surgery on the framed link gives a sum of `k` copies of `S¹ × S²`. -/
def IsHandleSurgery (k : ℕ) {n : ℕ} (L : Knot.IntFramedLink (𝓡 3) S3 n) : Prop :=
  ∃ N : Canon.ClosedOrientedManifold 3,
    Kirby.IsSurgery L N.carrier (Manifold.Orientation.ofOther N.orientation) ∧ IsHandleSum k N

variable {k m n : ℕ} {L : Knot.IntFramedLink (𝓡 3) S3 n}

/-- Any two results of surgery on a framed link are homeomorphic. -/
theorem nonempty_homeomorph_of_isSurgery {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) 1 N]
    {o' : Manifold.Orientation (𝓡 3) N} (h : Kirby.IsSurgery L M o)
    (h' : Kirby.IsSurgery L N o') : Nonempty (M ≃ₜ N) := by
  obtain ⟨-, T, hT, e, -⟩ := h
  obtain ⟨e'⟩ := h'.nonempty_homeomorph_surgeredSphere T hT
  exact ⟨e.trans e'.symm⟩

/-- Surgeries that are sums are so for every manifold they give. -/
theorem IsHandleSurgery.isHandleSum (h : IsHandleSurgery k L) {N : Canon.ClosedOrientedManifold 3}
    (hN : Kirby.IsSurgery L N.carrier (Manifold.Orientation.ofOther N.orientation)) :
    IsHandleSum k N := by
  obtain ⟨N₀, h₀, hk⟩ := h
  obtain ⟨e⟩ := nonempty_homeomorph_of_isSurgery h₀ hN
  exact hk.of_homeomorph e

/-- The property depends only on the isotopy class. -/
theorem IsHandleSurgery.of_isotopicB (h : IsHandleSurgery k L)
    {L' : Knot.IntFramedLink (𝓡 3) S3 m} (hL : L.IsotopicB L') : IsHandleSurgery k L' := by
  obtain ⟨N, hN, hk⟩ := h
  exact ⟨N, hN.of_isotopicB hL, hk⟩

/-- The property for the manifold presented by a representative of period one. -/
theorem isHandleSurgery_iff {F : SpatialFramedLink} {a : Fin n ≃ Fin F.numComponents}
    (hL : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F a).toSphere)
    {N : Canon.ClosedOrientedManifold 3} (hN : F.IsSurgeryPresentation N.orientation) :
    IsHandleSurgery k L ↔ IsHandleSum k N :=
  have hLN : Kirby.IsSurgery L N.carrier (Manifold.Orientation.ofOther N.orientation) :=
    (hN.isSurgery_ofPeriodOne a).of_isotopicB hL.symm
  ⟨fun h => h.isHandleSum hLN, fun h => ⟨N, hLN, h⟩⟩

/-- A zero-framed split unknot adds one copy of `S¹ × S²`. -/
theorem isHandleSurgery_succ_iff {L' : Knot.IntFramedLink (𝓡 3) S3 m} {a : Fin m}
    {ι : Fin n ↪ Fin m} (hι : range ι = {a}ᶜ) (hsub : L'.toLink.sublink ι = L.toLink)
    (hfr : ∀ i, L'.framing (ι i) = L.framing i) (ha : L'.framing a = 0)
    (hs : Kirby.IsSplitUnknot L'.toLink a) (k : ℕ) :
    (IsHandleSurgery (k + 1) L' ↔ IsHandleSurgery k L) ∧ ¬ IsHandleSurgery 0 L' := by
  obtain ⟨A, U, G, _, _, hU, hUn, hA, hG, hsplit⟩ :=
    exists_isSplitUnion_of_isSplitUnknot hι hsub hfr hs
  obtain ⟨M, hM⟩ := A.exists_isSurgeryPresentation
  obtain ⟨N, hN⟩ := G.exists_isSurgeryPresentation
  have hf : ∀ i, U.framingNumber i = 0 := fun i => (hUn i).trans ha
  rw [isHandleSurgery_iff hA hM, isHandleSurgery_iff hG hN, isHandleSurgery_iff hG hN]
  exact ⟨isHandleSum_succ_iff_of_isSplitUnion hsplit hU hf hM hN k,
    not_isHandleSum_zero_of_isSplitUnion hsplit hU hf hM hN⟩

/-- Surgery on the empty link gives the sphere. -/
theorem isHandleSurgery_zero (L : Knot.IntFramedLink (𝓡 3) S3 0) : IsHandleSurgery 0 L := by
  obtain ⟨F, a, hL⟩ := L.exists_isotopicB_ofPeriodOne
  have h0 : F.numComponents = 0 := by simpa using (Fintype.card_congr a).symm
  obtain ⟨N, hN⟩ := F.exists_isSurgeryPresentation
  have hS : F.IsSurgeryPresentation Canon.orientedSphereThree.orientation :=
    SpatialFramedLink.isSurgeryPresentation_of_numComponents_eq_zero h0
  obtain ⟨e, -⟩ := (show F.IsKirbyEquivalent F from .refl F).areOrientedHomeomorphic hN hS
  obtain ⟨hNt, ⟨o⟩⟩ := exists_topological N
  refine (isHandleSurgery_iff hL hN).2
    ⟨⟨N.carrier, hNt, o⟩, [], rfl, by simp, ⟨e⟩, ⟨Homeomorph.refl _⟩⟩

/-- **Surgery on a zero-framed unlink of `k` circles** gives a sum of `k` copies of
`S¹ × S²`. -/
theorem isHandleSurgery_unlink : ∀ (k : ℕ) (L : Knot.IntFramedLink (𝓡 3) S3 k),
    L.toLink = (Knot.Link.ofPeriodOne (Canon.Link.unlink k) (Equiv.refl (Fin k))).toSphere →
    (∀ i, L.framing i = 0) → IsHandleSurgery k L
  | 0, L, _, _ => isHandleSurgery_zero L
  | k + 1, L, hL, hf => by
    set K := Knot.Link.ofPeriodOne (Canon.Link.unlink (k + 1)) (Equiv.refl (Fin (k + 1)))
    have hK : ∀ i t, K i t = Knot.xyCircle (3 * (i : ℕ)) t := fun i t => by
      ext j
      fin_cases j <;> simp [K, Canon.Link.unlink, Canon.Link.unitCircleAt, Knot.xyCircle] <;>
        field_simp
    have hι : range (Fin.castSuccEmb : Fin k ↪ Fin (k + 1)) = {Fin.last k}ᶜ := by
      ext x
      simp [Fin.range_castSucc, Fin.ext_iff]
      have := x.isLt
      omega
    have hs : Kirby.IsSplitUnknot L.toLink (Fin.last k) := by
      rw [hL, Kirby.isSplitUnknot_toSphere_iff]
      refine ⟨Kirby.flatDisc (3 * (k : ℝ)), Kirby.contMDiff_flatDisc _,
        (Kirby.flatDisc_injective _).injOn, fun w _ => Kirby.mfderiv_flatDisc_injective _ w,
        fun t => by rw [Kirby.flatDisc_exp, hK]; rfl, fun j hj t ⟨w, hw, e⟩ => ?_⟩
      rw [hK] at e
      refine Kirby.flatDisc_ne_xyCircle ?_ (mem_closedBall_zero_iff.1 hw) t e
      have h : (j : ℕ) + 1 ≤ k := by
        have := j.isLt
        have : (j : ℕ) ≠ k := fun e => hj (Fin.ext e)
        omega
      have h' : ((j : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
    refine ((isHandleSurgery_succ_iff (L := ⟨L.toLink.sublink Fin.castSuccEmb, fun _ => 0⟩) hι rfl
      (fun i => hf _) (hf _) hs k).1).2 (isHandleSurgery_unlink k _ ?_ fun _ => rfl)
    show L.toLink.sublink Fin.castSuccEmb = _
    rw [hL]
    exact Knot.Link.ext fun i t => rfl

/-- Surgery on zero-framed circles over the centres of `k` holes gives the boundary of the hollow
ball, a sum of `k` copies of `S¹ × S²`. -/
theorem exists_isHandleSum_homeomorph_hollowSphere {c : Fin k → ℂ} {ε : ℝ} (hc : Injective c)
    (hcfg : Kirby.IsDotConfiguration (range c) ε) :
    ∃ N : Canon.ClosedOrientedManifold 3, ConnectedSpace N.carrier ∧ IsHandleSum k N ∧
      Nonempty (N.carrier ≃ₜ Kirby.hollowSphere (range c) ε) := by
  obtain ⟨L₀, T₀, hL₀, hT₀, -⟩ := Kirby.exists_dotCircles_tube hcfg hc
  set LU : Knot.IntFramedLink (𝓡 3) S3 k := ⟨L₀, fun _ => 0⟩
  obtain ⟨T, hT, ⟨e⟩⟩ := Kirby.exists_homeomorph_hollowSphere (L := LU) hcfg (fun _ => rfl) T₀ hT₀
  set K := Knot.Link.ofPeriodOne (Canon.Link.unlink k) (Equiv.refl (Fin k))
  have hiso : LU.IsotopicB ⟨K.toSphere, fun _ => 0⟩ :=
    Knot.IntFramedLink.isotopicB_of_toLink
      (Kirby.isotopicB_toSphere_of_dotCircles
        (fun i => lt_of_le_of_lt (le_add_of_nonneg_right hcfg.2.1.le)
          (hcfg.2.2.1 _ (mem_range_self i))) hL₀ (L' := K) fun i t => by
          ext j
          fin_cases j <;> simp [K, Canon.Link.unlink, Canon.Link.unitCircleAt, Knot.xyCircle] <;>
            field_simp) fun _ => rfl
  obtain ⟨N, hN, hk⟩ := (isHandleSurgery_unlink k ⟨K.toSphere, fun _ => 0⟩ rfl fun _ => rfl)
    |>.of_isotopicB hiso.symm
  exact ⟨N, hN.connectedSpace, hk, (hN.nonempty_homeomorph_surgeredSphere T hT).map
    fun e' => e'.trans e⟩

/-- **The boundary of a presented manifold with boundary** is surgery on the link. -/
theorem exists_isSurgery_homeomorph_boundary {D : KirbyDiagram}
    {W : Manifold.OrientedManifold.{0} (𝓡∂ 4)} (h : D.Presents W.carrier W.orientation)
    (hb : ((𝓡∂ 4).boundary W.carrier).Nonempty) :
    ∃ N : Canon.ClosedOrientedManifold 3,
      Kirby.IsSurgery D.link N.carrier (Manifold.Orientation.ofOther N.orientation) ∧
      Nonempty (N.carrier ≃ₜ ↥((𝓡∂ 4).boundary W.carrier)) := by
  obtain ⟨D', ⟨e, δ, hiso, hfe, -⟩, -, T, c, ε, m, f, hcfg, hf, hdot, hlk, φ, g, η, hφ,
    -, -, -, -, -, -, hend⟩ := h
  obtain ⟨T', hlk', ⟨e₁⟩⟩ := Kirby.Trace.exists_tube_homeomorph_hollowBoundary hcfg hf hdot hlk
  obtain ⟨F, a, hF⟩ := D'.link.exists_isotopicB_ofPeriodOne
  obtain ⟨N, -, hN⟩ := Kirby.exists_isSurgery_and_isSurgeryPresentation hF
  obtain ⟨e₀⟩ := hN.nonempty_homeomorph_surgeredSphere T' hlk'
  refine ⟨N, hN.of_isotopicB (show D.link.IsotopicB D'.link from ⟨e, δ, hiso, hfe⟩).symm, ?_⟩
  rcases hend with ⟨-, hbd, -⟩ | ⟨hbd, -⟩
  · let B : Set (Kirby.Trace.hollow (fun j => Kirby.attachingMap T (f j)) (c '' D'.dotted) ε) :=
      {x | (x : Kirby.Trace fun j => Kirby.attachingMap T (f j)) ∈
        Kirby.Trace.hollowBoundary (fun j => Kirby.attachingMap T (f j)) (c '' D'.dotted) ε}
    let e₂ : Kirby.Trace.hollowBoundary (fun j => Kirby.attachingMap T (f j))
        (c '' D'.dotted) ε ≃ₜ B :=
      { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩
        invFun := fun x => ⟨x.1.1, x.2⟩
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    have hran : range (φ ∘ ((↑) : B → _)) = (𝓡∂ 4).boundary W.carrier := by
      rw [range_comp, Subtype.range_coe]
      exact hbd.symm
    exact ⟨((e₀.trans e₁).trans e₂).trans (((hφ.isEmbedding.comp
      IsEmbedding.subtypeVal).toHomeomorph).trans (Homeomorph.setCongr hran))⟩
  · exact absurd hbd hb.ne_empty

/-- The boundary of the standard model is a sum of `k` copies of `S¹ × S²`. -/
theorem exists_isHandleSum_homeomorph_model (k : ℕ) :
    ∃ N : Canon.ClosedOrientedManifold 3, ConnectedSpace N.carrier ∧ IsHandleSum k N ∧
      Nonempty (N.carrier ≃ₜ frontier (Trisection.model k)) := by
  obtain ⟨c, ε, hc, hcfg, ⟨e⟩⟩ := Model.exists_homeomorph_hollowSphere k
  obtain ⟨N, hN, hk, ⟨e'⟩⟩ := exists_isHandleSum_homeomorph_hollowSphere hc hcfg
  exact ⟨N, hN, hk, ⟨e'.trans e.symm⟩⟩

/-- Surgery on the link of a closed diagram is a sum of copies of `S¹ × S²`. -/
theorem exists_isHandleSurgery_of_isClosed {D : KirbyDiagram} (h : D.IsClosed) :
    ∃ k, IsHandleSurgery k D.link := by
  obtain ⟨W, hW, k, ⟨e⟩⟩ := h
  obtain ⟨N₀, hc, hk, ⟨e₀⟩⟩ := exists_isHandleSum_homeomorph_model k
  obtain ⟨x⟩ : Nonempty N₀.carrier := inferInstance
  obtain ⟨N, hN, ⟨e₁⟩⟩ := exists_isSurgery_homeomorph_boundary hW
    ⟨_, (e.symm (e₀ x)).2⟩
  exact ⟨k, N, hN, hk.of_homeomorph ((e₀.trans e.symm).trans e₁.symm)⟩

/-- A diagram presenting a manifold with boundary is closed if surgery on its link is a sum of
copies of `S¹ × S²`. -/
theorem isClosed_of_isHandleSurgery {D : KirbyDiagram} {W : Manifold.OrientedManifold.{0} (𝓡∂ 4)}
    (hW : D.Presents W.carrier W.orientation) (hb : ((𝓡∂ 4).boundary W.carrier).Nonempty)
    (h : IsHandleSurgery k D.link) : D.IsClosed := by
  obtain ⟨N₀, hc, hk, ⟨e₀⟩⟩ := exists_isHandleSum_homeomorph_model k
  obtain ⟨N, hN, ⟨e₁⟩⟩ := exists_isSurgery_homeomorph_boundary hW hb
  have : ConnectedSpace N.carrier := hN.connectedSpace
  obtain ⟨e⟩ := (h.isHandleSum hN).nonempty_homeomorph hk
  exact ⟨W, hW, k, ⟨(e₁.symm.trans e).trans e₀⟩⟩

end HandleCalculus

end
