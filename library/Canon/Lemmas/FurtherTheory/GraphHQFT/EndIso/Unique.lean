/-
The coloured surface at an end of a coloured G-graph.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Degree
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Tips

/-!
# The coloured surface at an end of a coloured `G`-graph

Two coloured surfaces that are isomorphic to the same end of a coloured `G`-graph are isomorphic.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.changeIso`: the isomorphism.

## Main results

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.exists_isoOnto`
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- Two commutative squares of isomorphisms with a common edge, side by side. -/
theorem comp_symm_comp {C : Type u} [Category.{v} C] {A A' B B' D E : C} {a : A ≅ D} {a' : A' ≅ D}
    {q : D ≅ E} {m : A ≅ B} {m' : A' ≅ B'} {f : B ≅ E} {f' : B' ≅ E} (h : a ≪≫ q = m ≪≫ f)
    (h' : a' ≪≫ q = m' ≪≫ f') : (a ≪≫ a'.symm) ≪≫ m' = m ≪≫ f ≪≫ f'.symm := by
  have e : m' = a' ≪≫ q ≪≫ f'.symm := by
    rw [← Iso.trans_assoc, h', Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  rw [e, Iso.trans_assoc, Iso.symm_self_id_assoc, ← Iso.trans_assoc, h, Iso.trans_assoc]

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredSurface.EndIso

open MarkedSurface (MapsTrack MapsLoop)

variable {M N : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} (r : M.EndIso P o)
  (s : N.EndIso P o) {p : M.Point} {a : M.marks}

/-- The class of maps on the surface is the restriction of that on the complement of the graph. -/
theorem comap_mapClass : P.mapClass.comap r.offMarks
    (fun _ hm => .inl (r.toFun_mem_boundaryPoints hm)) = M.mapClass := by
  obtain ⟨g, h, H⟩ := r.mapClass_eq
  refine Eq.trans ?_ g.2
  refine (congrArg (BasedMap.HomotopyClass.comap r.offMarks _) h.2.symm).trans ?_
  exact congrArg BasedMap.HomotopyClass.mk (Subtype.ext (ContinuousMap.ext fun m =>
    (H m (r.offMarks m) rfl).symm))

/-- The isomorphism of colours for any name of the arc. -/
def colourIsoAt {b : Fin P.graph.arcs} (hb : (r.tip a).1 = b) (γ : M.Track p a) {q : P.Point}
    (τ : P.Track q (.inl b)) (h : MapsTrack r.toFun γ τ) : M.colour γ ≅ P.colouring.colour τ := by
  subst hb
  exact r.colourIso γ τ h

theorem colourIsoAt_comp {b : Fin P.graph.arcs} (hb : (r.tip a).1 = b) {q : P.Point} (β : M.Loop p)
    (β' : P.Detour q q) (hβ : MapsLoop r.toFun β β') (γ γ' : M.Track p a)
    (τ τ' : P.Track q (.inl b)) (hγ : γ.comp β = γ') (hτ : β'.trans τ = τ') (h h') (g : G)
    (hg : MarkedSurface.elem φ β = g) (hg' : GGraph.elem φ β' = g) :
    r.colourIsoAt hb γ' τ' h' ≪≫ P.colouring.iso β' τ τ' hτ g hg' =
      M.iso β γ γ' hγ g hg ≪≫ (S.action.F g).mapIso (r.colourIsoAt hb γ τ h) := by
  subst hb
  exact r.colourIso_comp β β' hβ γ γ' τ τ' hγ hτ h h' g hg hg'

/-- The diffeomorphism between two surfaces at the same end. -/
def change : M.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ N.M :=
  r.toDiffeomorph.trans s.toDiffeomorph.symm

theorem toFun_change (m : M.M) : s.toFun (r.change s m) = r.toFun m :=
  congrArg (endIncl P.space o) (s.toDiffeomorph.apply_symm_apply _)

theorem change_mem_marks (m : M.M) : r.change s m ∈ N.marks ↔ m ∈ M.marks :=
  (s.mem_marks _).symm.trans ((congrArg (· ∈ P.graph.support) (r.toFun_change s m)).to_iff.trans
    (r.mem_marks m))

theorem tip_change (a : M.marks) : s.tip ⟨r.change s a, (r.change_mem_marks s a).2 a.2⟩ = r.tip a :=
  P.graph.end_injective ((s.toFun_mark _).symm.trans ((r.toFun_change s a).trans (r.toFun_mark a)))

theorem injective_mfderiv (m : M.M) :
    Function.Injective (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) r.toFun m) :=
  Bordism.HQFTBridge.injective_of_boundaryOrientationDet_ne_zero _ fun h₀ =>
    (r.orientation_pos m).ne' (by rw [h₀, mul_zero, mul_zero])

/-- This diffeomorphism preserves the tangent directions of the marked points. -/
theorem direction_change (a : M.marks) :
    SameRay ℝ (mfderiv (𝓡 2) (𝓡 2) (r.change s) (a : M.M) (M.direction a).someVector)
      (N.direction ⟨r.change s a, (r.change_mem_marks s a).2 a.2⟩).someVector := by
  have h₁ := r.direction_eq a
  have h₂ := s.direction_eq ⟨r.change s a, (r.change_mem_marks s a).2 a.2⟩
  have hv := P.graph.velocity_end_ne_zero (r.tip_notMem a)
  rw [r.tip_change s a] at h₂
  let J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) s.toFun (r.change s a)
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) (r.change s) (a : M.M)
  have hc : HasMFDerivAt (𝓡 2) (𝓡∂ (2 + 1)) r.toFun (a : M.M) (J.comp D) :=
    (HasMFDerivAt.comp (g := s.toFun) (a : M.M)
      ((s.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt
      ((r.change s).mdifferentiable (by simp) _).hasMFDerivAt).congr_of_eventuallyEq
        (.of_forall fun m => (r.toFun_change s m).symm)
  have h₃ : SameRay ℝ (J (D (M.direction a).someVector))
      (velocity (P.graph.rise (.inl (r.tip a).1) (1 / 2, level (r.tip a).2))) :=
    (congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) =>
      SameRay ℝ (A (M.direction a).someVector) _) hc.mfderiv).mp h₁
  exact (s.injective_mfderiv (r.change s a)).sameRay_map_iff.1
    (h₃.trans h₂.symm fun h => absurd h hv)

/-- Two marked surfaces at the same end are isomorphic. -/
def changeMarked : M.toMarkedSurface.IsoOnto N.toMarkedSurface univ where
  toFun := r.change s
  isLocalDiffeomorph := (r.change s).isLocalDiffeomorph
  injective := (r.change s).injective
  range_eq := (r.change s).surjective.range_eq
  isPreserving := (s.isPreserving.symm (by simp) s.toDiffeomorph).comp r.isPreserving
    (s.toDiffeomorph.symm.mdifferentiable (by simp)) (r.toDiffeomorph.mdifferentiable (by simp))
  mem_basepoints m := by
    have h₁ : r.toDiffeomorph m ∈ (endSurface P.space o).basepoints ↔ m ∈ M.basepoints := by
      rw [← r.image_basepoints]
      exact r.toDiffeomorph.injective.mem_set_image
    have h₂ : s.toDiffeomorph (r.change s m) ∈ (endSurface P.space o).basepoints ↔
        r.change s m ∈ N.basepoints := by
      rw [← s.image_basepoints]
      exact s.toDiffeomorph.injective.mem_set_image
    rw [← h₁, ← h₂]
    exact iff_of_eq (congrArg (· ∈ _) (s.toDiffeomorph.apply_symm_apply _))
  mem_marks := r.change_mem_marks s
  direction_eq := r.direction_change s
  sign_eq a := by
    rw [s.sign_eq, r.sign_eq, r.tip_change s a]
  mapClass_comp := by
    obtain ⟨h, hh⟩ := Quotient.exists_rep P.mapClass
    rw [← r.comap_mapClass, ← s.comap_mapClass, ← hh]
    exact congrArg BasedMap.HomotopyClass.mk (Subtype.ext (ContinuousMap.ext fun m =>
      congrArg h.1 (Subtype.ext (r.toFun_change s m))))

/-- This isomorphism carries a track to one that determines the same track of the arc. -/
theorem mapsTrack_change (γ : M.Track p a) :
    MapsTrack s.toFun ((r.changeMarked s).track γ) (r.track γ) := by
  obtain ⟨δ, δ', t, ht, rfl, h, h₁, h₂⟩ := r.mapsTrack_iff.2 (rfl : r.track γ = _)
  refine ⟨(r.changeMarked s).arrival δ, δ', t, ht, rfl, h, fun u hu =>
    (h₁ u hu).trans (r.toFun_change s _).symm, fun u hu => ⟨(h₂ u hu).1, fun hu' => ?_⟩⟩
  exact (congrArg (· ∈ P.graph.above _) (r.toFun_change s _)).mpr ((h₂ u hu).2 hu')

theorem mapsLoop_change (β : M.Loop p) :
    MapsLoop s.toFun ((r.changeMarked s).loop β) (r.loop β) := by
  induction β using Path.Homotopic.Quotient.ind with | mk β =>
  exact ⟨β.map (r.changeMarked s).offMarks.continuous, β.map r.offMarks.continuous, rfl, rfl,
    fun t => (r.toFun_change s _).symm⟩

theorem tip_change_fst (a : M.marks) : (s.tip ((r.changeMarked s).mark a)).1 = (r.tip a).1 :=
  congrArg Prod.fst (r.tip_change s a)

/-- Two coloured surfaces at the same end are isomorphic. -/
def changeIso : M.IsoOnto N univ where
  toMarkedIso := r.changeMarked s
  colourIso {p a} γ γ' h := r.colourIso γ (r.track γ) (r.mapsTrack_iff.2 rfl) ≪≫
    (s.colourIsoAt (r.tip_change_fst s a) γ' (r.track γ) (h ▸ r.mapsTrack_change s γ)).symm
  colourIso_comp {p a} β β' hβ γ ρ γ' ρ' h h' hρ hρ' b hb₁ hb₂ := by
    have hτ : (r.loop β).trans (r.track γ) = r.track ρ := by rw [← r.track_comp, hρ]
    have h₁ := r.colourIso_comp β (r.loop β) (r.mapsLoop_iff.2 rfl) γ ρ (r.track γ) (r.track ρ) hρ
      hτ (r.mapsTrack_iff.2 rfl) (r.mapsTrack_iff.2 rfl) b hb₁ ((r.elem_loop β).trans hb₁)
    have h₂ := s.colourIsoAt_comp (r.tip_change_fst s a) β' (r.loop β) (hβ ▸ r.mapsLoop_change s β)
      γ' ρ' (r.track γ) (r.track ρ) hρ' hτ (h ▸ r.mapsTrack_change s γ)
      (h' ▸ r.mapsTrack_change s ρ) b hb₂ ((r.elem_loop β).trans hb₁)
    exact (comp_symm_comp h₁ h₂).trans (congrArg (M.iso β γ ρ hρ b hb₁ ≪≫ ·)
      (Iso.ext ((S.action.F b).map_comp _ _).symm))

/-- **The coloured surface at an end** of a coloured `G`-graph is unique up to isomorphism. -/
theorem exists_isoOnto : ∃ f : M.IsoOnto N univ, ∀ m, s.toFun (f.toFun m) = r.toFun m :=
  ⟨r.changeIso s, r.toFun_change s⟩

end ColouredSurface.EndIso

end FurtherTheory.GraphHQFT
