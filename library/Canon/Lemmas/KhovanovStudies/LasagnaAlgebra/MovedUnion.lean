/-
Unions of foams moved by affine maps of the plane.
-/
import Canon.Lemmas.FloerLinks.Moved.Foam
import Canon.Lemmas.FurtherProofs.SplitProduct.Unions

/-!
# Moved unions of foams

An affine map of the plane applied at every height keeps the heights of collars and takes the
class of a foam to the class of the moved foam.  Two ways of uniting three foams, the middle one
seen from either side, give foams with the triangles of all three.

## Main results

* `KhovanovStudies.LasagnaAlgebra.hasUpperCollar_of_union`: collars of a union.
* `KhovanovStudies.LasagnaAlgebra.hasUpperCollar_foam`: collars of moved foams.
* `KhovanovStudies.LasagnaAlgebra.stateSpaceEquiv_foamClass`: classes of moved foams.
* `KhovanovStudies.LasagnaAlgebra.isFoamUnion_foam_assoc`: **the union of three foams**.
-/

open GlFoam GlFoam.Triangulation FoamCat FloerLinks
open FurtherProofs.SplitProduct (Union WebUnion InHalf intoUnion intoUnionParts)

noncomputable section

namespace KhovanovStudies.LasagnaAlgebra

set_option maxSynthPendingDepth 3

variable {Γ Δ Θ : PlaneWeb}

/-- Two foams side by side, with upper collars of one height, have one of that height. -/
theorem hasUpperCollar_of_union (V : WebUnion Γ Δ Θ) {F G W : Foam ((ℝ × ℝ) × ℝ)}
    (U : Union W F G) (hU : U.pointL = id ∧ U.pointR = id) {ε : ℝ}
    (hF : F.HasUpperCollar Γ ε) (hG : G.HasUpperCollar Δ ε) : W.HasUpperCollar Θ ε := by
  obtain ⟨f, hf, hfo⟩ := hF
  obtain ⟨g, hg, hgo⟩ := hG
  refine ⟨fun x => Sum.elim (fun e => U.left (f (e, x.2))) (fun e => U.right (g (e, x.2)))
    (V.edge.symm x.1), fun e j => ?_, fun t k hk => ?_⟩
  · obtain ⟨y | y, rfl⟩ := V.edge.surjective e <;>
      simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, V.tail_eq, V.head_eq,
        V.thickness_eq]
    · obtain ⟨ht, r, hr⟩ := hf y j
      exact ⟨(U.thicknessL _).trans ht, r, fun i => by
        rw [U.transL.vertex_eq, hU.1]; exact hr i⟩
    · obtain ⟨ht, r, hr⟩ := hg y j
      exact ⟨(U.thicknessR _).trans ht, r, fun i => by
        rw [U.transR.vertex_eq, hU.2]; exact hr i⟩
  · rcases U.cover t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [U.transL.vertex_eq, hU.1] at hk
      obtain ⟨⟨y, j⟩, rfl⟩ := hfo s k hk
      exact ⟨(V.edge (.inl y), j), by simp⟩
    · rw [U.transR.vertex_eq, hU.2] at hk
      obtain ⟨⟨y, j⟩, rfl⟩ := hgo s k hk
      exact ⟨(V.edge (.inr y), j), by simp⟩

/-- Two confined foams side by side keep the height of their collars. -/
theorem hasUpperCollar_intoUnion (V : WebUnion Γ Δ Θ) {F : FoamBetween PlaneWeb.empty Γ}
    {G : FoamBetween PlaneWeb.empty Δ} (hF : InHalf (-1) F) (hG : InHalf 1 G) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hFc : F.toFoam.HasUpperCollar Γ ε)
    (hGc : G.toFoam.HasUpperCollar Δ ε) :
    (intoUnion V F G hF hG ⟨ε, hε, hFc, hGc⟩).toFoam.HasUpperCollar Θ ε :=
  hasUpperCollar_of_union V (intoUnionParts V hF hG _) ⟨rfl, rfl⟩ hFc hGc

variable (A : OrientedAffine) {Γ' : PlaneWeb}

/-- A foam into a web, moved into the moved web. -/
abbrev foamInto (h : PlaneWeb.IsRenaming A.perm Γ Γ') (F : FoamBetween PlaneWeb.empty Γ) :
    FoamBetween PlaneWeb.empty Γ' :=
  A.foam (PlaneWeb.isRenaming_empty A.perm) h F

/-- A moved foam has collars of the same height. -/
theorem hasUpperCollar_foam (h : PlaneWeb.IsRenaming A.perm Γ Γ')
    {F : FoamBetween PlaneWeb.empty Γ} {ε : ℝ} (hF : F.toFoam.HasUpperCollar Γ ε) :
    (foamInto A h F).toFoam.HasUpperCollar Γ' ε := by
  obtain ⟨fan, hfan, hcover⟩ := hF
  obtain ⟨fan', h', hc'⟩ :=
    SlabFoam.collar_rename (th := fun t => F.thickness (F.toFoam.facet t)) h fan false hfan hcover
  exact ⟨fan', h', hc'⟩

/-- **The isomorphism of the state spaces takes the class of a foam to that of the moved foam.** -/
theorem renameEquiv_foamClass {N : ℕ} (hΓ : IsDualWeb N Γ) (hΓ' : IsDualWeb N Γ')
    (h : PlaneWeb.IsRenaming A.perm Γ Γ') (F : FoamBetween PlaneWeb.empty Γ) :
    renameEquiv hΓ hΓ' h (StateSpace.foamClass N ℤ F) =
      StateSpace.foamClass N ℤ (foamInto A h F) := by
  refine sub_eq_zero.1 (StateSpace.eq_zero_of_pairingWith N ℤ fun G => ?_)
  rw [map_sub, sub_eq_zero]
  show StateSpace.pairingWith N ℤ G (renameMap hΓ hΓ' h (StateSpace.foamClass N ℤ F)) = _
  rw [pairingWith_renameMap_foamClass, StateSpace.pairingWith_foamClass]
  refine Subtype.ext ?_
  show _ = MvPolynomial.map (Int.castRingHom ℤ) _
  rw [show Int.castRingHom ℤ = RingHom.id ℤ from RingHom.ext_int _ _, MvPolynomial.map_id]
  rfl

/-- The isomorphism of the resolutions of a moved diagram on classes of foams. -/
theorem stateSpaceEquiv_foamClass (N : ℕ) {D : DrawnDiagram} (r : D.State)
    (F : FoamBetween PlaneWeb.empty (D.resolution r)) :
    A.stateSpaceEquiv N D r (StateSpace.foamClass N ℤ F) =
      StateSpace.foamClass N ℤ (foamInto A (A.isRenaming_resolution D r) F) :=
  renameEquiv_foamClass A _ _ _ F

/-- The points of a moved foam are the moved points. -/
theorem points_foamInto (h : PlaneWeb.IsRenaming A.perm Γ Γ')
    (F : FoamBetween PlaneWeb.empty Γ) {v : (ℝ × ℝ) × ℝ}
    (hv : v ∈ points (foamInto A h F).vertex) :
    ∃ w ∈ points F.vertex, v = planeMap A.perm w := by
  obtain ⟨⟨t, k⟩, -, rfl⟩ := Finset.mem_image.1 hv
  exact ⟨F.vertex t k, FurtherProofs.SplitProduct.vertex_mem_points _ t k, rfl⟩

/-- Decorations carried twice are carried once. -/
theorem castDecoration_castDecoration {l l' l'' : ℕ} (h : l = l') (h' : l' = l'')
    (p : MvPolynomial.symmetricSubalgebra (Fin l) ℤ) :
    castDecoration h' (castDecoration h p) = castDecoration (h.trans h') p := by
  subst h h'; rfl

variable {Γ₁ Γ₂ Γ₃ Γ₂' Γ₁₂ Γ₁₂' Γ₁₂₃ Γ₁₂₃' Γ₂₃ Γ₂₃' : PlaneWeb}

/-- **The union of three foams.**  If the union of two foams, moved by `A`, is united with a
third and all is moved back by `B`, the result is the union of the first with the moved back
union of the moved second and the third. -/
theorem isFoamUnion_foam_assoc {A B : OrientedAffine} (hBA : ∀ x, B.map (A.map x) = x)
    (h₂ : PlaneWeb.IsRenaming A.perm Γ₂ Γ₂') (h₁₂ : PlaneWeb.IsRenaming A.perm Γ₁₂ Γ₁₂')
    (h₂₃ : PlaneWeb.IsRenaming B.perm Γ₂₃ Γ₂₃') (h₁₂₃ : PlaneWeb.IsRenaming B.perm Γ₁₂₃ Γ₁₂₃')
    {F : FoamBetween PlaneWeb.empty Γ₁} {G : FoamBetween PlaneWeb.empty Γ₂}
    {H : FoamBetween PlaneWeb.empty Γ₃} {U : FoamBetween PlaneWeb.empty Γ₁₂}
    {W : FoamBetween PlaneWeb.empty Γ₁₂₃} {V : FoamBetween PlaneWeb.empty Γ₂₃}
    (hU : IsFoamUnion F G U) (hW : IsFoamUnion (foamInto A h₁₂ U) H W)
    (hV : IsFoamUnion (foamInto A h₂ G) H V) :
    IsFoamUnion F (foamInto B h₂₃ V) (foamInto B h₁₂₃ W) := by
  obtain ⟨a, aL, aR⟩ := hU
  obtain ⟨w, wL, wR⟩ := hW
  obtain ⟨v, vL, vR⟩ := hV
  have hpt : ∀ x, planeMap B.perm (planeMap A.perm x) = x := fun x => Prod.ext (hBA x.1) rfl
  let f : Fin F.numTriangles ⊕ Fin V.numTriangles ≃ Fin W.numTriangles :=
    ((Equiv.sumCongr (Equiv.refl _) v.symm).trans (Equiv.sumAssoc _ _ _).symm).trans
      ((Equiv.sumCongr a (Equiv.refl _)).trans w)
  have f_left : ∀ y, f (.inr (v (.inl y))) = w (.inl (a (.inr y))) := fun y =>
    (congrArg (fun z => w (Equiv.sumCongr a (Equiv.refl _)
      ((Equiv.sumAssoc _ _ _).symm (Sum.inr z)))) (v.symm_apply_apply _)).trans rfl
  have f_right : ∀ y, f (.inr (v (.inr y))) = w (.inr y) := fun y =>
    (congrArg (fun z => w (Equiv.sumCongr a (Equiv.refl _)
      ((Equiv.sumAssoc _ _ _).symm (Sum.inr z)))) (v.symm_apply_apply _)).trans rfl
  refine ⟨f, fun s => ?_, fun s => ?_⟩
  · obtain ⟨hv, h, hd⟩ := wL (a (.inl s))
    obtain ⟨hv', h', hd'⟩ := aL s
    refine ⟨funext fun i => ?_, h'.trans h, ?_⟩
    · show planeMap B.perm (W.vertex (w (.inl (a (.inl s)))) i) = _
      rw [hv]
      exact (hpt _).trans (congrFun hv' i)
    · show W.decoration (W.toFoam.facet (w (.inl (a (.inl s))))) = _
      exact hd.trans ((congrArg (castDecoration h) hd').trans (castDecoration_castDecoration h' h _))
  · obtain ⟨y, rfl⟩ : ∃ y, v y = s := v.surjective s
    have key : ∀ t, f (.inr (v y)) = t →
        (fun i => planeMap B.perm (W.vertex t i)) =
            (fun i => planeMap B.perm (V.vertex (v y) i)) →
        (∃ h : V.thickness (V.toFoam.facet (v y)) = W.thickness (W.toFoam.facet t),
          W.decoration (W.toFoam.facet t) =
            castDecoration h (V.decoration (V.toFoam.facet (v y)))) →
        (foamInto B h₁₂₃ W).vertex (f (.inr (v y))) = (foamInto B h₂₃ V).vertex (v y) ∧
          ∃ h : (foamInto B h₂₃ V).thickness ((foamInto B h₂₃ V).toFoam.facet (v y)) =
              (foamInto B h₁₂₃ W).thickness ((foamInto B h₁₂₃ W).toFoam.facet (f (.inr (v y)))),
            (foamInto B h₁₂₃ W).decoration ((foamInto B h₁₂₃ W).toFoam.facet (f (.inr (v y)))) =
              castDecoration h
                ((foamInto B h₂₃ V).decoration ((foamInto B h₂₃ V).toFoam.facet (v y))) := by
      rintro t rfl hvert hdec
      exact ⟨hvert, hdec⟩
    rcases y with y | y
    · obtain ⟨hv, h, hd⟩ := wL (a (.inr y))
      obtain ⟨hv', h', hd'⟩ := aR y
      obtain ⟨hv'', h'', hd''⟩ := vL y
      refine key _ (f_left y) (funext fun i => ?_) ⟨h''.symm.trans (h'.trans h), ?_⟩
      · rw [hv, hv'']
        exact congrArg (fun x => planeMap B.perm (planeMap A.perm x)) (congrFun hv' i)
      · refine (hd.trans ((congrArg (castDecoration h) hd').trans
          (castDecoration_castDecoration h' h _))).trans ?_
        rw [hd'', castDecoration_castDecoration]
        rfl
    · obtain ⟨hv, h, hd⟩ := wR y
      obtain ⟨hv', h', hd'⟩ := vR y
      refine key _ (f_right y) (funext fun i => ?_) ⟨h'.symm.trans h, ?_⟩
      · rw [hv, hv']
      · rw [hd', castDecoration_castDecoration]
        exact hd

end KhovanovStudies.LasagnaAlgebra
