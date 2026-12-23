/-
Associativity of the product of chains of three diagrams in strips.
-/
import Canon.Lemmas.FloerLinks.Moved.MovedMap
import Canon.Lemmas.KhovanovStudies.LasagnaAlgebra.MovedUnion
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.Proofs.Product.Pictures
import Canon.Lemmas.FurtherProofs.SplitProduct.ChainProduct

/-!
# Associativity of the product of chains

Diagrams `D₁`, `D₂`, `D₃` in the three strips cut by the lines `x = 0` and `x = w` are side by side
in two ways: `D₁` and `D₂` about the first line and their union, translated, with `D₃` about it,
or `D₂` translated with `D₃` and their union, translated back, to the right of `D₁`.  If foams in
the middle strip span the state spaces of the middle diagram, which holds for all large `w`, the
two products of chains agree.

## Main results

* `KhovanovStudies.LasagnaAlgebra.eventually_isStripSpanned`: wide strips suffice.
* `KhovanovStudies.LasagnaAlgebra.chainMul_assoc`: **the products of chains agree.**
-/

open GlFoam GlFoam.Triangulation FoamCat FloerLinks Filter
open FurtherProofs.SplitProduct (Beside InHalf intoUnion isFoamUnion_intoUnion
  foamClass_isFoamUnion exists_confined_isFull)
open FurtherProofs.LasagnaAlgebra (shiftPlane shiftPlane_apply)

noncomputable section

namespace KhovanovStudies.LasagnaAlgebra

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {Γ : PlaneWeb}

/-- Classes of confined foams that satisfy a property held by those of a full system span. -/
theorem span_foamClass_of_isFull {ι ο : Type} [Fintype ι] [Fintype ο]
    {F : ι → FoamBetween PlaneWeb.empty Γ} {G : ο → FoamBetween Γ PlaneWeb.empty}
    {T : Matrix ο ι (SymPoly N ℤ)} (h : FurtherProofs.SplitProduct.IsFull N F G T)
    {P : FoamBetween PlaneWeb.empty Γ → Prop} (hP : ∀ i, P (F i)) :
    Submodule.span (SymPoly N ℤ) (StateSpace.foamClass N ℤ '' {F | P F}) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  rw [h.eq_sum x]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨F i, hP i, rfl⟩)

/-- The foams over a half plane with collars of height `1 / 12`. -/
def confinedFoams (σ : ℝ) (Γ : PlaneWeb) : Set (FoamBetween PlaneWeb.empty Γ) :=
  {F | InHalf σ F ∧ F.toFoam.HasUpperCollar Γ (1 / 12)}

/-- Their classes span when the web has an integral splitting. -/
theorem span_confinedFoams {σ : ℝ} (hσ : σ ≠ 0)
    (h : ∀ e, 0 < σ * (Γ.tail e).1 ∧ 0 < σ * (Γ.head e).1) (hs : HasIntegralSplitting N Γ) :
    Submodule.span (SymPoly N ℤ) (StateSpace.foamClass N ℤ '' confinedFoams σ Γ) = ⊤ := by
  obtain ⟨ι, ο, _, _, F, G, T, hF, -, hfull⟩ := exists_confined_isFull hσ h hs
  exact span_foamClass_of_isFull hfull hF

/-- The foams over the strip `0 < x < w` with collars of height `1 / 12`. -/
def stripFoams (w : ℝ) (Γ : PlaneWeb) : Set (FoamBetween PlaneWeb.empty Γ) :=
  {F | F ∈ confinedFoams 1 Γ ∧ ∀ v ∈ points F.vertex, v.1.1 < w}

/-- The strip is wide enough for the diagram: foams in it span all state spaces. -/
def IsStripSpanned (N : ℕ) (D : DrawnDiagram) (w : ℝ) : Prop :=
  ∀ r : D.State, Submodule.span (SymPoly N ℤ)
    (StateSpace.foamClass N ℤ '' stripFoams w (D.resolution r)) = ⊤

/-- **Wide strips are wide enough.** -/
theorem eventually_isStripSpanned (N : ℕ) {D : DrawnDiagram}
    (hD : ∀ e, 0 < (D.tail e).1) : ∀ᶠ w in atTop, IsStripSpanned N D w := by
  refine eventually_all.2 fun r => ?_
  have hh : ∀ e, 0 < (D.head e).1 := fun e => by
    obtain ⟨e', he', -⟩ := D.existsUnique_next e
    exact he' ▸ hD e'
  have hweb : ∀ e, 0 < (1 : ℝ) * ((D.resolution r).tail e).1 ∧
      0 < (1 : ℝ) * ((D.resolution r).head e).1 := fun e =>
    Beside.piece_half (σ := 1) (fun e => ⟨by linarith [hD e], by linarith [hh e]⟩) (D.pieceAt r e)
  obtain ⟨ι, ο, _, _, F, G, T, hF, -, hfull⟩ :=
    exists_confined_isFull one_ne_zero hweb (D.hasIntegralSplitting_resolution N r)
  have key : ∀ᶠ w : ℝ in atTop, ∀ i, ∀ v ∈ points (F i).vertex, v.1.1 < w :=
    eventually_all.2 fun i => (points (F i).vertex).eventually_all.2 fun v _ => eventually_gt_atTop _
  exact key.mono fun w hw => span_foamClass_of_isFull hfull fun i => ⟨hF i, hw i⟩

/-- Chains at one state with foams spanning each state space span the chains. -/
theorem span_single_foams {D : DrawnDiagram} {i : ℤ}
    (S : ∀ r : D.State, Set (FoamBetween PlaneWeb.empty (D.resolution r)))
    (hS : ∀ r : {r : D.State // D.stateDegree r = i},
      Submodule.span (SymPoly N ℤ) (StateSpace.foamClass N ℤ '' S r.1) = ⊤) :
    Submodule.span (SymPoly N ℤ) {x : D.Chain N ℤ i |
      ∃ r : {r : D.State // D.stateDegree r = i}, ∃ F ∈ S r.1,
      (Pi.single r (StateSpace.foamClass N ℤ F) : D.Chain N ℤ i) = x} = ⊤ := by
  classical
  refine eq_top_iff.2 fun x _ => ?_
  rw [← Finset.univ_sum_single x]
  refine Submodule.sum_mem _ fun r _ => ?_
  refine Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span
    (LinearMap.single (SymPoly N ℤ) (fun s : {s : D.State // D.stateDegree s = i} =>
      StateSpace N ℤ (D.resolution s.1)) r) ((hS r).symm ▸ Submodule.mem_top (x := x r)))
  rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨r, F, hF, rfl⟩

/-- Two ways of multiplying three factors agree if they agree on spanning sets. -/
theorem assoc_ext {A M₁ M₂ M₃ M₁₂ M₁₂' M₂' M₂₃ M₂₃' M M' : Type*} [CommRing A] [AddCommGroup M₁]
    [AddCommGroup M₂] [AddCommGroup M₃] [AddCommGroup M₁₂] [AddCommGroup M₁₂'] [AddCommGroup M₂']
    [AddCommGroup M₂₃] [AddCommGroup M₂₃'] [AddCommGroup M] [AddCommGroup M'] [Module A M₁]
    [Module A M₂] [Module A M₃] [Module A M₁₂] [Module A M₁₂'] [Module A M₂'] [Module A M₂₃]
    [Module A M₂₃'] [Module A M] [Module A M'] (f₀ : M₁ →ₗ[A] M₂ →ₗ[A] M₁₂)
    (f₁ : M₁₂' →ₗ[A] M₃ →ₗ[A] M) (g₁ : M₂' →ₗ[A] M₃ →ₗ[A] M₂₃)
    (g₂ : M₁ →ₗ[A] M₂₃' →ₗ[A] M') (P : M₁₂ →ₗ[A] M₁₂') (Q : M₂ →ₗ[A] M₂') (R : M →ₗ[A] M')
    (S : M₂₃ →ₗ[A] M₂₃') {s₁ : Set M₁} {s₂ : Set M₂} {s₃ : Set M₃}
    (h₁ : Submodule.span A s₁ = ⊤) (h₂ : Submodule.span A s₂ = ⊤) (h₃ : Submodule.span A s₃ = ⊤)
    (h : ∀ a ∈ s₁, ∀ b ∈ s₂, ∀ c ∈ s₃, R (f₁ (P (f₀ a b)) c) = g₂ a (S (g₁ (Q b) c)))
    (x : M₁) (y : M₂) (z : M₃) : R (f₁ (P (f₀ x y)) z) = g₂ x (S (g₁ (Q y) z)) := by
  refine LinearMap.congr_fun (LinearMap.ext_on (f := R ∘ₗ f₁ (P (f₀ x y)))
    (g := g₂ x ∘ₗ S ∘ₗ g₁ (Q y)) h₃ fun c hc => ?_) z
  refine LinearMap.congr_fun (LinearMap.ext_on (f := R ∘ₗ f₁.flip c ∘ₗ P ∘ₗ f₀ x)
    (g := g₂ x ∘ₗ S ∘ₗ g₁.flip c ∘ₗ Q) h₂ fun b hb => ?_) y
  exact LinearMap.congr_fun (LinearMap.ext_on (f := R ∘ₗ f₁.flip c ∘ₗ P ∘ₗ f₀.flip b)
    (g := g₂.flip (S (g₁ (Q b) c))) h₁ fun a ha => h a ha b hb c hc) x

/-- The isomorphism of moved chains on a chain at one state. -/
theorem chainEquiv_single (A : OrientedAffine) {D : DrawnDiagram} {i : ℤ}
    (q : {s : D.State // D.stateDegree s = i}) (x : StateSpace N ℤ (D.resolution q.1)) :
    A.chainEquiv N D i (Pi.single q x) =
      Pi.single (M := fun s : {s : (A.diagram D).State // (A.diagram D).stateDegree s = i} =>
        StateSpace N ℤ ((A.diagram D).resolution s.1))
        (A.degreeEquiv D i q) (A.stateSpaceEquiv N D q.1 x) := by
  classical
  funext s
  obtain ⟨p, rfl⟩ := (A.degreeEquiv D i).surjective s
  rw [A.chainEquiv_apply]
  by_cases h : p = q
  · subst h
    rw [Pi.single_eq_same]
    exact (Pi.single_eq_same (M := fun s : {s : (A.diagram D).State //
      (A.diagram D).stateDegree s = i} => StateSpace N ℤ ((A.diagram D).resolution s.1))
      (A.degreeEquiv D i p) _).symm
  · rw [Pi.single_eq_of_ne h, map_zero]
    exact (Pi.single_eq_of_ne (M := fun s : {s : (A.diagram D).State //
      (A.diagram D).stateDegree s = i} => StateSpace N ℤ ((A.diagram D).resolution s.1))
      ((A.degreeEquiv D i).injective.ne h) _).symm

/-- A foam union over a joint state has the product of its parts as its chain. -/
theorem single_foamClass_eq_joinSingle {D D' D'' : DrawnDiagram} (B : Beside D D' D'')
    {i i' n : ℤ} (h : i + i' = n) (r : {r : D.State // D.stateDegree r = i})
    (s : {s : D'.State // D'.stateDegree s = i'}) (t : {t : D''.State // D''.stateDegree t = n})
    {F : FoamBetween PlaneWeb.empty (D.resolution r.1)}
    {K : FoamBetween PlaneWeb.empty (D'.resolution s.1)}
    {W : FoamBetween PlaneWeb.empty (D''.resolution t.1)} (hW : IsFoamUnion F K W)
    (ht : t.1 = B.joint (r.1, s.1)) :
    (Pi.single t (StateSpace.foamClass N ℤ W) : D''.Chain N ℤ n) =
      B.joinSingle N h r s (StateSpace.foamClass N ℤ F) (StateSpace.foamClass N ℤ K) := by
  obtain ⟨t, hn⟩ := t
  subst ht
  rw [foamClass_isFoamUnion (B.webUnion r.1 s.1) (D.hasIntegralSplitting_resolution N r.1)
    (D'.hasIntegralSplitting_resolution N s.1) hW, Beside.joinSingle, LinearMap.single_apply]

variable {D₁ D₂ D₁₂ D₃ E V : DrawnDiagram} {w : ℝ} (B₀ : Beside D₁ D₂ D₁₂)
  (B₁ : Beside ((shiftPlane (-w, 0)).diagram D₁₂) D₃ E)
  (B' : Beside ((shiftPlane (-w, 0)).diagram D₂) D₃ V)
  (B₂ : Beside D₁ ((shiftPlane (w, 0)).diagram V) ((shiftPlane (w, 0)).diagram E))

/-- The two ways to three states give one joint state. -/
theorem joint_assoc (r₁ : D₁.State) (r₂ : D₂.State) (r₃ : D₃.State) :
    (shiftPlane (w, 0)).stateEquiv E
        (B₁.joint ((shiftPlane (-w, 0)).stateEquiv D₁₂ (B₀.joint (r₁, r₂)), r₃)) =
      B₂.joint (r₁, (shiftPlane (w, 0)).stateEquiv V
        (B'.joint ((shiftPlane (-w, 0)).stateEquiv D₂ r₂, r₃))) := by
  funext c
  refine Fin.ext ?_
  have hn : D₁₂.numCrossings = D₁.numCrossings + D₂.numCrossings := by
    simpa using (Fintype.card_congr B₀.cross).symm
  obtain ⟨x, rfl⟩ := B₁.cross.surjective c
  refine (B₁.joint_val _ _ x).trans ?_
  rcases x with x | e
  · obtain ⟨y, rfl⟩ := B₀.cross.surjective x
    show (B₀.joint (r₁, r₂) (B₀.cross y) : ℕ) = _
    rw [B₀.joint_val]
    rcases y with a | b
    · have hc : B₁.cross (.inl (B₀.cross (.inl a))) = B₂.cross (.inl a) := Fin.ext (by
        rw [B₁.cross_val, B₂.cross_val]; exact B₀.cross_val (.inl a))
      rw [hc]
      exact (B₂.joint_val r₁ _ (.inl a)).symm
    · have hc : B₁.cross (.inl (B₀.cross (.inr b))) = B₂.cross (.inr (B'.cross (.inl b))) :=
        Fin.ext (by
          rw [B₁.cross_val, B₂.cross_val]
          exact (B₀.cross_val (.inr b)).trans
            (congrArg (D₁.numCrossings + ·) (B'.cross_val (.inl b)).symm))
      rw [hc]
      refine ((B₂.joint_val r₁ _ (.inr (B'.cross (.inl b)))).trans ?_).symm
      exact B'.joint_val ((shiftPlane (-w, 0)).stateEquiv D₂ r₂) r₃ (.inl b)
  · have hc : B₁.cross (.inr e) = B₂.cross (.inr (B'.cross (.inr e))) := Fin.ext (by
      rw [B₁.cross_val, B₂.cross_val]
      show D₁₂.numCrossings + (e : ℕ) = D₁.numCrossings + (B'.cross (.inr e) : ℕ)
      rw [B'.cross_val]
      show _ = D₁.numCrossings + (D₂.numCrossings + (e : ℕ))
      omega)
    rw [hc]
    refine ((B₂.joint_val r₁ _ (.inr (B'.cross (.inr e)))).trans ?_).symm
    exact B'.joint_val ((shiftPlane (-w, 0)).stateEquiv D₂ r₂) r₃ (.inr e)

/-- The two shifts cancel. -/
theorem shiftPlane_cancel (w : ℝ) (x : ℝ × ℝ) :
    (shiftPlane (w, 0)).map ((shiftPlane (-w, 0)).map x) = x := by
  rw [shiftPlane_apply, shiftPlane_apply, ← add_assoc]
  simp

variable {i₁ i₂ i₃ i₁₂ i₂₃ n : ℤ} (h₁₂ : i₁ + i₂ = i₁₂) (h₁ : i₁₂ + i₃ = n) (h₂₃ : i₂ + i₃ = i₂₃)
  (h₂ : i₁ + i₂₃ = n) (hw : 0 ≤ w)

include hw in
/-- The two products on classes of foams in the three strips. -/
theorem chainMul_assoc_foams (r₁ : {r : D₁.State // D₁.stateDegree r = i₁})
    (r₂ : {r : D₂.State // D₂.stateDegree r = i₂}) (r₃ : {r : D₃.State // D₃.stateDegree r = i₃})
    {F : FoamBetween PlaneWeb.empty (D₁.resolution r₁.1)}
    (hF : F ∈ confinedFoams (-1) (D₁.resolution r₁.1))
    {G : FoamBetween PlaneWeb.empty (D₂.resolution r₂.1)}
    (hG : G ∈ stripFoams w (D₂.resolution r₂.1))
    {H : FoamBetween PlaneWeb.empty (D₃.resolution r₃.1)}
    (hH : H ∈ confinedFoams 1 (D₃.resolution r₃.1)) :
    (shiftPlane (w, 0)).chainEquiv N E n (B₁.chainMul N h₁
        ((shiftPlane (-w, 0)).chainEquiv N D₁₂ i₁₂ (B₀.chainMul N h₁₂
          (Pi.single r₁ (StateSpace.foamClass N ℤ F)) (Pi.single r₂ (StateSpace.foamClass N ℤ G))))
        (Pi.single r₃ (StateSpace.foamClass N ℤ H))) =
      B₂.chainMul N h₂ (Pi.single r₁ (StateSpace.foamClass N ℤ F))
        ((shiftPlane (w, 0)).chainEquiv N V i₂₃ (B'.chainMul N h₂₃
          ((shiftPlane (-w, 0)).chainEquiv N D₂ i₂ (Pi.single r₂ (StateSpace.foamClass N ℤ G)))
          (Pi.single r₃ (StateSpace.foamClass N ℤ H)))) := by
  classical
  let A : OrientedAffine := shiftPlane (-w, 0)
  let A' : OrientedAffine := shiftPlane (w, 0)
  obtain ⟨hFh, hFc⟩ := hF
  obtain ⟨⟨hGh, hGc⟩, hGw⟩ := hG
  obtain ⟨hHh, hHc⟩ := hH
  have hε : (1 / 12 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  let U := intoUnion (B₀.webUnion r₁.1 r₂.1) F G hFh hGh ⟨1 / 12, hε, hFc, hGc⟩
  have hU : IsFoamUnion F G U := isFoamUnion_intoUnion _ hFh hGh _
  have hUw : ∀ v ∈ points U.vertex, v.1.1 < w := by
    intro v hv
    rcases (FurtherProofs.SplitProduct.intoUnionParts (B₀.webUnion r₁.1 r₂.1) hFh hGh
      ⟨1 / 12, hε, hFc, hGc⟩).mem_points hv with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exact lt_of_lt_of_le (show u.1.1 < 0 by linarith [hFh u hu]) hw
    · exact hGw u hu
  have hA₁ : InHalf (-1) (foamInto A (A.isRenaming_resolution D₁₂ _) U) := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := points_foamInto A _ U hv
    show 0 < (-1 : ℝ) * (-w + u.1.1)
    linarith [hUw u hu]
  have hA₂ : InHalf (-1) (foamInto A (A.isRenaming_resolution D₂ r₂.1) G) := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := points_foamInto A _ G hv
    show 0 < (-1 : ℝ) * (-w + u.1.1)
    linarith [hGw u hu]
  have hUc : U.toFoam.HasUpperCollar _ (1 / 12) :=
    hasUpperCollar_intoUnion (B₀.webUnion r₁.1 r₂.1) hFh hGh hε hFc hGc
  let q₁₂ : {r : D₁₂.State // D₁₂.stateDegree r = i₁₂} :=
    ⟨B₀.joint (r₁.1, r₂.1), by rw [B₀.stateDegree_joint, r₁.2, r₂.2, h₁₂]⟩
  let V₂ := intoUnion (B'.webUnion (A.stateEquiv D₂ r₂.1) r₃.1) _ H hA₂ hHh
    ⟨1 / 12, hε, hasUpperCollar_foam A _ hGc, hHc⟩
  let W := intoUnion (B₁.webUnion (A.stateEquiv D₁₂ q₁₂.1) r₃.1) _ H hA₁ hHh
    ⟨1 / 12, hε, hasUpperCollar_foam A _ hUc, hHc⟩
  have hV₂ : IsFoamUnion _ H V₂ := isFoamUnion_intoUnion _ hA₂ hHh _
  have hW : IsFoamUnion _ H W := isFoamUnion_intoUnion _ hA₁ hHh _
  have e₀ : B₀.chainMul N h₁₂ (Pi.single r₁ (StateSpace.foamClass N ℤ F))
      (Pi.single r₂ (StateSpace.foamClass N ℤ G)) = Pi.single q₁₂ (StateSpace.foamClass N ℤ U) := by
    rw [B₀.chainMul_single, single_foamClass_eq_joinSingle B₀ h₁₂ r₁ r₂ q₁₂ hU rfl]
  let t₁ : {r : E.State // E.stateDegree r = n} :=
    ⟨B₁.joint (A.stateEquiv D₁₂ q₁₂.1, r₃.1), by
      rw [B₁.stateDegree_joint, A.stateDegree_stateEquiv, q₁₂.2, r₃.2, h₁]⟩
  let t' : {r : V.State // V.stateDegree r = i₂₃} :=
    ⟨B'.joint (A.stateEquiv D₂ r₂.1, r₃.1), by
      rw [B'.stateDegree_joint, A.stateDegree_stateEquiv, r₂.2, r₃.2, h₂₃]⟩
  have e₁ : B₁.chainMul N h₁ (A.chainEquiv N D₁₂ i₁₂ (Pi.single q₁₂ (StateSpace.foamClass N ℤ U)))
      (Pi.single r₃ (StateSpace.foamClass N ℤ H)) = Pi.single t₁ (StateSpace.foamClass N ℤ W) := by
    rw [chainEquiv_single, stateSpaceEquiv_foamClass]
    exact (B₁.chainMul_single h₁ (A.degreeEquiv D₁₂ i₁₂ q₁₂) r₃ _ _).trans
      (single_foamClass_eq_joinSingle B₁ h₁ (A.degreeEquiv D₁₂ i₁₂ q₁₂) r₃ t₁ hW rfl).symm
  have e' : B'.chainMul N h₂₃ (A.chainEquiv N D₂ i₂ (Pi.single r₂ (StateSpace.foamClass N ℤ G)))
      (Pi.single r₃ (StateSpace.foamClass N ℤ H)) = Pi.single t' (StateSpace.foamClass N ℤ V₂) := by
    rw [chainEquiv_single, stateSpaceEquiv_foamClass]
    exact (B'.chainMul_single h₂₃ (A.degreeEquiv D₂ i₂ r₂) r₃ _ _).trans
      (single_foamClass_eq_joinSingle B' h₂₃ (A.degreeEquiv D₂ i₂ r₂) r₃ t' hV₂ rfl).symm
  rw [e₀, e₁, e', chainEquiv_single, chainEquiv_single, stateSpaceEquiv_foamClass,
    stateSpaceEquiv_foamClass]
  exact (single_foamClass_eq_joinSingle B₂ h₂ r₁ (A'.degreeEquiv V i₂₃ t') (A'.degreeEquiv E n t₁)
    (isFoamUnion_foam_assoc (shiftPlane_cancel w) _ _ _ _ hU hW hV₂)
    (joint_assoc B₀ B₁ B' B₂ r₁.1 r₂.1 r₃.1)).trans
    (B₂.chainMul_single h₂ r₁ (A'.degreeEquiv V i₂₃ t') _ _).symm

include hw in
/-- **The products of chains of three diagrams in strips agree.** -/
theorem chainMul_assoc (hs : IsStripSpanned N D₂ w) (x : D₁.Chain N ℤ i₁) (y : D₂.Chain N ℤ i₂)
    (z : D₃.Chain N ℤ i₃) :
    (shiftPlane (w, 0)).chainEquiv N E n (B₁.chainMul N h₁
        ((shiftPlane (-w, 0)).chainEquiv N D₁₂ i₁₂ (B₀.chainMul N h₁₂ x y)) z) =
      B₂.chainMul N h₂ x ((shiftPlane (w, 0)).chainEquiv N V i₂₃
        (B'.chainMul N h₂₃ ((shiftPlane (-w, 0)).chainEquiv N D₂ i₂ y) z)) := by
  refine assoc_ext (B₀.chainMul N h₁₂) (B₁.chainMul N h₁) (B'.chainMul N h₂₃) (B₂.chainMul N h₂)
    ((shiftPlane (-w, 0)).chainEquiv N D₁₂ i₁₂).toLinearMap
    ((shiftPlane (-w, 0)).chainEquiv N D₂ i₂).toLinearMap
    ((shiftPlane (w, 0)).chainEquiv N E n).toLinearMap
    ((shiftPlane (w, 0)).chainEquiv N V i₂₃).toLinearMap
    (span_single_foams (fun r => confinedFoams (-1) (D₁.resolution r)) fun r => span_confinedFoams
      (by norm_num) (B₀.webUnion r.1 default).neg_left (D₁.hasIntegralSplitting_resolution N r.1))
    (span_single_foams (fun r => stripFoams w (D₂.resolution r)) fun r => hs r.1)
    (span_single_foams (fun r => confinedFoams 1 (D₃.resolution r)) fun r => span_confinedFoams
      one_ne_zero (B'.webUnion ((shiftPlane (-w, 0)).stateEquiv D₂ default) r.1).pos_right
      (D₃.hasIntegralSplitting_resolution N r.1)) ?_ x y z
  rintro _ ⟨r₁, F, hF, rfl⟩ _ ⟨r₂, G, hG, rfl⟩ _ ⟨r₃, H, hH, rfl⟩
  exact chainMul_assoc_foams B₀ B₁ B' B₂ h₁₂ h₁ h₂₃ h₂ hw r₁ r₂ r₃ hF hG hH

end KhovanovStudies.LasagnaAlgebra
