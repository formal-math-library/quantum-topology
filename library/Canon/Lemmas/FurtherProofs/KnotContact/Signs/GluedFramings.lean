/-
Framings of a problem with operators glued in, on the sections where their equations hold.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FilledFramed
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FramedStars
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FramingComparison
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.LocalSections

/-!
# Framings of glued problems

Vectors and forms that frame a linear problem also frame the problem with operators glued in at its
punctures, at small scales, on the sections for which the equations of these operators hold.

## Main definitions

* `KnotContact.DiscProblem.gluedSections`: these sections.
* `KnotContact.DiscProblem.Frames`, `KnotContact.DiscProblem.FramesGlued`: framings of a problem and
  of the glued problem.

## Main results

* `KnotContact.DiscProblem.exists_framesGlued`: framings of a problem frame the glued problems.
-/

open Set Filter Topology SingularInstanton

noncomputable section

namespace KnotContact

/-- The equations of an operator with one end are admitted forms. -/
theorem EndOperator.IsCap.form_mem {C : EndOperator} {r : Vec} (h : C.IsCap r) (l : Fin C.index) :
    C.forms l ∈ discForms (Fin.elim0 : Fin 0 → ℝ) :=
  h.isFramed.2.2.2.2.1 l

namespace DiscProblem

variable {P : DiscProblem} {k : ℤ} {top : EndOperator} {C : Fin P.arity → EndOperator}
  {r : Fin P.arity → Vec}

/-- The sections of the problem with the operators `C i` glued in for which their equations hold. -/
def gluedSections (P : DiscProblem) (top : EndOperator) {C : Fin P.arity → EndOperator}
    {r : Fin P.arity → Vec} (hC : ∀ i, (C i).IsCap (r i)) (ε : ℝ) : Submodule ℝ (ℂ → Vec) where
  carrier := {u | u ∈ discSectionSpace (Fin.elim0 : Fin 0 → ℝ) (P.cappedFrame top C ε) P.radial ∧
    ∀ i l, (C i).forms l (fun ζ => u (insertedPoint (P.puncture i) ε ζ)) = 0}
  zero_mem' := ⟨zero_mem _, fun i l => (isLinearMap_discForm ((hC i).form_mem l)).map_zero⟩
  add_mem' hu hv := ⟨add_mem hu.1 hv.1, fun i l =>
    ((isLinearMap_discForm ((hC i).form_mem l)).map_add _ _).trans (by rw [hu.2, hv.2, add_zero])⟩
  smul_mem' c _ hu := ⟨Submodule.smul_mem _ c hu.1, fun i l =>
    ((isLinearMap_discForm ((hC i).form_mem l)).map_smul c _).trans (by rw [hu.2, smul_zero])⟩

/-- The vectors `ψ` and the equations `Q` frame the operator of the problem. -/
def Frames (P : DiscProblem) {m n : ℕ} (ψ : Fin m → ℂ → Vec) (Q : (ℂ → Vec) → Fin n → ℝ) : Prop :=
  Border.IsFraming (⟨m, n, ψ, Q, 0⟩ : Border (ℂ → Vec) (ℂ → Vec)) P.operator P.sections
    (discTargets P.puncture) (discForms P.puncture)

/-- The vectors `ψ` and the equations `Q` frame the operator of the problem with the operators `C i`
glued in, on the sections for which the equations of these hold. -/
def FramesGlued (P : DiscProblem) (top : EndOperator) {C : Fin P.arity → EndOperator}
    {r : Fin P.arity → Vec} (hC : ∀ i, (C i).IsCap (r i)) (ε : ℝ) {m n : ℕ} (ψ : Fin m → ℂ → Vec)
    (Q : (ℂ → Vec) → Fin n → ℝ) : Prop :=
  Border.IsFraming (⟨m, n, ψ, Q, 0⟩ : Border (ℂ → Vec) (ℂ → Vec))
    (dbarOperator (Fin.elim0 : Fin 0 → ℝ) (P.cappedPotential top C ε)) (P.gluedSections top hC ε)
    (discTargets (Fin.elim0 : Fin 0 → ℝ)) (discForms (Fin.elim0 : Fin 0 → ℝ))

/-- Local sections are such sections at small scales, and have the same images. -/
theorem eventually_mem_gluedSections (hC : ∀ i, (C i).IsCap (r i))
    (hx : Function.Injective P.puncture) {f : ℂ → Vec} (hf : f ∈ P.sections)
    (h : f ∈ localMaps P.puncture) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ∈ P.gluedSections top hC ε ∧
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) (P.cappedPotential top C ε) f = P.operator f := by
  filter_upwards [eventually_mem_discSections hx hf h P.radial, eventually_all.2 fun i =>
    eventually_all.2 fun l => eventually_form_eq_zero h i ((hC i).form_mem l)]
    with ε h1 h2
  exact ⟨⟨h1.1, h2⟩, h1.2⟩

/-- The unknowns and equations of a problem with operators glued in are those of the problem,
followed by the equations of the operators. -/
theorem exists_border_eq (top : EndOperator) (hC : ∀ i, (C i).IsCap (r i)) (ε : ℝ) :
    ∃ c : Border (ℂ → Vec) (ℂ → Vec), c.m = 0 ∧
      (∀ u, u ∈ P.gluedSections top hC ε ↔ u ∈ discSectionSpace (Fin.elim0 : Fin 0 → ℝ)
        (P.cappedFrame top C ε) P.radial ∧ c.Q u = 0) ∧
      ∀ {m n : ℕ} (ψ : Fin m → ℂ → Vec) (Q : Fin n → (ℂ → Vec) → ℝ),
        ({ P with unknowns := m, image := ψ }.filled top Q (fun i => (C i).toProblem) ε).border =
          Border.append ⟨m, n, ψ, fun ξ i => Q i ξ, 0⟩ c := by
  let E : Fin P.arity → EndProblem := fun i => (C i).toProblem
  let A : (Σ i, Fin (E i).unknowns) → ℂ → Vec := fun x z =>
    (ε ^ 2)⁻¹ • (E x.1).image x.2 (insertedCoord (P.puncture x.1) ε z)
  let F : (Σ i, Fin (E i).equations) → (ℂ → Vec) → ℝ := fun x ξ =>
    (E x.1).form x.2 fun ζ => ξ (insertedPoint (P.puncture x.1) ε ζ)
  have h0 : ∑ i, (E i).unknowns = 0 := Finset.sum_eq_zero fun _ _ => rfl
  refine ⟨⟨∑ i, (E i).unknowns, ∑ i, (E i).equations, fun j => A (finSigmaFinEquiv.symm j),
    fun ξ j => F (finSigmaFinEquiv.symm j) ξ, 0⟩, h0,
    fun u => and_congr_right fun _ => ?_, fun {m n} ψ Q => ?_⟩
  · refine ⟨fun h => funext fun j => h _ _, fun h i l => ?_⟩
    have h1 : F (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, l⟩)) u = 0 := congrFun h _
    rwa [Equiv.symm_apply_apply] at h1
  · have happ {n' : ℕ} (F : Fin n' → (ℂ → Vec) → ℝ) (ξ : ℂ → Vec) (i : Fin (n + n')) :
        Fin.append Q F i ξ = Fin.append (fun i => Q i ξ) (fun j => F j ξ) i := by
      induction i using Fin.addCases <;> simp
    rw [append_eq]
    exact congrArg (fun q => (⟨m + ∑ i, (E i).unknowns, n + ∑ i, (E i).equations,
      Fin.append ψ fun j => A (finSigmaFinEquiv.symm j), q, 0⟩ : Border (ℂ → Vec) (ℂ → Vec)))
      (funext₂ fun ξ i => happ (fun j => F (finSigmaFinEquiv.symm j)) ξ i)

/-- The index with other unknowns. -/
theorem HasIndex.exists_of_image (hP : P.HasIndex k) {m : ℕ} {ψ : Fin m → ℂ → Vec}
    (hψ : ∀ j, ψ j ∈ discTargets P.puncture) :
    ∃ k', ({ P with unknowns := m, image := ψ } : DiscProblem).HasIndex k' := by
  obtain ⟨h, -, Φ, T, n, hΦ, hT, -⟩ := hP
  exact ⟨_, h, hψ, Φ, T, n, ⟨hΦ.1, hΦ.2, hΦ.3, hΦ.4, hΦ.5, hΦ.6, hΦ.7, hΦ.8, hΦ.9, hΦ.10⟩, hT, rfl⟩

/-- Framed problems stay framed when operators are glued in at small scales, also with other vectors
near the given ones. -/
theorem exists_isFramed_glued (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C) {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ}
    (hQ : P.IsFramedBy Q) :
    ∃ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ψ : Fin P.unknowns → ℂ → Vec,
      (∀ j, ψ j ∈ discTargets P.puncture) → (∀ j z, ‖ψ j z - P.image j z‖ ≤ η) →
        (∀ j z, P.image j =ᶠ[𝓝 z] 0 → ψ j z = 0) →
          ({ P with image := ψ }.filled top Q (fun i => (C i).toProblem) ε).IsFramed P.radial := by
  obtain ⟨X, hX⟩ := P.exists_isMarkedBy
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_isFramed_of_isStar hP htop hends hQ hX
  choose δ₂ hδ₂ h₂ using fun i => (hC i).exists_isFramed_iff
  obtain ⟨δ, hδ, hδ'⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hδ₁)
    (eventually_all.2 fun i => Ioo_mem_nhdsGT (hδ₂ i))).exists
  have hZ (i) : (C i).toProblem.IsComparable (C i) (r i) := (hC i).isFramed.isComparable
  choose N A M hpiece using fun i => (h₂ i δ (hδ' i) _ (hZ i).isOver (hZ i).isFramed.1
    (hZ i).image_far (hC i).form_mem).1 (hZ i).isFramed
  obtain ⟨N', hN⟩ := Finite.exists_le N
  obtain ⟨A', hA⟩ := Finite.exists_le A
  obtain ⟨M', hM⟩ := Finite.exists_le M
  obtain ⟨Λ, η, hη, h₃⟩ := h₁ δ hδ N' A' M'
  obtain ⟨ε₀, hε₀, h₄⟩ := exists_isStar_filled hP hends htop.isFramed (fun i => (hC i).isFramed) hX
    Q 0 Λ hη
  refine ⟨η, hη, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε ψ hψ hψη hψ0
  obtain ⟨hover, -, eU, eQ, hstar⟩ := h₄ ε hε (fun i => (C i).toProblem) fun i =>
    ⟨(hZ i).isOver, fun j => j.elim0, fun _ _ => rfl, fun _ _ _ => rfl⟩
  obtain rfl := eq_blockOrder _ _ eU
  let P' : DiscProblem := { P with image := ψ }
  let E : EndProblem := P'.filled top Q (fun i => (C i).toProblem) ε
  have hleft (j) : E.image (Fin.castAdd _ j) = ψ j := filled_image_left (P := P') _ ε j
  refine h₃ _ P.puncture (fun _ => ε ^ 2) (fun _ => ε * √ε) E (blockOrder _ _) eQ
    (fun i => ⟨(hZ i).isOver, (hpiece i).mono (hN i) (hA i) (hM i)⟩)
    ⟨hover.1, hover.2, hover.3, hover.4⟩ (fun j => ?_)
    ⟨hstar.lam_pos, hstar.inner, hstar.outer, hstar.isClose, hstar.frame_eq, hstar.potential_eq,
      fun j z => (congrArg (fun w => ‖w - P.image j z‖) (congrFun (hleft j) z)).trans_le (hψη j z),
      fun j z hz => (congrFun (hleft j) z).trans (hψ0 j z hz),
      fun i l => l.elim0, hstar.form_eq, hstar.form_eq_piece⟩
  change Fin (P.unknowns + ∑ i, ((C i).toProblem).unknowns) at j
  induction j using Fin.addCases with
  | left j =>
    obtain ⟨c, hc, h0⟩ := hends.image_eq_zero
    rw [hleft]
    exact mem_discTargets_of_mem_localMaps (hψ j)
      (mem_localMaps_of_eventuallyEq (mem_localMaps_of_forall hc (h0 j)) (hψ0 j))
  | right j => exact (finSigmaFinEquiv.symm j).2.elim0

/-- **Framings of glued problems**, also with other vectors near the given ones. -/
theorem exists_framesGlued (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C) {m n : ℕ} {ψ : Fin m → ℂ → Vec}
    {Q : (ℂ → Vec) → Fin n → ℝ} (hψ : ∀ j, ψ j ∈ localMaps P.puncture) (h : P.Frames ψ Q) :
    ∃ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ψ' : Fin m → ℂ → Vec,
      (∀ j, ψ' j ∈ discTargets P.puncture) → (∀ j z, ‖ψ' j z - ψ j z‖ ≤ η) →
        (∀ j z, ψ j =ᶠ[𝓝 z] 0 → ψ' j z = 0) → P.FramesGlued top hC ε ψ' Q := by
  let P₁ : DiscProblem := { P with unknowns := m, image := ψ }
  obtain ⟨k', hP₁⟩ := hP.exists_of_image h.1
  have hends₁ : P₁.HasEnds top C := ⟨hends.1, hends.2, hends.3, hends.4, by
    obtain ⟨η, h0, h1⟩ := ((eventually_all.2 fun j => eventually_of_mem_localMaps (hψ j)).and
      self_mem_nhdsWithin).exists
    exact ⟨η, h1, h0⟩⟩
  obtain ⟨η, hη, H⟩ := exists_isFramed_glued (Q := fun i ξ => Q ξ i) hP₁ htop hC hends₁ h
  refine ⟨η, hη, ?_⟩
  filter_upwards [H] with ε hε ψ' hψ' hη' h0
  obtain ⟨c, hc, hK, hb⟩ := exists_border_eq top hC ε
  refine isFraming_of_append (T0 := discTargetSpace _) hc hK (Eq.subst (motive := fun b =>
    Border.IsFraming b (dbarOperator (Fin.elim0 : Fin 0 → ℝ) (P.cappedPotential top C ε))
      (discSectionSpace (Fin.elim0 : Fin 0 → ℝ) (P.cappedFrame top C ε) P.radial)
      (discTargetSpace (Fin.elim0 : Fin 0 → ℝ)) (discForms (Fin.elim0 : Fin 0 → ℝ)))
    (hb ψ' fun i ξ => Q ξ i) (hε ψ' hψ' hη' h0))

/-- Framings of a problem frame the glued problems. -/
theorem eventually_framesGlued (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C) {m n : ℕ} {ψ : Fin m → ℂ → Vec}
    {Q : (ℂ → Vec) → Fin n → ℝ} (hψ : ∀ j, ψ j ∈ localMaps P.puncture) (h : P.Frames ψ Q) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), P.FramesGlued top hC ε ψ Q := by
  obtain ⟨η, hη, H⟩ := exists_framesGlued hP htop hC hends hψ h
  exact H.mono fun ε hε => hε ψ h.1 (fun j z => by simpa using hη.le) fun j z hz => hz.eq_of_nhds

end DiscProblem

end KnotContact

end
