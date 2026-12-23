/-
Bending the legs of a composite.
-/
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.ZigZag

/-!
# Bending the legs of a composite

Let `Z` be the composite of `X`, from `G` to `H`, and `Y`, from `H` to `K`.  The product of `X` and
the cotangent bundle of `K`, composed with `Y` with both groups at the source, is `Z` with both
groups at the source.  The same holds at the target.

## Main results

* `FurtherTheorems.MooreTachikawa.Correspondence.IsComposite.toSource`,
  `FurtherTheorems.MooreTachikawa.Correspondence.IsComposite.toTarget`: the two sides.
-/

noncomputable section

open TensorProduct HopfAlgebra WithConv

namespace FurtherTheorems.MooreTachikawa.Correspondence

variable {G₀ G₁ G₂ G₃ : ComplexAlgebraicGroup}

/-- The points of the two middle groups of a chain of three correspondences. -/
def linkPoints (g : WithConv G₁.Point × WithConv G₂.Point) :
    ((WithConv G₀.Point × WithConv G₁.Point) × (WithConv G₁.Point × WithConv G₂.Point)) ×
      (WithConv G₂.Point × WithConv G₃.Point) :=
  (((1, g.1), g), (g.2, 1))

/-- The Lie algebras of the two middle groups of a chain of three correspondences. -/
def linkLie (η : G₁.LieAlg × G₂.LieAlg) :
    ((G₀.LieAlg × G₁.LieAlg) × (G₁.LieAlg × G₂.LieAlg)) × (G₂.LieAlg × G₃.LieAlg) :=
  (((0, η.1), η), (η.2, 0))

/-- A composite of three correspondences is the reduction of their product by the two middle
groups. -/
theorem IsComposite.isReduction_tensor {X₁ : Correspondence G₀ G₁} {X₂ : Correspondence G₁ G₂}
    {X₃ : Correspondence G₂ G₃} {U : Correspondence G₀ G₂} {P : Correspondence G₀ G₃}
    (h₁ : IsReductive ℂ G₁.functions) (h₂ : IsReductive ℂ G₂.functions)
    (hU : X₁.IsComposite X₂ U) (hP : U.IsComposite X₃ P) :
    ((X₁.toMoment.tensor X₂.toMoment).tensor X₃.toMoment).IsReduction (Set.range linkPoints)
      (Set.range linkLie) P.toMoment (fun s ↦ (((s.1, 1), 1), (1, s.2)))
        fun r ↦ (((r.1, 0), 0), (0, r.2)) := by
  rw [isComposite_iff] at hU hP
  have h := (hU.tensor X₃.toMoment).trans hP
    (((X₁.isHamiltonian_target.tensor X₂.isHamiltonian_source).tensor
      MomentAlgebra.isHamiltonian_one).hasAverage h₁ (by rw [middlePoints, ← Set.range_comp]; rfl))
    (((MomentAlgebra.isHamiltonian_one.tensor X₂.isHamiltonian_target).tensor
      X₃.isHamiltonian_source).hasAverage h₂ (by rw [middlePoints, ← Set.range_comp]; rfl)) ?_ ?_ ?_
  · refine h.transport AlgEquiv.refl (fun x ↦ ?_) (fun x ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) fun _ ↦ rfl
    · rw [MomentAlgebra.mem_fixed, MomentAlgebra.mem_fixed]
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro hx _ ⟨g, rfl⟩
        rw [show (linkPoints g : ((WithConv G₀.Point × _) × _) × (_ × WithConv G₃.Point)) =
          linkPoints (g.1, 1) * linkPoints (1, g.2) by simp [linkPoints], map_mul, AlgHom.mul_apply]
        exact (congrArg _ (hx _ (.inr ⟨_, ⟨g.2, rfl⟩, rfl⟩))).trans
          (hx _ (.inl ⟨_, ⟨g.1, rfl⟩, rfl⟩))
      · rintro _ (⟨_, ⟨g, rfl⟩, rfl⟩ | ⟨_, ⟨g, rfl⟩, rfl⟩)
        exacts [hx _ ⟨(g, 1), rfl⟩, hx _ ⟨(1, g), rfl⟩]
    · refine iff_of_eq (congrArg (x ∈ ·) (le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)))
      · rintro _ ⟨_, ⟨_, ⟨η, rfl⟩, rfl⟩ | ⟨_, ⟨η, rfl⟩, rfl⟩, rfl⟩
        exacts [Ideal.subset_span ⟨_, ⟨(η, 0), rfl⟩, rfl⟩,
          Ideal.subset_span ⟨_, ⟨(0, η), rfl⟩, rfl⟩]
      · rintro _ ⟨_, ⟨η, rfl⟩, rfl⟩
        rw [show (linkLie η : ((G₀.LieAlg × _) × _) × (_ × G₃.LieAlg)) =
          linkLie (η.1, 0) + linkLie (0, η.2) by simp [linkLie], map_add]
        exact add_mem (Ideal.subset_span ⟨_, .inl ⟨_, ⟨η.1, rfl⟩, rfl⟩, rfl⟩)
          (Ideal.subset_span ⟨_, .inr ⟨_, ⟨η.2, rfl⟩, rfl⟩, rfl⟩)
  all_goals first
    | rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩ _ ⟨_, ⟨η, rfl⟩, rfl⟩
      exact ⟨_, ⟨PointDerivation.adjoint h.ofConv η, rfl⟩, by simp⟩
    | rintro _ ⟨k, rfl⟩ s
      simp [Commute, SemiconjBy]

/-- Two correspondences that together consist of a chain of three compose to its composite. -/
theorem IsComposite.of_isRelabelling {X₁ : Correspondence G₀ G₁} {X₂ : Correspondence G₁ G₂}
    {X₃ : Correspondence G₂ G₃} {U : Correspondence G₀ G₂} {P : Correspondence G₀ G₃}
    (h₁ : IsReductive ℂ G₁.functions) (h₂ : IsReductive ℂ G₂.functions)
    (hU : X₁.IsComposite X₂ U) (hP : U.IsComposite X₃ P) {L N : ComplexAlgebraicGroup}
    {A : Correspondence L (prodGroup G₁ G₂)}
    {B : Correspondence (prodGroup G₁ G₂) N} {Z : Correspondence L N} {F Γ}
    (h : ((X₁.toMoment.tensor X₂.toMoment).tensor X₃.toMoment).IsRelabelling
      (A.toMoment.tensor B.toMoment) F Γ) {F' Γ'} (h' : P.toMoment.IsRelabelling Z.toMoment F' Γ')
    (hFp : ∀ m, F ((1, m), (m, 1)) =
      linkPoints (toConv (pointFst m.ofConv), toConv (pointSnd m.ofConv)))
    (hΓq : ∀ η, Γ ((0, η), (η, 0)) =
      linkLie (PointDerivation.map (fst G₁ G₂) η, PointDerivation.map (snd G₁ G₂) η))
    (hF : ∀ s, F ((s.1, 1), (1, s.2)) = ((((F' s).1, 1), 1), (1, (F' s).2)))
    (hΓ : ∀ r, Γ ((r.1, 0), (0, r.2)) = ((((Γ' r).1, 0), 0), (0, (Γ' r).2))) :
    A.IsComposite B Z := by
  refine isComposite_iff.2 (h.isReduction_iff.1 ?_)
  convert (hU.isReduction_tensor h₁ h₂ hP).relabel h' using 1
  · rw [middlePoints, ← Set.range_comp, ← surjective_points.range_comp]
    exact congrArg Set.range (funext hFp)
  · rw [middleLie, ← Set.range_comp, ← surjective_lie.range_comp]
    exact congrArg Set.range (funext hΓq)
  · exact funext hF
  · exact funext hΓ

variable {G H K : ComplexAlgebraicGroup} {X : Correspondence G H} {Y : Correspondence H K}
  {Z : Correspondence G K}

/-- A composite with both groups at the source comes from its second factor read in this way. -/
theorem IsComposite.toSource (h : X.IsComposite Y Z) {C : Correspondence K K} (hC : C.IsCotangent)
    (hH : IsReductive ℂ H.functions) (hK : IsReductive ℂ K.functions) :
    (X.prod C).IsComposite Y.toSource Z.toSource := by
  let T := C.toMoment
  refine h.of_isRelabelling hH hK (hC.isComposite_right Z)
    ((((MomentAlgebra.tensor_assoc X.toMoment Y.toMoment T).trans
      (X.toMoment.isomorphic_refl.tensor (MomentAlgebra.tensor_comm Y.toMoment T))).trans
        (MomentAlgebra.tensor_assoc_symm X.toMoment T Y.toMoment)).trans
          (((X.toMoment.isomorphic_refl.tensor hC.isRelabelling_swap).trans
            (prod_toMoment X C)).tensor Y.toSource_toMoment)) Z.toSource_toMoment
    (fun m ↦ ?_) (fun η ↦ ?_) (fun s ↦ ?_) fun r ↦ ?_
  all_goals simp [linkPoints, linkLie, prodPoints, prodLie]

/-- A composite with both groups at the target comes from its first factor read in this way. -/
theorem IsComposite.toTarget (h : X.IsComposite Y Z) {C : Correspondence G G} (hC : C.IsCotangent)
    (hG : IsReductive ℂ G.functions) (hH : IsReductive ℂ H.functions) :
    X.toTarget.IsComposite (C.prod Y) Z.toTarget := by
  let T := C.toMoment
  refine (hC.isComposite_left X).of_isRelabelling hG hH h
    (((MomentAlgebra.tensor_assoc T X.toMoment Y.toMoment).trans
      (MomentAlgebra.tensor_left_comm T X.toMoment Y.toMoment)).trans
        (X.toTarget_toMoment.tensor ((hC.isRelabelling_swap.tensor Y.toMoment.isomorphic_refl).trans
          (prod_toMoment C Y)))) Z.toTarget_toMoment
    (fun m ↦ ?_) (fun η ↦ ?_) (fun s ↦ ?_) fun r ↦ ?_
  all_goals simp [linkPoints, linkLie, prodPoints, prodLie]

end FurtherTheorems.MooreTachikawa.Correspondence
