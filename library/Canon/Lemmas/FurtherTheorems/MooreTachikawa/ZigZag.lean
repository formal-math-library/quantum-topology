/-
The zig-zag identities for the cotangent bundle of a group.
-/
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Identity
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Naturality

/-!
# The zig-zag identities

A composite of four correspondences is a reduction of their product by the three middle groups.
Four copies of the cotangent bundle of a group, glued in a chain, therefore reduce to one.  Both
zig-zag identities are of this form.

## Main results

* `FurtherTheorems.MooreTachikawa.Correspondence.IsComposite.isReduction`: composites of four
  correspondences.
* `FurtherTheorems.MooreTachikawa.Correspondence.IsCotangent.zigzag₁`,
  `FurtherTheorems.MooreTachikawa.Correspondence.IsCotangent.zigzag₂`: the zig-zag identities.
-/

noncomputable section

open TensorProduct HopfAlgebra WithConv

namespace FurtherTheorems.MooreTachikawa.Correspondence

variable {G₀ G₁ G₂ G₃ G₄ : ComplexAlgebraicGroup}

/-- The points of the three middle groups of a chain of four correspondences. -/
def chainPoints (g : WithConv G₁.Point × WithConv G₂.Point × WithConv G₃.Point) :
    ((WithConv G₀.Point × WithConv G₁.Point) × (WithConv G₁.Point × WithConv G₂.Point)) ×
      ((WithConv G₂.Point × WithConv G₃.Point) × (WithConv G₃.Point × WithConv G₄.Point)) :=
  (((1, g.1), (g.1, g.2.1)), ((g.2.1, g.2.2), (g.2.2, 1)))

/-- The Lie algebras of the three middle groups of a chain of four correspondences. -/
def chainLie (η : G₁.LieAlg × G₂.LieAlg × G₃.LieAlg) :
    ((G₀.LieAlg × G₁.LieAlg) × (G₁.LieAlg × G₂.LieAlg)) ×
      ((G₂.LieAlg × G₃.LieAlg) × (G₃.LieAlg × G₄.LieAlg)) :=
  (((0, η.1), (η.1, η.2.1)), ((η.2.1, η.2.2), (η.2.2, 0)))

/-- A composite of four correspondences is the reduction of their product by the three middle
groups. -/
theorem IsComposite.isReduction {X₁ : Correspondence G₀ G₁} {X₂ : Correspondence G₁ G₂}
    {X₃ : Correspondence G₂ G₃} {X₄ : Correspondence G₃ G₄} {U : Correspondence G₀ G₂}
    {V : Correspondence G₂ G₄} {P : Correspondence G₀ G₄} (h₁ : IsReductive ℂ G₁.functions)
    (h₂ : IsReductive ℂ G₂.functions) (h₃ : IsReductive ℂ G₃.functions)
    (hU : X₁.IsComposite X₂ U) (hV : X₃.IsComposite X₄ V) (hP : U.IsComposite V P) :
    ((X₁.toMoment.tensor X₂.toMoment).tensor (X₃.toMoment.tensor X₄.toMoment)).IsReduction
      (Set.range chainPoints) (Set.range chainLie) P.toMoment
      (fun s ↦ (((s.1, 1), 1), (1, (1, s.2)))) fun r ↦ (((r.1, 0), 0), (0, (0, r.2))) := by
  rw [isComposite_iff] at hU hV hP
  have : IsReduced (X₃.toMoment.tensor X₄.toMoment).carrier := (X₃.prod X₄).isSymplectic.isReduced
  have : Algebra.FiniteType ℂ (X₃.toMoment.tensor X₄.toMoment).carrier :=
    (X₃.prod X₄).isSymplectic.finiteType
  let M := (X₁.toMoment.tensor X₂.toMoment).tensor (X₃.toMoment.tensor X₄.toMoment)
  have k₁ : M.HasAverage ((fun s ↦ (s, 1)) '' middlePoints G₀ G₁ G₂) :=
    ((X₁.isHamiltonian_target.tensor X₂.isHamiltonian_source).tensor
      MomentAlgebra.isHamiltonian_one).hasAverage h₁ (by rw [middlePoints, ← Set.range_comp]; rfl)
  have k₃ : M.HasAverage ((fun s ↦ (1, s)) '' middlePoints G₂ G₃ G₄) :=
    (MomentAlgebra.isHamiltonian_one.tensor
      (X₃.isHamiltonian_target.tensor X₄.isHamiltonian_source)).hasAverage h₃
        (by rw [middlePoints, ← Set.range_comp]; rfl)
  have k₁₃ : M.HasAverage (middlePoints G₀ G₁ G₂ ×ˢ middlePoints G₂ G₃ G₄) :=
    (k₁.union k₃ (by
      rintro _ ⟨s, -, rfl⟩ _ ⟨s', -, rfl⟩
      simp [Commute, SemiconjBy])).mono (by
        rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
        exacts [⟨hs, 1, rfl⟩, ⟨⟨1, rfl⟩, hs⟩]) (MomentAlgebra.fixed_prod
          (t := middlePoints G₀ G₁ G₂) (t' := middlePoints G₂ G₃ G₄) ⟨1, rfl⟩ ⟨1, rfl⟩).ge
  have h := (hU.prod hV ⟨1, rfl⟩ ⟨1, rfl⟩ ⟨0, rfl⟩ ⟨0, rfl⟩ k₁ k₃ ?_ rfl rfl ?_ ?_).trans hP k₁₃
    (((MomentAlgebra.isHamiltonian_one.tensor X₂.isHamiltonian_target).tensor
      (X₃.isHamiltonian_source.tensor MomentAlgebra.isHamiltonian_one)).hasAverage h₂
        (by rw [middlePoints, ← Set.range_comp]; rfl)) ?_ ?_ ?_
  · refine h.transport AlgEquiv.refl (fun x ↦ ?_) (fun x ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) fun _ ↦ rfl
    · rw [MomentAlgebra.mem_fixed, MomentAlgebra.mem_fixed]
      refine ⟨?_, fun hx ↦ ?_⟩
      · rintro hx _ ⟨g, rfl⟩
        rw [show (chainPoints g : ((WithConv G₀.Point × _) × _) × (_ × (_ × WithConv G₄.Point))) =
          chainPoints (g.1, 1, g.2.2) * chainPoints (1, g.2.1, 1) by simp [chainPoints],
          map_mul, AlgHom.mul_apply]
        exact (congrArg _ (hx _ (.inr ⟨_, ⟨g.2.1, rfl⟩, rfl⟩))).trans
          (hx _ (.inl (Set.mk_mem_prod ⟨g.1, rfl⟩ ⟨g.2.2, rfl⟩)))
      · rintro _ (⟨⟨g, hg⟩, ⟨g', hg'⟩⟩ | ⟨_, ⟨g, rfl⟩, rfl⟩)
        · exact hx _ ⟨(g, 1, g'), Prod.ext hg hg'⟩
        · exact hx _ ⟨(1, g, 1), rfl⟩
    · refine iff_of_eq (congrArg (x ∈ ·) (le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)))
      · rintro _ ⟨_, ⟨⟨η, hη⟩, ⟨η', hη'⟩⟩ | ⟨_, ⟨η, rfl⟩, rfl⟩, rfl⟩
        · exact Ideal.subset_span ⟨_, ⟨(η, 0, η'), Prod.ext hη hη'⟩, rfl⟩
        · exact Ideal.subset_span ⟨_, ⟨(0, η, 0), rfl⟩, rfl⟩
      · rintro _ ⟨_, ⟨η, rfl⟩, rfl⟩
        rw [show (chainLie η : ((G₀.LieAlg × _) × _) × (_ × (_ × G₄.LieAlg))) =
          chainLie (η.1, 0, η.2.2) + chainLie (0, η.2.1, 0) by simp [chainLie], map_add]
        exact add_mem (Ideal.subset_span
          ⟨_, .inl (Set.mk_mem_prod ⟨η.1, rfl⟩ ⟨η.2.2, rfl⟩), rfl⟩)
          (Ideal.subset_span ⟨_, .inr ⟨_, ⟨η.2.1, rfl⟩, rfl⟩, rfl⟩)
  · rintro _ ⟨g, rfl⟩ _ ⟨η, rfl⟩
    exact ⟨PointDerivation.adjoint g.ofConv η, by simp⟩
  · rintro _ ⟨g, rfl⟩ s
    simp [Commute, SemiconjBy]
  · rintro _ ⟨g, rfl⟩ r
    simp
  · rintro ⟨_, _⟩ ⟨⟨g, rfl⟩, ⟨g', rfl⟩⟩ ⟨_, _⟩ ⟨⟨η, rfl⟩, ⟨η', rfl⟩⟩
    exact Set.mk_mem_prod ⟨PointDerivation.adjoint g.ofConv η, by simp⟩
      ⟨PointDerivation.adjoint g'.ofConv η', by simp⟩
  · rintro _ ⟨g, rfl⟩ s
    simp [Commute, SemiconjBy]
  · rintro _ ⟨g, rfl⟩ r
    simp

section Cotangent

variable {G L M N : ComplexAlgebraicGroup} {C : Correspondence G G}

/-- Two correspondences that together consist of four copies of the cotangent bundle, glued in a
chain, compose to the cotangent bundle. -/
theorem IsCotangent.isComposite_of_isRelabelling (hC : C.IsCotangent)
    (hG : IsReductive ℂ G.functions) {A : Correspondence L M} {B : Correspondence M N}
    {Z : Correspondence L N} {F Γ} (h : ((C.toMoment.tensor C.toMoment).tensor
      (C.toMoment.tensor C.toMoment)).IsRelabelling (A.toMoment.tensor B.toMoment) F Γ) {F' Γ'}
    (h' : C.toMoment.IsRelabelling Z.toMoment F' Γ')
    {p : WithConv M.Point → WithConv G.Point × WithConv G.Point × WithConv G.Point}
    (hp : Function.Surjective p) (hFp : ∀ m, F ((1, m), (m, 1)) = chainPoints (p m))
    {q : M.LieAlg → G.LieAlg × G.LieAlg × G.LieAlg}
    (hq : Function.Surjective q) (hΓq : ∀ η, Γ ((0, η), (η, 0)) = chainLie (q η))
    (hF : ∀ s, F ((s.1, 1), (1, s.2)) = ((((F' s).1, 1), 1), (1, (1, (F' s).2))))
    (hΓ : ∀ r, Γ ((r.1, 0), (0, r.2)) = ((((Γ' r).1, 0), 0), (0, (0, (Γ' r).2)))) :
    A.IsComposite B Z := by
  refine isComposite_iff.2 (h.isReduction_iff.1 ?_)
  have hCC := hC.isComposite_left C
  convert (hCC.isReduction hG hG hG hCC hCC).relabel h' using 1
  · rw [middlePoints, ← Set.range_comp, ← hp.range_comp]
    exact congrArg Set.range (funext hFp)
  · rw [middleLie, ← Set.range_comp, ← hq.range_comp]
    exact congrArg Set.range (funext hΓq)
  · exact funext hF
  · exact funext hΓ

/-- The isomorphism of a group with its product with the trivial group on the right. -/
@[simp]
theorem prodTrivial_symm_apply (f : G.functions) : (prodTrivial G).symm f = fst G _ f := by
  rw [← (prodTrivial G).symm_apply_apply (fst G _ f), prodTrivial_fst]

/-- The isomorphism of a group with its product with the trivial group on the left. -/
@[simp]
theorem trivialProd_symm_apply (f : G.functions) : (trivialProd G).symm f = snd _ G f := by
  rw [← (trivialProd G).symm_apply_apply (snd _ G f), trivialProd_snd]

/-- The cotangent bundle with its two copies of the group exchanged. -/
theorem IsCotangent.isRelabelling_swap (hC : C.IsCotangent) :
    C.toMoment.IsRelabelling C.toMoment Prod.swap Prod.swap :=
  (isomorphic_iff.1 hC.isomorphic_reverse).trans C.reverse.reverse_toMoment

/-- The cotangent bundle is a symmetric pairing. -/
theorem IsCotangent.isomorphic_pullSource (hC : C.IsCotangent) :
    (C.toSource.pullSource (prodComm G G).symm.toBialgHom).Isomorphic C.toSource := by
  have h₁ : ∀ f, (prodComm G G).symm (fst G G f) = snd G G f := fun f ↦ by
    rw [← prodComm_snd, BialgEquiv.symm_apply_apply]
  have h₂ : ∀ f, (prodComm G G).symm (snd G G f) = fst G G f := fun f ↦ by
    rw [← prodComm_fst, BialgEquiv.symm_apply_apply]
  refine isomorphic_iff.2 ((C.toSource_toMoment.trans (pullSource_toMoment _ _)).isomorphic
    (hC.isRelabelling_swap.trans C.toSource_toMoment) (fun s ↦ ?_) fun r ↦ ?_)
  · simp [AlgHom.ext_iff, h₁, h₂]
  · simp [PointDerivation.ext_iff, PointDerivation.toForm_map, h₁, h₂]

/-- The first zig-zag identity. -/
theorem IsCotangent.zigzag₁ (hC : C.IsCotangent) (hG : IsReductive ℂ G.functions) :
    ((C.prod C.toTarget).pullTarget (prodAssoc G G G).symm.toBialgHom).IsComposite
      (C.toSource.prod C) ((C.pullTarget (trivialProd G).symm.toBialgHom).pullSource
        (prodTrivial G).symm.toBialgHom) := by
  let T := C.toMoment
  refine hC.isComposite_of_isRelabelling hG ((MomentAlgebra.tensor_tensor_comm T T T T).trans
    ((((T.isomorphic_refl.tensor C.toTarget_toMoment).trans (prod_toMoment C C.toTarget)).trans
      (pullTarget_toMoment _ _)).tensor
        ((C.toSource_toMoment.tensor T.isomorphic_refl).trans (prod_toMoment C.toSource C))))
    ((pullTarget_toMoment _ C).trans (pullSource_toMoment _ _))
    (p := fun m ↦ (toConv (pointFst (pointFst m.ofConv)), toConv (pointSnd (pointFst m.ofConv)),
      toConv (pointSnd m.ofConv))) ?_ (fun m ↦ ?_)
    (q := fun η ↦ (PointDerivation.map (fst G G) (PointDerivation.map (fst _ G) η),
      PointDerivation.map (snd G G) (PointDerivation.map (fst _ G) η),
        PointDerivation.map (snd _ G) η)) ?_ (fun η ↦ ?_) (fun s ↦ ?_) fun r ↦ ?_
  · exact fun g ↦ ⟨toConv (pointMk (pointMk g.1.ofConv g.2.1.ofConv) g.2.2.ofConv), by simp⟩
  · simp [chainPoints, prodPoints, AlgHom.ext_iff]
  · intro η
    obtain ⟨ξ, hξ⟩ := surjective_lie (η.1, η.2.1)
    obtain ⟨ζ, hζ⟩ := surjective_lie (ξ, η.2.2)
    rw [Prod.mk.injEq] at hξ hζ
    exact ⟨ζ, by simp [hζ, hξ]⟩
  · simp [chainLie, prodLie, PointDerivation.ext_iff, PointDerivation.toForm_map]
  · simp [prodPoints, AlgHom.ext_iff]
  · simp [prodLie, PointDerivation.ext_iff, PointDerivation.toForm_map]

/-- The second zig-zag identity. -/
theorem IsCotangent.zigzag₂ (hC : C.IsCotangent) (hG : IsReductive ℂ G.functions) :
    ((C.toTarget.prod C).pullTarget (prodAssoc G G G).toBialgHom).IsComposite
      (C.prod C.toSource) ((C.pullTarget (prodTrivial G).symm.toBialgHom).pullSource
        (trivialProd G).symm.toBialgHom) := by
  let T := C.toMoment
  have hT : T.IsRelabelling T Prod.swap Prod.swap := hC.isRelabelling_swap
  have h : ((T.tensor T).tensor (T.tensor T)).IsRelabelling ((T.tensor T).tensor (T.tensor T))
      (fun s ↦ ((s.1.2, s.2.2.swap), (s.1.1.swap, s.2.1)))
      fun r ↦ ((r.1.2, r.2.2.swap), (r.1.1.swap, r.2.1)) :=
    ((((T.isomorphic_refl.tensor hT).tensor (hT.tensor T.isomorphic_refl)).trans
      (MomentAlgebra.tensor_comm (T.tensor T) (T.tensor T))).trans
        (MomentAlgebra.tensor_tensor_comm T T T T)).congr (fun _ ↦ rfl) fun _ ↦ rfl
  refine hC.isComposite_of_isRelabelling hG (h.trans
    ((((C.toTarget_toMoment.tensor T.isomorphic_refl).trans (prod_toMoment C.toTarget C)).trans
      (pullTarget_toMoment _ _)).tensor
        ((T.isomorphic_refl.tensor C.toSource_toMoment).trans (prod_toMoment C C.toSource))))
    ((pullTarget_toMoment _ C).trans (pullSource_toMoment _ _))
    (p := fun m ↦ (toConv (pointSnd (pointSnd m.ofConv)), toConv (pointFst (pointSnd m.ofConv)),
      toConv (pointFst m.ofConv))) ?_ (fun m ↦ ?_)
    (q := fun η ↦ (PointDerivation.map (snd G G) (PointDerivation.map (snd G _) η),
      PointDerivation.map (fst G G) (PointDerivation.map (snd G _) η),
        PointDerivation.map (fst G _) η)) ?_ (fun η ↦ ?_) (fun s ↦ ?_) fun r ↦ ?_
  · exact fun g ↦ ⟨toConv (pointMk g.2.2.ofConv (pointMk g.2.1.ofConv g.1.ofConv)), by simp⟩
  · simp [chainPoints, prodPoints, AlgHom.ext_iff]
  · intro η
    obtain ⟨ξ, hξ⟩ := surjective_lie (η.2.1, η.1)
    obtain ⟨ζ, hζ⟩ := surjective_lie (η.2.2, ξ)
    rw [Prod.mk.injEq] at hξ hζ
    exact ⟨ζ, by simp [hζ, hξ]⟩
  · simp [chainLie, prodLie, PointDerivation.ext_iff, PointDerivation.toForm_map]
  · simp [prodPoints, AlgHom.ext_iff]
  · simp [prodLie, PointDerivation.ext_iff, PointDerivation.toForm_map]

end Cotangent

end FurtherTheorems.MooreTachikawa.Correspondence
