/-
The classes of the 2-cells of bordisms between closed 3-manifolds.
-/
import Canon.Lemmas.HandleCalculus.ExtendedRestriction.Cells
import Canon.Lemmas.Bordism.Oriented.TwoClassGlue
import Canon.Lemmas.Bordism.TwoCollarUnique

/-!
# The classes of bordisms as 2-cells

A bordism between closed 3-manifolds has one class of 2-cells between any 1-cells identified
with its ends.  These classes compose vertically as the bordisms are glued, horizontally as they
are added, and the mapping cylinder of a diffeomorphism gives the class of a mapping cylinder.

## Main definitions

* `HandleCalculus.cellClass W eM eN`: the class of the 2-cells which are the bordism `W`.

## Main results

* `HandleCalculus.mk_eq_cellClass`: any 2-cell which is `W` has this class.
* `HandleCalculus.cellClass_ofDiffeo`, `cellClass_glue`, `cellClass_sum`.
-/

open scoped Manifold ContDiff
open Set Function BordismB Manifold

noncomputable section

namespace HandleCalculus

variable {M N P M' N' : ClosedOrientedManifold 3}
  {f f' g g' h : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}

instance : IsEmpty (ClosedOrientedManifold.empty 2).carrier := inferInstanceAs (IsEmpty Empty)

instance : IsEmpty (cylinder (ClosedOrientedManifold.empty 2)).carrier :=
  isEmpty_cylinder_carrier _

/-- Two identifications of a closed 3-manifold with 1-cells from the empty surface to itself give
an isomorphism of the 1-cells. -/
def endsDiffeo (e : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier)
    (e' : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ g.carrier) (he : M.orientation.Preserves f.orientation e)
    (he' : M.orientation.Preserves g.orientation e') : CollarDiffeo f g :=
  ⟨e.symm.trans e', he.diffeomorph_symm.diffeomorph_trans he',
    ⟨1, one_pos, fun p => isEmptyElim p.2⟩, ⟨1, one_pos, fun p => isEmptyElim p.2⟩⟩

@[simp]
theorem endsDiffeo_apply (e : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier)
    (e' : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ g.carrier) (he : M.orientation.Preserves f.orientation e)
    (he' : M.orientation.Preserves g.orientation e') (x : M.carrier) :
    endsDiffeo e e' he he' (e x) = e' x :=
  congrArg e' (e.symm_apply_apply x)

/-- The class of the 2-cells which are the bordism `W`, for the identifications `eM`, `eN` of its
ends. -/
def cellClass (W : BordismB M N) (eM : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier)
    (eN : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ g.carrier) (hM : M.orientation.Preserves f.orientation eM)
    (hN : N.orientation.Preserves g.orientation eN) : TwoBordism.Class f g :=
  TwoBordism.Class.mk (cellOfBordism W eM eN hM hN)

/-- Two 2-cells which are equivalent bordisms, for the same identifications, have one class. -/
theorem mk_eq_mk_of_isCellOfBordism {W W' : BordismB M N} {V V' : TwoBordism f g}
    {eM : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier} {eN : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ g.carrier}
    (hW : W.Equiv W') (hV : IsCellOfBordism W V eM eN) (hV' : IsCellOfBordism W' V' eM eN) :
    TwoBordism.Class.mk V = TwoBordism.Class.mk V' := by
  obtain ⟨φ, hφ, hi, ho⟩ := equiv_iff_exists_boundary.1 hW
  obtain ⟨ψ, hψ, hψi, hψo⟩ := hV
  obtain ⟨ψ', hψ', hψi', hψo'⟩ := hV'
  refine TwoBordism.Class.mk_eq_mk_iff.2 (TwoBordism.equiv_of_boundary
    (ψ.symm.trans (φ.trans ψ'))
    (hψ.diffeomorph_symm.diffeomorph_trans (hφ.diffeomorph_trans hψ')) (fun a => ?_) fun b => ?_)
  · obtain ⟨p, rfl⟩ := eM.surjective a
    exact (congrArg (fun z => ψ' (φ (ψ.symm z))) (hψi p).symm).trans
      ((congrArg (fun z => ψ' (φ z)) (ψ.symm_apply_apply _)).trans
        ((congrArg ψ' (hi p)).trans (hψi' p)))
  · obtain ⟨q, rfl⟩ := eN.surjective b
    exact (congrArg (fun z => ψ' (φ (ψ.symm z))) (hψo q).symm).trans
      ((congrArg (fun z => ψ' (φ z)) (ψ.symm_apply_apply _)).trans
        ((congrArg ψ' (ho q)).trans (hψo' q)))

/-- A 2-cell which is the bordism `W` has the class of `W`. -/
theorem mk_eq_cellClass {W : BordismB M N} {V : TwoBordism f g}
    {eM : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier} {eN : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ g.carrier}
    (h : IsCellOfBordism W V eM eN) (hM : M.orientation.Preserves f.orientation eM)
    (hN : N.orientation.Preserves g.orientation eN) :
    TwoBordism.Class.mk V = cellClass W eM eN hM hN :=
  mk_eq_mk_of_isCellOfBordism (BordismB.Equiv.refl W) h
    (isCellOfBordism_cellOfBordism W eM eN hM hN)

/-- Equivalent bordisms have one class of 2-cells. -/
theorem cellClass_congr {W W' : BordismB M N} (h : W.Equiv W')
    (eM : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier) (eN : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ g.carrier)
    (hM : M.orientation.Preserves f.orientation eM)
    (hN : N.orientation.Preserves g.orientation eN) :
    cellClass W eM eN hM hN = cellClass W' eM eN hM hN :=
  mk_eq_mk_of_isCellOfBordism h (isCellOfBordism_cellOfBordism W eM eN hM hN)
    (isCellOfBordism_cellOfBordism W' eM eN hM hN)

/-- Reading the outgoing end through another 1-cell composes with the mapping cylinder. -/
theorem cellClass_vcomp_ofDiffeo (W : BordismB M N)
    {eM : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier} {eN : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ g.carrier}
    {eN' : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ g'.carrier} {hM : M.orientation.Preserves f.orientation eM}
    {hN : N.orientation.Preserves g.orientation eN} (q : CollarDiffeo g g')
    (hq : ∀ y, q (eN y) = eN' y) (hN' : N.orientation.Preserves g'.orientation eN') :
    TwoBordism.Class.vcomp (cellClass W eM eN hM hN) (TwoBordism.Class.ofDiffeo q) =
      cellClass W eM eN' hM hN' := by
  rw [cellClass, ← TwoBordism.Class.mk_relabelTarget]
  obtain ⟨ψ, hψ, hi, ho⟩ := isCellOfBordism_cellOfBordism W eM eN hM hN
  refine mk_eq_cellClass (eM := eM) (eN := eN') ⟨ψ, hψ, hi, fun y => (ho y).trans ?_⟩ hM hN'
  exact congrArg (fun z => (cellOfBordism W eM eN hM hN).targetCollar (halfLineMk 0, z))
    ((q.symm_apply_apply (eN y)).symm.trans (congrArg q.symm (hq y)))

/-- Reading the incoming end through another 1-cell composes with the mapping cylinder. -/
theorem ofDiffeo_vcomp_cellClass (W : BordismB M N)
    {eM : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier} {eM' : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f'.carrier}
    {eN : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ g.carrier} {hM' : M.orientation.Preserves f'.orientation eM'}
    {hN : N.orientation.Preserves g.orientation eN} (p : CollarDiffeo f f')
    (hp : ∀ x, p (eM x) = eM' x) (hM : M.orientation.Preserves f.orientation eM) :
    TwoBordism.Class.vcomp (TwoBordism.Class.ofDiffeo p) (cellClass W eM' eN hM' hN) =
      cellClass W eM eN hM hN := by
  rw [cellClass, ← TwoBordism.Class.mk_relabelSource]
  obtain ⟨ψ, hψ, hi, ho⟩ := isCellOfBordism_cellOfBordism W eM' eN hM' hN
  refine mk_eq_cellClass (eM := eM) (eN := eN) ⟨ψ, hψ, fun x => (hi x).trans ?_, ho⟩ hM hN
  exact congrArg (fun z => (cellOfBordism W eM' eN hM' hN).sourceCollar (halfLineMk 0, z))
    (hp x).symm

/-- The bordism of a diffeomorphism is the mapping cylinder of the diffeomorphism of 1-cells. -/
theorem cellClass_ofDiffeo (φ : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N.carrier)
    (hφ : M.orientation.Preserves N.orientation φ)
    {eM : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier} {eN : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ g.carrier}
    {hM : M.orientation.Preserves f.orientation eM}
    {hN : N.orientation.Preserves g.orientation eN} (q : CollarDiffeo f g)
    (hq : ∀ x, q (eM x) = eN (φ x)) :
    cellClass (BordismB.ofDiffeo φ hφ) eM eN hM hN = TwoBordism.Class.ofDiffeo q := by
  refine (mk_eq_cellClass (W := BordismB.ofDiffeo φ hφ) (eM := eM) (eN := eN)
    (V := TwoBordism.mappingCylinder q.toDiffeomorph q.preserves q.inCollar
    q.outCollar) ⟨(cylinderDiffeomorph M).trans ((Diffeomorph.refl (𝓡∂ 1) _ ∞).prodCongr eM),
      ?_, fun _ => rfl, fun y => ?_⟩ hM hN).symm
  · exact (preserves_cylinderDiffeomorph M).diffeomorph_trans
      (Manifold.Orientation.Preserves.prodMap
        (fun x => Manifold.Orientation.preservesAt_id _ x) hM mdifferentiable_id
        (eM.mdifferentiable (by simp)))
  · obtain ⟨x, rfl⟩ := φ.surjective y
    refine Prod.ext (congrArg (fun z => (cylinderOutCollar M.carrier (halfLineMk 0, z)).1)
      (φ.symm_apply_apply x)) ?_
    exact (congrArg eM (φ.symm_apply_apply x)).trans
      ((q.symm_apply_apply (eM x)).symm.trans (congrArg q.symm (hq x)))

/-- The class of the cylinder is the identity. -/
theorem cellClass_cylinder {e : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier}
    (he : M.orientation.Preserves f.orientation e) :
    cellClass (cylinder M) e e he he = TwoBordism.Class.id f :=
  (cellClass_ofDiffeo (Diffeomorph.refl (𝓡 3) M.carrier ∞) (preserves_refl M)
    (CollarDiffeo.refl f) fun _ => rfl).trans (TwoBordism.Class.ofDiffeo_refl f)

/-- The class of a gluing is the vertical composite of the classes. -/
theorem cellClass_glue {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (hX : IsGluing W₁ W₂ X j₁ j₂)
    (eM : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier) (eN : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ g.carrier)
    (eP : P.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ h.carrier) (hM : M.orientation.Preserves f.orientation eM)
    (hN : N.orientation.Preserves g.orientation eN)
    (hP : P.orientation.Preserves h.orientation eP) :
    cellClass X eM eP hM hP =
      TwoBordism.Class.vcomp (cellClass W₁ eM eN hM hN) (cellClass W₂ eN eP hN hP) := by
  let V₁ := cellOfBordism W₁ eM eN hM hN
  let V₂ := cellOfBordism W₂ eN eP hN hP
  let ψ₁ := cornerDiffeomorph W₁
  let ψ₂ := cornerDiffeomorph W₂
  let ψ := cornerDiffeomorph X
  let k₁ : V₁.carrier → (cellOfBordism X eM eP hM hP).carrier := ψ ∘ j₁ ∘ ψ₁.symm
  let k₂ : V₂.carrier → (cellOfBordism X eM eP hM hP).carrier := ψ ∘ j₂ ∘ ψ₂.symm
  refine TwoBordism.Class.IsVComp.eq_vcomp ⟨V₁, V₂, cellOfBordism X eM eP hM hP, k₁, k₂, rfl, rfl,
    rfl, ⟨⟨ψ.continuous.comp (hX.continuous_left.comp ψ₁.symm.continuous),
      ψ.continuous.comp (hX.continuous_right.comp ψ₂.symm.continuous)⟩,
      ⟨ψ.injective.comp (hX.injective_left.comp ψ₁.symm.injective),
        ψ.injective.comp (hX.injective_right.comp ψ₂.symm.injective)⟩,
      ⟨eq_univ_of_forall fun x => ?_, fun a b => ?_⟩, fun a ha => ?_, fun b hb => ?_, fun y => ?_,
      V₁.isFaceCollar_targetCollar, V₂.isFaceCollar_sourceCollar⟩, ?_, ?_,
    id, id, 1, one_pos, fun _ _ x _ => isEmptyElim x, fun _ _ x _ => isEmptyElim x⟩
  · obtain ⟨w, rfl⟩ := ψ.surjective x
    rcases hX.range_union.symm ▸ mem_univ w with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl ⟨ψ₁ a, congrArg (fun z => ψ (j₁ z)) (ψ₁.symm_apply_apply a)⟩
    · exact Or.inr ⟨ψ₂ b, congrArg (fun z => ψ (j₂ z)) (ψ₂.symm_apply_apply b)⟩
  · constructor
    · intro e
      obtain ⟨y, hy₁, hy₂⟩ := (hX.eq_iff _ _).1 (ψ.injective e)
      refine ⟨eN y, ?_, ?_⟩
      · exact (ψ₁.apply_symm_apply a).symm.trans (congrArg ψ₁ (hy₁.trans
          (congrArg (fun z => W₁.outCollar (halfLineMk 0, z)) (eN.symm_apply_apply y).symm)))
      · exact (ψ₂.apply_symm_apply b).symm.trans (congrArg ψ₂ (hy₂.trans
          (congrArg (fun z => W₂.inCollar (halfLineMk 0, z)) (eN.symm_apply_apply y).symm)))
    · rintro ⟨y, rfl, rfl⟩
      exact congrArg ψ ((hX.eq_iff _ _).2 ⟨eN.symm y, ψ₁.symm_apply_apply _,
        ψ₂.symm_apply_apply _⟩)
  · have ha' : ψ₁.symm a ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := by
      rintro ⟨⟨t, y⟩, ht, e⟩
      exact ha ⟨(t, eN y), ht, (congrArg (fun z => ψ₁ (W₁.outCollar (t, z)))
        (eN.symm_apply_apply y)).trans ((congrArg ψ₁ e).trans (ψ₁.apply_symm_apply a))⟩
    have hj := (hX.isLocalDiffeomorphAt_left _ ha')
    have hd : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ 3)) (𝓡∂ (3 + 1)) ∞ (j₁ ∘ ψ₁.symm) a :=
      (ψ₁.symm.isLocalDiffeomorph a).comp (𝓡∂ (3 + 1)) X.carrier hj
    exact ⟨hd.comp _ _ (ψ.isLocalDiffeomorph _),
      Manifold.Orientation.PreservesAt.comp (preserves_cornerDiffeomorph X _)
        (Manifold.Orientation.PreservesAt.comp (hX.preservesAt_left _ ha')
          ((preserves_cornerDiffeomorph W₁).diffeomorph_symm a) (hj.mdifferentiableAt (by simp))
          (ψ₁.symm.mdifferentiable (by simp) a))
        (ψ.mdifferentiable (by simp) _) (hd.mdifferentiableAt (by simp))⟩
  · have hb' : ψ₂.symm b ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := by
      rintro ⟨⟨t, y⟩, ht, e⟩
      exact hb ⟨(t, eN y), ht, (congrArg (fun z => ψ₂ (W₂.inCollar (t, z)))
        (eN.symm_apply_apply y)).trans ((congrArg ψ₂ e).trans (ψ₂.apply_symm_apply b))⟩
    have hj := (hX.isLocalDiffeomorphAt_right _ hb')
    have hd : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ 3)) (𝓡∂ (3 + 1)) ∞ (j₂ ∘ ψ₂.symm) b :=
      (ψ₂.symm.isLocalDiffeomorph b).comp (𝓡∂ (3 + 1)) X.carrier hj
    exact ⟨hd.comp _ _ (ψ.isLocalDiffeomorph _),
      Manifold.Orientation.PreservesAt.comp (preserves_cornerDiffeomorph X _)
        (Manifold.Orientation.PreservesAt.comp (hX.preservesAt_right _ hb')
          ((preserves_cornerDiffeomorph W₂).diffeomorph_symm b) (hj.mdifferentiableAt (by simp))
          (ψ₂.symm.mdifferentiable (by simp) b))
        (ψ.mdifferentiable (by simp) _) (hd.mdifferentiableAt (by simp))⟩
  · have e : seamBicollar V₁.targetCollar V₂.sourceCollar k₁ k₂ =
        ψ ∘ bicollar W₁ W₂ j₁ j₂ ∘ (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr eN.symm := by
      funext p
      show (if p.1 ≤ 0 then k₁ (V₁.targetCollar (halfLineMk (-p.1), p.2))
          else k₂ (V₂.sourceCollar (halfLineMk p.1, p.2))) =
        ψ (if p.1 ≤ 0 then j₁ (W₁.outCollar (halfLineMk (-p.1), eN.symm p.2))
          else j₂ (W₂.inCollar (halfLineMk p.1, eN.symm p.2)))
      by_cases hp : p.1 ≤ 0
      · rw [if_pos hp, if_pos hp]
        exact congrArg (fun z => ψ (j₁ z)) (ψ₁.symm_apply_apply _)
      · rw [if_neg hp, if_neg hp]
        exact congrArg (fun z => ψ (j₂ z)) (ψ₂.symm_apply_apply _)
    rw [e]
    exact IsLocalDiffeomorphAt.comp _ _
      (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr eN.symm).isLocalDiffeomorph (0, y))
      (IsLocalDiffeomorphAt.comp _ _ (hX.isLocalDiffeomorphAt_bicollar _)
        (ψ.isLocalDiffeomorph _))
  · obtain ⟨ε, hε, hin⟩ := hX.exists_inCollar
    exact ⟨ε, hε, fun p hp => congrArg ψ
      ((congrArg j₁ (ψ₁.symm_apply_apply _)).trans (hin (p.1, eM.symm p.2) hp))⟩
  · obtain ⟨ε, hε, hout⟩ := hX.exists_outCollar
    exact ⟨ε, hε, fun p hp => congrArg ψ
      ((congrArg j₂ (ψ₂.symm_apply_apply _)).trans (hout (p.1, eP.symm p.2) hp))⟩

/-- The class of a disjoint union is the horizontal composite of the classes. -/
theorem cellClass_sum (W : BordismB M N) (W' : BordismB M' N')
    {eM : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier} {eN : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ g.carrier}
    {eM' : M'.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f'.carrier} {eN' : N'.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ g'.carrier}
    {hM : M.orientation.Preserves f.orientation eM} {hN : N.orientation.Preserves g.orientation eN}
    {hM' : M'.orientation.Preserves f'.orientation eM'}
    {hN' : N'.orientation.Preserves g'.orientation eN'}
    {eS : (M.sum M').carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ (glue f f').carrier}
    {eT : (N.sum N').carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ (glue g g').carrier}
    (hS : (M.sum M').orientation.Preserves (glue f f').orientation eS)
    (hT : (N.sum N').orientation.Preserves (glue g g').orientation eT)
    (hSl : ∀ p, eS (Sum.inl p) = glueL f f' (eM p)) (hSr : ∀ p, eS (Sum.inr p) = glueR f f' (eM' p))
    (hTl : ∀ p, eT (Sum.inl p) = glueL g g' (eN p))
    (hTr : ∀ p, eT (Sum.inr p) = glueR g g' (eN' p)) :
    cellClass (W.sum W') eS eT hS hT =
      TwoBordism.Class.hglue (cellClass W eM eN hM hN) (cellClass W' eM' eN' hM' hN') := by
  let V₁ := cellOfBordism W eM eN hM hN
  let V₂ := cellOfBordism W' eM' eN' hM' hN'
  let ψ₁ := cornerDiffeomorph W
  let ψ₂ := cornerDiffeomorph W'
  let ψ := cornerDiffeomorph (W.sum W')
  let k₁ : V₁.carrier → (cellOfBordism (W.sum W') eS eT hS hT).carrier :=
    ψ ∘ Sum.inl ∘ ψ₁.symm
  let k₂ : V₂.carrier → (cellOfBordism (W.sum W') eS eT hS hT).carrier :=
    ψ ∘ Sum.inr ∘ ψ₂.symm
  refine TwoBordism.Class.IsHComp.eq_hcomp ⟨V₁, V₂, cellOfBordism (W.sum W') eS eT hS hT, k₁, k₂,
    rfl, rfl, rfl, isGluing_glueL_glueR f f', isGluing_glueL_glueR g g',
    ⟨⟨ψ.continuous.comp (continuous_inl.comp ψ₁.symm.continuous),
      ψ.continuous.comp (continuous_inr.comp ψ₂.symm.continuous)⟩,
      ⟨ψ.injective.comp (Sum.inl_injective.comp ψ₁.symm.injective),
        ψ.injective.comp (Sum.inr_injective.comp ψ₂.symm.injective)⟩,
      ⟨eq_univ_of_forall fun x => ?_,
        fun a b => ⟨fun e => (Sum.inl_ne_inr (ψ.injective e)).elim, fun ⟨y, _⟩ => isEmptyElim y⟩⟩,
      fun a _ => ?_, fun b _ => ?_, fun y => isEmptyElim y,
      V₁.isFaceCollar_outCollar, V₂.isFaceCollar_inCollar⟩,
    ⟨1, one_pos, fun p => isEmptyElim p.2⟩, ⟨1, one_pos, fun p => isEmptyElim p.2⟩,
    ⟨1, one_pos, fun t _ => ⟨fun p => ?_, fun p => ?_⟩⟩,
    1, one_pos, fun t _ => ⟨fun p => ?_, fun p => ?_⟩⟩
    (isGluing_glueL_glueR f f') (isGluing_glueL_glueR g g')
  · obtain ⟨w, rfl⟩ := ψ.surjective x
    rcases w with a | b
    · exact Or.inl ⟨ψ₁ a, congrArg (fun z => ψ (Sum.inl z)) (ψ₁.symm_apply_apply a)⟩
    · exact Or.inr ⟨ψ₂ b, congrArg (fun z => ψ (Sum.inr z)) (ψ₂.symm_apply_apply b)⟩
  · have hd : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ 3)) (𝓡∂ (3 + 1)) ∞
        (Sum.inl ∘ ψ₁.symm : _ → (W.sum W').carrier) a :=
      (ψ₁.symm.isLocalDiffeomorph a).comp (𝓡∂ (3 + 1)) (W.sum W').carrier
        (isLocalDiffeomorphAt_inl _)
    exact ⟨hd.comp _ _ (ψ.isLocalDiffeomorph _),
      Manifold.Orientation.PreservesAt.comp (preserves_cornerDiffeomorph (W.sum W') _)
        (Manifold.Orientation.PreservesAt.comp
          (Manifold.Orientation.preserves_inl W.orientation W'.orientation _)
          ((preserves_cornerDiffeomorph W).diffeomorph_symm a)
          ((isLocalDiffeomorphAt_inl (n := ∞) _).mdifferentiableAt (by simp))
          (ψ₁.symm.mdifferentiable (by simp) a))
        (ψ.mdifferentiable (by simp) _) (hd.mdifferentiableAt (by simp))⟩
  · have hd : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ 3)) (𝓡∂ (3 + 1)) ∞
        (Sum.inr ∘ ψ₂.symm : _ → (W.sum W').carrier) b :=
      (ψ₂.symm.isLocalDiffeomorph b).comp (𝓡∂ (3 + 1)) (W.sum W').carrier
        (isLocalDiffeomorphAt_inr _)
    exact ⟨hd.comp _ _ (ψ.isLocalDiffeomorph _),
      Manifold.Orientation.PreservesAt.comp (preserves_cornerDiffeomorph (W.sum W') _)
        (Manifold.Orientation.PreservesAt.comp
          (Manifold.Orientation.preserves_inr W.orientation W'.orientation _)
          ((preserves_cornerDiffeomorph W').diffeomorph_symm b)
          ((isLocalDiffeomorphAt_inr (n := ∞) _).mdifferentiableAt (by simp))
          (ψ₂.symm.mdifferentiable (by simp) b))
        (ψ.mdifferentiable (by simp) _) (hd.mdifferentiableAt (by simp))⟩
  all_goals refine congrArg ψ ?_
  · obtain ⟨x, rfl⟩ := eM.surjective p
    exact (congrArg Sum.inl ((ψ₁.symm_apply_apply _).trans
      (congrArg (fun z => W.inCollar (t, z)) (eM.symm_apply_apply x)))).trans
      (congrArg (fun z => (W.sum W').inCollar (t, z))
        ((eS.symm_apply_apply (Sum.inl x)).symm.trans (congrArg eS.symm (hSl x))))
  · obtain ⟨x, rfl⟩ := eM'.surjective p
    exact (congrArg Sum.inr ((ψ₂.symm_apply_apply _).trans
      (congrArg (fun z => W'.inCollar (t, z)) (eM'.symm_apply_apply x)))).trans
      (congrArg (fun z => (W.sum W').inCollar (t, z))
        ((eS.symm_apply_apply (Sum.inr x)).symm.trans (congrArg eS.symm (hSr x))))
  · obtain ⟨x, rfl⟩ := eN.surjective p
    exact (congrArg Sum.inl ((ψ₁.symm_apply_apply _).trans
      (congrArg (fun z => W.outCollar (t, z)) (eN.symm_apply_apply x)))).trans
      (congrArg (fun z => (W.sum W').outCollar (t, z))
        ((eT.symm_apply_apply (Sum.inl x)).symm.trans (congrArg eT.symm (hTl x))))
  · obtain ⟨x, rfl⟩ := eN'.surjective p
    exact (congrArg Sum.inr ((ψ₂.symm_apply_apply _).trans
      (congrArg (fun z => W'.outCollar (t, z)) (eN'.symm_apply_apply x)))).trans
      (congrArg (fun z => (W.sum W').outCollar (t, z))
        ((eT.symm_apply_apply (Sum.inr x)).symm.trans (congrArg eT.symm (hTr x))))

end HandleCalculus
