/-
The restriction of a once-extended theory is unique up to isomorphism.
-/
import Canon.Lemmas.HandleCalculus.ExtendedRestriction.Cells
import Canon.Lemmas.Bordism.Oriented.TwoClassAssoc
import Canon.Lemmas.Manifold.Sum

/-!
# Uniqueness of restrictions

Two theories which are restrictions of one homomorphism, read through one functor, are isomorphic
as theories.

## Main results

* `HandleCalculus.nonempty_iso_of_isRestrictionOf`.
-/

open CategoryTheory CategoryTheory.Bicategory MonoidalCategory Functor.LaxMonoidal BordismB
open scoped Manifold ContDiff

noncomputable section

universe w v u x

namespace HandleCalculus

/-- A closed 3-manifold as a bordism of empty surfaces. -/
def closedCell (M : ClosedOrientedManifold 3) :
    BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2) :=
  haveI : T2Space (Manifold.OverHalfSpace 3 M.carrier) := M.t2Space
  haveI : CompactSpace (Manifold.OverHalfSpace 3 M.carrier) := M.compactSpace
  have : IsEmpty (ClosedOrientedManifold.empty 2).carrier := inferInstanceAs (IsEmpty Empty)
  ofClosed (Manifold.OverHalfSpace 3 M.carrier)
    (Manifold.OverHalfSpace.orientation 3 M.orientation)

/-- The identity of the points, into the 1-cell. -/
def closedCellDiffeomorph (M : ClosedOrientedManifold 3) :
    M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ (closedCell M).carrier :=
  Manifold.OverHalfSpace.diffeomorph 3 M.carrier ∞

theorem preserves_closedCellDiffeomorph (M : ClosedOrientedManifold 3) :
    M.orientation.Preserves (closedCell M).orientation (closedCellDiffeomorph M) :=
  Manifold.ModelChange.preserves_equiv (Manifold.contMDiffOn_expChart 3 1)
    (Manifold.contMDiffOn_expChart_symm 3 1) M.orientation

section Glue

variable {m : ℕ} {A B D : ClosedOrientedManifold m} [IsEmpty B.carrier]

/-- Along the empty manifold the two pieces of a gluing are a disjoint union: together they map
bijectively, as a local diffeomorphism, preserving orientation. -/
theorem glueElim_spec (W₁ : BordismB A B) (W₂ : BordismB B D) :
    IsLocalDiffeomorph (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (Sum.elim (glueL W₁ W₂) (glueR W₁ W₂)) ∧
      Function.Bijective (Sum.elim (glueL W₁ W₂) (glueR W₁ W₂)) ∧
      (W₁.orientation.sum W₂.orientation).Preserves (glue W₁ W₂).orientation
        (Sum.elim (glueL W₁ W₂) (glueR W₁ W₂)) := by
  have seam₁ : ∀ w, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := fun w ⟨p, _, _⟩ => isEmptyElim p.2
  have seam₂ : ∀ w, w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := fun w ⟨p, _, _⟩ => isEmptyElim p.2
  refine ⟨?_, ⟨(injective_glueInl W₁ W₂).sumElim (injective_glueInr W₁ W₂) fun a b e => ?_,
    fun x => ?_⟩, (Manifold.Orientation.preserves_sum_iff _ _ _ _).2
      ⟨fun w => preservesAt_glueInl W₁ W₂ w (seam₁ w),
        fun w => preservesAt_glueInr W₁ W₂ w (seam₂ w)⟩⟩
  · rintro (w | w)
    · exact (isLocalDiffeomorphAt_comp_inl_iff
        (f := Sum.elim (glueL W₁ W₂) (glueR W₁ W₂)) (x := w)).1
          (isLocalDiffeomorphAt_glueInl W₁ W₂ w (seam₁ w))
    · exact (isLocalDiffeomorphAt_comp_inr_iff
        (f := Sum.elim (glueL W₁ W₂) (glueR W₁ W₂)) (x := w)).1
          (isLocalDiffeomorphAt_glueInr W₁ W₂ w (seam₂ w))
  · obtain ⟨z, -, -⟩ := (glueInl_eq_glueInr_iff W₁ W₂ a b).1 e
    exact isEmptyElim z
  · rcases glue_cases W₁ W₂ x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    exacts [⟨Sum.inl w, rfl⟩, ⟨Sum.inr w, rfl⟩]

end Glue

/-- Two manifolds as the composite of their 1-cells. -/
theorem exists_diffeomorph_glue {M N : ClosedOrientedManifold 3}
    {f g : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
    (eM : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ f.carrier) (eN : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ g.carrier)
    (hM : M.orientation.Preserves f.orientation eM)
    (hN : N.orientation.Preserves g.orientation eN) :
    ∃ e : (M.sum N).carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ (glue f g).carrier,
      (M.sum N).orientation.Preserves (glue f g).orientation e ∧
        (∀ p, e (Sum.inl p) = glueL f g (eM p)) ∧ ∀ q, e (Sum.inr q) = glueR f g (eN q) := by
  have : IsEmpty (ClosedOrientedManifold.empty 2).carrier := inferInstanceAs (IsEmpty Empty)
  refine ⟨(eM.sumCongrModel eN).trans
    ((glueElim_spec f g).1.diffeomorphOfBijective (glueElim_spec f g).2.1), ?_, fun _ => rfl,
    fun _ => rfl⟩
  obtain ⟨p₁, p₂⟩ := (Manifold.Orientation.preserves_sum_iff _ _ _ _).1 (glueElim_spec f g).2.2
  exact (Manifold.Orientation.preserves_sum_iff _ _ _ _).2
    ⟨fun q => Manifold.Orientation.PreservesAt.comp
        (g := fun w => Sum.elim (glueL f g) (glueR f g) (Sum.inl w)) (p₁ _) (hM q)
        (((glueElim_spec f g).1.contMDiff.comp ContMDiff.inl).mdifferentiableAt (by simp))
        (eM.contMDiff.mdifferentiableAt (by simp)),
      fun q => Manifold.Orientation.PreservesAt.comp
        (g := fun w => Sum.elim (glueL f g) (glueR f g) (Sum.inr w)) (p₂ _) (hN q)
        (((glueElim_spec f g).1.contMDiff.comp ContMDiff.inr).mdifferentiableAt (by simp))
        (eN.contMDiff.mdifferentiableAt (by simp))⟩

variable {k : Type x} [Field k] {C : SymMonBicat.{w, v, u}}
  {Z Z' : TQFT 3 (ModuleCat.{x} k)} {E : SymmetricMonoidalHomomorphism (BordismBicat 2) C}
  {Φ : EndMonoidal C.monoidal.tensorUnit.unit ⥤ ModuleCat.{x} k} [Φ.Monoidal]

/-- Two restrictions of one homomorphism, read through one functor, are isomorphic theories. -/
theorem nonempty_iso_of_isRestrictionOf (h : IsRestrictionOf Z E Φ)
    (h' : IsRestrictionOf Z' E Φ) : Nonempty (Z ≅ Z') := by
  obtain ⟨α, hn, hu, ht⟩ := h
  obtain ⟨β, hn', hu', ht'⟩ := h'
  let η : ∀ M : ClosedOrientedManifold 3, Z.obj M ≅ Z'.obj M := fun M =>
    (α M _ _ (preserves_closedCellDiffeomorph M)).symm ≪≫
      β M _ _ (preserves_closedCellDiffeomorph M)
  have indep : ∀ (M : ClosedOrientedManifold 3) f e he,
      (α M f e he).hom ≫ (η M).hom = (β M f e he).hom := fun M f e he => by
    obtain ⟨V, hV⟩ := exists_isCellOfBordism (cylinder M) e (closedCellDiffeomorph M) he
      (preserves_closedCellDiffeomorph M)
    have a := hn M M f _ e _ he (preserves_closedCellDiffeomorph M) (cylinder M) V hV
    have b := hn' M M f _ e _ he (preserves_closedCellDiffeomorph M) (cylinder M) V hV
    rw [show (Hom.mk (cylinder M) : M ⟶ M) = 𝟙 M from rfl, Z.map_id, Category.comp_id] at a
    rw [show (Hom.mk (cylinder M) : M ⟶ M) = 𝟙 M from rfl, Z'.map_id, Category.comp_id] at b
    rw [← a, ← b]
    simp [η]
  have nat : ∀ {M N : ClosedOrientedManifold 3} (w : M ⟶ N),
      Z.map w ≫ (η N).hom = (η M).hom ≫ Z'.map w := fun {M N} w => by
    obtain ⟨W, rfl⟩ := Hom.exists_rep w
    obtain ⟨V, hV⟩ := exists_isCellOfBordism W (closedCellDiffeomorph M) (closedCellDiffeomorph N)
      (preserves_closedCellDiffeomorph M) (preserves_closedCellDiffeomorph N)
    have a := hn M N _ _ _ _ (preserves_closedCellDiffeomorph M)
      (preserves_closedCellDiffeomorph N) W V hV
    have b := hn' M N _ _ _ _ (preserves_closedCellDiffeomorph M)
      (preserves_closedCellDiffeomorph N) W V hV
    rw [← Iso.inv_comp_eq] at a
    rw [← a]
    simp [η, ← b]
  refine ⟨InducedCategory.isoMk (LaxMonoidalFunctor.isoOfComponents η nat ?_ ?_)⟩
  · show ε Z.toFunctor ≫ (η (ClosedOrientedManifold.empty 3)).hom = ε Z'.toFunctor
    have : IsEmpty (ClosedOrientedManifold.empty 2).carrier := inferInstanceAs (IsEmpty Empty)
    have : IsEmpty (ClosedOrientedManifold.empty 3).carrier := inferInstanceAs (IsEmpty Empty)
    have : IsEmpty (show BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)
        from 𝟙_ (EndMonoidal (BordismBicat 2).monoidal.tensorUnit.unit)).carrier :=
      isEmpty_cylinder_carrier (ClosedOrientedManifold.empty 2)
    let e : (ClosedOrientedManifold.empty 3).carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯
        (show BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2) from
          𝟙_ (EndMonoidal (BordismBicat 2).monoidal.tensorUnit.unit)).carrier :=
      { toEquiv := Equiv.equivOfIsEmpty _ _
        contMDiff_toFun := fun p => isEmptyElim p
        contMDiff_invFun := fun p => isEmptyElim p }
    have a := hu e fun p => isEmptyElim p
    have b := hu' e fun p => isEmptyElim p
    rw [← a, Category.assoc]
    exact Eq.trans (congrArg (fun t => ε (OnceExtendedTFT.restriction E ⋙ Φ) ≫ t)
      (indep _ _ e fun p => isEmptyElim p)) b
  · intro M N
    show μ Z.toFunctor M N ≫ (η (M.sum N)).hom = ((η M).hom ⊗ₘ (η N).hom) ≫ μ Z'.toFunctor M N
    obtain ⟨e, he, el, er⟩ := exists_diffeomorph_glue (closedCellDiffeomorph M)
      (closedCellDiffeomorph N) (preserves_closedCellDiffeomorph M)
      (preserves_closedCellDiffeomorph N)
    have a := ht M N _ _ _ _ (preserves_closedCellDiffeomorph M)
      (preserves_closedCellDiffeomorph N) e he el er
    have b := ht' M N _ _ _ _ (preserves_closedCellDiffeomorph M)
      (preserves_closedCellDiffeomorph N) e he el er
    refine (cancel_epi ((α M _ _ (preserves_closedCellDiffeomorph M)).hom ⊗ₘ
      (α N _ _ (preserves_closedCellDiffeomorph N)).hom)).1 ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (η (M.sum N)).hom) a.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (fun t => μ (OnceExtendedTFT.restriction E ⋙ Φ)
        (closedCell M) (closedCell N) ≫ t) (indep _ _ e he)).trans (b.trans ?_))))
    simp [η]

end HandleCalculus
