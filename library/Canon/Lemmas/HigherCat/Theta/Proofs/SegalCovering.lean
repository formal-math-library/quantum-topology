import Canon.HigherCat.Duals
import Canon.Lemmas.AlgebraicTopology.Theta.Proofs.SegalRealization
import Canon.Lemmas.HigherCat.CoherentRan
import Canon.Lemmas.HigherCat.CoherentReindexEquivalence
import Canon.Lemmas.HigherCat.Theta.Dictionary
import Canon.Lemmas.HigherCat.Theta.Proofs.Cover
import Canon.Lemmas.HigherCat.Theta.Proofs.EqualLabels
import Canon.Lemmas.HigherCat.VertexFibre

/-!
# Segal coverings and `n`-fold Segal spaces

Let a shape `T` of `Θ_N` be covered by two shapes. Then homotopy coherent transformations from the
nerve of `T` to an `N`-fold Segal space are determined, up to homotopy, by their restrictions to the
nerves of the two shapes.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace HigherCat

open CategoryTheory.Theta

section Range

variable {D : Type} [SmallCategory D] {A P : D ⥤ Type u} {G : D ⥤ SSet.{u}}

/-- Restriction along a monomorphism is restriction to its image. -/
theorem isWeakEquivalence_res_of_range (f : A ⟶ P) [Mono f] {U : Subfunctor P}
    (hU : Subfunctor.range f = U) (h : IsWeakEquivalence (coherentNat.res U.ι G)) :
    IsWeakEquivalence (coherentNat.res f G) := by
  subst hU
  have := coherentNat.isIso_res (G := G) (Subfunctor.toRange f)
  exact h.comp (isWeakEquivalence_of_isIso (coherentNat.res (Subfunctor.toRange f) G))

/-- Restriction to everything is an isomorphism. -/
theorem isWeakEquivalence_res_of_eq_top {U : Subfunctor P} (hU : U = ⊤) :
    IsWeakEquivalence (coherentNat.res U.ι G) := by
  subst hU
  have := coherentNat.isIso_res (G := G) (⊤ : Subfunctor P).ι
  exact isWeakEquivalence_of_isIso _

/-- A pullback square of inclusions gives a homotopy pullback square of restrictions, if the two
smaller diagrams generate the largest one. -/
theorem isHomotopyPullback_res {P₁ P₂ P₃ : D ⥤ Type u} {a : P₁ ⟶ P₂} {b : P₁ ⟶ P₃} {f : P₂ ⟶ P}
    {g : P₃ ⟶ P} [Mono a] [Mono f] [Mono g] (w : a ≫ f = b ≫ g)
    (hp : ∀ d (y : P₂.obj d) (z : P₃.obj d), f.app d y = g.app d z → ∃ x, a.app d x = y)
    (hK : ∀ d, SSet.KanComplex (G.obj d)) (h : IsWeakEquivalence
      (coherentNat.res (Subfunctor.range f ⊔ Subfunctor.range g).ι G)) :
    IsHomotopyPullback (coherentNat.res f G) (coherentNat.res g G) (coherentNat.res a G)
      (coherentNat.res b G) := by
  have hr : Subfunctor.range (a ≫ f) = Subfunctor.range f ⊓ Subfunctor.range g := by
    refine le_antisymm (le_inf (Subfunctor.range_comp_le a f)
      (w ▸ Subfunctor.range_comp_le b g)) ?_
    rintro d _ ⟨⟨y, rfl⟩, ⟨z, hz⟩⟩
    obtain ⟨x, rfl⟩ := hp d y z hz.symm
    exact ⟨x, rfl⟩
  let e := Subfunctor.lift (a ≫ f) hr.le
  have he : IsIso e := by
    have : ∀ d, IsIso (e.app d) := fun d => (isIso_iff_bijective _).2 ⟨fun x y h => ?_, fun x => ?_⟩
    · exact NatIso.isIso_of_isIso_app _
    · exact (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app (a ≫ f)).1 inferInstance d)
        (congrArg Subtype.val h)
    · obtain ⟨y, hy⟩ := hr.ge d x.2
      exact ⟨y, Subtype.ext hy⟩
  have := coherentNat.isIso_res (G := G) e
  have := coherentNat.isIso_res (G := G) (Subfunctor.toRange f)
  have := coherentNat.isIso_res (G := G) (Subfunctor.toRange g)
  refine (isHomotopyPullback_iff_of_isWeakEquivalence h
    (isWeakEquivalence_of_isIso (inv (coherentNat.res (Subfunctor.toRange f) G)))
    (isWeakEquivalence_of_isIso (inv (coherentNat.res (Subfunctor.toRange g) G)))
    (isWeakEquivalence_of_isIso (inv (coherentNat.res e G))) ?_ ?_ ?_ ?_ ?_ ?_).2
    (coherentNat.isHomotopyPullback_res_sup hK (Subfunctor.range f) (Subfunctor.range g))
  · rw [IsIso.comp_inv_eq, ← coherentNat.res_comp, ← coherentNat.res_comp]
    rfl
  · rw [IsIso.comp_inv_eq, ← coherentNat.res_comp, ← coherentNat.res_comp]
    rfl
  · rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, ← coherentNat.res_comp, ← coherentNat.res_comp]
    rfl
  · rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, ← coherentNat.res_comp, ← coherentNat.res_comp]
    refine congrArg (coherentNat.res · G) ?_
    rw [← cancel_mono (Subfunctor.range g).ι]
    exact w.symm
  · rw [← coherentNat.res_comp, ← coherentNat.res_comp, w]
  · exact (coherentNat.isHomotopyPullback_res_sup hK _ _).w

end Range

/-- The index of an `(n+1)`-uple simplicial space, split in its first entry and the others. -/
abbrev splitIndex (n : ℕ) :
    SimplexCategoryᵒᵖ × (Fin n → SimplexCategory)ᵒᵖ ⥤ (Fin (n + 1) → SimplexCategory)ᵒᵖ :=
  (prodOpEquiv SimplexCategory).inverse ⋙ (consFunctor n).op

theorem unconsFunctor_comp_consFunctor (n : ℕ) : unconsFunctor n ⋙ consFunctor n = 𝟭 _ :=
  Functor.pi_ext _ _ fun i => Fin.cases rfl (fun _ => rfl) i

theorem isIso_reindex_splitIndex (n : ℕ) (F G : (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) :
    IsIso (coherentNat.reindex (splitIndex n) F G) :=
  isIso_reindex_of_inverse (splitIndex n)
    ((unconsFunctor n).op ⋙ (prodOpEquiv SimplexCategory).functor)
    (congrArg Functor.op (unconsFunctor_comp_consFunctor n)) rfl F G

/-- **Segal coverings are seen by `N`-fold Segal spaces.** -/
theorem isWeakEquivalence_res_segalCovering {N : ℕ} {C : NUpleSimplicialSpace.{u} N}
    (hC : IsNFoldSegal C) (hK : ∀ k, SSet.KanComplex (C.obj k)) {sq : Square (Theta N)}
    (hsq : IsSegalCovering sq) : IsWeakEquivalence (coherentNat.res
      (Subfunctor.range (thetaNerve.map.{u} sq.f₂₄) ⊔
        Subfunctor.range (thetaNerve.map sq.f₃₄)).ι C) := by
  induction N with
  | zero =>
    refine isWeakEquivalence_res_of_eq_top (top_le_iff.1 fun l y _ => .inl ⟨⟨?_⟩, ?_⟩)
    · exact (nonempty_hom _ _).some.op
    · exact ULift.ext _ _ (Quiver.Hom.unop_inj (hom_ext_zero _ _))
  | succ N ih =>
    set U := Subfunctor.range (thetaNerve.map.{u} sq.f₂₄) ⊔ Subfunctor.range (thetaNerve.map sq.f₃₄)
    have h₁ := isIso_reindex_splitIndex N (U.toFunctor ⋙ discrete) C
    have h₂ := isIso_reindex_splitIndex N (thetaNerve.{u} sq.X₄ ⋙ discrete) C
    refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso (coherentNat.reindex
      (splitIndex N) (U.toFunctor ⋙ discrete) C)) ?_
    rw [coherentNat.precomp_reindex]
    refine (isWeakEquivalence_of_isIso _).comp ?_
    change IsWeakEquivalence (coherentNat.res (Functor.whiskerLeft (splitIndex N) U.ι)
      (splitIndex N ⋙ C))
    have h₃ := coherentNat.isIso_res (G := splitIndex N ⋙ C) (splitNerveIso.{u} sq.X₄).hom
    refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso
      (coherentNat.res (splitNerveIso.{u} sq.X₄).hom (splitIndex N ⋙ C))) ?_
    change IsWeakEquivalence (coherentNat.res
      (Functor.whiskerLeft (splitIndex N) U.ι ≫ (splitNerveIso.{u} sq.X₄).hom) (splitIndex N ⋙ C))
    have hm : Mono (Functor.whiskerLeft (splitIndex N) U.ι) :=
      have : ∀ p, Mono ((Functor.whiskerLeft (splitIndex N) U.ι).app p) := fun p =>
        (mono_iff_injective _).2 Subtype.val_injective
      NatTrans.mono_of_mono_app _
    refine isWeakEquivalence_res_of_range _ (U := labelledSimplices.part
      ((baseMap sq.f₂₄).toOrderHom 0) ((baseMap sq.f₂₄).toOrderHom (Fin.last _))
        (labelImage sq.f₂₄) ⊔
        labelledSimplices.part ((baseMap sq.f₃₄).toOrderHom 0)
          ((baseMap sq.f₃₄).toOrderHom (Fin.last _)) (labelImage sq.f₃₄)) ?_ ?_
    · rw [← range_map_comp_splitNerveIso hsq.2.2.2.1, ← range_map_comp_splitNerveIso hsq.2.2.2.2.1]
      ext p x
      constructor
      · rintro ⟨⟨_, ⟨y, rfl⟩ | ⟨y, rfl⟩⟩, rfl⟩
        exacts [.inl ⟨y, rfl⟩, .inr ⟨y, rfl⟩]
      · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
        exacts [⟨⟨_, .inl ⟨y, rfl⟩⟩, rfl⟩, ⟨⟨_, .inr ⟨y, rfl⟩⟩, rfl⟩]
    · refine labelledSimplices.isWeakEquivalence_res_sup_part (G := splitIndex N ⋙ C)
        (fun _ => hK _) (fun e => hC.isSegalSpace_curry_comp_evaluation e)
        (fun v hv => vertex_mem_interval hsq.1 hv) (edge_mem_interval hsq.1)
        (nonempty_labelImage_inf hsq.1) (fun i hi => labelImage_eq_top_of_isPushout hsq.1 fun h =>
          hi ((surjective_comp_edge_iff _ i).1 h)) (fun i hi => labelImage_eq_top_of_isPushout
            hsq.1.flip fun h => hi ((surjective_comp_edge_iff _ i).1 h)) fun i k => ?_
      by_cases h₂ : Function.Surjective (baseMap sq.f₂₄ ≫ (edge sq.X₄ i).1).toOrderHom
      · by_cases h₃ : Function.Surjective (baseMap sq.f₃₄ ≫ (edge sq.X₄ i).1).toOrderHom
        · rw [labelImage_eq_range sq.f₂₄ (d := ⟨_, h₂⟩) rfl,
            labelImage_eq_range sq.f₃₄ (d := ⟨_, h₃⟩) rfl]
          have h₁ := surjective_of_both hsq.1 _ h₂ h₃
          have := ih (C := C.curry.obj k) (hC.curry_obj k.unop) (fun _ => hK _)
            (hsq.label (e₁ := ⟨_, h₁⟩) (e₂ := ⟨_, h₂⟩) (e₃ := ⟨_, h₃⟩) rfl
              (congrArg (· ≫ (edge sq.X₄ i).1) (congrArg baseMap hsq.1.w)).symm rfl rfl)
          have hG : Prod.sectR k _ ⋙ splitIndex N ⋙ C = C.curry.obj k := rfl
          rw [hG]
          exact this
        · rw [labelImage_eq_top sq.f₃₄ h₃, sup_top_eq]
          exact isWeakEquivalence_res_of_eq_top rfl
      · rw [labelImage_eq_top sq.f₂₄ h₂, top_sup_eq]
        exact isWeakEquivalence_res_of_eq_top rfl

theorem mono_thetaNerve_map {N : ℕ} {S T : Theta N} {f : S ⟶ T} (hf : inert N f) :
    Mono (thetaNerve.map.{u} f) := by
  have := mono_of_inert hf
  have : ∀ l, Mono ((thetaNerve.map.{u} f).app l) := fun l => (mono_iff_injective _).2 fun x y h =>
    ULift.ext _ _ (Quiver.Hom.unop_inj ((cancel_mono f).1 (congrArg (fun z => z.down.unop) h)))
  exact NatTrans.mono_of_mono_app _

/-- **The presheaf on `Θ_N` of an `N`-fold Segal space** carries Segal coverings to homotopy
pullback squares. -/
theorem isHomotopyPullback_coherentRan {N : ℕ} {C : NUpleSimplicialSpace.{u} N}
    (hC : IsNFoldSegal C) (hK : ∀ k, SSet.KanComplex (C.obj k)) {sq : Square (Theta N)}
    (hsq : IsSegalCovering sq) :
    IsHomotopyPullback ((coherentRan (fromMultisimplex N).op C).map sq.f₂₄.op)
      ((coherentRan (fromMultisimplex N).op C).map sq.f₃₄.op)
      ((coherentRan (fromMultisimplex N).op C).map sq.f₁₂.op)
      ((coherentRan (fromMultisimplex N).op C).map sq.f₁₃.op) := by
  have := mono_thetaNerve_map.{u} hsq.2.1
  have := mono_thetaNerve_map.{u} hsq.2.2.2.1
  have := mono_thetaNerve_map.{u} hsq.2.2.2.2.1
  refine isHomotopyPullback_res (a := thetaNerve.map sq.f₁₂) (b := thetaNerve.map sq.f₁₃)
    (f := thetaNerve.map sq.f₂₄) (g := thetaNerve.map sq.f₃₄) ?_ (fun l y z h => ?_) hK
      (isWeakEquivalence_res_segalCovering hC hK hsq)
  · ext l x
    exact ULift.ext _ _ (Quiver.Hom.unop_inj ((Category.assoc _ _ _).trans
      ((congrArg (x.down.unop ≫ ·) sq.fac).trans (Category.assoc _ _ _).symm)))
  · have hl := hsq.isPullback.lift_fst y.down.unop z.down.unop
      (congrArg (fun v => v.down.unop) h)
    exact ⟨⟨(hsq.isPullback.lift _ _ _).op⟩, ULift.ext _ _ (Quiver.Hom.unop_inj hl)⟩

/-- The presheaf of spaces on `Θ_N` of an `N`-fold Segal space is a Segal sheaf. -/
theorem isSegalSheaf_coherentRan {N : ℕ} {C : NUpleSimplicialSpace.{u} N} (hC : IsNFoldSegal C)
    (hK : ∀ k, SSet.KanComplex (C.obj k)) :
    IsSegalSheaf (coherentRan (fromMultisimplex N).op C ⋙ SSet.toTop.{u}) := by
  have hF : ∀ T, SSet.KanComplex ((coherentRan (fromMultisimplex N).op C).obj T) := fun _ =>
    coherentNat.kanComplex_of_kanComplex hK
  exact isSegalSheaf_toTop_of_isWeakEquivalence_lift hF fun sq hsq =>
    (isHomotopyPullback_coherentRan hC hK hsq).isWeakEquivalence_lift

end HigherCat
