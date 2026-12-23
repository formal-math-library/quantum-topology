import Canon.Lemmas.HigherCat.TwoFold.Rules
import Canon.Lemmas.HigherCat.HomotopyPullback

/-!
# Horizontal composites of invertible 2-morphisms

In a complete 2-fold Segal space a composable pair of invertible 2-morphisms is, up to paths, a
pair of identities: the levels `(2, 0)` and `(2, 1)` are homotopy fibre products of the levels
`(1, 0)` and `(1, 1)` over `(0, 0)` and `(0, 1)`, the degeneracy `(0, 0) → (0, 1)` is a weak
equivalence by globularity, and `(1, 0)` is the space of invertible arrows of the vertical line
at `1` by completeness.

## Main results

* `HigherCat.isWeakEquivalence_map_of_isEssentiallyConstant`: every map of levels of an
  essentially constant n-uple simplicial space is a weak equivalence.
* `HigherCat.TwoFold.invVert_horFace_one`: a horizontal composite of two invertible 2-morphisms
  is invertible.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

universe u

namespace HigherCat

/-- Every map of levels of an essentially constant n-uple simplicial space is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_map_of_isEssentiallyConstant {n : ℕ}
    {X : NUpleSimplicialSpace.{u} n} (h : IsEssentiallyConstant X)
    {k l : Fin n → SimplexCategory} (f : k ⟶ l) : IsWeakEquivalence (X.map f.op) := by
  refine IsWeakEquivalence.of_comp_left (h l) ?_
  have e : f ≫ toZero l = toZero k := funext fun _ => Subsingleton.elim _ _
  rw [← X.map_comp, ← op_comp, e]
  exact h k

/-- Let a square of Kan complexes map to another one, both squares being homotopy pullbacks, by
a weak equivalence on the base and, on the two equal corners, by a weak equivalence onto a
simplicial subset.  Then a vertex of the second total space whose two images lie in that subset
comes from the first total space up to paths. -/
theorem exists_π₀_mk_app_eq_of_isHomotopyPullback {W₀ A₀ Z₀ W K Z : SSet.{u}}
    [SSet.KanComplex A₀] [SSet.KanComplex Z₀] [SSet.KanComplex K] [SSet.KanComplex Z]
    {a₀ b₀ : W₀ ⟶ A₀} {f₀ g₀ : A₀ ⟶ Z₀} {a b : W ⟶ K} {f g : K ⟶ Z}
    (h₀ : IsHomotopyPullback a₀ b₀ f₀ g₀) (h : IsHomotopyPullback a b f g)
    {S : K.Subcomplex} [SSet.KanComplex (S : SSet.{u})] {φ : A₀ ⟶ (S : SSet.{u})}
    (hφ : IsWeakEquivalence φ) {γ : Z₀ ⟶ Z} (hγ : IsWeakEquivalence γ) {ω : W₀ ⟶ W}
    (ha : a₀ ≫ φ ≫ S.ι = ω ≫ a) (hb : b₀ ≫ φ ≫ S.ι = ω ≫ b)
    (hf : f₀ ≫ γ = φ ≫ S.ι ≫ f) (hg : g₀ ≫ γ = φ ≫ S.ι ≫ g) {t : W _⦋0⦌}
    (hta : a.app (op ⦋0⦌) t ∈ S.obj (op ⦋0⦌)) (htb : b.app (op ⦋0⦌) t ∈ S.obj (op ⦋0⦌)) :
    ∃ y : W₀ _⦋0⦌, SSet.π₀.mk (ω.app (op ⦋0⦌) y) = SSet.π₀.mk t := by
  let ψ := hoPullback.map (f := S.ι ≫ f) (g := S.ι ≫ g) (f' := f) (g' := g) S.ι S.ι (𝟙 Z)
    (Category.comp_id _) (Category.comp_id _)
  let q : Δ[0] ⟶ hoPullback f g := SSet.const t ≫ hoPullback.lift h.w
  let ct : ∀ (e : K _⦋0⦌), e ∈ S.obj (op ⦋0⦌) → (Δ[0] ⟶ (S : SSet.{u})) := fun e he =>
    SSet.const (⟨e, he⟩ : (S : SSet.{u}) _⦋0⦌)
  have hct : ∀ (e : K _⦋0⦌) (he : e ∈ S.obj (op ⦋0⦌)), ct e he ≫ S.ι = SSet.const e :=
    fun e he => SSet.const_comp _ _
  let q' : Δ[0] ⟶ hoPullback (S.ι ≫ f) (S.ι ≫ g) :=
    hoPullback.mk (ct _ hta) (ct _ htb) (q ≫ hoPullback.path _ _)
      (by rw [reassoc_of% (hct _ hta), Category.assoc, ← hoPullback.condition₀, Category.assoc,
        hoPullback.lift_fst_assoc, SSet.const_comp, SSet.const_comp]; rfl)
      (by rw [reassoc_of% (hct _ htb), Category.assoc, ← hoPullback.condition₁, Category.assoc,
        hoPullback.lift_snd_assoc, SSet.const_comp, SSet.const_comp]; rfl)
  have hq' : q' ≫ ψ = q := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hoPullback.map_fst, hoPullback.mk_fst_assoc, hct, Category.assoc,
        hoPullback.lift_fst, SSet.const_comp]
    · rw [Category.assoc, hoPullback.map_snd, hoPullback.mk_snd_assoc, hct, Category.assoc,
        hoPullback.lift_snd, SSet.const_comp]
    · rw [Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc]
      exact (congrArg (fun η => (q ≫ hoPullback.path f g) ≫ η)
        ((ihom (Δ[1] : SSet.{u})).map_id Z)).trans (Category.comp_id _)
  have hl : hoPullback.lift h₀.w ≫ hoPullback.map φ φ γ hf hg ≫ ψ =
      ω ≫ hoPullback.lift h.w := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp only [ψ, Category.assoc, hoPullback.map_fst, hoPullback.map_fst_assoc,
        hoPullback.lift_fst, hoPullback.lift_fst_assoc, ha]
    · simp only [ψ, Category.assoc, hoPullback.map_snd, hoPullback.map_snd_assoc,
        hoPullback.lift_snd, hoPullback.lift_snd_assoc, hb]
    · simp only [ψ, Category.assoc, hoPullback.map_path, hoPullback.map_path_assoc,
        Category.id_comp, hoPullback.lift_eq_mk, hoPullback.mk_path,
        hoPullback.mk_path_assoc, pathSpace.const_map,
        pathSpace.const_map_assoc, reassoc_of% hf, reassoc_of% ha]
  obtain ⟨c, hc⟩ := (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hφ hφ hγ hf hg
    ).bijective_mapπ₀.2 (SSet.π₀.mk (SSet.yonedaEquiv q'))
  obtain ⟨y, hy⟩ := h₀.isWeakEquivalence_lift.bijective_mapπ₀.2 c
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
  refine ⟨y, h.isWeakEquivalence_lift.bijective_mapπ₀.1 ?_⟩
  have e := congrArg (SSet.mapπ₀ ψ) hc
  rw [← hy, SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine Eq.trans (congrArg SSet.π₀.mk ?_) (e.trans (congrArg SSet.π₀.mk ?_))
  · exact (congrArg (fun η => η.app (op ⦋0⦌) y) hl).symm
  · rw [← SSet.yonedaEquiv_comp, hq', SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

namespace TwoFold

variable {X : NUpleSimplicialSpace.{u} (1 + 1)}

/-- Globularity: along the vertical line at `0` every map of levels is a weak equivalence. -/
theorem isWeakEquivalence_vertLine_zero_map (hX : IsCompleteNFoldSegal X)
    {c c' : SimplexCategory} (f : c ⟶ c') :
    IsWeakEquivalence (((vertLine 0).op ⋙ X).map f.op) := by
  have e : vertLine 0 ⋙ freezeFunctor 0 (index 0 0) = vertLine 0 :=
    Functor.pi_ext _ _ fun i => by fin_cases i <;> rfl
  have h := isWeakEquivalence_map_of_isEssentiallyConstant (hX.1.2 0 (index 0 0))
    ((vertLine 0).map f)
  change IsWeakEquivalence (((vertLine 0 ⋙ freezeFunctor 0 (index 0 0)).op ⋙ X).map f.op) at h
  rwa [e] at h

/-- A cell of the level `(2, 1)` whose two short sides are invertible vertical arrows is an
invertible vertical arrow. -/
theorem isInvertible_vertLine_two (hX : IsCompleteNFoldSegal X)
    (t : (((vertLine 2).op ⋙ X) _⦋1⦌) _⦋0⦌)
    (h₂ : IsInvertible ((vertLine 1).op ⋙ X)
      ((SimplicialObject.δ ((horLine 1).op ⋙ X) (2 : Fin 3)).app (op ⦋0⦌) t))
    (h₀ : IsInvertible ((vertLine 1).op ⋙ X)
      ((SimplicialObject.δ ((horLine 1).op ⋙ X) (0 : Fin 3)).app (op ⦋0⦌) t)) :
    IsInvertible ((vertLine 2).op ⋙ X) t := by
  let Y₀ : SimplicialObject SSet.{u} := (horLine 0).op ⋙ X
  let Y₁ : SimplicialObject SSet.{u} := (horLine 1).op ⋙ X
  let V : ℕ → SimplicialObject SSet.{u} := fun a => (vertLine a).op ⋙ X
  have k₀ := (isSegalSpace_horLine hX 0).1
  have k₁ := (isSegalSpace_horLine hX 1).1
  have : SSet.KanComplex ((V 1) _⦋0⦌) := k₀ 1
  have : SSet.KanComplex ((V 0) _⦋0⦌) := k₀ 0
  have : SSet.KanComplex ((V 1) _⦋1⦌) := k₁ 1
  have : SSet.KanComplex ((V 0) _⦋1⦌) := k₁ 0
  have : SSet.KanComplex (invSpace (V 1) : SSet.{u}) :=
    kanComplex_invSpace (isCompleteSegalSpace_vertLine hX 1).1.1
  have mem : ∀ e : ((V 1) _⦋1⦌) _⦋0⦌, IsInvertible (V 1) e →
      e ∈ (invSpace (V 1)).obj (op ⦋0⦌) := fun e he i => by
    have : SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 _ := Subsingleton.elim _ _
    simpa [this] using he
  have nat : ∀ {a a' : ℕ} (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌),
      Y₀.map f.op ≫ (V a').σ (0 : Fin 1) = (V a).σ (0 : Fin 1) ≫ Y₁.map f.op := fun f => by
    refine (X.map_comp _ _).symm.trans ((congrArg X.map (Quiver.Hom.unop_inj ?_)).trans
      (X.map_comp _ _))
    refine ((cellIndexFunctor 1 (1 + 1)).map_comp _ _).symm.trans
      ((congrArg (cellIndexFunctor 1 (1 + 1)).map (Prod.ext ?_ ?_)).trans
        ((cellIndexFunctor 1 (1 + 1)).map_comp _ _))
    · exact (Category.id_comp f).trans (Category.comp_id f).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  have hι : toInvSpace (V 1) ≫ (invSpace (V 1)).ι = (V 1).σ 0 :=
    SSet.Subcomplex.lift_ι _ _
  obtain ⟨y, hy⟩ := exists_π₀_mk_app_eq_of_isHomotopyPullback (A₀ := (V 1) _⦋0⦌)
    (Z₀ := (V 0) _⦋0⦌) (K := (V 1) _⦋1⦌) (Z := (V 0) _⦋1⦌)
    (SegalComposition.isHomotopyPullback_face (isSegalSpace_horLine hX 0))
    (SegalComposition.isHomotopyPullback_face (isSegalSpace_horLine hX 1))
    (S := invSpace (V 1)) (isCompleteSegalSpace_vertLine hX 1).2
    (isWeakEquivalence_vertLine_zero_map hX (SimplexCategory.σ (0 : Fin 1)))
    (ω := (V 2).σ (0 : Fin 1))
    ((congrArg (fun η => Y₀.map (SimplexCategory.δ (2 : Fin 3)).op ≫ η) hι).trans (nat _))
    ((congrArg (fun η => Y₀.map (SimplexCategory.δ (0 : Fin 3)).op ≫ η) hι).trans (nat _))
    ((nat (SimplexCategory.δ (0 : Fin 2))).trans
      ((congrArg (fun η => η ≫ Y₁.map (SimplexCategory.δ (0 : Fin 2)).op) hι.symm).trans
        (Category.assoc _ _ _)))
    ((nat (SimplexCategory.δ (1 : Fin 2))).trans
      ((congrArg (fun η => η ≫ Y₁.map (SimplexCategory.δ (1 : Fin 2)).op) hι.symm).trans
        (Category.assoc _ _ _)))
    (t := t) (mem _ h₂) (mem _ h₀)
  exact (isInvertible_congr_of_π₀_mk_eq (isCompleteSegalSpace_vertLine hX 2).1.1 hy).1
    (isInvertible_degenerate (V 2) y)

variable {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1)}
  {Z : (symmMonoidalFun A C).Obj}

/-- A horizontal composite of two invertible 2-morphisms is invertible. -/
theorem invVert_horFace_one (hC : IsSymmetricMonoidalComplete C) (t : Cell A 1 2 1)
    (h₂ : InvVert C Z (t.horFace 2)) (h₀ : InvVert C Z (t.horFace 0)) :
    InvVert C Z (t.horFace 1) := by
  refine invVert_reindex hC _ ?_
  exact isInvertible_vertLine_two (hC.2 _) (value C Z t)
    ((invVert_iff_of_valueClass hC (valueClass_reindex C Z _ _ t)).1 h₂)
    ((invVert_iff_of_valueClass hC (valueClass_reindex C Z _ _ t)).1 h₀)

end TwoFold

end HigherCat
