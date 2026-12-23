import Canon.Lemmas.InfinityCat.CommaInitial
import Canon.Lemmas.InfinityCat.InitialSectionAnodyne
import Canon.Lemmas.InfinityCat.PrLLimits.InitialOver
import Canon.Lemmas.InfinityCat.PrRLimits.LocalTerminal

/-!
# The edges that test locality in a pullback of comma objects

Let `f : C ⟶ D` and `f' : C ⟶ D'` preserve an initial object, and `M` be the pullback over `C` of
the arrows out of their values.  The pairs of identity arrows are initial over `C`, the arrows
`f ∅ ⟶ d` paired with the identity of `f' ∅` are initial over `D`, and a transformation from the
second, at `d = f x`, to the first tests whether the arrow of an object of `M` is terminal.  Both
ends are sections with relatively initial values, so they keep colimit cocones.

## Main results

* `InfinityCat.IsColimitCocone.map_section`: sections with relatively initial values.
* `InfinityCat.exists_testTransformation`: the transformation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {C D D' M : SSet.{u}}

/-- A section with values initial over its projection carries colimit cocones to colimit
cocones. -/
theorem IsColimitCocone.map_section {K Z : SSet.{u}} {p : Z ⟶ C} (s : C ⟶ Z) (hs : s ≫ p = 𝟙 C)
    (hinit : ∀ x, IsInitialOver p (s.app _ x)) {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌}
    (hh : IsColimitCocone h x) : IsColimitCocone (h ≫ s) (s.app _ x) :=
  hh.map_of_correspondence p (𝟙 Z) s hs (Category.comp_id s) hinit fun z =>
    ⟨z, rfl, fun _ σ τ hστ _ => ⟨τ, by rw [← hστ, Category.comp_id], Category.comp_id τ⟩⟩

/-- An edge whose simplex is degenerate has an invertible class. -/
theorem isIso_homMk_of_degenerate {a b : D _⦋0⦌} (ε : Edge a b) {d : D _⦋0⦌}
    (h : ε.edge = D.σ 0 d) : IsIso (HomotopyCategory.homMk ε.toTruncated) := by
  obtain rfl : a = d := ε.src_eq.symm.trans ((congrArg _ h).trans
    (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) d))
  obtain rfl : b = a := ε.tgt_eq.symm.trans ((congrArg _ h).trans
    (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) a))
  obtain rfl : ε = Edge.id _ := Edge.ext h
  exact (congrArg IsIso (HomotopyCategory.homMk_id (V := (truncation 2).obj D) _)).mpr
    inferInstance

/-- The arrow of an identity arrow is invertible. -/
theorem isIso_arrowsFromEdge_idArrow {f : C ⟶ D} (x : C _⦋0⦌) :
    IsIso (HomotopyCategory.homMk
      (arrowsFromEdge ((arrowsFrom.idArrow f).app _ x)).toTruncated) := by
  have e : (arrowsFromEdge ((arrowsFrom.idArrow f).app _ x)).edge = D.σ 0 (f.app _ x) := by
    rw [arrowsFromEdge_edge, vertexArrow_app, arrowsFrom.homotopy_idArrow, arrowAt_eq]
    exact (NatTrans.naturality_apply f _ x).trans
      (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => D.map φ.op (f.app _ x)) (Subsingleton.elim _ _))
  exact isIso_homMk_of_degenerate _ e

variable {f : C ⟶ D} {f' : C ⟶ D'} {a : M ⟶ arrowsFrom f} {b : M ⟶ arrowsFrom f'}

/-- **The test transformation.**  Its ends keep the colimit cocones that `f` keeps, and its
component at every object is locality data there. -/
theorem exists_testTransformation [Quasicategory D] [Quasicategory D']
    (sq : IsPullback a b (arrowsFrom.base f) (arrowsFrom.base f')) {x₀ : C _⦋0⦌}
    (h₀ : IsStronglyInitial x₀) (hf₀ : IsStronglyInitial (f.app _ x₀)) :
    ∃ (T : C ⊗ Δ[1] ⟶ M) (w : ∀ x, LocalityData a x),
      (∀ x, SSet.yonedaEquiv.symm (w x).edge.edge = lift (SSet.const x) (𝟙 Δ[1]) ≫ T) ∧
      (∀ k, IsInitialOver a (T.app _ k)) ∧ T ≫ a ≫ arrowsFrom.π f = fst _ _ ≫ f ∧
      ∀ (K : SSet.{u}) (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌), IsColimitCocone h x →
        IsColimitCocone (h ≫ f) (f.app _ x) →
          IsColimitCocone (h ≫ ι₀ ≫ T) ((ι₀ ≫ T).app _ x) ∧
            IsColimitCocone (h ≫ ι₁ ≫ T) ((ι₁ ≫ T).app _ x) := by
  let Φ : C ⟶ M := sq.lift (arrowsFrom.idArrow f) (arrowsFrom.idArrow f')
    (by rw [arrowsFrom.idArrow_base, arrowsFrom.idArrow_base])
  have hΦbase : Φ ≫ a ≫ arrowsFrom.base f = 𝟙 C := by
    rw [← Category.assoc, sq.lift_fst, arrowsFrom.idArrow_base]
  have hΦa : ∀ x : C _⦋0⦌, a.app _ (Φ.app _ x) = (arrowsFrom.idArrow f).app _ x := fun x =>
    congrArg (fun φ : C ⟶ _ => φ.app _ x) (sq.lift_fst _ _ _)
  have hΦb : ∀ x : C _⦋0⦌, b.app _ (Φ.app _ x) = (arrowsFrom.idArrow f').app _ x := fun x =>
    congrArg (fun φ : C ⟶ _ => φ.app _ x) (sq.lift_snd _ _ _)
  have hΦainit : ∀ x, IsInitialOver a (Φ.app _ x) := fun x =>
    IsInitialOver.of_isPullback sq (by rw [hΦb]; exact arrowsFrom.isInitialOver_base_idArrow x)
  have hΦinit : ∀ x, IsInitialOver (a ≫ arrowsFrom.base f) (Φ.app _ x) := fun x =>
    (hΦainit x).comp
      (by rw [hΦa]; exact arrowsFrom.isInitialOver_base_idArrow x)
  -- the objects initial over `D`
  have hn : ∀ d : D _⦋0⦌, ∃ n : M _⦋0⦌, (a ≫ arrowsFrom.π f).app _ n = d ∧
      IsInitialOver a n ∧ IsInitialOver (a ≫ arrowsFrom.π f) n := fun d => by
    obtain ⟨σ, hσ₀, hσ₁⟩ := exists_boundary_one (f.app _ x₀) d
    obtain ⟨E⟩ := (boundary_one_extension_iff σ).1 (hf₀ 0 σ hσ₀)
    let e : Edge (f.app _ x₀) d := Edge.mk E.edge (E.src_eq.trans hσ₀) (E.tgt_eq.trans hσ₁)
    let v : (arrowsFrom f) _⦋0⦌ := arrowVertex x₀ e.edge e.src_eq
    let v' : (arrowsFrom f') _⦋0⦌ := (arrowsFrom.idArrow f').app _ x₀
    have hv : (arrowsFrom.base f).app _ v = x₀ := base_arrowVertex _ _ _
    have hv' : (arrowsFrom.base f').app _ v' = x₀ :=
      congrArg (fun φ : C ⟶ C => φ.app _ x₀) arrowsFrom.idArrow_base
    let n : M _⦋0⦌ := SSet.yonedaEquiv (sq.lift (SSet.yonedaEquiv.symm v)
      (SSet.yonedaEquiv.symm v') (SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, hv, hv'])))
    have hna : a.app _ n = v := by
      rw [← SSet.yonedaEquiv_comp, sq.lift_fst, Equiv.apply_symm_apply]
    have hnb : b.app _ n = v' := by
      rw [← SSet.yonedaEquiv_comp, sq.lift_snd, Equiv.apply_symm_apply]
    have hna' : IsInitialOver a n := IsInitialOver.of_isPullback sq
      (by rw [hnb]; exact arrowsFrom.isInitialOver_base_idArrow x₀)
    refine ⟨n, ?_, hna', hna'.comp
      (by
        rw [hna]
        exact arrowsFrom.isInitialOver_π_of_isStronglyInitial (by rwa [hv]) (by rwa [hv]))⟩
    change (arrowsFrom.π f).app _ (a.app _ n) = d
    rw [hna, π_app_eq, vertexArrow_arrowVertex]
    exact e.tgt_eq
  choose n hn hna hninit using hn
  obtain ⟨N, hN, hNn⟩ := IsInitialOver.exists_section n hn hninit
  have hNinit : ∀ d, IsInitialOver (a ≫ arrowsFrom.π f) (N.app _ d) := fun d =>
    (hNn d).symm ▸ hninit d
  have hΦπ : Φ ≫ a ≫ arrowsFrom.π f = f := by
    rw [← Category.assoc, sq.lift_fst, arrowsFrom.idArrow_π]
  obtain ⟨H, hH, hHπ⟩ := exists_cylinder_of_isInitialOver (π := a ≫ arrowsFrom.π f)
    ![f ≫ N, Φ] (snd _ _ ≫ f) (fun ε => by
      rw [lift_snd_assoc, Category.id_comp]
      fin_cases ε
      · exact (Eq.trans (Category.assoc _ _ _) (by rw [hN, Category.comp_id])).symm
      · exact hΦπ.symm)
    (fun x => hNinit (f.app _ x))
  let T : C ⊗ Δ[1] ⟶ M := lift (snd _ _) (fst _ _) ≫ H
  have hT₀ : ι₀ ≫ T = f ≫ N := (hH 0 : _)
  have hT₁ : ι₁ ≫ T = Φ := (hH 1 : _)
  let comp : C _⦋0⦌ → (Δ[1] ⟶ M) := fun x => lift (SSet.const x) (𝟙 Δ[1]) ≫ T
  have hsrc : ∀ x, M.δ 1 (SSet.yonedaEquiv (comp x)) = (ι₀ ≫ T).app _ x := fun x => by
    refine (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans ?_
    exact congrArg (T.app _) (Prod.ext (const_app_vertex (X := (Δ[0 + 1] : SSet.{u})) x _)
      (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl))
  have htgt : ∀ x, M.δ 0 (SSet.yonedaEquiv (comp x)) = (ι₁ ≫ T).app _ x := fun x => by
    refine (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans ?_
    exact congrArg (T.app _) (Prod.ext (const_app_vertex (X := (Δ[0 + 1] : SSet.{u})) x _)
      (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl))
  refine ⟨T, fun x =>
    { src := (ι₀ ≫ T).app _ x
      tgt := (ι₁ ≫ T).app _ x
      edge := Edge.mk (SSet.yonedaEquiv (comp x)) (hsrc x) (htgt x)
      isInitialOver_src := ?_
      isInitialOver_tgt := ?_
      base_tgt := ?_
      isIso_arrow := ?_
      isIso_target := ?_ }, fun x => Equiv.symm_apply_apply _ _, fun k => ?_, ?_,
    fun K h x hh hf => ?_⟩
  · rw [hT₀]; exact hNinit _
  · rw [hT₁]; exact hΦinit x
  · rw [hT₁]
    exact congrArg (fun φ : C ⟶ C => φ.app _ x) hΦbase
  · rw [hT₁, hΦa]
    exact isIso_arrowsFromEdge_idArrow x
  · have e : (a ≫ arrowsFrom.π f).app _ (SSet.yonedaEquiv (comp x)) = D.σ 0 (f.app _ x) := by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, hHπ, ← Category.assoc,
        comp_lift, lift_snd, lift_fst, lift_snd_assoc, const_comp]
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => D.map φ.op (f.app _ x)) (Subsingleton.elim _ _)
    exact isIso_homMk_of_degenerate _ e
  · obtain ⟨x, i⟩ := k
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases i
    · have h : T.app _ (x, stdSimplex.obj₀Equiv.symm 0) = N.app _ (f.app _ x) :=
        congrArg (fun φ : C ⟶ M => φ.app _ x) hT₀
      exact h.symm ▸ (hNn _).symm ▸ hna _
    · have h : T.app _ (x, stdSimplex.obj₀Equiv.symm 1) = Φ.app _ x :=
        congrArg (fun φ : C ⟶ M => φ.app _ x) hT₁
      exact h.symm ▸ hΦainit x
  · rw [Category.assoc, hHπ, lift_snd_assoc]
  · rw [hT₀, hT₁, ← Category.assoc]
    exact ⟨hf.map_section N hN hNinit, hh.map_section Φ hΦbase hΦinit⟩

end InfinityCat
