import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CoCartesianThree
import Canon.Lemmas.InfinityCat.Stable.Additive.SquareEnds

/-!
# Maps out of the target of a coCartesian edge from an initial base vertex

Let `e : a ⟶ b` be coCartesian over a quasicategory in which the image of `a` is strongly
initial.  Two edges out of `b` have the same class as soon as their images and their composites
with `e` have.  This applies to the maps of any simplicial set into the total space.

## Main results

* `LanglandsSpectral.homMk_eq_of_isCoCartesianEdge`.
* `LanglandsSpectral.isStronglyInitial_mapVertex_const`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)

namespace LanglandsSpectral

variable {X S : SSet.{u}} [Quasicategory X] [Quasicategory S] {p : X ⟶ S}

/-- A factorisation through a coCartesian edge over a strongly initial vertex is determined by
its image. -/
theorem homMk_eq_of_isCoCartesianEdge {a b c : X _⦋0⦌} {e : Edge a b}
    (he : IsCoCartesianEdge p e.edge) (ha : IsStronglyInitial (p.app _ a)) {r r' : Edge b c}
    (hp : HomotopyCategory.homMk (r.map p).toTruncated =
      HomotopyCategory.homMk (r'.map p).toTruncated)
    (h : HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk r.toTruncated =
      HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk r'.toTruncated) :
    HomotopyCategory.homMk r.toTruncated = HomotopyCategory.homMk r'.toTruncated := by
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk r.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff e r f).2 hf.symm
  obtain ⟨s'⟩ := (TwoCells.nonempty_compStruct_iff e r' f).2 (h.symm.trans hf.symm)
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff (r.map p) (Edge.id _) (r'.map p)).2
    ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans ((Category.comp_id _).trans hp))
  -- the tetrahedron of the base
  let faces : Fin 4 → (Δ[2] ⟶ S) := ![SSet.yonedaEquiv.symm t.simplex,
    SSet.yonedaEquiv.symm (p.app _ (X.σ 1 f.edge)), SSet.yonedaEquiv.symm (p.app _ s'.simplex),
    SSet.yonedaEquiv.symm (p.app _ s.simplex)]
  have hd : ∀ (i : Fin 3) (x : X _⦋2⦌) (y : X _⦋1⦌), X.δ i x = y →
      S.δ i (p.app _ x) = p.app _ y := fun i x y hxy =>
    (δ_naturality_apply p i x).symm.trans (congrArg _ hxy)
  have hσ₁ : X.δ 0 (X.σ 1 f.edge) = (Edge.id c).edge :=
    (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl f.edge).trans
      (congrArg (X.σ 0) f.tgt_eq)
  obtain ⟨β, hβ⟩ := boundary.exists_desc (X := S) (n := 1) faces (by
    intro j k hjk
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp]
    fin_cases j <;> fin_cases k <;> first
      | exact absurd hjk (by decide)
      | simp only [faces, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Equiv.apply_symm_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · show S.δ 0 t.simplex = S.δ 0 _
      exact t.d₀.trans ((congrArg Edge.edge (Edge.map_id c p)).symm.trans (hd 0 _ _ hσ₁).symm)
    · show S.δ 1 t.simplex = S.δ 0 _
      exact t.d₁.trans (hd 0 _ _ s'.d₀).symm
    · show S.δ 2 t.simplex = S.δ 0 _
      exact t.d₂.trans (hd 0 _ _ s.d₀).symm
    · show S.δ 1 _ = S.δ 1 _
      exact (hd 1 _ _ (δ_comp_σ_self_apply 1 _)).trans (hd 1 _ _ s'.d₁).symm
    · show S.δ 2 _ = S.δ 1 _
      exact (hd 2 _ _ (δ_comp_σ_succ_apply 1 _)).trans (hd 1 _ _ s.d₁).symm
    · show S.δ 2 _ = S.δ 2 _
      exact (hd 2 _ _ s'.d₂).trans (hd 2 _ _ s.d₂).symm)
  have hβv : β.app _ (boundaryVertex 2 0) = p.app _ a := by
    have h₀ : β.app _ (boundaryVertex 2 0) =
        (faces 3).app _ (stdSimplex.obj₀Equiv.symm 0) := by
      rw [← hβ 3, comp_app, ConcreteCategory.comp_apply, boundary_ι_app_vertex]
      rfl
    have hc : SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 = SimplexCategory.δ 1 ≫ SimplexCategory.δ 2 := by
      ext i
      fin_cases i
      rfl
    refine h₀.trans ((show (faces 3).app _ (stdSimplex.obj₀Equiv.symm 0) =
      S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op (p.app _ s.simplex) from rfl).trans ?_)
    rw [hc, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    exact (congrArg (S.δ 1) (hd 2 _ _ s.d₂)).trans
      ((δ_naturality_apply p 1 e.edge).symm.trans (congrArg _ e.src_eq))
  obtain ⟨τ, hτ⟩ := ha 2 β hβv
  have hface : ∀ i, S.δ i (SSet.yonedaEquiv τ) = SSet.yonedaEquiv (faces i) := fun i => by
    rw [(boundary_ι_comp_eq_iff β τ).1 hτ i, hβ]
  obtain ⟨ρ, hρ₁, hρ₂, hρ₃, hρτ⟩ := he.exists_three_simplex (X.σ 1 f.edge) s'.simplex s.simplex
    s.d₂ (s'.d₂.trans s.d₂.symm) ((δ_comp_σ_succ_apply 1 _).trans s.d₁.symm)
    ((δ_comp_σ_self_apply 1 _).trans s'.d₁.symm) (SSet.yonedaEquiv τ)
    ((hface 1).trans (Equiv.apply_symm_apply _ _)) ((hface 2).trans (Equiv.apply_symm_apply _ _))
    ((hface 3).trans (Equiv.apply_symm_apply _ _))
  have c' : Edge.CompStruct r (Edge.id c) r' := Edge.CompStruct.mk (X.δ 0 ρ)
    ((δ_comp_δ_apply (S := X) (i := (0 : Fin 3)) (j := (2 : Fin 3)) (Fin.zero_le _) ρ).symm.trans
      ((congrArg (X.δ 0) hρ₃).trans s.d₀))
    ((δ_comp_δ_apply (S := X) (i := (0 : Fin 3)) (j := (0 : Fin 3)) le_rfl ρ).symm.trans
      ((congrArg (X.δ 0) hρ₁).trans ((δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl
        _).trans (congrArg (X.σ 0) f.tgt_eq))))
    ((δ_comp_δ_apply (S := X) (i := (0 : Fin 3)) (j := (1 : Fin 3)) (Fin.zero_le _) ρ).symm.trans
      ((congrArg (X.δ 0) hρ₂).trans s'.d₀))
  exact (Category.comp_id _).symm.trans
    ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _).symm).trans
      (HomotopyCategory.homMk_comp_homMk c'.toTruncated))

omit [Quasicategory S] in
/-- A strongly initial vertex is one as a constant map. -/
theorem isStronglyInitial_mapVertex_const {z : S _⦋0⦌} (hz : IsStronglyInitial z)
    (M : SSet.{u}) : IsStronglyInitial (MapEdge.mapVertex (SSet.const z : M ⟶ S)) := by
  intro n σ hσ
  let A : (M ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
    (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).preimage (snd M Δ[n + 1])
  have hA : ∀ x, x ∈ A.obj (op ⦋0⦌) := fun x => by
    change x.2 ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌)
    simp [boundary_obj_eq_univ]
  let e : (A : SSet.{u}) ⟶ M ⊗ (∂Δ[n + 1] : SSet.{u}) :=
    lift (A.ι ≫ fst _ _) (Subcomplex.lift (A.ι ≫ snd _ _) (by
      rintro k _ ⟨x, rfl⟩
      exact x.2))
  have hinit : IsInitialOver (stdSimplex.isTerminalObj₀.from S) z := fun m τ _ _ hτ =>
    (hz m τ hτ).imp fun _ h => ⟨h, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨F, hF, -⟩ := IsInitialOver.exists_extension (π := stdSimplex.isTerminalObj₀.from S) A hA
    (e ≫ MonoidalClosed.uncurry σ) (stdSimplex.isTerminalObj₀.from _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) fun m b _ hbA => by
    have hfirst : stdSimplex.asOrderHom b.2 0 = 0 := by
      have hsurj : Function.Surjective (stdSimplex.asOrderHom b.2) := by
        by_contra h
        exact hbA h
      obtain ⟨i, hi⟩ := hsurj 0
      exact le_antisymm (hi ▸ (stdSimplex.asOrderHom b.2).monotone (Fin.zero_le i)) (Fin.zero_le _)
    refine Eq.mpr (congrArg (IsInitialOver _) ?_) hinit
    let v : M _⦋0⦌ := M.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b.1
    refine Eq.trans (congrArg (fun q => (MonoidalClosed.uncurry σ).app _ q)
      (Prod.ext (x := e.app _ _) (y := (v, boundaryVertex n 0)) rfl
        (Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => hfirst)))) ?_
    have h := congrArg (fun x => MonoidalClosed.uncurry
      (SSet.yonedaEquiv.symm (x : ((ihom M).obj S) _⦋0⦌))) hσ
    dsimp only at h
    have h₁ := ((MonoidalClosed.uncurry_natural_left
      (SSet.yonedaEquiv.symm (boundaryVertex n 0)) σ).symm.trans
        (congrArg MonoidalClosed.uncurry (yonedaEquiv_symm_comp (boundaryVertex n 0) σ))).trans
          (h.trans (uncurry_yonedaEquiv_symm_funSimplex (fst M Δ[0] ≫ SSet.const z)))
    have h' := congrArg (fun φ : M ⊗ Δ[0] ⟶ S => φ.app (op ⦋0⦌)
      ((v, stdSimplex.obj₀Equiv.symm 0) : (M ⊗ Δ[0] : SSet.{u}) _⦋0⦌)) h₁
    refine Eq.trans ?_ (h'.trans (SSet.const_app_vertex z v))
    refine congrArg (fun q => (MonoidalClosed.uncurry σ).app _ (v, q)) ?_
    rw [SSet.yonedaEquiv_symm_zero]
    exact (SSet.const_app_vertex (boundaryVertex n 0)
      (stdSimplex.obj₀Equiv.symm (0 : Fin 1) : (Δ[0] : SSet.{u}) _⦋0⦌)).symm
  refine ⟨MonoidalClosed.curry F, ?_⟩
  have hle : Subfunctor.range (M ◁ ∂Δ[n + 1].ι) ≤ A := by
    rintro k _ ⟨x, rfl⟩
    exact x.2.2
  refine MonoidalClosed.uncurry_injective ((MonoidalClosed.uncurry_natural_left _ _).trans
    ((congrArg (_ ≫ ·) (MonoidalClosed.uncurry_curry F)).trans ?_))
  exact congrArg (fun g => (Subcomplex.lift (M ◁ ∂Δ[n + 1].ι) hle : _ ⟶ (A : SSet.{u})) ≫ g) hF

end LanglandsSpectral
