/-
Moving components of homotopy fibres along homotopic paths, and paths over weak equivalences.
-/
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.LoopTransport
import Canon.Lemmas.HigherCat.Proofs.SourceFibres

/-!
# Moving along homotopic paths

The identification of the components of homotopy fibres over the ends of a path depends on the
path only up to homotopy with fixed ends, and along a constant path it is the identity.  Pulling
back along a weak equivalence of sources is bijective on paths with fixed ends up to homotopy, so
every move of pulled back maps with paths of their images is the pullback of a move.

## Main results

* `HigherCat.hoPullback.homotopyEquiv_congr`: **homotopic paths move alike.**
* `HigherCat.sourceFibre.exists_move_trans`: **composites of moves.**
* `HigherCat.sourceFibre.exists_move`: **moves descend along weak equivalences.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HigherCat

universe u

variable {S Z : SSet.{u}} [SSet.KanComplex S] [SSet.KanComplex Z]

omit [SSet.KanComplex Z] in
/-- A constant path. -/
theorem pathSpace.ofHom_const_ev (z : Z _⦋0⦌) (i : Fin 2) :
    pathSpace.ofHom (SSet.const z : (Δ[1] : SSet.{u}) ⟶ Z) ≫ pathSpace.ev Z i = SSet.const z := by
  rw [pathSpace.ofHom_ev, SSet.comp_const]

/-- Along a constant path the components are left where they are. -/
theorem hoPullback.homotopyEquiv_const (f : S ⟶ Z) (z : Z _⦋0⦌)
    (u : SSet.π₀ (hoPullback f (SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z))) :
    hoPullback.homotopyEquiv (f ≫ pathSpace.const Z) (SSet.const z)
        (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id])
        (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id])
        (pathSpace.ofHom_const_ev z 0) (pathSpace.ofHom_const_ev z 1) u = u := by
  let m : hoPullback f (SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z) ⟶
      hoPullback (f ≫ pathSpace.const Z)
        (pathSpace.ofHom (SSet.const z : (Δ[1] : SSet.{u}) ⟶ Z)) :=
    hoPullback.map (𝟙 _) (𝟙 _) (pathSpace.const Z) (Category.id_comp _).symm
      (by rw [Category.id_comp, pathSpace.ofHom_const])
  have hm : ∀ (i : Fin 2) (hf : (f ≫ pathSpace.const Z) ≫ pathSpace.ev Z i = 𝟙 S ≫ f)
      (hg : pathSpace.ofHom (SSet.const z : (Δ[1] : SSet.{u}) ⟶ Z) ≫ pathSpace.ev Z i =
        𝟙 _ ≫ SSet.const z),
      m ≫ hoPullback.map (f' := f) (g' := SSet.const z) (𝟙 S) (𝟙 _) (pathSpace.ev Z i) hf hg =
        𝟙 _ := by
    intro i hf hg
    refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
    simp only [Category.comp_id, pathSpace.const_ev]
    exact hoPullback.map_id _ _
  have h := hoPullback.homotopyEquiv_apply (f ≫ pathSpace.const Z) (SSet.const z)
    (f₀ := f) (f₁ := f) (g₀ := SSet.const z) (g₁ := SSet.const z)
    (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id])
    (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id])
    (pathSpace.ofHom_const_ev z 0) (pathSpace.ofHom_const_ev z 1) (SSet.mapπ₀ m u)
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, hm, hm, SSet.mapπ₀_id_apply] at h
  exact h

/-- Moving along a path joined by a homotopy with still start to another is moving along the
other and then along the movement of its end. -/
theorem hoPullback.homotopyEquiv_trans (H : S ⟶ pathSpace Z) {f₀ f₁ : S ⟶ Z}
    (hf₀ : H ≫ pathSpace.ev Z 0 = f₀) (hf₁ : H ≫ pathSpace.ev Z 1 = f₁) {x y y' : Z _⦋0⦌}
    {γ γ' γ₁ : (Δ[1] : SSet.{u}) ⟶ Z} (σ : (Δ[1] : SSet.{u}) ⟶ pathSpace Z)
    (hσ₀ : pathSpace.ofHom σ ≫ pathSpace.ev _ 0 = pathSpace.ofHom γ)
    (hσ₁ : pathSpace.ofHom σ ≫ pathSpace.ev _ 1 = pathSpace.ofHom γ')
    (hx : σ ≫ pathSpace.ev Z 0 = SSet.const x) (hy : σ ≫ pathSpace.ev Z 1 = γ₁)
    (hg₀ : pathSpace.ofHom γ ≫ pathSpace.ev Z 0 = SSet.const x)
    (hg₁ : pathSpace.ofHom γ ≫ pathSpace.ev Z 1 = SSet.const y)
    (hg₀' : pathSpace.ofHom γ' ≫ pathSpace.ev Z 0 = SSet.const x)
    (hg₁' : pathSpace.ofHom γ' ≫ pathSpace.ev Z 1 = SSet.const y')
    (he₀ : pathSpace.ofHom γ₁ ≫ pathSpace.ev Z 0 = SSet.const y)
    (he₁ : pathSpace.ofHom γ₁ ≫ pathSpace.ev Z 1 = SSet.const y')
    (u : SSet.π₀ (hoPullback f₀ (SSet.const x : (Δ[0] : SSet.{u}) ⟶ Z))) :
    hoPullback.homotopyEquiv H γ' hf₀ hf₁ hg₀' hg₁' u =
      hoPullback.homotopyEquiv (f₁ ≫ pathSpace.const Z) γ₁
        (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id])
        (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id]) he₀ he₁
        (hoPullback.homotopyEquiv H γ hf₀ hf₁ hg₀ hg₁ u) := by
  have := kanComplex_pathSpace Z
  obtain ⟨w, rfl⟩ := (bijective_mapπ₀_hoPullback_ev H γ
    (hf₀.trans (Category.id_comp _).symm) (hg₀.trans (Category.id_comp _).symm)).2 u
  let E := hoPullback.homotopyEquiv (H ≫ pathSpace.const (pathSpace Z)) σ
    (f₀ := H) (f₁ := H)
    (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id])
    (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id]) hσ₀ hσ₁
  have key : ∀ (i : Fin 2) {f : S ⟶ Z} (hf : H ≫ pathSpace.ev Z i = f) {z z' : Z _⦋0⦌}
      (e : (Δ[1] : SSet.{u}) ⟶ Z) (hz : σ ≫ pathSpace.ev Z i = e)
      (k₀ : pathSpace.ofHom e ≫ pathSpace.ev Z 0 = SSet.const z)
      (k₁ : pathSpace.ofHom e ≫ pathSpace.ev Z 1 = SSet.const z')
      (hg : pathSpace.ofHom γ ≫ pathSpace.ev Z i = SSet.const z)
      (hg' : pathSpace.ofHom γ' ≫ pathSpace.ev Z i = SSet.const z'),
      SSet.mapπ₀ (hoPullback.map (f' := f) (g' := SSet.const z') (𝟙 S) (𝟙 _) (pathSpace.ev Z i)
          (hf.trans (Category.id_comp _).symm) (hg'.trans (Category.id_comp _).symm)) (E w) =
        hoPullback.homotopyEquiv (f ≫ pathSpace.const Z) e
          (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id])
          (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id]) k₀ k₁
          (SSet.mapπ₀ (hoPullback.map (f' := f) (g' := SSet.const z) (𝟙 S) (𝟙 _)
            (pathSpace.ev Z i) (hf.trans (Category.id_comp _).symm)
            (hg.trans (Category.id_comp _).symm)) w) := by
    intro i f hf z z' e hz k₀ k₁ hg hg'
    exact (hoPullback.homotopyEquiv_map (H ≫ pathSpace.const (pathSpace Z)) σ _ _ hσ₀ hσ₁
      (f ≫ pathSpace.const Z) e
      (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id])
      (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id]) k₀ k₁ (𝟙 S) (pathSpace.ev Z i)
      (by rw [Category.assoc, pathSpace.const_map, ← Category.assoc, hf, Category.id_comp])
      hz (hf.trans (Category.id_comp _).symm) (hg.trans (Category.id_comp _).symm)
      (hf.trans (Category.id_comp _).symm) (hg'.trans (Category.id_comp _).symm) w).symm
  have k := key 0 hf₀ (SSet.const x) hx (pathSpace.ofHom_const_ev x 0)
    (pathSpace.ofHom_const_ev x 1) hg₀ hg₀'
  rw [hoPullback.homotopyEquiv_const] at k
  refine (congrArg (hoPullback.homotopyEquiv H γ' hf₀ hf₁ hg₀' hg₁') k.symm).trans ?_
  rw [hoPullback.homotopyEquiv_apply, hoPullback.homotopyEquiv_apply]
  exact key 1 hf₁ γ₁ hy he₀ he₁ hg₁ hg₁'

/-- **Homotopic paths move alike**: paths joined by a homotopy whose ends stand still give the
same identification of components. -/
theorem hoPullback.homotopyEquiv_congr (H : S ⟶ pathSpace Z) {f₀ f₁ : S ⟶ Z}
    (hf₀ : H ≫ pathSpace.ev Z 0 = f₀) (hf₁ : H ≫ pathSpace.ev Z 1 = f₁) {x y : Z _⦋0⦌}
    {γ γ' : (Δ[1] : SSet.{u}) ⟶ Z} (σ : (Δ[1] : SSet.{u}) ⟶ pathSpace Z)
    (hσ₀ : pathSpace.ofHom σ ≫ pathSpace.ev _ 0 = pathSpace.ofHom γ)
    (hσ₁ : pathSpace.ofHom σ ≫ pathSpace.ev _ 1 = pathSpace.ofHom γ')
    (hx : σ ≫ pathSpace.ev Z 0 = SSet.const x) (hy : σ ≫ pathSpace.ev Z 1 = SSet.const y)
    (hg₀ : pathSpace.ofHom γ ≫ pathSpace.ev Z 0 = SSet.const x)
    (hg₁ : pathSpace.ofHom γ ≫ pathSpace.ev Z 1 = SSet.const y)
    (hg₀' : pathSpace.ofHom γ' ≫ pathSpace.ev Z 0 = SSet.const x)
    (hg₁' : pathSpace.ofHom γ' ≫ pathSpace.ev Z 1 = SSet.const y)
    (u : SSet.π₀ (hoPullback f₀ (SSet.const x : (Δ[0] : SSet.{u}) ⟶ Z))) :
    hoPullback.homotopyEquiv H γ hf₀ hf₁ hg₀ hg₁ u =
      hoPullback.homotopyEquiv H γ' hf₀ hf₁ hg₀' hg₁' u :=
  (hoPullback.homotopyEquiv_trans H hf₀ hf₁ σ hσ₀ hσ₁ hx hy hg₀ hg₁ hg₀' hg₁'
    (pathSpace.ofHom_const_ev y 0) (pathSpace.ofHom_const_ev y 1) u).trans
    (hoPullback.homotopyEquiv_const f₁ y _) |>.symm

omit [SSet.KanComplex S] in
/-- **Composites of paths**, with a homotopy with still start from the first one, along the
second. -/
theorem pathSpace.exists_composite {x y y' : Z _⦋0⦌} {γ γ₁ : (Δ[1] : SSet.{u}) ⟶ Z}
    (hg₀ : pathSpace.ofHom γ ≫ pathSpace.ev Z 0 = SSet.const x)
    (hg₁ : pathSpace.ofHom γ ≫ pathSpace.ev Z 1 = SSet.const y)
    (he₀ : pathSpace.ofHom γ₁ ≫ pathSpace.ev Z 0 = SSet.const y)
    (he₁ : pathSpace.ofHom γ₁ ≫ pathSpace.ev Z 1 = SSet.const y') :
    ∃ (γ' : (Δ[1] : SSet.{u}) ⟶ Z) (σ : (Δ[1] : SSet.{u}) ⟶ pathSpace Z),
      pathSpace.ofHom σ ≫ pathSpace.ev _ 0 = pathSpace.ofHom γ ∧
      pathSpace.ofHom σ ≫ pathSpace.ev _ 1 = pathSpace.ofHom γ' ∧
      σ ≫ pathSpace.ev Z 0 = SSet.const x ∧ σ ≫ pathSpace.ev Z 1 = γ₁ ∧
      pathSpace.ofHom γ' ≫ pathSpace.ev Z 0 = SSet.const x ∧
      pathSpace.ofHom γ' ≫ pathSpace.ev Z 1 = SSet.const y' := by
  have := fibration_lift_pathSpace_ev Z
  obtain ⟨σ, hσ, hσp⟩ := SSet.horn.IsCompatible.exists_lift (n := 0) (i := (0 : Fin 2))
    (f := fun _ _ ↦ pathSpace.ofHom γ) (by simp)
    (CartesianMonoidalCategory.lift (pathSpace.ev Z 0) (pathSpace.ev Z 1))
    (CartesianMonoidalCategory.lift (SSet.const x) γ₁) fun j hj ↦ by
      obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j hj
      rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift, hg₀, hg₁,
        SSet.comp_const, SSet.stdSimplex.δ_one_eq_const,
        ← pathSpace.ofHom_ev, he₀]
  have hx : σ ≫ pathSpace.ev Z 0 = SSet.const x := by
    have e := congrArg (· ≫ CartesianMonoidalCategory.fst Z Z) hσp
    simpa using e
  have hy : σ ≫ pathSpace.ev Z 1 = γ₁ := by
    have e := congrArg (· ≫ CartesianMonoidalCategory.snd Z Z) hσp
    simpa using e
  obtain ⟨γ', hγ'⟩ := pathSpace.exists_ofHom_eq
    ((SSet.stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ σ)
  have hσ₀ : pathSpace.ofHom σ ≫ pathSpace.ev _ 0 = pathSpace.ofHom γ := by
    rw [pathSpace.ofHom_ev, ← SSet.stdSimplex.δ_one_eq_const]
    exact hσ 1 (by decide)
  have hσ₁ : pathSpace.ofHom σ ≫ pathSpace.ev _ 1 = pathSpace.ofHom γ' := by
    rw [pathSpace.ofHom_ev, ← SSet.stdSimplex.δ_zero_eq_const, hγ']
  have h₀' : pathSpace.ofHom γ' ≫ pathSpace.ev Z 0 = SSet.const x := by
    rw [hγ', Category.assoc, hx, SSet.comp_const]
  have h₁' : pathSpace.ofHom γ' ≫ pathSpace.ev Z 1 = SSet.const y' := by
    rw [hγ', Category.assoc, hy, SSet.stdSimplex.δ_zero_eq_const, ← pathSpace.ofHom_ev, he₁]
  exact ⟨γ', σ, hσ₀, hσ₁, hx, hy, h₀', h₁'⟩

namespace sourceFibre

variable {J : Type} [SmallCategory J] {X X' M N : J ⥤ SSet.{0}} {Γ : M ⟶ N}

/-- An end of a path of maps, pulled back. -/
theorem ev_precomp (g : X' ⟶ X) {i : Fin 2} {φ : X ⟶ N} {φ' : X' ⟶ N}
    {Q : (Δ[1] : SSet.{0}) ⟶ Canon.mapSpace X N}
    (h : pathSpace.ofHom Q ≫ pathSpace.ev _ i = SSet.const (Canon.mapSpace.ofHom φ))
    (hg : g ≫ φ = φ') :
    pathSpace.ofHom (Q ≫ Canon.mapSpace.precomp g N) ≫ pathSpace.ev _ i =
      SSet.const (Canon.mapSpace.ofHom φ') := by
  rw [pathSpace.ofHom_ev] at h ⊢
  rw [← Category.assoc, h, SSet.const_comp, Canon.mapSpace.precomp_ofHom, hg]

/-- **Moves descend along weak equivalences.**  A path between pulled back maps is, up to
homotopy with fixed ends, the pullback of a path, and moving pulled back components along it is
pulling back their moves, also after pulling back further. -/
theorem exists_move (hM : Canon.IsInjectivelyFibrant M) (hN : Canon.IsInjectivelyFibrant N)
    (f : X' ⟶ X) (hfw : Canon.IsLevelwiseWeakEquivalence f) {φ φ₁ : X ⟶ N}
    (Q' : (Δ[1] : SSet.{0}) ⟶ Canon.mapSpace X' N)
    (h₀' : pathSpace.ofHom Q' ≫ pathSpace.ev _ 0 = SSet.const (Canon.mapSpace.ofHom (f ≫ φ)))
    (h₁' : pathSpace.ofHom Q' ≫ pathSpace.ev _ 1 = SSet.const (Canon.mapSpace.ofHom (f ≫ φ₁))) :
    ∃ Q : (Δ[1] : SSet.{0}) ⟶ Canon.mapSpace X N,
      pathSpace.ofHom Q ≫ pathSpace.ev _ 0 = SSet.const (Canon.mapSpace.ofHom φ) ∧
      pathSpace.ofHom Q ≫ pathSpace.ev _ 1 = SSet.const (Canon.mapSpace.ofHom φ₁) ∧
      ∀ {Y Y' : J ⥤ SSet.{0}} (g : Y ⟶ X) (g' : Y' ⟶ X') (f' : Y' ⟶ Y) (_w : f' ≫ g = g' ≫ f)
        {ψ ψ₁ : Y ⟶ N} {ψ' ψ₁' : Y' ⟶ N} (_hψ : g ≫ φ = ψ) (_hψ₁ : g ≫ φ₁ = ψ₁)
        (hψ' : f' ≫ ψ = ψ') (hψ₁' : f' ≫ ψ₁ = ψ₁')
        (k₀ : pathSpace.ofHom (Q ≫ Canon.mapSpace.precomp g N) ≫ pathSpace.ev _ 0 =
          SSet.const (Canon.mapSpace.ofHom ψ))
        (k₁ : pathSpace.ofHom (Q ≫ Canon.mapSpace.precomp g N) ≫ pathSpace.ev _ 1 =
          SSet.const (Canon.mapSpace.ofHom ψ₁))
        (k₀' : pathSpace.ofHom (Q' ≫ Canon.mapSpace.precomp g' N) ≫ pathSpace.ev _ 0 =
          SSet.const (Canon.mapSpace.ofHom ψ'))
        (k₁' : pathSpace.ofHom (Q' ≫ Canon.mapSpace.precomp g' N) ≫ pathSpace.ev _ 1 =
          SSet.const (Canon.mapSpace.ofHom ψ₁'))
        (c : SSet.π₀ (sourceFibre Γ ψ)),
        move hM hN (Q' ≫ Canon.mapSpace.precomp g' N) k₀' k₁' (SSet.mapπ₀ (map f' hψ') c) =
          SSet.mapπ₀ (map f' hψ₁') (move hM hN (Q ≫ Canon.mapSpace.precomp g N) k₀ k₁ c) := by
  have := Canon.mapSpace.kanComplex (X := X) hN
  have := Canon.mapSpace.kanComplex (X := X') hN
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  let p := Canon.mapSpace.precomp f N
  let x : (Δ[0] : SSet.{0}) ⟶ Canon.mapSpace X N := SSet.const (Canon.mapSpace.ofHom φ)
  let y : (Δ[0] : SSet.{0}) ⟶ Canon.mapSpace X N := SSet.const (Canon.mapSpace.ofHom φ₁)
  let x' : (Δ[0] : SSet.{0}) ⟶ Canon.mapSpace X' N :=
    SSet.const (Canon.mapSpace.ofHom (f ≫ φ))
  let y' : (Δ[0] : SSet.{0}) ⟶ Canon.mapSpace X' N :=
    SSet.const (Canon.mapSpace.ofHom (f ≫ φ₁))
  let m : hoPullback x y ⟶ hoPullback x' y' := hoPullback.map (𝟙 _) (𝟙 _) p
    (by rw [Category.id_comp, SSet.const_comp, Canon.mapSpace.precomp_ofHom])
    (by rw [Category.id_comp, SSet.const_comp, Canon.mapSpace.precomp_ofHom])
  have hm := (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) ((Bridge.isWeakEquivalence_iff _).1
      (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise hfw hN))
    _ _ : HigherCat.IsWeakEquivalence m).bijective_mapπ₀
  let q : (Δ[0] : SSet.{0}) ⟶ hoPullback x' y' :=
    hoPullback.mk (𝟙 _) (𝟙 _) (pathSpace.ofHom Q') (by rw [Category.id_comp, h₀'])
      (by rw [Category.id_comp, h₁'])
  obtain ⟨v, hv⟩ := hm.2 (SSet.π₀.mk (SSet.yonedaEquiv q))
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective v
  obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.surjective v
  obtain ⟨Q, hQ⟩ := pathSpace.exists_ofHom_eq (v ≫ hoPullback.path x y)
  have hv₁ : v ≫ hoPullback.fst x y = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hv₂ : v ≫ hoPullback.snd x y = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have h₀ : pathSpace.ofHom Q ≫ pathSpace.ev _ 0 = x := by
    rw [hQ]
    exact ((Category.assoc _ _ _).trans (congrArg (v ≫ ·) (hoPullback.condition₀ x y).symm)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hv₁).trans (Category.id_comp _)))
  have h₁ : pathSpace.ofHom Q ≫ pathSpace.ev _ 1 = y := by
    rw [hQ]
    exact ((Category.assoc _ _ _).trans (congrArg (v ≫ ·) (hoPullback.condition₁ x y).symm)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hv₂).trans (Category.id_comp _)))
  rw [SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp] at hv
  have := kanComplex_hoPullback x' y'
  obtain ⟨ε⟩ := nonempty_edge_of_π₀_mk_eq (hoPullback x' y') hv
  let σ : (Δ[1] : SSet.{0}) ⟶ pathSpace (Canon.mapSpace X' N) :=
    SSet.yonedaEquiv.symm ε.edge ≫ hoPullback.path x' y'
  have hs₀ : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{0}) ⟶ _) ≫ σ =
      pathSpace.ofHom (Q ≫ p) := by
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [← SSet.stdSimplex.δ_one_eq_const, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, ε.src_eq,
      SSet.yonedaEquiv.symm_apply_apply]
    refine (Category.assoc _ _ _).trans ((congrArg (v ≫ ·) (hoPullback.map_path _ _ _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ?_))
    rw [← hQ, pathSpace.ofHom_map]
  have hs₁ : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{0}) ⟶ _) ≫ σ =
      pathSpace.ofHom Q' := by
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [← SSet.stdSimplex.δ_zero_eq_const, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, ε.tgt_eq,
      SSet.yonedaEquiv.symm_apply_apply]
    exact hoPullback.mk_path _ _ _ _ _
  have hsx : σ ≫ pathSpace.ev _ 0 = SSet.const (Canon.mapSpace.ofHom (f ≫ φ)) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.condition₀ x' y').symm).trans
      ((Category.assoc _ _ _).symm.trans (SSet.comp_const _ _)))
  have hsy : σ ≫ pathSpace.ev _ 1 = SSet.const (Canon.mapSpace.ofHom (f ≫ φ₁)) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.condition₁ x' y').symm).trans
      ((Category.assoc _ _ _).symm.trans (SSet.comp_const _ _)))
  refine ⟨Q, h₀, h₁, fun {Y Y'} g g' f' w {ψ ψ₁ ψ' ψ₁'} hψ hψ₁ hψ' hψ₁' k₀ k₁ k₀' k₁' c ↦ ?_⟩
  have := Canon.mapSpace.kanComplex (X := Y') hM
  have := Canon.mapSpace.kanComplex (X := Y') hN
  let R := (Q ≫ Canon.mapSpace.precomp g N) ≫ Canon.mapSpace.precomp f' N
  have e : R = (Q ≫ p) ≫ Canon.mapSpace.precomp g' N := by
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (Q ≫ ·) ((Canon.mapSpace.precomp_comp _ _ _).symm.trans
      ((congrArg (fun t ↦ Canon.mapSpace.precomp t N) w).trans (Canon.mapSpace.precomp_comp _ _ _)))
  have r₀ : pathSpace.ofHom R ≫ pathSpace.ev _ 0 = SSet.const (Canon.mapSpace.ofHom ψ') := by
    rw [pathSpace.ofHom_ev] at k₀ ⊢
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) k₀)).trans ?_
    rw [SSet.const_comp, Canon.mapSpace.precomp_ofHom, hψ']
  have r₁ : pathSpace.ofHom R ≫ pathSpace.ev _ 1 = SSet.const (Canon.mapSpace.ofHom ψ₁') := by
    rw [pathSpace.ofHom_ev] at k₁ ⊢
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) k₁)).trans ?_
    rw [SSet.const_comp, Canon.mapSpace.precomp_ofHom, hψ₁']
  refine Eq.trans ?_ (move_map hM hN f' hψ' hψ₁' _ R (Category.assoc _ _ _) k₀ k₁ r₀ r₁ c)
  refine (hoPullback.homotopyEquiv_congr _
    (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id])
    (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id])
    (σ ≫ (ihom Δ[1]).map (Canon.mapSpace.precomp g' N)) ?_ ?_ ?_ ?_ r₀ r₁ k₀' k₁' _).symm
  · rw [pathSpace.ofHom_ev]
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hs₀)).trans ?_
    rw [pathSpace.ofHom_map, e]
  · rw [pathSpace.ofHom_ev]
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hs₁)).trans ?_
    rw [pathSpace.ofHom_map]
  · rw [Category.assoc, pathSpace.map_ev]
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hsx)).trans ?_
    rw [SSet.const_comp, Canon.mapSpace.precomp_ofHom, ← hψ', ← hψ, ← Category.assoc g' f,
      ← w, Category.assoc]
  · rw [Category.assoc, pathSpace.map_ev]
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hsy)).trans ?_
    rw [SSet.const_comp, Canon.mapSpace.precomp_ofHom, ← hψ₁', ← hψ₁, ← Category.assoc g' f,
      ← w, Category.assoc]

/-- **Composites of moves**: moving along one path and then along another is moving along one,
also after pulling back. -/
theorem exists_move_trans (hM : Canon.IsInjectivelyFibrant M) (hN : Canon.IsInjectivelyFibrant N)
    {φ φ₁ φ₂ : X ⟶ N} (Q Q₁ : (Δ[1] : SSet.{0}) ⟶ Canon.mapSpace X N)
    (h₀ : pathSpace.ofHom Q ≫ pathSpace.ev _ 0 = SSet.const (Canon.mapSpace.ofHom φ))
    (h₁ : pathSpace.ofHom Q ≫ pathSpace.ev _ 1 = SSet.const (Canon.mapSpace.ofHom φ₁))
    (k₀ : pathSpace.ofHom Q₁ ≫ pathSpace.ev _ 0 = SSet.const (Canon.mapSpace.ofHom φ₁))
    (k₁ : pathSpace.ofHom Q₁ ≫ pathSpace.ev _ 1 = SSet.const (Canon.mapSpace.ofHom φ₂)) :
    ∃ Q' : (Δ[1] : SSet.{0}) ⟶ Canon.mapSpace X N,
      pathSpace.ofHom Q' ≫ pathSpace.ev _ 0 = SSet.const (Canon.mapSpace.ofHom φ) ∧
      pathSpace.ofHom Q' ≫ pathSpace.ev _ 1 = SSet.const (Canon.mapSpace.ofHom φ₂) ∧
      ∀ {Y : J ⥤ SSet.{0}} (g : Y ⟶ X) {ψ ψ₁ ψ₂ : Y ⟶ N} (_hψ : g ≫ φ = ψ)
        (l₀ : pathSpace.ofHom (Q ≫ Canon.mapSpace.precomp g N) ≫ pathSpace.ev _ 0 =
          SSet.const (Canon.mapSpace.ofHom ψ))
        (l₁ : pathSpace.ofHom (Q ≫ Canon.mapSpace.precomp g N) ≫ pathSpace.ev _ 1 =
          SSet.const (Canon.mapSpace.ofHom ψ₁))
        (m₀ : pathSpace.ofHom (Q₁ ≫ Canon.mapSpace.precomp g N) ≫ pathSpace.ev _ 0 =
          SSet.const (Canon.mapSpace.ofHom ψ₁))
        (m₁ : pathSpace.ofHom (Q₁ ≫ Canon.mapSpace.precomp g N) ≫ pathSpace.ev _ 1 =
          SSet.const (Canon.mapSpace.ofHom ψ₂))
        (n₀ : pathSpace.ofHom (Q' ≫ Canon.mapSpace.precomp g N) ≫ pathSpace.ev _ 0 =
          SSet.const (Canon.mapSpace.ofHom ψ))
        (n₁ : pathSpace.ofHom (Q' ≫ Canon.mapSpace.precomp g N) ≫ pathSpace.ev _ 1 =
          SSet.const (Canon.mapSpace.ofHom ψ₂))
        (c : SSet.π₀ (sourceFibre Γ ψ)),
        move hM hN (Q₁ ≫ Canon.mapSpace.precomp g N) m₀ m₁
            (move hM hN (Q ≫ Canon.mapSpace.precomp g N) l₀ l₁ c) =
          move hM hN (Q' ≫ Canon.mapSpace.precomp g N) n₀ n₁ c := by
  have := Canon.mapSpace.kanComplex (X := X) hN
  obtain ⟨Q', σ, hσ₀, hσ₁, hx, hy, h₀', h₁'⟩ := pathSpace.exists_composite h₀ h₁ k₀ k₁
  refine ⟨Q', h₀', h₁', fun {Y} g {ψ ψ₁ ψ₂} hψ l₀ l₁ m₀ m₁ n₀ n₁ c ↦ ?_⟩
  have := Canon.mapSpace.kanComplex (X := Y) hM
  have := Canon.mapSpace.kanComplex (X := Y) hN
  refine (hoPullback.homotopyEquiv_trans _
    (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id])
    (by rw [Category.assoc, pathSpace.const_ev, Category.comp_id])
    (σ ≫ (ihom Δ[1]).map (Canon.mapSpace.precomp g N)) ?_ ?_ ?_ ?_ l₀ l₁ n₀ n₁ m₀ m₁ c).symm
  · rw [pathSpace.ofHom_ev, ← Category.assoc, ← pathSpace.ofHom_ev, hσ₀, pathSpace.ofHom_map]
  · rw [pathSpace.ofHom_ev, ← Category.assoc, ← pathSpace.ofHom_ev, hσ₁, pathSpace.ofHom_map]
  · rw [Category.assoc, pathSpace.map_ev, ← Category.assoc, hx, SSet.const_comp,
      Canon.mapSpace.precomp_ofHom, hψ]
  · rw [Category.assoc, pathSpace.map_ev, ← Category.assoc, hy]

/-- Pulling back along equal maps. -/
theorem mapπ₀_map_congr {φ : X ⟶ N} {φ' : X' ⟶ N} {f f' : X' ⟶ X} (e : f = f') (h : f ≫ φ = φ')
    (h' : f' ≫ φ = φ') (c : SSet.π₀ (sourceFibre Γ φ)) :
    SSet.mapπ₀ (map f h) c = SSet.mapπ₀ (map f' h') c := by
  subst e
  rfl

/-- Moving along equal paths. -/
theorem move_congr (hM : Canon.IsInjectivelyFibrant M) (hN : Canon.IsInjectivelyFibrant N)
    {φ φ₁ : X ⟶ N} {Q Q' : (Δ[1] : SSet.{0}) ⟶ Canon.mapSpace X N} (h : Q = Q')
    (h₀ : pathSpace.ofHom Q ≫ pathSpace.ev _ 0 = SSet.const (Canon.mapSpace.ofHom φ))
    (h₁ : pathSpace.ofHom Q ≫ pathSpace.ev _ 1 = SSet.const (Canon.mapSpace.ofHom φ₁))
    (k₀ : pathSpace.ofHom Q' ≫ pathSpace.ev _ 0 = SSet.const (Canon.mapSpace.ofHom φ))
    (k₁ : pathSpace.ofHom Q' ≫ pathSpace.ev _ 1 = SSet.const (Canon.mapSpace.ofHom φ₁))
    (c : SSet.π₀ (sourceFibre Γ φ)) : move hM hN Q h₀ h₁ c = move hM hN Q' k₀ k₁ c := by
  subst h
  rfl

end sourceFibre

end HigherCat

end
