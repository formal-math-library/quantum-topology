import Canon.LanglandsStatement.RankOne.Transform.Laws
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.ArrowLifting
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.LinearTransform.EdgeFamilies
import Canon.Lemmas.InfinityCat.LinearTransform.Families
import Canon.Lemmas.InfinityCat.LinearTransform.RightAdjointValue
import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Lemmas.InfinityCat.Operators.TensorTriple
import Canon.Lemmas.InfinityCat.RightAdjointValueNerve
import Canon.Lemmas.LanglandsStatement.RankOne.TensorValueIso

/-!
# What a Fourier transform does to a sheaf

An integral transform is constrained only at the squares of its data.  A square exists at every
object and every kernel: their tensor product is formed first, and one coCartesian square of
edges completes it.  So a Fourier transform takes `s` to a value at `q^* s ⊗ P` of a right adjoint
of `p^*`, for the Poincaré bundle `P` that it comes with.

## Main results

* `LanglandsTheory.RankOne.exists_transformSquare`: a square at given inputs, and its tensor
  product.
* `LanglandsTheory.RankOne.exists_tensor_value_of_isImageOf`: the image under an integral
  transform along two maps of prestacks.
* `LanglandsTheory.RankOne.exists_poincare_forall_value`: the images under a Fourier
  transform.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet
open InfinityCat

noncomputable section

namespace LanglandsTheory.RankOne

section Square

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}

/-- Given coCartesian edges `v` over `[1] → [0]`, `el` over `[2] → [1]` forgetting the last entry
and ending at the start of `v`, and `es` out of the start of `el` over the marked enlargement of
`[1] → [0]`, some object over `[0]` of the iterated action has image `v` and marked sides at
the ends of `es`. -/
theorem exists_iteratedVertex (hp : IsCoCartesianFibration p)
    (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (hv : ((ihom (Δ[1] : SSet.{u})).map p).app _ v =
      NDelta.markedArrow.app _ (NDelta.pt fun _ => ⦋0⦌))
    (hvc : IsCoCartesianEdge p (ihomEdge v)) (el es : C _⦋1⦌)
    (helc : IsCoCartesianEdge p el) (hesc : IsCoCartesianEdge p es)
    (hel : p.app _ el =
      ihomEdge (NDelta.markedArrow.app _ (NDelta.addMarked.{u}.app _ (NDelta.pt fun _ => ⦋0⦌))))
    (hes : p.app _ es = NDelta.addMarked.{u}.app _
      (ihomEdge (NDelta.markedArrow.app _ (NDelta.pt fun _ => ⦋0⦌))))
    (hw : C.δ 1 es = C.δ 1 el) (hlv : C.δ 0 el = C.δ 1 (ihomEdge v)) :
    ∃ y : (selfTensored (selfTensored.toBase p) : SSet.{u}) _⦋0⦌,
      ((selfTensored (selfTensored.toBase p)).ι ≫
          (ihom (Δ[1] : SSet.{u})).map (selfTensored.toOperad p)).app _ y = v ∧
        (selfTensored.toBase (selfTensored.toBase p)).app _ y = (NDelta.pt fun _ => ⦋0⦌) ∧
        (selfTensored.source (selfTensored.toBase p) ≫ selfTensored.source p).app _ y =
          C.δ 1 es ∧
        (selfTensored.toOperad (selfTensored.toBase p) ≫ selfTensored.source p).app _ y =
          C.δ 0 es := by
  have := quasicategory_nDelta_one.{u}
  let c : Fin 2 → (Δ[1] : SSet.{u}) _⦋0⦌ := fun i => stdSimplex.obj₀Equiv.symm i
  let sw : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ Δ[1] := lift (snd _ _) (fst _ _)
  have hsw₁ : ∀ i, lift (SSet.const (c i)) (𝟙 Δ[1]) ≫ sw = lift (𝟙 _) (SSet.const (c i)) :=
    fun i => by rw [comp_lift, lift_fst, lift_snd]
  have hsw₂ : ∀ i, lift (𝟙 Δ[1]) (SSet.const (c i)) ≫ sw = lift (SSet.const (c i)) (𝟙 _) :=
    fun i => by rw [comp_lift, lift_fst, lift_snd]
  let f : (NDelta.{u} 1) _⦋1⦌ := ihomEdge (NDelta.markedArrow.app _ (NDelta.pt fun _ => ⦋0⦌))
  let base : Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj (NDelta.{u} 1) :=
    SSet.yonedaEquiv.symm f ≫ NDelta.markedArrow
  let H : Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj (NDelta.{u} 1) := curry (sw ≫ uncurry base)
  have hf₀ : (NDelta.{u} 1).δ 1 f = NDelta.addMarked.{u}.app _ (NDelta.pt fun _ => ⦋0⦌) :=
    (ihomEdge_δ_one_eq _).trans
      (congrArg (fun φ => φ.app _ (NDelta.pt fun _ => ⦋0⦌)) NDelta.markedArrow_arrowEnd_zero)
  have hH : ∀ i, ihomEdge (H.app _ (c i)) =
      (NDelta.markedArrow ≫ arrowEnd _ i).app _ f := fun i => by
    rw [ihomEdge_app, uncurry_curry, ← Category.assoc, hsw₂,
      InfinityCat.lift_const_uncurry, Category.assoc,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hHs : H ≫ arrowEnd _ 0 =
      SSet.yonedaEquiv.symm (ihomEdge (NDelta.markedArrow.app _
        (NDelta.addMarked.{u}.app _ (NDelta.pt fun _ => ⦋0⦌)))) := by
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, curry_arrowEnd, ← Category.assoc, hsw₁, ← ihomEdge_app]
    refine congrArg ihomEdge ?_
    rw [NatTrans.comp_app_apply, yonedaEquiv_symm_app_zero, hf₀]
  obtain ⟨ev, hev⟩ := exists_ihomEdge_eq es
  let pr : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] := snd _ _
  obtain ⟨L, -, hL₀, hL₁, hLp, hLs, -⟩ := hp.exists_squares (K := (Δ[0] : SSet.{u})) ⊥ (pr ≫ H)
    (pr ≫ SSet.yonedaEquiv.symm el) (SSet.const ev) (SSet.const v)
    ((⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι ▷ Δ[1] ≫ pr ≫
      SSet.const ev)
    (by
      rw [Category.assoc, Category.assoc, SSet.yonedaEquiv_symm_comp, hel, hHs])
    (by
      rw [SSet.const_comp, ← Category.assoc ι₀, show (ι₀ : (Δ[0] : SSet.{u}) ⟶ _) ≫ pr =
        SSet.const (c 0) from by ext; rfl, SSet.const_comp]
      refine congrArg SSet.const (ihomEdge_injective ?_)
      rw [ihomEdge_map_app, hev, hes, hH, NDelta.markedArrow_arrowEnd_zero])
    (by
      rw [SSet.const_comp, ← Category.assoc ι₁, show (ι₁ : (Δ[0] : SSet.{u}) ⟶ _) ≫ pr =
        SSet.const (c 1) from by ext; rfl, SSet.const_comp]
      refine congrArg SSet.const (ihomEdge_injective ?_)
      rw [hv, hH, NDelta.markedArrow_arrowEnd_one]
      rfl)
    (by ext d ⟨⟨x, hx⟩, t⟩; exact absurd hx (by simp))
    (by
      rw [SSet.const_comp, ← Category.assoc ι₀, show (ι₀ : (Δ[0] : SSet.{u}) ⟶ _) ≫ pr =
        SSet.const (c 0) from by ext; rfl, SSet.const_comp, yonedaEquiv_symm_app_zero, ← hw,
        ← hev, ihomEdge_δ_one_eq]
      rfl)
    (by
      rw [SSet.const_comp, ← Category.assoc ι₁, show (ι₁ : (Δ[0] : SSet.{u}) ⟶ _) ≫ pr =
        SSet.const (c 1) from by ext; rfl, SSet.const_comp, yonedaEquiv_symm_app_one, hlv,
        ihomEdge_δ_one_eq]
      rfl)
    (by ext d ⟨⟨x, hx⟩, t⟩; exact absurd hx (by simp))
    (by ext d ⟨x, hx⟩; exact absurd hx (by simp))
    (by ext d ⟨x, hx⟩; exact absurd hx (by simp))
    (fun x => by rw [InfinityCat.const_app_vertex, hev]; exact hesc)
    (fun x => by rw [InfinityCat.const_app_vertex]; exact hvc)
  -- the square, seen as an edge of edges in the other direction
  let j : (Δ[1] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1] := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  let l : Δ[1] ⊗ Δ[1] ⟶ C := uncurry (j ≫ L)
  let σ : Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C := curry (sw ≫ l)
  have hj : j ≫ pr = 𝟙 _ := lift_snd _ _
  have hside : ∀ (i : Fin 2) (g : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C),
      lift (𝟙 _) (SSet.const (c i)) ≫ L = g →
        lift (𝟙 Δ[1]) (SSet.const (c i)) ≫ l =
          SSet.yonedaEquiv.symm (ihomEdge (g.app _ (stdSimplex.obj₀Equiv.symm 0))) := by
    rintro i g rfl
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, ← ihomEdge_app, NatTrans.comp_app_apply,
      NatTrans.comp_app_apply]
    refine congrArg ihomEdge (congrArg (L.app _) (Prod.ext ?_ ?_))
    · exact stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
    · rfl
  have hσ₀ : σ ≫ arrowEnd C 0 = SSet.yonedaEquiv.symm es := by
    rw [curry_arrowEnd, ← Category.assoc, hsw₁, hside 0 _ hL₀, InfinityCat.const_app_vertex, hev]
  have hσ₁ : σ ≫ arrowEnd C 1 = SSet.yonedaEquiv.symm (ihomEdge v) := by
    rw [curry_arrowEnd, ← Category.assoc, hsw₁, hside 1 _ hL₁, InfinityCat.const_app_vertex]
  have hl₀ : lift (SSet.const (c 0)) (𝟙 _) ≫ l = SSet.yonedaEquiv.symm el := by
    rw [InfinityCat.lift_const_uncurry, Category.assoc, hLs, reassoc_of% hj]
  have hσp : σ ≫ (ihom (Δ[1] : SSet.{u})).map p = base := by
    rw [← curry_natural_right, Category.assoc,
      show l ≫ p = sw ≫ uncurry base from by
        rw [← uncurry_natural_right, Category.assoc, hLp, reassoc_of% hj, uncurry_curry],
      ← Category.assoc, show sw ≫ sw = 𝟙 _ by
        rw [comp_lift, lift_fst, lift_snd, lift_fst_snd], Category.id_comp, curry_uncurry]
  have hle : Subcomplex.range σ ≤ selfTensored p := by
    refine selfTensored.range_le σ ?_ fun y => ?_
    · rw [hσp, ← map_arrowEnd, ← Category.assoc σ, hσp]
      simp only [base, Category.assoc, reassoc_of% NDelta.markedArrow_arrowEnd_one]
    · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
      rw [ihomEdge_app, uncurry_curry, ← Category.assoc, hsw₂]
      match i with
      | 0 => rw [hl₀, Equiv.apply_symm_apply]; exact helc
      | 1 =>
        refine isCoCartesianEdge_square hp.1 l ?_ ?_ ?_
        · rw [hl₀, Equiv.apply_symm_apply]; exact helc
        · rw [hside 0 _ hL₀, Equiv.apply_symm_apply, InfinityCat.const_app_vertex, hev]; exact hesc
        · rw [hside 1 _ hL₁, Equiv.apply_symm_apply, InfinityCat.const_app_vertex]; exact hvc
  let e := SSet.yonedaEquiv (Subcomplex.lift σ hle)
  have heo : (selfTensored.toOperad p).app _ e = ihomEdge v := by
    rw [← SSet.yonedaEquiv_comp, selfTensored.toOperad, ← Category.assoc, Subcomplex.lift_ι,
      hσ₁, Equiv.apply_symm_apply]
  have hes' : (selfTensored.source p).app _ e = es := by
    rw [← SSet.yonedaEquiv_comp, selfTensored.source, ← Category.assoc, Subcomplex.lift_ι,
      hσ₀, Equiv.apply_symm_apply]
  have heb : (selfTensored.toBase p).app _ e = f := by
    rw [selfTensored.toBase, NatTrans.comp_app_apply, heo, ← ihomEdge_map_app, hv]
  obtain ⟨k, hk⟩ := exists_ihomEdge_eq e
  have hkb : ((ihom (Δ[1] : SSet.{u})).map (selfTensored.toBase p)).app _ k =
      NDelta.markedArrow.app _ (NDelta.pt fun _ => ⦋0⦌) :=
    ihomEdge_injective (by rw [ihomEdge_map_app, hk, heb])
  have hend : (arrowEnd _ 1 ≫ selfTensored.toBase p).app _ k = (NDelta.pt fun _ => ⦋0⦌) := by
    rw [← map_arrowEnd, NatTrans.comp_app_apply, hkb, ← NatTrans.comp_app_apply,
      NDelta.markedArrow_arrowEnd_one]
    rfl
  have hmem : k ∈ (selfTensored (selfTensored.toBase p)).obj _ := by
    refine ⟨(vertex_mem_fullSubcomplex_iff _).2 ?_, ?_⟩
    · change IsCoCartesianEdge (selfTensored.toBase p) (ihomEdge k)
      rw [hk]
      exact selfTensored.isCoCartesianEdge_toBase hp (hes'.symm ▸ hesc)
    · change _ = (arrowEnd _ 1 ≫ selfTensored.toBase p ≫ NDelta.markedArrow).app _ k
      rw [← Category.assoc, NatTrans.comp_app_apply, hend]
      exact hkb
  refine ⟨⟨k, hmem⟩, ?_, hend, ?_, ?_⟩
  · refine ihomEdge_injective ?_
    change ihomEdge (((ihom (Δ[1] : SSet.{u})).map (selfTensored.toOperad p)).app _ k) = _
    rw [ihomEdge_map_app, hk, heo]
  · change (selfTensored.source p).app _ ((arrowEnd _ 0).app _ k) = _
    rw [← hes', ← δ_naturality_apply, ← hk, ihomEdge_δ_one_eq]
    rfl
  · change (selfTensored.source p).app _ ((arrowEnd _ 1).app _ k) = _
    rw [← hes', ← δ_naturality_apply, ← hk, ihomEdge_δ_zero_eq]
    rfl

end Square

/-- **A square at given inputs**: for a coCartesian edge that forgets the marked entry and a
kernel, in a symmetric monoidal infinity-category, some square has these inputs, lies over `[0]`
and has a tensor product of the marked entry and the kernel as its marked output. -/
theorem exists_transformSquare {V : SSet.{u}} {q : V ⟶ NFin.{u}} [hq : IsSymmetricMonoidal q]
    (v : ((ihom (Δ[1] : SSet.{u})).obj (associativeMonoidalTotal q)) _⦋0⦌)
    (hv : ((ihom (Δ[1] : SSet.{u})).map (associativeMonoidal q)).app _ v =
      NDelta.markedArrow.app _ (NDelta.pt fun _ => ⦋0⦌))
    (hvc : IsCoCartesianEdge (associativeMonoidal q) (ihomEdge v))
    (K : (deltaUnderlying 1 (associativeMonoidal q) : SSet.{u}) _⦋0⦌) :
    ∃ x : (transformSquares (associativeMonoidal q)) _⦋0⦌,
      (transformSquares.inputs (associativeMonoidal q)).app _ x = (v, K.1) ∧
      (transformSquares.output (associativeMonoidal q) ≫
          selfTensored.toBase (associativeMonoidal q)).app _ x = (NDelta.pt fun _ => ⦋0⦌) ∧
      IsTensorOf q
        ![(pullback.fst q (NDelta.cut.{u} 1)).app _ ((arrowEnd _ 0).app _ v),
          (pullback.fst q (NDelta.cut.{u} 1)).app _ K.1]
        ((pullback.fst q (NDelta.cut.{u} 1)).app _
          ((transformSquares.output (associativeMonoidal q) ≫
            selfTensored.source (associativeMonoidal q)).app _ x)) := by
  let qE := associativeMonoidal q
  let n₁ := NDelta.addMarked.{u}.app _ (NDelta.pt fun _ => ⦋0⦌)
  have hp := (isDeltaMonoidal_associativeMonoidal q).isCoCartesianFibration
  have sq := IsPullback.of_hasPullback q (NDelta.cut.{u} 1)
  have hqE : ∀ (Δ : SimplexCategoryᵒᵖ) (z : (associativeMonoidalTotal q).obj Δ),
      q.app Δ ((pullback.fst q (NDelta.cut.{u} 1)).app Δ z) =
        (NDelta.cut.{u} 1).app Δ (qE.app Δ z) := fun Δ z => by
    rw [← NatTrans.comp_app_apply, pullback.condition, NatTrans.comp_app_apply]; rfl
  have hw₁ : qE.app _ ((arrowEnd _ 0).app _ v) = n₁ := by
    rw [← NatTrans.comp_app_apply, ← map_arrowEnd, NatTrans.comp_app_apply, hv,
      ← NatTrans.comp_app_apply, NDelta.markedArrow_arrowEnd_zero]
  have hK : qE.app _ K.1 = NDelta.corolla 1 := (vertex_mem_fibre_iff _ _ _).1 K.2
  have hcut : ∀ z : (NDelta.{u} 1) _⦋0⦌, z = n₁ ∨ z = NDelta.corolla 1 →
      (NDelta.cut.{u} 1).app _ z = NFin.pt 1 := by
    rintro z (rfl | rfl)
    · exact ComposableArrows.ext₀ rfl
    · exact InfinityCat.cut_corolla
  -- the tensor product of the marked entry and the kernel
  obtain ⟨W, t, r₀, r₁, r₂, ⟨h₀, c₀⟩, ⟨h₁, c₁⟩, h₂, c₂⟩ :=
    Operators.exists_isTensorTriple (C := ⟨V, q, hq⟩)
      ⟨(pullback.fst q (NDelta.cut.{u} 1)).app _ ((arrowEnd _ 0).app _ v),
        (vertex_mem_fibre_iff _ _ _).2 (by rw [hqE, hw₁, hcut _ (Or.inl rfl)])⟩
      ⟨(pullback.fst q (NDelta.cut.{u} 1)).app _ K.1,
        (vertex_mem_fibre_iff _ _ _).2 (by rw [hqE, hK, hcut _ (Or.inr rfl)])⟩
  have hrho : ∀ i : Fin 2, (NDelta.cut.{u} 1).app _
      (NDelta.cellEdge.{u} (fun _ => ⦋2⦌) fun _ => i).edge = (NFin.rho 2 i).edge := by
    intro i
    refine (nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ ?_)
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  have hfold : (NDelta.cut.{u} 1).app _
      (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 3))).edge = (NFin.fold 2).edge := by
    refine (nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ ?_)
    funext j
    fin_cases j <;> rfl
  let fl := ihomEdge (NDelta.markedArrow.app _ n₁)
  let fr := ihomEdge (NDelta.lastIntervalArrow.app _ (NDelta.pt fun _ => ⦋0⦌ : (NDelta.{u} 1) _⦋0⦌))
  let fs := NDelta.addMarked.{u}.app _
    (ihomEdge (NDelta.markedArrow.app _ (NDelta.pt fun _ => ⦋0⦌)))
  have hfl : (NDelta.cut.{u} 1).app _ fl = (NFin.rho 2 0).edge := by
    rw [← hrho]
    refine congrArg _ ((congrArg (fun z => ihomEdge (NDelta.markedArrow.app _ z))
      (ComposableArrows.ext₀ rfl : n₁ = nerveEquiv.symm
        (DeltaN.addMarked.{u}.op.obj (op (DeltaN.of fun _ => ⦋0⦌))))).trans ?_)
    rw [InfinityCat.ihomEdge_markedArrow]
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
    refine congrArg Quiver.Hom.op (funext fun k => ?_)
    ext i : 3
    fin_cases i <;> rfl
  have hfr : (NDelta.cut.{u} 1).app _ fr = (NFin.rho 2 1).edge := by
    rw [← hrho]
    refine congrArg _ ((ihomEdge_curry_nerveHomotopy _ (op (DeltaN.of fun _ => ⦋0⦌))).trans ?_)
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
    refine congrArg Quiver.Hom.op (funext fun k => ?_)
    ext i : 3
    fin_cases i <;> rfl
  have hfs : (NDelta.cut.{u} 1).app _ fs = (NFin.fold 2).edge := by
    rw [← hfold]
    refine congrArg _ ?_
    simp only [fs]
    rw [show (NDelta.pt fun _ => ⦋0⦌ : (NDelta.{u} 1) _⦋0⦌) =
        nerveEquiv.symm (op (DeltaN.of fun _ => ⦋0⦌)) from
      ComposableArrows.ext₀ rfl, InfinityCat.ihomEdge_markedArrow]
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
    refine congrArg Quiver.Hom.op (funext fun k => ?_)
    ext i : 3
    fin_cases i <;> rfl
  -- its three edges over `N(Δᵒᵖ)`
  obtain ⟨el, hel₁, hel₂⟩ := exists_app_of_isPullback sq r₀.edge fl (h₀.trans hfl.symm)
  obtain ⟨er, her₁, her₂⟩ := exists_app_of_isPullback sq r₁.edge fr (h₁.trans hfr.symm)
  obtain ⟨es, hes₁, hes₂⟩ := exists_app_of_isPullback sq r₂.edge fs (h₂.trans hfs.symm)
  have hflsrc : (NDelta.{u} 1).δ 1 fl = NDelta.addMarked.{u}.app _ n₁ :=
    (ihomEdge_δ_one_eq _).trans
      (congrArg (fun φ => φ.app _ n₁) NDelta.markedArrow_arrowEnd_zero)
  have hfssrc : (NDelta.{u} 1).δ 1 fs = NDelta.addMarked.{u}.app _ n₁ := by
    rw [← δ_naturality_apply]
    exact congrArg _ ((ihomEdge_δ_one_eq _).trans
      (congrArg (fun φ => φ.app _ (NDelta.pt fun _ => ⦋0⦌)) NDelta.markedArrow_arrowEnd_zero))
  have hfrsrc : (NDelta.{u} 1).δ 1 fr = NDelta.addMarked.{u}.app _ n₁ := by
    refine (congrArg ((NDelta.{u} 1).δ 1)
      (ihomEdge_curry_nerveHomotopy _ (op (DeltaN.of fun _ => ⦋0⦌)))).trans ?_
    exact ComposableArrows.ext₀ rfl
  have hfrtgt : (NDelta.{u} 1).δ 0 fr = NDelta.corolla 1 := by
    refine (congrArg ((NDelta.{u} 1).δ 0)
      (ihomEdge_curry_nerveHomotopy _ (op (DeltaN.of fun _ => ⦋0⦌)))).trans ?_
    exact ComposableArrows.ext₀ rfl
  have hsl : (associativeMonoidalTotal q).δ 1 es = (associativeMonoidalTotal q).δ 1 el := by
    refine app_ext_of_isPullback sq ?_ ?_
    · rw [δ_naturality_apply, δ_naturality_apply, hes₁, hel₁, r₂.src_eq, r₀.src_eq]
    · rw [δ_naturality_apply, δ_naturality_apply, hes₂, hel₂, hflsrc, hfssrc]
  have hrl : (associativeMonoidalTotal q).δ 1 er = (associativeMonoidalTotal q).δ 1 es := by
    refine app_ext_of_isPullback sq ?_ ?_
    · rw [δ_naturality_apply, δ_naturality_apply, her₁, hes₁, r₁.src_eq, r₂.src_eq]
    · rw [δ_naturality_apply, δ_naturality_apply, her₂, hes₂, hfrsrc, hfssrc]
  have hlv : (associativeMonoidalTotal q).δ 0 el =
      (associativeMonoidalTotal q).δ 1 (ihomEdge v) := by
    refine Eq.trans ?_ (ihomEdge_δ_one_eq v).symm
    refine app_ext_of_isPullback sq ?_ ?_
    · rw [δ_naturality_apply, hel₁, r₀.tgt_eq]; rfl
    · rw [δ_naturality_apply, hel₂]
      refine ((ihomEdge_δ_zero_eq _).trans ?_).trans hw₁.symm
      exact congrArg (fun φ => φ.app _ n₁) NDelta.markedArrow_arrowEnd_one
  have hrK : (associativeMonoidalTotal q).δ 0 er = K.1 := by
    refine app_ext_of_isPullback sq ?_ ?_
    · rw [δ_naturality_apply, her₁, r₁.tgt_eq]
    · rw [δ_naturality_apply, her₂, hfrtgt]; exact hK.symm
  have hcc : ∀ {e : (associativeMonoidalTotal q) _⦋1⦌} {a b : V _⦋0⦌} (r : SSet.Edge a b),
      (pullback.fst q (NDelta.cut.{u} 1)).app _ e = r.edge → IsCoCartesianEdge q r.edge →
        IsCoCartesianEdge qE e := fun r h hr =>
    IsCoCartesianEdge.of_isPullback sq (h.symm ▸ hr)
  obtain ⟨y, hyv, hy₀, hyW, hyt⟩ := exists_iteratedVertex hp v hv hvc el es (hcc r₀ hel₁ c₀)
    (hcc r₂ hes₁ c₂) hel₂ hes₂ hsl hlv
  obtain ⟨k, hk⟩ := exists_ihomEdge_eq er
  let k' : (coCartesianArrows qE : SSet.{u}) _⦋0⦌ :=
    ⟨k, (vertex_mem_fullSubcomplex_iff _).2
      (show IsCoCartesianEdge qE (ihomEdge k) by rw [hk]; exact hcc r₁ her₁ c₁)⟩
  have hk₀ : (arrowEnd _ 0).app _ k = (associativeMonoidalTotal q).δ 1 es := by
    rw [← hrl, ← hk, ihomEdge_δ_one_eq]; rfl
  have hk₁ : (arrowEnd _ 1).app _ k = K.1 := by
    rw [← hrK, ← hk, ihomEdge_δ_zero_eq]; rfl
  have hkb : ((ihom (Δ[1] : SSet.{u})).map qE).app _ k =
      NDelta.lastIntervalArrow.app _ (NDelta.pt fun _ => ⦋0⦌) :=
    ihomEdge_injective (by rw [ihomEdge_map_app, hk]; exact her₂)
  obtain ⟨x, hxk, hxy⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback
      ((coCartesianArrows qE).ι ≫
        CartesianMonoidalCategory.lift (arrowEnd _ 0) ((ihom (Δ[1] : SSet.{u})).map qE))
      (CartesianMonoidalCategory.lift
        (selfTensored.source (selfTensored.toBase qE) ≫ selfTensored.source qE)
        (selfTensored.toBase (selfTensored.toBase qE) ≫ NDelta.lastIntervalArrow)))
    k' y (Prod.ext (hk₀.trans hyW.symm) (hkb.trans (congrArg _ hy₀).symm))
  have ho : (transformSquares.output qE).app _ x =
      (selfTensored.toOperad (selfTensored.toBase qE)).app _ y :=
    (NatTrans.comp_app_apply _ _ _ _).trans (congrArg _ hxy)
  refine ⟨x, Prod.ext ?_ ?_, ?_, ?_⟩
  · exact (congrArg (fun z => ((selfTensored (selfTensored.toBase qE)).ι ≫
      (ihom (Δ[1] : SSet.{u})).map (selfTensored.toOperad qE)).app _ z) hxy).trans hyv
  · exact (congrArg (fun z => ((coCartesianArrows qE).ι ≫ arrowEnd _ 1).app _ z) hxk).trans hk₁
  · rw [NatTrans.comp_app_apply, ho]
    exact hy₀
  · rw [NatTrans.comp_app_apply, ho]
    have e := (NatTrans.comp_app_apply _ _ _ _).symm.trans hyt
    rw [e, δ_naturality_apply, hes₁, r₂.tgt_eq]
    exact ⟨W, Fin.forall_fin_two.2 ⟨⟨r₀, c₀, h₀⟩, ⟨r₁, c₁, h₁⟩⟩, r₂, c₂, h₂⟩

section Value

open DerivedGeometry

variable {k : Type w} [CommRing k] [Algebra ℚ k] {Y W U : Prestack k}

/-- **The image of a sheaf under an integral transform** along `f` and `g` is the value of a right
adjoint of `g^*` at a tensor product of `f^*` of the sheaf with the kernel. -/
theorem exists_tensor_value_of_isImageOf {f : U ⟶ Y} {g : U ⟶ W}
    {Φ : (deltaUnderlying 1 (associativeMonoidal (Prestack.qcohProj U)) : SSet.{w + 1}) ⟶
      cocontinuousLinearFunctors.{w} (associativeMonoidal (Prestack.pointMonoidal k))
          (Prestack.tensoredQCohAlgebra Y)
        (Prestack.tensoredQCohAlgebra W)}
    (hΦ : IsIntegralTransform.{w} (associativeMonoidal (Prestack.pointMonoidal k))
      (associativeMonoidal (Prestack.qcohProj Y)) (Prestack.monoidalPullback (Prestack.toPoint Y))
      (Prestack.monoidalPullback (Prestack.toPoint W)) (Prestack.monoidalPullback f)
      (Prestack.monoidalPullback g) (Prestack.monoidalPullback_proj g) Φ)
    (K : (deltaUnderlying 1 (associativeMonoidal (Prestack.qcohProj U)) : SSet.{w + 1}) _⦋0⦌)
    {s : (Prestack.QCoh Y : SSet.{w + 1}) _⦋0⦌} {d : (Prestack.QCoh W : SSet.{w + 1}) _⦋0⦌}
    (h : Prestack.IsImageOf ((homVertexEquiv _ _).symm (Φ.app _ K).1) s d) :
    ∃ t : (Prestack.QCoh U : SSet.{w + 1}) _⦋0⦌,
      IsTensorOf (Prestack.qcohProj U)
        ![((Prestack.underlyingPullback f).app _ s).1,
          ((associativeUnderlying _).app _ K).1] t.1 ∧
      IsRightAdjointValueAt (Prestack.underlyingPullback g) t d := by
  have := quasicategory_dgAlgebra k
  have := Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) U
  obtain ⟨-, b, s', d', hbs, hbd, ⟨i⟩, ⟨j⟩⟩ := h
  obtain ⟨hf, -, hhB, -, -, ε, -, hε₁, -, hεv⟩ := hΦ
  let qB := associativeMonoidal (Prestack.qcohProj Y)
  let qE := associativeMonoidal (Prestack.qcohProj U)
  let fA := Prestack.monoidalPullback (Prestack.toPoint Y)
  let hB := Prestack.monoidalPullback f
  let v := ((ihom (Δ[1] : SSet.{w + 1})).map hB).app _
    ((leftModuleOfFunctor.arrow qB fA).app _ b.1)
  have hb : (selfTensored.toBase qB).app _
      ((pullback.snd fA (selfTensored.toOperad qB)).app _ b.1) = (NDelta.pt fun _ => ⦋0⦌) := by
    refine Eq.trans ?_ ((vertex_mem_fibre_iff _ _ _).1 b.2)
    have e : pullback.snd fA (selfTensored.toOperad qB) ≫ selfTensored.toBase qB =
        Prestack.tensoredQCohAlgebra Y ≫ associativeMonoidal (Prestack.pointMonoidal k) := by
      rw [selfTensored.toBase, ← reassoc_of% pullback.condition, hf.1]
      rfl
    exact (NatTrans.comp_app_apply _ _ _ _).symm.trans (congrArg (fun φ => φ.app _ b.1) e)
  have hv : ((ihom (Δ[1] : SSet.{w + 1})).map qE).app _ v =
      NDelta.markedArrow.app _ (NDelta.pt fun _ => ⦋0⦌) := by
    have e : (leftModuleOfFunctor.arrow qB fA ≫ (ihom (Δ[1] : SSet.{w + 1})).map hB) ≫
        (ihom (Δ[1] : SSet.{w + 1})).map qE =
        pullback.snd fA (selfTensored.toOperad qB) ≫ selfTensored.toBase qB ≫
          NDelta.markedArrow := by
      rw [Category.assoc, ← Functor.map_comp, hhB.1, ← selfTensored.ι_map]
      rfl
    rw [← hb]
    exact congrArg (fun φ => φ.app _ b.1) e
  have hvc : IsCoCartesianEdge qE (ihomEdge v) := by
    rw [ihomEdge_map_app]
    exact hhB.2 _ (selfTensored.isCoCartesianEdge_vertex _)
  obtain ⟨x, hxi, hxb, hxt⟩ := exists_transformSquare v hv hvc K
  obtain ⟨z, hzb, hzx⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback
      ((leftModuleOfFunctor.arrow qB fA ≫ (ihom (Δ[1] : SSet.{w + 1})).map hB) ⊗ₘ
        (deltaUnderlying 1 qE).ι)
      (transformSquares.inputs qE))
    ((b.1, K) : (leftModuleOfFunctor qB fA ⊗ (deltaUnderlying 1 qE : SSet.{w + 1})) _⦋0⦌) x
    hxi.symm
  obtain ⟨y, z', hz', hzc, hze⟩ := hεv z (by
    rw [hzx]; exact (NatTrans.comp_app_apply _ _ _ _).symm.trans hxb)
  let F := fibreMap (Prestack.monoidalPullback g) (Prestack.monoidalPullback_proj g)
    (NDelta.corolla.{w + 1} 1)
  let c := (pullback.snd (altSliceOver.forget (SSet.const y : Δ[0] ⟶ _)) F).app _ z'
  have hy : y.1 = (transformSquares.output qE ≫ selfTensored.source qE).app _ x := by
    refine (eq_end_of_pointsCylinder _ (SSet.yonedaEquiv.injective hze)).trans ?_
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hε₁ (op ⦋0⦌)) z
    have hι : (lift (SSet.const z) (𝟙 Δ[1])).app _ (stdSimplex.obj₀Equiv.symm 1) =
        (ι₁ : transformData qB fA hB qE ⟶ _ ⊗ Δ[1]).app _ z :=
      Prod.ext (InfinityCat.const_app_vertex z (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
        (stdSimplex.obj₀Equiv.injective rfl)
    simp only [NatTrans.comp_app_apply] at h₁
    simp only [NatTrans.comp_app_apply, hι, h₁]
    exact congrArg (fun a => (selfTensored.source qE).app _
      ((transformSquares.output qE).app _ a)) hzx
  have hyc : IsRightAdjointValueAt F y c := by
    have key : ∀ (t : Δ[0] ⟶ (deltaUnderlying 1 qE : SSet.{w + 1})), t = SSet.const y →
        ∃ v : (pullback F (altSliceOver.forget t) : SSet.{w + 1}) _⦋0⦌, SSet.IsHomTerminal _ v ∧
          (pullback.fst F (altSliceOver.forget t)).app _ v = c := by
      rintro t rfl
      refine ⟨(pullbackSymmetry (altSliceOver.forget _) F).hom.app _ z',
        (SSet.isHomTerminal_iff_of_iso _ z').2 hz', ?_⟩
      rw [← NatTrans.comp_app_apply, pullbackSymmetry_hom_comp_fst]
    exact key _ (SSet.yonedaEquiv_symm_zero y)
  refine ⟨(associativeUnderlying (Prestack.qcohProj U)).app _ y,
    Prestack.isTensorOf_and_isRightAdjointValueAt_of_iso i j ?_ ?_⟩
  · rw [← hy] at hxt
    refine (congrArg (fun a => IsTensorOf (Prestack.qcohProj U)
      ![a, ((associativeUnderlying _).app _ K).1]
      ((associativeUnderlying (Prestack.qcohProj U)).app _ y).1) ?_).mp hxt
    have hB' : hB ≫ pullback.fst (Prestack.qcohProj U) (NDelta.cut.{w + 1} 1) =
        pullback.fst (Prestack.qcohProj Y) (NDelta.cut.{w + 1} 1) ≫ Prestack.pullback f :=
      pullback.lift_fst _ _ _
    rw [show (arrowEnd _ 0).app _ v =
        hB.app _ ((leftModuleOfFunctor.source qB fA).app _ b.1) from by
      rw [← NatTrans.comp_app_apply, map_arrowEnd, NatTrans.comp_app_apply]; rfl,
      ← NatTrans.comp_app_apply, hB', NatTrans.comp_app_apply]
    exact congrArg ((Prestack.pullback f).app _) hbs
  · have := isIso_associativeUnderlying (Prestack.qcohProj U)
    have := isIso_associativeUnderlying (Prestack.qcohProj W)
    have hF : F ≫ associativeUnderlying (Prestack.qcohProj U) =
        associativeUnderlying (Prestack.qcohProj W) ≫ Prestack.underlyingPullback g := by
      refine (cancel_mono (Prestack.QCoh U).ι).1 ?_
      simp only [F, associativeUnderlying, Prestack.underlyingPullback, fibreMap, Category.assoc,
        Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
      rw [Prestack.monoidalPullback_fst]
    have h' := (isRightAdjointValueAt_iff_of_iso
      (asIso (associativeUnderlying (Prestack.qcohProj W)))
      (asIso (associativeUnderlying (Prestack.qcohProj U))) hF y c).1 hyc
    refine (congrArg (IsRightAdjointValueAt (Prestack.underlyingPullback g) _) ?_).mp h'
    refine Subtype.ext (Eq.trans (congrArg ((pullback.fst (Prestack.qcohProj W)
      (NDelta.cut.{w + 1} 1)).app _) (hzc.trans ?_)) hbd)
    refine congrArg _ ?_
    rw [hzb]
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (homVertexEquiv_symm_family (Φ ≫ Subcomplex.ι _) K) (op ⦋0⦌)) b.1
    rw [NatTrans.comp_app_apply] at h₁
    refine Eq.trans (congrArg _ ?_) h₁.symm
    exact Prod.ext rfl (InfinityCat.const_app_vertex _ _).symm

open ClassicalLanglands LanglandsStatement AlgebraicGeometry

variable {X : Over (Spec (CommRingCat.of k))} {Z : Prestack k}

/-- **The images of sheaves under a Fourier transform**: for one Poincaré bundle `P`, the image
of every sheaf is a value of a right adjoint of pullback along the projection to `Pic_dR`, at a
tensor product of the pullback of the sheaf with `P`. -/
theorem exists_poincare_forall_value
    {L : (Prestack.QCoh Z : SSet.{w + 1}) _⦋0⦌}
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {F : Prestack.tensoredQCoh (localSystems X Z) ⟶
      Prestack.tensoredQCoh (picardPrestack X).deRham}
    (hF : HasPoincareKernel L a m F) :
    ∃ P, HasPoincareLaws L a m P ∧
      ∀ (s : (Prestack.QCoh (localSystems X Z) : SSet.{w + 1}) _⦋0⦌)
        (d : (Prestack.QCoh (picardPrestack X).deRham : SSet.{w + 1}) _⦋0⦌),
        Prestack.IsImageOf F s d →
        ∃ t : (Prestack.QCoh (Prestack.prod (localSystems X Z) (picardPrestack X).deRham) :
            SSet.{w + 1}) _⦋0⦌,
          IsTensorOf (Prestack.qcohProj _) ![((Prestack.underlyingPullback (Prestack.prod.fst
            (localSystems X Z) (picardPrestack X).deRham)).app _ s).1, P.1] t.1 ∧
          IsRightAdjointValueAt (Prestack.underlyingPullback (Prestack.prod.snd
            (localSystems X Z) (picardPrestack X).deRham)) t d := by
  obtain ⟨Φ, K, hΦ, hP, rfl⟩ := hF
  exact ⟨_, hP, fun _ _ h => exists_tensor_value_of_isImageOf hΦ K h⟩

end Value

end LanglandsTheory.RankOne

end
