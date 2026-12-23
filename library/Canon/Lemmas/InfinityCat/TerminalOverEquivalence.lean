import Canon.Lemmas.InfinityCat.Descent.TerminalArrows
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.PresentableAlgebras.OverObjects

/-!
# Terminal objects over an object along an equivalence

For an equivalence `F : C ⟶ D` the terminal object of `F / d` is an invertible arrow to `d`: it
is the value at `d` of an inverse.

## Main results

* `InfinityCat.isInvertibleEdge_homotopy_of_isHomTerminal`: the arrow is invertible.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

namespace overObjects

variable {C D : SSet.{u}} {F : C ⟶ D} {d : D _⦋0⦌}

/-- Every object over `d` is that of an edge to `d`. -/
theorem exists_pointOfEdge_eq (x : (overObjects F d) _⦋0⦌) :
    ∃ (a : C _⦋0⦌) (δ : Edge (F.app _ a) d), (base F d).app _ x = a ∧
      δ.edge = SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
          homotopy (SSet.yonedaEquiv.symm x)) ∧
      SSet.yonedaEquiv (pointOfEdge δ) = x := by
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let fx : Δ[0] ⟶ overObjects F d := SSet.yonedaEquiv.symm x
  let r : Δ[1] ⟶ D := lift (SSet.const pt) (𝟙 Δ[1]) ≫ homotopy fx
  let a : C _⦋0⦌ := (base F d).app _ x
  have hfx : fx ≫ base F d = SSet.const a := by
    rw [show fx = SSet.const x from SSet.yonedaEquiv_symm_zero x, const_comp]
  have hend : ∀ j : Fin 2, r.app _ (stdSimplex.obj₀Equiv.symm j) =
      (homotopy fx).app _ (pt, stdSimplex.obj₀Equiv.symm j) := fun j =>
    congrArg (fun z => (homotopy fx).app _ (z, stdSimplex.obj₀Equiv.symm j))
      (InitialVertex.const_app_zero pt (stdSimplex.obj₀Equiv.symm j))
  have hι₀ : (ι₀ : (Δ[0] : SSet.{u}) ⟶ _).app _ pt = (pt, stdSimplex.obj₀Equiv.symm 0) :=
    Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)
  have hι₁ : (ι₁ : (Δ[0] : SSet.{u}) ⟶ _).app _ pt = (pt, stdSimplex.obj₀Equiv.symm 1) :=
    Prod.ext rfl (SSet.stdSimplex.ext _ _ fun _ => rfl)
  let δ : Edge (F.app _ a) d := Edge.mk (SSet.yonedaEquiv r)
    ((δ_yonedaEquiv_eq_app r 1).trans ((hend 0).trans
      ((congrArg ((homotopy fx).app _) hι₀).symm.trans
        ((congrArg (fun φ : Δ[0] ⟶ D => φ.app _ pt) (ι₀_homotopy fx)).trans
          ((congrArg (fun φ : Δ[0] ⟶ C => F.app _ (φ.app _ pt)) hfx).trans
            (congrArg (fun z => F.app _ z) (InitialVertex.const_app_zero a pt)))))))
    ((δ_yonedaEquiv_eq_app r 0).trans ((hend 1).trans
      ((congrArg ((homotopy fx).app _) hι₁).symm.trans
        ((congrArg (fun φ : Δ[0] ⟶ D => φ.app _ pt) (ι₁_homotopy fx)).trans
          (InitialVertex.const_app_zero d pt)))))
  refine ⟨a, δ, rfl, rfl, ?_⟩
  refine (Equiv.eq_symm_apply _).1 (hom_ext ?_ ?_)
  · rw [pointOfEdge_base]
    exact (SSet.yonedaEquiv_symm_zero a).trans hfx.symm
  · rw [homotopy_pointOfEdge]
    change snd _ _ ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv r) = homotopy fx
    rw [Equiv.symm_apply_apply]
    ext ⟨⟨q⟩⟩ ⟨z, t⟩
    exact congrArg (fun z => (homotopy fx).app _ (z, t))
      (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)

/-- The object of `C` of an edge to `d`. -/
theorem base_app_pointOfEdge {a : C _⦋0⦌} (δ : Edge (F.app _ a) d) :
    (base F d).app _ (SSet.yonedaEquiv (pointOfEdge δ)) = a := by
  rw [← SSet.yonedaEquiv_comp, pointOfEdge_base, Equiv.apply_symm_apply]

/-- An edge over `d` is a map of sources that commutes with the arrows in the homotopy
category. -/
theorem homMk_comp_homMk_of_edge_pointOfEdge [Quasicategory D] {a b : C _⦋0⦌}
    {δ : Edge (F.app _ a) d} {ε : Edge (F.app _ b) d}
    (e : Edge (SSet.yonedaEquiv (pointOfEdge δ)) (SSet.yonedaEquiv (pointOfEdge ε))) :
    HomotopyCategory.homMk
          (((e.map (base F d)).ofEq (base_app_pointOfEdge δ) (base_app_pointOfEdge ε)).map
            F).toTruncated ≫
        HomotopyCategory.homMk ε.toTruncated =
      HomotopyCategory.homMk δ.toTruncated := by
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let fe : Δ[1] ⟶ overObjects F d := SSet.yonedaEquiv.symm e.edge
  have h1 : SSet.stdSimplex.δ (n := 0) 1 ≫ fe = pointOfEdge δ := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, Equiv.symm_apply_apply]
  have h0 : SSet.stdSimplex.δ (n := 0) 0 ≫ fe = pointOfEdge ε := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, Equiv.symm_apply_apply]
  refine homMk_comp_homMk_of_edge (homotopy fe) _ δ ε ?_ ?_ ?_ ?_
  · exact (ι₀_homotopy fe).trans (congrArg (· ≫ F) (SSet.yonedaEquiv_symm_comp _ _))
  · exact ι₁_homotopy fe
  · refine Eq.trans ?_ (show lift (SSet.const pt) (𝟙 Δ[1]) ≫ homotopy (pointOfEdge δ) = _ from by
      rw [homotopy_pointOfEdge, ← Category.assoc, lift_snd, Category.id_comp])
    rw [← h1, homotopy_comp, ← Category.assoc]
    rfl
  · refine Eq.trans ?_ (show lift (SSet.const pt) (𝟙 Δ[1]) ≫ homotopy (pointOfEdge ε) = _ from by
      rw [homotopy_pointOfEdge, ← Category.assoc, lift_snd, Category.id_comp])
    rw [← h0, homotopy_comp, ← Category.assoc]
    rfl

end overObjects

/-- The arrow of a terminal object of `F / d`, for an equivalence `F`, is invertible. -/
theorem isInvertibleEdge_homotopy_of_isHomTerminal {C D : SSet.{u}} {F : C ⟶ D}
    (hF : IsEquivalence F) {d : D _⦋0⦌} {v : (overObjects F d) _⦋0⦌}
    (hv : SSet.IsHomTerminal _ v) :
    IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
        overObjects.homotopy (SSet.yonedaEquiv.symm v)))) := by
  have := hF.1
  have := hF.2.1
  have := quasicategory_overObjects F d
  have hfin := (isStronglyFinal_iff_isHomTerminal v).2 hv
  have hcons := overObjects.isConservative_base F d
  let L := mapHomotopyCategory ((truncation 2).map F)
  have hL : L.IsEquivalence := isEquivalence_hoFunctor_map hF
  obtain ⟨R, ε, -, hεedge, rfl⟩ := overObjects.exists_pointOfEdge_eq v
  let ψ₀ := L.objObjPreimageIso (HomotopyCategory.mk d)
  obtain ⟨a, ha⟩ : ∃ a : C _⦋0⦌, L.objPreimage (HomotopyCategory.mk d) = HomotopyCategory.mk a :=
    ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ := TwoCells.exists_homMk_eq
    (x := F.app _ a) (y := d) (L.map (eqToHom ha.symm) ≫ ψ₀.hom)
  have hψiso : IsIso (HomotopyCategory.homMk ψ.toTruncated) := by
    rw [hψ]
    exact IsIso.comp_isIso' (Functor.map_isIso L _) (Iso.isIso_hom ψ₀)
  have hmap : ∀ {x y : C _⦋0⦌} (f : Edge x y), L.map (HomotopyCategory.homMk f.toTruncated) =
      HomotopyCategory.homMk (f.map F).toTruncated := fun f =>
    Truncated.mapHomotopyCategory_homMk _ _
  obtain ⟨e⟩ := hfin.nonempty_edge (SSet.yonedaEquiv (overObjects.pointOfEdge ψ))
  obtain ⟨e'⟩ := overObjects.nonempty_edge_pointOfEdge ψ (fun x δ => by
    let w := HomotopyCategory.homMk δ.toTruncated ≫
      (asIso (HomotopyCategory.homMk ψ.toTruncated)).inv
    obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq (x := x) (y := a)
      (L.preimage (show L.obj (HomotopyCategory.mk x) ⟶ L.obj (HomotopyCategory.mk a) from w))
    refine ⟨f, ?_⟩
    have h1 : HomotopyCategory.homMk (f.map F).toTruncated = w :=
      (hmap f).symm.trans ((congrArg L.map hf).trans (L.map_preimage _))
    rw [h1, Category.assoc, asIso_inv, IsIso.inv_hom_id, Category.comp_id])
    (SSet.yonedaEquiv (overObjects.pointOfEdge ε))
  let me := HomotopyCategory.homMk e.toTruncated
  let me' := HomotopyCategory.homMk e'.toTruncated
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (me' ≫ me)
  obtain ⟨c', hc'⟩ := TwoCells.exists_homMk_eq (me ≫ me')
  have i₁ : IsIso (me' ≫ me) :=
    hc ▸ (isInvertibleEdge_iff_isIso_class c).1 (hfin.isInvertibleEdge hfin c)
  have i₂ : IsIso (me ≫ me') := by
    refine hc' ▸ (isInvertibleEdge_iff_isIso_class c').1 (hcons c' ?_)
    let h := (c'.map (overObjects.base F d)).ofEq (overObjects.base_app_pointOfEdge ψ)
      (overObjects.base_app_pointOfEdge ψ)
    suffices h' : IsInvertibleEdge h from isInvertibleEdge_of_edge_eq (f := h) rfl h'
    refine (isInvertibleEdge_iff_isIso_class h).2 ?_
    have := overObjects.homMk_comp_homMk_of_edge_pointOfEdge c'
    rw [← hmap] at this
    have hid : L.map (HomotopyCategory.homMk h.toTruncated) = 𝟙 _ :=
      (cancel_mono (HomotopyCategory.homMk ψ.toTruncated)).1
        (this.trans (Category.id_comp _).symm)
    have : IsIso (L.map (HomotopyCategory.homMk h.toTruncated)) := hid ▸ inferInstance
    exact isIso_of_fully_faithful L _
  have : IsSplitMono me :=
    ⟨⟨⟨me' ≫ inv (me ≫ me'), by rw [← Category.assoc, IsIso.hom_inv_id]⟩⟩⟩
  have : IsSplitEpi me :=
    ⟨⟨⟨inv (me' ≫ me) ≫ me', by rw [Category.assoc, IsIso.inv_hom_id]⟩⟩⟩
  have he : IsIso me := isIso_of_mono_of_isSplitEpi me
  let g := (e.map (overObjects.base F d)).ofEq (overObjects.base_app_pointOfEdge ψ)
    (overObjects.base_app_pointOfEdge ε)
  have hg : IsIso (HomotopyCategory.homMk g.toTruncated) :=
    (isInvertibleEdge_iff_isIso_class g).1 (isInvertibleEdge_of_edge_eq
      (f := e.map (overObjects.base F d)) (f' := g) rfl
      (((isInvertibleEdge_iff_isIso_class e).2 he).map (overObjects.base F d)))
  have key := overObjects.homMk_comp_homMk_of_edge_pointOfEdge e
  rw [← hmap] at key
  refine isInvertibleEdge_of_edge_eq (f := ε) hεedge ((isInvertibleEdge_iff_isIso_class ε).2 ?_)
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ (L.map (HomotopyCategory.homMk g.toTruncated)) _
    (Functor.map_isIso L _) (key ▸ hψiso)

end InfinityCat
