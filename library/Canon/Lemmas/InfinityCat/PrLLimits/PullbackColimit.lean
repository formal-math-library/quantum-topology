import Canon.InfinityCat.OperadFibration
import Canon.Lemmas.InfinityCat.PrLLimits.SliceFibration
import Canon.Lemmas.InfinityCat.OverSliceColimit
import Canon.Lemmas.InfinityCat.SectionColimitFull

/-!
# Colimits in a pullback along an isofibration

In a pullback of quasicategories along an isofibration a cocone is a colimit cocone when both
projections of it and the common image are colimit cocones, and colimits that the two maps to
the base preserve exist. So colimits in a pullback of cocomplete infinity-categories along
cocontinuous functors are computed in the two factors (Lurie, *Higher topos theory*, Lemma
5.4.5.5).

## Main results

* `InfinityCat.IsColimitCocone.of_isPullback_innerFibration`
* `InfinityCat.exists_isColimitCocone_pullback`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {K M C B P : SSet.{u}} [Quasicategory B] {f : M ⟶ B} {g : C ⟶ B} {a : P ⟶ M} {b : P ⟶ C}

/-- A cocone in a pullback along an inner fibration whose two projections and common image are
colimit cocones is a colimit cocone. -/
theorem IsColimitCocone.of_isPullback_innerFibration [InnerFibration g] (sq : IsPullback a b f g)
    {h : K ⊗ Δ[1] ⟶ P} {x : P _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    (ha : IsColimitCocone (h ≫ a) (a.app _ x)) (hb : IsColimitCocone (h ≫ b) (b.app _ x))
    (hf : IsColimitCocone ((h ≫ b) ≫ g) (g.app _ (b.app _ x))) : IsColimitCocone h x := by
  refine (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x rfl hx).2 fun n σ hσ ↦ ?_
  let pa := altSlice.postcomp (p := ι₀ ≫ h) a rfl
  let pb := altSlice.postcomp (p := ι₀ ≫ h) b rfl
  have hq : ((ι₀ ≫ h) ≫ a) ≫ f = ((ι₀ ≫ h) ≫ b) ≫ g := by simp only [Category.assoc, sq.w]
  let pf := altSlice.postcomp (p := (ι₀ ≫ h) ≫ a) f hq
  let pg := altSlice.postcomp (p := (ι₀ ≫ h) ≫ b) g rfl
  have hva := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf (h ≫ a) (a.app _ x)
    (Category.assoc _ _ _).symm (ι₁_comp_comp_eq_const _ hx)).1 ha
  have hvb := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf (h ≫ b) (b.app _ x)
    (Category.assoc _ _ _).symm (ι₁_comp_comp_eq_const _ hx)).1 hb
  rw [← altSlice.postcomp_app_coconeVertexOf a h x rfl hx] at hva
  rw [← altSlice.postcomp_app_coconeVertexOf b h x rfl hx] at hvb
  have hvg : IsStronglyInitial (pg.app _ (pb.app _ (altSlice.coconeVertexOf h x rfl hx))) := by
    rw [altSlice.postcomp_app_coconeVertexOf b h x rfl hx,
      altSlice.postcomp_app_coconeVertexOf g (h ≫ b) (b.app _ x) (Category.assoc _ _ _).symm
        (ι₁_comp_comp_eq_const _ hx)]
    exact (isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ _ _).1 hf
  obtain ⟨uM, huM⟩ := hva n (σ ≫ pa) (congrArg (pa.app _) hσ)
  have : InnerFibration pg := altSlice.innerFibration_postcomp g _
  obtain ⟨uC, huC, huC'⟩ := hvb.isInitialOver hvg n (σ ≫ pb) (uM ≫ pf) (by
    refine (Category.assoc σ pb pg).trans (Eq.trans (congrArg (σ ≫ ·) ?_)
      ((Category.assoc σ pa pf).symm.trans
        ((congrArg (· ≫ pf) huM).symm.trans (Category.assoc _ _ _))))
    ext m s
    refine altSlice.obj_ext ?_ ?_
    · change (s.1.1 ≫ b) ≫ g = (s.1.1 ≫ a) ≫ f
      simp only [Category.assoc, sq.w]
    · change (s.1.2 ≫ b) ≫ g = (s.1.2 ≫ a) ≫ f
      simp only [Category.assoc, sq.w]) (congrArg (pb.app _) hσ)
  obtain ⟨G, v, hG₀, hG₁, rfl⟩ := altSlice.exists_lift_eq σ
  obtain ⟨U, w, hU₀, hU₁, rfl⟩ := altSlice.exists_lift_eq uM
  obtain ⟨T, t, hT₀, hT₁, rfl⟩ := altSlice.exists_lift_eq uC
  simp only [pa, pb, altSlice.comp_lift, altSlice.lift_postcomp] at huM huC
  simp only [pf, pg, altSlice.lift_postcomp] at huC'
  obtain ⟨hUG, hwv⟩ := altSlice.eq_of_lift_eq huM
  obtain ⟨hTG, htv⟩ := altSlice.eq_of_lift_eq huC
  obtain ⟨hTU, htw⟩ := altSlice.eq_of_lift_eq huC'
  refine ⟨altSlice.lift (sq.lift U T hTU.symm) (sq.lift w t htw.symm) ?_ ?_, ?_⟩
  · refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, sq.lift_fst, hU₀]; simp only [Category.assoc]
    · rw [Category.assoc, sq.lift_snd, hT₀]; simp only [Category.assoc]
  · refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, sq.lift_fst, hU₁, Category.assoc, sq.lift_fst]
    · rw [Category.assoc, sq.lift_snd, hT₁, Category.assoc, sq.lift_snd]
  · rw [altSlice.comp_lift]
    congr 1
    · refine sq.hom_ext ?_ ?_
      · rw [Category.assoc, sq.lift_fst, hUG]
      · rw [Category.assoc, sq.lift_snd, hTG]
    · refine sq.hom_ext ?_ ?_
      · rw [Category.assoc, sq.lift_fst, hwv]
      · rw [Category.assoc, sq.lift_snd, htv]

omit [Quasicategory B] in
/-- A colimit cocone moves along an isofibration to lie over any colimit cocone of the image
diagram, when its own image is a colimit cocone. -/
theorem IsColimitCocone.exists_over (hg : IsIsofibration g) {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌}
    (hh : IsColimitCocone h x) (hhg : IsColimitCocone (h ≫ g) (g.app _ x))
    {c : K ⊗ Δ[1] ⟶ B} {y : B _⦋0⦌} (hc : IsColimitCocone c y)
    (hc₀ : ι₀ ≫ c = ι₀ ≫ h ≫ g) :
    ∃ (h' : K ⊗ Δ[1] ⟶ C) (x' : C _⦋0⦌), ι₀ ≫ h' = ι₀ ≫ h ∧ IsColimitCocone h' x' ∧
      h' ≫ g = c ∧ g.app _ x' = y := by
  obtain ⟨hCq, hBq, hgi, hlift⟩ := hg
  obtain ⟨hx, hs⟩ := id hh
  obtain ⟨hy, -⟩ := id hc
  obtain ⟨hgx, ⟨e⟩⟩ := hhg.exists_edge_coconeVertexOf hc₀ hy
  have hinv : IsInvertibleEdge (e.map (altSlice.forget (ι₀ ≫ h ≫ g))) :=
    (hhg.iff_isInvertibleEdge hgx hc₀ hy e).1 hc
  obtain ⟨⟨⟨G, v⟩, hG₀, hG₁⟩, hsrc, htgt⟩ := e
  dsimp only at hG₀ hG₁
  have hs₁ : ((K ◁ stdSimplex.δ 1) ▷ Δ[1]) ≫ G = (fst K Δ[0] ▷ Δ[1]) ≫ h ≫ g :=
    congrArg (fun s => s.1.1) hsrc
  have ht₁ : ((K ◁ stdSimplex.δ 0) ▷ Δ[1]) ≫ G = (fst K Δ[0] ▷ Δ[1]) ≫ c :=
    congrArg (fun s => s.1.1) htgt
  have hv₁ : stdSimplex.δ 1 ≫ v = SSet.const (g.app _ x) := congrArg (fun s => s.1.2) hsrc
  have hv₀ : stdSimplex.δ 0 ≫ v = SSet.const y := congrArg (fun s => s.1.2) htgt
  let ev : Edge (g.app _ x) y := Edge.mk (SSet.yonedaEquiv v)
    ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hv₁).trans (SSet.yonedaEquiv_const _)))
    ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hv₀).trans (SSet.yonedaEquiv_const _)))
  have hev : IsInvertibleEdge ev := by
    refine isInvertibleEdge_of_edge_eq ?_ hinv
    rfl
  obtain ⟨x', ê, ⟨Iê⟩, hêv⟩ := hlift x y ev hev.nonempty_invStruct
  have hêg : SSet.yonedaEquiv.symm ê.edge ≫ g = v := SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; exact hêv)
  let v' : Δ[1] ⊗ (Δ[1] ⊗ K) ⟶ B :=
    lift (lift (snd _ _ ≫ snd _ _) (fst _ _)) (snd _ _ ≫ fst _ _) ≫ G
  obtain ⟨k, hk₀, hk₁⟩ := exists_cylinder_ends (T := K) (snd Δ[1] K ≫ ι₀ ≫ h)
    (fst Δ[1] K ≫ SSet.yonedaEquiv.symm ê.edge)
  obtain ⟨l, hlk, hl₀, hlv⟩ := exists_lift_homotopy_zero (p := g) (endsSub K) vertex_mem_endsSub k
    ((β_ Δ[1] K).hom ≫ h) v'
    (by
      ext d ⟨⟨t, z⟩, hz⟩
      obtain ⟨i, rfl⟩ := exists_eq_of_mem_endsSub hz
      obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
      · exact hk₀ d _ z hz
      · refine (hk₁ d _ z hz).trans ?_
        refine Eq.trans ?_ (congrArg (fun φ : K ⟶ C => φ.app d z) hx).symm
        exact congrArg (fun φ : K ⟶ C => φ.app d z)
          (show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[1]) ≫
              SSet.yonedaEquiv.symm ê.edge = SSet.const x by
            rw [const_comp, yonedaEquiv_symm_app_zero]; exact congrArg SSet.const ê.src_eq))
    (by
      ext d ⟨s, ⟨⟨t, z⟩, hz⟩⟩
      obtain ⟨i, rfl⟩ := exists_eq_of_mem_endsSub hz
      obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
      · exact (congrArg (g.app d) (hk₀ d s z hz)).trans
          (congrArg (fun φ : K ⊗ Δ[1] ⟶ B => φ.app d (z, s)) hG₀).symm
      · exact ((congrArg (g.app d) (hk₁ d s z hz)).trans
          (congrArg (fun φ : Δ[1] ⟶ B => φ.app d s) hêg)).trans
          (congrArg (fun φ : K ⊗ Δ[1] ⟶ B => φ.app d (z, s)) hG₁).symm)
    (by
      ext d ⟨t, z⟩
      exact (congrArg (fun φ : (K ⊗ Δ[0]) ⊗ Δ[1] ⟶ B =>
        φ.app d ((z, (SSet.const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[0]).app d z), t))
          hs₁).symm.trans (congrArg (G.app d) (Prod.ext (Prod.ext rfl
            (SSet.stdSimplex.ext _ _ fun j => rfl)) rfl)))
    fun m b hb hbA => by
      let b₀ := (Δ[1] ⊗ K : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b
      have h0 : b₀.1 = endSimplex (op ⦋0⦌) 0 := SSet.stdSimplex.ext _ _ fun i => by
        exact (ends_of_notMem_endsSub hbA).1
      have := hgi
      have := hBq
      have := hCq
      refine isCoCartesianEdge_of_invStruct (p := g) ?_
      have e : lift (𝟙 Δ[1]) (SSet.const (⟨b₀, vertex_mem_endsSub b₀⟩ :
          (endsSub K : SSet.{u}) _⦋0⦌)) ≫ k = SSet.const ((ι₀ ≫ h).app _ b₀.2) := by
        ext d s
        have hz := (endsSub K).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertex_mem_endsSub b₀)
        have e₁ : (Δ[1] ⊗ K : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op b₀ =
            (endSimplex d 0, K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op b₀.2) :=
          Prod.ext ((congrArg ((Δ[1] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op) h0).trans
            (map_endSimplex _ _)) rfl
        refine (congrArg (fun z => k.app d (s, z)) (Subtype.ext e₁ :
          (⟨_, hz⟩ : (endsSub K : SSet.{u}).obj d) = ⟨_, e₁ ▸ hz⟩)).trans ((hk₀ d s _ _).trans ?_)
        exact NatTrans.naturality_apply (ι₀ ≫ h) _ b₀.2
      rw [e]
      exact ⟨(({ inv := Edge.id _
                 homInvId := Edge.CompStruct.idCompId _
                 invHomId := Edge.CompStruct.idCompId _ } :
          (Edge.id ((ι₀ ≫ h).app (op ⦋0⦌) b₀.2)).InvStruct)).ofEq
        (congrArg (fun θ => C.map (Quiver.Hom.op θ) _)
          (Subsingleton.elim (SimplexCategory.σ 0) ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0)))⟩
  let h' : K ⊗ Δ[1] ⟶ C :=
    (β_ K Δ[1]).hom ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l
  have hh'₀ : ι₀ ≫ h' = ι₀ ≫ h := by
    ext d z
    exact (congrArg (fun φ => φ.app d (endSimplex d 1,
      (⟨(endSimplex d 0, z), endSimplex_mem_endsSub 0 z⟩ : (endsSub K : SSet.{u}).obj d))) hlk).trans
      (hk₀ d _ z _)
  have hh'₁ : ι₁ ≫ h' = SSet.const x' := by
    ext d z
    refine (congrArg (fun φ => φ.app d (endSimplex d 1,
      (⟨(endSimplex d 1, z), endSimplex_mem_endsSub 1 z⟩ : (endsSub K : SSet.{u}).obj d))) hlk).trans
      ((hk₁ d _ z _).trans ?_)
    exact congrArg (fun φ : K ⟶ C => φ.app d z)
      (show (SSet.const (stdSimplex.obj₀Equiv.symm 1) : K ⟶ Δ[1]) ≫
          SSet.yonedaEquiv.symm ê.edge = SSet.const x' by
        rw [const_comp, yonedaEquiv_symm_app_one]; exact congrArg SSet.const ê.tgt_eq)
  have hh'g : h' ≫ g = c := by
    ext d ⟨z, t⟩
    refine (congrArg (fun φ => φ.app d (endSimplex d 1, (t, z))) hlv).trans ?_
    exact (congrArg (G.app d) (Prod.ext (Prod.ext rfl
      (SSet.stdSimplex.ext _ _ fun j => rfl)) rfl)).trans (congrArg
        (fun φ : (K ⊗ Δ[0]) ⊗ Δ[1] ⟶ B =>
          φ.app d ((z, (SSet.const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[0]).app d z), t)) ht₁)
  refine ⟨h', x', hh'₀, ?_, hh'g, ?_⟩
  · let Gl : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ C := lift (fst _ _ ≫ snd _ _) (lift (snd _ _) (fst _ _ ≫ fst _ _)) ≫ l
    have hGl₀ : ι₀ ≫ Gl = fst K Δ[1] ≫ ι₀ ≫ h := by
      ext d ⟨z, s⟩
      exact (congrArg (fun φ => φ.app d (s, (⟨(endSimplex d 0, z), endSimplex_mem_endsSub 0 z⟩ :
        (endsSub K : SSet.{u}).obj d))) hlk).trans (hk₀ d s z _)
    have hGl₁ : ι₁ ≫ Gl = snd K Δ[1] ≫ SSet.yonedaEquiv.symm ê.edge := by
      ext d ⟨z, s⟩
      exact (congrArg (fun φ => φ.app d (s, (⟨(endSimplex d 1, z), endSimplex_mem_endsSub 1 z⟩ :
        (endsSub K : SSet.{u}).obj d))) hlk).trans (hk₁ d s z _)
    let e' : Edge (altSlice.coconeVertex h x hx) (altSlice.coconeVertexOf h' x' hh'₀ hh'₁) :=
      Edge.mk ⟨⟨Gl, SSet.yonedaEquiv.symm ê.edge⟩, hGl₀, hGl₁⟩
        (altSlice.obj_ext (by
            ext d ⟨⟨z, o⟩, t⟩
            refine Eq.trans ?_ (congrArg (fun φ => φ.app d (t, z)) hl₀)
            exact congrArg (l.app d) (Prod.ext (SSet.stdSimplex.ext _ _ fun j =>
              congrArg (Fin.succAbove (1 : Fin 2))
                (Subsingleton.elim (α := Fin 1) ((stdSimplex.objEquiv o).toOrderHom j) 0)) rfl))
          (SSet.yonedaEquiv.injective ((stdSimplex.yonedaEquiv_δ_comp _ _).trans
            ((congrArg (C.δ 1) (Equiv.apply_symm_apply _ _)).trans
              (ê.src_eq.trans (SSet.yonedaEquiv_const _).symm)))))
        (altSlice.obj_ext (by
            ext d ⟨⟨z, o⟩, t⟩
            exact congrArg (l.app d) (Prod.ext (SSet.stdSimplex.ext _ _ fun j =>
              congrArg (Fin.succAbove (0 : Fin 2))
                (Subsingleton.elim (α := Fin 1) ((stdSimplex.objEquiv o).toOrderHom j) 0)) rfl))
          (SSet.yonedaEquiv.injective ((stdSimplex.yonedaEquiv_δ_comp _ _).trans
            ((congrArg (C.δ 0) (Equiv.apply_symm_apply _ _)).trans
              (ê.tgt_eq.trans (SSet.yonedaEquiv_const _).symm)))))
    refine (hh.iff_isInvertibleEdge hx hh'₀ hh'₁ e').2 ?_
    exact isInvertibleEdge_of_edge_eq (f := ê) (Equiv.apply_symm_apply _ _).symm
      ⟨Iê.inv, Iê.inv, ⟨Iê.homInvId⟩, ⟨Iê.invHomId⟩⟩
  · have := congrArg (fun φ : Δ[1] ⟶ B =>
      φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) hêg
    rw [← yonedaEquiv_symm_app_one ev.edge |>.trans ev.tgt_eq]
    change g.app _ x' = (SSet.yonedaEquiv.symm (SSet.yonedaEquiv v)).app _ _
    rw [Equiv.symm_apply_apply]
    refine Eq.trans ?_ this
    exact congrArg (g.app _) ((yonedaEquiv_symm_app_one ê.edge).trans ê.tgt_eq).symm

/-- A diagram in a pullback along an isofibration has a colimit over given colimits of its first
projection when the second has one and both are preserved. -/
theorem exists_isColimitCocone_pullback (hg : IsIsofibration g) (sq : IsPullback a b f g)
    (p : K ⟶ P) {h₁ : K ⊗ Δ[1] ⟶ M} {x₁ : M _⦋0⦌} (hp₁ : ι₀ ≫ h₁ = p ≫ a)
    (hh₁ : IsColimitCocone h₁ x₁) (hf₁ : IsColimitCocone (h₁ ≫ f) (f.app _ x₁))
    {h₂ : K ⊗ Δ[1] ⟶ C} {x₂ : C _⦋0⦌} (hp₂ : ι₀ ≫ h₂ = p ≫ b)
    (hh₂ : IsColimitCocone h₂ x₂) (hf₂ : IsColimitCocone (h₂ ≫ g) (g.app _ x₂)) :
    ∃ (h : K ⊗ Δ[1] ⟶ P) (x : P _⦋0⦌), ι₀ ≫ h = p ∧ IsColimitCocone h x ∧
      h ≫ a = h₁ ∧ a.app _ x = x₁ ∧ IsColimitCocone (h ≫ b) (b.app _ x) := by
  have : InnerFibration g := hg.2.2.1
  obtain ⟨h', x', hh'₀, hh', hh'g, hx'g⟩ := hh₂.exists_over hg hf₂ hf₁
    (by rw [← Category.assoc, hp₁, Category.assoc, sq.w, ← Category.assoc, ← hp₂, Category.assoc])
  obtain ⟨hx₁, -⟩ := id hh₁
  obtain ⟨hx', -⟩ := id hh'
  let xm : Δ[0] ⟶ P := sq.lift (SSet.yonedaEquiv.symm x₁) (SSet.yonedaEquiv.symm x') (by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, hx'g])
  have e₁ : a.app _ (SSet.yonedaEquiv xm) = x₁ := by
    rw [← SSet.yonedaEquiv_comp, sq.lift_fst, Equiv.apply_symm_apply]
  have e₂ : b.app _ (SSet.yonedaEquiv xm) = x' := by
    rw [← SSet.yonedaEquiv_comp, sq.lift_snd, Equiv.apply_symm_apply]
  let h := sq.lift h₁ h' hh'g.symm
  have hx : ι₁ ≫ h = SSet.const (SSet.yonedaEquiv xm) := by
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, sq.lift_fst, hx₁, const_comp, e₁]
    · rw [Category.assoc, sq.lift_snd, hx', const_comp, e₂]
  have hb : IsColimitCocone (h ≫ b) (b.app _ (SSet.yonedaEquiv xm)) := by
    rw [sq.lift_snd, e₂]; exact hh'
  refine ⟨h, _, sq.hom_ext ?_ ?_, IsColimitCocone.of_isPullback_innerFibration sq hx ?_ hb ?_,
    sq.lift_fst _ _ _, e₁, hb⟩
  · rw [Category.assoc, sq.lift_fst, hp₁]
  · rw [Category.assoc, sq.lift_snd, hh'₀, hp₂]
  · rw [sq.lift_fst, e₁]; exact hh₁
  · rw [sq.lift_snd, e₂, hh'g, hx'g]; exact hf₁

end InfinityCat
