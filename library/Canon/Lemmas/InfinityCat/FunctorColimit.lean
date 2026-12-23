import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.AltSliceQuasicategory
import Canon.Lemmas.InfinityCat.ColimitFamily
import Canon.Lemmas.InfinityCat.ColimitIso

/-!
# Colimits in quasicategories of functors

A cocone in the quasicategory of maps `X ⟶ E` is a colimit cocone as soon as its value at every
vertex of `X` is one, and a diagram whose values all have colimits has such a cocone.  A colimit
cocone on such a diagram is then one at every vertex (Lurie, *Higher topos theory*,
Corollary 5.1.2.3).

## Main results

* `InfinityCat.isColimitCocone_of_evalAt`: the criterion.
* `InfinityCat.exists_isColimitCocone_evalAt`: existence, vertex by vertex.
* `InfinityCat.IsColimitCocone.evalAt`: colimits of functors are computed vertex by vertex.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {K X E T : SSet.{u}}

/-- The value at a vertex of a family of maps, as a map of two variables. -/
theorem comp_evalAt (g : T ⟶ (ihom X).obj E) (k : X _⦋0⦌) :
    g ≫ SSet.evalAt E k = lift (const k) (𝟙 T) ≫ MonoidalClosed.uncurry g := by
  rw [SSet.evalAt, MonoidalClosed.uncurry_eq, ← Category.assoc, ← Category.assoc]
  congr 1

/-- The value at a vertex of a constant family is the value of the constant. -/
theorem const_comp_evalAt (x : ((ihom X).obj E) _⦋0⦌) (k : X _⦋0⦌) :
    (const x : T ⟶ (ihom X).obj E) ≫ SSet.evalAt E k = const ((SSet.evalAt E k).app _ x) :=
  const_comp x _

/-- The variable of the functors moved inside a family of cylinders. -/
noncomputable abbrev functorShuffle (K X T : SSet.{u}) :
    (K ⊗ (X ⊗ T)) ⊗ Δ[1] ⟶ X ⊗ ((K ⊗ T) ⊗ Δ[1]) :=
  lift (fst _ _ ≫ snd _ _ ≫ fst _ _)
    (lift (lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _ ≫ snd _ _)) (snd _ _))

/-- The variable of the functors moved outside again. -/
noncomputable abbrev functorShuffleInv (K X T : SSet.{u}) :
    X ⊗ ((K ⊗ T) ⊗ Δ[1]) ⟶ (K ⊗ (X ⊗ T)) ⊗ Δ[1] :=
  lift (lift (snd _ _ ≫ fst _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ snd _ _)))
    (snd _ _ ≫ snd _ _)

/-- A diagram of functors as a family of diagrams on the vertices of `X`. -/
theorem exists_family_functorDiagrams (q : K ⟶ (ihom X).obj E) :
    ∃ D : X ⟶ relativeDiagrams (terminal.from E) K,
      relativeDiagrams.diagram D = lift (snd K X) (fst K X) ≫ MonoidalClosed.uncurry q :=
  let ⟨D, hD, _⟩ := relativeDiagrams.exists_hom (p := terminal.from E)
    (lift (snd K X) (fst K X) ≫ MonoidalClosed.uncurry q) (terminal.from X) (terminal.hom_ext _ _)
  ⟨D, hD⟩

/-- **A cocone of functors is a colimit cocone if its values are.** -/
theorem isColimitCocone_of_evalAt [Quasicategory E] {h : K ⊗ Δ[1] ⟶ (ihom X).obj E}
    {x : ((ihom X).obj E) _⦋0⦌} (hx : ι₁ ≫ h = const x)
    (hk : ∀ k : X _⦋0⦌,
      IsColimitCocone (h ≫ SSet.evalAt E k) ((SSet.evalAt E k).app _ x)) :
    IsColimitCocone h x := by
  refine ⟨hx, fun n σ hσ => ?_⟩
  obtain ⟨G, v, h₀, h₁, rfl⟩ := altSlice.exists_lift_eq σ
  let Y : SSet.{u} := (∂Δ[n + 1] : SSet.{u})
  let q : K ⟶ (ihom X).obj E := ι₀ ≫ h
  have hG₀ : X ◁ ι₀ ≫ MonoidalClosed.uncurry G = X ◁ fst K Y ≫ MonoidalClosed.uncurry q := by
    rw [← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_left, h₀]
  have hG₁ : X ◁ ι₁ ≫ MonoidalClosed.uncurry G = X ◁ snd K Y ≫ MonoidalClosed.uncurry v := by
    rw [← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_left, h₁]
  obtain ⟨c, hcone, hapex⟩ := relativeCones.exists_hom (p := terminal.from E)
    (functorShuffle K X Y ≫ MonoidalClosed.uncurry G) (MonoidalClosed.uncurry v)
    (by
      ext d ⟨l, ⟨k, y⟩⟩
      exact congrArg (fun φ : X ⊗ (K ⊗ Y) ⟶ E => φ.app d (k, (l, y))) hG₁)
    (terminal.hom_ext _ _)
  obtain ⟨D, hD⟩ := exists_family_functorDiagrams q
  have hcd : c ≫ relativeCones.toDiagrams (terminal.from E) K = fst X Y ≫ D := by
    refine relativeDiagrams.hom_ext ?_ (terminal.hom_ext _ _)
    rw [relativeCones.diagram_comp_toDiagrams, hcone, relativeDiagrams.diagram_natural, hD]
    ext d ⟨l, ⟨k, y⟩⟩
    exact congrArg (fun φ : X ⊗ (K ⊗ Y) ⟶ E => φ.app d (k, (l, y))) hG₀
  let A : (X ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
    (∂Δ[n + 1] : Subcomplex.{u} _).preimage (snd X Δ[n + 1])
  let e : (A : SSet.{u}) ⟶ X ⊗ Y :=
    lift (A.ι ≫ fst _ _) (Subcomplex.lift (A.ι ≫ snd _ _) (by
      rintro d _ ⟨w, rfl⟩
      exact w.2))
  have hA : ∀ b : (X ⊗ Δ[n + 1] : SSet.{u}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => by
    change b.2 ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌)
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  have hfirst : ∀ k : X _⦋0⦌, IsInitialOver (relativeCones.toDiagrams (terminal.from E) K)
      (c.app _ ((k, boundaryVertex n 0) : (X ⊗ Y) _⦋0⦌)) := by
    intro k
    have hGv := congrArg (fun s => s.1.1) hσ
    have hvv := congrArg (fun s => s.1.2) hσ
    refine relativeCones.isInitialOver_toDiagrams_terminalFrom ?_
    have e₁ : relativeCones.coneAt (c.app _ ((k, boundaryVertex n 0) : (X ⊗ Y) _⦋0⦌)) =
        h ≫ SSet.evalAt E k := by
      refine Eq.trans ?_ (comp_evalAt h k).symm
      refine (relativeCones.coneAt_app c ((k, boundaryVertex n 0) : (X ⊗ Y) _⦋0⦌)).trans ?_
      rw [hcone]
      ext d ⟨l, t⟩
      have e := congrArg (fun φ : (K ⊗ Δ[0]) ⊗ Δ[1] ⟶ (ihom X).obj E =>
        φ.app d ((l, (const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[0]).app d l), t)) hGv
      refine congrArg (fun w => ((ihom.ev X).app E).app d
        (((const k : K ⊗ Δ[1] ⟶ X).app d (l, t)), w)) (Eq.trans ?_ e)
      refine congrArg (fun w => G.app d ((l, w), t)) ?_
      exact (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ Y => φ.app d
        ((const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[0]).app d l))
          (show SSet.yonedaEquiv.symm (boundaryVertex n 0) = const (boundaryVertex n 0) from
            SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
              (SSet.yonedaEquiv_const _).symm))).symm
    have e₂ : relativeCones.apexAt (c.app _ ((k, boundaryVertex n 0) : (X ⊗ Y) _⦋0⦌)) =
        (SSet.evalAt E k).app _ x := by
      refine (congrArg (fun φ : X ⊗ Y ⟶ E => φ.app _ (k, boundaryVertex n 0)) hapex).trans ?_
      have e : v.app _ (boundaryVertex n 0) = x := by
        have e' := congrArg SSet.yonedaEquiv hvv
        refine Eq.trans ?_ (e'.trans (SSet.yonedaEquiv_const x))
        exact ((SSet.yonedaEquiv_comp _ _).trans
          (congrArg (v.app _) (Equiv.apply_symm_apply _ _))).symm
      rw [← e]
      refine Eq.trans ?_
        (congrArg (fun φ : Y ⟶ E => φ.app _ (boundaryVertex n 0)) (comp_evalAt v k).symm)
      refine congrArg ((MonoidalClosed.uncurry v).app _) (Prod.ext ?_ rfl)
      exact ((congrArg (fun g ↦ X.map g k) (Quiver.Hom.unop_inj
        (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)))).trans (X.map_id_apply _ k)).symm
    rw [e₁, e₂]
    exact hk k
  obtain ⟨F, hF, hFd⟩ := IsInitialOver.exists_extension A hA (e ≫ c) (fst _ _ ≫ D)
    (by rw [Category.assoc, hcd, ← Category.assoc, lift_fst, Category.assoc])
    fun m b hb hbA => by
      have h₀ : ((X ⊗ Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b).2 =
          (boundaryVertex.{u} n 0).1 := by
        have hs : Function.Surjective (stdSimplex.asOrderHom b.2) := by
          by_contra h
          exact hbA h
        obtain ⟨l, hl⟩ := hs 0
        refine stdSimplex.ext _ _ fun i => ?_
        refine le_antisymm ?_ (Fin.zero_le _)
        exact ((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le l)).trans hl.le
      have := hfirst ((X ⊗ Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b).1
      convert this using 1
      exact congrArg (c.app _) (Prod.ext rfl (Subtype.ext h₀))
  have hFA : ∀ (d) (k : X.obj d) (y : Y.obj d), F.app d (k, y.1) = c.app d (k, y) := fun d k y =>
    congrArg (fun φ : (A : SSet.{u}) ⟶ _ => φ.app d ⟨(k, y.1), y.2⟩) hF
  let G' : (K ⊗ Δ[n + 1]) ⊗ Δ[1] ⟶ (ihom X).obj E :=
    MonoidalClosed.curry (functorShuffleInv K X Δ[n + 1] ≫ relativeCones.cone F)
  let v' : Δ[n + 1] ⟶ (ihom X).obj E := MonoidalClosed.curry (relativeCones.apex F)
  have hG'₀ : ι₀ ≫ G' = fst K Δ[n + 1] ≫ q := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry]
    ext d ⟨k, ⟨l, y⟩⟩
    exact (congrArg (fun φ : K ⊗ (X ⊗ Δ[n + 1]) ⟶ E => φ.app d (l, (k, y)))
      ((relativeCones.diagram_comp_toDiagrams F).symm.trans
        ((congrArg relativeDiagrams.diagram hFd).trans (relativeDiagrams.diagram_natural _ _)))).trans
      (congrArg (fun φ : K ⊗ X ⟶ E => φ.app d (l, k)) hD)
  have hG'₁ : ι₁ ≫ G' = snd K Δ[n + 1] ≫ v' := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    ext d ⟨k, ⟨l, y⟩⟩
    exact congrArg (fun φ : K ⊗ (X ⊗ Δ[n + 1]) ⟶ E => φ.app d (l, (k, y)))
      (relativeCones.ι₁_cone F)
  refine ⟨altSlice.lift G' v' hG'₀ hG'₁, ?_⟩
  rw [altSlice.comp_lift]
  have hcF : (X ◁ ∂Δ[n + 1].ι) ≫ F = c :=
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun w => hFA d w.1 w.2
  congr 1
  · refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    ext d ⟨k, ⟨⟨l, y⟩, t⟩⟩
    exact congrArg (fun φ : (K ⊗ (X ⊗ Y)) ⊗ Δ[1] ⟶ E => φ.app d ((l, (k, y)), t))
      ((relativeCones.cone_natural (X ◁ ∂Δ[n + 1].ι) F).symm.trans
        ((congrArg relativeCones.cone hcF).trans hcone))
  · refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, ← hapex, ← hcF]
    exact (Category.assoc _ _ _).symm

/-- **Colimits of functors exist vertex by vertex.** -/
theorem exists_isColimitCocone_evalAt [Quasicategory E] (q : K ⟶ (ihom X).obj E)
    (hq : ∀ k : X _⦋0⦌, ∃ (c : K ⊗ Δ[1] ⟶ E) (y : E _⦋0⦌),
      ι₀ ≫ c = q ≫ SSet.evalAt E k ∧ IsColimitCocone c y) :
    ∃ (h : K ⊗ Δ[1] ⟶ (ihom X).obj E) (x : ((ihom X).obj E) _⦋0⦌),
      ι₀ ≫ h = q ∧ IsColimitCocone h x ∧
        ∀ k : X _⦋0⦌, IsColimitCocone (h ≫ SSet.evalAt E k) ((SSet.evalAt E k).app _ x) := by
  obtain ⟨G, a, hG₀, hG₁, hG⟩ := exists_colimitFamily
    (lift (snd K X) (fst K X) ≫ MonoidalClosed.uncurry q) (fun k => by
      obtain ⟨c, y, hc₀, hc⟩ := hq k
      refine ⟨c, y, hc₀.trans ?_, hc⟩
      rw [comp_evalAt, ← Category.assoc]
      congr 1)
  let h : K ⊗ Δ[1] ⟶ (ihom X).obj E := MonoidalClosed.curry
    (lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _) ≫ G)
  let x : ((ihom X).obj E) _⦋0⦌ := homVertexEquiv X E a
  have hev : ∀ k : X _⦋0⦌,
      h ≫ SSet.evalAt E k = lift (𝟙 K) (SSet.const k) ▷ Δ[1] ≫ G := fun k => by
    rw [comp_evalAt, MonoidalClosed.uncurry_curry, ← Category.assoc]
    congr 1
  have he : ∀ L : SSet.{u}, MonoidalClosed.uncurry (SSet.const (X := L) x) = fst X L ≫ a := fun L => by
    refine MonoidalClosed.curry_injective ?_
    rw [MonoidalClosed.curry_uncurry]
    ext m t
    apply Functor.functorHom_ext
    intro Y f
    rfl
  have hx : ∀ k : X _⦋0⦌, (SSet.evalAt E k).app _ x = a.app _ k := fun k => by
    have e := comp_evalAt (SSet.const x : (Δ[0] : SSet.{u}) ⟶ (ihom X).obj E) k
    rw [const_comp_evalAt, he, lift_fst_assoc, const_comp] at e
    have e' := congrArg SSet.yonedaEquiv e
    rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at e'
  have hι : ι₁ ≫ h = const x := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    rw [he]
    ext d ⟨k, l⟩
    exact congrArg (fun φ : K ⊗ X ⟶ E => φ.app d (l, k)) hG₁
  have hall : ∀ k : X _⦋0⦌,
      IsColimitCocone (h ≫ SSet.evalAt E k) ((SSet.evalAt E k).app _ x) := fun k => by
    rw [hev, hx]
    exact hG k
  refine ⟨h, x, ?_, isColimitCocone_of_evalAt hι hall, hall⟩
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  ext d ⟨k, l⟩
  exact congrArg (fun φ : K ⊗ X ⟶ E => φ.app d (l, k)) hG₀

/-- Composition with a map carries the vertex of a cocone to the vertex of the composite. -/
theorem altSlice.postcomp_app_coconeVertexOf_of_eq {C C' : SSet.{u}} (F : C ⟶ C') {p : K ⟶ C}
    {p' : K ⟶ C'} (hp : p ≫ F = p') (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌) (h₀ : ι₀ ≫ h = p)
    (h₁ : ι₁ ≫ h = const x) :
    (altSlice.postcomp F hp).app _ (altSlice.coconeVertexOf h x h₀ h₁) =
      altSlice.coconeVertexOf (h ≫ F) (F.app _ x) (by rw [← Category.assoc, h₀, hp])
        (ι₁_comp_comp_eq_const F h₁) := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change ((fst K Δ[0] ▷ Δ[1]) ≫ h) ≫ F = (fst K Δ[0] ▷ Δ[1]) ≫ h ≫ F
    rw [Category.assoc]
  · exact const_comp x F

/-- **Colimits of functors are computed vertex by vertex.**  A colimit cocone of functors, on a
diagram whose values all have colimits, is a colimit cocone at every vertex. -/
theorem IsColimitCocone.evalAt [Quasicategory E] {h : K ⊗ Δ[1] ⟶ (ihom X).obj E}
    {x : ((ihom X).obj E) _⦋0⦌} (hh : IsColimitCocone h x)
    (hq : ∀ k : X _⦋0⦌, ∃ (c : K ⊗ Δ[1] ⟶ E) (y : E _⦋0⦌),
      ι₀ ≫ c = ι₀ ≫ h ≫ SSet.evalAt E k ∧ IsColimitCocone c y) (k : X _⦋0⦌) :
    IsColimitCocone (h ≫ SSet.evalAt E k) ((SSet.evalAt E k).app _ x) := by
  obtain ⟨c, a, hc₀, hc, hall⟩ := exists_isColimitCocone_evalAt (ι₀ ≫ h) (fun k => by
    obtain ⟨c, y, e, hy⟩ := hq k
    exact ⟨c, y, e.trans (Category.assoc _ _ _).symm, hy⟩)
  obtain ⟨hx, -⟩ := id hh
  obtain ⟨ha, ⟨e⟩⟩ := hc.exists_edge_coconeVertexOf hc₀.symm hx
  have hi : IsInvertibleEdge (e.map (altSlice.forget (ι₀ ≫ c))) :=
    (hc.iff_isInvertibleEdge ha hc₀.symm hx e).1 hh
  have hp : (ι₀ ≫ c) ≫ SSet.evalAt E k = ι₀ ≫ c ≫ SSet.evalAt E k := Category.assoc _ _ _
  let e' := e.map (altSlice.postcomp (SSet.evalAt E k) hp)
  have hsq : altSlice.postcomp (SSet.evalAt E k) hp ≫ altSlice.forget _ =
      altSlice.forget (ι₀ ≫ c) ≫ SSet.evalAt E k := by
    ext d s
    exact SSet.yonedaEquiv_comp _ _
  have hi' : IsInvertibleEdge (e'.map (altSlice.forget (ι₀ ≫ c ≫ SSet.evalAt E k))) := by
    refine isInvertibleEdge_of_edge_eq ?_ (hi.map (SSet.evalAt E k))
    exact congrArg (fun φ : altSlice (ι₀ ≫ c) ⟶ E => φ.app _ e.edge) hsq.symm
  have hs₁ : (altSlice.postcomp (SSet.evalAt E k) hp).app _ (altSlice.coconeVertex c a ha) =
      altSlice.coconeVertex (c ≫ SSet.evalAt E k) ((SSet.evalAt E k).app _ a)
        (ι₁_comp_comp_eq_const _ ha) :=
    altSlice.postcomp_app_coconeVertex _ c a ha _
  have hs₂ := altSlice.postcomp_app_coconeVertexOf_of_eq (SSet.evalAt E k) hp h x hc₀.symm hx
  revert hi'
  generalize e' = f
  revert f
  rw [hs₁, hs₂]
  exact fun f hi' => ((hall k).iff_isInvertibleEdge _ _ _ f).2 hi'

end InfinityCat
