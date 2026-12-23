import Canon.Lemmas.InfinityCat.LocalObjects.Orth
import Canon.Lemmas.InfinityCat.RelativeCones
import Canon.InfinityCat.Colimit

/-!
# Cones on diagrams and colimit cocones

The cone on a simplicial set `U` is `U ⊗ Δ[1]` with the end `1` collapsed to a point.  A cocone
gives a diagram on the cone.  For a map that lifts homotopies from the end `1` the cone point is
orthogonal, and for a colimit cocone whose image in a quasicategory `E` is a colimit cocone the
base of the cone is orthogonal to the base change of every fat slice `E // z`: lifts of a colimit
cocone are lifts of its diagram.

So if the inclusion of a vertex in `U` is orthogonal, then so is the leg at this vertex of a
colimit cocone on `U` (compare Lurie, *Higher topos theory*, Proposition 5.5.4.15).

## Main definitions and results

* `InfinityCat.cone`, `InfinityCat.coneDesc`, `InfinityCat.coneEdge`.
* `InfinityCat.LiftsHomotopiesFromOne.isOrth_conePoint`: the cone point.
* `InfinityCat.isOrth_coneBase`: colimit cocones.
* `InfinityCat.IsOrth.leg`: the leg at an orthogonal vertex.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {R C E U : SSet.{u}} {π : R ⟶ C}

/-- The cone on `U`: the cylinder with its end `1` collapsed. -/
noncomputable abbrev cone (U : SSet.{u}) : SSet.{u} :=
  pushout (ι₁ : U ⟶ U ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from U)

/-- The inclusion of the base in the cone. -/
noncomputable def coneBase (U : SSet.{u}) : U ⟶ cone U :=
  ι₀ ≫ pushout.inl _ _

/-- The cone point. -/
noncomputable def conePoint (U : SSet.{u}) : Δ[0] ⟶ cone U :=
  pushout.inr _ _

/-- The diagram on the cone given by a cocone. -/
noncomputable def coneDesc (h : U ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌) (hx : ι₁ ≫ h = SSet.const x) :
    cone U ⟶ C :=
  pushout.desc h (SSet.const x) (by rw [hx, comp_const])

/-- The diagram of a cocone restricted to the base. -/
theorem coneBase_coneDesc (h : U ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌) (hx : ι₁ ≫ h = SSet.const x) :
    coneBase U ≫ coneDesc h x hx = ι₀ ≫ h := by
  rw [coneBase, coneDesc, Category.assoc, pushout.inl_desc]

/-- The cone point is orthogonal to a map that lifts homotopies from the end `1`. -/
theorem LiftsHomotopiesFromOne.isOrth_conePoint (hπ : LiftsHomotopiesFromOne π)
    (p : cone U ⟶ C) : IsOrth π p (conePoint U) :=
  IsOrth.of_isPushout (IsPushout.of_hasPushout (ι₁ : U ⟶ U ⊗ Δ[1])
    (stdSimplex.isTerminalObj₀.from U)).flip (hπ.isOrth_ι₁ _)

/-- The edge of the cone from a vertex of the base to the cone point. -/
noncomputable def coneEdge (k : U _⦋0⦌) : Δ[1] ⟶ cone U :=
  lift (SSet.const k) (𝟙 Δ[1]) ≫ pushout.inl _ _

/-- The edge of the cone starts at the vertex. -/
theorem const_zero_coneEdge (k : U _⦋0⦌) :
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ coneEdge k =
      SSet.const k ≫ coneBase U := by
  rw [coneEdge, coneBase, ← Category.assoc, ← Category.assoc]
  congr 1

/-- The edge of the cone ends at the cone point. -/
theorem const_one_coneEdge (k : U _⦋0⦌) :
    (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ coneEdge k = conePoint U := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫
      lift (SSet.const k) (𝟙 Δ[1]) = (SSet.const k : Δ[0] ⟶ U) ≫ ι₁ := rfl
  rw [coneEdge, conePoint, ← Category.assoc, h, Category.assoc, pushout.condition, ← Category.assoc,
    stdSimplex.isTerminalObj₀.hom_ext (_ ≫ stdSimplex.isTerminalObj₀.from U) (𝟙 _),
    Category.id_comp]

/-- The edge of the cone is a monomorphism: it is split by the projection to the interval. -/
instance (k : U _⦋0⦌) : Mono (coneEdge k) := by
  have w : coneEdge k ≫ (pushout.desc (snd U Δ[1])
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (by rw [ι₁_snd]; exact (comp_const _ _).symm) : cone U ⟶ Δ[1]) = 𝟙 _ := by
    rw [coneEdge, Category.assoc, pushout.inl_desc, lift_snd]
  exact mono_of_mono_fac w

/-- The end `1` of an interval is orthogonal to a map that lifts homotopies from that end. -/
theorem LiftsHomotopiesFromOne.isOrth_const_one (hπ : LiftsHomotopiesFromOne π)
    (p : Δ[1] ⟶ C) :
    IsOrth π p (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) :=
  IsOrth.of_retract (i' := (ι₁ : Δ[0] ⟶ Δ[0] ⊗ Δ[1])) (sA := 𝟙 _) (rA := 𝟙 _)
    (sW := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)) (rW := snd _ _)
    (Category.id_comp _) (lift_snd _ _)
    (CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl)
    (by rw [Category.id_comp]; rfl) (hπ.isOrth_ι₁ _)

/-- Orthogonality to a map gives orthogonality to its base changes. -/
theorem IsOrth.of_isPullback {R' C' A W : SSet.{u}} {π' : R' ⟶ C'} {G : C' ⟶ C} {G' : R' ⟶ R}
    (sq : IsPullback G' π' π G) {p : W ⟶ C'} {i : A ⟶ W} (h : IsOrth π (p ≫ G) i) :
    IsOrth π' p i := by
  intro N M g₁ g₂ h₁ h₂ hc
  obtain ⟨g, hg₁, hg₂, hg⟩ := h M (g₁ ≫ G') (g₂ ≫ G')
    (by rw [Category.assoc, sq.w, reassoc_of% h₁])
    (by rw [Category.assoc, sq.w, reassoc_of% h₂])
    (by rw [reassoc_of% hc])
  refine ⟨sq.lift g (snd _ _ ≫ p) (by rw [hg, Category.assoc]), sq.hom_ext ?_ ?_,
    sq.hom_ext ?_ ?_, sq.lift_snd _ _ _⟩
  · rw [Category.assoc, sq.lift_fst, hg₁]
  · rw [Category.assoc, sq.lift_snd, h₁, whiskerLeft_snd_assoc]
  · rw [Category.assoc, sq.lift_fst, hg₂]
  · rw [Category.assoc, sq.lift_snd, h₂, whiskerRight_snd_assoc]

/-- Cones extend from a colimit cone, relative to a simplicial subset with all the vertices: a
family of cones on `L`-indexed diagrams extends when the cones at the first vertices of the new
simplices are colimit cones. -/
theorem exists_cone_extension_of_vertices [Quasicategory E] {L B : SSet.{u}} (A : B.Subcomplex)
    (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (a : L ⊗ B ⟶ E)
    (G : (L ⊗ (A : SSet.{u})) ⊗ Δ[1] ⟶ E) (v : (A : SSet.{u}) ⟶ E)
    (h₀ : ι₀ ≫ G = L ◁ A.ι ≫ a) (h₁ : ι₁ ≫ G = snd _ _ ≫ v)
    (hx : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∉ A.obj (op ⦋n + 1⦌) →
      IsColimitCocone ((lift (𝟙 L) (SSet.const (Y := (A : SSet.{u}))
        ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b, hA _⟩) ▷ Δ[1]) ≫ G)
        (v.app _ ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b, hA _⟩)) :
    ∃ (F : (L ⊗ B) ⊗ Δ[1] ⟶ E) (w : B ⟶ E),
      (L ◁ A.ι) ▷ Δ[1] ≫ F = G ∧ A.ι ≫ w = v ∧ ι₀ ≫ F = a ∧ ι₁ ≫ F = snd _ _ ≫ w := by
  let pE : E ⟶ (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.from E
  have hpE : ∀ {Y : SSet.{u}} (f g : Y ⟶ (Δ[0] : SSet.{u})), f = g :=
    fun f g => stdSimplex.isTerminalObj₀.hom_ext f g
  obtain ⟨c, hc₁, hc₂⟩ := relativeCones.exists_hom (p := pE) G v h₁ (hpE _ _)
  obtain ⟨d, hd₁, hd₂⟩ := relativeDiagrams.exists_hom (p := pE) a
    (stdSimplex.isTerminalObj₀.from B) (hpE _ _)
  obtain ⟨F, hF₁, hF₂⟩ := SSet.EdgeExtension.exists_lift_of_boundaries
    (relativeCones.toDiagrams pE L) hA c d
    (relativeDiagrams.hom_ext (by
      rw [relativeCones.diagram_comp_toDiagrams, hc₁, h₀, relativeDiagrams.diagram_natural, hd₁])
      (hpE _ _))
    fun n b _ hb σ hσ hvert => by
      obtain ⟨Fb, wb, hFb, hwb, hFb₀, hFb₁⟩ := exists_cone_extension
        (L ◁ SSet.yonedaEquiv.symm b ≫ a) (relativeCones.cone σ) (relativeCones.apex σ) (by
          rw [← relativeCones.diagram_comp_toDiagrams, hσ, relativeDiagrams.diagram_natural,
            relativeDiagrams.diagram_natural, hd₁])
        (relativeCones.ι₁_cone σ) (by
          have h := hx n b hb
          have hv := hvert 0
          have e₁ := ((relativeCones.coneAt_app σ (boundaryVertex n 0)).symm.trans
            (congrArg relativeCones.coneAt hv)).trans ((relativeCones.coneAt_app c _).trans
              (congrArg (_ ≫ ·) hc₁))
          have e₂ := (congrArg (fun z => (pullback.snd _ _ : relativeCones pE L ⟶ E).app _ z)
            hv).trans (congrArg (fun φ : (A : SSet.{u}) ⟶ E => φ.app (op ⦋0⦌)
              ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b, hA _⟩) hc₂)
          exact (congrArg₂ IsColimitCocone e₁ e₂).mpr h)
      obtain ⟨τ, hτ₁, hτ₂⟩ := relativeCones.exists_hom (p := pE) Fb wb hFb₁ (hpE _ _)
      refine ⟨τ, relativeCones.hom_ext ?_ ?_, relativeDiagrams.hom_ext ?_ (hpE _ _)⟩
      · rw [relativeCones.cone_natural, hτ₁, hFb]
      · rw [relativeCones.apex, Category.assoc]
        exact (congrArg (_ ≫ ·) hτ₂).trans hwb
      · rw [relativeCones.diagram_comp_toDiagrams, hτ₁, hFb₀, relativeDiagrams.diagram_natural,
          hd₁]
  refine ⟨relativeCones.cone F, relativeCones.apex F, ?_, ?_, ?_, relativeCones.ι₁_cone F⟩
  · rw [← relativeCones.cone_natural, hF₁, hc₁]
  · rw [relativeCones.apex, ← Category.assoc, hF₁]; exact hc₂
  · rw [← relativeCones.diagram_comp_toDiagrams, hF₂, hd₁]

/-- A cocone with vertex `z` is a lift to the fat slice over `z`. -/
theorem exists_lift_of_cocone {Z : SSet.{u}} {z : E _⦋0⦌} (q : Z ⟶ E) (c : Z ⊗ Δ[1] ⟶ E)
    (h₀ : ι₀ ≫ c = q) (h₁ : ι₁ ≫ c = SSet.const z) :
    ∃ f : Z ⟶ altSliceOver (SSet.yonedaEquiv.symm z),
      f ▷ Δ[1] ≫ altSliceOver.cocone z = c ∧
        f ≫ altSliceOver.forget (SSet.yonedaEquiv.symm z) = q := by
  let f : Z ⟶ altSliceOver (SSet.yonedaEquiv.symm z) := altSliceOver.lift (fst _ _ ▷ Δ[1] ≫ c) q
    (by rw [ι₀_comp_assoc, h₀])
    (by rw [ι₁_comp_assoc, h₁, comp_const, yonedaEquiv_symm_zero, comp_const])
  refine ⟨f, ?_, altSliceOver.lift_forget _ _ _ _⟩
  have h := (altSliceOver.whiskerRight_comp_cocone f).trans (altSliceOver.lift_eval _ _ _ _)
  have : Epi (fst Z Δ[0] ▷ (Δ[1] : SSet.{u})) :=
    (SplitEpi.mk (CartesianMonoidalCategory.lift (𝟙 Z) (stdSimplex.isTerminalObj₀.from _) ▷ Δ[1])
      (by rw [← comp_whiskerRight, lift_fst, id_whiskerRight])).epi
  exact (cancel_epi _).1 h

/-- The base of the cone of a colimit cocone is orthogonal to the fat slices over objects. -/
theorem isOrth_coneBase [Quasicategory E] (h : U ⊗ Δ[1] ⟶ E) (x : E _⦋0⦌)
    (hh : IsColimitCocone h x) (hx : ι₁ ≫ h = SSet.const x) (z : E _⦋0⦌) :
    IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ E))
      (coneDesc h x hx) (coneBase U) := by
  intro N M g₁ g₂ h₁ h₂ hc
  let p : cone U ⟶ E := coneDesc h x hx
  let A : (N ⊗ Δ[1] : SSet.{u}).Subcomplex := cylinderRim M
  let inlU : U ⊗ Δ[1] ⟶ cone U := pushout.inl _ _
  let pt : Δ[0] ⟶ cone U := conePoint U
  have hbase : ∀ d (u : U.obj d), inlU.app d (u, endSimplex d 0) = (coneBase U).app d u :=
    fun _ _ => rfl
  have htop : ∀ d (u : U.obj d), inlU.app d (u, endSimplex d 1) =
      pt.app d ((stdSimplex.isTerminalObj₀.from U).app d u) := fun d u =>
    congrArg (fun φ : U ⟶ cone U => φ.app d u) pushout.condition
  let c₁ : (N ⊗ U) ⊗ Δ[1] ⟶ E := g₁ ▷ Δ[1] ≫ altSliceOver.cocone z
  let c₂ : ((M : SSet.{u}) ⊗ cone U) ⊗ Δ[1] ⟶ E := g₂ ▷ Δ[1] ≫ altSliceOver.cocone z
  have c₁₀ : ι₀ ≫ c₁ = snd _ _ ≫ ι₀ ≫ h := by
    rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone, h₁, coneBase_coneDesc]
  have c₁₁ : ι₁ ≫ c₁ = SSet.const z := by
    rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]
  have c₂₀ : ι₀ ≫ c₂ = snd _ _ ≫ p := by
    rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone, h₂]
  have c₂₁ : ι₁ ≫ c₂ = SSet.const z := by
    rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]
  have hc' : (M.ι ▷ U) ▷ Δ[1] ≫ c₁ = ((M : SSet.{u}) ◁ coneBase U) ▷ Δ[1] ≫ c₂ := by
    simp only [c₁, c₂, ← comp_whiskerRight_assoc, hc]
  -- the diagrams on the cone, on the rim
  obtain ⟨k, hk₀, hk₁, hkM⟩ := exists_glueEnds M
    (MonoidalClosed.curry (CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (snd (cone U) _ ≫ fst _ _) (fst (cone U) _))
      (snd (cone U) _ ≫ snd _ _) ≫ c₂))
    (MonoidalClosed.curry (fst (cone U) N ≫ p))
    (MonoidalClosed.curry (SSet.const z : cone U ⊗ N ⟶ E))
    (by
      rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
      refine congrArg MonoidalClosed.curry ?_
      ext d ⟨w, m⟩
      exact congrArg (fun φ : (M : SSet.{u}) ⊗ cone U ⟶ E => φ.app d (m, w)) c₂₀)
    (by
      rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
      refine congrArg MonoidalClosed.curry ?_
      ext d ⟨w, m⟩
      exact congrArg (fun φ : (M : SSet.{u}) ⊗ cone U ⟶ E => φ.app d (m, w)) c₂₁)
  let Ge : cone U ⊗ (A : SSet.{u}) ⟶ E := MonoidalClosed.uncurry k
  have hGe : ∀ d w y, Ge.app d (w, y) = ((ihom.ev (cone U)).app E).app d (w, k.app d y) :=
    fun d w y => congrArg (fun φ : cone U ⊗ (A : SSet.{u}) ⟶ E => φ.app d (w, y))
      (MonoidalClosed.uncurry_eq k)
  have G₀ : ∀ d w y, y.1.2 = endSimplex d 0 → Ge.app d (w, y) = p.app d w := fun d w y hy =>
    ((hGe d w y).trans (congrArg (fun q => ((ihom.ev (cone U)).app E).app d (w, q))
      (hk₀ d y hy))).trans (ev_app_curry _ d w _)
  have G₁ : ∀ d w y, y.1.2 = endSimplex d 1 →
      Ge.app d (w, y) = (SSet.const z : cone U ⟶ E).app d w := fun d w y hy =>
    ((hGe d w y).trans (congrArg (fun q => ((ihom.ev (cone U)).app E).app d (w, q))
      (hk₁ d y hy))).trans (ev_app_curry _ d w _)
  have GM : ∀ d w y (hy : y.1.1 ∈ M.obj d), Ge.app d (w, y) =
      c₂.app d ((⟨y.1.1, hy⟩, w), y.1.2) := fun d w y hy =>
    ((hGe d w y).trans (congrArg (fun q => ((ihom.ev (cone U)).app E).app d (w, q))
      (hkM d y hy))).trans (ev_app_curry_pair _ d w _ _)
  let G : (U ⊗ (A : SSet.{u})) ⊗ Δ[1] ⟶ E := CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ inlU) (fst _ _ ≫ snd _ _) ≫ Ge
  let v : (A : SSet.{u}) ⟶ E :=
    CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _ ≫ pt) (𝟙 _) ≫ Ge
  let a : U ⊗ (N ⊗ Δ[1]) ⟶ E := CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _) ≫ c₁
  obtain ⟨F, w, hF, hw, hF₀, hF₁⟩ := exists_cone_extension_of_vertices A
    (mem_cylinderRim_zero M) a G v
    (by
      ext d ⟨u, y⟩
      change Ge.app d (inlU.app d (u, endSimplex d 0), y) = c₁.app d ((y.1.1, u), y.1.2)
      rw [hbase]
      obtain hy | hy := (Subcomplex.mem_unionProd_iff _ _ _).1 y.2
      · obtain ⟨e, he⟩ := exists_eq_endSimplex_of_mem_boundary hy
        fin_cases e
        · rw [G₀ d _ y he, show y.1.2 = endSimplex d 0 from he]
          exact ((congrArg (fun φ : U ⟶ E => φ.app d u) (coneBase_coneDesc h x hx))).trans
            (congrArg (fun φ : N ⊗ U ⟶ E => φ.app d (y.1.1, u)) c₁₀).symm
        · rw [G₁ d _ y he, show y.1.2 = endSimplex d 1 from he]
          exact (congrArg (fun φ : N ⊗ U ⟶ E => φ.app d (y.1.1, u)) c₁₁).symm
      · rw [GM d _ y hy]
        exact (congrArg (fun φ : ((M : SSet.{u}) ⊗ U) ⊗ Δ[1] ⟶ E =>
          φ.app d ((⟨y.1.1, hy⟩, u), y.1.2)) hc').symm)
    (by
      ext d ⟨u, y⟩
      change Ge.app d (inlU.app d (u, endSimplex d 1), y) = _
      rw [htop]
      refine congrArg (fun q => Ge.app d (pt.app d q, y)) ?_
      exact congrArg (fun φ : U ⊗ (A : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) => φ.app d (u, y))
        (stdSimplex.isTerminalObj₀.hom_ext (fst _ _ ≫ stdSimplex.isTerminalObj₀.from U)
          (snd _ _ ≫ stdSimplex.isTerminalObj₀.from _)))
    (fun n b hb => by
      have h0 := (ends_of_not_mem_cylinderRim hb).1
      let b₀ : (A : SSet.{u}) _⦋0⦌ := ⟨(N ⊗ Δ[1] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b, mem_cylinderRim_zero M _⟩
      have he : b₀.1.2 = endSimplex (op ⦋0⦌) 0 := stdSimplex.ext _ _ fun _ => h0
      have he' : ∀ d, ((SSet.const b₀ : U ⟶ (A : SSet.{u})).app d) =
          ↾fun _ => (A : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op b₀ := fun _ => rfl
      have e₁ : lift (𝟙 U) (SSet.const b₀) ▷ Δ[1] ≫ G = h := by
        ext d ⟨u, t⟩
        refine (G₀ d (inlU.app d (u, t)) _ ?_).trans
          (congrArg (fun φ : U ⊗ Δ[1] ⟶ E => φ.app d (u, t)) (pushout.inl_desc _ _ _))
        change (Δ[1] : SSet.{u}).map _ b₀.1.2 = _
        rw [he, map_endSimplex]
      have e₂ : v.app _ b₀ = x := by
        refine (G₀ _ _ _ he).trans ?_
        refine (congrArg (fun φ : Δ[0] ⟶ E => φ.app (op ⦋0⦌)
          ((stdSimplex.isTerminalObj₀.from (A : SSet.{u})).app _ b₀))
          (pushout.inr_desc h (SSet.const x) (by rw [hx, comp_const]))).trans ?_
        exact const_app_vertex x _
      exact (congrArg₂ IsColimitCocone e₁ e₂).mpr hh)
  -- the lifts
  have sqN := (IsPushout.of_hasPushout (ι₁ : U ⟶ U ⊗ Δ[1])
    (stdSimplex.isTerminalObj₀.from U)).map (tensorLeft N ⋙ tensorRight (Δ[1] : SSet.{u}))
  obtain ⟨c, hcl, hcr⟩ : ∃ c : (N ⊗ cone U) ⊗ Δ[1] ⟶ E,
      (N ◁ inlU) ▷ Δ[1] ≫ c = CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift (fst _ _ ≫ snd _ _ ≫ fst _ _)
          (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) (snd _ _)))
        (fst _ _ ≫ snd _ _ ≫ snd _ _) ≫ F ∧
      (N ◁ pt) ▷ Δ[1] ≫ c = fst N Δ[0] ▷ Δ[1] ≫ w := by
    refine ⟨sqN.desc _ _ ?_, sqN.inl_desc _ _ _, sqN.inr_desc _ _ _⟩
    ext d ⟨⟨n, u⟩, s⟩
    exact congrArg (fun φ : U ⊗ (N ⊗ Δ[1]) ⟶ E => φ.app d (u, (n, s))) hF₁
  have hcI : ∀ d n u t s, c.app d ((n, inlU.app d (u, t)), s) = F.app d ((u, (n, s)), t) :=
    fun d n u t s => congrArg (fun φ : (N ⊗ (U ⊗ Δ[1])) ⊗ Δ[1] ⟶ E => φ.app d ((n, (u, t)), s)) hcl
  have hcP : ∀ d n o s, c.app d ((n, pt.app d o), s) = w.app d (n, s) :=
    fun d n o s => congrArg (fun φ : (N ⊗ Δ[0]) ⊗ Δ[1] ⟶ E => φ.app d ((n, o), s)) hcr
  have hFG : ∀ d u (y : (A : SSet.{u}).obj d) t,
      F.app d ((u, y.1), t) = Ge.app d (inlU.app d (u, t), y) :=
    fun d u y t => congrArg (fun φ : (U ⊗ (A : SSet.{u})) ⊗ Δ[1] ⟶ E => φ.app d ((u, y), t)) hF
  have hwv : ∀ d (y : (A : SSet.{u}).obj d) o, w.app d y.1 = Ge.app d (pt.app d o, y) :=
    fun d y o => (congrArg (fun φ : (A : SSet.{u}) ⟶ E => φ.app d y) hw).trans
      (congrArg (fun q => Ge.app d (pt.app d q, y))
        (congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[0] ⟶ Δ[0] => φ.app d (y, o))
          (stdSimplex.isTerminalObj₀.hom_ext (fst _ _ ≫ stdSimplex.isTerminalObj₀.from _)
            (snd _ _))))
  have sqU := IsPushout.of_hasPushout (ι₁ : U ⟶ U ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from U)
  obtain ⟨g, hg, hgp⟩ := exists_lift_of_cocone (z := z) (snd _ _ ≫ p) c
    ((sqU.map (tensorLeft N)).hom_ext (by
        ext d ⟨n, u, t⟩
        refine (hcI d n u t (endSimplex d 0)).trans ?_
        exact (hFG d u ⟨(n, endSimplex d 0), end_mem_cylinderRim M d n 0⟩ t).trans (G₀ d _ _ rfl))
      (by
        ext d ⟨n, o⟩
        refine (hcP d n o (endSimplex d 0)).trans ?_
        exact (hwv d ⟨(n, endSimplex d 0), end_mem_cylinderRim M d n 0⟩ o).trans (G₀ d _ _ rfl)))
    ((sqU.map (tensorLeft N)).hom_ext (by
        ext d ⟨n, u, t⟩
        refine (hcI d n u t (endSimplex d 1)).trans ?_
        exact (hFG d u ⟨(n, endSimplex d 1), end_mem_cylinderRim M d n 1⟩ t).trans (G₁ d _ _ rfl))
      (by
        ext d ⟨n, o⟩
        refine (hcP d n o (endSimplex d 1)).trans ?_
        exact (hwv d ⟨(n, endSimplex d 1), end_mem_cylinderRim M d n 1⟩ o).trans (G₁ d _ _ rfl)))
  refine ⟨g, altSliceOver.hom_ext_cocone ?_, altSliceOver.hom_ext_cocone ?_, hgp⟩
  · rw [comp_whiskerRight_assoc, hg]
    ext d ⟨⟨n, u⟩, s⟩
    exact (hcI d n u (endSimplex d 0) s).trans
      (congrArg (fun φ : U ⊗ (N ⊗ Δ[1]) ⟶ E => φ.app d (u, (n, s))) hF₀)
  · rw [comp_whiskerRight_assoc, hg]
    refine ((sqU.map (tensorLeft (M : SSet.{u}) ⋙ tensorRight (Δ[1] : SSet.{u})))).hom_ext ?_ ?_
    · ext d ⟨⟨m, u, t⟩, s⟩
      refine (hcI d m.1 u t s).trans ?_
      exact (hFG d u ⟨(m.1, s), mem_cylinderRim M m.2 s⟩ t).trans (GM d _ _ m.2)
    · ext d ⟨⟨m, o⟩, s⟩
      refine (hcP d m.1 o s).trans ?_
      exact (hwv d ⟨(m.1, s), mem_cylinderRim M m.2 s⟩ o).trans (GM d _ _ m.2)

/-- **Legs of colimit cocones.**  If the inclusion of a vertex `k` in `U` is orthogonal and so is
the base of the cone of a cocone on `U`, then so is the leg of the cocone at `k`. -/
theorem IsOrth.leg (hπ : LiftsHomotopiesFromOne π) (k : U _⦋0⦌) (p : cone U ⟶ C)
    (hU : IsOrth π (coneBase U ≫ p) (SSet.const k : Δ[0] ⟶ U))
    (hB : IsOrth π p (coneBase U)) :
    IsOrth π (coneEdge k ≫ p)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) := by
  have h₁ : IsOrth π p (coneEdge k) :=
    IsOrth.of_comp_left hπ (hπ.isOrth_const_one _)
      (by rw [const_one_coneEdge]; exact hπ.isOrth_conePoint p)
  refine IsOrth.of_comp_right ?_ h₁
  rw [const_zero_coneEdge]
  exact hU.comp hB

end InfinityCat
