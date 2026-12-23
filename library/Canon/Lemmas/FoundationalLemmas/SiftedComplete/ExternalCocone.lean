import Canon.Lemmas.InfinityCat.ColimitInterchange

/-!
# External products of colimit cocones

A map of two variables which carries two colimit cocones, one variable at a time, to colimit
cocones carries their external product, indexed by the product of the two shapes, to a colimit
cocone, when that diagram has a colimit.  Cocones on the product are cocones in the
quasicategory of maps out of the first shape, and the colimit is taken in two steps (Lurie,
*Higher topos theory*, Lemma 5.5.2.3).

## Main definitions

* `FoundationalLemmas.pairCocone`: the external product of two cocones.
* `FoundationalLemmas.curryRight`: families on a product as families of functors.

## Main results

* `FoundationalLemmas.isColimitCocone_pairCocone_comp`: external products of colimit cocones.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace FoundationalLemmas

open InfinityCat
open InfinityCat.MapEdge (cls mapEdge mapVertex)

variable {K L S S' C D E : SSet.{u}}

/-- The external product of two cocones. -/
noncomputable def pairCocone (ha : K ⊗ Δ[1] ⟶ C) (hb : L ⊗ Δ[1] ⟶ D) :
    (K ⊗ L) ⊗ Δ[1] ⟶ C ⊗ D :=
  lift (fst K L ▷ Δ[1] ≫ ha) (snd K L ▷ Δ[1] ≫ hb)

/-- A family of maps on a product as a family of functors on the second factor. -/
noncomputable def curryRight (σ : (K ⊗ L) ⊗ S ⟶ E) : L ⊗ S ⟶ (ihom K).obj E :=
  MonoidalClosed.curry ((α_ K L S).inv ≫ σ)

/-- Currying a family commutes with restriction along the parameter. -/
theorem whiskerLeft_comp_curryRight (φ : S' ⟶ S) (σ : (K ⊗ L) ⊗ S ⟶ E) :
    L ◁ φ ≫ curryRight σ = curryRight ((K ⊗ L) ◁ φ ≫ σ) := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [curryRight, curryRight, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry, associator_inv_naturality_right_assoc]

/-- Currying a family loses nothing. -/
theorem curryRight_injective :
    Function.Injective (curryRight : ((K ⊗ L) ⊗ S ⟶ E) → (L ⊗ S ⟶ (ihom K).obj E)) :=
  fun _ _ h => (cancel_epi _).1 (MonoidalClosed.curry_injective h)

/-- Every family of functors is curried. -/
theorem curryRight_uncurry (τ : L ⊗ S ⟶ (ihom K).obj E) :
    curryRight ((α_ K L S).hom ≫ MonoidalClosed.uncurry τ) = τ := by
  rw [curryRight, Iso.inv_hom_id_assoc, MonoidalClosed.curry_uncurry]

/-- The start of a curried family. -/
theorem ι₀_curryRight {σ : (K ⊗ L) ⊗ Δ[1] ⟶ E} {f : K ⊗ L ⟶ E} (h : ι₀ ≫ σ = f) :
    ι₀ ≫ curryRight σ = MonoidalClosed.curry f := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [curryRight, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry, ← h]
  ext d ⟨k, l⟩
  rfl

/-- The end of a curried family that is pulled back from the first factor. -/
theorem ι₁_curryRight {σ : (K ⊗ L) ⊗ Δ[1] ⟶ E} {g : K ⟶ E} (h : ι₁ ≫ σ = fst K L ≫ g) :
    ι₁ ≫ curryRight σ = SSet.const (mapVertex g) := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [curryRight, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  ext d ⟨k, l⟩
  exact congrArg (fun φ : K ⊗ L ⟶ E => φ.app d (k, l)) h

/-- A homotopy pulled back from the first factor is curried to a constant homotopy. -/
theorem curryRight_fst_whiskerRight {f g : K ⟶ E} (m : K ⊗ Δ[1] ⟶ E) (m₀ : ι₀ ≫ m = f)
    (m₁ : ι₁ ≫ m = g) :
    curryRight (fst K L ▷ Δ[1] ≫ m) = constEdge L (mapEdge m m₀ m₁) := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [curryRight, MonoidalClosed.uncurry_curry]
  refine Eq.trans ?_ ((MonoidalClosed.uncurry_natural_left _ _).trans
    (congrArg (K ◁ snd L Δ[1] ≫ ·) (uncurry_yonedaEquiv_symm_funSimplex m))).symm
  ext d ⟨k, ⟨l, t⟩⟩
  rfl

variable [Quasicategory E]

/-- Factorisations through a homotopy pulled back from the first factor are factorisations of
curried cocones through a constant homotopy. -/
theorem cls_comp_cls_fst_iff {f : K ⊗ L ⟶ E} {g g' : K ⟶ E} {a d : (K ⊗ L) ⊗ Δ[1] ⟶ E}
    {c : K ⊗ Δ[1] ⟶ E} (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = fst K L ≫ g) (d₀ : ι₀ ≫ d = f)
    (d₁ : ι₁ ≫ d = fst K L ≫ g') (c₀ : ι₀ ≫ c = g) (c₁ : ι₁ ≫ c = g')
    (b₀ : ι₀ ≫ fst K L ▷ Δ[1] ≫ c = fst K L ≫ g)
    (b₁ : ι₁ ≫ fst K L ▷ Δ[1] ≫ c = fst K L ≫ g') :
    cls a a₀ a₁ ≫ cls (fst K L ▷ Δ[1] ≫ c) b₀ b₁ = cls d d₀ d₁ ↔
      cls (curryRight a) (ι₀_curryRight a₀) (ι₁_curryRight a₁) ≫
          constCls L (mapEdge c c₀ c₁) =
        cls (curryRight d) (ι₀_curryRight d₀) (ι₁_curryRight d₁) := by
  constructor
  · intro h
    obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 h
    refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨curryRight σ, ?_, ?_, ?_⟩
    · rw [whiskerLeft_comp_curryRight, h₂]
    · rw [whiskerLeft_comp_curryRight, h₀, curryRight_fst_whiskerRight c c₀ c₁]
      rfl
    · rw [whiskerLeft_comp_curryRight, h₁]
  · intro h
    obtain ⟨τ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 h
    obtain ⟨σ, rfl⟩ : ∃ σ, curryRight σ = τ := ⟨_, curryRight_uncurry τ⟩
    refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨σ, ?_, ?_, ?_⟩
    all_goals refine curryRight_injective ((whiskerLeft_comp_curryRight _ _).symm.trans ?_)
    · exact h₂
    · rw [h₀, curryRight_fst_whiskerRight c c₀ c₁]
      rfl
    · exact h₁

/-- The external product of two colimit cocones is carried to a colimit cocone by a map that
carries them, one variable at a time, to colimit cocones. -/
theorem isColimitCocone_pairCocone_comp (T : C ⊗ D ⟶ E) {ha : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌}
    (hx : ι₁ ≫ ha = SSet.const x) {hb : L ⊗ Δ[1] ⟶ D} {y : D _⦋0⦌}
    (hy : ι₁ ≫ hb = SSet.const y)
    (hcol : IsColimitCocone (ha ≫ lift (𝟙 C) (SSet.const y) ≫ T) (T.app _ (x, y)))
    (hrow : ∀ k : K _⦋0⦌, IsColimitCocone
      (hb ≫ lift (SSet.const ((ι₀ ≫ ha).app _ k)) (𝟙 D) ≫ T)
      (T.app _ ((ι₀ ≫ ha).app _ k, y)))
    (hE : ∃ (η : (K ⊗ L) ⊗ Δ[1] ⟶ E) (z : E _⦋0⦌),
      ι₀ ≫ η = ι₀ ≫ pairCocone ha hb ≫ T ∧ IsColimitCocone η z) :
    IsColimitCocone (pairCocone ha hb ≫ T) (T.app _ (x, y)) := by
  obtain ⟨η, z, η₀, hη⟩ := hE
  obtain ⟨η₁, -⟩ := id hη
  obtain ⟨col₁, -⟩ := id hcol
  let col : K ⊗ Δ[1] ⟶ E := ha ≫ lift (𝟙 C) (SSet.const y) ≫ T
  let g : K ⟶ E := ι₀ ≫ col
  let p : (K ⊗ L) ⊗ Δ[1] ⟶ E := pairCocone ha hb ≫ T
  let row : (K ⊗ L) ⊗ Δ[1] ⟶ E :=
    lift (fst _ _ ≫ fst K L ≫ ι₀ ≫ ha) (snd K L ▷ Δ[1] ≫ hb) ≫ T
  have row₀ : ι₀ ≫ row = ι₀ ≫ p := by
    simp only [row, p, pairCocone, comp_lift_assoc, ι₀_fst_assoc, ι₀_comp_assoc]
  have row₁ : ι₁ ≫ row = fst K L ≫ g := by
    ext d ⟨k, l⟩
    exact congrArg (fun w => T.app d (ha.app d ((ι₀ (X := K)).app d k), w))
      (congrArg (fun φ : L ⟶ D => φ.app d l) hy)
  have p₁ : ι₁ ≫ p = SSet.const (T.app _ (x, y)) := by
    change ι₁ ≫ lift (fst K L ▷ Δ[1] ≫ ha) (snd K L ▷ Δ[1] ≫ hb) ≫ T = _
    rw [comp_lift_assoc, ι₁_comp_assoc, ι₁_comp_assoc, hx, hy, comp_const, comp_const,
      show lift (SSet.const x : K ⊗ L ⟶ C) (SSet.const y) =
        SSet.const ((x, y) : (C ⊗ D) _⦋0⦌) by ext <;> rfl]
    exact const_comp _ T
  have colK₀ : ι₀ ≫ fst K L ▷ Δ[1] ≫ col = fst K L ≫ g := ι₀_comp_assoc _ _
  have colK₁ : ι₁ ≫ fst K L ▷ Δ[1] ≫ col = SSet.const (T.app _ (x, y)) := by
    rw [ι₁_comp_assoc, col₁, comp_const]
  -- the cocone is its row followed by its column
  have hid : ∀ (i : Fin 3) (j : Fin 2) {m} (t : (Δ[1] : SSet.{u}).obj m),
      (∀ r, j.predAbove (i.succAbove r) = r) →
        (stdSimplex.σ (n := 1) j).app m ((stdSimplex.δ (n := 1) i).app m t) = t :=
    fun i j m t hr => stdSimplex.ext _ _ fun l => hr _
  have hconst : ∀ (i : Fin 3) (j v : Fin 2) {m} (t : (Δ[1] : SSet.{u}).obj m),
      (∀ r, j.predAbove (i.succAbove r) = v) → ∀ l,
        stdSimplex.asOrderHom ((stdSimplex.σ (n := 1) j).app m
          ((stdSimplex.δ (n := 1) i).app m t)) l = v := fun i j v m t hr l => hr _
  have factor : cls row row₀ row₁ ≫ cls (fst K L ▷ Δ[1] ≫ col) colK₀ colK₁ =
      cls p rfl p₁ := by
    refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2
      ⟨lift (lift (fst (K ⊗ L) Δ[2] ≫ fst K L) (snd _ _ ≫ stdSimplex.σ 0) ≫ ha)
        (lift (fst (K ⊗ L) Δ[2] ≫ snd K L) (snd _ _ ≫ stdSimplex.σ 1) ≫ hb) ≫ T, ?_, ?_, ?_⟩
    · ext m ⟨⟨k, l⟩, t⟩
      exact congrArg (T.app m) (Prod.ext
        (congrArg (ha.app m) (Prod.ext rfl
          (stdSimplex.ext _ _ fun i => hconst 2 0 0 t (by decide) i)))
        (congrArg (hb.app m) (Prod.ext rfl (hid 2 1 t (by decide)))))
    · ext m ⟨⟨k, l⟩, t⟩
      refine congrArg (T.app m) (Prod.ext
        (congrArg (ha.app m) (Prod.ext rfl (hid 0 0 t (by decide)))) ?_)
      refine Eq.trans ?_ (congrArg (fun φ : L ⟶ D => φ.app m l) hy)
      exact congrArg (hb.app m) (Prod.ext rfl
        (stdSimplex.ext _ _ fun i => hconst 0 1 1 t (by decide) i))
    · ext m ⟨⟨k, l⟩, t⟩
      exact congrArg (T.app m) (Prod.ext
        (congrArg (ha.app m) (Prod.ext rfl (hid 1 0 t (by decide))))
        (congrArg (hb.app m) (Prod.ext rfl (hid 1 1 t (by decide)))))
  -- the rows form a colimit cocone of functors
  have hr : IsColimitCocone (curryRight row) (mapVertex g) :=
    isColimitCocone_of_evalAt (ι₁_curryRight row₁) fun k => by
      have e : curryRight row ≫ SSet.evalAt E k =
          hb ≫ lift (SSet.const ((ι₀ ≫ ha).app _ k)) (𝟙 D) ≫ T := by
        rw [comp_evalAt, curryRight, MonoidalClosed.uncurry_curry]
        ext d ⟨l, t⟩
        exact congrArg (fun w => T.app d (w, hb.app d (l, t)))
          (NatTrans.naturality_apply (ι₀ ≫ ha) _ k)
      have e' : (SSet.evalAt E k).app _ (mapVertex g) =
          T.app _ ((ι₀ ≫ ha).app _ k, y) :=
        (evalAt_mapVertex g k).trans (congrArg (fun w => T.app _ ((ι₀ ≫ ha).app _ k, w))
          (SSet.const_app_vertex y _))
      rw [e, e']
      exact hrow k
  have row₁' : ∀ (w : E _⦋0⦌) (d : (K ⊗ L) ⊗ Δ[1] ⟶ E), ι₁ ≫ d = SSet.const w →
      ι₁ ≫ d = fst K L ≫ SSet.const w := fun w d h => by rw [h, comp_const]
  -- a morphism out of the vertex, pulled back to the product
  have push : ∀ {w : E _⦋0⦌} (v : Edge (T.app _ (x, y)) w) (c : K ⊗ Δ[1] ⟶ E)
      (c₀ : ι₀ ≫ c = g) (c₁ : ι₁ ≫ c = SSet.const w)
      (b₀ : ι₀ ≫ fst K L ▷ Δ[1] ≫ c = fst K L ≫ g)
      (b₁ : ι₁ ≫ fst K L ▷ Δ[1] ≫ c = SSet.const w),
      cls col rfl col₁ ≫ constCls K v = cls c c₀ c₁ →
        cls p rfl p₁ ≫ constCls (K ⊗ L) v =
          cls row row₀ row₁ ≫ cls (fst K L ▷ Δ[1] ≫ c) b₀ b₁ := by
    intro w v c c₀ c₁ b₀ b₁ h
    obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 h
    rw [← factor, Category.assoc]
    congr 1
    refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨fst K L ▷ Δ[2] ≫ σ, ?_, ?_, ?_⟩
    · rw [whisker_exchange_assoc, h₂]
    · rw [whisker_exchange_assoc, h₀, constEdge, whiskerRight_snd_assoc]
      rfl
    · rw [whisker_exchange_assoc, h₁]
  have bs : ∀ {w : E _⦋0⦌} (c : K ⊗ Δ[1] ⟶ E), ι₀ ≫ c = g → ι₁ ≫ c = SSet.const w →
      ι₀ ≫ fst K L ▷ Δ[1] ≫ c = fst K L ≫ g ∧
        ι₁ ≫ fst K L ▷ Δ[1] ≫ c = SSet.const w := fun c c₀ c₁ =>
    ⟨by rw [ι₀_comp_assoc, c₀], by rw [ι₁_comp_assoc, c₁, comp_const]⟩
  refine isColimitCocone_of_comp_constCls_bijective hη η₀ η₁ rfl p₁ ?_ fun v w hvw => ?_
  · obtain ⟨e, he⟩ := hr.exists_cls_comp_constCls_eq (ι₀_curryRight row₀) (ι₁_curryRight row₁)
      (cls (curryRight η) (ι₀_curryRight η₀) (ι₁_curryRight (row₁' z η η₁)))
    obtain ⟨c, c₀, c₁, hc⟩ := MapEdge.exists_cls_eq
      (Truncated.HomotopyCategory.homMk e.toTruncated)
    replace he := (congrArg (cls (curryRight row) (ι₀_curryRight row₀) (ι₁_curryRight row₁) ≫ ·)
      (constCls_eq_of_homMk_eq L (v := mapEdge c c₀ c₁) (u := e) hc.symm)).symm.trans he
    obtain ⟨v, hv⟩ := hcol.exists_cls_comp_constCls_eq (p := g) rfl col₁ (cls c c₀ c₁)
    obtain ⟨b₀, b₁⟩ := bs c c₀ c₁
    exact ⟨v, (push v c c₀ c₁ b₀ b₁ hv).trans
      ((cls_comp_cls_fst_iff (f := ι₀ ≫ p) row₀ row₁ η₀ (row₁' z η η₁) c₀ c₁ b₀
        (row₁' z _ b₁)).2 he)⟩
  · obtain ⟨cv, cv₀, cv₁, hv⟩ := MapEdge.exists_cls_eq (cls col rfl col₁ ≫ constCls K v)
    obtain ⟨cw, cw₀, cw₁, hw⟩ := MapEdge.exists_cls_eq (cls col rfl col₁ ≫ constCls K w)
    obtain ⟨bv₀, bv₁⟩ := bs cv cv₀ cv₁
    obtain ⟨bw₀, bw₁⟩ := bs cw cw₀ cw₁
    obtain ⟨d, d₀, d₁, hd⟩ := MapEdge.exists_cls_eq (cls p rfl p₁ ≫ constCls (K ⊗ L) v)
    have d₁' := row₁' _ d d₁
    have ev := (cls_comp_cls_fst_iff (f := ι₀ ≫ p) row₀ row₁ d₀ d₁' cv₀ cv₁ bv₀
      (row₁' _ _ bv₁)).1 ((push v cv cv₀ cv₁ bv₀ bv₁ hv.symm).symm.trans hd.symm)
    have ew := (cls_comp_cls_fst_iff (f := ι₀ ≫ p) row₀ row₁ d₀ d₁' cw₀ cw₁ bw₀
      (row₁' _ _ bw₁)).1
        ((push w cw cw₀ cw₁ bw₀ bw₁ hw.symm).symm.trans (hvw.symm.trans hd.symm))
    exact hcol.homMk_eq_of_cls_comp_eq rfl col₁ v w (hv.symm.trans
      ((hr.homMk_eq_of_cls_comp_eq (ι₀_curryRight row₀) (ι₁_curryRight row₁)
        (mapEdge cv cv₀ cv₁) (mapEdge cw cw₀ cw₁) (ev.trans ew.symm)).trans hw))

end FoundationalLemmas
