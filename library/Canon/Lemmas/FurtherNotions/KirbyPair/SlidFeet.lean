/-
A morphism slides along a ribbon between the feet of the coupons.
-/
import Canon.Lemmas.FurtherNotions.KirbyPair.FootEnds
import Canon.Lemmas.FurtherNotions.KirbyPair.WordSlide
import Canon.Lemmas.RibbonGraph.EvalLaws.CuttingVal

/-!
# A morphism slides along a ribbon between the feet of the coupons

The value of a ribbon diagram is the value of a tangle after the colours of the coupons, bent to
morphisms from the unit object.  A ribbon between two coupons is a string of this tangle with both
of its ends below.  So a morphism at one of its ends may be put at the other one.

## Main results

* `FurtherNotions.KirbyPair.insert_comp_cval_eq`: a morphism slides along a string of a tangle.
* `FurtherNotions.KirbyPair.val_eq_of_feet`: a morphism slides along a ribbon of a ribbon diagram.
-/

universe v u

open CategoryTheory MonoidalCategory Autonomous RibbonGraphB RibbonGraphB.Diagram TangleB.RibbonCat

noncomputable section

namespace FurtherNotions.KirbyPair

open KirbyPlug

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [IsStrict V]

attribute [local instance] arrowMonoid

/-- In a strict category the product of the plugs is the row of the plugs. -/
theorem arrow_mk_plugs {A B : Boundary V} (D : Diagram A B)
    (p : ∀ c, 𝟙_ V ⟶ listObj signedObj (D.footWord c)) (σ : List (Fin D.graph.coupons)) :
    Arrow.mk (D.plugs p σ) = (σ.map fun c => Arrow.mk (p c)).prod := by
  induction σ with
  | nil => rfl
  | cons c σ ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    obtain ⟨h, e⟩ := exists_appIso_eq signedObj (D.footWords σ) (D.footWord c)
    obtain ⟨h', e'⟩ := IsStrict.exists_leftUnitor_eq (𝟙_ V)
    change Arrow.mk ((λ_ (𝟙_ V)).inv ≫ (p c ⊗ₘ D.plugs p σ) ≫ (appIso _ _ _).inv) = _
    rw [e, e']
    exact (Arrow.arrow_mk_eqToHom_comp _ h'.symm).trans (Arrow.arrow_mk_comp_eqToHom _ h.symm)

/-- In a strict category a morphism from the unit is put in behind a word. -/
theorem arrow_mk_insert (w : List (V × Bool)) {F : List (V × Bool)}
    (P : 𝟙_ V ⟶ listObj signedObj F) : Arrow.mk ((ρ_ (listObj signedObj w)).inv ≫
      listObj signedObj w ◁ P ≫ (appIso signedObj w F).inv) =
      Arrow.mk (𝟙 (listObj signedObj w)) * Arrow.mk P := by
  obtain ⟨h, e⟩ := exists_appIso_eq signedObj F w
  obtain ⟨h', e'⟩ := IsStrict.exists_rightUnitor_eq (listObj signedObj w)
  rw [e, e', ← id_tensorHom]
  exact (Arrow.arrow_mk_eqToHom_comp _ h'.symm).trans (Arrow.arrow_mk_comp_eqToHom _ h.symm)

omit [RightRigidCategory V] in
/-- In a strict category the identity of the product of a word is the row of the identities. -/
theorem arrow_mk_id_listObj {L : Type*} (o : L → V) :
    ∀ w : List L, Arrow.mk (𝟙 (listObj o w)) = (w.map fun x => Arrow.mk (𝟙 (o x))).prod
  | [] => rfl
  | x :: w => by
    rw [List.map_cons, List.prod_cons, ← arrow_mk_id_listObj o w]
    exact congrArg Arrow.mk (id_tensorHom_id (o x) (listObj o w)).symm

omit [IsStrict V] in
/-- The arrow of `toTarget` is that of an identity for an equality of colours. -/
theorem arrow_mk_toTarget_eqToHom {X Y : V} (e : X = Y) (s : Bool) :
    Arrow.mk (toTarget (eqToHom e) s) = Arrow.mk (𝟙 (signedObj (X, s))) := by
  subst e
  cases s <;> rfl

omit [IsStrict V] in
/-- The arrow of `toSource` is that of an identity for an equality of colours. -/
theorem arrow_mk_toSource_eqToHom {X Y : V} (e : X = Y) (s : Bool) :
    Arrow.mk (toSource (eqToHom e) s) = Arrow.mk (𝟙 (signedObj (X, s))) := by
  subst e
  cases s
  · exact congrArg Arrow.mk rightAdjointMate_id
  · rfl

omit [RightRigidCategory V] in
/-- A composite behind a passive object. -/
theorem one_mul_comp {Z : V} {p q r : Arrow V} {hp : q.right = r.left} (e : p = comp q r hp) :
    Arrow.mk (𝟙 Z) * p = comp (Arrow.mk (𝟙 Z) * q) (Arrow.mk (𝟙 Z) * r)
      (congrArg (Z ⊗ ·) hp) := by
  rw [e, ← comp_mul_comp (Arrow.mk (𝟙 Z)) (Arrow.mk (𝟙 Z)) q r rfl hp, comp_id]

section Tangle

open TangleB

variable [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ) {v w : List Bool} {f : FramedHom v w} {a c : ℕ}
  {T : FramedTangleB a c}

/-- **A morphism slides along a string of a tangle** between the morphisms that are put in at its
ends. -/
theorem insert_comp_cval_eq (hc : f.NoCircles) (hT : f.IsClassOf T) {X Y : Fin a → V}
    (h : ∀ i, X i ⟶ Y i) {β : Fin a} (hne : ∀ i, i ≠ β → ∃ e : X i = Y i, h i = eqToHom e)
    {L₁ L₂ : List (Fin a × Bool)} (hL : T.toTangleB.faceEnds false = L₁ ++ L₂)
    (hβ : ∀ e, (β, e) ∈ L₂) {u FX FY r : List (V × Bool)}
    (hX : T.toTangleB.colWord X false = u ++ FX) (hu : u.length = L₁.length)
    (hY : L₂.map (fun e => (Y e.1, T.toTangleB.endSign e)) = FY)
    (hr : T.toTangleB.colWord X true = r) {PX : 𝟙_ V ⟶ listObj signedObj FX}
    {PY : 𝟙_ V ⟶ listObj signedObj FY} {q : Arrow V}
    (eX : ∃ h', Arrow.mk PX = comp q (L₂.map fun e =>
      Arrow.mk (toSource (h e.1) (T.toTangleB.endSign e))).prod h')
    (eY : ∃ h', Arrow.mk PY = comp q (L₂.map fun e =>
      Arrow.mk (toTarget (h e.1) (T.toTangleB.endSign e))).prod h') :
    ((ρ_ _).inv ≫ listObj signedObj u ◁ PX ≫ (appIso signedObj u FX).inv) ≫
        f.cval hθ (u ++ FX) r =
      ((ρ_ _).inv ≫ listObj signedObj u ◁ PY ≫ (appIso signedObj u FY).inv) ≫
        f.cval hθ (u ++ FY) r := by
  let s := T.toTangleB.endSign
  have hnd := T.toTangleB.nodup_faceEnds false
  have key := rowMap_comp_cval hθ hc hT h (fun e => hL ▸ List.mem_append_right L₁ (hβ e)) hne hr
  rw [hL] at hnd
  have hL₁ : ∀ e ∈ L₁, e.1 ≠ β := by
    rintro ⟨i, e⟩ he rfl
    exact List.disjoint_of_nodup_append hnd he (hβ e)
  obtain ⟨hu₁, hFX⟩ : L₁.map (fun e => (X e.1, s e)) = u ∧ L₂.map (fun e => (X e.1, s e)) = FX := by
    refine List.append_inj ?_ (by rw [List.length_map, hu])
    rw [← hX, ← List.map_append, ← hL]
    rfl
  have hu₂ : L₁.map (fun e => (Y e.1, s e)) = u := by
    rw [← hu₁]
    exact List.map_congr_left fun e he => by rw [(hne e.1 (hL₁ e he)).fst]
  have side : ∀ {g g' : Fin a × Bool → V × Bool} (k : ∀ e, signedObj (g e) ⟶ signedObj (g' e))
      {F : List (V × Bool)} {P : 𝟙_ V ⟶ listObj signedObj F},
      (∀ e ∈ L₁, Arrow.mk (k e) = Arrow.mk (𝟙 (signedObj (X e.1, s e)))) → L₁.map g' = u →
      L₂.map g' = F → (∃ h', Arrow.mk P = comp q (L₂.map fun e => Arrow.mk (k e)).prod h') →
      ∃ h', Arrow.mk (((ρ_ _).inv ≫ listObj signedObj u ◁ P ≫ (appIso signedObj u F).inv) ≫
        f.cval hθ (u ++ F) r) = comp (Arrow.mk (𝟙 (listObj signedObj u)) * q)
          (Arrow.mk (rowMap signedObj k (T.toTangleB.faceEnds false) ≫
            f.cval hθ ((T.toTangleB.faceEnds false).map g') r)) h' := by
    rintro g g' k F P hk hg₁ hg₂ ⟨h', e⟩
    have hrow : Arrow.mk (rowMap signedObj k (T.toTangleB.faceEnds false)) =
        Arrow.mk (𝟙 (listObj signedObj u)) * (L₂.map fun e => Arrow.mk (k e)).prod := by
      rw [arrow_mk_rowMap, hL, List.map_append, List.prod_append, List.map_congr_left hk, ← hu₁,
        arrow_mk_id_listObj, List.map_map]
      rfl
    have hw : (T.toTangleB.faceEnds false).map g' = u ++ F := by
      rw [hL, List.map_append, hg₁, hg₂]
    have hP := (arrow_mk_insert u P).trans ((one_mul_comp e).trans (comp_congr rfl hrow.symm _))
    exact ⟨_, (mk_comp _ _).trans ((comp_congr hP (by rw [hw]) _).trans
      ((comp_assoc _ _ _ _ rfl).trans (comp_congr rfl (mk_comp _ _).symm _)))⟩
  obtain ⟨h₁, e₁⟩ := side (g := fun e => (cond (s e) (X e.1) (Y e.1), s e))
    (fun e => toSource (h e.1) (s e)) (fun e he => by
      obtain ⟨h', h''⟩ := hne e.1 (hL₁ e he)
      rw [h'', arrow_mk_toSource_eqToHom]) hu₁ hFX eX
  obtain ⟨h₂, e₂⟩ := side (g := fun e => (cond (s e) (X e.1) (Y e.1), s e))
    (fun e => toTarget (h e.1) (s e)) (fun e he => by
      obtain ⟨h', h''⟩ := hne e.1 (hL₁ e he)
      rw [h'', arrow_mk_toTarget_eqToHom]) hu₂ hY eY
  exact (Arrow.mk_inj _ _).1
    (e₁.trans ((comp_congr rfl (congrArg Arrow.mk key.symm) _).trans e₂.symm))

end Tangle

omit [IsStrict V] in
/-- The colours and signs at the feet of a coupon spell its word. -/
theorem map_feet {A B : Boundary V} (D : Diagram A B) (c : Fin D.graph.coupons) :
    (feet D.graph c).map (fun b => (D.colouring.ribbon b.1, D.graph.upward b false)) =
      D.footWord c := by
  rw [feet, List.map_append, List.map_reverse]
  rfl

section Diagram

variable [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ) {A B : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
  {D : Diagram A B} {κ : D.graph.Colouring V}
  {hcov : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts,
    ∃ a₀ ∈ (if top then B else A).pts, a₀.1 = a.1}
  {hfree : ∀ top : Bool, ∀ a₀ ∈ (if top then B else A).pts, ∀ b, D.graph.IsFree b →
    D.strand b.1 (level b.2) = (a₀.1.1, a₀.1.2, level top) →
    (a₀.1, a₀.2.1, κ.ribbon b.1, a₀.2.2.2) ∈ (if top then B else A).pts}

/-- A morphism slides along a ribbon of a diagram without annuli, when it appears at the feet of the
coupons. -/
theorem val_eq_of_feet (hann : ∀ r, D.graph.annular r = false) {r₀ : Fin D.graph.ribbons}
    (hr₀ : ∀ e, ∃ c top, (r₀, e) ∈ D.graph.legs c top)
    (h : ∀ r, D.colouring.ribbon r ⟶ κ.ribbon r)
    (hne : ∀ r, r ≠ r₀ → ∃ e : D.colouring.ribbon r = κ.ribbon r, h r = eqToHom e)
    (q : Fin D.graph.coupons → Arrow V)
    (hD : ∀ c, ∃ h', Arrow.mk (D.plug θ c) = comp (q c) ((feet D.graph c).map fun b =>
      Arrow.mk (toSource (h b.1) (D.graph.upward b false))).prod h')
    (hκ : ∀ c, ∃ h', Arrow.mk ((D.recolour κ hcov hfree).plug θ c) =
      comp (q c) ((feet D.graph c).map fun b =>
        Arrow.mk (toTarget (h b.1) (D.graph.upward b false))).prod h') :
    D.val hθ hA hB = (D.recolour κ hcov hfree).val hθ hA hB := by
  obtain ⟨X⟩ := D.nonempty_cutting
  obtain ⟨δ, η, hf, hcls, hcls'⟩ := X.exists_isClassOf_recolour κ hcov hfree hA hB hA hB
  have hA₁ : X.bottom.IsCentred := X.isCut.isCentred hA
  let E := X.tails.cutDiagram X.isClear.isSeparated hf X.bottom X.isCut.pts_eq
  have hcls₂ : ∀ vb vt : List (V × Bool),
      ((X.recolour κ hcov hfree).diagram.tangleClass (X.recolour κ hcov hfree).isCut.coupons_eq_zero
        ((X.recolour κ hcov hfree).isCut.isCentred hA) hB).cval hθ vb vt =
      (E.tangleClass rfl hA₁ hB).cval hθ vb vt :=
    fun vb vt => TangleB.FramedHom.cval_eq_of_isClassOf hθ hcls'
      (TangleB.FramedHom.isClassOf_mk _ _) vb vt
  have hc := E.noCircles_tangleClass rfl hA₁ hB hann
  have hT : (E.tangleClass rfl hA₁ hB).IsClassOf (E.tangle rfl hA₁ hB) :=
    TangleB.FramedHom.isClassOf_mk _ _
  let T := (E.tangle rfl hA₁ hB).toTangleB
  let ea := E.graph.arcEquiv
  let ψ : Fin D.graph.ribbons × Bool → Fin E.graph.numArcs × Bool := fun b =>
    (ea.symm (⟨b.1, hann b.1⟩ : {r // D.graph.annular r = false}), xor b.2 (D.graph.dir b.1))
  let Z := X.order.flatMap (feet D.graph)
  have hdrop : (T.faceEnds false).drop A.pointList.length = Z.map ψ :=
    drop_faceEnds X hann hf hA₁ hB
  have hL : T.faceEnds false = (T.faceEnds false).take A.pointList.length ++ Z.map ψ := by
    rw [← hdrop, List.take_append_drop]
  have hwb : T.colWord (fun i => D.colouring.ribbon (ea i).1) false =
      A.colWord ++ D.footWords X.order :=
    (E.map_ends_eq_map_points rfl hA₁ hB E.graph.arcEquiv E.graph.circleEquiv false
      (TangleB.mem_faceEnds _ false) (TangleB.pairwise_faceEnds _ false)
      (fun a => X.bottom.mem_pointList) hA₁.pairwise_pointList).trans X.colWord_bottom
  have hwt : T.colWord (fun i => D.colouring.ribbon (ea i).1) true = B.colWord :=
    E.map_ends_eq_map_points rfl hA₁ hB E.graph.arcEquiv E.graph.circleEquiv true
      (TangleB.mem_faceEnds _ true) (TangleB.pairwise_faceEnds _ true)
      (fun a => B.mem_pointList) hB.pairwise_pointList
  have hψ : ∀ b, (ea (ψ b).1).1 = b.1 := fun b =>
    congrArg Subtype.val (ea.apply_symm_apply _)
  have hsign : ∀ b ∈ Z, T.endSign (ψ b) = D.graph.upward b false := fun b hb => by
    have hb' : ψ b ∈ T.faceEnds false := by
      rw [hL]
      exact List.mem_append_right _ (List.mem_map_of_mem hb)
    have ht : ¬ T.IsTopEnd (ψ b) := fun h' =>
      Bool.noConfusion (((T.mem_faceEnds false _).1 hb').1 h')
    have : T.endSign (ψ b) = xor b.2 (D.graph.dir b.1) := by
      simp [TangleB.endSign, ht, ψ]
    rw [this, RibbonGraphB.upward]
    cases b.2 <;> cases D.graph.dir b.1 <;> rfl
  have hplugs : ∀ {k : Fin E.graph.numArcs × Bool → Arrow V}
      {k' : Fin D.graph.ribbons × Bool → Arrow V} {p : Fin D.graph.coupons → Arrow V},
      (∀ b ∈ Z, k (ψ b) = k' b) → (∀ c, ∃ h', p c = comp (q c) ((feet D.graph c).map k').prod h') →
      ∃ h', (X.order.map p).prod = comp (X.order.map q).prod ((Z.map ψ).map k).prod h' := by
    intro k k' p hk hp
    have e₁ : ((Z.map ψ).map k).prod =
        (X.order.map fun c => ((feet D.graph c).map k').prod).prod := by
      rw [List.map_map, List.map_congr_left (f := k ∘ ψ) hk, List.map_flatMap, List.flatMap_def,
        List.prod_flatten, List.map_map]
      rfl
    choose h' hp using hp
    exact ⟨_, (congrArg (fun p => (X.order.map p).prod) (funext hp)).trans
      ((prod_map_comp h' X.order).trans (comp_congr rfl e₁.symm _))⟩
  have hwords : ∀ (col : Fin D.graph.ribbons → V) {W : Fin D.graph.coupons → List (V × Bool)},
      (∀ c, (feet D.graph c).map (fun b => (col b.1, D.graph.upward b false)) = W c) →
      (Z.map ψ).map (fun e => (col (ea e.1).1, T.endSign e)) = (X.order.map W).flatten := by
    intro col W hW
    rw [List.map_map, List.map_congr_left (g := fun b => (col b.1, D.graph.upward b false))
      fun b hb => Prod.ext (congrArg col (hψ b)) (hsign b hb), List.map_flatMap, List.flatMap_def,
      List.map_congr_left fun c _ => hW c]
  have hcoup : ∀ (k : ∀ {X Y : V} (_ : X ⟶ Y) (s : Bool), Arrow V), ∀ b ∈ Z,
      k (h (ea (ψ b).1).1) (T.endSign (ψ b)) = k (h b.1) (D.graph.upward b false) :=
    fun k b hb => by rw [hψ, hsign b hb]
  have hr : ∀ e, (ea.symm (⟨r₀, hann r₀⟩ : {r // D.graph.annular r = false}), e) ∈ Z.map ψ := by
    intro e
    obtain ⟨c, top, hc⟩ := hr₀ (xor e (D.graph.dir r₀))
    refine List.mem_map.2 ⟨(r₀, xor e (D.graph.dir r₀)),
      List.mem_flatMap.2 ⟨c, X.isFootOrder.1 c, ?_⟩, Prod.ext rfl ?_⟩
    · cases top
      · exact List.mem_append_left _ (List.mem_reverse.2 hc)
      · exact List.mem_append_right _ hc
    · simp [ψ]
  have key := insert_comp_cval_eq hθ hc hT (X := fun i => D.colouring.ribbon (ea i).1)
    (Y := fun i => κ.ribbon (ea i).1) (fun i => h (ea i).1) (fun i hi => hne _ fun h' => hi ?_)
    hL hr hwb ?_ ((hwords κ.ribbon (map_feet (D.recolour κ hcov hfree))).trans
      ((D.recolour κ hcov hfree).footWords_eq_flatten X.order).symm) hwt
    (PX := D.plugs (D.plug θ) X.order)
    (PY := (D.recolour κ hcov hfree).plugs ((D.recolour κ hcov hfree).plug θ) X.order)
    (q := (X.order.map q).prod) ?_ ?_
  · rw [Diagram.val_eq_cutting_val hθ hann hA hB X,
      Diagram.val_eq_cutting_val hθ (D := D.recolour κ hcov hfree) hann hA hB
        (X.recolour κ hcov hfree), X.val_eq_cval hθ _ hA hB,
      (X.recolour κ hcov hfree).val_eq_cval hθ _ hA hB, hcls, hcls₂]
    simp only [Category.assoc] at key
    have key' := congrArg (fun F => A.evalObjIso.hom ≫ F ≫ B.evalObjIso.inv) key
    simp only [Category.assoc] at key'
    exact key'
  · exact (Equiv.eq_symm_apply ea).2 (Subtype.ext h')
  · have hlen := congrArg List.length hwb
    rw [TangleB.colWord, List.length_map, List.length_append] at hlen
    rw [List.length_take, hlen]
    simp [Boundary.colWord]
  · obtain ⟨h', e⟩ := hplugs (k := fun e => Arrow.mk (toSource (h (ea e.1).1) (T.endSign e)))
      (hcoup fun k s => Arrow.mk (toSource k s)) hD
    exact ⟨h', (arrow_mk_plugs D _ _).trans e⟩
  · obtain ⟨h', e⟩ := hplugs (k := fun e => Arrow.mk (toTarget (h (ea e.1).1) (T.endSign e)))
      (hcoup fun k s => Arrow.mk (toTarget k s)) hκ
    exact ⟨h', (arrow_mk_plugs (D.recolour κ hcov hfree) _ _).trans e⟩

end Diagram

end FurtherNotions.KirbyPair
