import Canon.Lemmas.InfinityCat.MixedSections.Squares

/-!
# Exchange of Cartesian and coCartesian sections

Let `q` be a coCartesian and Cartesian fibration and `g : J' ⊗ K' ⟶ S` a family of maps to its
base.  Suppose that Cartesian sections along `J'` descend to a vertex `t` and along `J ⟶ J'`, and
that for every vertex of `J` coCartesian sections along `K'` descend along `K ⟶ K'`.  If the squares
given by an edge of `J` and one of `K'` are right adjointable, then coCartesian sections over
`g (t, -)` descend along `K ⟶ K'` too.

The proof passes to the maps `J' ⊗ K' ⟶ X` that are Cartesian along `J'` and coCartesian along
`K'`: a section at `t` extends to one of them and is determined by it.

See more: Lurie, *Higher algebra*, Corollary 4.7.4.18.

## Main results

* `InfinityCat.descends_of_exchange`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.MarkedPair (Descends baseAt)

namespace InfinityCat

variable {X S A B C W J J' K K' : SSet.{u}} {q : X ⟶ S}

/-- The values of a family at a vertex, on the edges of its parameters. -/
theorem lift_const_comp_app_one (z : A _⦋0⦌) (w : W _⦋1⦌) (T : A ⊗ W ⟶ X) :
    (lift (SSet.const z) (𝟙 W) ≫ T).app _ w = T.app _ (A.σ 0 z, w) :=
  congrArg (fun x => T.app _ (x, w)) (const_app_one z w)

/-- The value of a family at a vertex over the interval of an edge of its parameters. -/
theorem yonedaEquiv_value_eq_app (z : A _⦋0⦌) (w : W _⦋1⦌) (T : A ⊗ W ⟶ X) :
    SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ A ◁ SSet.yonedaEquiv.symm w ≫ T) =
      T.app _ (A.σ 0 z, w) := by
  rw [← comp_lift_const_assoc, yonedaEquiv_symm_comp_eq_app, lift_const_comp_app_one]

/-- The base of a family restricted to other parameters. -/
theorem baseAt_whiskerLeft_comp {V : SSet.{u}} (m : V ⟶ W) (g : A ⊗ W ⟶ S) (v : V _⦋0⦌) :
    baseAt (A ◁ m ≫ g) v = baseAt g (m.app _ v) := by
  rw [baseAt, lift_whiskerLeft_assoc, const_comp]

/-- Restricting the parameters of a family that is Cartesian along the first factor. -/
theorem IsCartesianAlong.whiskerLeft_comp {V : SSet.{u}} {T : A ⊗ W ⟶ X}
    (h : IsCartesianAlong q T) (m : V ⟶ W) : IsCartesianAlong q (A ◁ m ≫ T) := fun e v => by
  have := h e (m.app _ v)
  rw [← σ_naturality_apply] at this
  exact this

/-- Restricting the parameters of a family that is coCartesian along the first factor. -/
theorem IsCoCartesianAlong.whiskerLeft_comp {V : SSet.{u}} {T : A ⊗ W ⟶ X}
    (h : IsCoCartesianAlong q T) (m : V ⟶ W) : IsCoCartesianAlong q (A ◁ m ≫ T) := fun e v => by
  have := h e (m.app _ v)
  rw [← σ_naturality_apply] at this
  exact this

/-- **CoCartesian values of a Cartesian family spread** from `B` to `C`, if Cartesian sections
descend to both and the squares given by the edges of `C` are right adjointable. -/
theorem isCoCartesianEdge_exchange [Quasicategory S] (hq : IsCoCartesianFibration q)
    (hq' : IsCoCartesianFibration (opFunctor.map q)) (i : B ⟶ A) (j : C ⟶ A) {T : A ⊗ W ⟶ X}
    (hT : IsCartesianAlong q T) (w : W _⦋1⦌)
    (hi : ∀ x : W _⦋0⦌, Descends (opFunctor.map q) (opFunctor.map (baseAt (T ≫ q) x))
      (opFunctor.map i))
    (hj : ∀ x : W _⦋0⦌, Descends (opFunctor.map q) (opFunctor.map (baseAt (T ≫ q) x))
      (opFunctor.map j))
    (hB : ∀ b : B _⦋0⦌, IsCoCartesianEdge q (T.app _ (A.σ 0 (i.app _ b), w)))
    (hs : ∀ a : C _⦋1⦌, (∃ c : C _⦋0⦌, a = C.σ 0 c) ∨ IsRightAdjointableSquare q
      ((SSet.yonedaEquiv.symm a ≫ j ⊗ₘ SSet.yonedaEquiv.symm w) ≫ T ≫ q)) (c : C _⦋0⦌) :
    IsCoCartesianEdge q (T.app _ (A.σ 0 (j.app _ c), w)) := by
  have hbase (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
      baseAt ((A ◁ SSet.yonedaEquiv.symm w ≫ T) ≫ q) x =
        baseAt (T ≫ q) ((SSet.yonedaEquiv.symm w).app _ x) := by
    rw [Category.assoc, baseAt_whiskerLeft_comp]
  have key := isCoCartesianEdge_value_of_descends hq hq' i j
    (hT.whiskerLeft_comp (SSet.yonedaEquiv.symm w))
    (fun x => by rw [hbase]; exact hi _) (fun x => by rw [hbase]; exact hj _)
    (fun b => by rw [yonedaEquiv_value_eq_app]; exact hB b)
    (fun u hu hu₀ hue a => by
      obtain ⟨c, rfl⟩ | ha := hs a
      · exact isCartesianEdge_app_σ hq.1 (ι₁ ≫ u) c
      · refine IsRightAdjointableSquare.isCartesianEdge_end_of_homotopy hq hq' a ?_ hue ?_
        · rw [hu]
          refine (congrArg (IsRightAdjointableSquare q) ?_).mpr ha
          rw [MonoidalCategory.tensorHom_def, comp_whiskerRight]
          simp only [Category.assoc]
        · rw [hu₀]
          have := hT (j.app _ a) ((SSet.yonedaEquiv.symm w).app _ (stdSimplex.obj₀Equiv.symm 0))
          have e := lift_id_const_app_one (A := A)
            ((SSet.yonedaEquiv.symm w).app _ (stdSimplex.obj₀Equiv.symm 0)) (j.app _ a)
          rw [← e] at this
          refine (congrArg (fun φ : A ⟶ X => SSet.IsCartesianEdge q (φ.app _ (j.app _ a)))
            (?_ : ι₀ ≫ A ◁ SSet.yonedaEquiv.symm w ≫ T = lift (𝟙 A) (SSet.const
              ((SSet.yonedaEquiv.symm w).app _ (stdSimplex.obj₀Equiv.symm 0))) ≫ T)).mpr this
          exact (lift_whiskerLeft_assoc _ _ _ _).trans
            (congrArg (fun z => lift (𝟙 A) z ≫ T) (const_comp _ _))) c
  rwa [yonedaEquiv_value_eq_app] at key

/-- **Cartesian values of a coCartesian family spread** from `K` to `K'`, if coCartesian sections
descend along `K ⟶ K'` and the squares are right adjointable. -/
theorem isCartesianEdge_exchange [Quasicategory S] (hq : IsCoCartesianFibration q)
    (hq' : IsCoCartesianFibration (opFunctor.map q)) (r : B ⟶ A) {T : A ⊗ W ⟶ X}
    (hT : IsCoCartesianAlong q T) (w : W _⦋1⦌)
    (hr : ∀ x : W _⦋0⦌, Descends q (baseAt (T ≫ q) x) r)
    (hB : ∀ b : B _⦋0⦌, SSet.IsCartesianEdge q (T.app _ (A.σ 0 (r.app _ b), w)))
    (hs : ∀ a : A _⦋1⦌, IsRightAdjointableSquare q
      (lift (snd _ _ ≫ SSet.yonedaEquiv.symm a) (fst _ _ ≫ SSet.yonedaEquiv.symm w) ≫ T ≫ q))
    (a : A _⦋0⦌) : SSet.IsCartesianEdge q (T.app _ (A.σ 0 a, w)) := by
  have hbase (x : (Δ[1] : SSet.{u}) _⦋0⦌) :
      baseAt ((A ◁ SSet.yonedaEquiv.symm w ≫ T) ≫ q) x =
        baseAt (T ≫ q) ((SSet.yonedaEquiv.symm w).app _ x) := by
    rw [Category.assoc, baseAt_whiskerLeft_comp]
  have key := isCartesianEdge_value_of_descends hq hq' r (𝟙 A)
    (hT.whiskerLeft_comp (SSet.yonedaEquiv.symm w))
    (fun x => by rw [hbase]; exact hr _) (fun x => MarkedPair.descends_id hq.1 _)
    (fun b => by rw [yonedaEquiv_value_eq_app]; exact hB b)
    (fun u hu hu₁ hue a => by
      refine IsRightAdjointableSquare.isCoCartesianEdge_start a ?_ hue ?_
      · rw [hu]
        refine (congrArg (IsRightAdjointableSquare q) ?_).mpr (hs a)
        rw [id_whiskerRight, Category.id_comp, Category.assoc, lift_whiskerLeft_assoc]
      · rw [hu₁, Category.id_comp]
        have := hT a ((SSet.yonedaEquiv.symm w).app _ (stdSimplex.obj₀Equiv.symm 1))
        rw [← lift_id_const_app_one] at this
        refine (congrArg (fun φ : A ⟶ X => IsCoCartesianEdge q (φ.app _ a))
          (?_ : ι₁ ≫ A ◁ SSet.yonedaEquiv.symm w ≫ T = lift (𝟙 A) (SSet.const
            ((SSet.yonedaEquiv.symm w).app _ (stdSimplex.obj₀Equiv.symm 1))) ≫ T)).mpr this
        exact (lift_whiskerLeft_assoc _ _ _ _).trans
          (congrArg (fun z => lift (𝟙 A) z ≫ T) (const_comp _ _))) a
  rw [NatTrans.id_app, ConcreteCategory.id_apply, yonedaEquiv_value_eq_app] at key
  exact key

/-- Families of Cartesian sections extend along a monomorphism along which sections descend at
every parameter. -/
theorem exists_cartesianAlong_extension_of_descends [Quasicategory S]
    (hq : IsCoCartesianFibration (opFunctor.map q)) (i : B ⟶ A) [Mono i] (g : A ⊗ W ⟶ S)
    (h : ∀ w : W _⦋0⦌, Descends (opFunctor.map q) (opFunctor.map (baseAt g w)) (opFunctor.map i))
    {u : B ⊗ W ⟶ X} (hu : u ≫ q = i ▷ W ≫ g) (eu : IsCartesianAlong q u) :
    ∃ G : A ⊗ W ⟶ X, G ≫ q = g ∧ IsCartesianAlong q G ∧ i ▷ W ≫ G = u := by
  have hb {D Y : SSet.{u}} (f f' : D ⊗ ((⊥ : W.Subcomplex) : SSet.{u}) ⟶ Y) : f = f' := by
    ext Δ x
    exact (show False from x.2.2).elim
  obtain ⟨G, h₁, h₂, h₃, -⟩ := exists_cartesianAlong_extension hq i (⊥ : W.Subcomplex).ι g h
    (u₀ := snd _ _ ≫ SSet.Subcomplex.isInitialBot.to X) (hb _ _) hu (hb _ _) eu
    (fun e w => (show False from w.2).elim)
  exact ⟨G, h₁, h₂, h₃⟩

section

variable [Quasicategory S] (hq : IsCoCartesianFibration q)
  (hq' : IsCoCartesianFibration (opFunctor.map q)) (g : J' ⊗ K' ⟶ S) (i : J ⟶ J') (t : J' _⦋0⦌)
  (ht : ∀ k : K' _⦋0⦌, Descends (opFunctor.map q)
    (opFunctor.map (lift (𝟙 J') (SSet.const k) ≫ g)) (opFunctor.map (SSet.const t : Δ[0] ⟶ J')))
  (hi : ∀ k : K' _⦋0⦌, Descends (opFunctor.map q)
    (opFunctor.map (lift (𝟙 J') (SSet.const k) ≫ g)) (opFunctor.map i))
  (hs : ∀ (a : J _⦋1⦌) (b : K' _⦋1⦌), IsRightAdjointableSquare q
    ((SSet.yonedaEquiv.symm a ≫ i ⊗ₘ SSet.yonedaEquiv.symm b) ≫ g))
include hq hq' ht hi hs

/-- A family that is Cartesian along `J'` is coCartesian at `t` exactly when it is at all vertices
of `J`. -/
theorem isCoCartesianEdge_tip_iff {m : W ⟶ K'} {T : J' ⊗ W ⟶ X} (hT : IsCartesianAlong q T)
    (hTq : T ≫ q = J' ◁ m ≫ g) (w : W _⦋1⦌) :
    IsCoCartesianEdge q (T.app _ (J'.σ 0 t, w)) ↔
      ∀ j : J _⦋0⦌, IsCoCartesianEdge q (T.app _ (J'.σ 0 (i.app _ j), w)) := by
  have hbase (x : W _⦋0⦌) : baseAt (T ≫ q) x = lift (𝟙 J') (SSet.const (m.app _ x)) ≫ g := by
    rw [hTq, baseAt_whiskerLeft_comp]
  have hwm : SSet.yonedaEquiv.symm w ≫ m = SSet.yonedaEquiv.symm (m.app _ w) := by
    rw [Equiv.eq_symm_apply, yonedaEquiv_symm_comp_eq_app]
  refine ⟨fun h j => ?_, fun h => ?_⟩
  · refine isCoCartesianEdge_exchange hq hq' (SSet.const t : Δ[0] ⟶ J') i hT w
      (fun x => by rw [hbase]; exact ht _) (fun x => by rw [hbase]; exact hi _)
      (fun b => by rw [const_app_zero]; exact h) (fun a => Or.inr ?_) j
    refine (congrArg (IsRightAdjointableSquare q) ?_).mpr (hs a (m.app _ w))
    rw [hTq, ← hwm, MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
      MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
  · have := isCoCartesianEdge_exchange hq hq' i (SSet.const t : Δ[0] ⟶ J') hT w
      (fun x => by rw [hbase]; exact hi _) (fun x => by rw [hbase]; exact ht _)
      h (fun a => Or.inl
        ⟨stdSimplex.obj₀Equiv.symm 0, stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩)
      (stdSimplex.obj₀Equiv.symm 0)
    rwa [const_app_zero] at this

/-- The exchange of sections for the inclusion of a part of `K'`. -/
theorem descends_ι_of_exchange [Mono i] (K : K'.Subcomplex)
    (hr : ∀ j : J _⦋0⦌, Descends q (lift (SSet.const (i.app _ j)) (𝟙 K') ≫ g) K.ι) :
    Descends q (lift (SSet.const t) (𝟙 K') ≫ g) K.ι := by
  rw [MarkedPair.descends_iff_extends hq]
  refine MarkedPair.extends_of_family_extension fun U U' uC uK hu hC hK eC eK => ?_
  obtain ⟨p, hp₁, hp₂⟩ := exists_desc_unionProd_of_eq K U' uK uC hu.symm
  let P := K.unionProd U'
  let g₂ : J' ⊗ (K' ⊗ U) ⟶ S := J' ◁ fst K' U ≫ g
  have hbase (w : (K' ⊗ U : SSet.{u}) _⦋0⦌) :
      baseAt g₂ w = lift (𝟙 J') (SSet.const ((fst K' U).app _ w)) ≫ g :=
    baseAt_whiskerLeft_comp _ _ _
  have hpq : p ≫ q = P.ι ≫ fst _ _ ≫ lift (SSet.const t) (𝟙 K') ≫ g :=
    (Subcomplex.unionProd.isPushout K U').hom_ext
      (by rw [reassoc_of% hp₁, hK, Subcomplex.unionProd.ι₁_ι_assoc, whiskerLeft_fst_assoc])
      (by rw [reassoc_of% hp₂, hC, Subcomplex.unionProd.ι₂_ι_assoc, whiskerRight_fst_assoc])
  -- the partial section at the tip extends along `J'`
  obtain ⟨T, hTq, hT, hTt⟩ := exists_cartesianAlong_extension_of_descends hq'
    (SSet.const t : Δ[0] ⟶ J') (J' ◁ P.ι ≫ g₂)
    (fun w => by rw [baseAt_whiskerLeft_comp, hbase]; exact ht _) (u := snd _ _ ≫ p)
    (by
      rw [Category.assoc, hpq]
      simp only [g₂, ← Category.assoc]
      refine congrArg (· ≫ g) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp)
    (fun e w => isCartesianEdge_app_σ hq.1 p w)
  have hTt' (w : (P : SSet.{u}) _⦋1⦌) : T.app _ (J'.σ 0 t, w) = p.app _ w := by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app hTt (op ⦋1⦌))
      (((Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0), w) :
        (Δ[0] ⊗ (P : SSet.{u}) : SSet.{u}) _⦋1⦌)
    refine Eq.trans (congrArg (fun x => T.app _ (x, w)) ?_) this
    exact (const_app_one (A := Δ[0]) t ((Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0))).symm
  have hTm : T ≫ q = J' ◁ (P.ι ≫ fst K' U) ≫ g := by
    rw [hTq, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  -- it extends along `K'` at the vertices of `J`
  let σ₁ : K' ⊗ (J ⊗ (U' : SSet.{u})) ⟶ J' ⊗ (P : SSet.{u}) :=
    lift (snd _ _ ≫ fst _ _ ≫ i) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
      Subcomplex.unionProd.ι₁ K U')
  let σ₂ : (K : SSet.{u}) ⊗ (J ⊗ U) ⟶ J' ⊗ (P : SSet.{u}) :=
    lift (snd _ _ ≫ fst _ _ ≫ i) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫
      Subcomplex.unionProd.ι₂ K U')
  let g₃ : K' ⊗ (J ⊗ U) ⟶ S := lift (snd _ _ ≫ fst _ _ ≫ i) (fst _ _) ≫ g
  have : Mono (J ◁ U'.ι) := ⟨fun a b h => CartesianMonoidalCategory.hom_ext _ _
    (by simpa using congrArg (· ≫ fst _ _) h)
    ((cancel_mono U'.ι).1 (by simpa using congrArg (· ≫ snd _ _) h))⟩
  have hbase₃ (w : (J ⊗ U : SSet.{u}) _⦋0⦌) :
      baseAt g₃ w = lift (SSet.const (i.app _ w.1)) (𝟙 K') ≫ g := by
    rw [baseAt, comp_lift_assoc, lift_snd_assoc, const_comp, lift_fst]
    rfl
  obtain ⟨V, hVq, hV, hV₂, hV₁⟩ := exists_coCartesianAlong_extension hq K.ι (J ◁ U'.ι) g₃
    (u := σ₂ ≫ T) (u₀ := σ₁ ≫ T)
    (fun w => by rw [hbase₃]; exact hr w.1)
    (by
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ T) rfl)
    (by
      rw [Category.assoc, hTq]
      rfl)
    (by
      rw [Category.assoc, hTq]
      rfl)
    (fun e w => by
      have h := (isCoCartesianEdge_tip_iff hq hq' g i t ht hi hs hT hTm
        ((Subcomplex.unionProd.ι₂ K U').app _
          ((e, U.σ 0 w.2) : ((K : SSet.{u}) ⊗ U : SSet.{u}) _⦋1⦌))).1
        (by
          rw [hTt']
          have := eC e w.2
          rw [← hp₂] at this
          exact this) w.1
      rw [← σ_naturality_apply] at h
      exact h)
    (fun e w => by
      have h := (isCoCartesianEdge_tip_iff hq hq' g i t ht hi hs hT hTm
        ((Subcomplex.unionProd.ι₁ K U').app _
          ((e, (U' : SSet.{u}).σ 0 w.2) : (K' ⊗ (U' : SSet.{u}) : SSet.{u}) _⦋1⦌))).1
        (by
          rw [hTt']
          have := eK e w.2
          rw [← hp₁] at this
          exact this) w.1
      rw [← σ_naturality_apply] at h
      exact h)
  -- the extension is Cartesian along `J`
  let ρ : J ⊗ (K' ⊗ U) ⟶ K' ⊗ (J ⊗ U) :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))
  have hVJ : IsCartesianAlong q (ρ ≫ V) := fun a w => by
    refine isCartesianEdge_exchange hq hq' K.ι hV ((a, U.σ 0 w.2) : (J ⊗ U : SSet.{u}) _⦋1⦌)
      (fun x => ?_) (fun k => ?_) (fun b => ?_) w.1
    · rw [hVq, hbase₃]
      exact hr x.1
    · have := hT (i.app _ a) ((Subcomplex.unionProd.ι₂ K U').app _ (k, w.2))
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app hV₂ (op ⦋1⦌))
        (((K : SSet.{u}).σ 0 k, (a, U.σ 0 w.2)) :
          ((K : SSet.{u}) ⊗ (J ⊗ U) : SSet.{u}) _⦋1⦌)
      refine (congrArg (SSet.IsCartesianEdge q) (Eq.trans ?_ e)).mpr this
      rfl
    · refine (congrArg (IsRightAdjointableSquare q) ?_).mpr (hs a b)
      have hw₁ : SSet.yonedaEquiv.symm ((a, U.σ 0 w.2) : (J ⊗ U : SSet.{u}) _⦋1⦌) ≫ fst J U =
          SSet.yonedaEquiv.symm a := by
        rw [Equiv.eq_symm_apply]
        exact yonedaEquiv_symm_comp_eq_app ((a, U.σ 0 w.2) : (J ⊗ U : SSet.{u}) _⦋1⦌) (fst J U)
      rw [hVq, comp_lift_assoc, lift_snd_assoc, lift_fst, Category.assoc, reassoc_of% hw₁]
      refine congrArg (· ≫ g) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  -- both extend along `J'`
  obtain ⟨G, hGq, hG, hGi, hGP⟩ := exists_cartesianAlong_extension hq' i P.ι g₂
    (fun w => by rw [hbase]; exact hi _) (u := ρ ≫ V) (u₀ := T)
    (((Subcomplex.unionProd.isPushout K U').map (tensorLeft J)).hom_ext
      (by
        have := congrArg (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ · :
          (K' ⊗ (J ⊗ (U' : SSet.{u})) ⟶ X) → (J ⊗ (K' ⊗ (U' : SSet.{u})) ⟶ X)) hV₁
        exact this)
      (by
        have := congrArg (lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ · :
          ((K : SSet.{u}) ⊗ (J ⊗ U) ⟶ X) → (J ⊗ ((K : SSet.{u}) ⊗ U) ⟶ X)) hV₂
        exact this))
    (by
      rw [Category.assoc, hVq]
      rfl) hTq hVJ hT
  have hGP' : P.ι ≫ lift (SSet.const t) (𝟙 _) ≫ G = p := by
    rw [comp_lift_const_assoc, hGP]
    have := congrArg (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ ·) hTt
    rw [lift_whiskerRight_assoc, const_comp, const_app_zero, lift_snd_assoc,
      Category.id_comp] at this
    exact this
  refine ⟨lift (SSet.const t) (𝟙 _) ≫ G, ?_, fun e x => ?_, ?_, ?_⟩
  · rw [Category.assoc, hGq, lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc,
      comp_const, Category.comp_id]
  · refine (congrArg (IsCoCartesianEdge q) (lift_const_comp_app_one t
      ((e, U.σ 0 x) : (K' ⊗ U : SSet.{u}) _⦋1⦌) G)).mpr ?_
    refine (isCoCartesianEdge_tip_iff hq hq' g i t ht hi hs hG hGq _).2 fun j => ?_
    have e' := ConcreteCategory.congr_hom (NatTrans.congr_app hGi (op ⦋1⦌))
      ((J.σ 0 j, (e, U.σ 0 x)) : (J ⊗ (K' ⊗ U) : SSet.{u}) _⦋1⦌)
    refine (congrArg (IsCoCartesianEdge q) (Eq.trans ?_ e')).mpr (hV e (j, x))
    exact congrArg (fun y => G.app _ (y, _)) (σ_naturality_apply i 0 j).symm
  · rw [← hp₂, ← hGP', Subcomplex.unionProd.ι₂_ι_assoc]
  · rw [← hp₁, ← hGP', Subcomplex.unionProd.ι₁_ι_assoc]

/-- **Exchange of sections.** If Cartesian sections along `J'` descend to `t` and to `J`, and
coCartesian sections along `K'` descend to `K` at the vertices of `J`, then they do so at `t`, as
soon as the squares given by an edge of `J` and one of `K'` are right adjointable. -/
theorem descends_of_exchange [Mono i] (r : K ⟶ K') [Mono r]
    (hr : ∀ j : J _⦋0⦌, Descends q (lift (SSet.const (i.app _ j)) (𝟙 K') ≫ g) r) :
    Descends q (lift (SSet.const t) (𝟙 K') ≫ g) r := by
  have e : Subcomplex.toRange r ≫ (Subcomplex.range r).ι = r := Subcomplex.toRange_ι r
  rw [← e]
  refine (descends_ι_of_exchange hq hq' g i t ht hi hs (Subcomplex.range r) fun j => ?_).comp
    (MarkedPair.descends_of_isIso hq.1 _)
  refine (MarkedPair.descends_of_isIso hq.1 (Subcomplex.toRange r)).of_comp_right ?_
  rw [e]
  exact hr j

end

end InfinityCat
