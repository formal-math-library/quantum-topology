import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.HomologyColimit
import Canon.Lemmas.InfinityCat.DerivedCategory.FilteredHomology.CoconeHomology

/-!
# A universal apex on a filtered strict diagram is its colimit

For a diagram of chain complexes on the nerve of a category that has cones on finite simplicial
subsets, the apex of a universal cocone maps quasi-isomorphically to the colimit of complexes,
when colimits of this shape are exact: morphisms out of the apex into an injective object are
cocones on cohomology, up to boundaries.

## Main results

* `InfinityCat.FilteredHomology.exists_quasiIso_of_isColimit`
-/

universe w v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet CochainComplex.HomComplex

noncomputable section

namespace InfinityCat.FilteredHomology

open EnrichedDGCategory DGNerve

variable {A : Type u} [Category.{v} A] [Abelian A]

section Cochains

variable {U U' V V' : ChainComplex A ℤ}

/-- Reindexing, as a functor. -/
abbrev reindexFunctor (A : Type u) [Category.{v} A] [Abelian A] :
    ChainComplex A ℤ ⥤ CochainComplex A ℤ :=
  (ChainComplex.cochainComplexEquivalence A).functor

/-- A morphism of degree `0` corresponding to a chain map between equal objects is that map. -/
theorem eq_ofHom_of_heq (hU : U = U') (hV : V = V') (g : U' ⟶ V')
    (x : (EnrichedDGCategory.hom (k := ℤ) U V).X ((0 : ℕ) : ℤ))
    (h : HEq x (((chainMapCycles A).map g).1)) :
    x = (Cochain.ofHom ((reindexFunctor A).map (eqToHom hU ≫ g ≫ eqToHom hV.symm)) :
      Cochain _ _ 0) := by
  subst hU hV
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact eq_of_heq h

/-- A chain map read out of an equal object. -/
theorem castDom_ofHom (hU : U = U') (g : U ⟶ V) :
    castDom (k := ℤ) hU (p := 0) (Cochain.ofHom ((reindexFunctor A).map g) : Cochain _ _ 0) =
      (Cochain.ofHom ((reindexFunctor A).map (eqToHom hU.symm ≫ g)) : Cochain _ _ 0) := by
  subst hU
  rw [eqToHom_refl, Category.id_comp]
  rfl

end Cochains

variable {J : Type (max u v)} [Category.{v} J] (F : J ⥤ ChainComplex A ℤ)

/-- The diagram in the differential graded nerve of a functor to chain complexes. -/
abbrev strictDiagram : nerve J ⟶ dgNerve ℤ (ChainComplex A ℤ) :=
  nerveMap (F ⋙ chainMapCycles A) ≫ nerveToDGNerve ℤ (ChainComplex A ℤ)

variable {F} {T : ChainComplex A ℤ} (c : TopCocone (strictDiagram F) T)

/-- The first vertex inside a cocone on a strict diagram. -/
theorem obj_zero_eq {a : ℕ} (κ : ComposableArrows J a) :
    (c.simplex (κ : (nerve J) _⦋a⦌)).obj 0 = F.obj (κ.obj 0) :=
  congrFun (congrArg Simplex.obj (c.map_castSucc (κ : (nerve J) _⦋a⦌))) 0

/-- The second vertex inside a cocone on a strict diagram. -/
theorem obj_one_eq {a : ℕ} (κ : ComposableArrows J (a + 1)) :
    (c.simplex (κ : (nerve J) _⦋a + 1⦌)).obj (midChain (a + 1) 0) = F.obj (κ.obj 1) :=
  (congrArg (c.simplex (κ : (nerve J) _⦋a + 1⦌)).obj (Fin.ext (by simp [midChain]) :
      midChain (a + 1) 0 = Fin.castSucc 1)).trans
    (congrFun (congrArg Simplex.obj (c.map_castSucc (κ : (nerve J) _⦋a + 1⦌))) 1)

/-- The first edge inside a cocone on a strict diagram is the chain map of the first arrow. -/
theorem firstEdge_eq {a : ℕ} (κ : ComposableArrows J (a + 1)) :
    c.firstEdge (κ : (nerve J) _⦋a + 1⦌) = (Cochain.ofHom ((reindexFunctor A).map
      (eqToHom (obj_zero_eq c κ) ≫ F.map (κ.map (homOfLE (Fin.zero_le 1))) ≫
        eqToHom (obj_one_eq c κ).symm)) : Cochain _ _ 0) := by
  refine eq_ofHom_of_heq (obj_zero_eq c κ) (obj_one_eq c κ) _ _ ?_
  have hc : IsChain (0 : Fin (a + 1 + 1)) 1 (Fin.elim0 : Fin 0 → Fin (a + 1 + 1)) :=
    ⟨Fin.zero_le _, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩
  refine (Simplex.rawValue_heq rfl rfl rfl
    (show midChain (a + 1) 0 = Fin.castSucc 1 from Fin.ext (by simp [midChain]))
    (c' := Fin.castSucc ∘ Fin.elim0) fun t => t.elim0).trans ?_
  refine (heq_of_eq (Simplex.rawValue_map (c.simplex (κ : (nerve J) _⦋a + 1⦌))
    Fin.castSuccOrderEmb.toOrderHom hc)).symm.trans ?_
  refine (Simplex.rawValue_heq (c.map_castSucc (κ : (nerve J) _⦋a + 1⦌)) rfl rfl rfl
    fun _ => rfl).trans ?_
  exact heq_of_eq (Simplex.rawValue_eq _ hc)

/-- The legs of a universal apex of a strict diagram and those of a cocone of complexes give a
cycle of degree `0`: the comparison map. -/
theorem exists_comparison (hc : c.IsUniversal Set.univ) (cc : Cocone F) :
    ∃ Ψ : (EnrichedDGCategory.hom (k := ℤ) T cc.pt).X 0,
      ((EnrichedDGCategory.hom (k := ℤ) T cc.pt).d 0 (-1)).hom Ψ = 0 ∧
      ∀ l : (nerve J) _⦋0⦌, comp (k := ℤ) 0 0 0 rfl Ψ (c.leg l) =
        (Cochain.ofHom ((reindexFunctor A).map (eqToHom (obj_zero_eq c l) ≫
          cc.ι.app ((l : ComposableArrows J 0).obj 0))) : Cochain _ _ 0) := by
  obtain ⟨Ψ₀, hΨ⟩ := hc.exists_comp_eq (V := cc.pt) trivial 0 (fun a κ =>
    match a, κ with
    | 0, κ => (Cochain.ofHom ((reindexFunctor A).map (eqToHom (obj_zero_eq c κ) ≫
        cc.ι.app ((κ : ComposableArrows J 0).obj 0))) : Cochain _ _ 0)
    | _ + 1, _ => 0) (fun a κ hκ => by
      cases a with
      | zero => simp at hκ
      | succ a => rfl)
  let Ψ : (EnrichedDGCategory.hom (k := ℤ) T cc.pt).X 0 := Ψ₀
  have h₀ : ∀ l : (nerve J) _⦋0⦌, comp (k := ℤ) 0 ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) rfl Ψ (c.leg l) =
      (Cochain.ofHom ((reindexFunctor A).map (eqToHom (obj_zero_eq c l) ≫
        cc.ι.app ((l : ComposableArrows J 0).obj 0))) : Cochain _ _ 0) := fun l => hΨ 0 l
  have hs : ∀ (a : ℕ) (l : (nerve J) _⦋a⦌) (n : ℤ) (hn : 0 + (a : ℤ) = n), 0 < a →
      comp (k := ℤ) 0 a n hn Ψ (c.leg l) = 0 := fun a l n hn ha => by
    obtain ⟨a, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    obtain rfl : n = ((0 + (a + 1) : ℕ) : ℤ) := by omega
    exact hΨ (a + 1) l
  refine ⟨Ψ, hc.eq_zero trivial (-1) _ fun a κ N hN => ?_, h₀⟩
  have hd : comp (k := ℤ) 0 N N (zero_add N) Ψ
      (((EnrichedDGCategory.hom (k := ℤ) ((c.simplex κ).obj 0) T).d (a : ℤ) N).hom (c.leg κ)) =
        0 := by
    obtain _ | _ | a := a
    · obtain rfl : N = -1 := by omega
      exact (congrArg _ (TopCocone.d_leg_zero κ)).trans (map_zero _)
    · obtain rfl : N = ((0 : ℕ) : ℤ) := by omega
      refine (TopCocone.VanishesBelow.comp_d_leg
        (fun b _ hb => absurd hb (Nat.not_lt_zero b)) κ _ (zero_add _)).trans ?_
      unfold TopCocone.cob
      rw [Fin.sum_univ_one]
      simp only [h₀]
      erw [castDom_ofHom, castDom_ofHom, firstEdge_eq]
      refine (smul_sub _ _ _).symm.trans (smul_eq_zero_of_right _ (sub_eq_zero.2 ?_))
      refine Eq.trans ?_ (Cochain.ofHom_comp _ _)
      rw [← Functor.map_comp]
      congr 2
      have hnat := cc.w (κ.map (homOfLE (Fin.zero_le (1 : Fin (1 + 1)))))
      have hι : ∀ (j j' : J) (_ : j = j') (e : F.obj j = F.obj j'),
          eqToHom e ≫ cc.ι.app j' = cc.ι.app j := fun j j' hj e => by
        subst hj
        simp
      have hcast : ∀ (j : J) (X : ChainComplex A ℤ) (p : X = F.obj j) (j' : J) (_ : j = j')
          (q : X = F.obj j'), eqToHom q ≫ cc.ι.app j' = eqToHom p ≫ cc.ι.app j :=
        fun j X p j' hj q => by subst hj; rfl
      simp only [Category.assoc, eqToHom_trans_assoc]
      refine (hcast _ _ (obj_zero_eq c κ) _ (congrArg κ.obj (Fin.ext rfl)) _).trans ?_
      refine (congrArg (eqToHom (obj_zero_eq c κ) ≫ ·) hnat.symm).trans ?_
      exact congrArg (fun z => eqToHom (obj_zero_eq c κ) ≫
        F.map (κ.map (homOfLE (Fin.zero_le 1))) ≫ z)
          (hι _ _ (congrArg κ.obj (Fin.ext rfl)) _).symm
    · obtain rfl : N = ((a + 1 : ℕ) : ℤ) := by omega
      refine (comp_d_valueAt (c.simplex κ) (c.last κ) (isChain_midChain (a + 1 + 1)) 0 _
        (zero_add _) Ψ).trans (Finset.sum_eq_zero fun t _ => ?_)
      refine smul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
      let f : Fin (a + 1 - t + 1) →o Fin (a + 1 + 1 + 1) :=
        ⟨fun s => ⟨(t : ℕ) + 1 + s, by omega⟩, fun _ _ e => Fin.mk_le_mk.2 (Nat.add_le_add_left e _)⟩
      have hdel : comp (k := ℤ) 0 ((a + 1 : ℕ) : ℤ) ((a + 1 : ℕ) : ℤ) (zero_add _) Ψ
          ((c.simplex κ).valueAt (a + 1) rfl (c.last κ) (midChain (a + 1 + 1) ∘ t.succAbove)) = 0 :=
        eq_of_heq ((comp_heq (c.obj_face_succ κ t).symm rfl rfl rfl rfl _ _ HEq.rfl
          (c.valueAt_heq_leg κ (SimplexCategory.δ t.succ).toOrderHom
            (congrArg Fin.castSucc (Fin.succ_succAbove_zero t)) fun s => Fin.ext (by
              show (t.succ.succAbove s.succ).val = (t.succAbove s).val + 1
              rw [Fin.succ_succAbove_succ]
              rfl))).trans
          ((heq_of_eq (hs _ _ _ (zero_add _) a.succ_pos)).trans
            (zero_heq (c.obj_face_succ κ t) rfl rfl)))
      refine hdel.trans ?_
      by_cases ht : (t : ℕ) < a + 1
      · have e : comp (k := ℤ) 0 ((a + 1 - t : ℕ) : ℤ) (0 + ((a + 1 - t : ℕ) : ℤ)) rfl Ψ
            ((c.simplex κ).valueAt (a + 1 - t) rfl (c.last κ)
              (upperPiece (midChain (a + 1 + 1)) t)) = 0 :=
          eq_of_heq ((comp_heq (c.obj_face κ f).symm rfl rfl rfl rfl _ rfl HEq.rfl
            (c.valueAt_heq_leg κ f (i := midChain (a + 1 + 1) t) (Fin.ext rfl)
              fun s => Fin.ext rfl)).trans
            ((heq_of_eq (hs _ _ _ rfl (by omega))).trans (zero_heq (c.obj_face κ f) rfl rfl)))
        exact ((congrArg (fun z => comp (k := ℤ) (0 + ((a + 1 - t : ℕ) : ℤ)) ((t : ℕ) : ℤ) _
          (by omega) z _) e).trans (LinearMap.congr_fun (map_zero _) _)).symm
      · refine ((congrArg _ (eq_of_heq ?_)).trans (LinearMap.map_zero _)).symm
        have hch : IsChain (0 : Fin (a + 1 + 1 + 1)) t.succ
            (fun s : Fin (t : ℕ) => (⟨(s : ℕ) + 1, by omega⟩ : Fin (a + 1 + 1 + 1))) :=
          ⟨Fin.zero_le _, fun _ _ h => Fin.mk_le_mk.2 (Nat.succ_le_succ h), fun _ => Fin.zero_le _,
            fun s => Fin.le_def.2 (show (s : ℕ) + 1 ≤ (t : ℕ) + 1 by omega)⟩
        refine (Simplex.rawValue_heq rfl rfl (i' := Fin.castSucc 0)
          (j' := t.succ.castSucc) rfl (Fin.ext rfl)
          (c' := Fin.castSucc ∘ fun s : Fin (t : ℕ) => ⟨(s : ℕ) + 1, by omega⟩)
          fun s => Fin.ext rfl).trans ?_
        refine (heq_of_eq (Simplex.rawValue_map (c.simplex κ) Fin.castSuccOrderEmb.toOrderHom
          hch)).symm.trans ?_
        refine (Simplex.rawValue_heq (c.map_castSucc κ) rfl rfl rfl fun _ => rfl).trans ?_
        refine (heq_of_eq (Simplex.rawValue_eq _ hch)).trans ?_
        have hpos : ∀ (m : ℕ), 0 < m → ∀ (G : ComposableArrows (ZeroCycles ℤ (ChainComplex A ℤ))
            (a + 1 + 1)) (i j : Fin (a + 1 + 1 + 1)) (e : Fin m → Fin (a + 1 + 1 + 1))
            (he : IsChain i j e), ((nerveToDGNerve ℤ (ChainComplex A ℤ)).app (op ⦋a + 1 + 1⦌)
              G).f m i j e he = 0 := by
          rintro (_ | m) hm G i j e he
          · omega
          · rfl
        refine (heq_of_eq (hpos _ (by omega) _ _ _ _ hch)).trans (zero_heq ?_ ?_ rfl)
        · exact (congrFun (congrArg Simplex.obj (c.map_castSucc κ)) 0).symm
        · exact (congrFun (congrArg Simplex.obj (c.map_castSucc κ)) t.succ).symm.trans
            (congrArg (c.simplex κ).obj (Fin.ext rfl))
  have hl := leibniz (k := ℤ) 0 a a (-1) N N (zero_add _) (by norm_num) (by omega) (by omega) Ψ
    (c.leg κ)
  rw [hd] at hl
  refine (hl.trans ((congrArg (_ + ·) (smul_zero _)).trans (add_zero _))).symm.trans ?_
  obtain _ | a := a
  · obtain rfl : N = -1 := by omega
    exact (congrArg _ (h₀ κ)).trans (δ_ofHom _)
  · rw [hs _ _ _ (zero_add _) a.succ_pos, map_zero]

/-- A leg at a vertex as a map of complexes. -/
theorem exists_legMap (l : (nerve J) _⦋0⦌) :
    ∃ lam : reindexUp A ((c.simplex l).obj 0) ⟶ reindexUp A T,
      (Cochain.ofHom lam : Cochain _ _ 0) = c.leg l :=
  ⟨Cocycle.homOf (Cocycle.mk (c.leg l : Cochain _ _ 0) 1 (zero_add 1) (TopCocone.d_leg_zero (c := c) l)),
    Cocycle.cochain_ofHom_homOf_eq_coe _⟩

variable [Limits.HasColimitsOfShape J A] [HasExactColimitsOfShape J A]
  [∀ X, Limits.HasColimitsOfShape (Discrete ((nerve J).obj X)) A]
  [∀ n, Limits.HasColimitsOfShape (Discrete ((nerve J).nonDegenerate n)) A]
  [IsGrothendieckAbelian.{w} A] [∀ n, Small.{w} ((nerve J) _⦋n⦌)]

/-- **A universal apex on a strict diagram with finite cones maps quasi-isomorphically to the
colimit of complexes**, colimits of that shape being exact. -/
theorem exists_quasiIso_of_isColimit (hK : HasFiniteCones (nerve J)) (hc : c.IsUniversal Set.univ)
    {cc : Cocone F} (hcc : IsColimit cc) : ∃ φ : T ⟶ cc.pt, QuasiIso φ := by
  obtain ⟨Ψ, hΨd, hΨ⟩ := exists_comparison c hc cc
  choose lam hlam using exists_legMap c
  let ψ := Cocycle.homOf (Cocycle.mk (Ψ : Cochain (reindexUp A T) (reindexUp A cc.pt) 0) 1
    (zero_add 1) hΨd)
  refine ⟨(reindexFunctor A).preimage ψ, ?_⟩
  rw [← quasiIso_cochainComplexEquivalence_functor_map_iff]
  erw [Functor.map_preimage]
  have hlamψ : ∀ l : (nerve J) _⦋0⦌, lam l ≫ ψ = (reindexFunctor A).map
      (eqToHom (obj_zero_eq c l) ≫ cc.ι.app ((l : ComposableArrows J 0).obj 0)) := fun l => by
    refine Cochain.ofHom_injective ?_
    rw [Cochain.ofHom_comp, Cocycle.cochain_ofHom_homOf_eq_coe, hlam]
    exact hΨ l
  refine (quasiIso_iff ψ).2 fun j => (quasiIsoAt_iff_isIso_homologyMap ψ j).2 ?_
  let G := reindexFunctor A ⋙ HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) j
  have hG : IsColimit (G.mapCocone cc) := isColimitOfPreserves G hcc
  let v₀ : J → (nerve J) _⦋0⦌ := fun b => ComposableArrows.mk₀ b
  let α := HomologicalComplex.homologyMap ψ j
  have hι : ∀ l : (nerve J) _⦋0⦌, HomologicalComplex.homologyMap (lam l) j ≫ α =
      eqToHom (congrArg G.obj (obj_zero_eq c l)) ≫
        G.map (cc.ι.app ((l : ComposableArrows J 0).obj 0)) := fun l => by
    rw [← HomologicalComplex.homologyMap_comp, hlamψ l]
    exact (G.map_comp _ _).trans (congrArg₂ (· ≫ ·) (eqToHom_map G _) rfl)
  have hinv : ∀ {X Y Z : A} (p : X = Y) (f : X ⟶ Z) (f' : Y ⟶ Z), f = eqToHom p ≫ f' →
      f' = eqToHom p.symm ≫ f := fun p f f' h => by subst p; simpa using h.symm
  have : Epi α := ⟨fun {E'} g h e => hG.hom_ext fun b => by
    have hb := hinv _ _ _ (hι (v₀ b))
    have hcancel : ∀ {X Y : A} (p : X ⟶ Y) (q : Y ⟶ _) , ((p ≫ q ≫ α) ≫ g) = (p ≫ q ≫ α) ≫ h :=
      fun p q => by simp only [Category.assoc, e]
    exact (congrArg (· ≫ g) hb).trans ((hcancel _ _).trans (congrArg (· ≫ h) hb.symm))⟩
  suffices Mono α from isIso_of_mono_of_epi α
  let E := Injective.under ((reindexUp A T).homology j)
  let V := (HomologicalComplex.single A (ComplexShape.down ℤ) (-j)).obj E
  let e : (reindexUp A V).X j ≅ E :=
    HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) (-j) E
  have hW : ∀ l, l ≠ j → IsZero ((reindexUp A V).X l) := fun l hl =>
    HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ) _ _ _
      (fun h => hl (neg_injective h))
  have : Injective ((reindexUp A V).X j) := Injective.of_iso e.symm inferInstance
  let g : (reindexUp A T).homology j ⟶ (reindexUp A V).X j := Injective.ι _ ≫ e.inv
  obtain ⟨z, hz, hzcl⟩ := exists_cocycle_isClass hW (X := reindexUp A T) (p := 0) (add_zero j)
    g (m := 1) (zero_add 1)
  have hclass : ∀ {w : Cochain (reindexUp A T) (reindexUp A V) 0}
      {d : (reindexUp A T).homology j ⟶ (reindexUp A V).X j}, IsClass w (add_zero j) d →
      ∀ l : (nerve J) _⦋0⦌, IsClass (p := -((0 : ℕ) : ℤ))
        (comp (k := ℤ) (C := ChainComplex A ℤ) 0 ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) rfl w (c.leg l))
        (add_zero j) (HomologicalComplex.homologyMap (lam l) j ≫ d) := fun h l => by
    rw [← hlam l]
    exact h.comp_left (lam l)
  let cl : ∀ l : (nerve J) _⦋0⦌,
      (reindexUp A ((c.simplex l).obj 0)).homology j ⟶ (reindexUp A V).X j :=
    fun l => HomologicalComplex.homologyMap (lam l) j ≫ g
  let leg : ∀ b : J, G.obj (F.obj b) ⟶ (reindexUp A V).X j := fun b =>
    eqToHom (congrArg G.obj (obj_zero_eq c (v₀ b))).symm ≫
      cl (v₀ b)
  have hcl : ∀ l : (nerve J) _⦋0⦌, cl l =
      eqToHom (congrArg G.obj (obj_zero_eq c l)) ≫ leg ((l : ComposableArrows J 0).obj 0) := by
    intro l
    obtain ⟨b, rfl⟩ : ∃ b, l = v₀ b :=
      ⟨(l : ComposableArrows J 0).obj 0, ComposableArrows.ext₀ rfl⟩
    show cl (v₀ b) = eqToHom _ ≫ leg b
    exact ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)).symm
  have hfin : ∀ {P Q R S : ChainComplex A ℤ} (p : P = Q) (m : Q ⟶ R) (q : R = S) {U W : A}
      (r : G.obj S = U) (r' : U = G.obj R) (s : G.obj P = W) (s' : W = G.obj Q) {E' : A}
      (x : G.obj R ⟶ E') (y : G.obj Q ⟶ E'),
      (G.map (eqToHom p ≫ m ≫ eqToHom q) ≫ eqToHom r) ≫ eqToHom r' ≫ x =
        eqToHom s ≫ eqToHom s' ≫ y → G.map m ≫ x = y := by
    intro P Q R S p m q U W r r' s s' E' x y h
    subst p q r s
    simpa using h
  have hnat : ∀ {a b : J} (f : a ⟶ b), G.map (F.map f) ≫ leg b = leg a := fun {a b} f => by
    let κ : (nerve J) _⦋0 + 1⦌ := ComposableArrows.mk₁ f
    have h₀ : comp (k := ℤ) 0 ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) rfl z
        (((EnrichedDGCategory.hom (k := ℤ) ((c.simplex κ).obj 0) T).d ((0 + 1 : ℕ) : ℤ)
          ((0 : ℕ) : ℤ)).hom (c.leg κ)) =
        c.cob (fun l => comp (k := ℤ) 0 ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) rfl z (c.leg l)) κ :=
      TopCocone.VanishesBelow.comp_d_leg (fun b _ hb => absurd hb (Nat.not_lt_zero b)) κ _ rfl
    rw [← TopCocone.d_comp_leg (c := c) (ψ := z) hz κ ((0 : ℕ) : ℤ) (by norm_num)] at h₀
    have h₁ := isClass_cob (i := j) (p := ((0 : ℕ) : ℤ)) (add_zero j) _ cl (hclass hzcl) κ
    rw [← h₀] at h₁
    have h₂ := (smul_eq_zero_iff_eq _).1 (h₁.unique (isClass_δ hW (by norm_num) _ _))
    rw [Fin.sum_univ_two] at h₂
    obtain ⟨φ, hφ, hφm⟩ := homologySystem_map_zero c (i := j) κ
    obtain rfl := Cochain.ofHom_injective (hφ.trans (firstEdge_eq c κ))
    erw [hφm, homologySystem_map_succ c κ 0] at h₂
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Int.negOnePow_zero,
      Int.negOnePow_one, one_smul, Units.neg_smul, ← sub_eq_add_neg] at h₂
    have h₃ := sub_eq_zero.1 h₂
    rw [hcl ((nerve J).δ 0 κ), hcl ((nerve J).δ 1 κ)] at h₃
    replace h₃ : (G.map (eqToHom (obj_zero_eq c κ) ≫ F.map f ≫
        eqToHom (obj_one_eq c κ).symm) ≫ eqToHom (congrArg G.obj (c.obj_face_zero κ).symm)) ≫
          eqToHom (congrArg G.obj (obj_zero_eq c ((nerve J).δ 0 κ))) ≫ leg b =
        eqToHom (congrArg G.obj (c.obj_face_succ κ 0).symm) ≫
          eqToHom (congrArg G.obj (obj_zero_eq c ((nerve J).δ 1 κ))) ≫ leg a := h₃
    exact hfin _ _ _ _ _ _ _ _ _ h₃
  let h := hG.desc ⟨(reindexUp A V).X j, ⟨leg, fun a b f => by
    rw [Functor.const_obj_map]
    exact (hnat f).trans (Category.comp_id _).symm⟩⟩
  have hh : ∀ b, G.map (cc.ι.app b) ≫ h = leg b := fun b => hG.fac _ b
  have hg : g = α ≫ h := by
    obtain ⟨z', hz', hzcl'⟩ := exists_cocycle_isClass hW (X := reindexUp A T) (p := 0)
      (add_zero j) (g - α ≫ h) (m := 1) (zero_add 1)
    obtain ⟨η, hη⟩ := hc.exists_eq_d trivial (ψ := z') hz' (isExactColumn hK hW) fun l => by
      refine exists_eq_δ_of_isClass_zero hW (add_zero j) ?_ (n := -1) (by norm_num)
      refine (congrArg (IsClass _ _) ?_).mp (hclass hzcl' l)
      refine (Preadditive.comp_sub _ _ _).trans (sub_eq_zero.2 ((hcl l).trans ?_))
      refine (congrArg (eqToHom _ ≫ ·) (hh _).symm).trans ?_
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ h) (hι l).symm).trans (Category.assoc _ _ _))
    exact sub_eq_zero.1 (hzcl'.unique ((congrArg (fun w : Cochain (reindexUp A T) (reindexUp A V)
      0 => IsClass w (add_zero j) 0) hη).mp (isClass_δ hW (neg_add_cancel 1) η (add_zero j))))
  have : Mono g := mono_comp _ _
  exact mono_of_mono_fac hg.symm

end InfinityCat.FilteredHomology

end
