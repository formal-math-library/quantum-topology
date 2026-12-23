import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SectionClasses

/-!
# Reading descended maps of sheaves at points

Maps of sheaves act on the classes of values at a point through their classes of homotopy, and
pullbacks are read at image points.  So when a map of sheaves, pulled back, is a map descended
along two further squares, composed with isomorphisms, its classes at a point followed by a
transport are the classes of the descended map followed by the transport below, up to one map of
classes at the end of the transport and injective maps at the start.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3, 2.2.

## Main results

* `LanglandsTheory.unaryClass_valueEdgeAt_congr`: classes depend on the class of homotopy;
* `LanglandsTheory.exists_imageTransport`: transports from pullbacks to image points;
* `LanglandsTheory.exists_edges_of_map_eq`: an equation of classes of maps, in edges;
* `LanglandsTheory.exists_classes_of_descended`: **descended maps at points**.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Koszul DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory

section Degenerate

variable {k : Type u} [CommRing k]

/-- The class map of a degenerate edge does nothing. -/
theorem unaryClass_edgeId (a : (moduleFamily k) _⦋0⦌) {c : Fin (vertexTuple a).index.card}
    (hc : fibre (levelEdgeMap (SSet.Edge.id a)).indexHom c = {c}) {n : ℤ}
    (ξ : ((vertexTuple a).obj c).homology n) :
    unaryClass (levelEdgeMap (SSet.Edge.id a)) c hc n ξ = ξ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  rw [unaryClass_mk_positionHom]
  exact congrArg QuotientAddGroup.mk (Subtype.ext
    ((ModuleTuple.unaryPart_congr _ rfl hc (levelEdgeMap_id a) rfl (ModuleTuple.fibre_id c)
      x.1).trans (ModuleTuple.unaryPart_id _ rfl _ x.1)))

/-- A degenerate edge has each position under itself only. -/
theorem eq_of_fibre_edgeId {a : (moduleFamily k) _⦋0⦌} {c d : Fin (vertexTuple a).index.card}
    (h : fibre (levelEdgeMap (SSet.Edge.id a)).indexHom d = {c}) : c = d := by
  rw [levelEdgeMap_id] at h
  exact Finset.singleton_inj.1 (h.symm.trans (ModuleTuple.fibre_id d))

/-- Two edges that are one, between vertices that are the same, agree on classes. -/
theorem unaryClass_comp_congr {A A' A'' B B' : (moduleFamily k) _⦋0⦌} (I : SSet.Edge A A')
    (I' : SSet.Edge A A'') (T : SSet.Edge A' B') (T' : SSet.Edge A'' B) (J : SSet.Edge B B')
    (hI : I.edge = (moduleFamily k).σ 0 A) (hI' : I'.edge = (moduleFamily k).σ 0 A)
    (hJ : J.edge = (moduleFamily k).σ 0 B) (hT : T.edge = T'.edge)
    {a : Fin (vertexTuple A).index.card} {a' : Fin (vertexTuple A').index.card}
    {a'' : Fin (vertexTuple A'').index.card} {b : Fin (vertexTuple B).index.card}
    {b' : Fin (vertexTuple B').index.card} (hIa : fibre (levelEdgeMap I).indexHom a' = {a})
    (hIa' : fibre (levelEdgeMap I').indexHom a'' = {a})
    (hTb : fibre (levelEdgeMap T).indexHom b' = {a'})
    (hTb' : fibre (levelEdgeMap T').indexHom b = {a''})
    (hJb : fibre (levelEdgeMap J).indexHom b' = {b}) {n : ℤ}
    (ξ : ((vertexTuple A).obj a).homology n) :
    unaryClass (levelEdgeMap T) b' hTb n (unaryClass (levelEdgeMap I) a' hIa n ξ) =
      unaryClass (levelEdgeMap J) b' hJb n (unaryClass (levelEdgeMap T') b hTb' n
        (unaryClass (levelEdgeMap I') a'' hIa' n ξ)) := by
  obtain rfl : A = A'' := ((congrArg _ hI').trans
    (SSet.δ_comp_σ_self_apply (S := moduleFamily k) (i := (0 : Fin 1)) A)).symm.trans I'.tgt_eq
  obtain rfl : A = A' := T'.src_eq.symm.trans ((congrArg _ hT.symm).trans T.src_eq)
  obtain rfl : B = B' := T'.tgt_eq.symm.trans ((congrArg _ hT.symm).trans T.tgt_eq)
  obtain rfl : T = T' := SSet.Edge.ext hT
  obtain rfl : I = SSet.Edge.id A := SSet.Edge.ext hI
  obtain rfl : I' = SSet.Edge.id A := SSet.Edge.ext hI'
  obtain rfl : J = SSet.Edge.id B := SSet.Edge.ext hJ
  obtain rfl := eq_of_fibre_edgeId hIa
  obtain rfl := eq_of_fibre_edgeId hIa'
  obtain rfl := eq_of_fibre_edgeId hJb
  rw [unaryClass_edgeId, unaryClass_edgeId]

end Degenerate

section Maps

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {U Y : Prestack k} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  (hy : (dgPoints.algebra Y).app _ y = algebraVertex R)

/-- The value of a degenerate map of sheaves is degenerate. -/
theorem valueEdgeAt_edge_of_degenerate {v w : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge v w)
    (he : e.edge = (QCoh Y : SSet.{u + 1}).σ 0 v) :
    (valueEdgeAt hy e).edge = (moduleFamily k).σ 0 (valueVertexAt hy v) := by
  obtain rfl : v = w := ((congrArg _ he).trans
    (SSet.δ_comp_σ_self_apply (S := (QCoh Y : SSet.{u + 1})) (i := (0 : Fin 1)) v)).symm.trans
      e.tgt_eq
  obtain rfl : e = SSet.Edge.id v := SSet.Edge.ext he
  exact SSet.σ_naturality_apply (Prestack.pointValue hy ≫ moduleCategoryIncl R) 0 v

/-- **Classes depend on the class of homotopy of a map of sheaves.** -/
theorem unaryClass_valueEdgeAt_congr {v w : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (e e' : SSet.Edge v w)
    (h : SSet.Truncated.HomotopyCategory.homMk e.toTruncated =
      SSet.Truncated.HomotopyCategory.homMk e'.toTruncated)
    {i : Fin (vertexTuple (valueVertexAt hy v)).index.card}
    {l : Fin (vertexTuple (valueVertexAt hy w)).index.card}
    (he : fibre (levelEdgeMap (valueEdgeAt hy e)).indexHom l = {i})
    (he' : fibre (levelEdgeMap (valueEdgeAt hy e')).indexHom l = {i}) {m : ℤ}
    (ξ : ((vertexTuple (valueVertexAt hy v)).obj i).homology m) :
    unaryClass (levelEdgeMap (valueEdgeAt hy e)) l he m ξ =
      unaryClass (levelEdgeMap (valueEdgeAt hy e')) l he' m ξ := by
  have hid : valueEdgeAt hy (SSet.Edge.id v) = SSet.Edge.id (valueVertexAt hy v) :=
    SSet.Edge.ext (valueEdgeAt_edge_of_degenerate hy _ rfl)
  have hi : fibre (levelEdgeMap (valueEdgeAt hy (SSet.Edge.id v))).indexHom i = {i} := by
    rw [hid, levelEdgeMap_id]
    exact ModuleTuple.fibre_id i
  have key : ∀ (f : SSet.Edge (valueVertexAt hy v) (valueVertexAt hy v))
      (hf : fibre (levelEdgeMap f).indexHom i = {i}), f = SSet.Edge.id _ →
        unaryClass (levelEdgeMap f) i hf m ξ = ξ := by
    rintro f hf rfl
    exact unaryClass_edgeId _ hf ξ
  have hc := unaryClass_valueEdgeAt_comp hy (SSet.Edge.id v) e e'
    ((congrArg (· ≫ _) (SSet.Truncated.HomotopyCategory.homMk_id _)).trans
      ((Category.id_comp _).trans h)) hi he he' ξ
  rwa [key _ hi hid] at hc

/-- The maps of sheaves act on classes at a point, functorially. -/
theorem exists_sheafClassMaps (m : ℤ) :
    ∃ K : ∀ {a b : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
        (_ : (SSet.hoObj a : SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) ⟶ SSet.hoObj b)
        (i : Fin (vertexTuple (valueVertexAt hy a)).index.card)
        (l : Fin (vertexTuple (valueVertexAt hy b)).index.card),
        ((vertexTuple (valueVertexAt hy a)).obj i).homology m →+
          ((vertexTuple (valueVertexAt hy b)).obj l).homology m,
      (∀ {a b c : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
        (f : (SSet.hoObj a : SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) ⟶ SSet.hoObj b)
        (g : (SSet.hoObj b : SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) ⟶ SSet.hoObj c) i j l ξ,
        K (f ≫ g) i l ξ = K g j l (K f i j ξ)) ∧
      (∀ {a b : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
        (f : (SSet.hoObj a : SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) ≅ SSet.hoObj b) i l,
        Function.Bijective (K f.hom i l)) ∧
      (∀ {a : (QCoh Y : SSet.{u + 1}) _⦋0⦌} i ξ,
        K (𝟙 (SSet.hoObj a : SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))) i i ξ = ξ) ∧
      ∀ {a b : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge a b) i l
          (hi : fibre (levelEdgeMap (valueEdgeAt hy e)).indexHom l = {i}) ξ,
          K (SSet.Truncated.HomotopyCategory.homMk e.toTruncated) i l ξ =
            unaryClass (levelEdgeMap (valueEdgeAt hy e)) l hi m ξ := by
  have := (isStableCategory_qcoh Y).quasicategory
  have hex : ∀ {a b : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
      (f : (SSet.hoObj a : SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) ⟶ SSet.hoObj b),
      ∃ e : SSet.Edge a b, SSet.Truncated.HomotopyCategory.homMk e.toTruncated = f :=
    fun f => InfinityCat.TwoCells.exists_homMk_eq f
  choose E hE using @hex
  have hone : ∀ {a : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge a a)
      (_ : SSet.Truncated.HomotopyCategory.homMk e.toTruncated = 𝟙 _) i hi ξ,
      unaryClass (levelEdgeMap (valueEdgeAt hy e)) i hi m ξ = ξ := by
    intro a e he i hi ξ
    have hid : valueEdgeAt hy (SSet.Edge.id a) = SSet.Edge.id _ :=
      SSet.Edge.ext (valueEdgeAt_edge_of_degenerate hy _ rfl)
    have hf : ∀ (f : SSet.Edge (valueVertexAt hy a) (valueVertexAt hy a))
        (hf : fibre (levelEdgeMap f).indexHom i = {i}), f = SSet.Edge.id _ →
          unaryClass (levelEdgeMap f) i hf m ξ = ξ := by
      rintro f hf rfl
      exact unaryClass_edgeId _ hf ξ
    exact (unaryClass_valueEdgeAt_congr hy e (SSet.Edge.id a)
      (he.trans (SSet.Truncated.HomotopyCategory.homMk_id _).symm) hi
      (fibre_valueEdgeAt hy _ i i) ξ).trans (hf _ _ hid)
  refine ⟨fun f i l => unaryClass (levelEdgeMap (valueEdgeAt hy (E f))) l
    (fibre_valueEdgeAt hy (E f) i l) m, ?_, ?_, fun {a} i ξ => hone _ (hE _) i _ ξ, ?_⟩
  · intro a b c f g i j l ξ
    exact (unaryClass_valueEdgeAt_comp hy (E f) (E g) (E (f ≫ g))
      ((congrArg₂ (· ≫ ·) (hE f) (hE g)).trans (hE (f ≫ g)).symm) (fibre_valueEdgeAt hy _ i j)
      (fibre_valueEdgeAt hy _ j l) _ ξ).symm
  · intro a b f i l
    have key : ∀ {a b : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
        (f : (SSet.hoObj a : SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) ≅ SSet.hoObj b) i l ξ,
        unaryClass (levelEdgeMap (valueEdgeAt hy (E f.inv))) i
            (fibre_valueEdgeAt hy (E f.inv) l i) m
          (unaryClass (levelEdgeMap (valueEdgeAt hy (E f.hom))) l
            (fibre_valueEdgeAt hy (E f.hom) i l) m ξ) = ξ := by
      intro a b f i l ξ
      exact (unaryClass_valueEdgeAt_comp hy (E f.hom) (E f.inv) (SSet.Edge.id a)
        ((congrArg₂ (· ≫ ·) (hE _) (hE _)).trans
          (f.hom_inv_id.trans (SSet.Truncated.HomotopyCategory.homMk_id _).symm))
        _ _ (fibre_valueEdgeAt hy _ i i) ξ).trans
          (hone _ (SSet.Truncated.HomotopyCategory.homMk_id _) i _ ξ)
    exact ⟨fun x x' hx => (key f i l x).symm.trans
        ((congrArg (unaryClass (levelEdgeMap (valueEdgeAt hy (E f.inv))) i _ m) hx).trans
          (key f i l x')),
      fun x => ⟨_, key f.symm l i x⟩⟩
  · intro a b e i l hi ξ
    exact unaryClass_valueEdgeAt_congr hy _ e (hE _) _ hi ξ

/-- **Transports from pullbacks to image points**: along an edge out of the image of a point, the
values of pullbacks go to those at its end, naturally and, over one algebra, bijectively. -/
theorem exists_imageTransport (s : Y ⟶ U) {x : (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    (hx : (dgPoints.algebra U).app _ x = algebraVertex R)
    (c : SSet.Edge ((dgPointsMap s).app _ y) x)
    (hc : (dgPoints.algebra U).app _ c.edge = (DGAlgebra k).σ 0 (algebraVertex R)) :
    ∃ L : ∀ w : (QCoh U : SSet.{u + 1}) _⦋0⦌,
        SSet.Edge (valueVertexAt hy ((underlyingPullback s).app _ w)) (valueVertexAt hx w),
      (∀ w, (L w).edge = (qcohFamily U).app _ (c.edge, (QCoh U : SSet.{u + 1}).σ 0 w)) ∧
      (∀ w i l (hi : fibre (levelEdgeMap (L w)).indexHom l = {i}) (m : ℤ),
        Function.Bijective (unaryClass (levelEdgeMap (L w)) l hi m)) ∧
      ∀ {v w : (QCoh U : SSet.{u + 1}) _⦋0⦌} (η : SSet.Edge v w) {i j j' l}
        (h₁ : fibre (levelEdgeMap (valueEdgeAt hy (η.map (underlyingPullback s)))).indexHom j = {i})
        (h₂ : fibre (levelEdgeMap (L w)).indexHom l = {j})
        (h₃ : fibre (levelEdgeMap (L v)).indexHom j' = {i})
        (h₄ : fibre (levelEdgeMap (valueEdgeAt hx η)).indexHom l = {j'}) {m : ℤ}
        (ξ : ((vertexTuple (valueVertexAt hy ((underlyingPullback s).app _ v))).obj i).homology m),
        unaryClass (levelEdgeMap (L w)) l h₂ m
            (unaryClass (levelEdgeMap (valueEdgeAt hy (η.map (underlyingPullback s)))) j h₁ m ξ) =
          unaryClass (levelEdgeMap (valueEdgeAt hx η)) l h₄ m
            (unaryClass (levelEdgeMap (L v)) j' h₃ m ξ) := by
  let P : SSet.{u + 1} := dgPoints U
  let Q : SSet.{u + 1} := QCoh U
  have hq : (dgPoints.algebra U).app _ ((dgPointsMap s).app _ y) = algebraVertex R :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra s) (op ⦋0⦌)) y).trans hy
  have hL : ∀ w : Q _⦋0⦌, ∃ L : SSet.Edge (valueVertexAt hy ((underlyingPullback s).app _ w))
      (valueVertexAt hx w), L.edge = (qcohFamily U).app _ (c.edge, Q.σ 0 w) := by
    intro w
    refine ⟨SSet.Edge.mk ((qcohFamily U).app _ (c.edge, Q.σ 0 w)) ?_ ?_, rfl⟩
    · refine ((SSet.δ_naturality_apply (qcohFamily U) 1 _).symm.trans ?_).trans
        (valueVertexAt_pullback hy s w).symm
      exact congrArg _ (Prod.ext c.src_eq
        (SSet.δ_comp_σ_succ_apply (S := Q) (i := (0 : Fin 1)) w))
    · have h : ((dgPoints U : SSet.{u + 1}) ⊗ (QCoh U : SSet.{u + 1})).δ 0 (c.edge, Q.σ 0 w) =
          ((dgPoints U : SSet.{u + 1}) ⊗ (QCoh U : SSet.{u + 1})).δ 0
            (P.σ 0 x, (SSet.Edge.id w).edge) :=
        Prod.ext (c.tgt_eq.trans (SSet.δ_comp_σ_self_apply (S := P) (i := (0 : Fin 1)) x).symm) rfl
      exact ((SSet.δ_naturality_apply (qcohFamily U) 0 _).symm.trans (congrArg _ h)).trans
        ((SSet.δ_naturality_apply (qcohFamily U) 0 _).trans
          ((congrArg _ (valueEdgeAt_edge hx (SSet.Edge.id w)).symm).trans
            (valueEdgeAt hx (SSet.Edge.id w)).tgt_eq))
  choose L hL using hL
  refine ⟨L, hL, fun w i l hi m => bijective_unaryClass_of_transport c hc w (L w) (hL w) hi m,
    fun {v w} η => ?_⟩
  intro i j j' l h₁ h₂ h₃ h₄ m ξ
  exact unaryClass_valueSquare c η _ (L w) (L v) (valueEdgeAt hx η)
    ((valueEdgeAt_pullback hy s rfl hq η).trans (valueEdgeAt_edge hq η)) (hL w) (hL v)
    (valueEdgeAt_edge hx η) h₁ h₂ h₃ h₄ ξ

/-- The family of modules of a pulled back sheaf, on edges. -/
theorem qcohFamily_underlyingPullback (s : Y ⟶ U) (c : (dgPoints Y : SSet.{u + 1}) _⦋1⦌)
    (w : (QCoh U : SSet.{u + 1}) _⦋0⦌) :
    (qcohFamily Y).app _ (c, (QCoh Y : SSet.{u + 1}).σ 0 ((underlyingPullback s).app _ w)) =
      (qcohFamily U).app _ ((dgPointsMap s).app _ c, (QCoh U : SSet.{u + 1}).σ 0 w) := by
  rw [← SSet.σ_naturality_apply (underlyingPullback s) 0 w]
  exact congrArg (fun g => g.app (op ⦋1⦌) (c, (QCoh U : SSet.{u + 1}).σ 0 w))
    (whiskerLeft_underlyingPullback s)

/-- Edges over degenerate edges give degenerate edges of values. -/
theorem qcohFamily_degenerate (q : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (w : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    (qcohFamily Y).app _ ((dgPoints Y : SSet.{u + 1}).σ 0 q, (QCoh Y : SSet.{u + 1}).σ 0 w) =
      (moduleFamily k).σ 0 ((qcohFamily Y).app _ (q, w)) :=
  SSet.σ_naturality_apply (qcohFamily Y) 0 (q, w)

/-- Three maps of sheaves that compose to three others do so on classes at a point. -/
theorem unaryClass_valueEdgeAt_comp₃ {a b c x b' c' : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (e₁ : SSet.Edge a b) (e₂ : SSet.Edge b c) (e₃ : SSet.Edge c x) (g₁ : SSet.Edge a b')
    (g₂ : SSet.Edge b' c') (g₃ : SSet.Edge c' x)
    (h : SSet.Truncated.HomotopyCategory.homMk e₁.toTruncated ≫
        SSet.Truncated.HomotopyCategory.homMk e₂.toTruncated ≫
          SSet.Truncated.HomotopyCategory.homMk e₃.toTruncated =
      SSet.Truncated.HomotopyCategory.homMk g₁.toTruncated ≫
        SSet.Truncated.HomotopyCategory.homMk g₂.toTruncated ≫
          SSet.Truncated.HomotopyCategory.homMk g₃.toTruncated)
    {i j o l j' o'} (h₁ : fibre (levelEdgeMap (valueEdgeAt hy e₁)).indexHom j = {i})
    (h₂ : fibre (levelEdgeMap (valueEdgeAt hy e₂)).indexHom o = {j})
    (h₃ : fibre (levelEdgeMap (valueEdgeAt hy e₃)).indexHom l = {o})
    (h₁' : fibre (levelEdgeMap (valueEdgeAt hy g₁)).indexHom j' = {i})
    (h₂' : fibre (levelEdgeMap (valueEdgeAt hy g₂)).indexHom o' = {j'})
    (h₃' : fibre (levelEdgeMap (valueEdgeAt hy g₃)).indexHom l = {o'}) {m : ℤ}
    (ξ : ((vertexTuple (valueVertexAt hy a)).obj i).homology m) :
    unaryClass (levelEdgeMap (valueEdgeAt hy e₃)) l h₃ m
        (unaryClass (levelEdgeMap (valueEdgeAt hy e₂)) o h₂ m
          (unaryClass (levelEdgeMap (valueEdgeAt hy e₁)) j h₁ m ξ)) =
      unaryClass (levelEdgeMap (valueEdgeAt hy g₃)) l h₃' m
        (unaryClass (levelEdgeMap (valueEdgeAt hy g₂)) o' h₂' m
          (unaryClass (levelEdgeMap (valueEdgeAt hy g₁)) j' h₁' m ξ)) := by
  obtain ⟨K, hc, -, -, hK⟩ := exists_sheafClassMaps hy m
  have step : ∀ {b c : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (e₁ : SSet.Edge a b) (e₂ : SSet.Edge b c)
      (e₃ : SSet.Edge c x) {j o}
      (h₁ : fibre (levelEdgeMap (valueEdgeAt hy e₁)).indexHom j = {i})
      (h₂ : fibre (levelEdgeMap (valueEdgeAt hy e₂)).indexHom o = {j})
      (h₃ : fibre (levelEdgeMap (valueEdgeAt hy e₃)).indexHom l = {o}),
      unaryClass (levelEdgeMap (valueEdgeAt hy e₃)) l h₃ m
          (unaryClass (levelEdgeMap (valueEdgeAt hy e₂)) o h₂ m
            (unaryClass (levelEdgeMap (valueEdgeAt hy e₁)) j h₁ m ξ)) =
        K (SSet.Truncated.HomotopyCategory.homMk e₁.toTruncated ≫
          SSet.Truncated.HomotopyCategory.homMk e₂.toTruncated ≫
            SSet.Truncated.HomotopyCategory.homMk e₃.toTruncated) i l ξ :=
    fun e₁ e₂ e₃ j o h₁ h₂ h₃ =>
      (((hc _ _ i j l ξ).trans (hc _ _ j o l _)).trans ((congrArg (fun z => K _ o l (K _ j o z))
        (hK e₁ i j h₁ ξ)).trans ((congrArg (fun z => K _ o l z) (hK e₂ j o h₂ _)).trans
          (hK e₃ o l h₃ _)))).symm
  exact (step e₁ e₂ e₃ h₁ h₂ h₃).trans ((congrArg (fun f => K f i l ξ) h).trans
    (step g₁ g₂ g₃ h₁' h₂' h₃').symm)

/-- Isomorphisms of sheaves are bijective on classes at a point. -/
theorem bijective_unaryClass_valueEdgeAt {a b : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge a b)
    (f : (SSet.hoObj a : SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) ≅ SSet.hoObj b)
    (he : SSet.Truncated.HomotopyCategory.homMk e.toTruncated = f.hom) {i l}
    (hi : fibre (levelEdgeMap (valueEdgeAt hy e)).indexHom l = {i}) (m : ℤ) :
    Function.Bijective (unaryClass (levelEdgeMap (valueEdgeAt hy e)) l hi m) := by
  obtain ⟨K, -, hiso, -, hK⟩ := exists_sheafClassMaps hy m
  have h : ⇑(unaryClass (levelEdgeMap (valueEdgeAt hy e)) l hi m) = ⇑(K f.hom i l) :=
    funext fun ξ => (hK e i l hi ξ).symm.trans (congrArg (fun g => K g i l ξ) he)
  rw [h]
  exact hiso f i l

/-- An edge over a degenerate edge at an image point is degenerate on values. -/
theorem edge_imageTransport_of_degenerate {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex R) (s : Y ⟶ U)
    (w : (QCoh U : SSet.{u + 1}) _⦋0⦌) :
    (qcohFamily U).app _ ((SSet.Edge.id ((dgPointsMap s).app _ y)).edge,
        (QCoh U : SSet.{u + 1}).σ 0 w) =
      (moduleFamily k).σ 0 (valueVertexAt hy ((underlyingPullback s).app _ w)) :=
  (qcohFamily_degenerate _ w).trans (congrArg _ (valueVertexAt_pullback hy s w).symm)

/-- **Transports along a commutative square**: a transport at the end of one side of a square is the
transport at the end of the other, after the identification of the pullbacks at the corner. -/
theorem unaryClass_transport_square {S S₀ U V : Prestack k} {t : S ⟶ U} {F : U ⟶ V} {sm : S ⟶ S₀}
    {s : S₀ ⟶ V} {q : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
    (hq : (dgPoints.algebra S).app _ q = algebraVertex R)
    (hv : (dgPoints.algebra U).app _ ((dgPointsMap t).app _ q) = algebraVertex R)
    {b : (dgPoints S₀ : SSet.{u + 1}) _⦋0⦌}
    (hb : (dgPoints.algebra S₀).app _ b = algebraVertex R)
    (hyb : (dgPoints.algebra V).app _ ((dgPointsMap s).app _ b) = algebraVertex R)
    (c : SSet.Edge ((dgPointsMap sm).app _ q) b) {n : (QCoh V : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge ((underlyingPullback t).app _ ((underlyingPullback F).app _ n))
      ((underlyingPullback sm).app _ ((underlyingPullback s).app _ n)))
    (he : e.edge = (QCoh S : SSet.{u + 1}).σ 0
      ((underlyingPullback t).app _ ((underlyingPullback F).app _ n)))
    (I : SSet.Edge (valueVertexAt hq ((underlyingPullback t).app _
        ((underlyingPullback F).app _ n))) (valueVertexAt hv ((underlyingPullback F).app _ n)))
    (hI : I.edge = (qcohFamily U).app _ ((SSet.Edge.id ((dgPointsMap t).app _ q)).edge,
      (QCoh U : SSet.{u + 1}).σ 0 ((underlyingPullback F).app _ n)))
    (L : SSet.Edge (valueVertexAt hq ((underlyingPullback sm).app _
        ((underlyingPullback s).app _ n))) (valueVertexAt hb ((underlyingPullback s).app _ n)))
    (hL : L.edge = (qcohFamily S₀).app _
      (c.edge, (QCoh S₀ : SSet.{u + 1}).σ 0 ((underlyingPullback s).app _ n)))
    (J : SSet.Edge (valueVertexAt hb ((underlyingPullback s).app _ n)) (valueVertexAt hyb n))
    (hJ : J.edge = (qcohFamily V).app _ ((SSet.Edge.id ((dgPointsMap s).app _ b)).edge,
      (QCoh V : SSet.{u + 1}).σ 0 n))
    (T : SSet.Edge (valueVertexAt hv ((underlyingPullback F).app _ n)) (valueVertexAt hyb n))
    (hT : T.edge = (qcohFamily V).app _
      ((dgPointsMap s).app _ c.edge, (QCoh V : SSet.{u + 1}).σ 0 n))
    {i j o o' l} (hIi : fibre (levelEdgeMap I).indexHom j = {i})
    (hTl : fibre (levelEdgeMap T).indexHom l = {j})
    (hei : fibre (levelEdgeMap (valueEdgeAt hq e)).indexHom o = {i})
    (hLo : fibre (levelEdgeMap L).indexHom o' = {o})
    (hJl : fibre (levelEdgeMap J).indexHom l = {o'}) {m : ℤ}
    (ξ : ((vertexTuple (valueVertexAt hq ((underlyingPullback t).app _
      ((underlyingPullback F).app _ n)))).obj i).homology m) :
    unaryClass (levelEdgeMap T) l hTl m (unaryClass (levelEdgeMap I) j hIi m ξ) =
      unaryClass (levelEdgeMap J) l hJl m (unaryClass (levelEdgeMap L) o' hLo m
        (unaryClass (levelEdgeMap (valueEdgeAt hq e)) o hei m ξ)) :=
  unaryClass_comp_congr I (valueEdgeAt hq e) T L J
    (hI.trans (edge_imageTransport_of_degenerate hq t _))
    (valueEdgeAt_edge_of_degenerate hq e he)
    (hJ.trans (edge_imageTransport_of_degenerate hb s n))
    (hT.trans ((qcohFamily_underlyingPullback s c.edge n).symm.trans hL.symm))
    hIi hei hTl hLo hJl ξ

end Maps

section Descended

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {U V S₀ S Y B : Prestack k} {F : U ⟶ V} {t : S ⟶ U} {sm : S ⟶ S₀} {s : S₀ ⟶ V}
  {π : S₀ ⟶ B} {φ : S ⟶ Y} {π₀ : Y ⟶ B}

/-- A composite equal to one that ends with an identification, with the terms replaced. -/
theorem comp₃_eq_of_eqToHom {C : Type*} [Category* C] {a b c x y w : C} {f f' : a ⟶ b}
    {g g' : b ⟶ c} {h h' : c ⟶ x} {e : x = y} {p p' : a ⟶ w} {r r' : w ⟶ y} {q' : y ⟶ x}
    (hf : f = f') (hg : g = g') (hh : h = h') (hp : p = p') (hr : r = r')
    (hq : q' = eqToHom e.symm) (H : f ≫ g ≫ h ≫ eqToHom e = p ≫ r) :
    f' ≫ g' ≫ h' = p' ≫ r' ≫ q' := by
  subst hf hg hh hp hr hq e
  simpa using H

/-- **An equation of classes of maps, in edges.** -/
theorem exists_edges_of_map_eq {K K₀ Ku Ky : SSet.{u + 1}} [SSet.Quasicategory K]
    [SSet.Quasicategory K₀] (t : Ku ⟶ K) (sm : K₀ ⟶ K) (φ : Ky ⟶ K) {m a : Ku _⦋0⦌}
    (d : SSet.Edge m a) {c x : K₀ _⦋0⦌}
    (i : (SSet.hoObj c : SSet.hoFunctor.obj K₀) ≅ SSet.hoObj x) {m₀ a₀ : Ky _⦋0⦌}
    (j : (SSet.hoObj (t.app _ m) : SSet.hoFunctor.obj K) ≅ SSet.hoObj (φ.app _ m₀))
    (d₀ : SSet.Edge m₀ a₀)
    (e₁ : (SSet.hoObj (t.app _ a) : SSet.hoFunctor.obj K) = SSet.hoObj (sm.app _ c))
    (e₂ : (SSet.hoObj (sm.app _ x) : SSet.hoFunctor.obj K) = SSet.hoObj (φ.app _ a₀))
    (hE : (SSet.hoFunctor.map t).toFunctor.map
          (SSet.Truncated.HomotopyCategory.homMk d.toTruncated) ≫ eqToHom e₁ ≫
        (SSet.hoFunctor.map sm).toFunctor.map i.hom ≫ eqToHom e₂ =
      j.hom ≫ (SSet.hoFunctor.map φ).toFunctor.map
          (SSet.Truncated.HomotopyCategory.homMk d₀.toTruncated)) :
    ∃ (ei : SSet.Edge c x) (je : SSet.Edge (t.app _ m) (φ.app _ m₀))
      (g₁ : SSet.Edge (t.app _ a) (sm.app _ c)) (g₂ : SSet.Edge (φ.app _ a₀) (sm.app _ x)),
      SSet.Truncated.HomotopyCategory.homMk je.toTruncated = j.hom ∧
      g₁.edge = K.σ 0 (t.app _ a) ∧ g₂.edge = K.σ 0 (φ.app _ a₀) ∧
      SSet.Truncated.HomotopyCategory.homMk (d.map t).toTruncated ≫
          SSet.Truncated.HomotopyCategory.homMk g₁.toTruncated ≫
            SSet.Truncated.HomotopyCategory.homMk (ei.map sm).toTruncated =
        SSet.Truncated.HomotopyCategory.homMk je.toTruncated ≫
          SSet.Truncated.HomotopyCategory.homMk (d₀.map φ).toTruncated ≫
            SSet.Truncated.HomotopyCategory.homMk g₂.toTruncated := by
  obtain ⟨ei, hei⟩ := InfinityCat.TwoCells.exists_homMk_eq i.hom
  obtain ⟨je, hje⟩ := InfinityCat.TwoCells.exists_homMk_eq j.hom
  have hdeg : ∀ {v w : K _⦋0⦌} (h : (SSet.hoObj v : SSet.hoFunctor.obj K) = SSet.hoObj w),
      ∃ e : SSet.Edge v w, e.edge = K.σ 0 v ∧
        SSet.Truncated.HomotopyCategory.homMk e.toTruncated = eqToHom h := by
    intro v w h
    obtain rfl : v = w := congrArg (fun X : SSet.hoFunctor.obj K => X.as.as) h
    exact ⟨SSet.Edge.id v, rfl, SSet.Truncated.HomotopyCategory.homMk_id _⟩
  obtain ⟨g₁, hg₁, hg₁'⟩ := hdeg e₁
  obtain ⟨g₂, hg₂, hg₂'⟩ := hdeg e₂.symm
  refine ⟨ei, je, g₁, g₂, hje, hg₁, hg₂, ?_⟩
  exact comp₃_eq_of_eqToHom (SSet.Truncated.mapHomotopyCategory_homMk _ _) hg₁'.symm
    ((congrArg (SSet.hoFunctor.map sm).toFunctor.map hei.symm).trans
      (SSet.Truncated.mapHomotopyCategory_homMk _ _)) hje.symm
    (SSet.Truncated.mapHomotopyCategory_homMk _ _) hg₂' hE

/-- **Descended maps at points.**  Let a map `d` of sheaves pulled back along `t` be a map `d₀`
pulled back along `φ`, up to isomorphisms of the ends.  Over a point `b` of the base of the squares
one map of classes compares, for every point `q` with an edge from its image to `b`, the classes of
`d` at the image of `q` followed by the transport to that of `b` with those of `d₀`, after an
injective map at the start. -/
theorem exists_classes_of_descended
    {M : (QCoh U : SSet.{u + 1}) _⦋0⦌} {N : (QCoh V : SSet.{u + 1}) _⦋0⦌}
    (d : SSet.Edge M ((underlyingPullback F).app _ N))
    {N' : qcohHo.obj (op B)} {M₀ : qcohHo.obj (op Y)}
    (d₀ : SSet.Edge M₀.as.as ((underlyingPullback π₀).app _ N'.as.as))
    (ei : SSet.Edge ((underlyingPullback s).app _ N)
      ((underlyingPullback π).app _ N'.as.as))
    (je : SSet.Edge ((underlyingPullback t).app _ M)
      ((underlyingPullback φ).app _ M₀.as.as))
    (j : (SSet.hoObj ((underlyingPullback t).app _ M) :
        SSet.hoFunctor.obj (QCoh S : SSet.{u + 1})) ≅
      SSet.hoObj ((underlyingPullback φ).app _ M₀.as.as))
    (hje : SSet.Truncated.HomotopyCategory.homMk je.toTruncated = j.hom)
    (g₁ : SSet.Edge ((underlyingPullback t).app _ ((underlyingPullback F).app _ N))
      ((underlyingPullback sm).app _ ((underlyingPullback s).app _ N)))
    (hg₁ : g₁.edge = (QCoh S : SSet.{u + 1}).σ 0
      ((underlyingPullback t).app _ ((underlyingPullback F).app _ N)))
    (g₂ : SSet.Edge ((underlyingPullback φ).app _ ((underlyingPullback π₀).app _ N'.as.as))
      ((underlyingPullback sm).app _ ((underlyingPullback π).app _ N'.as.as)))
    (hg₂ : g₂.edge = (QCoh S : SSet.{u + 1}).σ 0
      ((underlyingPullback φ).app _ ((underlyingPullback π₀).app _ N'.as.as)))
    (heq : SSet.Truncated.HomotopyCategory.homMk (d.map (underlyingPullback t)).toTruncated ≫
        SSet.Truncated.HomotopyCategory.homMk g₁.toTruncated ≫
          SSet.Truncated.HomotopyCategory.homMk (ei.map (underlyingPullback sm)).toTruncated =
      SSet.Truncated.HomotopyCategory.homMk je.toTruncated ≫
        SSet.Truncated.HomotopyCategory.homMk (d₀.map (underlyingPullback φ)).toTruncated ≫
          SSet.Truncated.HomotopyCategory.homMk g₂.toTruncated)
    {b : (dgPoints S₀ : SSet.{u + 1}) _⦋0⦌} {yb : (dgPoints V : SSet.{u + 1}) _⦋0⦌}
    {y₀ : (dgPoints B : SSet.{u + 1}) _⦋0⦌}
    (hb : (dgPoints.algebra S₀).app _ b = algebraVertex R)
    (hyb : (dgPoints.algebra V).app _ yb = algebraVertex R)
    (hy₀ : (dgPoints.algebra B).app _ y₀ = algebraVertex R)
    (hsb : (dgPointsMap s).app _ b = yb) (hπb : (dgPointsMap π).app _ b = y₀)
    (l : Fin (vertexTuple (valueVertexAt hyb N)).index.card)
    (l₀ : Fin (vertexTuple (valueVertexAt hy₀ N'.as.as)).index.card) (m : ℤ) :
    ∃ ε : ((vertexTuple (valueVertexAt hyb N)).obj l).homology m →
        ((vertexTuple (valueVertexAt hy₀ N'.as.as)).obj l₀).homology m,
      ∀ {v : (dgPoints U : SSet.{u + 1}) _⦋0⦌} {z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
        (hv : (dgPoints.algebra U).app _ v = algebraVertex R)
        (hz : (dgPoints.algebra Y).app _ z = algebraVertex R)
        {q : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
        (_ : (dgPoints.algebra S).app _ q = algebraVertex R)
        (c : SSet.Edge ((dgPointsMap sm).app _ q) b)
        (_ : (dgPoints.algebra S₀).app _ c.edge = (DGAlgebra k).σ 0 (algebraVertex R))
        (_ : (dgPointsMap t).app _ q = v) (_ : (dgPointsMap φ).app _ q = z)
        (T : SSet.Edge (valueVertexAt hv ((underlyingPullback F).app _ N))
          (valueVertexAt hyb N))
        (_ : T.edge = (qcohFamily V).app _
          ((dgPointsMap s).app _ c.edge, (QCoh V : SSet.{u + 1}).σ 0 N))
        (T₀ : SSet.Edge (valueVertexAt hz ((underlyingPullback π₀).app _ N'.as.as))
          (valueVertexAt hy₀ N'.as.as))
        (_ : T₀.edge = (qcohFamily B).app _
          ((dgPointsMap π).app _ c.edge, (QCoh B : SSet.{u + 1}).σ 0 N'.as.as))
        {p p₁ a₀ b₀} (hd : fibre (levelEdgeMap (valueEdgeAt hv d)).indexHom p₁ = {p})
        (hT : fibre (levelEdgeMap T).indexHom l = {p₁})
        (hd₀ : fibre (levelEdgeMap (valueEdgeAt hz d₀)).indexHom b₀ = {a₀})
        (hT₀ : fibre (levelEdgeMap T₀).indexHom l₀ = {b₀}),
        ∃ θ : ((vertexTuple (valueVertexAt hv M)).obj p).homology m →+
            ((vertexTuple (valueVertexAt hz M₀.as.as)).obj a₀).homology m,
          Function.Injective θ ∧ ∀ u, ε (unaryClass (levelEdgeMap T) l hT m
              (unaryClass (levelEdgeMap (valueEdgeAt hv d)) p₁ hd m u)) =
            unaryClass (levelEdgeMap T₀) l₀ hT₀ m
              (unaryClass (levelEdgeMap (valueEdgeAt hz d₀)) b₀ hd₀ m (θ u)) := by
  subst hsb hπb
  have hid : ∀ {Z : Prestack k} {x : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
      (_ : (dgPoints.algebra Z).app _ x = algebraVertex R),
      (dgPoints.algebra Z).app _ (SSet.Edge.id x).edge =
        (DGAlgebra k).σ 0 (algebraVertex R) :=
    fun {Z x} hx => (SSet.σ_naturality_apply (dgPoints.algebra Z) 0 x).trans
      (congrArg ((DGAlgebra k).σ 0) hx)
  have hLss := exists_imageTransport hb s hyb (SSet.Edge.id _) (hid hyb)
  have hLps := exists_imageTransport hb π hy₀ (SSet.Edge.id _) (hid hy₀)
  choose Ls hLs hLs' _ using hLss
  choose Lp hLp _ _ using hLps
  let o := Classical.choice (nonempty_position hb ((underlyingPullback s).app _ N))
  let o' := Classical.choice (nonempty_position hb ((underlyingPullback π).app _ N'.as.as))
  have hsl := fibre_levelEdgeMap_qcohFamily (Ls N) (hLs _) o l
  have hpl := fibre_levelEdgeMap_qcohFamily (Lp N'.as.as) (hLp _) o' l₀
  let εs := AddEquiv.ofBijective _ (hLs' _ o l hsl m)
  refine ⟨fun η => unaryClass (levelEdgeMap (Lp N'.as.as)) l₀ hpl m
    (unaryClass (levelEdgeMap (valueEdgeAt hb ei)) o' (fibre_valueEdgeAt hb ei o o') m
      (εs.symm η)), ?_⟩
  intro v z hv hz q hq c hc hqv hqz T hT T₀ hT₀ p p₁ a₀ b₀ hd hTl hd₀ hTl₀
  subst hqv hqz
  have hLts := exists_imageTransport hq t hv (SSet.Edge.id _) (hid hv)
  choose Lt hLt hLt' hLtn using hLts
  have hLfs := exists_imageTransport hq φ hz (SSet.Edge.id _) (hid hz)
  choose Lf hLf hLf' hLfn using hLfs
  have hLms := exists_imageTransport hq sm hb c hc
  choose Lm hLm _hLm' hLmn using hLms
  let a₁ := Classical.choice (nonempty_position hq ((underlyingPullback t).app _ M))
  let a₂ := Classical.choice (nonempty_position hq
    ((underlyingPullback t).app _ ((underlyingPullback F).app _ N)))
  let a₃ := Classical.choice (nonempty_position hq
    ((underlyingPullback sm).app _ ((underlyingPullback s).app _ N)))
  let a₄ := Classical.choice (nonempty_position hq
    ((underlyingPullback sm).app _ ((underlyingPullback π).app _ N'.as.as)))
  let a₅ := Classical.choice (nonempty_position hq
    ((underlyingPullback φ).app _ ((underlyingPullback π₀).app _ N'.as.as)))
  let a₆ := Classical.choice (nonempty_position hq ((underlyingPullback φ).app _ M₀.as.as))
  have hA := fun x a b => fibre_levelEdgeMap_qcohFamily (Lt x) (hLt x) a b
  have hB := fun x a b => fibre_levelEdgeMap_qcohFamily (Lf x) (hLf x) a b
  have hC := fun x a b => fibre_levelEdgeMap_qcohFamily (Lm x) (hLm x) a b
  let εt := AddEquiv.ofBijective _ (hLt' _ a₁ p (hA _ a₁ p) m)
  let Kj := unaryClass (levelEdgeMap (valueEdgeAt hq je)) a₆ (fibre_valueEdgeAt hq je a₁ a₆) m
  refine ⟨(unaryClass (levelEdgeMap (Lf M₀.as.as)) a₀ (hB _ a₆ a₀) m).comp
    (Kj.comp εt.symm.toAddMonoidHom),
    ((hLf' _ a₆ a₀ (hB _ a₆ a₀) m).1.comp
      (bijective_unaryClass_valueEdgeAt hq je j hje (fibre_valueEdgeAt hq je a₁ a₆)
        m).1).comp εt.symm.injective,
    fun u => ?_⟩
  let ξ := εt.symm u
  have h₁ := hLtn d (fibre_valueEdgeAt hq _ a₁ a₂) (hA _ a₂ p₁) (hA _ a₁ p) hd ξ
  have h₂ := hLfn d₀ (fibre_valueEdgeAt hq _ a₆ a₅) (hB _ a₅ b₀) (hB _ a₆ a₀) hd₀ (Kj ξ)
  have h₃ := fun x => unaryClass_transport_square hq hv hb hyb c g₁ hg₁ (Lt _) (hLt _) (Lm _)
    (hLm _) (Ls N) (hLs _) T hT (hA _ a₂ p₁) hTl (fibre_valueEdgeAt hq g₁ a₂ a₃)
    (hC _ a₃ o) hsl (m := m) x
  have h₄ := fun x => unaryClass_transport_square hq hz hb hy₀ c g₂ hg₂ (Lf _) (hLf _) (Lm _)
    (hLm _) (Lp N'.as.as) (hLp _) T₀ hT₀ (hB _ a₅ b₀) hTl₀ (fibre_valueEdgeAt hq g₂ a₅ a₄)
    (hC _ a₄ o') hpl (m := m) x
  have h₅ := fun x => hLmn ei (fibre_valueEdgeAt hq _ a₃ a₄) (hC _ a₄ o') (hC _ a₃ o)
    (fibre_valueEdgeAt hb ei o o') (m := m) x
  have h₆ := unaryClass_valueEdgeAt_comp₃ hq _ _ _ _ _ _ heq (fibre_valueEdgeAt hq _ a₁ a₂)
    (fibre_valueEdgeAt hq g₁ a₂ a₃) (fibre_valueEdgeAt hq _ a₃ a₄)
    (fibre_valueEdgeAt hq je a₁ a₆) (fibre_valueEdgeAt hq _ a₆ a₅)
    (fibre_valueEdgeAt hq g₂ a₅ a₄) ξ
  refine ((congrArg (fun x => unaryClass (levelEdgeMap (Lp N'.as.as)) l₀ hpl m
    (unaryClass (levelEdgeMap (valueEdgeAt hb ei)) o' (fibre_valueEdgeAt hb ei o o') m
      (εs.symm x))) ((congrArg (unaryClass (levelEdgeMap T) l hTl m) ((congrArg (unaryClass
      (levelEdgeMap (valueEdgeAt hv d)) p₁ hd m) (εt.apply_symm_apply u).symm).trans h₁.symm)).trans
        (h₃ _))).trans
    ((congrArg (fun x => unaryClass (levelEdgeMap (Lp N'.as.as)) l₀ hpl m
      (unaryClass (levelEdgeMap (valueEdgeAt hb ei)) o' (fibre_valueEdgeAt hb ei o o') m x))
      (εs.symm_apply_apply _)).trans ((congrArg (unaryClass (levelEdgeMap (Lp N'.as.as)) l₀ hpl m)
        ((h₅ _).symm.trans (congrArg (unaryClass (levelEdgeMap (Lm _)) o' (hC _ a₄ o') m)
          h₆))).trans
          ((h₄ _).symm.trans (congrArg (unaryClass (levelEdgeMap T₀) l₀ hTl₀ m) h₂))))).trans ?_
  rfl

end Descended

end LanglandsTheory
