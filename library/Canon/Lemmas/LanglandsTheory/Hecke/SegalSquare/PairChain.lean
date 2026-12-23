import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.PartNodes
import Canon.Lemmas.LanglandsTheory.Hecke.Segal.PartBundles
import Canon.Lemmas.LanglandsSpectral.HK.Segal.DiscLifts

/-!
# The chain glued from an outer and an inner part at the module

Let an operation map to the operations of two chains that agree over a third one, so that every
cut and every step by one colour comes from one of the two and they share only the cuts of the
third.  Then some chain over the operation maps to both, compatibly over the third.

## Main results

* `LanglandsTheory.SegalSquare.exists_pairChain`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor
open LanglandsTheory.Segal (topBundle topOuter topInner wholeHom middleMap innerAlgebraMap innerι)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.SegalSquare

/-- Composites through a middle map agree when their steps do. -/
theorem comp_eq_comp_of_middle {C : Type*} [Category C] {T P Q N N' M : C} {a : T ⟶ P} {b : T ⟶ Q}
    {f : P ⟶ Q} {u : P ⟶ N} {v : Q ⟶ N'} {r : N ⟶ M} {r' : N' ⟶ M} {mu : T ⟶ N} {mv : T ⟶ N'}
    {m : T ⟶ M} (h₁ : a ≫ u = mu) (h₂ : mu ≫ r = m) (h₃ : a ≫ f = b) (h₄ : b ≫ v = mv)
    (h₅ : mv ≫ r' = m) : a ≫ u ≫ r = a ≫ f ≫ v ≫ r' := by
  rw [← Category.assoc, h₁, h₂, ← Category.assoc a, h₃, ← Category.assoc b, h₄, h₅]

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ : ModuleOperation.{w}} {P Q E : GlobalChain.{u, w} X (hopfGroup k H)}
  {x : Fin ρ.tgt.size → (testScheme P.algebra ⟶ X)} {oP : ρ ⟶ P.operation}
  {oQ : ρ ⟶ Q.operation} (hx : ∀ i, P.points i = x (ModuleOperation.labelMap oP i))
  (hl : Function.Surjective (ModuleOperation.labelMap oP)) {pE : P ⟶ E} {qE : Q ⟶ E}
  [IsIso (GlobalChain.Hom.map pE)] [IsIso (GlobalChain.Hom.map qE)]
  (hq : ((wholeNode E.operation).lift (GlobalChain.Hom.operation qE)).punctured = Set.univ)

include hl in
/-- Maps out of a bundle of the outer part are determined off all labels. -/
theorem eq_of_topOuter (p : GlobalNode P.operation) {Y : Over (Spec (CommRingCat.of k))}
    {N : SchemeTorsor (hopfGroup k H) Y} {β : p.domain P.points ⟶ Y}
    (a a' : MapOver β (P.torsor p) N)
    (e : (topOuter hx p).hom ≫ a.hom = (topOuter hx p).hom ≫ a'.hom) : a = a' := by
  have : IsIso (wholeHom hx) := by
    refine isIso_domainHom _ fun q hq' => ?_
    obtain ⟨j, -, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hq'
    obtain ⟨i, rfl⟩ := hl j
    exact ⟨_, (GlobalNode.mem_puncturedPoints _).2 ⟨i, Set.mem_univ _, rfl⟩,
      by simp [testHom, hx]⟩
  have : IsIso ((P.torsor (wholeNode P.operation)).pullbackFst (wholeHom hx)) :=
    IsPullback.isIso_fst_of_isIso ((P.torsor _).isPullback_pullbackFst _) this
  refine mapOver_eq_of_restrictDomain P.points (le_wholeNode p) (P.restrict (le_wholeNode p))
    ((cancel_epi ((P.torsor (wholeNode P.operation)).pullbackFst (wholeHom hx))).1 ?_)
  exact (Category.assoc _ _ _).symm.trans (e.trans (Category.assoc _ _ _))

include hl in
/-- Maps out of a bundle of the inner part are determined off all labels. -/
theorem eq_of_topInner (d : GlobalNode Q.operation) {Y : Over (Spec (CommRingCat.of k))}
    {N : SchemeTorsor (hopfGroup k H) Y} {β : d.domain Q.points ⟶ Y}
    (a a' : MapOver β (Q.torsor d) N)
    (e : (topInner hx pE hq d).hom ≫ a.hom = (topInner hx pE hq d).hom ≫ a'.hom) : a = a' := by
  let R := Q.restrict (le_of_punctured_eq_univ d hq)
  have e' := congrArg MapOver.hom (eq_of_topOuter hx hl _
    (((middleMap pE qE (wholeNode E.operation)).comp R).comp a)
    (((middleMap pE qE (wholeNode E.operation)).comp R).comp a') (by
      show _ ≫ (_ ≫ _) ≫ _ = _ ≫ (_ ≫ _) ≫ _
      simp only [Category.assoc]
      rw [Segal.topInner_hom] at e
      simpa only [Category.assoc] using e))
  change (_ ≫ _) ≫ _ = (_ ≫ _) ≫ _ at e'
  have : Epi (middleMap pE qE (wholeNode E.operation)).hom := ⟨fun f g w => by
    have := congrArg ((middleMap qE pE (wholeNode E.operation)).hom ≫ ·) w
    simpa only [Segal.middleMap_middleMap_assoc] using this⟩
  refine mapOver_eq_of_restrictDomain Q.points _ R ?_
  rw [← cancel_epi (middleMap pE qE (wholeNode E.operation)).hom, ← Category.assoc, e',
    Category.assoc]

omit [IsAlgClosed k] in
/-- The bundles at a cut of the operation receive those of both parts. -/
theorem exists_pairBundle (c : GlobalCut ρ)
    (hcover : (∃ p : GlobalCut P.operation, c.1 = p.1.lift oP) ∨
      ∃ d : GlobalCut Q.operation, c.1 = d.1.lift oQ)
    (hu : ∀ p p' : GlobalCut P.operation, p.1.lift oP = p'.1.lift oP → p = p')
    (hv : ∀ d d' : GlobalCut Q.operation, d.1.lift oQ = d'.1.lift oQ → d = d')
    (hmeet : ∀ (p : GlobalCut P.operation) (d : GlobalCut Q.operation),
      p.1.lift oP = d.1.lift oQ → ∃ e : GlobalNode E.operation,
        e.lift (GlobalChain.Hom.operation pE) = p.1 ∧
          e.lift (GlobalChain.Hom.operation qE) = d.1) :
    ∃ (N : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme P.algebra))
      (t : MapOver (domainι x (wholeNode ρ)) (topBundle hx) N),
      (∀ p : GlobalCut P.operation, c.1 = p.1.lift oP →
        ∃ a : MapOver (domainι P.points p.1 ≫ X ◁ testHom (𝟙 P.algebra)) (P.torsor p.1) N,
          Sends (topOuter hx p.1).hom t.hom a.hom) ∧
      ∀ d : GlobalCut Q.operation, c.1 = d.1.lift oQ →
        ∃ a : MapOver (innerι pE qE d.1) (Q.torsor d.1) N,
          Sends (topInner hx pE hq d.1).hom t.hom a.hom := by
  by_cases hP : ∃ p : GlobalCut P.operation, c.1 = p.1.lift oP
  · obtain ⟨⟨p₀, hp₀⟩, hc⟩ := hP
    have : IsIso (domainι P.points p₀ ≫ X ◁ testHom (𝟙 P.algebra)) := by
      rw [whiskerLeft_testHom_id, Category.comp_id]
      exact GlobalNode.isIso_ι P.points hp₀
    obtain ⟨N, ⟨a₀⟩⟩ : ∃ N : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme P.algebra),
        Nonempty (MapOver (domainι P.points p₀ ≫ X ◁ testHom (𝟙 P.algebra)) (P.torsor p₀) N) :=
      ⟨(P.torsor p₀).pullback (inv _), ⟨(MapOver.ofPullback _ _).lift
        (MapOver.idMap (P.torsor p₀) rfl) _ (IsIso.hom_inv_id _)⟩⟩
    obtain ⟨t, ht, -⟩ := exists_compOver
      (show (wholeHom hx ≫ GlobalNode.restrictDomain P.points (le_wholeNode p₀)) ≫
          domainι P.points p₀ ≫ X ◁ testHom (𝟙 P.algebra) = domainι x (wholeNode ρ) by
        rw [whiskerLeft_testHom_id, Category.comp_id]
        exact Segal.topOuter_base hx p₀)
      (topOuter hx p₀) a₀ (a := 𝟙 _) (Category.id_comp _) (rfl)
    refine ⟨N, t, fun p e => ?_, fun d e => ?_⟩
    · obtain rfl := hu p ⟨p₀, hp₀⟩ (e.symm.trans hc)
      exact ⟨a₀, ht.symm⟩
    · obtain ⟨d, hd⟩ := d
      obtain ⟨em, he₁, he₂⟩ := hmeet ⟨p₀, hp₀⟩ ⟨d, hd⟩ (hc.symm.trans e)
      change em.lift (GlobalChain.Hom.operation qE) = d at he₂
      change em.lift (GlobalChain.Hom.operation pE) = p₀ at he₁
      subst he₁ he₂
      have := isIso_liftDomain (GlobalChain.Hom.operation qE) (GlobalChain.Hom.map qE)
        (GlobalChain.Hom.points_eq qE) em
      refine ⟨(middleMap qE pE em).compOver a₀ ?_, ?_⟩
      · rw [whiskerLeft_testHom_id, Category.comp_id]
        exact Segal.middleMap_base' em
      · show _ ≫ _ = _
        rw [compOver_hom, Segal.topInner_hom, ht]
        simp only [Category.assoc]
        rw [reassoc_of% (Segal.middleMap_natural (pE := pE) (qE := qE) (le_wholeNode em)),
          Segal.middleMap_middleMap_assoc, Segal.topOuter_restrict_assoc]
  · obtain ⟨⟨d₀, hd₀⟩, hc⟩ := hcover.resolve_left hP
    have : IsIso (innerι pE qE d₀) := by
      have : IsIso (domainι Q.points d₀) := GlobalNode.isIso_ι Q.points hd₀
      have : IsIso (testHom (innerAlgebraMap pE qE)) :=
        inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map (innerAlgebraMap pE qE).op))
      exact inferInstanceAs (IsIso (_ ≫ _))
    obtain ⟨N, ⟨a₀⟩⟩ : ∃ N : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme P.algebra),
        Nonempty (MapOver (innerι pE qE d₀) (Q.torsor d₀) N) :=
      ⟨(Q.torsor d₀).pullback (inv _), ⟨(MapOver.ofPullback _ _).lift
        (MapOver.idMap (Q.torsor d₀) rfl) _ (IsIso.hom_inv_id _)⟩⟩
    obtain ⟨t, ht, -⟩ := exists_compOver (Segal.topInner_base hx pE hq d₀)
      (topInner hx pE hq d₀) a₀ (a := 𝟙 _) (Category.id_comp _) (rfl)
    refine ⟨N, t, fun p e => absurd ⟨p, e⟩ hP, fun d e => ?_⟩
    obtain rfl := hv d ⟨d₀, hd₀⟩ (e.symm.trans hc)
    exact ⟨a₀, ht.symm⟩

include hl in
/-- Maps to a chain over the two parts agree over the third when they agree off all labels. -/
theorem comp_eq_comp_of_topMap {C : GlobalChain.{u, w} X (hopfGroup k H)}
    {g : ∀ n : GlobalNode C.operation, (wholeNode ρ).domain x ⟶ n.domain C.points}
    (τ : ∀ n, MapOver (g n) (topBundle hx) (C.torsor n))
    (hτ : ∀ {n n' : GlobalNode C.operation} (h : n ≤ n'),
      Sends (τ n').hom (τ n).hom (C.restrict h).hom)
    (u : GlobalChain.Hom C P) (v : GlobalChain.Hom C Q)
    (ho : u.operation ≫ GlobalChain.Hom.operation pE = v.operation ≫ GlobalChain.Hom.operation qE)
    (hm : u.map ≫ GlobalChain.Hom.map pE = v.map ≫ GlobalChain.Hom.map qE)
    (hu : ∀ p, Sends (topOuter hx p).hom (τ (p.lift u.operation)).hom (u.torsor p).hom)
    (hv : ∀ d, Sends (topInner hx pE hq d).hom (τ (d.lift v.operation)).hom (v.torsor d).hom) :
    GlobalChain.Hom.comp u pE = GlobalChain.Hom.comp v qE := by
  let e := wholeNode E.operation
  refine globalHom_ext ho hm ?_
  show ((((GlobalChain.Hom.torsor pE e).hom ≫ _) ≫ _)) ≫ _ =
    ((GlobalChain.Hom.torsor qE e).hom ≫ _) ≫ _
  rw [← Segal.torsor_middleMap (pE := pE) (qE := qE) e]
  simp only [Category.assoc, C.restrict_trans]
  congr 1
  have := isIso_liftDomain (GlobalChain.Hom.operation pE) (GlobalChain.Hom.map pE)
    (GlobalChain.Hom.points_eq pE) e
  have hle₁ : (e.lift (GlobalChain.Hom.operation qE)).lift v.operation ≤
      (e.lift (GlobalChain.Hom.operation pE)).lift u.operation := by
    rw [← GlobalNode.lift_comp, ← GlobalNode.lift_comp, ho]
  have h₃ : (topOuter hx (e.lift (GlobalChain.Hom.operation pE))).hom ≫
      (middleMap pE qE e).hom = (topInner hx pE hq (e.lift (GlobalChain.Hom.operation qE))).hom := by
    rw [Segal.topInner_hom, Q.restrict_refl, Category.comp_id]
  have key := congrArg MapOver.hom (eq_of_topOuter hx hl _
    ((u.torsor (e.lift (GlobalChain.Hom.operation pE))).compOver (C.restrict hle₁) rfl)
    (((middleMap pE qE e).comp (v.torsor (e.lift (GlobalChain.Hom.operation qE)))).compOver
      (C.restrict le_rfl) (graphsComplement.hom_ext (by
        simp only [Category.assoc, restrictDomain_domainι, Segal.liftDomain_domainι]
        rw [show v.map = u.map ≫ innerAlgebraMap pE qE by
          rw [innerAlgebraMap, ← Category.assoc, hm, Category.assoc, IsIso.hom_inv_id,
            Category.comp_id]]
        rw [← Segal.whiskerLeft_testHom_comp]
        exact (reassoc_of% (Segal.middleMap_base (pE := pE) (qE := qE) e)) _)))
    (by
      rw [compOver_hom, compOver_hom]
      show _ ≫ _ ≫ _ = _ ≫ ((_ ≫ _) ≫ _)
      rw [Category.assoc]
      exact comp_eq_comp_of_middle (hu _) (hτ hle₁) h₃ (hv _) (hτ le_rfl)))
  rw [compOver_hom, compOver_hom] at key
  change _ = (_ ≫ _) ≫ _ at key
  rw [show (C.restrict (le_refl ((e.lift (GlobalChain.Hom.operation qE)).lift v.operation))).hom
    = 𝟙 _ from C.restrict_refl _, Category.comp_id] at key
  rw [← reassoc_of% key, C.restrict_trans]

include hx hl hq in
/-- **A chain over the operation maps to both parts compatibly over the third.** -/
theorem exists_pairChain (sq : oP ≫ GlobalChain.Hom.operation pE =
      oQ ≫ GlobalChain.Hom.operation qE)
    (hcover : ∀ c : GlobalCut ρ, (∃ p : GlobalCut P.operation, c.1 = p.1.lift oP) ∨
      ∃ d : GlobalCut Q.operation, c.1 = d.1.lift oQ)
    (hu : ∀ p p' : GlobalCut P.operation, p.1.lift oP = p'.1.lift oP → p = p')
    (hv : ∀ d d' : GlobalCut Q.operation, d.1.lift oQ = d'.1.lift oQ → d = d')
    (hmeet : ∀ (p : GlobalCut P.operation) (d : GlobalCut Q.operation),
      p.1.lift oP = d.1.lift oQ → ∃ e : GlobalNode E.operation,
        e.lift (GlobalChain.Hom.operation pE) = p.1 ∧
          e.lift (GlobalChain.Hom.operation qE) = d.1)
    (hstep : ∀ (c n : GlobalNode ρ) (a : Fin ρ.src.points.index.card), c.punctured = ∅ →
      a ∉ c.inputs → n.inputs = insert a c.inputs →
      n.punctured = {j | ModuleOperation.Reaches ρ a j} →
        (∃ d d' : GlobalNode Q.operation, d ≤ d' ∧ d.punctured = ∅ ∧ d.lift oQ = c ∧
          d'.lift oQ = n) ∨
        ∃ p p' : GlobalNode P.operation, p ≤ p' ∧ p.punctured = ∅ ∧ p.lift oP = c ∧
          p'.lift oP = n) :
    ∃ (C : GlobalChain.{u, w} X (hopfGroup k H)) (hC : C.operation = ρ)
      (u : GlobalChain.Hom C P) (v : GlobalChain.Hom C Q),
      u.operation = eqToHom hC ≫ oP ∧ v.operation = eqToHom hC ≫ oQ ∧ IsIso u.map ∧ IsIso v.map ∧
        GlobalChain.Hom.comp u pE = GlobalChain.Hom.comp v qE := by
  choose N t hP hQ using fun c : GlobalCut ρ =>
    exists_pairBundle hx (pE := pE) (qE := qE) (oQ := oQ) hq c (hcover c) hu hv hmeet
  let T : CutData X H x := ⟨topBundle hx, N, t⟩
  have hpP : ∀ i, P.points i = testHom (𝟙 P.algebra) ≫ x (ModuleOperation.labelMap oP i) :=
    fun i => by simp [testHom, hx]
  have hpQ : ∀ i, Q.points i =
      testHom (innerAlgebraMap pE qE) ≫ x (ModuleOperation.labelMap oQ i) := fun i => by
    obtain ⟨j, -, rfl⟩ := hq.ge (Set.mem_univ i)
    have e : ModuleOperation.labelMap oP
        (ModuleOperation.labelMap (GlobalChain.Hom.operation pE) j) =
        ModuleOperation.labelMap oQ (ModuleOperation.labelMap (GlobalChain.Hom.operation qE) j) :=
      congrArg (fun o => ModuleOperation.labelMap o j) sq
    rw [← e, ← hx, innerAlgebraMap, PuncturedDiscData.testHom_comp, Category.assoc,
      ← GlobalChain.Hom.points_eq pE, GlobalChain.Hom.points_eq qE, testHom_inv_comp]
  have hbP : ∀ p, (wholeHom hx ≫ GlobalNode.restrictDomain P.points (le_wholeNode p)) ≫
      domainι P.points p ≫ X ◁ testHom (𝟙 P.algebra) = domainι x (wholeNode ρ) := fun p => by
    rw [whiskerLeft_testHom_id, Category.comp_id]
    exact Segal.topOuter_base hx p
  have hrP : ∀ {p p' : GlobalNode P.operation} (h : p ≤ p'),
      Sends (topOuter hx p').hom (topOuter hx p).hom (P.restrict h).hom :=
    fun h => Segal.topOuter_restrict hx h
  have hrQ : ∀ {d d' : GlobalNode Q.operation} (h : d ≤ d'),
      Sends (topInner hx pE hq d').hom (topInner hx pE hq d).hom (Q.restrict h).hom :=
    fun h => Segal.topInner_restrict hx pE hq h
  obtain ⟨r, hr⟩ := T.exists_isRestriction fun c n a hc ha hn hj => by
    rcases hstep c n a hc ha hn hj with ⟨d, d', h, hd, e, e'⟩ | ⟨p, p', h, hp, e, e'⟩
    · exact T.linked_of_part oQ (innerAlgebraMap pE qE) hpQ (topInner hx pE hq)
        (Segal.topInner_base hx pE hq) (fun h => hrQ h) (fun d c e => hQ c d e)
        (d := ⟨d, hd⟩) h e' ⟨c, hc⟩ e.symm
    · exact T.linked_of_part oP (𝟙 P.algebra) hpP (topOuter hx) hbP (fun h => hrP h)
        (fun p c e => hP c p e) (d := ⟨p, hp⟩) h e' ⟨c, hc⟩ e.symm
  obtain ⟨u, hu₁, hu₂, hu₃⟩ := T.exists_partHom oP (𝟙 P.algebra) hpP (topOuter hx) hbP
    (fun h => hrP h) (fun p c e => hP c p e) @r hr (fun p => eq_of_topOuter hx hl p)
  obtain ⟨v, hv₁, hv₂, hv₃⟩ := T.exists_partHom oQ (innerAlgebraMap pE qE) hpQ
    (topInner hx pE hq) (Segal.topInner_base hx pE hq) (fun h => hrQ h)
    (fun d c e => hQ c d e) @r hr (fun d => eq_of_topInner hx hl hq d)
  have hτ : ∀ {n n' : GlobalNode ρ} (h : n ≤ n'),
      Sends (T.topMap n').hom (T.topMap n).hom (r h).hom := fun h => hr.topMap_restrict h
  refine ⟨T.chainOf @r hr, rfl, u, v, hu₁.trans (Category.id_comp _).symm,
    hv₁.trans (Category.id_comp _).symm, ?_, ?_, ?_⟩
  · rw [hu₂]
    exact IsIso.id P.algebra
  · rw [hv₂]
    exact IsIso.comp_isIso (f := GlobalChain.Hom.map pE) (h := inv (GlobalChain.Hom.map qE))
  · refine comp_eq_comp_of_topMap hx hl hq (C := T.chainOf @r hr) T.topMap (fun h => hτ h) u v
      (by rw [hu₁, hv₁]; exact sq) ?_ hu₃ hv₃
    rw [hu₂, hv₂, innerAlgebraMap, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact Category.id_comp _

end LanglandsTheory.SegalSquare

end
