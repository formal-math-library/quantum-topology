/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.CommutativeModuleReading.Proofs.Action
import Canon.Lemmas.InfinityCat.PartlyMarked.Members
import Canon.Lemmas.InfinityCat.PartlyMarked.OfSemiInert

/-!
# The operations of a family of presentable modules

Let `p` be a coCartesian fibration over the finite sets with some marked points which, over the sets
without marks, is a presentably symmetric monoidal infinity-category and, over the sets with the one
mark `a`, a presentable module `M a` over it.  A map to a set with one point then multiplies the
objects at the ordinary points that it keeps, and if this point is the mark `a`, it lets them act on
the object of `M a`.  So its functor preserves small colimits in each variable.

## Main results

* `InfinityCat.PartlyMarked.isOperation_none`, `InfinityCat.PartlyMarked.isOperation_some`: the
  functors at the maps to the sets with one point, ordinary or marked, are operations.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  FurtherNotions

noncomputable section

namespace InfinityCat.PartlyMarked

variable {ι : Type} {E V : SSet.{u}} {p : E ⟶ nerve (PartlyMarked.{u} ι)} {q : V ⟶ NFin.{u}}
  {v : E ⟶ V} {iV : V ⟶ E}

/-- A functor is an operation if it is one up to functors between the members that preserve small
colimits. -/
theorem IsOperation.of_members [InnerFibration p] {d : PartlyMarked.{u} ι} {c : Option ι}
    {h : d ⟶ one.{u} c}
    {H : (fibre p (nerveEquiv.symm d) : SSet.{u}) ⟶ member p c}
    {G : ∀ z : d.Pos, (fibre p (nerveEquiv.symm d) : SSet.{u}) ⟶ member p (color z)}
    {J : Type} [DecidableEq J] (σ : J ≃ {z : d.Pos // Hom.pos h z ≠ none}) {X : J → SSet.{u}}
    {B Y : SSet.{u}} {θ : ∀ j, member p (color (σ j).1) ⟶ X j}
    (hθ : ∀ j, SSet.PreservesSmallColimits.{w} (θ j)) {κ : Y ⟶ member p c}
    (hκ : SSet.PreservesSmallColimits.{w} κ) {μ : piSSet X ⟶ Y}
    (hμ : PreservesColimitsSeparately.{w} μ) {F : B ⟶ Y} {T : ∀ j, B ⟶ X j}
    (hF : AreNaturallyEquivalent F (piSSetLift T ≫ μ))
    (N : (fibre p (nerveEquiv.symm d) : SSet.{u}) ⟶ B)
    (hH : AreNaturallyEquivalent H (N ≫ F ≫ κ))
    (hT : ∀ j, AreNaturallyEquivalent (N ≫ T j) (G (σ j).1 ≫ θ j)) : IsOperation.{w} p G h H := by
  classical
  have : Quasicategory (member p c) := quasicategory_fibre _ _
  let r : ∀ j, piSSet (fun z : {z : d.Pos // Hom.pos h z ≠ none} => member p (color z.1)) ⟶ X j :=
    fun j => piSSetProj (σ j) ≫ θ j
  refine ⟨piSSetLift r ≫ μ ≫ κ, preservesColimitsSeparately_lift_comp r (fun i x => ?_) σ.symm
    (fun i x => ?_) fun i x j hj => ?_, ?_⟩
  · rw [← Category.assoc]
    exact PresentableObj.preservesSmallColimits_comp (hμ i x) hκ
  · obtain ⟨j, rfl⟩ := σ.surjective i
    rw [σ.symm_apply_apply]
    refine (congrArg SSet.PreservesSmallColimits.{w} ?_).mpr (hθ j)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ θ j) (piSSetInsert_proj_self (σ j) x)).trans (Category.id_comp _))
  · refine ⟨(θ j).app _ (x (σ j) fun h => hj (σ.eq_symm_apply.2 h)), ?_⟩
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ θ j) (piSSetInsert_proj_of_ne i x _)).trans (SSet.const_comp _ _))
  · have h₁ := (hF.comp_right κ).comp_left N
    have h₂ := (AreNaturallyEquivalent.piSSet_lift hT).comp_right (μ ≫ κ)
    exact hH.trans (h₁.trans h₂)

/-- The part in the algebra of the objects of the family over a set with some marks. -/
abbrev algebraAt (hv : v ≫ q = p ≫ nerveMap collapse) (d : PartlyMarked.{u} ι) :
    (fibre p (nerveEquiv.symm d) : SSet.{u}) ⟶ fibre q (NFin.pt d.card) :=
  fibreMapOver (nerveMap collapse) v hv (nerveEquiv.symm d)

/-- The transports of the family are those of the algebra. -/
theorem areNaturallyEquivalent_algebraAt (hq : IsCoCartesianFibration q)
    (hv : v ≫ q = p ≫ nerveMap collapse)
    (hvc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (v.app _ e))
    {d d' : PartlyMarked.{u} ι} (φ : d ⟶ d')
    {F : (fibre p (nerveEquiv.symm d) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm d')}
    (hF : IsAssociatedFunctor p (nerve.edgeMk φ) F)
    {G : (fibre q (NFin.pt d.card) : SSet.{u}) ⟶ fibre q (NFin.pt d'.card)}
    (hG : IsAssociatedFunctor q (nerve.edgeMk (collapse.map φ)) G) :
    AreNaturallyEquivalent (F ≫ algebraAt hv d') (algebraAt hv d ≫ G) := by
  refine areNaturallyEquivalent_comp_fibreMapOver hq (nerveMap collapse) v hv hvc hF ?_
  obtain ⟨h, hh, h₀, h₁⟩ := hG
  have e : ((nerve.edgeMk φ).map (nerveMap collapse)).edge =
      (nerve.edgeMk (collapse.map φ)).edge := nerveMap_app_mk₁ _ _
  exact ⟨h, e ▸ hh, h₀, h₁⟩

/-- Forgetting all points but an ordinary one. -/
theorem collapse_map_single {d : PartlyMarked.{u} ι} (i : Fin d.card) :
    collapse.map (single (.inl i : d.Pos)) = FinPtd.rho.{u} d.card i := by
  funext (j : Fin d.card)
  change MarkedPos.elem? (if j = i then MarkedPos.elem (0 : Fin 1) else MarkedPos.base) =
    if j = i then some (0 : Fin 1) else none
  split_ifs <;> rfl

/-- Over the sets without marks the family is the algebra. -/
theorem exists_algebraAt_iso (hv : v ≫ q = p ≫ nerveMap collapse)
    (sqV : IsPullback iV q p (nerveMap ofPointed)) (hiV : iV ≫ v = 𝟙 V) (n : ℕ) :
    ∃ θ : (fibre q (NFin.pt n) : SSet.{u}) ≅
        fibre p (nerveEquiv.symm ((ofPointed (ι := ι)).obj (FinPtd.of.{u} n))),
      θ.inv = algebraAt hv (ofPointed.obj (FinPtd.of.{u} n)) := by
  obtain ⟨θ, hθ⟩ := exists_fibre_iso_of_isPullback sqV (s := NFin.pt n)
    (v := nerveEquiv.symm (ofPointed.obj (FinPtd.of.{u} n))) rfl
  refine ⟨θ, (cancel_epi θ.hom).1 (θ.hom_inv_id.trans ?_)⟩
  refine (cancel_mono (fibre q (NFin.pt n)).ι).1 ?_
  refine Eq.symm ((Category.assoc _ _ _).trans
    ((congrArg (θ.hom ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v) hθ).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hiV).trans ?_)))
  rw [Category.comp_id, Category.id_comp]

/-- The points that a map to one ordinary point keeps. -/
def keptOrdinary {d : PartlyMarked.{u} ι} (h : d ⟶ one.{u} none) :
    {i : Fin d.card // (h.toFun i).elem? = some (0 : Fin 1)} ≃
      {z : d.Pos // Hom.pos h z ≠ none} :=
  Equiv.ofBijective (fun i => ⟨.inl i.1, fun h' => by
    have hi := i.2
    rw [toFun_eq_map_pos, h'] at hi
    cases hi⟩) (by
    refine ⟨fun i j hij => Subtype.ext (Sum.inl_injective (congrArg Subtype.val hij)), ?_⟩
    rintro ⟨i | ⟨b, hb⟩, hz⟩
    · refine ⟨⟨i, ?_⟩, rfl⟩
      rcases hh : h.toFun i with _ | b | j
      · rw [toFun_eq_map_pos, Option.map_eq_none_iff] at hh
        exact (hz hh).elim
      · exact (h.mem_marks i b hh).elim
      · exact congrArg some (Subsingleton.elim (α := Fin 1) _ _)
    · exact (hz (pos_inr_of_notMem h hb (Set.notMem_empty b))).elim)

/-- The functor at a map to an ordinary point multiplies the objects of the algebra at the points
that it keeps. -/
theorem isOperation_none (hq : IsSymmetricMonoidal q)
    (hV : (⟨V, q, hq⟩ : SymmetricMonoidalInfinityCategory.{u}).IsPresentablySymmetricMonoidal.{w})
    (hp : IsCoCartesianFibration p) (hv : v ≫ q = p ≫ nerveMap collapse)
    (hvc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (v.app _ e))
    (sqV : IsPullback iV q p (nerveMap ofPointed)) (hiV : iV ≫ v = 𝟙 V)
    {d : PartlyMarked.{u} ι} (h : d ⟶ one.{u} none)
    {H : (fibre p (nerveEquiv.symm d) : SSet.{u}) ⟶ member p none}
    (hH : IsAssociatedFunctor p (nerve.edgeMk h) H)
    {G : ∀ z : d.Pos, (fibre p (nerveEquiv.symm d) : SSet.{u}) ⟶ member p (color z)}
    (hG : IsMembers p G) : IsOperation.{w} p G h H := by
  classical
  have hc := hq.isCoCartesianFibration
  obtain ⟨θ, hθ⟩ := exists_algebraAt_iso hv sqV hiV 1
  choose G' hG' using fun i => IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (NFin.rho.{u} d.card i)
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (nerve.edgeMk (collapse.map h))
  obtain ⟨μ, hμ, hFμ⟩ := SymmetricMonoidalInfinityCategory.exists_product hV hG' hF
    (κ := {i : Fin d.card // (h.toFun i).elem? = some (0 : Fin 1)}) Subtype.val_injective
    fun i => ⟨fun hi => ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
  have h₁ := areNaturallyEquivalent_algebraAt hc hv hvc h hH hF
  have := hc.1
  have hQ : Quasicategory (fibre q (NFin.pt 1) : SSet.{u}) := quasicategory_fibre _ _
  have hi (i : Fin d.card) : AreNaturallyEquivalent (G (.inl i) ≫ algebraAt hv (one none))
      (algebraAt hv d ≫ G' i) :=
    areNaturallyEquivalent_algebraAt hc hv hvc (single (.inl i : d.Pos)) (hG (.inl i))
      ((congrArg (fun β => IsAssociatedFunctor q (nerve.edgeMk β) (G' i))
        (collapse_map_single i)).mpr (hG' i))
  have := hp.1
  have hQ' : Quasicategory (fibre p (nerveEquiv.symm ((ofPointed (ι := ι)).obj (FinPtd.of.{u} 1))) :
    SSet.{u}) := quasicategory_fibre _ _
  have hθ' : IsEquivalence θ.hom := isEquivalence_of_isIso _
  have hθ'' : IsEquivalence θ.inv := isEquivalence_of_isIso _
  refine IsOperation.of_members (keptOrdinary h) (θ := fun _ => algebraAt hv (one none))
    (κ := θ.hom) (fun _ => ?_) hθ'.preservesSmallColimits hμ hFμ (algebraAt hv d) ?_
    fun j => (hi j.1).symm
  · exact (congrArg SSet.PreservesSmallColimits.{w} hθ).mp hθ''.preservesSmallColimits
  · refine (congrArg (AreNaturallyEquivalent · _) ?_).mp (h₁.comp_right θ.hom)
    exact (congrArg (fun φ => (H ≫ φ) ≫ θ.hom) hθ.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (H ≫ ·) θ.inv_hom_id).trans (Category.comp_id _)))

section Marked

variable {M : SSet.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V} {a : ι} {i : M ⟶ E}

/-- All marks but `a` are lost. -/
def loseOthers {d : PartlyMarked.{u} ι} (h : d ⟶ one.{u} (some a)) :
    d ⟶ (ofMark a).obj (MarkedFin.of.{u} d.card) :=
  ⟨MarkedPos.elem, h.marks_le, fun _ _ h => by cases h⟩

/-- The part of a map to one marked point on the ordinary points. -/
def restMap {d : PartlyMarked.{u} ι} (h : d ⟶ one.{u} (some a)) :
    MarkedFin.of.{u} (ι := Unit) d.card ⟶ MarkedFin.of 0 :=
  fun i => (h.toFun i).relabel fun _ => some ()

/-- A map to one marked point loses the other marks first. -/
theorem loseOthers_restMap {d : PartlyMarked.{u} ι} (h : d ⟶ one.{u} (some a)) :
    loseOthers h ≫ (ofMark a).map (restMap h) = h := by
  refine Hom.ext (funext fun i => ?_)
  change ((h.toFun i).relabel fun _ => some ()).relabel (fun _ => some a) = h.toFun i
  rcases hh : h.toFun i with _ | b | j
  · rfl
  · obtain rfl : b = a := h.mem_marks i b hh
    rfl
  · exact j.elim0

/-- The points that a map to one marked point keeps: the mark and ordinary points. -/
def keptMarked {d : PartlyMarked.{u} ι} (h : d ⟶ one.{u} (some a)) :
    Option {i : Fin d.card // restMap h i = MarkedPos.marked ()} ≃
      {z : d.Pos // Hom.pos h z ≠ none} :=
  Equiv.ofBijective (fun o => match o with
    | none => ⟨.inr ⟨a, h.marks_le rfl⟩, fun h' => by
      rw [pos_inr_of_mem h _ (Set.mem_singleton a)] at h'
      cases h'⟩
    | some i => ⟨.inl i.1, fun h' => by
      have hi : (h.toFun i.1).relabel _ = _ := i.2
      rw [toFun_eq_map_pos, h'] at hi
      cases hi⟩) (by
    refine ⟨?_, ?_⟩
    · rintro (_ | i) (_ | j) hij
      · rfl
      · cases congrArg Subtype.val hij
      · cases congrArg Subtype.val hij
      · exact congrArg some (Subtype.ext (Sum.inl_injective (congrArg Subtype.val hij)))
    · rintro ⟨i | ⟨b, hb⟩, hz⟩
      · refine ⟨some ⟨i, ?_⟩, rfl⟩
        change (h.toFun i).relabel _ = _
        rcases hh : h.toFun i with _ | b | j
        · rw [toFun_eq_map_pos, Option.map_eq_none_iff] at hh
          exact (hz hh).elim
        · rfl
        · exact j.elim0
      · obtain rfl : b = a := by
          by_contra hba
          exact hz (pos_inr_of_notMem h hb hba)
        exact ⟨none, rfl⟩)

/-- The functor at a map to a marked point lets the objects of the algebra at the points that it
keeps act on the object of the module. -/
theorem isOperation_some (hq : IsSymmetricMonoidal q)
    (hV : (⟨V, q, hq⟩ : SymmetricMonoidalInfinityCategory.{u}).IsPresentablySymmetricMonoidal.{w})
    (hM : IsPresentableCommutativeModule.{w} q s r)
    (hp : IsCoCartesianFibration p) (hv : v ≫ q = p ≫ nerveMap collapse)
    (hvc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (v.app _ e))
    (sqV : IsPullback iV q p (nerveMap ofPointed)) (hiV : iV ≫ v = 𝟙 V)
    (sq : IsPullback i s p (nerveMap (ofMark a))) (hi : i ≫ v = r)
    {d : PartlyMarked.{u} ι} (h : d ⟶ one.{u} (some a))
    {H : (fibre p (nerveEquiv.symm d) : SSet.{u}) ⟶ member p (some a)}
    (hH : IsAssociatedFunctor p (nerve.edgeMk h) H)
    {G : ∀ z : d.Pos, (fibre p (nerveEquiv.symm d) : SSet.{u}) ⟶ member p (color z)}
    (hG : IsMembers p G) : IsOperation.{w} p G h H := by
  classical
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have := hp.1
  have := hM.1.isCoCartesianFibration.1
  have hQ (x : PartlyMarked.{u} ι) : Quasicategory (fibre p (nerveEquiv.symm x) : SSet.{u}) :=
    quasicategory_fibre _ _
  have hQ' (n : ℕ) : Quasicategory (fibre q (NFin.pt n) : SSet.{u}) := quasicategory_fibre _ _
  have hQs (n : ℕ) : Quasicategory (fibre s (NMarked.pt n) : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨θ, hθ⟩ := exists_algebraAt_iso hv sqV hiV 1
  choose G' hG' using fun i => IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (NFin.rho.{u} d.card i)
  -- the part over the sets with the one mark `a`
  let P (n : ℕ) : PartlyMarked.{u} ι := (ofMark a).obj (MarkedFin.of.{u} n)
  obtain ⟨ψ, hψ⟩ := exists_fibre_iso_of_isPullback sq (s := NMarked.pt d.card)
    (v := nerveEquiv.symm (P d.card)) rfl
  obtain ⟨ψ₀, hψ₀⟩ := exists_fibre_iso_of_isPullback sq (s := NMarked.pt 0)
    (v := nerveEquiv.symm (P 0)) rfl
  obtain ⟨L, hL⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp
    (nerve.edgeMk (loseOthers h))
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp
    (nerve.edgeMk ((ofMark a).map (restMap h)))
  let k : MarkedFin.of.{u} (ι := Unit) d.card ⟶ MarkedFin.of 0 := fun _ => MarkedPos.base
  obtain ⟨K, hK⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp
    (nerve.edgeMk ((ofMark a).map k))
  have hF' : IsAssociatedFunctor s (nerve.edgeMk (restMap h)) (ψ.hom ≫ F ≫ ψ₀.inv) :=
    IsAssociatedFunctor.of_isPullback_named sq _ _ (nerveMap_app_mk₁ _ _) rfl rfl hψ hψ₀ hF
  have hK' : IsAssociatedFunctor s (NMarked.forgetEdge Unit d.card) (ψ.hom ≫ K ≫ ψ₀.inv) :=
    IsAssociatedFunctor.of_isPullback_named sq _ _ (nerveMap_app_mk₁ _ _) rfl rfl hψ hψ₀ hK
  obtain ⟨μ, hμ, hFμ⟩ := hM.exists_action hq hV hG' hK' (restMap h) hF'
    (κ := {i : Fin d.card // restMap h i = MarkedPos.marked ()}) Subtype.val Subtype.val_injective
    fun i => ⟨fun hi => ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.2⟩
  let R := fibreMapOver NMarked.collapse r hM.1.comp_eq (NMarked.pt d.card)
  have hR : ψ.hom ≫ algebraAt hv (P d.card) = R := by
    refine (cancel_mono (fibre q (NFin.pt d.card)).ι).1 ((Category.assoc _ _ _).trans
      ((congrArg (ψ.hom ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v) hψ).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hi).trans ?_)))
    exact (Subcomplex.lift_ι _ _).symm
  have c₁ : ∀ {A B B' C C' : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) (e : B' ≅ B) (e' : C' ≅ C),
      (f ≫ e.inv) ≫ (e.hom ≫ g ≫ e'.inv) ≫ e'.hom = f ≫ g := fun f g e e' => by simp
  have c₂ : ∀ {A B B' C C' : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) (e : B' ≅ B) (e' : C' ≅ C),
      (f ≫ e.inv) ≫ e.hom ≫ g ≫ e'.inv = (f ≫ g) ≫ e'.inv := fun f g e e' => by simp
  have c₃ : ∀ {A B B' C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) (e : B' ≅ B),
      (f ≫ e.inv) ≫ e.hom ≫ g = f ≫ g := fun f g e => by simp
  have h₃ : AreNaturallyEquivalent ((L ≫ ψ.inv) ≫ R) (algebraAt hv d) := by
    refine (congrArg₂ AreNaturallyEquivalent ?_ (Category.comp_id _)).mp
      (areNaturallyEquivalent_algebraAt hc hv hvc (loseOthers h) hL (G := 𝟙 _) ?_)
    · exact (c₃ L (algebraAt hv (P d.card)) ψ).symm.trans (congrArg ((L ≫ ψ.inv) ≫ ·) hR)
    · exact (congrArg (fun f => IsAssociatedFunctor q f (𝟙 (fibre q (NFin.pt d.card) : SSet.{u})))
        (nerve.edgeMk_id (FinPtd.of.{u} d.card))).mpr (isAssociatedFunctor_id hc _)
  have h₄ (j : Fin d.card) : AreNaturallyEquivalent (G (.inl j) ≫ algebraAt hv (one none))
      (algebraAt hv d ≫ G' j) :=
    areNaturallyEquivalent_algebraAt hc hv hvc (single (.inl j : d.Pos)) (hG (.inl j))
      ((congrArg (fun β => IsAssociatedFunctor q (nerve.edgeMk β) (G' j))
        (collapse_map_single j)).mpr (hG' j))
  have hG₀ : IsAssociatedFunctor p (nerve.edgeMk (loseOthers h ≫ (ofMark a).map k))
      (G (.inr ⟨a, h.marks_le rfl⟩)) := hG (.inr ⟨a, h.marks_le rfl⟩)
  let θ' : ∀ o : Option {i : Fin d.card // restMap h i = MarkedPos.marked ()},
      member p (color (keptMarked h o).1) ⟶
        (o.elim (fibre s (NMarked.pt 0) : SSet.{u}) fun _ => (fibre q (NFin.pt 1) : SSet.{u})) :=
    fun o => match o with
      | none => ψ₀.inv
      | some _ => algebraAt hv (one none)
  refine IsOperation.of_members (keptMarked h) (θ := θ') (κ := ψ₀.hom) (fun o => ?_) ?_ hμ hFμ
    (L ≫ ψ.inv) ?_ fun o => ?_
  · rcases o with _ | j
    · exact (isEquivalence_of_isIso ψ₀.inv).preservesSmallColimits
    · exact (congrArg SSet.PreservesSmallColimits.{w} hθ).mp
        (isEquivalence_of_isIso θ.inv).preservesSmallColimits
  · exact (isEquivalence_of_isIso ψ₀.hom).preservesSmallColimits
  · exact (congrArg (AreNaturallyEquivalent H) (c₁ L F ψ ψ₀)).mpr
      (IsAssociatedFunctor.areNaturallyEquivalent_comp hp (loseOthers_restMap h) hL hF hH).symm
  · rcases o with _ | j
    · exact (congrArg (AreNaturallyEquivalent · (G (.inr ⟨a, h.marks_le rfl⟩) ≫ ψ₀.inv))
        (c₂ L K ψ ψ₀)).mpr
          ((IsAssociatedFunctor.areNaturallyEquivalent_comp hp rfl hL hK hG₀).comp_right ψ₀.inv)
    · exact (h₃.comp_right (G' j.1)).trans (h₄ j.1).symm

end Marked

end InfinityCat.PartlyMarked
