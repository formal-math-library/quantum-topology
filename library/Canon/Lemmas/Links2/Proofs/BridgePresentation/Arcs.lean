/-
Two families of plane arcs with the same ends, in the proofs and officially.
-/
import Canon.Lemmas.BranchedCover.BridgeModel.Proofs.LinkSet
import Canon.Published2.BridgePresentation

/-!
# Two families of plane arcs with the same ends

Officially a bridge presentation consists of parametrised arcs.  In the proofs it consists of arcs
as sets of points, with an order of their two ends.  These are the official bridge presentations up
to reparametrisation of the arcs.

## Main definitions

* `Published2.Links.BridgePresentation.arcs D`: the point sets of the arcs and their ends.

## Main results

* `Published2.Links.BridgePresentation.arcs_surjective`: every pair of families of arcs of the
  proofs comes from an official bridge presentation.
* `Published2.Links.BridgePresentation.arcs_eq_iff`: when two of them give the same arcs.
-/

open Set unitInterval BranchedCover.BridgeModel

namespace Published2.Links.BridgePresentation

variable {X : Type*} [TopologicalSpace X]

/-- An arc is the image of an injective path. -/
theorem isArc_iff {A : Set X} {p q : X} : Jordan.IsArc A p q ↔
    ∃ γ : I → X, Continuous γ ∧ Function.Injective γ ∧ range γ = A ∧ γ 0 = p ∧ γ 1 = q := by
  constructor
  · rintro ⟨γ, hc, hi, rfl, rfl, rfl⟩
    exact ⟨fun t => γ t, continuousOn_iff_continuous_domRestrict.1 hc,
      injOn_iff_injective.1 hi, range_domRestrict γ _, rfl, rfl⟩
  · rintro ⟨γ, hc, hi, rfl, rfl, rfl⟩
    refine ⟨IccExtend zero_le_one γ, hc.Icc_extend'.continuousOn, fun s hs t ht h => ?_, ?_, ?_,
      ?_⟩
    · rw [IccExtend_of_mem _ _ hs, IccExtend_of_mem _ _ ht] at h
      exact congrArg Subtype.val (hi h)
    · ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, (IccExtend_of_mem _ _ ht).symm⟩
      · rintro ⟨t, rfl⟩
        exact ⟨t, t.2, IccExtend_of_mem _ _ t.2⟩
    · exact IccExtend_of_mem _ _ (left_mem_Icc.2 zero_le_one)
    · exact IccExtend_of_mem _ _ (right_mem_Icc.2 zero_le_one)

/-- Two injective paths have the same points and the same ends exactly when they differ by an
increasing change of the parameter. -/
theorem exists_orderIso_iff [T2Space X] {γ γ' : I → X} (hγ : Continuous γ) (hγ' : Continuous γ')
    (hi : Function.Injective γ) (hi' : Function.Injective γ') :
    (range γ = range γ' ∧ γ 0 = γ' 0 ∧ γ 1 = γ' 1) ↔ ∃ f : I ≃o I, γ' = γ ∘ f := by
  constructor
  · rintro ⟨hr, h0, h1⟩
    have hc : Continuous (Equiv.ofInjective γ hi) := hγ.subtype_mk _
    let e : I ≃ₜ range γ := hc.homeoOfEquivCompactToT2
    let h : I → I := fun t => e.symm ⟨γ' t, hr ▸ mem_range_self t⟩
    have hγh (t : I) : γ (h t) = γ' t := congrArg Subtype.val (e.apply_symm_apply _)
    have hhc : Continuous h := e.symm.continuous.comp (hγ'.subtype_mk _)
    have hhi : Function.Injective h := fun s t hst => hi' (by rw [← hγh, hst, hγh])
    have hh0 : h 0 = 0 := hi ((hγh 0).trans h0.symm)
    have hh1 : h 1 = 1 := hi ((hγh 1).trans h1.symm)
    have hm : StrictMono h := hhc.strictMono_of_inj_boundedOrder
      (show h 0 ≤ h 1 by rw [hh0]; exact unitInterval.nonneg') hhi
    have hs : Function.Surjective h := fun t => by
      obtain ⟨s, hs⟩ : γ t ∈ range γ' := hr ▸ mem_range_self t
      exact ⟨s, hi ((hγh s).trans hs)⟩
    exact ⟨hm.orderIsoOfSurjective h hs, funext fun t => (hγh t).symm⟩
  · rintro ⟨f, rfl⟩
    exact ⟨(f.surjective.range_comp γ).symm, congrArg γ f.map_bot.symm, congrArg γ f.map_top.symm⟩

variable {k : ℕ}

/-- The arcs of a bridge presentation as sets of points, with their ends. -/
def arcs (D : Published2.BridgePresentation k) : BridgeData k where
  upper i := range (D.over i)
  lower i := range (D.under i)
  upperEnd i b := D.over i (if b then 1 else 0)
  lowerEnd i b := D.under i (if b then 1 else 0)
  isArc_upper i := isArc_iff.2 ⟨_, D.continuous_over i, fun _ _ h =>
    congrArg Prod.snd (@D.injective_over (i, _) (i, _) h), rfl, rfl, rfl⟩
  isArc_lower i := isArc_iff.2 ⟨_, D.continuous_under i, fun _ _ h =>
    congrArg Prod.snd (@D.injective_under (i, _) (i, _) h), rfl, rfl, rfl⟩
  disjoint_upper i j hij := disjoint_left.2 <| by
    rintro _ ⟨s, rfl⟩ ⟨t, h⟩
    exact hij (congrArg Prod.fst (@D.injective_over (j, t) (i, s) h)).symm
  disjoint_lower i j hij := disjoint_left.2 <| by
    rintro _ ⟨s, rfl⟩ ⟨t, h⟩
    exact hij (congrArg Prod.fst (@D.injective_under (j, t) (i, s) h)).symm
  ends_eq := by
    have key (γ : Fin k → I → ℂ) : range (fun e : Fin k × Bool => γ e.1 (if e.2 then 1 else 0)) =
        {z | ∃ i, z = γ i 0 ∨ z = γ i 1} := by
      ext z
      constructor
      · rintro ⟨⟨i, b⟩, rfl⟩
        cases b
        exacts [⟨i, .inl rfl⟩, ⟨i, .inr rfl⟩]
      · rintro ⟨i, rfl | rfl⟩
        exacts [⟨(i, false), rfl⟩, ⟨(i, true), rfl⟩]
    rw [key, key, D.ends_eq]

/-- Every pair of families of arcs of the proofs comes from an official bridge presentation. -/
theorem arcs_surjective : Function.Surjective (arcs (k := k)) := by
  intro E
  choose γ hγ hi hr h0 h1 using fun i => isArc_iff.1 (E.isArc_upper i)
  choose δ hδ hj hs g0 g1 using fun i => isArc_iff.1 (E.isArc_lower i)
  have hinj {A : Fin k → Set ℂ} (hA : Pairwise fun i j => Disjoint (A i) (A j))
      {γ : Fin k → I → ℂ} (hi : ∀ i, Function.Injective (γ i)) (hr : ∀ i, range (γ i) = A i) :
      Function.Injective fun p : Fin k × I => γ p.1 p.2 := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    obtain rfl : i = j := by
      by_contra hij
      exact (hA hij).ne_of_mem (hr i ▸ mem_range_self s) (hr j ▸ mem_range_self t) h
    exact congrArg _ (hi i h)
  have hends (γ : Fin k → I → ℂ) (p : Fin k → Bool → ℂ) (h0 : ∀ i, γ i 0 = p i false)
      (h1 : ∀ i, γ i 1 = p i true) :
      {z | ∃ i, z = γ i 0 ∨ z = γ i 1} = range fun e : Fin k × Bool => p e.1 e.2 := by
    ext z
    constructor
    · rintro ⟨i, rfl | rfl⟩
      exacts [⟨(i, false), (h0 i).symm⟩, ⟨(i, true), (h1 i).symm⟩]
    · rintro ⟨⟨i, b⟩, rfl⟩
      cases b
      exacts [⟨i, .inl (h0 i).symm⟩, ⟨i, .inr (h1 i).symm⟩]
  refine ⟨⟨γ, δ, hγ, hδ, hinj E.disjoint_upper hi hr, hinj E.disjoint_lower hj hs, ?_⟩, ?_⟩
  · rw [hends γ _ h0 h1, hends δ _ g0 g1, E.ends_eq]
  · obtain ⟨A, B, a, b, _, _, _, _, _⟩ := E
    have ha : (fun i b => γ i (if b then 1 else 0)) = a := funext fun i => funext fun b => by
      cases b
      exacts [h0 i, h1 i]
    have hb : (fun i b => δ i (if b then 1 else 0)) = b := funext fun i => funext fun b => by
      cases b
      exacts [g0 i, g1 i]
    obtain rfl : (fun i => range (γ i)) = A := funext hr
    obtain rfl : (fun i => range (δ i)) = B := funext hs
    subst ha hb
    rfl

/-- **Bridge presentations up to reparametrisation.**  Two official bridge presentations give the
same arcs with the same order of the ends exactly when they differ by increasing changes of the
parameters of the arcs.  So the data of the proofs are the official bridge presentations up to these
changes. -/
theorem arcs_eq_iff (D D' : Published2.BridgePresentation k) :
    arcs D = arcs D' ↔ (∀ i, ∃ f : I ≃o I, D'.over i = D.over i ∘ f) ∧
      ∀ i, ∃ f : I ≃o I, D'.under i = D.under i ∘ f := by
  have hi (D : Published2.BridgePresentation k) (i : Fin k) : Function.Injective (D.over i) :=
    fun _ _ h => congrArg Prod.snd (@D.injective_over (i, _) (i, _) h)
  have hj (D : Published2.BridgePresentation k) (i : Fin k) : Function.Injective (D.under i) :=
    fun _ _ h => congrArg Prod.snd (@D.injective_under (i, _) (i, _) h)
  simp only [← exists_orderIso_iff (D.continuous_over _) (D'.continuous_over _) (hi D _) (hi D' _),
    ← exists_orderIso_iff (D.continuous_under _) (D'.continuous_under _) (hj D _) (hj D' _)]
  constructor
  · intro h
    refine ⟨fun i => ⟨congrFun (congrArg BridgeData.upper h) i, ?_, ?_⟩, fun i =>
      ⟨congrFun (congrArg BridgeData.lower h) i, ?_, ?_⟩⟩
    exacts [congrFun (congrFun (congrArg BridgeData.upperEnd h) i) false,
      congrFun (congrFun (congrArg BridgeData.upperEnd h) i) true,
      congrFun (congrFun (congrArg BridgeData.lowerEnd h) i) false,
      congrFun (congrFun (congrArg BridgeData.lowerEnd h) i) true]
  · rintro ⟨h, g⟩
    rw [arcs, arcs]
    congr 1
    · exact funext fun i => (h i).1
    · exact funext fun i => (g i).1
    · funext i b
      cases b
      exacts [(h i).2.1, (h i).2.2]
    · funext i b
      cases b
      exacts [(g i).2.1, (g i).2.2]

end Published2.Links.BridgePresentation
