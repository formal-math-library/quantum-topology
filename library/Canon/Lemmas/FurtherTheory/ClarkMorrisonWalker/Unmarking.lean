/-
The marks of a smoothing removed by cylinders.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ComponentEuler
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CylinderIso

/-!
# Smoothings without their marks

The marks of a smoothing with a potential cancel in pairs.  The caps that cancel them make up
cylinders to circles without marks, and the cups make up cylinders back along the same circles.  The
two composites are units.

## Main results

* `ClarkMorrisonWalker.PairCancel.upperComp_cup_eq_iff`: a cup leads back along its cap.
* `ClarkMorrisonWalker.exists_unmark`: the cylinders to circles without marks and back.
-/

noncomputable section

namespace ClarkMorrisonWalker

open CategoryTheory Sum DisorientedSurface DisCob

namespace PairCancel

open SeamTurn

variable {S : DisorientedSmoothing} (x : S.Source × Bool) (hx : (S.interval x).2 = x.2)

/-- The circle of the smoothing along a region of a half of the turn. -/
def halfCycle : S.Circle ⊕ Merged x → S.EndCycle :=
  Sum.elim (fun c => Quot.mk _ (inl c)) fun y => Quot.mk _ (inr (inl y.1.1))

/-- The strip on a side of a mark runs along the circle of the mark. -/
theorem halfCycle_stripOf (m : S.Mark) (i : Bool) :
    halfCycle x (inr (merge x (stripOf m i))) = Quot.mk _ (inr m) := by
  have h : halfCycle x (inr (merge x (stripOf m i))) = Quot.mk _ (inr (inl (stripOf m i).1)) := by
    unfold merge
    split_ifs with h
    · rw [h, S.mk_interval_symm]
      exact (S.mk_interval x).symm
    · rfl
  refine h.trans ?_
  rcases m with s | t
  exacts [rfl, S.mk_interval_symm (t, i)]

/-- The circle along a component of the cap. -/
def capCycle : (cap x hx).Component → S.EndCycle :=
  Quot.lift (halfCycle x) (by
    rintro _ _ ⟨z, rfl, rfl⟩
    exact (halfCycle_stripOf x z.1 true).trans (halfCycle_stripOf x z.1 false).symm)

/-- The circle along a component of the cup. -/
def cupCycle : (cup x hx).Component → S.EndCycle :=
  Quot.lift (halfCycle x) (by
    rintro _ _ ⟨z, rfl, rfl⟩
    exact (halfCycle_stripOf x z.1 true).trans (halfCycle_stripOf x z.1 false).symm)

theorem capCycle_lowerComp (c : S.EndCycle) : capCycle x hx ((cap x hx).lowerComp c) = c := by
  induction c using Quot.ind with | mk p => ?_
  rcases p with c | m
  · rfl
  · refine (congrArg (halfCycle x ∘ inr) (merge_lowerSeam x hx m true)).trans ?_
    exact halfCycle_stripOf x m true

theorem cupCycle_upperComp (c : S.EndCycle) : cupCycle x hx ((cup x hx).upperComp c) = c := by
  induction c using Quot.ind with | mk p => ?_
  rcases p with c | m
  · rfl
  · refine (congrArg (halfCycle x ∘ inr) (merge_upperSeam x hx m true)).trans ?_
    exact halfCycle_stripOf x m true

theorem capCycle_upperComp (c : (cancel x hx).EndCycle) :
    capCycle x hx ((cap x hx).upperComp c) = cupCycle x hx ((cup x hx).lowerComp c) := by
  induction c using Quot.ind with | mk p => ?_
  rcases p with (c | c) | m <;> rfl

/-- The cup leads back along the cylinders of the cap. -/
theorem upperComp_cup_eq_iff (c : S.EndCycle) (e : (cancel x hx).EndCycle) :
    (cup x hx).upperComp c = (cup x hx).lowerComp e ↔
      (cap x hx).lowerComp c = (cap x hx).upperComp e := by
  have h₁ : ∀ k, (cap x hx).lowerComp (capCycle x hx k) = k := fun k => by
    obtain ⟨c, rfl⟩ := (connects_cap x hx).lower k
    rw [capCycle_lowerComp]
  have h₂ : ∀ k, (cup x hx).upperComp (cupCycle x hx k) = k := fun k => by
    obtain ⟨c, rfl⟩ := (connects_cup x hx).upper k
    rw [cupCycle_upperComp]
  constructor <;> intro h
  · rw [← h₁ ((cap x hx).upperComp e), capCycle_upperComp, ← h, cupCycle_upperComp]
  · rw [← h₂ ((cup x hx).lowerComp e), ← capCycle_upperComp, ← h, capCycle_lowerComp]

end PairCancel

open PairCancel

section cycles

variable {S T : DisorientedSmoothing} {f : DisorientedSurface S T} (hf : f.Connects)
  (hχ : f.eulerChar = 0)

/-- The circles at the two ends of a cylinder are on it. -/
theorem DisorientedSurface.Connects.upperComp_cycleEquiv (c : S.EndCycle) :
    f.upperComp (hf.cycleEquiv hχ c) = f.lowerComp c :=
  (Equiv.ofBijective _ (hf.bijective hχ).2).apply_symm_apply _

theorem DisorientedSurface.Connects.lowerComp_cycleEquiv_symm (e : T.EndCycle) :
    f.lowerComp ((hf.cycleEquiv hχ).symm e) = f.upperComp e := by
  rw [← hf.upperComp_cycleEquiv hχ, Equiv.apply_symm_apply]

end cycles

/-- Each component of cylinders has Euler characteristic zero. -/
theorem DisorientedSurface.IsCylinders.componentEuler_eq_zero {S T : DisorientedSmoothing}
    {f : DisorientedSurface S T} (h : f.IsCylinders) (k : f.Component) :
    f.componentEuler k = 0 := by
  classical
  let _ : Fintype f.Component := Fintype.ofFinite _
  have hle : ∀ k, f.componentEuler k ≤ 0 := fun k => by
    obtain ⟨e, he⟩ := h.lower k
    obtain ⟨e', he'⟩ := h.upper k
    have h₂ : 1 < Nat.card {c // f.endComp c = k} := Finite.one_lt_card_iff_nontrivial.2
      ⟨⟨.inl e, he⟩, ⟨.inr e', he'⟩, fun h => Sum.inl_ne_inr (congrArg Subtype.val h)⟩
    have := f.componentEuler_add_le (k := k)
    omega
  exact (Finset.sum_eq_zero_iff_of_nonpos fun k _ => hle k).1
    (f.sum_componentEuler.trans h.euler) k (Finset.mem_univ k)

/-- The product of circles without marks consists of cylinders. -/
theorem DisorientedSurface.isCylinders_product_circles (S : DisorientedSmoothing) [IsEmpty S.Source]
    [IsEmpty S.Sink] : (product S).IsCylinders where
  lower := by
    rintro ⟨c | x⟩
    exacts [⟨Quot.mk _ (inl c), rfl⟩, isEmptyElim x.1]
  upper := by
    rintro ⟨c | x⟩
    exacts [⟨Quot.mk _ (inl c), rfl⟩, isEmptyElim x.1]
  dots _ := rfl
  euler := by
    rw [eulerChar_eq_finsum]
    refine finsum_eq_zero_of_forall_eq_zero ?_
    rintro (c | x)
    exacts [rfl, isEmptyElim x.1]

/-- **The marks of a smoothing with a potential can be removed**: cylinders lead to circles without
marks, and cylinders lead back along them, which undoes the first up to a unit. -/
theorem exists_unmark {S : DisorientedSmoothing} (hS : HasPotential S) {R : Type} [CommRing R]
    (ω : Rˣ) : ∃ (U : DisorientedSmoothing) (_ : IsEmpty U.Source) (_ : IsEmpty U.Sink)
      (E : DisorientedSurface S U) (E' : DisorientedSurface U S), E.IsCylinders ∧ E'.IsCylinders ∧
        (∀ c e, E'.upperComp c = E'.lowerComp e ↔ E.lowerComp c = E.upperComp e) ∧
          ∃ u : Rˣ, (ofSurface E : (of S : DisCob R ω) ⟶ of U) ≫ ofSurface E' = (u : R) • 𝟙 _ ∧
            (ofSurface E' : (of U : DisCob R ω) ⟶ of S) ≫ ofSurface E = (u : R) • 𝟙 _ := by
  induction hn : Nat.card S.Source using Nat.strong_induction_on generalizing S with | _ n ih => ?_
  rcases isEmpty_or_nonempty S.Source with hS₀ | hS₀
  · have : IsEmpty S.Sink := ⟨fun t => hS₀.elim (S.interval.symm (t, true)).1⟩
    have h := isCylinders_product_circles S
    refine ⟨S, hS₀, this, product S, product S, h, h, fun c e => ?_, 1, ?_⟩
    · have e₁ : ∀ c, (product S).upperComp c = (product S).lowerComp c := by
        rintro ⟨c | s | t⟩
        exacts [rfl, isEmptyElim s, isEmptyElim t]
      rw [e₁, e₁]
    · rw [ofSurface_product]
      simp
  · obtain ⟨x, hx⟩ := hS.exists_interval
    have less : Nat.card (cancel x hx).Source < n :=
      hn ▸ Finite.card_subtype_lt (x := x.1) fun h => h rfl
    obtain ⟨U, h₁, h₂, E, E', hE, hE', hk, u, hu, hu'⟩ := ih _ less (hS.cancel x hx) rfl
    have hf : (cap x hx).IsCylinders := ⟨connects_cap x hx, fun _ => rfl, eulerChar_cap x hx⟩
    have hg : (cup x hx).IsCylinders := ⟨connects_cup x hx, fun _ => rfl, eulerChar_cup x hx⟩
    refine ⟨U, h₁, h₂, (cap x hx).comp E, E'.comp (cup x hx), hf.comp hE, hE'.comp hg,
      fun c e => ?_, ?_⟩
    · have e₁ : (hg.cycleEquiv hg.euler).symm c = hf.cycleEquiv hf.euler c := by
        refine (hf.bijective hf.euler).2.1 ?_
        rw [hf.upperComp_cycleEquiv, ← (upperComp_cup_eq_iff x hx _ _).1
          (hg.lowerComp_cycleEquiv_symm hg.euler c).symm]
      refine (hg.endComp_comp_eq_iff_above E' hg.euler (inr c) (inl e)).trans
        (Iff.trans ?_ (hf.endComp_comp_eq_iff E hf.euler (inl c) (inr e)).symm)
      exact (hk _ _).trans (by rw [e₁]; rfl)
    · let v : Rˣ := if x.2 then ω⁻¹ else ω
      have h₃ : (ofSurface (cap x hx) : (of S : DisCob R ω) ⟶ of _) ≫ ofSurface (cup x hx) =
          ((v⁻¹ : Rˣ) : R) • 𝟙 _ := by
        rw [← (cancelIso x hx (R := R) (ω := ω)).hom_inv_id]
        show _ = _ • (ofSurface (cap x hx) ≫ ((v : R) • ofSurface (cup x hx)))
        rw [Linear.comp_smul, smul_smul, Units.inv_mul, one_smul]
      have h₄ : (ofSurface (cup x hx) : (of _ : DisCob R ω) ⟶ of S) ≫ ofSurface (cap x hx) =
          ((v⁻¹ : Rˣ) : R) • 𝟙 _ := by
        rw [← (cancelIso x hx (R := R) (ω := ω)).inv_hom_id]
        show _ = _ • (((v : R) • ofSurface (cup x hx)) ≫ ofSurface (cap x hx))
        rw [Linear.smul_comp, smul_smul, Units.inv_mul, one_smul]
      refine ⟨u * v⁻¹, ?_, ?_⟩
      · rw [← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _),
          ← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _), Category.assoc,
          ← Category.assoc (ofSurface E), hu, Linear.smul_comp, Category.id_comp,
          Linear.comp_smul, h₃, smul_smul, Units.val_mul]
      · rw [← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _),
          ← SplitSlide.ofSurface_comp (IsHomeomorphic.rfl' _), Category.assoc,
          ← Category.assoc (ofSurface (cup x hx)), h₄, Linear.smul_comp, Category.id_comp,
          Linear.comp_smul, hu', smul_smul, Units.val_mul, mul_comm]

end ClarkMorrisonWalker
