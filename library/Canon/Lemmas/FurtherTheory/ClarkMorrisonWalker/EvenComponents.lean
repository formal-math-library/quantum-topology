/-
Closed surfaces of even genus vanish before genus three is evaluated, whatever their seams.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ComponentGenus
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.EvenGenus

/-!
# Closed surfaces of even genus with seams

A closed seam is removed by cutting a neck parallel to it; each of the two terms has a closed
component whose degree is again no multiple of four.  So a closed surface with a component of even
genus vanishes before genus three is evaluated, over any ring and for any parameter: Lemma 2.1 (3) of
Clark, Morrison and Walker.

## Main results

* `FurtherTheory.UnevaluatedGenusThree.single_mem_of_removeSeam`: a closed seam removed.
* `FurtherTheory.UnevaluatedGenusThree.single_mem_of_component`: closed surfaces.
* `FurtherTheory.UnevaluatedGenusThree.smul_single_closed_mem_iff_or`: connected closed surfaces.
-/

noncomputable section

open scoped Classical

namespace FurtherTheory.UnevaluatedGenusThree

open CategoryTheory Sum
open _root_.ClarkMorrisonWalker
open DisorientedSurface LocalPicture DotReplacement HalvedHandles DeloopBeside

variable {R : Type} [CommRing R] {ω : Rˣ} {S T : DisorientedSmoothing}

section removeSeam

variable [IsEmpty (EndMark S T)] (M : DisorientedSurface S T) (z : M.Seam)

/-- A small seam around a disc without dots is `ω`. -/
theorem single_cutAlong_sub_mem (f : M.Region → ℕ) :
    (single ((cutAlong M z).withDots fun r => r.elim 0 f) : Free.of R S ⟶ Free.of R T) -
      (ω : R) • single ((removeSeam M z).withDots f) ∈ relationSpan (relations R ω) _ _ := by
  let X := (removeSeam M z).withDots f
  let _ : IsEmpty disc.Seam := inferInstanceAs (IsEmpty PEmpty)
  let _ : Fintype disc.Region := (inferInstance : Fintype Unit)
  let _ : Fintype X.Region := Fintype.ofFinite _
  have hd : ((X.puncture fun _ : Unit => backSide M z).comp
      (disc.insertPicture T)).IsHomeomorphic X := by
    refine X.puncture_comp_isHomeomorphic _ disc (Equiv.refl _) (fun _ => rfl) id id
      (fun _ => backSide M z) (fun _ => rfl)
      (fun p => by rcases p with c | c | w <;> rfl) (fun _ => rfl) (fun k => ⟨k, rfl⟩)
      (fun _ => rfl) (fun x => ?_) fun x => ?_
    · have hn : (Nat.card {_k : Unit // backSide M z = x} : ℤ) =
          if backSide M z = x then 1 else 0 := natCard_const_eq _ x
      show X.euler x = _ + ∑ _k : Unit, if backSide M z = x then 1 else 0
      simp only [id_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Fintype.sum_unique]
      erw [hn]
      exact (sub_add_cancel _ _).symm
    · show f x = _ + ∑ _k : Unit, if backSide M z = x then 0 else 0
      simp only [id_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Fintype.sum_unique, ite_self,
        add_zero]
      rfl
  have hs := removeSeam_comp_seamDisc M z f fun _ => 0
  simp only [ite_self, add_zero] at hs
  have h := comp_mem_relationSpan (single (X.puncture fun _ : Unit => backSide M z) :
    Free.of R S ⟶ _) (glueRelation_mem (R := R) (ω := ω)
      (r := ⟨DisorientedSmoothing.ofCircles Unit,
        Finsupp.single (seamDisc true) 1 - Finsupp.single disc (ω : R)⟩) (by simp [localRelations])
      (fun _ => ne_twoDots (by simp [seamDisc]) fun e => by
        have := congrArg (fun Y => Nat.card Y.Seam) e
        simp [seamDisc, disc, discs] at this) T)
  rw [glueRelation_sub, Preadditive.comp_sub, Linear.comp_smul, single_comp hd] at h
  erw [single_comp hs] at h
  exact h

/-- A dot behind a small seam around a disc costs `ω⁻¹`. -/
theorem single_cutAlong_addDot_sub_mem (f : M.Region → ℕ) :
    (single ((cutAlong M z).withDots fun r => r.elim 1 f) : Free.of R S ⟶ Free.of R T) -
      ((ω⁻¹ : Rˣ) : R) • single ((removeSeam M z).withDots fun r =>
        f r + if r = backSide M z then 1 else 0) ∈ relationSpan (relations R ω) _ _ := by
  have h2 := removeSeam_comp_seamDisc M z f fun b => if b then 1 else 0
  have h3 := removeSeam_comp_seamDisc M z f fun b => if b then 0 else 1
  simp only [if_true, Bool.false_eq_true, if_false, ite_self, add_zero] at h2 h3
  have h := comp_mem_relationSpan (single (((removeSeam M z).withDots f).puncture fun _ : Unit =>
      backSide M z) : Free.of R S ⟶ _) (glueRelation_mem (R := R) (ω := ω)
    (r := ⟨DisorientedSmoothing.ofCircles Unit,
      Finsupp.single ((seamDisc true).withDots fun r : Bool => if r then 1 else 0) 1 -
        Finsupp.single ((seamDisc true).withDots fun r : Bool => if r then 0 else 1)
          (((ω⁻¹ : Rˣ) : R) ^ 2)⟩) (by simp [localRelations])
    (fun _ => ne_twoDots (by simp [seamDisc, DisorientedSurface.withDots]) fun e => by
      have := congrArg (fun Y => ∑ᶠ r, (Y.dots r : ℤ) * Y.euler r) e
      simp [seamDisc, DisorientedSurface.withDots, finsum_eq_sum_of_fintype] at this) T)
  rw [glueRelation_sub, Preadditive.comp_sub, Linear.comp_smul] at h
  erw [single_comp h2, single_comp h3] at h
  have h' := single_cutAlong_sub_mem (R := R) (ω := ω) M z fun r =>
    f r + if r = backSide M z then 1 else 0
  convert add_mem h (Submodule.smul_mem _ (((ω⁻¹ : Rˣ) : R) ^ 2) h') using 1
  rw [smul_sub, smul_smul, pow_two, mul_assoc, Units.inv_mul, mul_one]
  abel

/-- **A closed seam removed**: the surface vanishes if the surface without the seam does with one dot
more on either side of it. -/
theorem single_mem_of_removeSeam
    (hb : (single ((removeSeam M z).addDot (backSide M z)) : Free.of R S ⟶ Free.of R T) ∈
      relationSpan (relations R ω) _ _)
    (hf : (single ((removeSeam M z).addDot (fringeSide M z)) : Free.of R S ⟶ Free.of R T) ∈
      relationSpan (relations R ω) _ _) :
    (single M : Free.of R S ⟶ Free.of R T) ∈ relationSpan (relations R ω) _ _ := by
  let X := cutAlong M z
  let _ : Fintype M.Region := Fintype.ofFinite _
  let _ : Fintype X.Region := (inferInstance : Fintype (Option M.Region))
  have hsum : ∀ {α : Type} [AddCommMonoid α] (g : Option M.Region → α) (r : M.Region),
      (∑ x : Option M.Region, if x.getD (fringeSide M z) = r then g x else 0) =
        (if fringeSide M z = r then g none else 0) + g (some r) := by
    intro α _ g r
    rw [Fintype.sum_option]
    simp
  obtain ⟨f, hM, hA, hB⟩ := exists_neckCut (X := X) (M := M) none (some (fringeSide M z))
    (Equiv.refl _) (fun m => isEmptyElim m) (fun r => r.getD (fringeSide M z)) some (fun _ => rfl)
    (fun p => by
      show (cutRegionAt M z p).getD _ = _
      refine Eq.trans ?_ (congrArg M.regionOf
        (show p = Sum.map id (Sum.map id (Prod.map id id)) p by rcases p with c | c | w <;> rfl))
      unfold cutRegionAt
      split_ifs with h
      · rw [h]; rfl
      · rfl) rfl
    (fun r => by rcases r with _ | r; exacts [.inr ⟨.inl rfl, .inr rfl⟩, .inl rfl])
    (fun r => by
      refine Eq.trans ?_ (congrArg (· - _) (hsum X.euler r)).symm
      show M.euler r = (if fringeSide M z = r then (1 : ℤ) else 0) +
        (M.euler r + if r = fringeSide M z then 1 else 0) - if fringeSide M z = r then 2 else 0
      simp only [eq_comm (a := fringeSide M z)]
      split_ifs <;> ring)
    fun r => by
      refine Eq.trans ?_ (hsum X.dots r).symm
      show M.dots r = (if fringeSide M z = r then 0 else 0) + M.dots r
      simp
  have h := comp_glue_mem (T := T) (mem_relations_neck (R := R) (ω := ω)) (single f)
  rw [show glueRelation T (neck : LocalCombination R) =
      single (tube.insertPicture T) - single (dottedFirst.insertPicture T) -
        single (dottedSecond.insertPicture T) from by
      simp only [glueRelation, neck, Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
      rfl, Preadditive.comp_sub, Preadditive.comp_sub, single_comp hM, single_comp hA,
    single_comp hB] at h
  have hfar : X.addDot none = (cutAlong M z).withDots fun r => r.elim 1 M.dots :=
    congrArg (cutAlong M z).withDots (funext fun r => by
      rcases r with _ | r
      exacts [congrArg (0 + ·) (if_pos rfl), congrArg (M.dots r + ·) (if_neg (Option.some_ne_none _))])
  have hnear : X.addDot (some (fringeSide M z)) = (cutAlong M z).withDots fun r =>
      r.elim 0 ((removeSeam M z).addDot (fringeSide M z)).dots :=
    congrArg (cutAlong M z).withDots (funext fun r => by
      rcases r with _ | r
      · exact congrArg (0 + ·) (if_neg (Option.some_ne_none _).symm)
      · exact congrArg (M.dots r + ·) (ite_congr (propext ⟨fun h => Option.some.inj h, fun h =>
          congrArg some h⟩) (fun _ => rfl) fun _ => rfl))
  have h₁ : (single (X.addDot none) : Free.of R S ⟶ Free.of R T) ∈
      relationSpan (relations R ω) _ _ :=
    (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ hb)).1
      (hfar ▸ single_cutAlong_addDot_sub_mem M z M.dots)
  have h₂ : (single (X.addDot (some (fringeSide M z))) : Free.of R S ⟶ Free.of R T) ∈
      relationSpan (relations R ω) _ _ :=
    (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ hf)).1
      (hnear ▸ single_cutAlong_sub_mem M z ((removeSeam M z).addDot (fringeSide M z)).dots)
  exact (Submodule.sub_mem_iff_left _ h₁).1 ((Submodule.sub_mem_iff_left _ h₂).1 h)

end removeSeam

variable (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)

/-- A closed surface without seams vanishes if one of its components has even genus. -/
theorem single_mem_of_region [IsEmpty Y.Seam] (r₀ : Y.Region) {m : ℤ}
    (h : Y.euler r₀ - 2 * Y.dots r₀ = 4 * m + 2) :
    (single Y : Free.of R DisorientedSmoothing.empty ⟶ Free.of R DisorientedSmoothing.empty) ∈
      relationSpan (relations R ω) _ _ := by
  let E := DisorientedSmoothing.empty
  have hP : IsEmpty (BoundaryPiece E E Y.Seam) := ⟨fun p => by
    rcases p with c | c | z
    exacts [c.elim, c.elim, isEmptyElim z.1]⟩
  obtain ⟨g, hg⟩ := Y.exists_genus_closedSeams r₀
  rw [Nat.card_of_isEmpty, Nat.cast_zero, sub_zero] at hg
  let f := Y.eraseRegion r₀ fun p => hP.elim p
  let c : DisorientedSurface E E := Handle.connected E E g (Y.dots r₀)
  have : IsEmpty f.Seam := inferInstanceAs (IsEmpty Y.Seam)
  have : IsEmpty c.Seam := inferInstanceAs (IsEmpty PEmpty)
  have hr : ∀ a b, ¬f.RegionJoined c a b := by
    rintro a b (⟨x, -, -⟩ | ⟨x, -, -⟩)
    exacts [x.elim, x.elim PEmpty.elim PEmpty.elim]
  let q : f.Region ⊕ c.Region ≃ Quot (f.RegionJoined c) :=
    ⟨Quot.mk _, Quot.lift id fun a b h => (hr a b h).elim, fun _ => rfl, Quot.ind fun _ => rfl⟩
  let e : f.Region ⊕ c.Region ≃ Y.Region :=
    ⟨Sum.elim Subtype.val fun _ => r₀, fun r => if h : r = r₀ then inr () else inl ⟨r, h⟩, by
      rintro (r | r)
      exacts [dif_neg r.2, dif_pos rfl], fun r => by
      by_cases h : r = r₀
      · exact (congrArg (Sum.elim Subtype.val fun _ => r₀) (dif_pos h)).trans h.symm
      · exact congrArg (Sum.elim Subtype.val fun _ => r₀) (dif_neg h)⟩
  have one {A : Type} [AddCommMonoid A] (u : f.Region ⊕ c.Region → A) (x) :
      fiberSum u (Quot.mk (f.RegionJoined c)) (q x) = u x := by
    refine (finsum_eq_single _ x fun y hy => if_neg fun h => hy (q.injective h)).trans (if_pos rfl)
  have hh : (f.comp c).IsHomeomorphic Y := by
    have : IsEmpty (f.comp c).Seam :=
      ⟨fun z => Quot.inductionOn z fun z => z.elim isEmptyElim isEmptyElim⟩
    have : IsEmpty (E.Source × Bool) := ⟨fun x => x.1.elim⟩
    refine ⟨Equiv.equivOfIsEmpty _ _, q.symm.trans e, fun m => isEmptyElim ((f.comp c).seamOf m),
      fun p => hP.elim (Sum.map id (Sum.map id (Prod.map (Equiv.equivOfIsEmpty _ _) id)) p),
      q.forall_congr_right.1 fun x => ?_, q.forall_congr_right.1 fun x => ?_⟩
    · refine Eq.trans ?_ (congrArg₂ (· - ·) (one (Sum.elim f.euler c.euler) x)
        (finsum_of_isEmpty _)).symm
      rcases x with x | x
      · exact (sub_zero _).symm
      · show Y.euler r₀ = 2 - 2 * (g : ℤ) - (Nat.card PEmpty + Nat.card PEmpty : ℕ) - 0
        simp [hg]
    · refine Eq.trans ?_ (one (Sum.elim f.dots c.dots) x).symm
      rcases x with x | x <;> rfl
  rw [← single_comp (R := R) hh]
  refine comp_mem_relationSpan _ (single_connected_mem g _ ?_)
  rw [hg] at h
  rw [Nat.even_iff]
  omega

/-- The components of a closed surface have even degree. -/
theorem even_componentDegree (k : Y.Component) :
    Even (fiberSum (fun r => Y.euler r - 2 * (Y.dots r : ℤ)) Y.compOf k) := by
  let _ : Fintype Y.Region := Fintype.ofFinite _
  obtain ⟨g, hg⟩ := ClarkMorrisonWalker.exists_component_genus Y k
  have hc : IsEmpty {c // ClarkMorrisonWalker.circleComp Y c = k} :=
    ⟨fun c => c.1.elim PEmpty.elim PEmpty.elim⟩
  rw [Nat.card_of_isEmpty, Nat.cast_zero, sub_zero] at hg
  have h : fiberSum (fun r => Y.euler r - 2 * (Y.dots r : ℤ)) Y.compOf k =
      fiberSum Y.euler Y.compOf k - 2 * fiberSum (fun r => (Y.dots r : ℤ)) Y.compOf k := by
    simp only [fiberSum, finsum_eq_sum_of_fintype, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
  rw [h, hg]
  exact ⟨1 - g - fiberSum (fun r => (Y.dots r : ℤ)) Y.compOf k, by ring⟩

/-- **Lemma 2.1 (3)**: a closed surface vanishes before genus three is evaluated if one of its
components has, seams forgotten, even genus and no dots, or a degree as then. -/
theorem single_mem_of_component (k : Y.Component) {m : ℤ}
    (h : fiberSum (fun r => Y.euler r - 2 * (Y.dots r : ℤ)) Y.compOf k = 4 * m + 2) :
    (single Y : Free.of R DisorientedSmoothing.empty ⟶ Free.of R DisorientedSmoothing.empty) ∈
      relationSpan (relations R ω) _ _ := by
  induction hn : Nat.card Y.Seam generalizing Y m with
  | zero =>
    have : IsEmpty Y.Seam :=
      (Nat.card_eq_zero.1 hn).resolve_right (not_infinite_iff_finite.2 inferInstance)
    obtain ⟨r₀, rfl⟩ := Quot.exists_rep k
    have inj : Function.Injective Y.compOf := fun r r' e =>
      congrArg (Quot.lift id fun a b (h : Y.Adjacent a b) => isEmptyElim h.choose) e
    have e : fiberSum (fun r => Y.euler r - 2 * (Y.dots r : ℤ)) Y.compOf (Y.compOf r₀) =
        Y.euler r₀ - 2 * (Y.dots r₀ : ℤ) :=
      (finsum_eq_single _ r₀ fun r hr => if_neg fun e => hr (inj e)).trans (if_pos rfl)
    exact single_mem_of_region Y r₀ (e.symm.trans h)
  | succ n ih =>
    let _ : Fintype Y.Region := Fintype.ofFinite _
    obtain ⟨z⟩ : Nonempty Y.Seam := (Nat.card_pos_iff.1 (hn ▸ n.succ_pos)).1
    have hz : Nat.card {w : Y.Seam // w ≠ z} = n := by
      let _ : Fintype Y.Seam := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card] at hn ⊢
      simp [Fintype.card_subtype_compl, hn]
    have key (c : Y.Region) (hc : Y.compOf c = Y.seamComp z) :
        (single ((removeSeam Y z).addDot c) : Free.of R DisorientedSmoothing.empty ⟶
          Free.of R DisorientedSmoothing.empty) ∈ relationSpan (relations R ω) _ _ := by
      let N := (removeSeam Y z).addDot c
      let π : N.Component → Y.Component := Quot.map id fun r r' ⟨w, hw, hw'⟩ => ⟨w.1, hw, hw'⟩
      by_contra hN
      have h4 (k' : N.Component) :
          (4 : ℤ) ∣ fiberSum (fun r => N.euler r - 2 * (N.dots r : ℤ)) N.compOf k' := by
        obtain ⟨x, hx⟩ := even_componentDegree N k'
        rcases Int.even_or_odd' x with ⟨y, hy | hy⟩
        · exact ⟨y, by rw [hx, hy]; ring⟩
        · exact (hN (ih N k' (m := y) (by rw [hx, hy]; ring) hz)).elim
      have hd : (4 : ℤ) ∣ fiberSum (fiberSum (fun r => N.euler r - 2 * (N.dots r : ℤ)) N.compOf)
          π k := by
        let _ : Fintype N.Component := Fintype.ofFinite _
        rw [fiberSum, finsum_eq_sum_of_fintype]
        exact Finset.dvd_sum fun k' _ => by
          split_ifs
          exacts [h4 k', dvd_zero _]
      let _ : Fintype N.Region := (inferInstance : Fintype Y.Region)
      have one (r₁ : Y.Region) : ∑ r, (if Y.compOf r = k then if r = r₁ then (1 : ℤ) else 0 else 0) =
          if Y.compOf r₁ = k then 1 else 0 :=
        (Finset.sum_eq_single r₁ (fun r _ hr => by rw [if_neg hr, ite_self]) (by simp)).trans
          (by rw [if_pos rfl])
      have hs : fiberSum (fun r => N.euler r - 2 * (N.dots r : ℤ)) Y.compOf k = 4 * m + 2 := by
        rw [← h]
        simp only [fiberSum, finsum_eq_sum_of_fintype]
        have e : ∀ r, (if Y.compOf r = k then N.euler r - 2 * (N.dots r : ℤ) else 0) =
            (if Y.compOf r = k then Y.euler r - 2 * (Y.dots r : ℤ) else 0) +
            (if Y.compOf r = k then if r = fringeSide Y z then (1 : ℤ) else 0 else 0) +
            (if Y.compOf r = k then if r = backSide Y z then (1 : ℤ) else 0 else 0) -
            2 * (if Y.compOf r = k then if r = c then (1 : ℤ) else 0 else 0) := fun r => by
          have h₁ : N.euler r = Y.euler r + (if r = fringeSide Y z then 1 else 0) +
            if r = backSide Y z then 1 else 0 := rfl
          have h₂ : N.dots r = Y.dots r + if r = c then 1 else 0 := rfl
          rw [h₁, h₂]
          push_cast
          split_ifs <;> ring
        refine (Finset.sum_congr (s₁ := (Finset.univ : Finset Y.Region)) rfl fun r _ => e r).trans ?_
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, one, one, one, hc, Y.compOf_side, Y.compOf_side]
        ring
      rw [fiberSum_fiberSum] at hd
      change (4 : ℤ) ∣ fiberSum (fun r => N.euler r - 2 * (N.dots r : ℤ)) Y.compOf k at hd
      rw [hs] at hd
      omega
    exact single_mem_of_removeSeam Y z (key _ (Y.compOf_side z false)) (key _ (Y.compOf_side z true))

variable {Y}

/-- On a connected closed surface the degree is that of its component. -/
theorem componentDegree_eq_degree [Subsingleton Y.Component] (k : Y.Component) :
    fiberSum (fun r => Y.euler r - 2 * (Y.dots r : ℤ)) Y.compOf k = Y.degree := by
  let _ : Fintype Y.Region := Fintype.ofFinite _
  have : IsEmpty {m : EndMark DisorientedSmoothing.empty DisorientedSmoothing.empty //
    m.isEntry = true} := ⟨fun m => isEmptyElim m.1⟩
  rw [DisorientedSurface.degree, DisorientedSurface.eulerChar, Nat.card_of_isEmpty]
  simp only [fiberSum, finsum_eq_sum_of_fintype, Finset.mul_sum]
  rw [Nat.cast_zero, sub_zero, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ => if_pos (Subsingleton.elim _ _)

/-- **Lemma 2.1 (3)** for connected surfaces: a closed one whose degree is no multiple of four, as for
even genus, vanishes before genus three is evaluated. -/
theorem single_mem_of_not_dvd_degree [Subsingleton Y.Component] [Nonempty Y.Component]
    (h : ¬(4 : ℤ) ∣ Y.degree) :
    (single Y : Free.of R DisorientedSmoothing.empty ⟶ Free.of R DisorientedSmoothing.empty) ∈
      relationSpan (relations R ω) _ _ := by
  let k : Y.Component := Classical.arbitrary _
  obtain ⟨x, hx⟩ := even_componentDegree Y k
  have hd := componentDegree_eq_degree k
  refine single_mem_of_component Y k (m := (Y.degree - 2) / 4) ?_
  rw [hd]
  omega

/-- **Lemma 2.1 (2), (3)**: over the Gaussian integers at `ω = i`, before genus three is evaluated, a
connected coloured closed surface vanishes if its degree is no multiple of four, as for even genus,
and no multiple of it but zero does otherwise. -/
theorem smul_single_closed_mem_iff_or [Subsingleton Y.Component] [Nonempty Y.Component]
    (col : Y.Colouring) (c : GaussianInt) :
    c • (single Y : Free.of GaussianInt DisorientedSmoothing.empty ⟶
        Free.of GaussianInt DisorientedSmoothing.empty) ∈
      relationSpan (relations GaussianInt gaussianI) _ _ ↔ c = 0 ∨ ¬(4 : ℤ) ∣ Y.degree := by
  by_cases h : (4 : ℤ) ∣ Y.degree
  · exact (smul_single_closed_mem_iff Y h.choose_spec col c).trans (or_iff_left (not_not.2 h)).symm
  · exact iff_of_true (Submodule.smul_mem _ c (single_mem_of_not_dvd_degree h)) (.inr h)

end FurtherTheory.UnevaluatedGenusThree

end
