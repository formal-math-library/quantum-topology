/-
The value of a Kirby tangle with a cancelling pair.
-/
import Canon.Lemmas.Kirby.DiskValue.Directions
import Canon.Lemmas.Kirby.DiskValue.Juxtapose
import Canon.Lemmas.Kirby.DiskValue.NewHandle
import Canon.Lemmas.Kirby.DiskValue.Removal
import Canon.Lemmas.FurtherNotions.KirbyPlug.LoneStrand
import Canon.Lemmas.FurtherNotions.KirbyRoute.TrivialRibbons

/-!
# The value of a cancelling pair

## Main results

* `Kirby.DiskValue.IsRinged.exists_diff`: a closed component and a disk that it pierces alone are
  left out.
* `Kirby.DiskValue.HasArrow.of_isPair`: cancelling pairs do not change the value of a Kirby tangle.
-/

open CategoryTheory MonoidalCategory Set LatticeConjectures.Skein DefectTQFT.RT
open RibbonGraphB hiding strands
open FurtherNotions FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement FurtherNotions.RelativeHandlebody
open FurtherNotions.KirbyRoute FurtherNotions.CubeReplace Kirby.KirbyTangleCat TangleB

noncomputable section

namespace Kirby.DiskValue

section Carried

variable {V V' : Type*} [Category V] [Category V'] {T : Figure V} {Δ : Set (ℝ × ℝ × ℝ)}
  {Ω : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {X : Boundary V}

/-- What a figure with carried colours is in a cube. -/
theorem _root_.FurtherNotions.CubeReplace.MeetsIn.mapSpaceFigure {U : Figure V} (h : MeetsIn T Ω U)
    (F : V ⥤ V') : MeetsIn (mapSpaceFigure F T) Ω (mapSpaceFigure F U) := by
  rw [MeetsIn, ← mapSpaceFigure_map]
  exact ⟨(image_inter_preimage (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V =>
    (z.1, z.2.1, z.2.2.1, F.obj z.2.2.2)) T.1 {z | z.1 ∈ Ω '' Icc 0 1}).symm.trans
      (congrArg (_ '' ·) h.1), (image_inter_preimage (fun w : (unitSquare → ℝ × ℝ × ℝ) × Arrow V =>
        (w.1, F.mapArrow.obj w.2)) T.2 {w | (range w.1 ∩ Ω '' Icc 0 1).Nonempty}).symm.trans
          (congrArg (_ '' ·) h.2)⟩

/-- A window with carried colours. -/
theorem IsWindow.mapSpaceFigure (h : IsWindow T Δ Ω X) (F : V ⥤ V') :
    IsWindow (mapSpaceFigure F T) Δ Ω (mapBoundary F X) := by
  refine h.of_meetsIn (isCentred_mapBoundary F h.isCentred) ?_ ?_
  · rw [cylinder_of_pts F (A := X) rfl]
    exact h.meetsIn.mapSpaceFigure F
  · rintro _ ⟨b, hb, rfl⟩
    exact ⟨b, hb, rfl⟩

/-- A figure with coupons in windows over more colours, with another colour of one coupon. -/
theorem eq_couponed {ι : Type*} [DecidableEq ι] {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {δ : ℝ}
    {g : ι → Arrow V} (i₀ : ι) (F : V ⥤ V') (u : Arrow V') :
    ((LatticeConjectures.Skein.mapSpaceFigure F (couponed T Ω δ g)).1,
      insert (unitSquare.domRestrict (Ω i₀ ∘ slot δ), u)
        ((fun z : (unitSquare → ℝ × ℝ × ℝ) × Arrow V => (z.1, F.mapArrow.obj z.2)) ''
          ((fun i => (unitSquare.domRestrict (Ω i ∘ slot δ), g i)) '' {i₀}ᶜ))) =
      couponed (LatticeConjectures.Skein.mapSpaceFigure F T) Ω δ
        fun i => if i = i₀ then u else F.mapArrow.obj (g i) := by
  refine Prod.ext (image_inter_preimage (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V =>
    (z.1, z.2.1, z.2.2.1, F.obj z.2.2.2)) T.1 {z | z.1 ∉ ⋃ i, Ω i '' slab}) (Set.ext fun z => ?_)
  constructor
  · rintro (rfl | ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
    exacts [⟨i₀, Prod.ext rfl (if_pos rfl)⟩, ⟨i, Prod.ext rfl (if_neg hi)⟩]
  · rintro ⟨i, rfl⟩
    by_cases hi : i = i₀
    · subst hi
      exact Or.inl (Prod.ext rfl (if_pos rfl))
    · exact Or.inr ⟨_, ⟨i, hi, rfl⟩, Prod.ext rfl (if_neg hi).symm⟩

/-- The coupon in one of the windows, and the other ones. -/
theorem couponed_snd_eq_insert {ι : Type*} {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {δ : ℝ}
    {g : ι → Arrow V} {i₀ : ι} {u : Arrow V} (h : g i₀ = u) :
    (couponed T Ω δ g).2 = insert (unitSquare.domRestrict (Ω i₀ ∘ slot δ), u)
      ((fun i => (unitSquare.domRestrict (Ω i ∘ slot δ), g i)) '' {i₀}ᶜ) := by
  subst h
  refine Eq.trans ?_ (image_insert_eq (f := fun i =>
    (unitSquare.domRestrict (Ω i ∘ slot δ), g i)) (a := i₀) (s := {i₀}ᶜ))
  rw [← union_singleton, compl_union_self, image_univ]
  rfl

/-- The coupons in disjoint windows have different squares. -/
theorem ne_of_mem_image_compl {ι : Type*} {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hdisj : Pairwise fun i j => Disjoint (Ω i '' Icc 0 1) (Ω j '' Icc 0 1)) {δ : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) {i₀ : ι} (g : ι → Arrow V) :
    ∀ z ∈ (fun i => (unitSquare.domRestrict (Ω i ∘ slot δ), g i)) '' {i₀}ᶜ,
      z.1 ≠ unitSquare.domRestrict (Ω i₀ ∘ slot δ) := by
  rintro _ ⟨i, hi, rfl⟩ e
  have h0 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := by simp [unitSquare]
  exact disjoint_left.1 (hdisj hi) ⟨_, slot_mem hδ h0, rfl⟩
    ⟨_, slot_mem hδ h0, (congrFun e ⟨_, h0⟩).symm⟩

end Carried

/-- The change of coordinates of the diagrams is injective. -/
theorem injective_toCube : Function.Injective toCube := fun p q h => by
  simp only [toCube, Prod.mk.injEq] at h
  exact Prod.ext h.2.1 (Prod.ext (by linarith [h.1]) h.2.2)

attribute [local instance] KirbyValue.rightRigidCategory arrowMonoid

section Lone

variable {M : ℕ} {A B : Boundary (KirbyFeet M)} (hA : A.IsCentred) (hB : B.IsCentred)
  {E E' : Diagram A B} {T : Figure (KirbyFeet M)} {C : Set (ℝ × ℝ × ℝ)}
  {ι : Type*} {Δ : ι → Set (ℝ × ℝ × ℝ)} {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {X : ι → Boundary (KirbyFeet M)} {δ : ℝ} {g g' : ι → Arrow (KirbyFeet M)} {i₀ : ι}

/-- **A component that runs alone through a handle** is taken back. -/
theorem presentedVal_eq_of_lone (h : ∀ i, IsWindow T (Δ i) (Ω i) (X i))
    (hdisj : Pairwise fun i j => Disjoint (Ω i '' Icc 0 1) (Ω j '' Icc 0 1))
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) (hXδ : ∀ i, ∀ a ∈ (X i).pts, a.1.2 ∈ Ioo δ (1 - δ))
    (hT : ∀ z ∈ T.1, z.2.2.2 = strands 1) (hE : E.figure = couponed T Ω δ g) (hC : IsLoop T C)
    {a₀ : (ℝ × ℝ) × (ℝ × ℝ) × KirbyFeet M × Bool} (ha₀ : (X i₀).pts = {a₀})
    (hC₀ : Ω i₀ (1 / 2, a₀.1.2, 1 / 2) ∈ C)
    (hE' : E'.figure = couponed ({z ∈ T.1 | z.1 ∉ C}, ∅) Ω δ g') {j : Fin M}
    (hg₀ : g i₀ = Arrow.mk (used {j} (ringAt strand) : (strands 1 : KirbyFeet M) ⟶ strands 1))
    (hg₀' : g' i₀ = Arrow.mk (used {j} (𝟙 (𝟙_ KirbyTangleCat)) : 𝟙_ (KirbyFeet M) ⟶ 𝟙_ _))
    (hg : ∀ i ≠ i₀, ∃ n, g i = Arrow.mk (ringHom n : (strands n : KirbyFeet M) ⟶ strands n))
    (hg' : ∀ i ≠ i₀, ∃ n, g' i = Arrow.mk (ringHom n : (strands n : KirbyFeet M) ⟶ strands n)) :
    E.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
      E'.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB := by
  have hcol : ∀ r, E.colouring.ribbon r = strands 1 := fun r => by
    have h1 : (E.strand r 0, (1 * outward (E.graph.dir r)) • deriv (E.strand r) 0,
        (1 : ℝ) • E.framing r 0 + (0 : ℝ) • deriv (E.strand r) 0, E.colouring.ribbon r) ∈
          E.figure.1 := ⟨r, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [hE] at h1
    exact hT _ h1.1
  have hCi₀ : (C ∩ Ω i₀ '' Icc 0 1).Nonempty := by
    have h1 := (X i₀).mem_openSquare a₀ (ha₀.ge rfl)
    refine ⟨_, hC₀, _, ⟨⟨?_, h1.2.1.le, ?_⟩, ?_, h1.2.2.le, ?_⟩, rfl⟩ <;> norm_num
  have hZ := (hC.isThreaded h hdisj hδ hXδ hE (S := {i | i ≠ i₀}) (by simp) hCi₀).subset_or_disjoint
  obtain ⟨κ, hκ, hκr, hκ₂, hκe⟩ := exists_recoloured_of_part (D := E) (E := E') (X := strands 1)
    (Z := C) rfl hZ hcol (by
      rw [hE, hE']
      ext z
      exact ⟨fun hz => ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩, fun hz => ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩⟩) (by
      rw [hE, hE', couponed, couponed, ← range_comp, ← range_comp]
      rfl)
  rw [← KirbyValue.presentedVal_eq_of_erasedFigure_eq _ _ _ hκe]
  have hEg : ∀ d i, EqOn (E.plaque d) (Ω i ∘ slot δ) unitSquare →
      Arrow.mk (E.colouring.coupon d) = g i := fun d i hd =>
    arrow_mk_coupon_eq hdisj hδ (congrArg Prod.snd hE) hd
  have hκg : ∀ d i, EqOn (E.plaque d) (Ω i ∘ slot δ) unitSquare →
      Arrow.mk (κ.coupon d) = g' i := fun d i hd =>
    arrow_mk_coupon_eq (R := recoloured E κ hκ) hdisj hδ (hκ₂.trans (congrArg Prod.snd hE')) hd
  refine presentedVal_eq_recoloured hA hB h hdisj hδ hXδ hE hC hCi₀ (turned (plug j false 0 1)) hκ
    (fun r hr => ⟨hcol r, (hκr r).trans (if_pos hr)⟩)
    (fun r hr => ⟨hcol r, (hκr r).trans (if_neg hr)⟩)
    (fun d i hi hd => hEg d i hd ▸ hκg d i hd ▸ ⟨hg i hi, hg' i hi⟩) fun d hd ρ hρ => ?_
  rw [hEg d i₀ hd, hκg d i₀ hd, hg₀, hg₀']
  -- the ribbon of the component below the coupon and the one above it
  obtain ⟨x₀, hx₀, hax⟩ : ∃ x ∈ Ioo (0 : ℝ) 1, a₀.1.2 = δ + x * (1 - δ - δ) := by
    have h1 := hXδ i₀ a₀ (ha₀.ge rfl)
    have hw : 0 < 1 - δ - δ := by linarith [hδ.2]
    refine ⟨(a₀.1.2 - δ) / (1 - δ - δ), ⟨div_pos (by linarith [h1.1]) hw, ?_⟩, by field_simp; ring⟩
    rw [div_lt_one hw]
    linarith [h1.2]
  have hleg : ∀ top, ∃ b, E.graph.legs d top = [b] ∧ E.IsBaseAt d top b x₀ := fun top => by
    have h1 := forall₂_isLegAt h hdisj hδ hE hd (xs := [x₀]) (List.pairwise_singleton _ _).sortedLT
      (by simpa)
      (fun x _ => by
        rw [List.mem_singleton, ha₀]
        constructor
        · rintro rfl
          exact ⟨a₀, rfl, hax⟩
        · rintro ⟨_, rfl, h2⟩
          exact mul_right_cancel₀ (by linarith [hδ.2] : 1 - δ - δ ≠ 0)
            (add_left_cancel (h2.symm.trans hax))) top
    generalize E.graph.legs d top = l at h1
    cases h1 with
    | cons h2 h3 =>
      cases h3
      exact ⟨_, rfl, h2⟩
  choose b hbl hb using hleg
  have hρb : ∀ top, (b top).1 ∈ ρ.arcs := fun top => by
    rw [hρ]
    refine (hZ (b top).1).resolve_right fun h1 =>
      disjoint_left.1 h1 ⟨level (b top).2, Diagram.level_mem _, rfl⟩ ?_
    rw [(hb top).2.2, hd (Diagram.mem_unitSquare_level hx₀ top)]
    have e : slot δ (x₀, level top) = (1 / 2, a₀.1.2, 1 / 3 + level top * (2 / 3 - 1 / 3)) := by
      rw [hax]
      rfl
    rw [Function.comp_apply, e]
    exact (hC.line_mem_iff (h i₀) (ha₀.ge rfl) (by norm_num) (by cases top <;> norm_num [level])).1
      hC₀
  have hdir := fun top => snd_eq_iff_of_isBaseAt h hδ hE hd (ha₀.ge rfl) (hb top) hax
  have h₀ := hdir false
  have h₁ := hdir true
  rw [Bool.false_xor] at h₀
  rw [Bool.true_xor] at h₁
  have hb' : ∀ top e, (b top).2 = e → E.graph.legs d top = [((b top).1, e)] := fun top e h =>
    (hbl top).trans (congrArg ([·]) (Prod.ext rfl h))
  by_cases ha : a₀.2.2.2 = true
  · rw [← turned_comp_plug j false, ← plug_comp_turned j true]
    exact Route.isMoved_up (hρb false) (hρb true) (hb' _ _ (h₀.2 ha)) (hb' _ _ (h₁.2 ha)) _
  · rw [← turned_comp_plug j true, ← plug_comp_turned j false]
    have h2 := Route.isMoved_down (c := turned (plug j false 0 1)) (d := d) (hρb false) (hρb true)
      (hb' _ _ (Bool.eq_not_of_ne (mt h₀.1 ha))) (hb' _ _ (by simpa using mt h₁.1 ha))
      (turned (plug j true 0 1))
    rwa [turned_turned] at h2

end Lone

section Pair

variable {N : ℕ} {A B : Boundary (KirbyFeet N)} (hA : A.IsCentred) (hB : B.IsCentred)
  {R R' : Diagram A B} {T : Figure (KirbyFeet N)} {C : Set (ℝ × ℝ × ℝ)}
  {ι : Type*} {Δ : ι → Set (ℝ × ℝ × ℝ)} {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {X X' : ι → Boundary (KirbyFeet N)} {δ : ℝ} {i₀ : ι}

/-- **A cancelling pair.** -/
theorem presentedVal_eq_of_pair [DecidableEq ι] (h : ∀ i, IsWindow T (Δ i) (Ω i) (X i))
    (hdisj : Pairwise fun i j => Disjoint (Ω i '' Icc 0 1) (Ω j '' Icc 0 1))
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) (hXδ : ∀ i, ∀ a ∈ (X i).pts, a.1.2 ∈ Ioo δ (1 - δ))
    (hT : ∀ z ∈ T.1, z.2.2.2 = strands 1)
    (hR : R.figure = couponed T Ω δ fun i => Arrow.mk
      ((handles KirbyValue.isRibbon_twist kirbyRings N).rings.ring (X i).evalObj)) (hC : IsLoop T C)
    {a₀ : (ℝ × ℝ) × (ℝ × ℝ) × KirbyFeet N × Bool} (ha₀ : (X i₀).pts = {a₀})
    (hC₀ : Ω i₀ (1 / 2, a₀.1.2, 1 / 2) ∈ C)
    (hR' : R'.figure = couponed ({z ∈ T.1 | z.1 ∉ C}, ∅) Ω δ fun i =>
      if i = i₀ then Arrow.mk (𝟙 (𝟙_ (KirbyFeet N))) else Arrow.mk
        ((handles KirbyValue.isRibbon_twist kirbyRings N).rings.ring (X' i).evalObj)) :
    R.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
      R'.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB := by
  refine presentedVal_eq_of_used hA hB (f := ringAt strand) (f' := 𝟙 (𝟙_ KirbyTangleCat))
    ((congrArg Prod.snd hR).trans (couponed_snd_eq_insert (i₀ := i₀) ?_))
    ((congrArg Prod.snd hR').trans (couponed_snd_eq_insert (i₀ := i₀) ?_))
    (ne_of_mem_image_compl hdisj hδ _) (ne_of_mem_image_compl hdisj hδ _) fun E E' hE hE' => ?_
  · have h1 : (X i₀).evalObj = strands 1 := by
      have h2 := (h i₀).colour_eq hT a₀ (ha₀.ge rfl)
      rw [Boundary.evalObj, Boundary.pointList_of_pts_eq_singleton ha₀, List.map_singleton,
        tensorList, Boundary.ptObj, h2]
      exact ite_self _
    exact congrArg (fun P => Arrow.mk
      ((handles KirbyValue.isRibbon_twist kirbyRings N).rings.ring P)) h1
  · exact if_pos rfl
  · rw [hR, eq_couponed] at hE
    rw [hR', eq_couponed] at hE'
    have hring : ∀ P : KirbyFeet N, ∃ n, (addHandle N).mapArrow.obj (Arrow.mk
        ((handles KirbyValue.isRibbon_twist kirbyRings N).rings.ring P)) =
          Arrow.mk (ringHom n : (strands n : KirbyFeet (N + 1)) ⟶ strands n) := fun P =>
      ⟨P.base.ends, congrArg Arrow.mk (Map.functor_map_incl _ _)⟩
    have hE₁ := hE'.trans (couponed_congr (T' := ({z ∈ (mapSpaceFigure (addHandle N) T).1 |
      z.1 ∉ C}, ∅)) ?_)
    · refine presentedVal_eq_of_lone (isCentred_mapBoundary _ hA) (isCentred_mapBoundary _ hB)
        (fun i => (h i).mapSpaceFigure (addHandle N)) hdisj hδ ?_ ?_ hE (hC.of_image_eq ?_)
        (a₀ := mapPt (addHandle N) a₀) (i₀ := i₀) ?_ hC₀ hE₁ (if_pos rfl) (if_pos rfl)
        (fun i hi => ?_) fun i hi => ?_
      · rintro i _ ⟨a, ha, rfl⟩
        exact hXδ i a ha
      · rintro _ ⟨z, hz, rfl⟩
        exact congrArg (addHandle N).obj (hT z hz)
      · exact image_image ..
      · exact (congrArg (_ '' ·) ha₀).trans image_singleton
      · rw [if_neg hi]
        exact hring _
      · rw [if_neg hi, if_neg hi]
        exact hring _
    · exact (image_inter_preimage (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × KirbyFeet N =>
        (z.1, z.2.1, z.2.2.1, (addHandle N).obj z.2.2.2)) T.1 {z | z.1 ∉ C})

end Pair

section Value

variable {N : ℕ} {A B : Boundary (KirbyFeet N)} (hA : A.IsCentred) (hB : B.IsCentred)
  {D R : Diagram A B} {𝒟 : Set (Set (ℝ × ℝ × ℝ))} {C Δ₀ : Set (ℝ × ℝ × ℝ)}

include hA hB in
/-- **A cancelling pair is left out**: a closed component and a disk that is pierced once by it. -/
theorem IsRinged.exists_diff (h : IsRinged D R 𝒟) (hC : IsLoop D.figure C) (hΔ₀ : Δ₀ ∈ 𝒟)
    (hx : ∃ x ∈ C, Prod.fst '' D.figure.1 ∩ Δ₀ = {x}) :
    ∃ D' R' : Diagram A B, D'.figure = ({z ∈ D.figure.1 | z.1 ∉ C}, ∅) ∧
      IsRinged D' R' (𝒟 \ {Δ₀}) ∧
        R'.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
          R.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB := by
  classical
  obtain ⟨n, Δ, Ω, X, R₁, δ, hδ, rfl, hdisj, hw, hXδ, hR₁, hv⟩ := h.exists_couponed hA hB
  obtain ⟨h0, hD, -⟩ := h
  obtain ⟨i₀, rfl⟩ := hΔ₀
  obtain ⟨x, hxC, hx⟩ := hx
  -- the component passes through the disk alone
  obtain ⟨a₀, ha₀, hC₀⟩ : ∃ a₀, (X i₀).pts = {a₀} ∧ Ω i₀ (1 / 2, a₀.1.2, 1 / 2) ∈ C := by
    obtain ⟨r, hr, hΔ, hXr⟩ := (hw i₀).disk
    have h1 : ∀ a ∈ (X i₀).pts, Ω i₀ (1 / 2, a.1.2, 1 / 2) = x := fun a ha => by
      refine hx.le ⟨(hw i₀).line_mem ha (by norm_num), hΔ ▸ ⟨_, ⟨?_, rfl⟩, rfl⟩⟩
      have h2 := hXr a ha
      rw [← sq_abs (a.1.2 - 1 / 2)]
      nlinarith [abs_nonneg (a.1.2 - 1 / 2)]
    obtain ⟨⟨z, hz, rfl⟩, h2⟩ := hx.ge rfl
    rw [hΔ] at h2
    obtain ⟨y, hy, hyz⟩ := h2
    obtain ⟨a, ha, -, -⟩ := (hw i₀).exists_line hz
      (openCube_subset_Icc (mem_openCube_of_disk hr hy.1 hy.2)) hyz.symm
    refine ⟨a, Subset.antisymm (fun b hb => ?_) (singleton_subset_iff.2 ha), h1 a ha ▸ hxC⟩
    have hsq : ∀ c ∈ (X i₀).pts, ((1 / 2 : ℝ), c.1.2, (1 / 2 : ℝ)) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
      fun c hc => by
        have h3 := (X i₀).mem_openSquare c hc
        refine ⟨⟨?_, h3.2.1.le, ?_⟩, ?_, h3.2.2.le, ?_⟩ <;> norm_num
    have h2 := (hw i₀).injOn (hsq b hb) (hsq a ha) ((h1 b hb).trans (h1 a ha).symm)
    exact (X i₀).position_injective b hb a ha (Prod.ext (((hw i₀).isCentred b hb).1.trans
      ((hw i₀).isCentred a ha).1.symm) (congrArg (·.2.1) h2))
  have hX : (strands 1 : KirbyFeet N) ≠ 𝟙_ _ := fun h =>
    one_ne_zero (congrArg (fun P : KirbyFeet N => P.base.ends) h)
  obtain ⟨D', hD'⟩ := hC.exists_diff h0 hD hX
  choose X' hX' hw' using fun i => (hw i).exists_diff hC
  have hδ' : ∀ i, ∀ a ∈ (X' i).pts, a.1.2 ∈ Ioo δ (1 - δ) := fun i a ha =>
    hXδ i a ((hX' i).le ha).1
  rw [← hD'] at hw'
  have h0' : D'.figure.2 = ∅ := congrArg (·.2) hD'
  obtain ⟨R₂, hR₂⟩ := DiskValue.exists_couponed (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hw'
    h0' hdisj hδ hδ' hA hB fun i => if i = i₀ then 𝟙 _ else
      (handles KirbyValue.isRibbon_twist kirbyRings N).rings.ring (X' i).evalObj
  have hX₀ : (X' i₀).pts = ∅ := by
    rw [hX' i₀, ha₀]
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨rfl, h⟩
    exact h hC₀
  have hev : Arrow.mk (𝟙 (X' i₀).evalObj) = Arrow.mk (𝟙 (𝟙_ (KirbyFeet N))) := by
    refine congrArg (fun P => Arrow.mk (𝟙 P)) ?_
    rw [Boundary.evalObj, ← Boundary.eq_pointList (X' i₀) List.Pairwise.nil (by simp [hX₀])]
    rfl
  have hg : (fun i => Arrow.mk (if i = i₀ then 𝟙 (X' i).evalObj else
      (handles KirbyValue.isRibbon_twist kirbyRings N).rings.ring (X' i).evalObj)) =
        fun i => if i = i₀ then Arrow.mk (𝟙 (𝟙_ (KirbyFeet N))) else Arrow.mk
          ((handles KirbyValue.isRibbon_twist kirbyRings N).rings.ring (X' i).evalObj) :=
    funext fun i => by
      by_cases hi : i = i₀
      · subst hi
        rw [if_pos rfl, if_pos rfl, hev]
      · rw [if_neg hi, if_neg hi]
  rw [hg] at hR₂
  have hv₂ := presentedVal_eq_of_pair hA hB (X' := X') hw hdisj hδ hXδ hD hR₁ hC ha₀ hC₀
    (R' := R₂) (hR₂.trans (couponed_congr (congrArg Prod.fst hD')))
  obtain ⟨R₃, hR₃⟩ := DiskValue.exists_couponed (isRibbon_twistIso _ KirbyValue.isRibbon_twist)
    (fun i : {i // i ≠ i₀} => hw' i) h0' (fun i j hij => hdisj (Subtype.val_injective.ne hij)) hδ
    (fun i => hδ' i) hA hB
    fun i => (handles KirbyValue.isRibbon_twist kirbyRings N).rings.ring (X' i).evalObj
  refine ⟨D', R₃, hD', ?_, ?_⟩
  · have h1 := isRinged_of_couponed ((Diagram.coupons_eq_zero_iff_figure D').2 h0')
      (by rw [KirbyValue.IsColoured, hD']; exact fun z hz => hD z hz.1)
      (fun i : {i // i ≠ i₀} => hw' i) (fun i j hij => hdisj (Subtype.val_injective.ne hij)) hδ
      (fun i => hδ' i) hR₃
    convert h1 using 1
    ext S
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨⟨i, fun h => hi (congrArg Δ h)⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨⟨i, rfl⟩, fun h => disjoint_left.1 (hdisj i.2) ((hw i).subset_image (hw i).middle_mem)
        ((hw i₀).subset_image ?_)⟩
      exact (show Δ i = Δ i₀ from h) ▸ (hw i).middle_mem
  · rw [← hv, hv₂]
    refine KirbyValue.presentedVal_eq_of_erasedFigure_eq _ _ _ ?_
    rw [hR₃, hR₂]
    refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
    · refine and_congr_left fun _ => and_congr_right fun hz => not_congr ?_
      refine ⟨fun h => (iUnion_subset fun i : {i // i ≠ i₀} =>
        subset_iUnion (fun i => Ω i '' slab) i.1) h, fun h => ?_⟩
      obtain ⟨i, y, hy, hyz⟩ := mem_iUnion.1 h
      refine mem_iUnion.2 ⟨⟨i, ?_⟩, y, hy, hyz⟩
      rintro rfl
      obtain ⟨a, ha, -⟩ := (hw' i).exists_line hz hy.1 hyz.symm
      exact notMem_empty a (hX₀ ▸ ha)
    · constructor
      · rintro ⟨⟨i, rfl⟩, h⟩
        exact ⟨⟨i, Prod.ext rfl (if_neg i.2)⟩, h⟩
      · rintro ⟨⟨i, rfl⟩, h⟩
        have hi : i ≠ i₀ := fun hi => h (if_pos hi)
        exact ⟨⟨⟨i, hi⟩, Prod.ext rfl (if_neg hi).symm⟩, h⟩

variable {X Y : Finset ℝ} {K K' : CubeTangle X Y}

/-- **Cancelling pairs** do not change the value. -/
theorem HasArrow.of_isPair (h : K.IsPair K')
    {f : Arrow (handles KirbyValue.isRibbon_twist kirbyRings N).Obj}
    (hf : HasArrow _ K'.toKirbyTangle.toFramedTangleB K'.disks f) :
    HasArrow _ K.toKirbyTangle.toFramedTangleB K.disks f := by
  obtain ⟨Θ, A, B, hA, hB, D, R, hΘ, hfig, hR, hval⟩ := hf
  obtain ⟨Δ, hΔ, _, ⟨j, rfl⟩, hd, hu, x, hx, hxΔ⟩ := h
  have hg : Function.Injective (toCube ∘ Θ 1) := injective_toCube.comp (hΘ.bijective 1).1
  have hgc : Continuous (toCube ∘ Θ 1) := contDiff_toCube.continuous.comp (hΘ.contDiff 1).continuous
  set C := range (K'.toKirbyTangle.circle j) with hCd
  have himg : Prod.fst '' D.figure.1 = toCube ∘ Θ 1 '' K'.undotted := by
    have h1 := congrArg (Prod.fst '' ·) hfig
    simp only [image_image] at h1
    rw [h1, CubeTangle.undotted, ← CubeTangle.image_fst_halfPlanes, image_image]
    rfl
  have hCc : IsCompact C := (K'.toKirbyTangle.circle_periodic j).compact_of_continuous one_ne_zero
    (K'.toKirbyTangle.circle_contDiff j).continuous
  have hCK : C ⊆ K'.undotted := range_subset_iff.2 (K'.toKirbyTangle.circle_mem_carrier j)
  have hC : IsLoop D.figure (toCube ∘ Θ 1 '' C) := by
    refine ⟨(isPreconnected_range (K'.toKirbyTangle.circle_contDiff j).continuous).image _
      hgc.continuousOn, himg ▸ image_mono hCK, (hCc.image hgc).isClosed, ?_, ?_⟩
    · rw [himg, ← image_sdiff hg, ← hu]
      exact (K.toKirbyTangle.isCompact_carrier.image hgc).isClosed
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      have h1 := K'.toKirbyTangle.circle_mem_openBox j t
      rw [K'.width_eq, K'.height_eq] at h1
      exact (toCube_mem_openCube_iff.2 (hΘ.mapsTo 1 h1)).2
  obtain ⟨D', R', hD', hR', hv'⟩ := hR.exists_diff hA hB hC (mem_image_of_mem _ hΔ)
    ⟨_, mem_image_of_mem _ hx, by rw [himg, ← image_inter hg, hxΔ, image_singleton]⟩
  refine ⟨Θ, A, B, hA, hB, D', R', hΘ, ?_, ?_, hv' ▸ hval⟩
  · have hplanes : halfPlanes K.toKirbyTangle.toFramedTangleB =
        {q ∈ halfPlanes K'.toKirbyTangle.toFramedTangleB | q.1 ∉ C} := by
      ext q
      constructor
      · intro hq
        refine ⟨mem_halfPlanes_of_inter_subset K.toKirbyTangle.isBlackboard
          K'.toKirbyTangle.isBlackboard isOpen_univ (fun p hp => (hu.le hp.1).1) hq (mem_univ _),
          ?_⟩
        exact (hu.le ((CubeTangle.image_fst_halfPlanes _).le ⟨q, hq, rfl⟩)).2
      · rintro ⟨hq, hqC⟩
        exact mem_halfPlanes_of_inter_subset K'.toKirbyTangle.isBlackboard
          K.toKirbyTangle.isBlackboard hCc.isClosed.isOpen_compl (fun p hp => hu.ge hp) hq hqC
    rw [hplanes, hD']
    ext q
    constructor
    · rintro ⟨z, ⟨hz, hzC⟩, rfl⟩
      obtain ⟨q, hq, e⟩ := hfig.le ⟨z, hz, rfl⟩
      exact ⟨q, ⟨hq, fun h => hzC ⟨_, h, congrArg Prod.fst e⟩⟩, e⟩
    · rintro ⟨q, ⟨hq, hqC⟩, rfl⟩
      obtain ⟨z, hz, e⟩ := hfig.ge ⟨q, hq, rfl⟩
      refine ⟨z, ⟨hz, fun h => hqC ?_⟩, e⟩
      have h1 : z.1 = (toCube ∘ Θ 1) q.1 := congrArg Prod.fst e
      exact hg.mem_set_image.1 (h1 ▸ h)
  · rw [hd, image_sdiff (image_injective.2 hg), image_singleton]
    exact hR'

end Value

end Kirby.DiskValue

end
