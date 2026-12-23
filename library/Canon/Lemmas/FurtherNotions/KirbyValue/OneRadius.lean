/-
The value does not change when one handle is cut at another radius.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.FootColours
import Canon.Lemmas.FurtherNotions.KirbyValue.HandleTangle
import Canon.Lemmas.FurtherNotions.KirbyValue.HiddenShell
import Canon.Lemmas.FurtherNotions.KirbyValue.LegObjects
import Canon.Lemmas.FurtherNotions.KirbyValue.Swallow
import Canon.Lemmas.FurtherNotions.KirbyValue.TurnedShell

/-!
# One handle is cut at another radius

The value of a framed link that runs over 1-handles is computed from a picture, for which the front
boundary is cut along a sphere in the tube of every 1-handle.  When the sphere of one handle becomes
larger, a part of the link in the tube disappears above the coupon of the first foot and appears,
turned by a half turn, above the coupon of the second foot.  So the value remains the same.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.HasValue.of_oneRadius`: the value does not change.
-/

open Set Function Metric CategoryTheory MonoidalCategory RibbonGraphB Skein
open FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement FurtherNotions.KirbyValue
open scoped Manifold

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody

attribute [local instance] KirbyValue.rightRigidCategory

variable {s t n : ℕ} {V : OneHandlebody s t} {g : Fin n → ℝ × ℝ → V.region.Front}
  {ρ ρ' : AttachingMap → Bool → ℝ} {φ : AttachingMap} {e top : Bool} {a b : ℝ}

section

universe v₀ u₀

variable {C : Type u₀} [Category.{v₀} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {X : C}
  {u u' : AttachingMap → Bool → Arrow C}
  {D M : Diagram (footBoundary X s) (footBoundary X t)} {P Q : Boundary C}

/-- **A coupon swallows the contents of a shell**, on the side of the legs. -/
theorem IsShellStep.presentedVal_eq (h : V.IsShellStep g ρ ρ' φ e top a b)
    (htop : V.legSide φ = top) (hρ : V.IsCut ρ) (hρ' : V.IsStraight ρ' g) (hup : IsUpright φ)
    (ha : a < 2 * ρ φ e) (hθ : TensorCat.IsRibbon θ) {T : Diagram P Q}
    (hP : P.pts = (fun x => ((1 / 2, x.1), (1, 0), X, x.2)) ''
      V.legPlaces g φ e top (if top then a else b))
    (hQ : Q.pts = (fun x => ((1 / 2, x.1), (1, 0), X, x.2)) ''
      V.legPlaces g φ e top (if top then b else a))
    (hPc : P.IsCentred) (hQc : Q.IsCentred)
    (hT : T.figure.map (toCube V.height ∘ footShell φ e top a b) =
      (frameFigure V.height X fun p τ ν =>
        V.region.IsFrame id g p τ ν ∧ p ∈ footShell φ e top a b '' Icc 0 1, ∅))
    (ho : (V.outerBoundary φ e X).evalObj = if top then (u φ e).left else (u φ e).right)
    (hu : IsExtended top (Arrow.mk (T.presentedVal hθ hPc hQc)) (u φ e) (u' φ e))
    (huu' : ∀ ψ d, (ψ, d) ≠ (φ, e) → u' ψ d = u ψ d) (hD : V.IsDrawn ρ g X u D)
    (hM : V.IsDrawn ρ' g X u' M) :
    D.presentedVal hθ (isCentred_footBoundary X s) (isCentred_footBoundary X t) =
      M.presentedVal hθ (isCentred_footBoundary X s) (isCentred_footBoundary X t) := by
  have hout : ∀ x : OuterLeg s t, ((V.legFoot x).1.1, (V.legFoot x).2) = (φ, e) →
      x.1.1 = !top := fun x hx => by
    rw [← htop, ← (Prod.mk.inj hx).1, legSide_legFoot, Bool.not_not]
  generalize hx : Arrow.mk (T.presentedVal hθ hPc hQc) = x at hu
  generalize hy : u φ e = y at hu ho
  generalize hz : u' φ e = z at hu
  cases hu with
  | after x y =>
    obtain ⟨rfl, rfl, hx⟩ := (Arrow.mk_eq_mk_iff _ _).1 hx
    obtain rfl := ho
    refine h.presentedVal_eq_of_top hρ hρ' hup ha hout hθ hP hQ hPc hQc hT y hy ?_ huu' hD hM
    rw [hz, hx]
    simp
  | before x y =>
    obtain ⟨rfl, rfl, hx⟩ := (Arrow.mk_eq_mk_iff _ _).1 hx
    obtain rfl := ho
    refine h.presentedVal_eq_of_bottom hρ hρ' hup ha hout hθ hQ hP hQc hPc hT y hy ?_ huu' hD hM
    rw [hz, hx]
    simp

end

variable {N : ℕ}

/-- The tangle in a shell has as many strands as the link has legs at the two spheres. -/
theorem IsShellStep.exists_tangle (h : V.IsShellStep g ρ ρ' φ e top a b) (htop : V.legSide φ = top)
    (hg : IsBandGerm (𝓡 3) g) (h0 : 1 / 2 < ρ φ e) {a' b' : ℝ} (ha' : ρ φ e < a') (ha : a' < a)
    (hb : b < b') (hb' : b' < ρ' φ e) : ∃ (P Q : Boundary (KirbyFeet N)) (T : Diagram P Q),
      P.pts = (fun x => ((1 / 2, x.1), (1, 0), KirbyPlug.strands 1, x.2)) ''
        V.legPlaces g φ e top (if top then a' else b') ∧
      Q.pts = (fun x => ((1 / 2, x.1), (1, 0), KirbyPlug.strands 1, x.2)) ''
        V.legPlaces g φ e top (if top then b' else a') ∧
      T.figure.map (toCube V.height ∘ footShell φ e top a' b') =
        (frameFigure V.height (KirbyPlug.strands 1) fun p τ ν => V.region.IsFrame id g p τ ν ∧
          p ∈ footShell φ e top a' b' '' Icc 0 1, ∅) ∧ P.IsCentred ∧ Q.IsCentred ∧
      (if top then P else Q).evalObj = KirbyPlug.strands (V.legCount ρ g φ e top) ∧
      (if top then Q else P).evalObj = KirbyPlug.strands (V.legCount ρ' g φ e top) := by
  have hab := ha.trans (h.lt.trans hb)
  have ha0 := h.pos.trans ha'
  have hρ' := h.lt_two
  obtain ⟨P, Q, T, hP, hQ, hT⟩ := exists_shellTangle (C := KirbyFeet N) (X := KirbyPlug.strands 1)
    (top := top) rfl hg h.mem (h0.trans ha') ha hab hb (hb'.trans hρ')
    (fun q hq => htop ▸ footShell_mem_carrier h.mem ha0 hab (hb'.trans hρ').le hq)
    (h.isRadialZone_fst.mono (Icc_subset_Icc_left ha'.le))
    (h.isRadialZone_snd.mono (Icc_subset_Icc_right hb'.le))
    fun v τ ν hv => h.lt_cone v τ ν (Icc_subset_Icc ha'.le hb'.le hv)
  have h1 : (V.legPlaces g φ e top a').ncard = V.legCount ρ g φ e top := by
    rw [← htop, legCount_legSide, htop]
    exact h.isRadialZone_fst.ncard_legPlaces hg h.mem h.pos (ha'.trans (hab.trans (hb'.trans hρ')))
      ⟨le_rfl, h.lt_fst.le⟩ ⟨ha'.le, ha.le⟩ ha0
  have h2 : (V.legPlaces g φ e top b').ncard = V.legCount ρ' g φ e top := by
    rw [← htop, legCount_legSide, htop]
    exact h.isRadialZone_snd.ncard_legPlaces hg h.mem (ha0.trans (hab.trans hb')) hρ'
      ⟨h.snd_lt.le, le_rfl⟩ ⟨hb.le, hb'.le⟩ (ha0.trans hab)
  have hc : ∀ {A : Boundary (KirbyFeet N)} {B : Set (ℝ × Bool)},
      A.pts = (fun x => ((1 / 2, x.1), (1, 0), KirbyPlug.strands 1, x.2)) '' B → A.IsCentred := by
    rintro A B hA x hx
    rw [hA] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact ⟨rfl, rfl⟩
  refine ⟨P, Q, T, hP, hQ, hT, hc hP, hc hQ, ?_⟩
  rw [← h1, ← h2]
  cases top
  exacts [⟨evalObj_eq_strands hQ, evalObj_eq_strands hP⟩,
    ⟨evalObj_eq_strands hP, evalObj_eq_strands hQ⟩]

variable {c c' : AttachingMap → ℝ} {ι : Fin N → AttachingMap}
  {u u' : AttachingMap → Bool → Arrow (KirbyFeet N)} {D M : FeetDiagram N s t}

/-- A tangle whose figure is given by frames consists of strands. -/
theorem coupons_eq_zero_and_isColoured {A B : Boundary (KirbyFeet N)} {T : Diagram A B}
    {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {H : ℝ} {S : Space → Space → Space → Prop}
    (hT : T.figure.map Φ = (frameFigure H (KirbyPlug.strands 1) S, ∅)) :
    T.graph.coupons = 0 ∧ IsColoured (KirbyPlug.strands 1) T := by
  refine ⟨(Diagram.coupons_eq_zero_iff_figure T).2 (image_eq_empty.1 (congrArg Prod.snd hT)),
    fun z hz => ?_⟩
  obtain ⟨p, τ, ν, -, a, -, b, -, k, h⟩ := (congrArg Prod.fst hT).le (mem_image_of_mem _ hz)
  exact congrArg (fun z => z.2.2.2) h

/-- The colours of the two coupons of a handle, when both feet are cut at one radius. -/
theorem IsPlugged.eq_sidePlug (hu : V.IsPlugged (cutRadius c) g ι u)
    (hg : V.IsStraight (cutRadius c) g) {j : Fin N} (hj : ι j = φ) (top e : Bool) :
    u φ e = sidePlug j top e (V.legCount (cutRadius c) g φ false (!top))
      (V.legCount (cutRadius c) g φ false top) := by
  have hφ : φ ∈ V.region.feet := hu.range_eq.le ⟨j, hj⟩
  have h : ∀ side, V.legCount (cutRadius c) g φ e side =
      V.legCount (cutRadius c) g φ false side := fun side => by
    cases e
    · rfl
    · exact legCount_not hg.isBandGerm hφ (hg.isCut.mem φ hφ false) (cutRadius_not c φ false) side
  rw [← h, ← h, ← hj, hu.colour_eq]
  cases top <;> rfl

/-- At other handles the colours do not change. -/
theorem IsPlugged.eq_of_eq (hu : V.IsPlugged (cutRadius c) g ι u)
    (hu' : V.IsPlugged (cutRadius c') g ι u') (hφ : φ ∈ V.region.feet) (h : c φ = c' φ) :
    u' φ = u φ := by
  obtain ⟨j, rfl⟩ := hu.range_eq.ge hφ
  ext1 e
  have h1 : ∀ side, V.legCount (cutRadius c') g (ι j) e side =
      V.legCount (cutRadius c) g (ι j) e side :=
    legCount_congr (by simp only [cutRadius, h])
  rw [hu.colour_eq, hu'.colour_eq, h1, h1]

/-- The picture of a family of bands has the same value at two radii of one handle. -/
theorem closedVal_eq_of_oneRadius (hφ : φ ∈ V.region.feet) (hlt : c φ < c' φ)
    (hne : ∀ ψ ∈ V.region.feet, ψ ≠ φ → c ψ = c' ψ) (hup : ∀ φ ∈ V.handles, IsUpright φ)
    (hg : V.IsStraight (cutRadius c) g) (hg' : V.IsStraight (cutRadius c') g)
    (hcone : ∀ v τ ν, ‖v‖ ∈ Icc (c φ) (c' φ) → V.region.IsFrame (φ false) g v τ ν →
      ‖v‖ < 2 * (outward (V.legSide φ) * v 2))
    (hu : V.IsPlugged (cutRadius c) g ι u) (hu' : V.IsPlugged (cutRadius c') g ι u')
    (hD : V.IsDrawn (cutRadius c) g (KirbyPlug.strands 1) u D)
    (hM : V.IsDrawn (cutRadius c') g (KirbyPlug.strands 1) u' M) : closedVal D = closedVal M := by
  classical
  have hupφ := isUpright_of_mem_feet hup φ hφ
  obtain ⟨top, htop⟩ : ∃ top, V.legSide φ = top := ⟨_, rfl⟩
  rw [htop] at hcone
  -- the radii of the shells
  obtain ⟨a₁, b₁, h, h'⟩ := exists_isShellStep hφ hlt hne hg hg' hcone
  have hc0 : 0 < c φ := h.pos
  obtain ⟨a, ha, haa⟩ := exists_between (lt_min h.lt_fst (show c φ < 2 * c φ by linarith))
  obtain ⟨ha', ha2⟩ := lt_min_iff.1 haa
  obtain ⟨b, hbb, hb'⟩ := exists_between (max_lt h.snd_lt
    (show c' φ / 2 < c' φ by linarith [hc0.trans hlt]))
  obtain ⟨hb, hb2⟩ := max_lt_iff.1 hbb
  have ha0 : 0 < a := h.pos.trans ha
  have ha1 : 0 < a₁ := ha0.trans ha'
  have hb1 : 0 < b₁ := ha1.trans h.lt
  have hb0 : 0 < b := hb1.trans hb
  have hc'0 : 0 < c' φ := hb0.trans hb'
  have hab : a < b := ha'.trans (h.lt.trans hb)
  have e1 : (c' φ)⁻¹ < b⁻¹ := (inv_lt_inv₀ hc'0 hb0).2 hb'
  have e2 : b⁻¹ < b₁⁻¹ := (inv_lt_inv₀ hb0 hb1).2 hb
  have e3 : a₁⁻¹ < a⁻¹ := (inv_lt_inv₀ ha1 ha0).2 ha'
  have e4 : a⁻¹ < (c φ)⁻¹ := (inv_lt_inv₀ ha0 hc0).2 ha
  have e5 : b⁻¹ < 2 * cutRadius c' φ true := by
    rw [show 2 * cutRadius c' φ true = (c' φ / 2)⁻¹ by simp [cutRadius, div_eq_mul_inv, mul_comm]]
    exact (inv_lt_inv₀ hb0 (half_pos hc'0)).2 hb2
  -- the tangles in the shells
  obtain ⟨P, Q, T, hP, hQ, hT, hPc, hQc, hm, hn⟩ := h.exists_tangle (N := N) htop hg.isBandGerm
    (hg.isCut.mem φ hφ false).1 ha ha' hb hb'
  obtain ⟨P', Q', T', hP', hQ', hT', hPc', hQc', -, -⟩ := h'.exists_tangle (N := N) htop
    hg.isBandGerm (hg'.isCut.mem φ hφ true).1 e1 e2 e3 e4
  have ha3 : 1 / 2 < a := (hg.isCut.mem φ hφ false).1.trans ha
  have hb3 : b < 2 := hb'.trans (hg'.isCut.mem φ hφ false).2
  have hcar : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, footShell φ false top a b q ∈ V.region.carrier :=
    fun q hq => htop ▸ footShell_mem_carrier hφ ha0 hab hb3.le hq
  have hcar' : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      footShell φ true top b⁻¹ a⁻¹ q ∈ V.region.carrier := fun q hq =>
    htop ▸ footShell_mem_carrier hφ (inv_pos.2 hb0) ((inv_lt_inv₀ hb0 ha0).2 hab)
      (e4.trans h'.lt_two).le hq
  have t1 := figure_eq_map_halfTurn hφ ha3 hab hb3 hcar hcar' hT hT'
  have t2 : T.figure = T'.figure.map halfTurn := figure_eq_map_halfTurn (e := true) hφ
    (by linarith [(hg'.isCut.mem φ hφ true).1, show cutRadius c' φ true = (c' φ)⁻¹ from rfl])
    ((inv_lt_inv₀ hb0 ha0).2 hab) (e4.trans h'.lt_two) hcar'
    (by rw [inv_inv, inv_inv]; exact hcar) hT' (by rw [inv_inv, inv_inv]; exact hT)
  have hs := h.mono ha ha'.le hb.le hb'
  have hs' := h'.mono e1 e2.le e3.le e4
  have hσ := hg.shellRadius hg' fun ψ hψ => by
    by_cases e : ψ = φ
    exacts [e ▸ hlt.le, (hne ψ hψ e).le]
  -- the colours
  obtain ⟨j, hj⟩ := hu.range_eq.ge hφ
  have l1 : V.legs (cutRadius c) g φ false (!top) = ∅ :=
    legs_not_eq_empty fun v τ ν hv => hcone v τ ν ⟨hv.ge, hv ▸ hlt.le⟩
  have l2 : V.legCount (cutRadius c') g φ false (!top) =
      V.legCount (cutRadius c) g φ false (!top) :=
    legCount_not_eq (legs_not_eq_empty fun v τ ν hv => hcone v τ ν ⟨hv ▸ hlt.le, hv.le⟩) l1
  have c1 := hu.eq_sidePlug hg hj top
  have c2 := hu'.eq_sidePlug hg' hj top
  rw [l2] at c2
  have l3 : ∀ side, V.legCount (shellRadius c c') g φ false side =
      V.legCount (cutRadius c') g φ false side := legCount_congr rfl
  have l4 : ∀ side, V.legCount (shellRadius c c') g φ true side =
      V.legCount (cutRadius c) g φ true side := legCount_congr rfl
  rw [l3] at hn
  obtain ⟨h0, hX⟩ := coupons_eq_zero_and_isColoured hT
  obtain ⟨h0', hX'⟩ := coupons_eq_zero_and_isColoured hT'
  obtain ⟨Y, Z, p, q, hpq, r1, r2, r3, r4⟩ := exists_turned_colours j top
    (V.legCount (cutRadius c) g φ false (!top)) h0 hX h0' hX' t1 t2 hPc hQc hPc' hQc' hm hn
  have hp : u φ true = Arrow.mk (p true) := (c1 true).trans r2
  have hq : u' φ false = Arrow.mk (q false) := (c2 false).trans r3
  have ho : ∀ e m, (V.outerBoundary φ e (KirbyPlug.strands 1 : KirbyFeet N)).evalObj =
      if top then (sidePlug j top e (V.legCount (cutRadius c) g φ false (!top)) m).left
        else (sidePlug j top e (V.legCount (cutRadius c) g φ false (!top)) m).right := by
    intro e m
    subst htop
    rw [evalObj_outerBoundary l1]
    cases V.legSide φ <;> rfl
  have hcol : ∀ ψ ∈ V.region.feet, ψ ≠ φ → ∀ e,
      (u ψ e).left = tensorList (List.replicate (V.legCount (shellRadius c c') g ψ e false)
        (KirbyPlug.strands 1)) ∧
      (u ψ e).right = tensorList (List.replicate (V.legCount (shellRadius c c') g ψ e true)
        (KirbyPlug.strands 1)) := by
    intro ψ hψ hψφ e
    have l5 : ∀ side, V.legCount (cutRadius c) g ψ e side =
        V.legCount (shellRadius c c') g ψ e side :=
      legCount_congr (by cases e; exacts [hne _ hψ hψφ, rfl])
    rw [← l5, ← l5]
    exact ⟨hu.isColouring.left_eq ψ hψ e, hu.isColouring.right_eq ψ hψ e⟩
  -- the colours off the feet do not matter
  obtain ⟨w, hw, hw'⟩ : ∃ w : AttachingMap → Bool → Arrow (KirbyFeet N), w φ = u' φ ∧
      ∀ ψ, ψ ≠ φ → w ψ = u ψ := ⟨update u φ (u' φ), update_self .., fun ψ h => update_of_ne h ..⟩
  have hM' : V.IsDrawn (cutRadius c') g (KirbyPlug.strands 1) w M := hM.congr fun ψ hψ => by
    by_cases h : ψ = φ
    · rw [h, hw]
    · exact (hw' ψ h).trans (hu.eq_of_eq hu' hψ (hne ψ hψ h)).symm
  have hoff : ∀ {v v' : AttachingMap → Bool → Arrow (KirbyFeet N)} {e : Bool},
      (∀ ψ, ψ ≠ φ → ∀ d, v ψ d = v' ψ d) → v φ (!e) = v' φ (!e) →
        ∀ ψ d, (ψ, d) ≠ (φ, e) → v ψ d = v' ψ d := by
    intro v v' e h1 h2 ψ d hd
    by_cases h : ψ = φ
    · subst h
      rwa [show d = !e from Bool.eq_not_of_ne fun h => hd (by rw [h])]
    · exact h1 ψ h d
  have key := hσ.eq_of_pictures
    (isRibbon_twistIso (KirbyPlug.handles _ kirbyRings N) KirbyValue.isRibbon_twist) hup rfl hφ hcol
    (fun e => ?_) (fun e => ?_) hpq
    (fun v E hE hv hvφ => hs.presentedVal_eq htop hg.isCut hσ hupφ ha2 _ hP hQ hPc hQc hT
      (by rw [c1]; exact ho _ _) (by rw [c1, hvφ]; exact r1) (hoff hv ?_) hD hE)
    fun v E hE hv hvφ => hs'.presentedVal_eq htop hg'.isCut hσ hupφ e5 _ hP' hQ' hPc' hQc' hT'
      (by rw [hw, c2]; exact ho _ _) (by rw [hw, c2, hvφ]; exact r4) (hoff ?_ ?_) hM' hE
  · rw [closedVal, closedVal, key]
  · cases e
    · rw [l3, ← hu'.isColouring.left_eq φ hφ, hq]
      rfl
    · rw [l4, ← hu.isColouring.left_eq φ hφ, hp]
      rfl
  · cases e
    · rw [l3, ← hu'.isColouring.right_eq φ hφ, hq]
      rfl
    · rw [l4, ← hu.isColouring.right_eq φ hφ, hp]
      rfl
  · exact (hvφ true).trans hp.symm
  · exact fun ψ h d => (hv ψ h d).trans (congrFun (hw' ψ h) d).symm
  · rw [hw]
    exact (hvφ false).trans hq.symm

/-- **One handle.**  The value does not change when one handle is cut at another radius, if the
cores lie in a cone between the two radii. -/
theorem HasValue.of_oneRadius {x : Combination s t} (hφ : φ ∈ V.region.feet) (hlt : c φ < c' φ)
    (hne : ∀ ψ ∈ V.region.feet, ψ ≠ φ → c ψ = c' ψ) (hup : ∀ φ ∈ V.handles, IsUpright φ)
    (hg : V.IsStraight (cutRadius c) g) (hg' : V.IsStraight (cutRadius c') g)
    (hcone : ∀ v τ ν, ‖v‖ ∈ Icc (c φ) (c' φ) → V.region.IsFrame (φ false) g v τ ν →
      ‖v‖ < 2 * (outward (V.legSide φ) * v 2)) :
    V.HasValue (cutRadius c) g x ↔ V.HasValue (cutRadius c') g x := by
  constructor
  · rintro ⟨N, ι, u, D, hu, hD, rfl⟩
    obtain ⟨u', hu'⟩ := exists_plugColours (cutRadius c') g hu.injective hu.range_eq
    obtain ⟨M, hM⟩ := hg'.exists_isDrawn hup rfl hu'.isColouring
    exact ⟨N, ι, u', M, hu', hM,
      (closedVal_eq_of_oneRadius hφ hlt hne hup hg hg' hcone hu hu' hD hM).symm⟩
  · rintro ⟨N, ι, u', M, hu', hM, rfl⟩
    obtain ⟨u, hu⟩ := exists_plugColours (cutRadius c) g hu'.injective hu'.range_eq
    obtain ⟨D, hD⟩ := hg.exists_isDrawn hup rfl hu.isColouring
    exact ⟨N, ι, u, D, hu, hD,
      closedVal_eq_of_oneRadius hφ hlt hne hup hg hg' hcone hu hu' hD hM⟩

end FurtherNotions.RelativeHandlebody.OneHandlebody

end
