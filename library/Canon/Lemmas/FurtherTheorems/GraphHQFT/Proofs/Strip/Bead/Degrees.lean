/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Attach.Sum
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.SlotSides
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Adapted
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Attached

/-!
# The degrees of the sides of the collar at an inserted coupon

The four annuli of the collar at an inserted coupon have sides of equal degrees, if the degrees in
front of the new halves of arcs and behind them are those of the divided half.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.IsDegree`: the degree of a curve off the graph.

## Main results

* `FurtherTheorems.GraphHQFT.colourDeg_slotFace_eq`: the annuli of a collar have sides of equal
  degrees, if the sides in front and behind do.
* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.exists_degrees`: the collar at an inserted coupon.
-/

open Function Set RibbonGraphB DefectTQFT HQFT
open DefectTQFT.SurgeryHQFT (PathDegree colourDeg)
open DefectTQFT.TetraSystem (edgeCurve)
open FieldTheoryResults.RimSystem (pathsDegree)
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)
open FieldTheoryResults.Orbifold (faceMapping)
open scoped Manifold unitInterval Real

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- **The annuli of a collar have sides of equal degrees**, if the sides in front and behind do. -/
theorem colourDeg_slotFace_eq {G : Type w'} [Group G] (ρ : PathDegree slotPattern.Space G)
    {d : Fin 4 → Fin 3 → G} (h : ∀ m l, colourDeg ρ (slotPattern.collarSystem id)
      (slotFace false true m (sideMiddlePoint l)) = d m l)
    (h₁ : ∀ o e, colourDeg ρ (slotPattern.collarSystem id)
      (slotFace o e 1 (sideMiddlePoint 0)) = d 1 0)
    (h₂ : ∀ o e, colourDeg ρ (slotPattern.collarSystem id)
      (slotFace o e 2 (sideMiddlePoint 2)) = d 2 2) (o e : Bool) (m : Fin 4) (l : Fin 3) :
    colourDeg ρ (slotPattern.collarSystem id) (slotFace o e m (sideMiddlePoint l)) = d m l := by
  let D : Bool → Bool → Fin 4 → Fin 3 → G := fun o e m l =>
    colourDeg ρ (slotPattern.collarSystem id) (slotFace o e m (sideMiddlePoint l))
  obtain rfl : D false true = d := funext₂ h
  replace h₁ : ∀ o e, D o e 1 0 = D false true 1 0 := h₁
  replace h₂ : ∀ o e, D o e 2 2 = D false true 2 2 := h₂
  have one : ∀ o e m, D o e m 1 = D o e m 0 * D o e m 2 := colourDeg_slotFace_one ρ
  have side : ∀ o e {m m' l l'}, ringSide m l = ringSide m' l' → D o e m l = D o e m' l' :=
    fun o e _ _ _ _ hs => congrArg (colourDeg ρ _) (slotSide_eq_iff.2 ⟨hs, .inl rfl⟩)
  have ends : ∀ {m l}, ringSide m l = 1 ∨ ringSide m l = 7 → D true false m l = D true true m l :=
    fun hs => congrArg (colourDeg ρ _) (slotSide_eq_iff.2 ⟨rfl, .inr hs⟩)
  have middle : ∀ e, D false e 1 2 = D true e 1 2 ∧ D false e 2 0 = D true e 2 0 := fun e => by
    constructor <;> refine congrArg (colourDeg ρ _) (slotFace_eq_iff.2 ⟨rfl, .inl rfl, .inr ?_⟩) <;>
      simp [ringHeight, ringWeight_sideMiddlePoint, ringSide, ringSideEnds]
  -- the sides by those in front, behind and in the middle
  have key : ∀ o e, D o e =
      ![![D o e 1 0 * D o e 1 2, D o e 1 0 * D o e 1 2 * D o e 2 2, D o e 2 2],
        ![D o e 1 0, D o e 1 0 * D o e 1 2, D o e 1 2],
        ![D o e 2 0, D o e 2 0 * D o e 2 2, D o e 2 2],
        ![D o e 1 0, D o e 1 0 * (D o e 2 0 * D o e 2 2), D o e 2 0 * D o e 2 2]] := fun o e => by
    have e₀ := (side o e (m := 0) (l := 0) (m' := 1) (l' := 1) rfl).trans (one o e 1)
    have e₂ := side o e (m := 0) (l := 2) (m' := 2) (l' := 2) rfl
    have e₃ := side o e (m := 3) (l := 0) (m' := 1) (l' := 0) rfl
    have e₆ := (side o e (m := 3) (l := 2) (m' := 2) (l' := 1) rfl).trans (one o e 2)
    have e₁ := one o e 0
    have e₇ := one o e 3
    rw [e₀, e₂] at e₁
    rw [e₃, e₆] at e₇
    ext m l
    fin_cases m <;> fin_cases l
    exacts [e₀, e₁, e₂, rfl, one o e 1, rfl, rfl, one o e 2, rfl, e₃, e₇, e₆]
  have all : ∀ o e, D o e 1 2 = D false true 1 2 → D o e 2 0 = D false true 2 0 →
      D o e = D false true := fun o e h₃ h₄ => by
    rw [key o e, key false true, h₁ o e, h₂ o e, h₃, h₄]
  have h₃ : D true true = D false true := all _ _ (middle true).1.symm (middle true).2.symm
  have h₄ : D true false = D false true := by
    have e₁ := ends (m := 0) (l := 1) (.inl rfl)
    have e₇ := ends (m := 3) (l := 1) (.inr rfl)
    rw [h₃, key true false, key false true, h₁ true false, h₂ true false] at e₁ e₇
    exact all _ _ (mul_left_cancel (mul_right_cancel e₁)) (mul_right_cancel (mul_left_cancel e₇))
  have h₅ : D false false = D false true := all _ _ ((middle false).1.trans (by rw [h₄]))
    ((middle false).2.trans (by rw [h₄]))
  have H : D o e = D false true := by
    cases o <;> cases e
    exacts [h₅, rfl, h₄, h₃]
  exact congrFun₂ H m l

end FurtherTheorems.GraphHQFT

namespace FurtherTheory.GraphHQFT.RibbonGraph

open FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W}

/-- Every path along the curve `c` off the graph has the degree `u`. -/
def IsDegree (φ : FundamentalGroup.Concat X x ≃* G) {g : C(↥Γ.supportᶜ, X)} (η : ∀ q, Path (g q) x)
    (c : ℝ → W.W) (u : G) : Prop :=
  ∀ {w w' : ↥Γ.supportᶜ} (p : Path w w'), (∀ r : I, (p r : W.W) = c r) →
    (pathsDegree φ g η).deg p = u

section Sides

variable {φ : FundamentalGroup.Concat X x ≃* G} {g : C(↥Γ.supportᶜ, X)} {η : ∀ q, Path (g q) x}
  {ι : Type} {t : ι → C(stdSimplex ℝ (Fin 3), W.W)} (hP : (Γ.region g η t).IsProper) {u u' : G}

include hP

/-- **The degree of a side along a curve** off the graph, forwards or backwards. -/
theorem IsDegree.isSideDegree {c : ℝ → W.W} (hc : IsDegree φ η c u)
    (hp : ∃ (w v : ↥Γ.supportᶜ) (p : Path w v), ∀ r : I, (p r : W.W) = c r) {α : I → I}
    (hα : Continuous α) {i : ι} {l a b : Fin 3} (ha : l.succAbove 1 = a) (hb : l.succAbove 0 = b)
    (h : ∀ s, t i (edgeCurve a b s) = c (α s)) :
    (α 0 = 0 → α 1 = 1 → (Γ.region g η t).IsSideDegree φ i l u) ∧
      (α 0 = 1 → α 1 = 0 → (Γ.region g η t).IsSideDegree φ i l u⁻¹) := by
  subst ha hb
  obtain ⟨w, v, p, hp⟩ := hp
  rw [← hc p hp]
  refine ⟨fun h₀ h₁ => ?_, fun h₀ h₁ => ?_⟩
  · rw [(pathsDegree φ g η).deg_congr ⟨Path.Homotopy.reparam p α hα h₀ h₁⟩]
    exact hP.isSideDegree_deg _ fun s => (hp _).trans (h s).symm
  · rw [← PathDegree.deg_symm, (pathsDegree φ g η).deg_congr
      ⟨Path.Homotopy.reparam p.symm (fun s => unitInterval.symm (α s))
        (unitInterval.continuous_symm.comp hα) (by simp [h₀]) (by simp [h₁])⟩]
    exact hP.isSideDegree_deg _ fun s => Eq.trans
      ((congrArg (fun r => (p r : W.W)) (unitInterval.symm_symm _)).trans (hp _)) (h s).symm

variable {Γ₁ : RibbonGraph W} (A : Γ₁.StripMap) {h : Fin Γ₁.arcs × Bool}

/-- **The sides of the annulus around half an arc in front of it and behind it.** -/
theorem isSideDegree_outward {j : W.W → W.W} (hj : ∀ z, ∀ s ∈ Icc (0 : ℝ) 1,
      j (sheet (h, true) (s, outward z)) = sheet (h, true) (s, outward z)) {i : Fin 4 → ι}
    (hi : ∀ m q, t (i m) q =
      j (sheet (ringSheet h m).1 (A.map h (ringHeight m q, 1 - 2 * ringAngle m q))))
    (hp : ∀ z, ∃ (w v : ↥Γ.supportᶜ) (p : Path w v),
      ∀ r : I, (p r : W.W) = sheet (h, true) (1 - r, outward z))
    (hu : ∀ z, IsDegree φ η (fun r => sheet (h, true) (1 - r, outward z)) (bif z then u else u')) :
    (Γ.region g η t).IsSideDegree φ (i 2) 2 u⁻¹ ∧ (Γ.region g η t).IsSideDegree φ (i 1) 0 u' := by
  obtain ⟨h₂, h₁⟩ := sides_of_corners (A.continuousOn h) (A.bijOn h) (A.map_corner h)
  have key : ∀ z, ∃ β : I → I, Continuous β ∧ β 0 = 1 ∧ β 1 = 0 ∧ ∀ m q (s : I),
      1 - 2 * ringAngle m q = outward z → ringHeight m q = s →
        t (i m) q = sheet (h, true) (1 - β s, outward z) := fun z => by
    have hm : ∀ s : I, ((s, outward z) : ℝ × ℝ) ∈ stripBox := fun s => ⟨s.2, outward_mem z⟩
    refine ⟨fun s => unitInterval.symm ⟨(A.map h (s, outward z)).1, ((A.bijOn h).mapsTo (hm s)).1⟩,
      unitInterval.continuous_symm.comp (Continuous.subtype_mk (continuous_fst.comp
        ((A.continuousOn h).comp_continuous (by fun_prop) hm)) _), Subtype.ext ?_, Subtype.ext ?_,
      fun m q s hq hs => ?_⟩
    · exact (congrArg (1 - ·) (h₁ false _ (outward_mem z))).trans (sub_zero 1)
    · exact (congrArg (1 - ·) (h₁ true _ (outward_mem z))).trans (sub_self 1)
    · have hb := (A.bijOn h).mapsTo (hm s)
      have e : A.map h (s, outward z) = ((A.map h (s, outward z)).1, outward z) :=
        Prod.ext rfl (h₂ z s s.2)
      rw [hi, hq, hs, sheet_eq_of_outward (a := (ringSheet h m).1) (b := (h, true)) rfl hb
        (by rw [h₂ z s s.2]; cases z <;> simp [outward]), e, hj z _ hb.1]
      simp
  obtain ⟨β, hβ, h₀, h₁, hβ'⟩ := key true
  obtain ⟨β', hb, h₀', h₁', hb'⟩ := key false
  constructor
  · refine (IsDegree.isSideDegree hP (@hu true) (hp true) hβ (a := 1) (b := 0) rfl rfl fun s =>
      hβ' 2 _ s ?_ ?_).2 h₀ h₁
    · simp [ringAngle, ringWeight, edgeCurve_apply, outward]
    · simp [ringHeight, ringWeight, edgeCurve_apply]
  · refine (IsDegree.isSideDegree hP (@hu false) (hp false) (hb.comp unitInterval.continuous_symm)
      (a := 2) (b := 1) rfl rfl fun s => hb' 1 _ (unitInterval.symm s) ?_ ?_).1 (by simp [h₁'])
        (by simp [h₀'])
    · simp [ringAngle, ringWeight, edgeCurve_apply, outward]
      norm_num
    · simp [ringHeight, ringWeight, edgeCurve_apply]

/-- **The side of the annulus around half an arc over the middle of the arc.** -/
theorem isSideDegree_edge {r : Fin Γ₁.arcs} {i : ι} (hi : ∀ q, t i q =
      sheet ((r, true), true) (A.map (r, true) (ringHeight 2 q, 1 - 2 * ringAngle 2 q)))
    (hp : ∃ (w v : ↥Γ.supportᶜ) (p : Path w v),
      ∀ s : I, (p s : W.W) = sheet ((r, true), true) (0, 2 * s - 1))
    (hu : IsDegree φ η (fun s => sheet ((r, true), true) (0, 2 * s - 1)) u) :
    (Γ.region g η t).IsSideDegree φ i 0 u := by
  have hc := A.continuousOn (r, true)
  have hb := A.bijOn (r, true)
  have hm : ∀ s : I, ((0, 2 * s - 1) : ℝ × ℝ) ∈ stripBox := fun s =>
    ⟨by norm_num, by linarith [s.2.1], by linarith [s.2.2]⟩
  have hα : ∀ s : I, (1 + (A.map (r, true) (0, 2 * s - 1)).2) / 2 ∈ I := fun s => by
    have h := (hb.mapsTo (hm s)).2
    constructor <;> linarith [h.1, h.2]
  have corner : ∀ z (s : ℝ), 2 * s - 1 = outward z →
      (1 + (A.map (r, true) (0, 2 * s - 1)).2) / 2 = s := fun z s hs => by
    rw [hs, show A.map _ (0, outward z) = _ from A.map_corner _ false z]
    linarith
  refine (IsDegree.isSideDegree hP @hu hp (α := fun s => ⟨_, hα s⟩) (Continuous.subtype_mk
    ((continuous_const.add (continuous_snd.comp (hc.comp_continuous (by fun_prop) hm))).div_const 2)
      _) (a := 2) (b := 1) rfl rfl fun s => ?_).1 (Subtype.ext (corner false 0 (by norm_num
        [outward]))) (Subtype.ext (corner true 1 (by norm_num [outward])))
  have h₀ : ringHeight 2 (edgeCurve 2 1 s) = 0 := by
    simp [ringHeight, ringWeight, edgeCurve_apply]
  have h₁ : ringAngle 2 (edgeCurve 2 1 s) = 1 - s := by
    simp [ringAngle, ringWeight, edgeCurve_apply]
  rw [hi, h₀, h₁, show (1 - 2 * (1 - s) : ℝ) = 2 * s - 1 by ring]
  exact congrArg _ (Prod.ext ((sides_of_corners hc hb (A.map_corner _)).2 false _ (hm s).2)
    (by ring))

end Sides

namespace Insertion

variable (J : Γ.Insertion Γ') {B : Γ.StripMap} {j : W.W → W.W} {g : C(↥Γ.supportᶜ, X)}
  {η : ∀ q, Path (g q) x} {κ : Type} {tri : (Γ.Flank × Bool) ⊕ κ → C(stdSimplex ℝ (Fin 3), W.W)}
  {f : (Γ'.Flank × Bool) ⊕ κ → C(stdSimplex ℝ (Fin 3), W.W)}
  {φ : FundamentalGroup.Concat X x ≃* G}
  (hj : ∀ (h : Fin Γ'.arcs × Bool) z, ∀ s ∈ Icc (0 : ℝ) 1,
    j (sheet (h, true) (s, outward z)) = sheet (h, true) (s, outward z))
  (ht : ∀ c, tri (.inl c) = backwards (B.face (fun a => a.2 != a.1.2) c))
  (hf : ∀ c q, f (.inl c) q = j (backwards (sheetFace c.1 (c.1.2 != c.1.1.2) c.2) q))
  {A : (Γ.region g η tri).Attachment f φ (slotPattern.collarSystem id) (Fin 4)}
  (hA₁ : A.first = fun m => .inl (ringSheet (J.whole, true) m))
  (hA₂ : ∀ m q, faceMapping (slotPattern.collarSystem id) (A.second m) q = slotFace false true m q)
  (hA₃ : ∀ e m q, A.place (slotFace true e m q) = f (.inl (ringSheet (J.piece e, e) m)) q)
  (hA₄ : ∀ m q, A.place (slotFace false false m q) =
    f (.inl (ringSheet (J.piece false, true) m)) q)
  {u u' : G}
  (h₁ : ∀ z, IsDegree φ η (fun r => sheet ((J.whole, true), true) (1 - r, outward z))
    (bif z then u else u'))
  (h₂ : ∀ n ∈ ({(J.piece true, true), (J.piece false, false), (J.piece false, true)} :
    Set (Fin Γ'.arcs × Bool)), ∀ z, IsDegree φ η (fun r => sheet (n, true) (1 - r, outward z))
      (bif z then u else u'))
  (h₃ : IsDegree φ η (fun r => sheet ((J.whole, true), true) (0, 2 * r - 1)) 1)

include hj ht hf hA₁ hA₂ hA₃ hA₄ h₁ h₂ h₃

/-- **The four annuli of the collar at an inserted coupon have sides of equal degrees.** -/
theorem exists_degrees (hP : (Γ.region g η tri).IsRegular)
    (hP' : ((Γ.region g η tri).withTriangles f).IsRegular) :
    ∃ d : Fin 4 → Fin 3 → G, (∀ m l, (Γ.region g η tri).IsSideDegree φ (A.first m) l (d m l)) ∧
      d 2 0 = 1 ∧ d 2 2 = u⁻¹ ∧
      ∀ U : ((Γ.region g η tri).withTriangles f).System φ, (∀ z, U.gauge z = 1) → ∀ o e m l,
        colourDeg (U.degree.comap (A.lift U)) (slotPattern.collarSystem id)
          (slotFace o e m (sideMiddlePoint l)) = d m l := by
  choose d hd using fun m l => hP.exists_isSideDegree φ (A.first m) l
  have unique : ∀ {m l a}, (Γ.region g η tri).IsSideDegree φ (A.first m) l a → d m l = a :=
    fun {m l a} ha => by
      obtain ⟨S, -⟩ := hP.exists_system φ
      obtain ⟨z, hz⟩ := S.range_place.ge (hP.isProper.face_mem (A.first m) (sideMiddlePoint l))
      exact (hd m l S z hz).symm.trans (ha S z hz)
  -- the triangles of the sheets as those of annuli
  have old : ∀ m q, tri (A.first m) q = sheet (ringSheet (J.whole, true) m).1
      (B.map (J.whole, true) (ringHeight m q, 1 - 2 * ringAngle m q)) := fun m q => by
    rw [hA₁, ht, B.backwards_ringSheet _ fun _ => rfl]
  have new : ∀ h m q, f (.inl (ringSheet h m)) q = j (sheet (ringSheet h m).1
      ((StripMap.refl Γ').map h (ringHeight m q, 1 - 2 * ringAngle m q))) := fun h m q =>
    (hf _ q).trans (congrArg j ((StripMap.refl Γ').backwards_ringSheet
      (ρ := fun a => a.2 != a.1.2) h (fun _ => rfl) m q))
  have hold := isSideDegree_outward hP.isProper B (j := id) (fun _ _ _ => rfl) old
    (fun z => exists_outwardPath _ z) h₁
  have hnew : ∀ n ∈ ({(J.piece true, true), (J.piece false, false), (J.piece false, true)} :
      Set (Fin Γ'.arcs × Bool)), (Γ.region g η f).IsSideDegree φ (.inl (ringSheet n 2)) 2 u⁻¹ ∧
        (Γ.region g η f).IsSideDegree φ (.inl (ringSheet n 1)) 0 u' := fun n hn =>
    isSideDegree_outward (i := fun m => .inl (ringSheet n m)) hP'.isProper (.refl Γ') (hj n) (new n)
      (fun z => by
        obtain ⟨w, v, p, hp⟩ := exists_outwardPath (Γ := Γ') (n, true) z
        exact ⟨_, _, p.map J.incl.continuous, hp⟩) (h₂ n hn)
  refine ⟨d, hd, unique (isSideDegree_edge hP.isProper B (old 2) (exists_edgePath _) h₃),
    unique hold.1, fun U hU => ?_⟩
  have hA := slotPattern.isGlued_collarSystem id
  have first : ∀ m l, colourDeg (U.degree.comap (A.lift U)) (slotPattern.collarSystem id)
      (slotFace false true m (sideMiddlePoint l)) = d m l := fun m l => by
    rw [← hA₂]
    exact A.colourDeg_old hA hP hU (hd m l)
  have other : ∀ o e m l a, (∀ n ∈ ({(J.piece true, true), (J.piece false, false),
      (J.piece false, true)} : Set (Fin Γ'.arcs × Bool)),
      (Γ.region g η f).IsSideDegree φ (.inl (ringSheet n m)) l a) → d m l = a →
      colourDeg (U.degree.comap (A.lift U)) (slotPattern.collarSystem id)
        (slotFace o e m (sideMiddlePoint l)) = d m l := fun o e m l a ha hd => by
    by_cases ho : (o, e) = (false, true)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ho
      exact first m l
    obtain ⟨n, hn, h⟩ : ∃ n ∈ ({(J.piece true, true), (J.piece false, false),
        (J.piece false, true)} : Set (Fin Γ'.arcs × Bool)),
        ∀ q, f (.inl (ringSheet n m)) q = A.place (slotFace o e m q) := by
      cases o <;> cases e
      exacts [⟨_, by simp, fun q => (hA₄ m q).symm⟩, (ho rfl).elim,
        ⟨_, by simp, fun q => (hA₃ false m q).symm⟩, ⟨_, by simp, fun q => (hA₃ true m q).symm⟩]
    obtain ⟨b, hb⟩ := exists_faceMapping_eq_slotFace o e m
    rw [← hb, hd]
    exact A.colourDeg_new hA hP'.isProper (ha n hn) fun q =>
      (h q).trans (congrArg A.place (hb q).symm)
  exact colourDeg_slotFace_eq _ first
    (fun o e => other o e 1 0 u' (fun n hn => (hnew n hn).2) (unique hold.2))
    fun o e => other o e 2 2 u⁻¹ (fun n hn => (hnew n hn).1) (unique hold.1)

end Insertion

end FurtherTheory.GraphHQFT.RibbonGraph

end
