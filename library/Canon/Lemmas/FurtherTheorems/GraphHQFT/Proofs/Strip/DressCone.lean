/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Extend
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Linear
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.FrontStar
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.GaugeCoupon
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Matched

/-!
# The cone on the triangles in front of a coupon of a dressed graph

The colours at a coupon change when it passes with its strands behind a face.  Then the weight of
the graph is the sum over a cone on the triangles in front of the coupon of the new weights.

## Main results

* `FurtherTheory.GraphHQFT.Dress.openWeight_eq_sum`: the weight of a dressed graph is a finite sum.
* `FurtherTheory.GraphHQFT.Dress.coneSum_weight`
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum Function
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)
open _root_.FurtherTheorems.GraphHQFT (Region coneSum isLinearMap_coneSum)

universe w w' v' v v'' u u'

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {D : Type u'} [Category.{v''} D]
  [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] {F : D ⥤ C} [F.Monoidal]

theorem CouponColours.weight_congr {n : Bool → ℕ} {e : Port n → Bool} {a a' : CouponColours F e}
    (ha : a' = a) {ρ : Port n → Bool → Bool} {ob ob' : Port n → Bool → Bool → Fin 3 → C}
    (hob : ob' = ob) (h : IsTight ob) (h' : IsTight ob') {s s' : Port n → Bool → Bool → ℕ}
    (hs : s' = s) {m : Port n → ℕ} : a'.weight k ρ h' s' m = a.weight k ρ h s m := by
  subst ha hob hs
  rfl

theorem StrandColours.endWeight_congr {e : Bool} {a a' : StrandColours F e} (ha : a' = a)
    {out : Bool} {b : ℕ} {ρ : Bool → Bool} {ob ob' : Bool → Bool → Fin 3 → C} (hob : ob' = ob)
    {s s' : Bool → Bool → ℕ} (hs : s' = s) {m : ℕ} :
    a'.endWeight k out b ρ ob' s' m = a.endWeight k out b ρ ob s m := by
  subst ha hob hs
  rfl

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {G : Type w'} [Group G] {γ : Grading G C}
  (hγ : γ.IsGFusion k) {ι : Type}

namespace Dress

section Sum

variable {tip : ι → Fin Γ.arcs × Bool} (d : Dress F Γ tip)
  {ρ : Γ.Flank → Bool} (out : ι → Bool) (b : ι → ℕ) {ob : Γ.Leg ⊕ ι → Bool → Bool → Fin 3 → C}
  (s : Γ.Leg ⊕ ι → Bool → Bool → ℕ) (hm : IsMatched fun l => ob (.inl l)) {L R : Fin Γ.arcs → C}
  (hj : IsJoined tip ρ ob L R) (ht : Surjective (endOf tip))

include hγ hj ht in
/-- **The weight of a dressed graph** is a sum over bounded states of the arcs in their middles. -/
theorem openWeight_eq_sum [Finite ι] {N : Fin Γ.arcs → ℕ}
    (hN : ∀ r, Module.finrank k (L r ⟶ F.obj (d.mid r) ⊗ R r) ≤ N r) :
    d.openWeight (k := k) ρ out b ob s = ∑ m ∈ Fintype.piFinset fun r => Finset.range (N r),
      d.value out b hm (d.strandVec (k := k) ρ ob s m) := by
  refine (d.openWeight_eq ρ out b s hm hγ).trans (finsum_eq_sum_piFinset N fun m r hr => ?_)
  obtain ⟨h, hh⟩ := ht (r, true)
  obtain ⟨Θ, hΘ⟩ := d.exists_value (k := k) out b hm
  rw [← hΘ]
  refine Θ.map_coord_zero h ((congrArg (GraphHQFT.strand _ · _ _) ?_).trans
    ((isLinearMap_strand k _ _ _).map_zero))
  have key : ∀ {x : Fin Γ.arcs × Bool} {i j : C}, x = (r, true) →
      i = (bif x.2 then L x.1 else R x.1) → j = (bif x.2 then R x.1 else L x.1) →
        fromMiddle k F (d.mid x.1) (m x.1) i j x.2 = 0 := by
    rintro _ _ _ rfl rfl rfl
    exact vec_eq_zero ((hN r).trans hr)
  exact key hh (hj.left h) (hj.right h)

end Sum

variable {tip : ι → Fin Γ.arcs × Bool}

/-- Two dresses agree away from the coupon `c`. -/
structure AgreeOff (d' d : Dress F Γ tip) (c : Fin Γ.coupons) : Prop where
  mid : d'.mid = d.mid
  coupon : ∀ c' ≠ c, d'.coupon c' = d.coupon c'
  strand : ∀ a, d'.strand (.inr a) = d.strand (.inr a)

variable [Finite ι] (R : Reps k γ) (d : Dress F Γ tip) (ht : Bijective (endOf tip)) (out : ι → Bool)
  (b : ι → ℕ) (A : Γ.StripMap) (ρ : Γ.Flank → Bool) (χ : W.W → R.Label) (s : W.W → ℕ)
  (c : Fin Γ.coupons)

include hγ ht in
/-- **The weight of a dressed graph** as a function of the colours, labels and states at a
coupon. -/
theorem exists_weight_eq : ∃ (M : Finset (Fin Γ.arcs → ℕ)) (K : (Fin Γ.arcs → ℕ) → k),
    ∀ (d' : Dress F Γ tip) (χ' : W.W → R.Label) (s' : W.W → ℕ), d'.AgreeOff d c →
      (∀ a : Γ.Flank × Bool, (∀ p o, ((RibbonGraph.Leg.tip ⟨c, p⟩, o), true) ≠ a) →
        (∀ i, χ' (A.face ρ a (sideMiddlePoint i)) = χ (A.face ρ a (sideMiddlePoint i))) ∧
          s' (A.face ρ a stdSimplex.barycenter) = s (A.face ρ a stdSimplex.barycenter)) →
      d'.weight ρ out b R (A.face ρ) χ' s' = ∑ m ∈ M, K m * (d'.coupon c).weight k
        (fun p o => ρ (RibbonGraph.Leg.tip ⟨c, p⟩, !o)) ((isMatched R.obj χ' A ρ).isTight c)
        (fun p near o => s' (A.face ρ ((RibbonGraph.Leg.tip ⟨c, p⟩, !o), near)
          stdSimplex.barycenter)) fun p => m (RibbonGraph.Leg.tip (Γ := Γ) ⟨c, p⟩).1 := by
  let x (r : Fin Γ.arcs) (o : Bool) : W.W := A.face ρ (((r, true), o), false)
    (sideMiddlePoint (bif ρ ((r, true), o) then 0 else 2))
  let N (r : Fin Γ.arcs) : ℕ := Module.finrank k (R.obj (χ (x r false)) ⟶
    F.obj (d.mid r) ⊗ R.obj (χ (x r true)))
  refine ⟨Fintype.piFinset fun r => Finset.range (N r), fun m => (∏ c' ∈ Finset.univ.erase c,
    (d.coupon c').weight k (fun p o => ρ (RibbonGraph.Leg.tip ⟨c', p⟩, !o))
      ((isMatched R.obj χ A ρ).isTight c') (fun p near o => s (A.face ρ
        ((RibbonGraph.Leg.tip ⟨c', p⟩, !o), near) stdSimplex.barycenter))
          fun p => m (RibbonGraph.Leg.tip (Γ := Γ) ⟨c', p⟩).1) *
    ∏ᶠ a, (d.strand (.inr a)).endWeight k (out a) (b a) (fun o => ρ (tip a, !o))
      (fun near o i => R.obj (χ (A.face ρ ((tip a, !o), near) (sideMiddlePoint i))))
      (fun near o => s (A.face ρ ((tip a, !o), near) stdSimplex.barycenter)) (m (tip a).1),
    fun d' χ' s' hd h => ?_⟩
  have hfar : ∀ r o, χ' (x r o) = χ (x r o) := fun r o =>
    (h _ fun p o e => Bool.noConfusion (congrArg Prod.snd e)).1 _
  refine (d'.openWeight_eq_sum hγ out b _ (isMatched R.obj χ' A ρ) (isJoined R.obj χ' A ρ tip)
    ht.surjective (N := N) fun r => ?_).trans ?_
  · exact (congrArg₂ (fun a b => Module.finrank k (R.obj a ⟶ F.obj (d'.mid r) ⊗ R.obj b))
      (hfar r false) (hfar r true)).trans_le (by rw [hd.mid])
  refine Finset.sum_congr rfl fun m _ => ?_
  refine (d'.value_strandVec ρ out b _ _ m).trans ((congrArg (· * _) (Finset.prod_erase_mul
    Finset.univ _ (Finset.mem_univ c)).symm).trans ((mul_right_comm _ _ _).trans ?_))
  refine congrArg (· * _) (congrArg₂ (· * ·) (Finset.prod_congr rfl fun c' hc' => ?_)
    (finprod_congr fun a => ?_))
  · have hc := Finset.ne_of_mem_erase hc'
    have h' : ∀ p near o, _ := fun p near o => h ((RibbonGraph.Leg.tip ⟨c', p⟩, !o), near)
      fun p' o' e => hc (congrArg Sigma.fst (RibbonGraph.Leg.injective_tip
        (congrArg (fun a => a.1.1) e))).symm
    exact CouponColours.weight_congr (hd.coupon c' hc) (funext fun p => funext fun near =>
      funext fun o => funext fun i => congrArg R.obj ((h' p near o).1 i)) _ _
      (funext fun p => funext fun near => funext fun o => (h' p near o).2)
  · have h' : ∀ near o, _ := fun near o => h ((tip a, !o), near) fun p' o' e => by
      have := ht.injective (a₁ := .inl ⟨c, p'⟩) (a₂ := .inr a) (congrArg (fun a => a.1.1) e)
      cases this
    exact StrandColours.endWeight_congr (hd.strand a) (funext fun near => funext fun o =>
      funext fun i => congrArg R.obj ((h' near o).1 i)) (funext fun near => funext fun o =>
        (h' near o).2)

end Dress

section Star

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {Γ : RibbonGraph P.around}
  {tip : ι → Fin Γ.arcs × Bool} {c : Fin Γ.coupons}

/-- The places of arcs at a coupon. -/
abbrev RibbonGraph.PortAt (c : Fin Γ.coupons) : Type :=
  Port fun top => (Γ.legs c top).length

open RibbonGraph (PortAt Leg acrossGap)

include hγ in
/-- **The cone on the triangles in front of a coupon**, which passes behind a face, does not change
the weight of the graph. -/
theorem Dress.coneSum_weight [Finite ι] (R : Reps k γ) (ht : Bijective (endOf tip)) (out : ι → Bool)
    (b : ι → ℕ) (hP : P.IsRegular) (A : Γ.StripMap) (ρ : Γ.Flank → Bool)
    {tri : Γ.Flank × Bool → P.Index} (htri : ∀ a, P.face (tri a) = A.face ρ a)
    (hinj : Injective tri) {w : P.around.W} (K : P.Star w 2 (PortAt c × Bool) (PortAt c) (PortAt c))
    (hK : ∀ i, K.tri i = tri ((Leg.tip ⟨c, i.1⟩, !i.2), true)) (hfst : ∀ i, K.fst i = i.1)
    (hsnd : ∀ i, K.snd i = bif i.2 then (acrossGap (i.1, false)).1 else i.1)
    (hρ : ∀ p o, ρ (Leg.tip ⟨c, p⟩, o) = true) (hn : Nonempty (PortAt c))
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (hB : ∀ a b c i, R.B a b c i = vec k (R.obj b) (R.obj a ⊗ R.obj c) i)
    (hB' : ∀ a b c i, R.B' a b c i = covec k (R.obj b) (R.obj a ⊗ R.obj c) i)
    {d' d : Dress F Γ tip} (hd : d'.AgreeOff d c) {near' : PortAt c → D}
    {pass' : ∀ p (A : C), A ⊗ F.obj (signed ((Leg.tip (Γ := Γ) ⟨c, p⟩).2 != false)
      ((d.coupon c).strand p).mid) ⟶
        F.obj (signed ((Leg.tip (Γ := Γ) ⟨c, p⟩).2 != false) (near' p)) ⊗ A}
    {hom' : tensorObj (fun i => signed ((Leg.tip (Γ := Γ) ⟨c, false, i⟩).2 != false)
      (near' ⟨false, i⟩)) ⟶ tensorObj fun i => signed ((Leg.tip (Γ := Γ) ⟨c, true, i⟩).2 != true)
        (near' ⟨true, i⟩)}
    (hd' : d'.coupon c = ⟨fun p => ⟨((d.coupon c).strand p).mid, near' p, pass' p⟩, hom'⟩) {g : G}
    (t : ∀ j ∈ R.labelsOfDegree g, CouponCrossing F (R.obj j) (d.coupon c).hom hom')
    (hpass : ∀ j (hj : j ∈ R.labelsOfDegree g) p (x : R.Label),
      ∀ j' ∈ R.labelsOfDegree (j.1 * x.1), ∀ i, pass' p (R.obj j') ≫ _ ◁ R.B j j' x i =
        R.B j j' x i ▷ _ ≫ (α_ _ _ _).hom ≫ R.obj j ◁ ((d.coupon c).strand p).pass (R.obj x) ≫
          (α_ _ _ _).inv ≫ (t j hj).cross p false ▷ R.obj x ≫ (α_ _ _ _).hom)
    (Φ : (P.around.W → R.Label) → (P.around.W → ℕ) → k) (χ : P.around.W → R.Label)
    (s : P.around.W → ℕ)
    (hΦ : ∀ μ r, Φ (extend K.mid μ χ) (extend K.centre r s) = Φ χ s) :
    coneSum R 2 true Prod.snd K.fst K.snd g (fun i => χ (P.face (K.tri i) (sideMiddlePoint 2)))
        (fun a => χ (K.mid (.inl a))) (fun b => χ (K.mid (.inr b))) (fun i => s (K.centre i))
        (fun μ ν r => Φ (extend K.mid (Sum.elim μ ν) χ) (extend K.centre r s) *
          d'.weight ρ out b R (A.face ρ) (extend K.mid (Sum.elim μ ν) χ) (extend K.centre r s)) =
      Φ χ s * d.weight ρ out b R (A.face ρ) χ s := by
  obtain ⟨M, κ, hM⟩ := d.exists_weight_eq hγ R ht out b A ρ χ s c
  have hn' : 0 < (Γ.legs c false).length + (Γ.legs c true).length := by
    obtain ⟨top, i⟩ := hn
    have : 0 < (Γ.legs c top).length := i.pos
    cases top <;> omega
  obtain ⟨line, h₀, h₁, hl⟩ := exists_line (n := fun top => (Γ.legs c top).length) hn'
  have hsnd' : K.snd = fun i => besidePort line i.1 i.2 :=
    funext fun i => (hsnd i).trans (hl i.1 i.2).symm
  have hfst' : K.fst = Prod.fst := funext hfst
  have hface : ∀ p o, A.face ρ ((Leg.tip ⟨c, p⟩, !o), true) = P.face (K.tri (p, o)) := fun p o => by
    rw [hK, htri]
  have hdiag : ∀ p o, A.face ρ ((Leg.tip ⟨c, p⟩, !o), false) (sideMiddlePoint 1) =
      P.face (K.tri (p, o)) (sideMiddlePoint 2) := fun p o => by
    rw [← hface]
    have h₁ := A.face_sideMiddlePoint ρ (Leg.tip ⟨c, p⟩, !o) (.diagonal false)
    have h₂ := A.face_sideMiddlePoint ρ (Leg.tip ⟨c, p⟩, !o) (.diagonal true)
    rw [hρ] at h₁ h₂
    exact h₁.trans h₂.symm
  let y (i : PortAt c × Bool) := χ (P.face (K.tri i) (sideMiddlePoint 2))
  let x₀ (a : PortAt c) := χ (K.mid (.inl a))
  let x₁ (a : PortAt c) := χ (K.mid (.inr a))
  let f (i : Fin 3) (p : PortAt c) (o : Bool) :=
    χ (A.face ρ ((Leg.tip ⟨c, p⟩, !o), false) (sideMiddlePoint i))
  let u (p : PortAt c) (o : Bool) :=
    s (A.face ρ ((Leg.tip ⟨c, p⟩, !o), false) stdSimplex.barycenter)
  have hnot : ∀ a : Γ.Flank × Bool, (∀ p o, ((Leg.tip ⟨c, p⟩, o), true) ≠ a) →
      tri a ∉ range K.tri := by
    rintro a ha ⟨i, hi⟩
    exact ha i.1 (!i.2) (hinj ((hK i).symm.trans hi))
  have hoff : ∀ p o, tri ((Leg.tip ⟨c, p⟩, o), false) ∉ range K.tri := fun p o =>
    hnot _ fun p' o' e => Bool.noConfusion (congrArg Prod.snd e)
  have hold : ∀ p near o i, χ (A.face ρ ((Leg.tip ⟨c, p⟩, !o), near) (sideMiddlePoint i)) =
      sideLabels (x₀ p) (fun o => x₁ (besidePort line p o)) (fun o => y (p, o)) (f 0 p) (f 2 p)
        near o i := by
    intro p near o i
    cases near
    · fin_cases i
      exacts [rfl, congrArg χ (hdiag p o), rfl]
    · fin_cases i
      · exact congrArg χ ((DFunLike.congr_fun (hface p o) _).trans ((K.face_fst (p, o)).trans
          (congrArg (fun a => K.mid (.inl a)) (hfst _))))
      · exact congrArg χ ((DFunLike.congr_fun (hface p o) _).trans ((K.face_snd (p, o)).trans
          (congrArg (fun a => K.mid (.inr a)) (congrFun hsnd' _))))
      · exact congrArg χ (DFunLike.congr_fun (hface p o) _)
  have hnew : ∀ μ ν p near o i, extend K.mid (Sum.elim μ ν) χ
      (A.face ρ ((Leg.tip ⟨c, p⟩, !o), near) (sideMiddlePoint i)) =
      sideLabels (μ p) (fun o => ν (besidePort line p o)) (fun o => y (p, o)) (f 0 p) (f 2 p)
        near o i := by
    intro μ ν p near o i
    cases near
    · rw [← htri, K.extend_mid_of_notMem hP _ _ (hoff _ _), htri]
      exact hold p false o i
    · rw [hface]
      fin_cases i
      · exact (K.extend_mid_face _ _ (p, o) 0).trans (congrArg μ (hfst _))
      · exact (K.extend_mid_face _ _ (p, o) 1).trans (congrArg ν (congrFun hsnd' _))
      · exact K.extend_mid_self hP _ _ (p, o)
  have hstate : ∀ (r : PortAt c × Bool → ℕ) p near o, extend K.centre r s
      (A.face ρ ((Leg.tip ⟨c, p⟩, !o), near) stdSimplex.barycenter) =
        bif near then r (p, o) else u p o := by
    intro r p near o
    cases near
    · rw [← htri, K.extend_centre_of_notMem hP _ _ (hoff _ _), htri]
      rfl
    · rw [hface]
      exact K.extend_centre_face hP _ _ (p, o)
  have htight : ∀ μ ν : PortAt c → R.Label, IsTight fun p near o i => R.obj (sideLabels (μ p)
      (fun o => ν (besidePort line p o)) (fun o => y (p, o)) (f 0 p) (f 2 p) near o i) := fun μ ν =>
    isTight_of_line h₀ hn' (L := fun c => R.obj (ν c)) fun _ _ => rfl
  let z (m : Fin Γ.arcs → ℕ) (μ ν : PortAt c → R.Label) (r : PortAt c × Bool → ℕ) : k :=
    (⟨fun p => ⟨((d.coupon c).strand p).mid, near' p, pass' p⟩, hom'⟩ : CouponColours F _).weight k
      (fun p o => ρ (Leg.tip ⟨c, p⟩, !o)) (htight μ ν)
        (fun p near o => bif near then r (p, o) else u p o) fun p => m (Leg.tip (Γ := Γ) ⟨c, p⟩).1
  have hlin := isLinearMap_coneSum R 2 true Prod.snd K.fst K.snd g y x₀ x₁ fun i => s (K.centre i)
  have hv : ∀ μ ν r, Φ (extend K.mid (Sum.elim μ ν) χ) (extend K.centre r s) *
      d'.weight ρ out b R (A.face ρ) (extend K.mid (Sum.elim μ ν) χ) (extend K.centre r s) =
        (Φ χ s • ∑ m ∈ M, κ m • z m) μ ν r := by
    intro μ ν r
    rw [hΦ, hM d' _ _ hd]
    · simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      refine congrArg _ (Finset.sum_congr rfl fun m _ => congrArg _ ?_)
      exact CouponColours.weight_congr hd' (funext fun p => funext fun near => funext fun o =>
        funext fun i => congrArg R.obj (hnew μ ν p near o i)) _ _ (funext fun p =>
          funext fun near => funext fun o => hstate r p near o)
    · intro a ha
      rw [← htri]
      exact ⟨K.extend_mid_of_notMem hP _ _ (hnot a ha),
        K.extend_centre_of_notMem hP _ _ (hnot a ha)⟩
  refine (congrArg (coneSum R 2 true Prod.snd K.fst K.snd g y x₀ x₁ fun i => s (K.centre i))
    (funext fun μ => funext fun ν => funext fun r => hv μ ν r)).trans ?_
  refine (hlin.map_smul _ _).trans (congrArg _ ?_)
  refine (map_sum (hlin.mk' _) _ _).trans ((Finset.sum_congr rfl fun m _ => ?_).trans
    (hM d χ s ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩ fun _ _ => ⟨fun _ => rfl, rfl⟩).symm)
  refine (hlin.map_smul _ _).trans (congrArg _ ?_)
  have key := (d.coupon c).coneSum_weight R hγ hc hB hB' h₀ h₁ (fun p => hl p false) hn' pass' t
    (x₀ := x₀) (x₁ := x₁) y (f 0) (f 2) (fun j hj p => hpass j hj p (x₀ p))
    (ρ := fun p o => ρ (Leg.tip ⟨c, p⟩, !o)) (fun p o => hρ p _) (fun i => s (K.centre i)) u
    (fun p => m (Leg.tip (Γ := Γ) ⟨c, p⟩).1) htight (htight x₀ x₁)
  refine Eq.trans ?_ (key.trans ?_)
  · rw [hfst', hsnd']
  · refine CouponColours.weight_congr rfl (funext fun p => funext fun near => funext fun o =>
      funext fun i => congrArg R.obj (hold p near o i).symm) _ _ (funext fun p => funext fun near =>
        funext fun o => ?_)
    cases near
    · rfl
    · exact congrArg s (DFunLike.congr_fun (hface p o) _).symm

end Star

end FurtherTheory.GraphHQFT

end
