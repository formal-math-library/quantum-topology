/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.ConeCouponBehind
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.DressCone

/-!
# The cones on the triangles behind a dressed graph

The weight of a dressed graph is its own sum over a cone on the triangles behind a coupon or behind
an arc.

## Main results

* `FurtherTheory.GraphHQFT.Dress.coneSum_weight_behind_coupon`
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
  {G : Type w'} [Group G] {γ : Grading G C} (hγ : γ.IsGFusion k) {ι : Type}
  {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {Γ : RibbonGraph P.around}
  {tip : ι → Fin Γ.arcs × Bool} {c : Fin Γ.coupons}

open RibbonGraph (PortAt Leg acrossGap)

include hγ in
/-- **The cone on the triangles behind a coupon** does not change the weight of the graph. -/
theorem Dress.coneSum_weight_behind_coupon [Finite ι] (R : Reps k γ) (ht : Bijective (endOf tip))
    (out : ι → Bool) (b : ι → ℕ) (hP : P.IsRegular) (A : Γ.StripMap) (ρ : Γ.Flank → Bool)
    {tri : Γ.Flank × Bool → P.Index} (htri : ∀ a, P.face (tri a) = A.face ρ a)
    (hinj : Injective tri) {w : P.around.W} (K : P.Star w 0 (PortAt c × Bool) (PortAt c) (PortAt c))
    (hK : ∀ i, K.tri i = tri ((Leg.tip ⟨c, i.1⟩, !i.2), true))
    (hfst : ∀ i, K.fst i = bif i.2 then (acrossGap (i.1, false)).1 else i.1)
    (hsnd : ∀ i, K.snd i = i.1) (hρ : ∀ p o, ρ (Leg.tip ⟨c, p⟩, o) = false)
    (hn : Nonempty (PortAt c)) (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (hB : ∀ a b c i, R.B a b c i = vec k (R.obj b) (R.obj a ⊗ R.obj c) i)
    (hB' : ∀ a b c i, R.B' a b c i = covec k (R.obj b) (R.obj a ⊗ R.obj c) i)
    (d : Dress F Γ tip) {g : G} (Φ : (P.around.W → R.Label) → (P.around.W → ℕ) → k)
    (χ : P.around.W → R.Label) (s : P.around.W → ℕ)
    (hΦ : ∀ μ r, Φ (extend K.mid μ χ) (extend K.centre r s) = Φ χ s) :
    coneSum R 0 false (fun i => !i.2) K.fst K.snd g
        (fun i => χ (P.face (K.tri i) (sideMiddlePoint 0))) (fun a => χ (K.mid (.inl a)))
        (fun b => χ (K.mid (.inr b))) (fun i => s (K.centre i))
        (fun μ ν r => Φ (extend K.mid (Sum.elim μ ν) χ) (extend K.centre r s) *
          d.weight ρ out b R (A.face ρ) (extend K.mid (Sum.elim μ ν) χ) (extend K.centre r s)) =
      Φ χ s * d.weight ρ out b R (A.face ρ) χ s := by
  obtain ⟨M, κ, hM⟩ := d.exists_weight_eq hγ R ht out b A ρ χ s c
  have hn' : 0 < (Γ.legs c false).length + (Γ.legs c true).length := by
    obtain ⟨top, i⟩ := hn
    have : 0 < (Γ.legs c top).length := i.pos
    cases top <;> omega
  obtain ⟨line, h₀, h₁, hl⟩ := exists_line (n := fun top => (Γ.legs c top).length) hn'
  have hfst' : K.fst = fun i => besidePort line i.1 i.2 :=
    funext fun i => (hfst i).trans (hl i.1 i.2).symm
  have hsnd' : K.snd = Prod.fst := funext hsnd
  have hface : ∀ p o, A.face ρ ((Leg.tip ⟨c, p⟩, !o), true) = P.face (K.tri (p, o)) := fun p o => by
    rw [hK, htri]
  have hdiag : ∀ p o, A.face ρ ((Leg.tip ⟨c, p⟩, !o), false) (sideMiddlePoint 1) =
      P.face (K.tri (p, o)) (sideMiddlePoint 0) := fun p o => by
    rw [← hface]
    have h₁ := A.face_sideMiddlePoint ρ (Leg.tip ⟨c, p⟩, !o) (.diagonal false)
    have h₂ := A.face_sideMiddlePoint ρ (Leg.tip ⟨c, p⟩, !o) (.diagonal true)
    rw [hρ] at h₁ h₂
    exact h₁.trans h₂.symm
  let y (i : PortAt c × Bool) := χ (P.face (K.tri i) (sideMiddlePoint 0))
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
      fallingLabels (x₁ p) (fun o => x₀ (besidePort line p o)) (fun o => y (p, o)) (f 0 p) (f 2 p)
        near o i := by
    intro p near o i
    cases near
    · fin_cases i
      exacts [rfl, congrArg χ (hdiag p o), rfl]
    · fin_cases i
      · exact congrArg χ (DFunLike.congr_fun (hface p o) _)
      · exact congrArg χ ((DFunLike.congr_fun (hface p o) _).trans ((K.face_fst (p, o)).trans
          (congrArg (fun a => K.mid (.inl a)) (congrFun hfst' _))))
      · exact congrArg χ ((DFunLike.congr_fun (hface p o) _).trans ((K.face_snd (p, o)).trans
          (congrArg (fun a => K.mid (.inr a)) (hsnd _))))
  have hnew : ∀ μ ν p near o i, extend K.mid (Sum.elim μ ν) χ
      (A.face ρ ((Leg.tip ⟨c, p⟩, !o), near) (sideMiddlePoint i)) =
      fallingLabels (ν p) (fun o => μ (besidePort line p o)) (fun o => y (p, o)) (f 0 p) (f 2 p)
        near o i := by
    intro μ ν p near o i
    cases near
    · rw [← htri, K.extend_mid_of_notMem hP _ _ (hoff _ _), htri]
      exact hold p false o i
    · rw [hface]
      fin_cases i
      · exact K.extend_mid_self hP _ _ (p, o)
      · exact (K.extend_mid_face _ _ (p, o) 0).trans (congrArg μ (congrFun hfst' _))
      · exact (K.extend_mid_face _ _ (p, o) 1).trans (congrArg ν (hsnd _))
  have hstate : ∀ (r : PortAt c × Bool → ℕ) p near o, extend K.centre r s
      (A.face ρ ((Leg.tip ⟨c, p⟩, !o), near) stdSimplex.barycenter) =
        bif near then r (p, o) else u p o := by
    intro r p near o
    cases near
    · rw [← htri, K.extend_centre_of_notMem hP _ _ (hoff _ _), htri]
      rfl
    · rw [hface]
      exact K.extend_centre_face hP _ _ (p, o)
  have htight : ∀ μ ν : PortAt c → R.Label, IsTight fun p near o i => R.obj (fallingLabels (ν p)
      (fun o => μ (besidePort line p o)) (fun o => y (p, o)) (f 0 p) (f 2 p) near o i) := fun μ ν =>
    isTight_of_line h₀ hn' (L := fun c => R.obj (μ c)) fun _ _ => rfl
  let z (m : Fin Γ.arcs → ℕ) (μ ν : PortAt c → R.Label) (r : PortAt c × Bool → ℕ) : k :=
    (d.coupon c).weight k (fun p o => ρ (Leg.tip ⟨c, p⟩, !o)) (htight μ ν)
      (fun p near o => bif near then r (p, o) else u p o) fun p => m (Leg.tip (Γ := Γ) ⟨c, p⟩).1
  have hlin := isLinearMap_coneSum R 0 false (fun i => !i.2) K.fst K.snd g y x₀ x₁
    fun i => s (K.centre i)
  have hv : ∀ μ ν r, Φ (extend K.mid (Sum.elim μ ν) χ) (extend K.centre r s) *
      d.weight ρ out b R (A.face ρ) (extend K.mid (Sum.elim μ ν) χ) (extend K.centre r s) =
        (Φ χ s • ∑ m ∈ M, κ m • z m) μ ν r := by
    intro μ ν r
    rw [hΦ, hM d _ _ ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩]
    · simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      refine congrArg _ (Finset.sum_congr rfl fun m _ => congrArg _ ?_)
      exact CouponColours.weight_congr rfl (funext fun p => funext fun near => funext fun o =>
        funext fun i => congrArg R.obj (hnew μ ν p near o i)) _ _ (funext fun p =>
          funext fun near => funext fun o => hstate r p near o)
    · intro a ha
      rw [← htri]
      exact ⟨K.extend_mid_of_notMem hP _ _ (hnot a ha),
        K.extend_centre_of_notMem hP _ _ (hnot a ha)⟩
  have hv' := congrArg (coneSum R 0 false (fun i => !i.2) K.fst K.snd g y x₀ x₁ fun i =>
    s (K.centre i)) (funext fun μ => funext fun ν => funext fun r => hv μ ν r)
  refine hv'.trans ?_
  refine (hlin.map_smul _ _).trans (congrArg _ ?_)
  refine (map_sum (hlin.mk' _) _ _).trans ((Finset.sum_congr rfl fun m _ => ?_).trans
    (hM d χ s ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩ fun _ _ => ⟨fun _ => rfl, rfl⟩).symm)
  refine (hlin.map_smul _ _).trans (congrArg _ ?_)
  have key := (d.coupon c).coneSum_weight_behind R hγ hc hB hB' h₀ h₁ (fun p => hl p false) hn'
    (g := g) (x₀ := x₀) (x₁ := x₁) y (f 0) (f 2) (ρ := fun p o => ρ (Leg.tip ⟨c, p⟩, !o))
    (fun p o => hρ p _) (fun i => s (K.centre i)) u (fun p => m (Leg.tip (Γ := Γ) ⟨c, p⟩).1) htight
  refine Eq.trans ?_ (key.trans ?_)
  · rw [hfst', hsnd']
  · refine CouponColours.weight_congr rfl (funext fun p => funext fun near => funext fun o =>
      funext fun i => congrArg R.obj (hold p near o i).symm) _ _ (funext fun p => funext fun near =>
        funext fun o => ?_)
    cases near
    · rfl
    · exact congrArg s (DFunLike.congr_fun (hface p o) _).symm

end FurtherTheory.GraphHQFT

end
