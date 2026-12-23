/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Attach.Sum
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Annulus
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Collar
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Weight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Strips

/-!
# State sums with and without an inserted coupon

The exterior of a ribbon graph with an inserted coupon is that of the graph without it, with a
collar attached.  The state sum of this collar makes the weight of the graph without the coupon from
that of the graph with it.

## Main results

* `FurtherTheory.GraphHQFT.Dress.IsBead.sum_eq`: both graphs have the same state sum.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum
open DefectTQFT.SurgeryHQFT (colourDeg)
open FieldTheoryResults.CutExterior (cellKind wholeSegment)
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)
open TensorCat.Grading FurtherTheorems.GraphHQFT
open FurtherTheory.GraphHQFT.RibbonGraph (ringSheet ringLeft ringNear)
open FieldTheoryResults.Orbifold (faceMapping)
open FieldTheoryResults.RimSystem (systemSumWith systemSumWith_sum_mul)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  [RightRigidCategory γ.GCentre] [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {hS : IsGCentreConstruction γ S} {R R' : Reps k γ} {V U : γ.GCentre}
  {κ : ∀ (e : Bool) (A : C), A ⊗ (signed e V).1 ⟶ (signed e U).1 ⊗ A}
  {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W}

/-- The triangles of the sheets around half an arc by their places. -/
theorem RibbonGraph.ringSheet_cellNumber (h : Fin Γ.arcs × Bool) (near o : Bool) :
    ringSheet h (cellNumber near (o == h.2)) = ((h, !o), near) := by
  obtain ⟨r, e⟩ := h
  cases near <;> cases o <;> cases e <;> rfl

/-- **The weight of half an arc** for labels and states on its sheets. -/
theorem halfArc_eq_ringArc (h : Fin Γ.arcs × Bool)
    (t : Γ.Flank × Bool → C(stdSimplex ℝ (Fin 3), W.W)) (χ : W.W → R'.Label) (s : W.W → ℕ)
    (m n : ℕ) :
    halfArc (GCentre.forget γ) (fun o => (!o) != h.2) h.2 (κ (h.2 != false))
        (fun near o i => R'.obj (χ (t ((h, !o), near) (sideMiddlePoint i))))
        (fun near o => s (t ((h, !o), near) stdSimplex.barycenter)) m n =
      ringArc κ h.2 (fun m i => χ (backwards (t (ringSheet h m)) (sideMiddlePoint i)))
        (fun m => s (backwards (t (ringSheet h m)) stdSimplex.barycenter)) m n := by
  have e₁ : (fun o => (!o) != h.2) = fun o => o == h.2 := by
    funext o
    cases o <;> cases h.2 <;> rfl
  unfold ringArc
  simp only [RibbonGraph.ringSheet_cellNumber, backwards_apply, map_rev_sideMiddlePoint,
    Fin.rev_rev, map_rev_barycenter, e₁]

/-- The weight around a new coupon depends on the ends of the collar only. -/
theorem beadWeight_congr (Δ : R.Dual R')
    (κ : ∀ (e : Bool) (A : C), A ⊗ (signed e V).1 ⟶ (signed e U).1 ⊗ A) {m n : ℕ}
    {μ μ' : slotPattern.Space → R.Label} {r r' : slotPattern.Space → ℕ}
    (hμ : ∀ o e m i, μ (slotFace o e m (sideMiddlePoint i)) =
      μ' (slotFace o e m (sideMiddlePoint i)))
    (hr : ∀ o e m, r (slotFace o e m stdSimplex.barycenter) =
      r' (slotFace o e m stdSimplex.barycenter)) :
    beadWeight Δ κ m n μ r = beadWeight Δ κ m n μ' r' := by
  have e₁ : (fun o e m i => Δ.label.symm (μ (slotFace o e m (sideMiddlePoint i)))) =
      fun o e m i => Δ.label.symm (μ' (slotFace o e m (sideMiddlePoint i))) := by simp only [hμ]
  have e₂ : (fun o e m => r (slotFace o e m stdSimplex.barycenter)) =
      fun o e m => r' (slotFace o e m stdSimplex.barycenter) := by simp only [hr]
  unfold beadWeight
  rw [e₁, e₂]

/-- The sign of a face of the collar on the old annulus. -/
theorem outgoing_slotFace {b : Fin (slotPattern.collarSystem id).card × Fin 4} {m : Fin 4}
    (h : ∀ q, faceMapping (slotPattern.collarSystem id) b q = slotFace false true m q) :
    (slotPattern.collarSystem id).outgoing b = !ringLeft m := by
  obtain ⟨i, hi⟩ : ∃ i : Fin slotPattern.card,
      (wholeSegment Nat.one_pos).doubleIndex.symm i = ((⟨0, Nat.one_pos⟩, cellKind m), true) :=
    ⟨_, Equiv.symm_apply_apply _ _⟩
  have e : ∀ q, faceMapping (slotPattern.collarSystem id) (slotPattern.innerFace id i) q =
      slotFace false true m q := fun q => (slotPattern.cell_innerFace id i q).trans
    (congrArg (fun d => slotPattern.inner ((wholeSegment Nat.one_pos).doubleTri [] d q)) hi)
  have hb' : b = slotPattern.innerFace id i := eq_of_inner_eq
    (slotPattern.mate_innerFace id i) (q := stdSimplex.barycenter) (q' := stdSimplex.barycenter)
    (fun l => (stdSimplex.barycenter_apply l).trans_ne (by simp)) ((h _).trans (e _).symm)
  rw [hb', slotPattern.outgoing_innerFace]
  refine congrArg not ((congrArg (wholeSegment Nat.one_pos).cellPositive hi).trans ?_)
  fin_cases m <;> rfl

namespace Dress.IsBead

variable [Nonempty R.Label] (hR : IsStandard hS R') (Δ : R.Dual R') {J : Γ.Insertion Γ'} {ι : Type}
  [Finite ι] {tip : ι → Fin Γ.arcs × Bool} {tip' : ι → Fin Γ'.arcs × Bool}
  {d : Dress (GCentre.forget γ) Γ tip} {d' : Dress (GCentre.forget γ) Γ' tip'}
  (B : d.IsBead J d' V U κ) {u v : G} {θ : U ≅ (S.action.F u).obj V} (hκ : PassesBehind hS u θ κ)
  (hV : γ.component v V.1) (ht : Bijective (endOf tip)) {X : Type v'} [TopologicalSpace X] {x : X}
  {φ : FundamentalGroup.Concat X x ≃* G} {g : C(↥Γ.supportᶜ, X)} {η : ∀ q, Path (g q) x} {K : Type}
  {tri : (Γ.Flank × Bool) ⊕ K → C(stdSimplex ℝ (Fin 3), W.W)}
  {f : (Γ'.Flank × Bool) ⊕ K → C(stdSimplex ℝ (Fin 3), W.W)}
  {t : Γ.Flank × Bool → C(stdSimplex ℝ (Fin 3), W.W)}
  {t' : Γ'.Flank × Bool → C(stdSimplex ℝ (Fin 3), W.W)} (h₁ : ∀ c, tri (.inl c) = backwards (t c))
  (h₂ : ∀ c, f (.inl c) = backwards (t' c)) (h₃ : ∀ i, f (.inr i) = tri (.inr i))
  (h₄ : ∀ h ≠ (J.whole, true), ∀ o near, t' ((J.half h, o), near) = t ((h, o), near))
  {A : (Γ.region g η tri).Attachment f φ (slotPattern.collarSystem id) (Fin 4)}
  (hA₁ : A.first = fun m => .inl (ringSheet (J.whole, true) m))
  (hA₂ : ∀ m q, faceMapping (slotPattern.collarSystem id) (A.second m) q = slotFace false true m q)
  (hA₃ : ∀ e m q, A.place (slotFace true e m q) = f (.inl (ringSheet (J.piece e, e) m)) q)
  (hA₄ : ∀ m q, A.place (slotFace false false m q) =
    f (.inl (ringSheet (J.piece false, true) m)) q)
  {δ : Fin 4 → Fin 3 → G} (hδ : ∀ m l, (Γ.region g η tri).IsSideDegree φ (A.first m) l (δ m l))
  (hδ₁ : δ 2 0 = 1) (hδ₂ : δ 2 2 = u⁻¹)
  (hδ₃ : ∀ T : ((Γ.region g η tri).withTriangles f).System φ, (∀ z, T.gauge z = 1) → ∀ o e m l,
    colourDeg (T.degree.comap (A.lift T)) (slotPattern.collarSystem id)
      (slotFace o e m (sideMiddlePoint l)) = δ m l)
  (hs : ∀ (T : (Γ.region g η tri).System φ) m b, T.system.mate b = none →
    (∀ q, T.place (faceMapping T.system b q) = tri (.inl (ringSheet (J.whole, true) m)) q) →
      T.system.outgoing b = ringLeft m)
  {Ω : (W.W → R.Label) → (W.W → ℕ) → k}
  (hΩ : ∀ ⦃χ χ' s s'⦄, (∀ i m, χ (tri (.inr i) (sideMiddlePoint m)) =
    χ' (tri (.inr i) (sideMiddlePoint m))) → (∀ i, s (tri (.inr i) stdSimplex.barycenter) =
      s' (tri (.inr i) stdSimplex.barycenter)) → Ω χ s = Ω χ' s') (out : ι → Bool) (n : ι → ℕ)

include hR Δ B hκ hV ht h₁ h₂ h₃ h₄ hA₁ hA₂ hA₃ hA₄ hδ hδ₁ hδ₂ hδ₃ hs hΩ

/-- **The state sums with and without an inserted coupon** agree. -/
theorem sum_eq (hP : (Γ.region g η tri).IsRegular)
    (hP' : ((Γ.region g η tri).withTriangles f).IsRegular) :
    ((Γ.region g η tri).withTriangles f).sum φ R (fun χ s => Ω χ s *
        d'.weight (fun a => a.2 != a.1.2) out n R' t' (Δ.label.symm ∘ χ) s) =
      (Γ.region g η tri).sum φ R fun χ s => Ω χ s *
        d.weight (fun a => a.2 != a.1.2) out n R' t (Δ.label.symm ∘ χ) s := by
  have b₁ : ∀ c m, t c (sideMiddlePoint m) = tri (.inl c) (sideMiddlePoint m.rev) := fun c m => by
    rw [h₁, backwards_apply, map_rev_sideMiddlePoint, Fin.rev_rev]
  have b₂ : ∀ c, t c stdSimplex.barycenter = tri (.inl c) stdSimplex.barycenter := fun c => by
    rw [h₁, backwards_apply, map_rev_barycenter]
  have b₃ : ∀ c m, t' c (sideMiddlePoint m) = f (.inl c) (sideMiddlePoint m.rev) := fun c m => by
    rw [h₂, backwards_apply, map_rev_sideMiddlePoint, Fin.rev_rev]
  have b₄ : ∀ c, t' c stdSimplex.barycenter = f (.inl c) stdSimplex.barycenter := fun c => by
    rw [h₂, backwards_apply, map_rev_barycenter]
  obtain ⟨h₀, hh₀⟩ := ht.2 (J.whole, true)
  choose N c hold hnew using fun ob s => B.exists_openWeight_eq (k := k)
    (fun x y => sphericalTrace_comp_asOutput hR.isPivotalFunctor U x y) ht
    (ρ := fun a => a.2 != a.1.2) (ρ' := fun a => a.2 != a.1.2) (fun _ _ => rfl) out n hh₀ ob s
  let ob (χ : W.W → R.Label) (h : Γ.Leg ⊕ ι) (near o : Bool) (i : Fin 3) : C :=
    R'.obj (Δ.label.symm (χ (t ((endOf tip h, !o), near) (sideMiddlePoint i))))
  let st (s : W.W → ℕ) (h : Γ.Leg ⊕ ι) (near o : Bool) : ℕ :=
    s (t ((endOf tip h, !o), near) stdSimplex.barycenter)
  refine A.sum_eq hP hP' hR.isGFusion (Δ.categoryDim_eq.trans_ne hR.categoryDim_ne_zero)
    (slotPattern.isGlued_collarSystem id) ?_ hδ (tri := slotFace false true)
    (fun m q => (hA₂ m q).symm) ?_ ?_ (Φ := fun χ s μ r => Ω χ s * ∑ x ∈ N (ob χ) (st s),
      c (ob χ) (st s) x * beadWeight Δ κ x.1 x.2 μ r) ?_ ?_ ?_ ?_
  · intro T m b hb h
    rw [outgoing_slotFace (hA₂ m), hs T m b hb fun q => (h q).trans (by rw [hA₁]; rfl)]
  · intro χ χ' s s' hχ hs'
    refine congrArg₂ (· * ·) (hΩ (fun i m => ?_) fun i => ?_) (d'.weight_congr _ _ _ R'
      (fun c m => ?_) fun c => ?_)
    · rw [← h₃]
      exact hχ (.inr i) m
    · rw [← h₃]
      exact hs' (.inr i)
    · rw [b₃]
      exact congrArg Δ.label.symm (hχ (.inl c) _)
    · rw [b₄]
      exact hs' (.inl c)
  · intro χ χ' s s' hχ hs'
    refine congrArg₂ (· * ·) (hΩ (fun i m => hχ (.inr i) m) fun i => hs' (.inr i))
      (d.weight_congr _ _ _ R' (fun c m => ?_) fun c => ?_)
    · rw [b₁]
      exact congrArg Δ.label.symm (hχ (.inl c) _)
    · rw [b₂]
      exact hs' (.inl c)
  · intro μ r χ χ' s s' hχ hs'
    have e₁ : ob χ = ob χ' := by
      funext h near o i
      exact congrArg (fun l => R'.obj (Δ.label.symm l)) (by rw [b₁]; exact hχ (.inl _) _)
    have e₂ : st s = st s' := by
      funext h near o
      show s (t _ _) = s' (t _ _)
      rw [b₂]
      exact hs' (.inl _)
    simp only [e₁, e₂]
    rw [hΩ (fun i m => hχ (.inr i) m) fun i => hs' (.inr i)]
  · intro χ s μ μ' r r' hμ hr
    have e₁ : ∀ o e m i, μ (slotFace o e m (sideMiddlePoint i)) =
        μ' (slotFace o e m (sideMiddlePoint i)) := fun o e m i => by
      obtain ⟨a, ha⟩ := exists_faceMapping_eq_slotFace o e m
      rw [← ha]
      exact hμ (faceMapping_side_mem (slotPattern.collarSystem id) a i)
    have e₂ : ∀ o e m, r (slotFace o e m stdSimplex.barycenter) =
        r' (slotFace o e m stdSimplex.barycenter) := fun o e m => by
      obtain ⟨a, ha⟩ := exists_faceMapping_eq_slotFace o e m
      rw [← ha]
      exact hr ((slotPattern.collarSystem id).mem_faceCentres.2 ⟨a.1, a.2, rfl⟩)
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun x _ => congrArg (_ * ·)
      (beadWeight_congr Δ κ e₁ e₂))
  · intro χ s
    let l (o e : Bool) (m : Fin 4) (i : Fin 3) : R'.Label :=
      Δ.label.symm (χ (A.place (slotFace o e m (sideMiddlePoint i))))
    let r (o e : Bool) (m : Fin 4) : ℕ := s (A.place (slotFace o e m stdSimplex.barycenter))
    let ob' (h : Γ'.Leg ⊕ ι) (near o : Bool) (i : Fin 3) : C :=
      R'.obj (Δ.label.symm (χ (t' ((endOf tip' h, !o), near) (sideMiddlePoint i))))
    let st' (h : Γ'.Leg ⊕ ι) (near o : Bool) : ℕ :=
      s (t' ((endOf tip' h, !o), near) stdSimplex.barycenter)
    have new : ∀ {h : Γ'.Leg ⊕ ι} {p : Fin Γ'.arcs} {e o₁ e₁ : Bool}, endOf tip' h = (p, e) →
        (∀ m q, A.place (slotFace o₁ e₁ m q) = f (.inl (ringSheet (p, e) m)) q) →
        ob' h = (fun near o i => R'.obj (l o₁ e₁ (cellNumber near (o == e)) i.rev)) ∧
          st' h = fun near o => r o₁ e₁ (cellNumber near (o == e)) := by
      intro h p e o₁ e₁ hh hf
      refine ⟨funext₃ fun near o i => ?_, funext₂ fun near o => ?_⟩
      · show R'.obj (Δ.label.symm (χ (t' _ _))) = R'.obj (Δ.label.symm (χ (A.place _)))
        rw [b₃, hf, hh, RibbonGraph.ringSheet_cellNumber (p, e)]
      · show s (t' _ _) = s (A.place _)
        rw [b₄, hf, hh, RibbonGraph.ringSheet_cellNumber (p, e)]
    have e₁ := fun e => new (h := .inl (J.inner e)) (J.tip_inner e) (hA₃ e)
    have e₂ := new (h := J.endOld h₀) (by rw [B.endOf_old, hh₀, J.half_whole]; rfl) hA₄
    have old : ∀ i ∉ range A.first, ∀ q, A.move.map (tri i q) = tri i q := A.map_face
    have hr : ∀ i, .inr i ∉ range A.first := fun i => by
      rw [hA₁]
      rintro ⟨m, hm⟩
      exact nomatch hm
    refine congrArg₂ (· * ·) (hΩ (fun i m => congrArg χ (old _ (hr i) _).symm) fun i =>
      congrArg s (old _ (hr i) _).symm) ((hnew (ob (χ ∘ A.move.map)) (st (s ∘ A.move.map)) ob' st'
        (fun h hh => ?_) (fun o => ?_) fun e => ?_).trans (Finset.sum_congr rfl fun x _ =>
          congrArg (_ * ·) ?_))
    · have hn : endOf tip h ≠ (J.whole, true) := fun e => hh (ht.1 (e.trans hh₀.symm))
      have hm : ∀ o near q, A.move.map (t ((endOf tip h, o), near) q) =
          t' ((endOf tip' (J.endOld h), o), near) q := fun o near q => by
        have e := old (.inl ((endOf tip h, o), near)) (by
          rw [hA₁]
          rintro ⟨m, hm⟩
          exact hn (congrArg (·.1.1) (Sum.inl.inj hm)).symm) (stdSimplex.map Fin.rev q)
        rw [h₁, backwards_apply, map_rev_map_rev] at e
        rw [e, B.endOf_old, h₄ _ hn]
      exact ⟨funext₃ fun near o i => congrArg (fun w => R'.obj (Δ.label.symm (χ w))) (hm ..).symm,
        funext₂ fun near o => congrArg s (hm ..).symm⟩
    · rw [e₂.1]
      refine congrArg (fun w => R'.obj (Δ.label.symm (χ w))) ?_
      have e := A.face_eq (cellNumber true (o == true)) (sideMiddlePoint 1)
      rw [hA₂, hA₁] at e
      refine Eq.trans ?_ (e.trans ?_)
      · refine congrArg A.place (slotSide_eq_iff.2 ?_)
        cases o <;> decide
      · show A.move.map (tri (.inl (ringSheet (J.whole, true) (cellNumber true (o == true)))) _) =
          A.move.map (t _ _)
        rw [b₁, hh₀, RibbonGraph.ringSheet_cellNumber (J.whole, true)]
        rfl
    · rw [(e₁ e).1, (e₁ !e).1]
      refine congrArg (fun w => R'.obj (Δ.label.symm (χ (A.place w)))) (slotSide_eq_iff.2 ?_)
      cases e <;> decide
    · have eρ : ∀ e, (fun o : Bool => (!o) != e) = fun o => o == e := fun e => by
        funext o
        cases o <;> cases e <;> rfl
      rw [(e₁ true).1, (e₁ true).2, (e₁ false).1, (e₁ false).2, e₂.1, e₂.2]
      simp only [beadWeight, ringArc, eρ]
      rfl
  · intro T hT χ s c₁ hχ hs'
    have hc : ∀ m i, χ (backwards (t (ringSheet (J.whole, true) m)) (sideMiddlePoint i)) =
        c₁.label m i := fun m i => by
      rw [← hχ m i, ← h₁, hA₁]
      rfl
    have hc' : ∀ m, s (backwards (t (ringSheet (J.whole, true) m)) stdSimplex.barycenter) =
        c₁.state m := fun m => by
      rw [← hs' m, ← h₁, hA₁]
      rfl
    have hw : d.weight (fun a => a.2 != a.1.2) out n R' t (Δ.label.symm ∘ χ) s =
        ∑ x ∈ N (ob χ) (st s), c (ob χ) (st s) x *
          ringArc κ true (fun m i => Δ.label.symm (c₁.label m i)) c₁.state x.1 x.2 := by
      refine (hold (ob χ) (st s)).trans (Finset.sum_congr rfl fun x _ => congrArg (_ * ·) ?_)
      have e₁ : ob χ h₀ = fun near o i => R'.obj ((Δ.label.symm ∘ χ)
          (t (((J.whole, true), !o), near) (sideMiddlePoint i))) := by
        simp only [ob, hh₀]
        rfl
      have e₂ : st s h₀ = fun near o => s (t (((J.whole, true), !o), near)
          stdSimplex.barycenter) := by
        simp only [st, hh₀]
      rw [e₁, e₂]
      exact (halfArc_eq_ringArc (κ := κ) (J.whole, true) t (Δ.label.symm ∘ χ) s x.1 x.2).trans
        (congrArg₂ (fun l s => ringArc κ true l s x.1 x.2)
          (funext₂ fun m i => congrArg Δ.label.symm (hc m i)) (funext hc'))
    have key := fun x : ℕ × ℕ => norm_mul_systemSumWith_bead hR Δ hκ hV (tri := slotFace false true)
      (fun m m' q q' => slotFace_eq_iff.trans (by simp)) (hδ₃ T hT) hδ₁ hδ₂ c₁ x.1 x.2
    have e (a b y : k) : c₁.norm * (a * b * y) = a * (b * (c₁.norm * y)) := by ring
    rw [hw, Finset.mul_sum]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun x _ =>
      congrArg (fun y => Ω χ s * (c (ob χ) (st s) x * y)) (key x))
    refine Eq.trans ?_ (Finset.sum_congr rfl fun x _ => e _ _ _)
    rw [← Finset.mul_sum, ← systemSumWith_sum_mul]
    refine congrArg (fun F => c₁.norm * systemSumWith _ _ _ _ _ _ _ _ F) (funext₂ fun μ r => ?_)
    have e (i a b y : k) : i * (a * (b * y)) = a * b * (i * y) := by ring
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => (e _ _ _ _).trans ?_
    congr

end Dress.IsBead

end FurtherTheory.GraphHQFT

end
