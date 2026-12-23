/-
Struts marked by power series, in the proofs and officially.
-/
import Canon.Lemmas.Links2.ColouredDiagrams
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.StrutExponential
import Canon.Published2.BeadedStruts

/-!
# Struts with beads

The proofs mark the edges of a diagram at `m` rings by power series, and a marked diagram stands for
a series of diagrams with further legs. Officially a strut with a bead is the series of the struts
with hairs. With the bead as mark of the first end both series agree, and so do their sums over the
entries of a matrix.

## Main results

* `Published2.Links.Jacobi.freeSeriesEquiv`: the series of diagrams at free colours are the official
  series of diagrams with coloured legs.
* `Published2.Links.Jacobi.freeSeriesEquiv_strutSum`: the sums of struts agree.
-/

noncomputable section

open Jacobi Jacobi.TangleSpace SkeinStructure.LoopExpansion

namespace Published2.Links.Jacobi

section Diagrams

variable {m : ℕ} {i j : Fin m}

/-- A half-edge of the edge with hairs, as a half-edge of the strut with legs attached. -/
def hairHalf (n : HalfEdge (ringStrut i j).V (ringStrut i j).L → ℕ) :
    HairyEdge.Half (n (strutEnd i j)) → Beads.BeadedHalfEdge n
  | Sum.inl (v, a) => Sum.inl (Sum.inr ⟨strutEnd i j, v⟩, a)
  | Sum.inr (Sum.inl e) => Sum.inr (Sum.inl (Sum.inr (0, e)))
  | Sum.inr (Sum.inr v) => Sum.inr (Sum.inr ⟨strutEnd i j, v⟩)

variable {n : HalfEdge (ringStrut i j).V (ringStrut i j).L → ℕ} (hn : n (strutFoot i j) = 0)
include hn

/-- The two halves of a piece of the edge are joined. -/
theorem attachFun_start (p : Fin (n (strutEnd i j) + 1)) :
    Beads.attachFun (ringStrut i j).graph n (hairHalf n (HairyEdge.start p)) =
      hairHalf n (HairyEdge.stop p) := by
  have hp : n ((ringStrut i j).graph.pair (strutEnd i j)) = 0 := hn
  have hb : Beads.beyond (ringStrut i j).graph n (strutEnd i j) =
      hairHalf n (Sum.inr (Sum.inl true)) := dif_neg (by rw [hp]; exact lt_irrefl 0)
  cases p using Fin.cases with
  | zero =>
    change Beads.enter (ringStrut i j).graph n (strutEnd i j) = _
    by_cases h : 0 < n (strutEnd i j)
    · rw [show (0 : Fin (n (strutEnd i j) + 1)) = Fin.castSucc ⟨0, h⟩ from rfl,
        HairyEdge.stop_castSucc]
      exact dif_pos h
    · rw [show (0 : Fin (n (strutEnd i j) + 1)) = Fin.last _ from Fin.ext (by simp; omega),
        HairyEdge.stop_last]
      refine Eq.trans ?_ hb
      exact dif_neg h
  | succ v =>
    by_cases h : v.1 + 1 < n (strutEnd i j)
    · rw [show v.succ = Fin.castSucc ⟨v.1 + 1, h⟩ from rfl, HairyEdge.stop_castSucc]
      exact dif_pos h
    · have hs : HairyEdge.stop v.succ = Sum.inr (Sum.inl true) := by
        rw [show v.succ = Fin.last _ from Fin.ext (by simp; omega), HairyEdge.stop_last]
      rw [hs, ← hb]
      exact dif_neg h

/-- The edges of the strut with legs attached are those of the edge with hairs. -/
theorem attachFun_hairHalf (x : HairyEdge.Half (n (strutEnd i j))) :
    Beads.attachFun (ringStrut i j).graph n (hairHalf n x) = hairHalf n (HairyEdge.other x) := by
  have h (p) : Beads.attachFun (ringStrut i j).graph n (hairHalf n (HairyEdge.stop p)) =
      hairHalf n (HairyEdge.other (HairyEdge.stop p)) := by
    rw [← attachFun_start hn p, Beads.attachFun_attachFun, HairyEdge.other_stop]
  match x with
  | Sum.inl (v, 0) => rfl
  | Sum.inl (v, 1) => exact attachFun_start hn v.succ
  | Sum.inl (v, 2) => simpa using h v.castSucc
  | Sum.inr (Sum.inl false) => exact attachFun_start hn 0
  | Sum.inr (Sum.inl true) => simpa using h (Fin.last _)
  | Sum.inr (Sum.inr v) => rfl

/-- All attached legs are at the first end. -/
theorem exists_bead_eq (b : Beads.Bead n) : ∃ v, b = ⟨strutEnd i j, v⟩ := by
  obtain ⟨h, v⟩ := b
  rcases eq_strutEnd_or h with rfl | rfl
  · exact ⟨v, rfl⟩
  · exact (Fin.cast hn v).elim0

end Diagrams

section Spaces

variable (k : Type*) [CommRing k] {C : Type} {κ : C → SiteKind}
  [Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
  (h : κ = fun _ => SiteKind.asterisk)

/-- The algebra of diagrams at free colours is the official algebra of diagrams with coloured legs.
-/
def freeColoursEquiv : TangleSpace k κ ≃ₐ[k] OpenJacobi.ColouredSpace k C :=
  AlgEquiv.ofLinearEquiv
    (LinearEquiv.ofLinearMap (castKinds k h) (castKinds k h.symm) (by subst h; rfl)
      (by subst h; rfl) : TangleSpace k κ ≃ₗ[k] OpenJacobi.ColouredSpace k C)
    (by subst h; rfl) fun _ _ => by subst h; rfl

/-- The class of a diagram. -/
theorem freeColoursEquiv_of (D : TangleDiagram C) :
    freeColoursEquiv k h (of k κ D) = OpenJacobi.ColouredSpace.of k D :=
  castKinds_of k h D

/-- The isomorphism does not depend on how the free colours are written. -/
theorem freeColoursEquiv_castKinds {κ' : C → SiteKind}
    [Fact (∀ s, κ' s = SiteKind.interval ∨ κ' s = SiteKind.asterisk)] (e : κ' = κ)
    (x : TangleSpace k κ') :
    freeColoursEquiv k h (castKinds k e x) = freeColoursEquiv k (e.trans h) x := by
  subst e
  rfl

/-- The isomorphism keeps the degrees. -/
theorem freeColoursEquiv_mem (d : ℕ) (x : TangleSpace k κ) (hx : x ∈ degreePart k κ d) :
    (freeColoursEquiv k h).toAlgHom x ∈ OpenJacobi.ColouredSpace.degreePart k C d := by
  subst h
  exact hx

/-- The inverse isomorphism keeps the degrees. -/
theorem freeColoursEquiv_symm_mem (d : ℕ) (x : OpenJacobi.ColouredSpace k C)
    (hx : x ∈ OpenJacobi.ColouredSpace.degreePart k C d) :
    (freeColoursEquiv k h).symm.toAlgHom x ∈ degreePart k κ d := by
  subst h
  exact hx

/-- The algebra of series of diagrams at free colours is the official algebra of series of diagrams
with coloured legs. -/
def freeSeriesEquiv : GradedCompletion (degreePart k κ) ≃ₐ[k] OpenJacobi.ColouredSeries k C :=
  AlgEquiv.ofAlgHom (GradedCompletion.map _ (freeColoursEquiv_mem k h))
    (GradedCompletion.map _ (freeColoursEquiv_symm_mem k h))
    (AlgHom.ext fun x => GradedCompletion.ext fun d =>
      (GradedCompletion.component_map _ (freeColoursEquiv_mem k h) d _).trans <|
        (congrArg _ (GradedCompletion.component_map _ (freeColoursEquiv_symm_mem k h) d x)).trans
          ((freeColoursEquiv k h).apply_symm_apply _))
    (AlgHom.ext fun x => GradedCompletion.ext fun d =>
      (GradedCompletion.component_map _ (freeColoursEquiv_symm_mem k h) d _).trans <|
        (congrArg _ (GradedCompletion.component_map _ (freeColoursEquiv_mem k h) d x)).trans
          ((freeColoursEquiv k h).symm_apply_apply _))

/-- The isomorphism of the algebras of series acts on each term. -/
theorem component_freeSeriesEquiv (d : ℕ) (x : GradedCompletion (degreePart k κ)) :
    GradedCompletion.component _ d (freeSeriesEquiv k h x) =
      freeColoursEquiv k h (GradedCompletion.component _ d x) :=
  GradedCompletion.component_map _ (freeColoursEquiv_mem k h) d x

end Spaces

variable {m : ℕ}

/-- The sites of the rings are free colours. -/
theorem ringKinds_eq :
    ringKinds m SiteKind.asterisk SiteKind.asterisk = fun _ => SiteKind.asterisk := by
  funext s
  cases s <;> rfl

variable (k : Type*) [Field k]

/-- The colour of a leg of the official strut with hairs. -/
theorem site_hairyStrut (i j : Fin m) (N : ℕ) (l : Bool ⊕ Fin N) :
    (BeadedStruts.hairyStrut i j N).site l =
      l.elim (fun e => some (if e then j else i)) fun _ => none :=
  TangleDiagram.site_eq_of_mem _ (Finset.mem_toList.2 (Finset.mem_filter.2
    ⟨Finset.mem_univ l, rfl⟩) : l ∈ (BeadedStruts.hairyStrut i j N).legs _)

/-- A marked strut, without legs at its second end, is the official strut with hairs. -/
theorem freeColoursEquiv_term {i j : Fin m}
    {n : HalfEdge (ringStrut i j).V (ringStrut i j).L → ℕ} (hn : n (strutFoot i j) = 0)
    (h : Beads.withColour (fun _ : Fin m => SiteKind.asterisk) = fun _ => SiteKind.asterisk) :
    freeColoursEquiv k h (Beads.term k _ (ringStrut i j) n) =
      OpenJacobi.ColouredSpace.of k (BeadedStruts.hairyStrut i j (n (strutEnd i j))) := by
  rw [Beads.term, freeColoursEquiv_of]
  symm
  let b (v : Fin (n (strutEnd i j))) : Beads.Bead n := ⟨strutEnd i j, v⟩
  have hb : Function.Injective b := fun v w e => eq_of_heq (Sigma.mk.inj_iff.1 e).2
  let f : Fin (n (strutEnd i j)) ≃ (Beads.attach (ringStrut i j) n).V :=
    Equiv.ofBijective (fun v => Sum.inr (b v)) ⟨fun v w e => hb (Sum.inr_injective e), by
      rintro (v | c)
      · exact v.elim
      · obtain ⟨v, rfl⟩ := exists_bead_eq hn c
        exact ⟨v, rfl⟩⟩
  let g : Bool ⊕ Fin (n (strutEnd i j)) ≃ (Beads.attach (ringStrut i j) n).L :=
    Equiv.ofBijective (Sum.map (fun e => Sum.inr (0, e)) b)
      ⟨Function.Injective.sumMap (fun e e' h => congrArg Prod.snd (Sum.inr_injective h)) hb, by
        rintro ((v | ⟨u, e⟩) | c)
        · exact v.elim
        · obtain rfl := Subsingleton.elim u 0
          exact ⟨Sum.inl e, rfl⟩
        · obtain ⟨v, rfl⟩ := exists_bead_eq hn c
          exact ⟨Sum.inr v, rfl⟩⟩
  have hfg (x) : TangleDiagram.halfEdgeEquiv f g x = hairHalf n x := by
    rcases x with ⟨v, a⟩ | (e | v) <;> rfl
  refine TangleSpace.of_eq_of_site (D := BeadedStruts.hairyStrut i j (n (strutEnd i j)))
    (E := Beads.attach (ringStrut i j) n) f g (fun x => ?_) fun l => ?_
  · exact (congrArg _ (hfg x)).trans ((attachFun_hairHalf hn x).trans (hfg _).symm)
  · refine Eq.trans (TangleDiagram.site_eq_of_mem _ ?_) (site_hairyStrut i j _ l).symm
    rcases l with e | v
    · have he : (ringStrut i j).site (Sum.inr (0, e)) = if e then j else i := by
        rw [site_strutsBeside]
        cases e <;> rfl
      exact List.mem_map_of_mem (he ▸ TangleDiagram.mem_legs_site _ _)
    · exact List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ _))

/-- The terms of the official strut with a bead. -/
theorem component_succ_beadedStrut (i j : Fin m) (s : PowerSeries k) (N : ℕ) :
    GradedCompletion.component _ (N + 1) (BeadedStruts.beadedStrut i j s) =
      PowerSeries.coeff N s • OpenJacobi.ColouredSpace.of k (BeadedStruts.hairyStrut i j N) :=
  (PowerSeries.coeff_succ_X_mul _ _).trans (PowerSeries.coeff_mk _ _)

/-- **The series of a marked strut** is the official series of the strut with this bead. -/
theorem freeColoursEquiv_strutExpand (i j : Fin m) (s : PowerSeries k)
    (h : Beads.withColour (fun _ : Fin m => SiteKind.asterisk) = fun _ => SiteKind.asterisk)
    (d : ℕ) : freeColoursEquiv k h (strutExpand k i j s d) =
      GradedCompletion.component _ d (BeadedStruts.beadedStrut i j s) := by
  have hd : (ringStrut i j).degree = 1 := by
    change (Fintype.card Empty + Fintype.card (Empty ⊕ Fin 1 × Bool)) / 2 = 1
    simp
  change freeColoursEquiv k h (Beads.expand k _ (ringStrut i j)
    (Function.update (fun _ => 1) (strutEnd i j) s) d) = _
  cases d with
  | zero =>
    rw [Beads.expand_eq_zero_of_lt k _ _ _ (by omega), map_zero]
    exact (PowerSeries.coeff_zero_X_mul _).symm
  | succ N =>
    have hother : ∀ x, ¬(x ≠ strutEnd i j ∧ x ≠ strutFoot i j) := fun x hx =>
      (eq_strutEnd_or x).elim hx.1 hx.2
    let n₀ := Function.update (0 : HalfEdge (ringStrut i j).V (ringStrut i j).L → ℕ)
      (strutEnd i j) N
    have h₀ : n₀ (strutFoot i j) = 0 := Function.update_of_ne (strutFoot_ne i j) _ _
    have h₁ : n₀ (strutEnd i j) = N := Function.update_self _ _ _
    have hsum (n : HalfEdge (ringStrut i j).V (ringStrut i j).L → ℕ) :
        ∑ x, n x = n (strutEnd i j) + n (strutFoot i j) :=
      Fintype.sum_eq_add _ _ (strutFoot_ne i j).symm fun x hx => absurd hx (hother x)
    have hprod (n : HalfEdge (ringStrut i j).V (ringStrut i j).L → ℕ) :
        ∏ x, PowerSeries.coeff (n x)
          (Function.update (fun _ => (1 : PowerSeries k)) (strutEnd i j) s x) =
        PowerSeries.coeff (n (strutEnd i j)) s * PowerSeries.coeff (n (strutFoot i j)) 1 := by
      rw [Fintype.prod_eq_mul _ _ (strutFoot_ne i j).symm fun x hx => absurd hx (hother x),
        Function.update_self, Function.update_of_ne (strutFoot_ne i j)]
    rw [Beads.expand, Finset.sum_eq_single n₀, hprod, h₀, h₁, PowerSeries.coeff_zero_one, mul_one,
      map_smul, freeColoursEquiv_term k h₀, h₁]
    · exact (component_succ_beadedStrut k i j s N).symm
    · intro n hn hne
      rw [hprod, PowerSeries.coeff_one, if_neg, mul_zero, zero_smul]
      intro hf
      refine hne (funext fun x => ?_)
      have := Beads.mem_degreeSet.1 hn
      rw [hsum, hd, hf] at this
      rcases eq_strutEnd_or x with hx | hx
      · exact hx ▸ (show n (strutEnd i j) = N by omega).trans h₁.symm
      · exact hx ▸ hf.trans h₀.symm
    · intro hn
      refine absurd (Beads.mem_degreeSet.2 ?_) hn
      rw [hsum, hd, h₀, h₁, add_comm]

variable [CharZero k]

/-- **The sums of struts agree.**  For every matrix `D` of power series the isomorphism takes
`SkeinStructure.LoopExpansion.strutSum D` to `Published2.BeadedStruts.strutSum D`. -/
theorem freeSeriesEquiv_strutSum (D : Matrix (Fin m) (Fin m) (PowerSeries k)) :
    freeSeriesEquiv k ringKinds_eq (SkeinStructure.LoopExpansion.strutSum D) =
      BeadedStruts.strutSum D := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_freeSeriesEquiv, component_strutSum, freeColoursEquiv_castKinds]
  simp only [BeadedStruts.strutSum, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply,
    freeColoursEquiv_strutExpand]

end Published2.Links.Jacobi
