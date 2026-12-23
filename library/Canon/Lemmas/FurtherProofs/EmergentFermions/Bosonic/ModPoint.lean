import Canon.Lemmas.FurtherProofs.EmergentFermions.Bosonic.OfMap
import Canon.Lemmas.FurtherProofs.EmergentFermions.Bosonic.OfPhase

/-!
# Classes modulo the point without emergent fermions

For a finite supergroup `(G, 1)` every supercohomology class modulo the point is that of an
invariant cocycle of degree four, which is a coboundary if the class vanishes.
-/

open CategoryTheory Opposite HigherFusion StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions.Family

/-- The family of the inverse cocycles. -/
noncomputable def inv {V : Type} (Φ : Family V) : Family V where
  val γ v := inverse (Φ.val γ v)
  parity_eq := Φ.parity_eq
  val_comp φ γ v := by
    rw [Φ.val_comp]
    rfl
  val_shift p γ v := by
    rw [Φ.val_shift]
    exact inverse_translate p (Φ.val γ v)

/-- The pullback of the class of a family. -/
theorem map_cls {S T : FiniteSupergroup.{0}} (hS : S.parity = 1) (hT : T.parity = 1)
    (f : FiniteSupergroup.Hom S T) {Φ : Family T.carrier} (h : Φ.IsInvariant)
    (h' : (Φ.comap f.1).IsInvariant) :
    supercohomologyFour.map (classifyingMap f).op (cls hT h) = cls hS h' := rfl

variable {S : FiniteSupergroup.{0}} (hS : S.parity = 1)

/-- Every class modulo the point is that of a cocycle of degree four. -/
theorem exists_mk_cls_ofPhase (x : SupercohomologyModPoint S) :
    ∃ (ν : _) (hν : _) (h : (ofPhase ν hν).IsInvariant), QuotientAddGroup.mk (cls hS h) = x := by
  induction x using QuotientAddGroup.induction_on with | H x
  obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective x
  let Φ := ofMap hS f
  have hΦ : Φ.IsInvariant := isInvariant_ofMap hS f
  let N : Family Unit := Φ.inv.comap fun _ => 1
  have hN : IsInvariant (S := .point) N := fun _ => rfl
  have hM : (N.comap S.toPoint.1).IsInvariant := fun _ => rfl
  have h0 {ι : Type} (γ : Pairing ι) (x : S.carrier) :
      (Φ.add (N.comap S.toPoint.1)).val γ (fun _ => x) = zeroWith γ.val := by
    have h1 : Φ.val γ (fun _ => 1) = Φ.val γ fun _ => x := by
      rw [← hΦ.val_mul γ (fun _ => 1) x, one_mul]
    exact (stack_congr (congrArg inverse h1) _).trans
      ((stack_inverse _).trans (congrArg zeroWith (Φ.parity_eq _ _)))
  obtain ⟨ν, hν, e⟩ := exists_reduce_eq h0
  obtain ⟨h1, e1⟩ := cls_reduce hS (hΦ.add hM)
  revert h1
  rw [e]
  intro h1 e1
  refine ⟨ν, hν, h1, ?_⟩
  rw [e1, cls_add hS hΦ hM, ← cls_ofMap hS f]
  refine QuotientAddGroup.eq.2 ⟨-cls (S := .point) rfl hN, ?_⟩
  rw [map_neg, neg_add_rev, neg_add_cancel_right]
  exact congrArg Neg.neg (map_cls hS rfl S.toPoint hN hM)

theorem comap_id {V : Type} (Φ : Family V) : Φ.comap id = Φ := rfl

theorem apply_eq_of_comap_eq {U V W : Type} {ν : V → V → V → V → V → Additive ℂˣ}
    {ν' : W → W → W → W → W → Additive ℂˣ} {hν : ∀ a b c d e g, deltaFour ν a b c d e g = 0}
    {hν' : ∀ a b c d e g, deltaFour ν' a b c d e g = 0} {a : U → V} {b : U → W}
    (h : (ofPhase ν hν).comap a = (ofPhase ν' hν').comap b) (p q r s t : U) :
    ν (a p) (a q) (a r) (a s) (a t) = ν' (b p) (b q) (b r) (b s) (b t) :=
  congrArg (fun Φ : Family U => (Φ.val (.pentachoron 0) ![p, q, r, s, t]).phase 0 1 2 3 4) h

/-- A family over `G × {0, 1}` with an end that is trivial gives a coboundary. -/
theorem exists_deltaThree_of_comap {G : Type} [Group G] {ν : G → G → G → G → G → Additive ℂˣ}
    {hν : ∀ a b c d e g, deltaFour ν a b c d e g = 0}
    (h : ∀ a b c d, ν a a b c d = 0 ∧ ν a b b c d = 0 ∧ ν a b c c d = 0 ∧ ν a b c d d = 0)
    {X : Family (G × Fin 2)} (hX : ∀ g, X.comap (fun v => (v.1 * g, v.2)) = X)
    (h0 : X.comap (·, 0) = ofPhase ν hν)
    (h1 : X.comap (·, 1) = (ofPhase ν hν).comap fun _ => 1) :
    ∃ c : G → G → G → G → Additive ℂˣ, (∀ g p q r s, c (p * g) (q * g) (r * g) (s * g) =
      c p q r s) ∧ ∀ p q r s t, deltaThree c p q r s t = ν p q r s t := by
  have h2 {ι : Type} (γ : Pairing ι) (x : G × Fin 2) : X.val γ (fun _ => x) = zeroWith γ.val := by
    have h3 (y : G) : (ofPhase ν hν).val γ (fun _ => y) = zeroWith γ.val :=
      Supersimplex.ext rfl rfl rfl (funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
        funext fun _ => (h y y y y).1)
    obtain ⟨x, i⟩ := x
    fin_cases i
    · exact (congrArg (fun Φ : Family G => Φ.val γ fun _ => x) h0).trans (h3 x)
    · exact (congrArg (fun Φ : Family G => Φ.val γ fun _ => x) h1).trans (h3 1)
  obtain ⟨P, hP, e⟩ := exists_reduce_eq h2
  have h3 (p q r s t : G) : P (p, 0) (q, 0) (r, 0) (s, 0) (t, 0) = ν p q r s t :=
    apply_eq_of_comap_eq (hν := hP) (hν' := hν) (a := (·, 0)) (b := id)
      (by rw [← e, ← reduce_comap, h0, reduce_ofPhase h, comap_id]) p q r s t
  have h4 (p q r s t : G) : P (p, 1) (q, 1) (r, 1) (s, 1) (t, 1) = 0 :=
    (apply_eq_of_comap_eq (hν := hP) (hν' := hν) (a := (·, 1)) (b := fun _ => 1)
      (by rw [← e, ← reduce_comap, h1, reduce_comap, reduce_ofPhase h]) p q r s t).trans
        (h 1 1 1 1).1
  have h5 (g : G) (p q r s t : G × Fin 2) : P (p.1 * g, p.2) (q.1 * g, q.2) (r.1 * g, r.2)
      (s.1 * g, s.2) (t.1 * g, t.2) = P p q r s t :=
    apply_eq_of_comap_eq (hν := hP) (hν' := hP) (a := fun v => (v.1 * g, v.2)) (b := id)
      (by rw [← e, ← reduce_comap, hX, comap_id]) p q r s t
  let π (x : G × Fin 2) : G × Fin 2 := (x.1, 1)
  refine ⟨fun p q r s => prismFour π P (p, 0) (q, 0) (r, 0) (s, 0), fun g p q r s => ?_,
    fun p q r s t => ?_⟩
  · exact congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·)
      (h5 g (p, 1) (p, 0) (q, 0) (r, 0) (s, 0)) (h5 g (p, 1) (q, 1) (q, 0) (r, 0) (s, 0)))
      (h5 g (p, 1) (q, 1) (r, 1) (r, 0) (s, 0))) (h5 g (p, 1) (q, 1) (r, 1) (s, 1) (s, 0))
  · exact (deltaThree_prismFour π hP (fun _ _ _ _ _ => h4 _ _ _ _ _) (p, 0) (q, 0) (r, 0) (s, 0)
      (t, 0)).trans (h3 p q r s t)

variable {ν ν' : S.carrier → S.carrier → S.carrier → S.carrier → S.carrier → Additive ℂˣ}
  {hν : ∀ a b c d e g, deltaFour ν a b c d e g = 0}
  {hν' : ∀ a b c d e g, deltaFour ν' a b c d e g = 0}

/-- The coboundary of an invariant cochain does not change the class. -/
theorem cls_ofPhase_eq (h : (ofPhase ν hν).IsInvariant)
    {c : S.carrier → S.carrier → S.carrier → S.carrier → Additive ℂˣ}
    (hc : ∀ g p q r s, c (p * g) (q * g) (r * g) (s * g) = c p q r s)
    (e : ∀ p q r s t, ν' p q r s t = ν p q r s t + deltaThree c p q r s t) :
    ∃ h' : (ofPhase ν' hν').IsInvariant, cls hS h' = cls hS h := by
  have h1 : (ofPhase ν hν).rephase (fun _ v => (c (v 0) (v 1) (v 2) (v 3)).toMul)
      (fun _ _ _ => rfl) = ofPhase ν' hν' := by
    refine Family.ext (funext fun ι => funext fun γ => funext fun v => ?_)
    refine Supersimplex.ext rfl rfl rfl (funext fun p => funext fun q => funext fun r =>
      funext fun s => funext fun t => ?_)
    exact (ofMul_phase_rephase (fun p q r s => c (v p) (v q) (v r) (v s))
      ((ofPhase ν hν).val γ v) p q r s t).trans (e _ _ _ _ _).symm
  rw [← h1]
  exact cls_rephase hS h (fun _ _ _ => rfl) fun g _ v => hc g _ _ _ _

/-- A cocycle of degree four whose class comes from the point is a coboundary. -/
theorem exists_deltaThree_eq (h : (ofPhase ν hν).IsInvariant)
    (h0 : (QuotientAddGroup.mk (cls hS h) : SupercohomologyModPoint S) = 0) :
    ∃ c : S.carrier → S.carrier → S.carrier → S.carrier → Additive ℂˣ,
      (∀ g p q r s, c (p * g) (q * g) (r * g) (s * g) = c p q r s) ∧
        ∀ p q r s t, deltaThree c p q r s t = ν p q r s t := by
  let c p q r s := -fillFour ν p q r s
  have hc (g p q r s) : c (p * g) (q * g) (r * g) (s * g) = c p q r s := by
    have h1 := apply_eq_of_comap_eq (hν' := hν) (a := (· * g)) (b := id) (h g)
    simp only [id] at h1
    simp only [c, fillFour, h1]
  let ν' p q r s t := ν p q r s t + deltaThree c p q r s t
  have hν' (a b d e f g) : deltaFour ν' a b d e f g = 0 := by
    refine Eq.trans ?_ (hν a b d e f g)
    simp only [ν', deltaFour, deltaThree]
    abel
  have h1 (p q r s) : ν' p p q r s = 0 ∧ ν' p q q r s = 0 ∧ ν' p q r r s = 0 ∧
      ν' p q r s s = 0 := by
    have h1 := deltaThree_fillFour (f := ν) (fun p q r s t => by simp only [hν, and_self]) p q r s
    have h2 (p q r s t) : ν' p q r s t = ν p q r s t - deltaThree (fillFour ν) p q r s t := by
      simp only [ν', c, deltaThree]
      abel
    simp only [h2, h1, sub_self, and_self]
  obtain ⟨h2, e2⟩ := cls_ofPhase_eq hS h (hν' := hν') hc fun _ _ _ _ _ => rfl
  obtain ⟨y, hy⟩ := (QuotientAddGroup.eq_zero_iff _).1 h0
  let i : FiniteSupergroup.Hom .point S := ⟨1, hS.symm⟩
  have h3 : cls hS h2 = cls hS (Φ := (ofPhase ν' hν').comap fun _ => 1) fun _ => rfl := by
    have h4 := supercohomologyFour.map_comp (classifyingMap S.toPoint).op (classifyingMap i).op
    have h5 : classifyingMap i ≫ classifyingMap S.toPoint = 𝟙 _ := rfl
    rw [← op_comp, h5, op_id, supercohomologyFour.map_id] at h4
    have h6 : supercohomologyFour.map (classifyingMap i).op (cls hS h2) = y := by
      rw [e2, ← hy]
      exact (ConcreteCategory.congr_hom h4 y).symm
    exact (e2.trans hy.symm).trans
      (congrArg (supercohomologyFour.map (classifyingMap S.toPoint).op) h6.symm)
  obtain ⟨X, hX, hX0, hX1⟩ := exists_of_cls_eq hS _ _ h3
  obtain ⟨c', hc', e⟩ := exists_deltaThree_of_comap h1 hX hX0 hX1
  refine ⟨fun p q r s => c' p q r s - c p q r s, fun g p q r s => ?_, fun p q r s t => ?_⟩
  · exact congrArg₂ (· - ·) (hc' g p q r s) (hc g p q r s)
  · refine Eq.trans ?_ (sub_eq_of_eq_add (e p q r s t))
    simp only [deltaThree]
    abel

end FurtherProofs.EmergentFermions.Family
