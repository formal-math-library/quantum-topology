import Canon.Lemmas.FurtherProofs.EmergentFermions.Bosonic.Family

/-!
# Changes of families of supercohomology cocycles that keep the class
-/

open CategoryTheory Opposite HigherFusion StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions.Family

variable {V : Type} (Φ Ψ : Family V)

/-- The stack of two families. -/
noncomputable def add : Family V where
  val γ v := stack (Φ.val γ v) (Ψ.val γ v) ((Ψ.parity_eq γ v).trans (Φ.parity_eq γ v).symm)
  parity_eq := Φ.parity_eq
  val_comp φ γ v := by
    simp only [val_comp]
    rfl
  val_shift p γ v := by
    simp only [val_shift]
    exact stack_translate p (Φ.val γ v) (Ψ.val γ v) _

/-- The stack with the coboundary of a cochain of degree one. -/
noncomputable def stackBoundary (s : V → V → ZMod 2) : Family V where
  val γ v := stack (Φ.val γ v) (boundary (Φ.val γ v).parity fun i j => s (v i) (v j)) rfl
  parity_eq := Φ.parity_eq
  val_comp φ γ v := by
    simp only [val_comp]
    rfl
  val_shift p γ v := by
    simp only [val_shift]
    exact NaturalCocycle.stack_boundary_translate p (Φ.val γ v) _

theorem comp_vec {ι κ : Type} (φ : κ → ι) : (∀ a b c, φ ∘ ![a, b, c] = ![φ a, φ b, φ c]) ∧
    ∀ a b c d, φ ∘ ![a, b, c, d] = ![φ a, φ b, φ c, φ d] := by
  constructor
  · intro a b c
    funext i
    fin_cases i <;> rfl
  · intro a b c d
    funext i
    fin_cases i <;> rfl

/-- The change of the fermion layer by the coboundary of a natural cochain of degree two. -/
noncomputable def gauge (k : Pairing (Fin 3) → (Fin 3 → V) → ZMod 2)
    (hk : ∀ γ p v, k (γ.shift p) v = k γ v) : Family V where
  val γ v := Supersimplex.gauge (fun a b c => k (γ.comp ![a, b, c]) (v ∘ ![a, b, c])) 0 (Φ.val γ v)
  parity_eq := Φ.parity_eq
  val_comp φ γ v := by
    rw [Φ.val_comp]
    have h (a b c) : k ((γ.comp φ).comp ![a, b, c]) ((v ∘ φ) ∘ ![a, b, c]) =
        k (γ.comp ![φ a, φ b, φ c]) (v ∘ ![φ a, φ b, φ c]) := by
      rw [← (comp_vec φ).1]
      rfl
    simp only [h]
    rfl
  val_shift p γ v := by
    rw [Φ.val_shift]
    have h (a b c) : k ((γ.shift p).comp ![a, b, c]) (v ∘ ![a, b, c]) =
        k (γ.comp ![a, b, c]) (v ∘ ![a, b, c]) := hk (γ.comp ![a, b, c]) (p ∘ ![a, b, c]) _
    simp only [h]
    exact gauge_translate _ _ _ _

/-- The change of the phases by the coboundary of a natural cochain of degree three. -/
noncomputable def rephase (F : Pairing (Fin 4) → (Fin 4 → V) → ℂˣ)
    (hF : ∀ γ p v, F (γ.shift p) v = F γ v) : Family V where
  val γ v := EmergentFermions.rephase
    (fun a b c d => F (γ.comp ![a, b, c, d]) (v ∘ ![a, b, c, d])) (Φ.val γ v)
  parity_eq := Φ.parity_eq
  val_comp φ γ v := by
    rw [Φ.val_comp]
    have h (a b c d) : F ((γ.comp φ).comp ![a, b, c, d]) ((v ∘ φ) ∘ ![a, b, c, d]) =
        F (γ.comp ![φ a, φ b, φ c, φ d]) (v ∘ ![φ a, φ b, φ c, φ d]) := by
      rw [← (comp_vec φ).2]
      rfl
    simp only [h]
    rfl
  val_shift p γ v := by
    rw [Φ.val_shift]
    have h (a b c d) : F ((γ.shift p).comp ![a, b, c, d]) (v ∘ ![a, b, c, d]) =
        F (γ.comp ![a, b, c, d]) (v ∘ ![a, b, c, d]) :=
      hF (γ.comp ![a, b, c, d]) (p ∘ ![a, b, c, d]) _
    simp only [h]
    rfl

/-! ### Classes -/

variable {S : FiniteSupergroup.{0}} (hS : S.parity = 1) {Φ Ψ : Family S.carrier}

theorem IsInvariant.add (hΦ : Φ.IsInvariant) (hΨ : Ψ.IsInvariant) : (Φ.add Ψ).IsInvariant :=
  fun g => by
    refine Eq.trans ?_ (congrArg₂ Family.add (hΦ g) (hΨ g))
    rfl

/-- Stacks add classes. -/
theorem cls_add (hΦ : Φ.IsInvariant) (hΨ : Ψ.IsInvariant) :
    cls hS (hΦ.add hΨ) = cls hS hΦ + cls hS hΨ :=
  ((existsUnique_addCommGroup (classifyingSuperspace S)).choose_spec.1 _ _ _ fun _ _ _ =>
    isStack_iff.2 ⟨(Ψ.parity_eq _ _).trans (Φ.parity_eq _ _).symm, rfl⟩).symm

/-- The coboundary of an invariant cochain of degree one does not change the class. -/
theorem cls_stackBoundary (hΦ : Φ.IsInvariant) {s : S.carrier → S.carrier → ZMod 2}
    (hs : ∀ g x y, s (x * g) (y * g) = s x y) :
    ∃ h : (Φ.stackBoundary s).IsInvariant, cls hS h = cls hS hΦ := by
  have h1 : (Φ.stackBoundary s).IsInvariant := fun g => by
    refine Eq.trans ?_ (congrArg₂ stackBoundary (hΦ g) (funext fun x => funext (hs g x)))
    rfl
  refine ⟨h1, (cls_eq hS ((Φ.comap Prod.fst).stackBoundary fun x y =>
    if x.2 = 0 then 0 else s x.1 y.1) (fun g => ?_) hΦ h1 ?_ ?_).symm⟩
  · refine Family.ext (funext fun ι => funext fun γ => funext fun v => ?_)
    refine congrArg₂ (fun x s => stack x (boundary x.parity s) rfl)
      (hΦ.val_mul γ (fun i => (v i).1) g) (funext fun a => funext fun b => ?_)
    exact congrArg (fun z : ZMod 2 => if (v a).2 = 0 then 0 else z) (hs g _ _)
  · refine Family.ext (funext fun ι => funext fun γ => funext fun v => ?_)
    exact stack_boundary_zero (Φ.val γ v)
  · refine Family.ext (funext fun ι => funext fun γ => funext fun v => ?_)
    exact congrArg (fun s => stack (Φ.val γ v) (boundary (Φ.val γ v).parity s) rfl)
      (funext fun i => funext fun j => if_neg one_ne_zero)

/-- The coboundary of an invariant cochain of degree two does not change the class. -/
theorem cls_gauge (hΦ : Φ.IsInvariant) {k : Pairing (Fin 3) → (Fin 3 → S.carrier) → ZMod 2}
    (hk : ∀ γ p v, k (γ.shift p) v = k γ v) (hk' : ∀ g γ v, k γ (fun i => v i * g) = k γ v) :
    ∃ h : (Φ.gauge k hk).IsInvariant, cls hS h = cls hS hΦ := by
  have h1 : (Φ.gauge k hk).IsInvariant := fun g => by
    refine Family.ext (funext fun ι => funext fun γ => funext fun v => ?_)
    refine congrArg₂ (fun k x => Supersimplex.gauge k 0 x) (funext fun a => funext fun b =>
      funext fun c => hk' g _ _) (hΦ.val_mul γ v g)
  refine ⟨h1, (cls_eq hS ((Φ.comap Prod.fst).gauge (fun γ v => if (v 0).2 = 0 then 0 else
    k γ fun i => (v i).1) fun γ p v => by simp only [hk]) (fun g => ?_) hΦ h1 ?_ rfl).symm⟩
  · refine Family.ext (funext fun ι => funext fun γ => funext fun v => ?_)
    refine congrArg₂ (fun k x => Supersimplex.gauge k 0 x) (funext fun a => funext fun b =>
      funext fun c => ?_) (hΦ.val_mul γ (fun i => (v i).1) g)
    exact congrArg (fun z : ZMod 2 => if (v a).2 = 0 then 0 else z) (hk' g _ _)
  · refine Family.ext (funext fun ι => funext fun γ => funext fun v => ?_)
    exact (congrArg (fun k => Supersimplex.gauge k 0 (Φ.val γ v)) (funext fun a => funext fun b =>
      funext fun c => if_pos rfl)).trans (gauge_zero (Φ.val γ v))

/-- The coboundary of an invariant cochain of degree three does not change the class. -/
theorem cls_rephase (hΦ : Φ.IsInvariant) {F : Pairing (Fin 4) → (Fin 4 → S.carrier) → ℂˣ}
    (hF : ∀ γ p v, F (γ.shift p) v = F γ v) (hF' : ∀ g γ v, F γ (fun i => v i * g) = F γ v) :
    ∃ h : (Φ.rephase F hF).IsInvariant, cls hS h = cls hS hΦ := by
  have h1 : (Φ.rephase F hF).IsInvariant := fun g => by
    refine Family.ext (funext fun ι => funext fun γ => funext fun v => ?_)
    refine congrArg₂ EmergentFermions.rephase (funext fun a => funext fun b =>
      funext fun c => funext fun d => hF' g _ _) (hΦ.val_mul γ v g)
  refine ⟨h1, (cls_eq hS ((Φ.comap Prod.fst).rephase (fun γ v => if (v 0).2 = 0 then 1 else
    F γ fun i => (v i).1) fun γ p v => by simp only [hF]) (fun g => ?_) hΦ h1 ?_ rfl).symm⟩
  · refine Family.ext (funext fun ι => funext fun γ => funext fun v => ?_)
    refine congrArg₂ EmergentFermions.rephase (funext fun a => funext fun b =>
      funext fun c => funext fun d => ?_) (hΦ.val_mul γ (fun i => (v i).1) g)
    exact congrArg (fun z : ℂˣ => if (v a).2 = 0 then 1 else z) (hF' g _ _)
  · refine Family.ext (funext fun ι => funext fun γ => funext fun v => ?_)
    exact rephase_one (Φ.val γ v)

end FurtherProofs.EmergentFermions.Family
