import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.NaturalPhases
import Canon.Lemmas.StatementNotions.Supercohomology.Monotone

/-!
# Supercohomology classes of the point

Every supercohomology class of a point is that of a natural cocycle.  Hence it is a multiple of the
class whose Majorana layer is the twist.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion HigherCat StatementNotions
  Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

/-- The function of pairs that takes the values of `γ` on pairs which are ordered or start where `w`
is `0`, and the values of `γ` on the opposite pairs otherwise. -/
def partSymmetrise {n : ℕ} (γ : Fin (n + 1) → Fin (n + 1) → ZMod 2) (w : Fin (n + 1) → Fin 2)
    (i j : Fin (n + 1)) : ZMod 2 :=
  if i ≤ j ∨ w i = 0 then γ i j else γ j i

section Symmetrise

variable {n : ℕ} (γ : Fin (n + 1) → Fin (n + 1) → ZMod 2) (w : Fin (n + 1) → Fin 2)

theorem partSymmetrise_comp {m : ℕ} {φ : Fin (m + 1) → Fin (n + 1)} (hφ : Monotone φ)
    (i j : Fin (m + 1)) : partSymmetrise (fun i j => γ (φ i) (φ j)) (w ∘ φ) i j =
      partSymmetrise γ w (φ i) (φ j) := by
  unfold partSymmetrise
  dsimp only [Function.comp_apply]
  split_ifs with h h' h'
  · rfl
  · rcases h with h | h
    exacts [(h' (.inl (hφ h))).elim, (h' (.inr h)).elim]
  · rcases h' with h' | h'
    · rw [le_antisymm h' (hφ (le_of_not_ge fun h2 => h (.inl h2)))]
    · exact (h (.inr h')).elim
  · rfl

theorem partSymmetrise_zero : partSymmetrise γ 0 = γ :=
  funext fun _ => funext fun _ => if_pos (.inr rfl)

theorem partSymmetrise_one : partSymmetrise γ 1 = symmetrise γ := by
  funext i j
  unfold partSymmetrise symmetrise
  split_ifs with h
  · have h := h.resolve_right one_ne_zero
    rw [min_eq_left h, max_eq_right h]
  · have h := le_of_not_ge fun h' => h (.inl h')
    rw [min_eq_right h, max_eq_left h]

theorem partSymmetrise_add (p : Fin (n + 1) → ZMod 2) (i j : Fin (n + 1)) :
    partSymmetrise (fun i j => γ i j + (p i + p j)) w i j =
      partSymmetrise γ w i j + (p i + p j) := by
  unfold partSymmetrise
  split_ifs
  · rfl
  · exact congrArg (γ j i + ·) (add_comm _ _)

end Symmetrise

variable {X : Superspace.{0}} (x : X.X _⦋0⦌)
  (f : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌)

/-- The values of a map from a point as cocycles of sequences. -/
def pointFamily {ι : Type} (γ : ι → ι → ZMod 2) : MonotoneFamily ι where
  val v := value f (cell x fun i j => γ (v i) (v j))
  val_comp {m n} v φ hφ := by
    refine Eq.trans ?_ (value_map f (SimplexCategory.mkHom ⟨φ, hφ⟩ : ⦋m⦌ ⟶ ⦋n⦌).op _)
    refine congrArg (value f) (Prod.ext rfl ?_)
    exact Functor.map_comp_apply X.X (⦋n⦌.const ⦋0⦌ 0).op
      (SimplexCategory.mkHom ⟨φ, hφ⟩ : ⦋m⦌ ⟶ ⦋n⦌).op x

variable (hX : ∀ n, Subsingleton (X.X _⦋n⦌))

include hX in
theorem pointFamily_translate {ι : Type} (p : ι → ZMod 2) (γ : ι → ι → ZMod 2) {n : ℕ}
    (v : Fin (n + 1) → ι) : (pointFamily x f fun i j => γ i j + (p i + p j)).val v =
      translate (p ∘ v) ((pointFamily x f γ).val v) := by
  have h1 : cell x (fun i j => γ (v i) (v j) + (p (v i) + p (v j))) =
      (fun i => mulApp BZTwo.X (word (p ∘ v)) ((cell x fun i j => γ (v i) (v j)).1 i),
        smulApp BZTwo.X X.X (word (p ∘ v)) (cell x fun i j => γ (v i) (v j)).2) := by
    refine Prod.ext (funext fun i => ?_) ((hX n).elim _ _)
    refine Eq.trans (word_eq fun a b => ?_) (mulApp_word (p ∘ v) (fun j => γ (v i) (v j))).symm
    simp only [Pi.add_apply, Function.comp_apply]
    ring
  refine (congrArg (value f) h1).trans ((f.2 (op ⦋n⦌) (⦋n⦌.const ⦋0⦌ 0).op (word (p ∘ v))
    (cell x fun i j => γ (v i) (v j))).trans ?_)
  have h (u v w : ZMod 2) : u - w + (v - w) = u + v := by
    revert u v w
    decide
  refine Supersimplex.ext (funext fun i => funext fun j => ?_) rfl rfl rfl
  exact congrArg (((pointFamily x f γ).val v).parity i j + ·) (h (p (v i)) (p (v j)) (p (v 0)))

include hX in
theorem cell_universalParity {n : ℕ}
    (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X) _⦋n⦌) :
    cell x (universalParity p.1) = p := by
  refine Prod.ext (funext fun i => ?_) ((hX n).elim _ _)
  refine Eq.trans (word_eq fun a b => ?_) (word_potential (p.1 i))
  exact add_sub_add_left_eq_sub _ _ _

/-- The natural cocycle of a map from a point. -/
noncomputable def NaturalCocycle.ofMap : NaturalCocycle where
  val γ := withParity γ (pointFamily x f γ).cocycle
  parity_eq _ := parity_withParity _ _
  val_comp φ γ := congrArg (withParity _) ((pointFamily x f γ).cocycle_comap φ)
  val_translate p γ := (congrArg (withParity _) (MonotoneFamily.cocycle_translate fun v =>
    pointFamily_translate x f hX p γ v)).trans (withParity_translate _ _ _)

/-- Every map from a point is homotopic to that of its natural cocycle. -/
theorem NaturalCocycle.cls_ofMap : (ofMap x f hX).cls X = SSet.π₀.mk f := by
  let H {n : ℕ} (γ : Fin (n + 1) → Fin (n + 1) → ZMod 2) (w : Fin (n + 1) → Fin 2) :=
    withParity (partSymmetrise γ w) ((pointFamily x f (partSymmetrise γ w)).homotopy id w)
  let e : (Superspace.mapSpace X supercohomologySpace) _⦋1⦌ :=
    ⟨{ app := fun c b => ↾fun p => H (universalParity p.1) b.unop.toOrderHom
       naturality := fun {c d} θ b => by
        ext p
        have hγ : partSymmetrise (universalParity ((homotopyFixedPoints.universalSpace
            BZTwo.{0}.X ⊗ X.X).map θ p).1) (b.unop.toOrderHom ∘ θ.unop.toOrderHom) = fun i j =>
            partSymmetrise (universalParity p.1) b.unop.toOrderHom (θ.unop.toOrderHom i)
              (θ.unop.toOrderHom j) := by
          funext i j
          refine Eq.trans ?_ (partSymmetrise_comp (universalParity p.1) _
            θ.unop.toOrderHom.monotone i j)
          exact congrArg (partSymmetrise · _ i j) (funext fun i => funext fun j =>
            universalParity_map θ p.1 i j)
        refine (congrArg (fun γ => withParity γ ((pointFamily x f γ).homotopy id
          (b.unop.toOrderHom ∘ θ.unop.toOrderHom))) hγ).trans ?_
        have h := congrArg (withParity fun i j => partSymmetrise (universalParity p.1)
          b.unop.toOrderHom (θ.unop.toOrderHom i) (θ.unop.toOrderHom j))
          ((pointFamily x f (partSymmetrise (universalParity p.1) b.unop.toOrderHom)).homotopy_comp
            id b.unop.toOrderHom θ.unop.toOrderHom.monotone)
        exact h },
      fun c b z p => by
        have hγ : partSymmetrise (universalParity fun k => mulApp BZTwo.X z (p.1 k))
            b.unop.toOrderHom = fun i j => partSymmetrise (universalParity p.1)
              b.unop.toOrderHom i j + (potential z i + potential z j) := by
          funext i j
          refine Eq.trans ?_ (partSymmetrise_add (universalParity p.1) _ (potential z) i j)
          exact congrArg (partSymmetrise · _ i j) (funext fun i => funext fun j =>
            universalParity_mul z p.1 i j)
        refine (congrArg (fun γ => withParity γ ((pointFamily x f γ).homotopy id
          b.unop.toOrderHom)) hγ).trans ?_
        exact (congrArg (withParity _) ((pointFamily x f _).homotopy_translate
          (fun a => pointFamily_translate x f hX (potential z) _ a) _)).trans
            (withParity_translate _ _ _)⟩
  rw [← mk_matched (zeroMap X) f]
  symm
  refine SSet.π₀.sound ⟨e, ?_, ?_⟩
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    refine (congrArg (H (universalParity p.1)) (a₂ := 0) (funext fun i =>
      congrArg (Fin.succAbove (1 : Fin 2)) (Subsingleton.elim (α := Fin 1) _ 0))).trans ?_
    refine (congrArg (fun γ => withParity γ ((pointFamily x f γ).homotopy id 0))
      (partSymmetrise_zero (universalParity p.1))).trans (congrArg (withParity _) ?_)
    refine (MonotoneFamily.homotopy_zero _ id).trans ?_
    exact (congrArg (value f) (cell_universalParity x hX p)).trans (app_eq_value f b p).symm
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    refine (congrArg (H (universalParity p.1)) (a₂ := 1) (funext fun i =>
      congrArg (Fin.succAbove (0 : Fin 2)) (Subsingleton.elim (α := Fin 1) _ 0))).trans ?_
    refine (congrArg (fun γ => withParity γ ((pointFamily x f γ).homotopy id 1))
      (partSymmetrise_one (universalParity p.1))).trans (congrArg (withParity _) ?_)
    exact MonotoneFamily.homotopy_one _ id

/-- **Every supercohomology class of the point is a multiple of the class whose Majorana layer is
the twist.** -/
theorem exists_zsmul_twistClass
    (ω : supercohomologyFour.obj (op (classifyingSuperspace FiniteSupergroup.point))) :
    ∃ n : ℤ, ω = n • twistClass FiniteSupergroup.point := by
  obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective ω
  let x : (classifyingSuperspace FiniteSupergroup.point).X _⦋0⦌ :=
    (Functor.const _).obj (SingleObj.star Unit)
  have hX (n : ℕ) : Subsingleton ((classifyingSuperspace FiniteSupergroup.point).X _⦋n⦌) :=
    ⟨fun _ _ => CategoryTheory.Functor.ext (fun _ => rfl)
      fun _ _ _ => Subsingleton.elim (α := Unit) _ _⟩
  obtain ⟨n, hn⟩ := NaturalCocycle.exists_cls_eq (Φ := .ofMap x f hX) hX x
  exact ⟨n, (NaturalCocycle.cls_ofMap x f hX).symm.trans (hn.trans
    (congrArg (n • ·) (NaturalCocycle.cls_generator _)))⟩

end FurtherProofs.EmergentFermions
