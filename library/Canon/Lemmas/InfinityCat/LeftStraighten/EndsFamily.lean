import Canon.Lemmas.InfinityCat.LeftStraighten.Rigidify
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Prescribing a family at both ends of a cylinder

The two ends of a cylinder form a monomorphism from two copies of the base.  Hence a family over
a cylinder may be replaced by an isomorphic one with any prescribed families at the ends that are
isomorphic to its own.

## Main definitions and results

* `InfinityCat.LeftStraighten.twoCopies`, with `twoCopies.inl`, `twoCopies.inr`,
  `twoCopies.desc` and `twoCopies.ends`.
* `InfinityCat.LeftStraighten.Family.exists_pull_ends_eq`: prescribing a family at the ends.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat.LeftStraighten

variable {K X : SSet.{u}}

/-- Two disjoint copies of a simplicial set. -/
def twoCopies (K : SSet.{u}) : SSet.{u} where
  obj d := K.obj d ⊕ K.obj d
  map θ := ↾Sum.map (K.map θ) (K.map θ)
  map_id d := by
    ext x
    rcases x with x | x
    · exact congrArg Sum.inl (Functor.map_id_apply K d x)
    · exact congrArg Sum.inr (Functor.map_id_apply K d x)
  map_comp θ θ' := by
    ext x
    rcases x with x | x
    · exact congrArg Sum.inl (Functor.map_comp_apply K θ θ' x)
    · exact congrArg Sum.inr (Functor.map_comp_apply K θ θ' x)

namespace twoCopies

/-- The first copy. -/
def inl : K ⟶ twoCopies K where
  app _ := ↾Sum.inl
  naturality _ _ _ := rfl

/-- The second copy. -/
def inr : K ⟶ twoCopies K where
  app _ := ↾Sum.inr
  naturality _ _ _ := rfl

/-- A map out of two copies. -/
def desc (f g : K ⟶ X) : twoCopies K ⟶ X where
  app d := ↾Sum.elim (f.app d) (g.app d)
  naturality d d' θ := by
    ext x
    rcases x with x | x
    · exact NatTrans.naturality_apply f θ x
    · exact NatTrans.naturality_apply g θ x

/-- The inclusion of the two ends of a cylinder. -/
noncomputable def ends (K : SSet.{u}) : twoCopies K ⟶ K ⊗ Δ[1] :=
  desc ι₀ ι₁

theorem inl_ends : inl ≫ ends K = ι₀ := rfl

theorem inr_ends : inr ≫ ends K = ι₁ := rfl

instance mono_ends : Mono (ends K) :=
  have : ∀ d, Mono ((ends K).app d) := fun d => (mono_iff_injective _).2 fun x y h => by
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun z : (K ⊗ Δ[1] : SSet.{u}).obj d =>
      stdSimplex.asOrderHom z.2 0) h
    rcases x with x | x <;> rcases y with y | y
    · exact congrArg Sum.inl h₁
    · exact absurd (show (0 : Fin 2) = 1 from h₂) Fin.zero_ne_one
    · exact absurd (show (1 : Fin 2) = 0 from h₂) Fin.zero_ne_one.symm
    · exact congrArg Sum.inr h₁
  NatTrans.mono_of_mono_app _

end twoCopies

namespace Family

/-- Two families over a simplicial set, as a family over its two copies. -/
def sum (E E' : Family K) : Family (twoCopies K) where
  Fibre {_} x := match x with
    | Sum.inl b => E.Fibre b
    | Sum.inr b => E'.Fibre b
  act {d d'} {b b'} θ h := match b, b', h with
    | Sum.inl _, Sum.inl _, h => E.act θ (Sum.inl.inj h)
    | Sum.inr _, Sum.inr _, h => E'.act θ (Sum.inr.inj h)
    | Sum.inl _, Sum.inr _, h => nomatch h
    | Sum.inr _, Sum.inl _, h => nomatch h
  act_id {d b} h v := by
    rcases b with b | b
    · exact E.act_id _ v
    · exact E'.act_id _ v
  act_act {d d' d'' b b' b''} θ h θ' h' v := by
    rcases b with b | b <;> rcases b' with b' | b' <;> rcases b'' with b'' | b''
    all_goals first
      | exact E.act_act θ _ θ' _ v
      | exact E'.act_act θ _ θ' _ v
      | nomatch h

theorem sum_pull_inl (E E' : Family K) : (E.sum E').pull twoCopies.inl = E := rfl

theorem sum_pull_inr (E E' : Family K) : (E.sum E').pull twoCopies.inr = E' := rfl

/-- Equal families have the same total object, over the base. -/
theorem eqToHom_total_comp_proj {E E' : Family K} (h : E = E') :
    eqToHom (congrArg Family.total h) ≫ E'.proj = E.proj := by
  subst h
  rfl

/-- **Prescribing a family at both ends of a cylinder.** -/
theorem exists_pull_ends_eq (e : Family (K ⊗ Δ[1] : SSet.{u})) (E₀ E₁ : Family K)
    (φ₀ : Iso E₀ (e.pull ι₀)) (φ₁ : Iso E₁ (e.pull ι₁)) :
    ∃ (e'' : Family (K ⊗ Δ[1] : SSet.{u})) (ψ : Iso e'' e) (h₀ : e''.pull ι₀ = E₀)
      (h₁ : e''.pull ι₁ = E₁),
      e''.pullMap ι₀ ≫ ψ.totalMap =
          eqToHom (congrArg Family.total h₀) ≫ φ₀.totalMap ≫ e.pullMap ι₀ ∧
        e''.pullMap ι₁ ≫ ψ.totalMap =
          eqToHom (congrArg Family.total h₁) ≫ φ₁.totalMap ≫ e.pullMap ι₁ := by
  let φ : Iso (E₀.sum E₁) (e.pull (twoCopies.ends K)) :=
    { equiv := fun {_} x => match x with
        | Sum.inl b => φ₀.equiv b
        | Sum.inr b => φ₁.equiv b
      equiv_act := fun {d d' b b'} θ h v => by
        rcases b with b | b <;> rcases b' with b' | b'
        · exact φ₀.equiv_act θ (Sum.inl.inj h) v
        · nomatch h
        · nomatch h
        · exact φ₁.equiv_act θ (Sum.inr.inj h) v }
  obtain ⟨e'', h, ψ, hψ⟩ := exists_pull_eq e (twoCopies.ends K) (E₀.sum E₁) φ
  have key : ∀ (E : Family (twoCopies K)) (hE : e''.pull (twoCopies.ends K) = E)
      (χ : Iso E (e.pull (twoCopies.ends K))) (_ : ψ.pull (twoCopies.ends K) = hE ▸ χ)
      (j : K ⟶ twoCopies K),
      e''.pullMap (j ≫ twoCopies.ends K) ≫ ψ.totalMap =
        eqToHom (congrArg (fun F : Family (twoCopies K) => (F.pull j).total) hE) ≫
          (χ.pull j).totalMap ≫ e.pullMap (j ≫ twoCopies.ends K) := by
    rintro _ rfl χ hχ j
    subst hχ
    rfl
  refine ⟨e'', ψ, congrArg (·.pull twoCopies.inl) h, congrArg (·.pull twoCopies.inr) h, ?_, ?_⟩
  · exact key _ h φ hψ twoCopies.inl
  · exact key _ h φ hψ twoCopies.inr

end Family

end InfinityCat.LeftStraighten
